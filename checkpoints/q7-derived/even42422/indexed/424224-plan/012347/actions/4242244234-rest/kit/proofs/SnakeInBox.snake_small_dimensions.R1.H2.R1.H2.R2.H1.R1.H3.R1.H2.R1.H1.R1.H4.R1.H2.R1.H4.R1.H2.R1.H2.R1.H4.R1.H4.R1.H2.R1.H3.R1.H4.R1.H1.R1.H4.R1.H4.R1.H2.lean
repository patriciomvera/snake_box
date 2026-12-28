import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25099 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 30115938328) (lf 3589) (lf 3589)) (node (lf 14911036971) (lf 17484844941352) (lf 14911036971) (lf 14911036971)) (node (lf 29663821) (lf 8317823746088968) (lf 29663821) (lf 29663821)) (lf 17343766065)) (node (node (lf 26879528068) (lf 14182433463354) (lf 26879528068) (lf 26879528068)) (node (lf 5516420680164066322) (lf 16522768597044) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 59093705) (lf 7330601346556948) (lf 59093705) (lf 59093705)) (lf 131831)) (node (node (lf 14430743) (lf 14591904996376) (lf 14430743) (lf 14430743)) (node (lf 96941) (lf 15346766466084) (lf 96941) (lf 96941)) (node (lf 124651) (lf 6204154091426854) (lf 124651) (lf 124651)) (lf 206089)) (node (node (lf 23397745798) (lf 8948808938970142) (lf 23397745798) (lf 23397745798)) (node (lf 31325523653) (lf 17622165946428) (lf 31325523653) (lf 31325523653)) (node (lf 62248619) (lf 8597929704060976) (lf 62248619) (lf 62248619)) (lf 207763))) (node (node (node (lf 83591) (lf 23396637736) (lf 83591) (lf 83591)) (node (lf 14914706959) (lf 23117981740) (lf 14914706959) (lf 14914706959)) (node (lf 16522794081484) (lf 8315213211259918) (lf 16522794081484) (lf 16522794081484)) (lf 34557255405)) (node (node (lf 105093) (lf 16522790363232) (lf 105093) (lf 105093)) (node (lf 15719492117) (lf 7895892866672698) (lf 15719492117) (lf 15719492117)) (node (lf 128723) (lf 6203878945082404) (lf 128723) (lf 128723)) (lf 66975475)) (node (node (lf 79509) (lf 30089964568) (lf 79509) (lf 79509)) (node (lf 50159263) (lf 17620549042212) (lf 50159263) (lf 50159263)) (node (lf 26511909) (lf 7331290957248550) (lf 26511909) (lf 26511909)) (lf 204071)) (node (node (lf 87595) (lf 7895476791712798) (lf 87595) (lf 87595)) (node (lf 20223499) (lf 8595175556261896) (lf 20223499) (lf 20223499)) (node (lf 32408721101) (lf 6697973865543730) (lf 32408721101) (lf 32408721101)) (lf 199021))) (node (node (node (lf 43324037) (lf 12804950881324) (lf 43324037) (lf 43324037)) (node (lf 25681548943) (lf 8952246791880748) (lf 25681548943) (lf 25681548943)) (node (lf 7755433910044820) (lf 8177087061991438) (lf 7755433910044820) (lf 7755433910044820)) (lf 9023792654426288)) (node (node (lf 11978432910470) (lf 15414394371096) (lf 11978432910470) (lf 11978432910470)) (node (lf 8471209515) (lf 7895895282591820) (lf 8471209515) (lf 8471209515)) (node (lf 58043085) (lf 6274934884556836) (lf 58043085) (lf 58043085)) (lf 6886012574028586078)) (node (node (lf 25443865) (lf 27412961304) (lf 25443865) (lf 25443865)) (node (lf 35395) (lf 15352405205034) (lf 35395) (lf 35395)) (node (lf 27037223) (lf 8315629286219818) (lf 27037223) (lf 27037223)) (lf 205107)) (node (node (lf 88621) (lf 16516057685032) (lf 88621) (lf 88621)) (node (lf 54893253) (lf 8174200038640648) (lf 54893253) (lf 54893253)) (node (lf 17074802223) (lf 8175856285416508) (lf 17074802223) (lf 17074802223)) (lf 207221))) (node (node (node (lf 43848327) (lf 26886311988) (lf 43848327) (lf 43848327)) (node (lf 12869161) (lf 15416549228590) (lf 12869161) (lf 12869161)) (node (lf 108183) (lf 6626089265810452) (lf 108183) (lf 108183)) (lf 13097123365570612)) (node (node (lf 18702447680520) (lf 23099103256) (lf 18702447680520) (lf 18702447680520)) (node (lf 8809175004832938) (lf 14525078206472) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 17622443342032) (lf 7331290688813092) (lf 17622443342032) (lf 17622443342032)) (lf 17346912865)) (node (node (lf 5263726381306497570) (lf 17475986542622) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 101959) (lf 16797529073712) (lf 101959) (lf 101959)) (node (lf 12674084652486696) (lf 8599303288299562) (lf 12674084652486696) (lf 12674084652486696)) (lf 202053)) (node (node (lf 49633963) (lf 17479744648232) (lf 49633963) (lf 49633963)) (node (lf 32132404879) (lf 6626912288924680) (lf 32132404879) (lf 32132404879)) (node (lf 34288279215) (lf 8390123615475772) (lf 34288279215) (lf 34288279215)) (lf 221567)))) (node (node (node (node (lf 5639) (lf 34142485528) (lf 5639) (lf 5639)) (node (lf 8468585999) (lf 11980288056364) (lf 8468585999) (lf 8468585999)) (node (lf 29672017) (lf 8389841758244872) (lf 29672017) (lf 29672017)) (lf 15195230769)) (node (node (lf 11279883) (lf 25007290426) (lf 11279883) (lf 11279883)) (node (lf 32529540770) (lf 17486992433204) (lf 32529540770) (lf 32529540770)) (node (lf 38427) (lf 6697969839011860) (lf 38427) (lf 38427)) (lf 125673)) (node (node (lf 21246059654) (lf 17478134029336) (lf 21246059654) (lf 21246059654)) (node (lf 17062196791) (lf 15348108648484) (lf 17062196791) (lf 17062196791)) (node (lf 124579) (lf 9018903879504934) (lf 124579) (lf 124579)) (lf 218393)) (node (node (lf 15828877395078) (lf 21238933534) (lf 15828877395078) (lf 15828877395078)) (node (lf 31329718981) (lf 17623916806252) (lf 31329718981) (lf 31329718981)) (node (lf 65918635) (lf 9020279611227184) (lf 65918635) (lf 65918635)) (lf 217441))) (node (node (node (lf 99979) (lf 26886311976) (lf 99979) (lf 99979)) (node (lf 25682075307) (lf 15416273431596) (lf 25682075307) (lf 25682075307)) (node (lf 58963) (lf 8597100506931214) (lf 58963) (lf 58963)) (lf 32409244337)) (node (node (lf 20717063) (lf 30115952736) (lf 20717063) (lf 20717063)) (node (lf 8470160935) (lf 8952248670928954) (lf 8470160935) (lf 8470160935)) (node (lf 128667) (lf 8314941286140964) (lf 128667) (lf 128667)) (lf 65918651)) (node (node (lf 113341) (lf 14043757704216) (lf 113341) (lf 113341)) (node (lf 34275686063) (lf 14525086070822) (lf 34275686063) (lf 34275686063)) (node (lf 61196965) (lf 8597928361883686) (lf 61196965) (lf 61196965)) (lf 199979)) (node (node (lf 5372023466279846922) (lf 8952244912832542) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 61710027) (lf 6203737748031496) (lf 61710027) (lf 61710027)) (node (lf 32408705709) (lf 9020142440708146) (lf 32408705709) (lf 32408705709)) (lf 209261))) (node (node (node (lf 100997) (lf 16518892019756) (lf 100997) (lf 100997)) (node (lf 32128196263) (lf 15416541867054) (lf 32128196263) (lf 32128196263)) (node (lf 61017) (lf 9023436143777806) (lf 61017) (lf 61017)) (lf 30729779)) (node (node (lf 14179607584390) (lf 23097004056) (lf 14179607584390) (lf 14179607584390)) (node (lf 25685227187) (lf 8459670142369870) (lf 25685227187) (lf 25685227187)) (node (lf 48719) (lf 8174890991509540) (lf 48719) (lf 48719)) (lf 6885977045520137278)) (node (node (lf 20003) (lf 28486707224) (lf 20003) (lf 20003)) (node (lf 100933) (lf 16383600024618) (lf 100933) (lf 100933)) (node (lf 61197991) (lf 6697285597029418) (lf 61197991) (lf 61197991)) (lf 214327)) (node (node (lf 8199099941) (lf 24979728424) (lf 8199099941) (lf 8199099941)) (node (lf 58038981) (lf 6626362533106696) (lf 58038981) (lf 58038981)) (node (lf 6597218146260130862) (lf 7331843665856572) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 201607))) (node (node (node (lf 52240007) (lf 30115938356) (lf 52240007) (lf 52240007)) (node (lf 15179471401) (lf 17478134069294) (lf 15179471401) (lf 15179471401)) (node (lf 102039) (lf 6626364143719444) (lf 102039) (lf 102039)) (lf 32946899156)) (node (node (lf 47000211) (lf 14041878648856) (lf 47000211) (lf 47000211)) (node (lf 96829) (lf 15972884860936) (lf 96829) (lf 96829)) (node (lf 54887) (lf 8597928093448228) (lf 54887) (lf 54887)) (lf 131839)) (node (node (lf 23128786052) (lf 6556134180149278) (lf 23128786052) (lf 23128786052)) (node (lf 52792967) (lf 14525360274492) (lf 52792967) (lf 52792967)) (node (lf 32407669449) (lf 9023989657692202) (lf 32407669449) (lf 32407669449)) (lf 214345)) (node (node (lf 31856089765) (lf 16519547359272) (lf 31856089765) (lf 31856089765)) (node (lf 8389164252632206) (lf 6697968228399112) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8953355324464302) (lf 9023992073611324) (lf 8953355324464302) (lf 8953355324464302)) (lf 51138584)))) (node (node (node (node (lf 4650039322884967428) (lf 14044987168798) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6319525391) (lf 7471067179277356) (lf 6319525391) (lf 6319525391)) (node (lf 32401366729) (lf 6203738553337870) (lf 32401366729) (lf 32401366729)) (lf 17343763025)) (node (node (lf 104075) (lf 27431598156) (lf 104075) (lf 104075)) (node (lf 8201201189) (lf 15420568410166) (lf 8201201189) (lf 8201201189)) (node (lf 113363) (lf 8597925945964564) (lf 113363) (lf 113363)) (lf 131801)) (node (node (lf 81563) (lf 28476205080) (lf 81563) (lf 81563)) (node (lf 8470158879) (lf 15349719267364) (lf 8470158879) (lf 8470158879)) (node (lf 28627557) (lf 8174891259944998) (lf 28627557) (lf 28627557)) (lf 199973)) (node (node (lf 6587436553) (lf 17475986549790) (lf 6587436553) (lf 6587436553)) (node (lf 31329718921) (lf 6202225919532040) (lf 31329718921) (lf 31329718921)) (node (lf 16806894157) (lf 8599304093605936) (lf 16806894157) (lf 16806894157)) (lf 197987))) (node (node (node (lf 68101) (lf 42793000) (lf 68101) (lf 68101)) (node (lf 23802498703) (lf 8457054238831660) (lf 23802498703) (lf 23802498703)) (node (lf 108179) (lf 7331287736023054) (lf 108179) (lf 108179)) (lf 32408720081)) (node (node (lf 10615537167) (lf 21216902168) (lf 10615537167) (lf 10615537167)) (node (lf 10911423350197270) (lf 7895344989902920) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 25475661) (lf 6274522567693348) (lf 25475661) (lf 25475661)) (lf 17346914877)) (node (node (lf 5155429569463331854) (lf 24997032984) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50166449) (lf 15348110221354) (lf 50166449) (lf 50166449)) (node (lf 64342725) (lf 8598065800838182) (lf 64342725) (lf 64342725)) (lf 216367)) (node (node (lf 25144153739) (lf 15416273426472) (lf 25144153739) (lf 25144153739)) (node (lf 10891859525) (lf 8174062599686152) (lf 10891859525) (lf 10891859525)) (node (lf 16524545464492) (lf 9020279879662642) (lf 16524545464492) (lf 16524545464492)) (lf 205711))) (node (node (node (lf 3936775) (lf 23396641838) (lf 3936775) (lf 3936775)) (node (lf 8386960926004390) (lf 8949635720180782) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 6165082517612825622) (lf 6625951826855956) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 64874163)) (node (node (lf 21241353) (lf 24979722264) (lf 21241353) (lf 21241353)) (node (lf 25416259227) (lf 16521161138260) (lf 25416259227) (lf 25416259227)) (node (lf 114383) (lf 6626916047021092) (lf 114383) (lf 114383)) (lf 9024756340341950)) (node (node (lf 85667) (lf 32244817944) (lf 85667) (lf 85667)) (node (lf 5840189336935760900) (lf 17620550615082) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 60657319) (lf 7331291494119466) (lf 60657319) (lf 60657319)) (lf 212283)) (node (node (lf 14642600485) (lf 34124359720) (lf 14642600485) (lf 14642600485)) (node (lf 106063) (lf 6626774849970184) (lf 106063) (lf 106063)) (node (lf 34288819943) (lf 9020693538703420) (lf 34288819943) (lf 34288819943)) (lf 215421))) (node (node (node (lf 6558215) (lf 34134096948) (lf 6558215) (lf 6558215)) (node (lf 46489261) (lf 24997033012) (lf 46489261) (lf 46489261)) (node (lf 25473621) (lf 6274932737073172) (lf 25473621) (lf 25473621)) (lf 130807)) (node (node (lf 76309) (lf 16515789248536) (lf 76309) (lf 76309)) (node (lf 16793233965) (lf 14525079779342) (lf 16793233965) (lf 16793233965)) (node (lf 120549) (lf 8317827504185380) (lf 120549) (lf 120549)) (lf 131809)) (node (node (lf 85543) (lf 7470927861274654) (lf 85543) (lf 85543)) (node (lf 102985) (lf 15971287879740) (lf 102985) (lf 102985)) (node (lf 120427) (lf 8597242509288496) (lf 120427) (lf 120427)) (lf 216399)) (node (node (lf 49633957) (lf 15420568410152) (lf 49633957) (lf 49633957)) (node (lf 21274189) (lf 8316449356544008) (lf 21274189) (lf 21274189)) (node (lf 15195757161) (lf 8389851421921360) (lf 15195757161) (lf 15195757161)) (lf 42756120)))) (node (node (node (node (lf 83589) (lf 16518888349726) (lf 83589) (lf 83589)) (node (lf 14910510607) (lf 23099631660) (lf 14910510607) (lf 14910510607)) (node (lf 32405562061) (lf 6626088460504078) (lf 32405562061) (lf 32405562061)) (lf 6633810031209914416)) (node (node (lf 53302923) (lf 27700033614) (lf 53302923) (lf 53302923)) (node (lf 15717393957) (lf 30097326134) (lf 15717393957) (lf 15717393957)) (node (lf 114379) (lf 8601224480872468) (lf 114379) (lf 114379)) (lf 32831091)) (node (node (lf 41760403) (lf 34124359704) (lf 41760403) (lf 41760403)) (node (lf 11192967450090526) (lf 16246159497252) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 28625477) (lf 6626916315456550) (lf 28625477) (lf 28625477)) (lf 208165)) (node (node (lf 14105727525) (lf 8949633572697118) (lf 14105727525) (lf 14105727525)) (node (lf 8177644761352328) (lf 8383657005292552) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6561611630829422668) (lf 8601228238968880) (lf 6561611630829422668) (lf 6561611630829422668)) (lf 201065))) (node (node (node (lf 18098693) (lf 23128205356) (lf 18098693) (lf 18098693)) (node (lf 32124526223) (lf 8458840945240108) (lf 32124526223) (lf 32124526223)) (node (lf 6128983214411523092) (lf 9020137608869902) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 32408707761)) (node (node (lf 23529856647) (lf 21220572184) (lf 23529856647) (lf 23529856647)) (node (lf 95803) (lf 8458432386473032) (lf 95803) (lf 95803)) (node (lf 32815693) (lf 8174478674646052) (lf 32815693) (lf 32815693)) (lf 6849983639570135100)) (node (node (lf 15281266963598) (lf 26876088344) (lf 15281266963598) (lf 15281266963598)) (node (lf 96945) (lf 14525355555882) (lf 96945) (lf 96945)) (node (lf 29151847) (lf 6626779413372970) (lf 29151847) (lf 29151847)) (lf 208177)) (node (node (lf 8245948290520738) (lf 13767268129832) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 54893259) (lf 9018487536109576) (lf 54893259) (lf 54893259)) (node (lf 17075330639) (lf 9023440975616050) (lf 17075330639) (lf 17075330639)) (lf 218023))) (node (node (node (lf 10231303) (lf 15419380908078) (lf 10231303) (lf 10231303)) (node (lf 8386960790473870) (lf 14042159683630) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 126681) (lf 8596276678510612) (lf 126681) (lf 126681)) (lf 16807945813)) (node (node (lf 25097) (lf 32241635352) (lf 25097) (lf 25097)) (node (lf 33738815147) (lf 14521856968712) (lf 33738815147) (lf 33738815147)) (node (lf 33866321) (lf 8597240898675748) (lf 33866321) (lf 33866321)) (lf 131713)) (node (node (lf 7125357093) (lf 21220053022) (lf 7125357093) (lf 7125357093)) (node (lf 7473132551373956) (lf 15349722413104) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 12674084653025352) (lf 9020141366966314) (lf 12674084653025352) (lf 12674084653025352)) (lf 209815)) (node (node (lf 46488235) (lf 32533544) (lf 46488235) (lf 46488235)) (node (lf 6020685853485730830) (lf 8174887233413128) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288819887) (lf 9021518172430396) (lf 34288819887) (lf 34288819887)) (lf 213375))) (node (node (node (lf 9808654857) (lf 30115938358) (lf 9808654857) (lf 9808654857)) (node (lf 32258743468) (lf 15420836846644) (lf 32258743468) (lf 32258743468)) (node (lf 25473561) (lf 8597101312237588) (lf 25473561) (lf 25473561)) (lf 67497717)) (node (node (lf 55913107) (lf 23368064024) (lf 55913107) (lf 55913107)) (node (lf 21732013664300) (lf 14521860114452) (lf 21732013664300) (lf 21732013664300)) (node (lf 120551) (lf 8389845516341284) (lf 120551) (lf 120551)) (lf 203659)) (node (node (lf 5299825134215644166) (lf 11978409532446) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 14112033289) (lf 16385215355964) (lf 14112033289) (lf 14112033289)) (node (lf 28087851) (lf 7331292299425840) (lf 28087851) (lf 28087851)) (lf 221525)) (node (node (lf 89647) (lf 15420836846632) (lf 89647) (lf 89647)) (node (lf 25469519) (lf 7331424369671176) (lf 25469519) (lf 25469519)) (lf 17343766121) (lf 26894700568))))) (node (node (node (node (node (lf 5637) (lf 32263430168) (lf 5637) (lf 5637)) (node (lf 8468586023) (lf 32244817960) (lf 8468586023) (lf 8468586023)) (node (lf 15192072777) (lf 8388192490790920) (lf 15192072777) (lf 15192072777)) (lf 15195742769)) (node (node (lf 26879528068) (lf 15418170064954) (lf 26879528068) (lf 26879528068)) (node (lf 5516420955041973266) (lf 30097326132) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 115417) (lf 8315763772384276) (lf 115417) (lf 115417)) (lf 126697)) (node (node (lf 14433815) (lf 15416541862936) (lf 14433815) (lf 14433815)) (node (lf 97855) (lf 14522669618212) (lf 97855) (lf 97855)) (node (lf 120515) (lf 6274522836128806) (lf 120515) (lf 120515)) (lf 220433)) (node (node (lf 30915776162) (lf 14039999604766) (lf 30915776162) (lf 30915776162)) (node (lf 31325523593) (lf 16385215880254) (lf 31325523593) (lf 31325523593)) (node (lf 65920747) (lf 9020142172272688) (lf 65920747) (lf 65920747)) (lf 211297))) (node (node (node (lf 99975) (lf 42756136) (lf 99975) (lf 99975)) (node (lf 5442533085787212814) (lf 12804923354156) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 16522794081480) (lf 6626775655276558) (lf 16522794081480) (lf 16522794081480)) (lf 32409246417)) (node (node (lf 105133) (lf 30097326115) (lf 105133) (lf 105133)) (node (lf 15717386773) (lf 8458842824288314) (lf 15717386773) (lf 15717386773)) (node (lf 108187) (lf 6626091413294116) (lf 108187) (lf 108187)) (lf 66975467)) (node (node (lf 96923) (lf 32241642520) (lf 96923) (lf 96923)) (node (lf 66944687) (lf 17622159654948) (lf 66944687) (lf 66944687)) (node (lf 62247653) (lf 8175715893671974) (lf 62247653) (lf 62247653)) (lf 208167)) (node (node (lf 7931189803) (lf 7895889108576286) (lf 7931189803) (lf 7931189803)) (node (lf 54368971) (lf 9017388024473608) (lf 54368971) (lf 54368971)) (node (lf 32408721069) (lf 8175717504284722) (lf 32408721069) (lf 32408721069)) (lf 200045))) (node (node (node (lf 51712645) (lf 14044990838828) (lf 51712645) (lf 51712645)) (node (lf 32128196267) (lf 15416541866030) (lf 32128196267) (lf 32128196267)) (node (lf 8600134121530516) (lf 8317824551395342) (lf 8600134121530516) (lf 8600134121530516)) (lf 9023792653377712)) (node (node (lf 14177456166022) (lf 16513910193176) (lf 14177456166022) (lf 14177456166022)) (node (lf 5658706694147429402) (lf 8459669873934412) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 113365) (lf 6626778608066596) (lf 113365) (lf 113365)) (lf 6886012574028577854)) (node (node (lf 49695) (lf 15420836846616) (lf 49695) (lf 49695)) (node (lf 101059) (lf 15971283161130) (lf 101059) (lf 101059)) (node (lf 62771943) (lf 8597104265027626) (lf 62771943) (lf 62771943)) (lf 212277)) (node (node (lf 6588487205) (lf 23386414120) (lf 6588487205) (lf 6588487205)) (node (lf 58041037) (lf 8385306272746504) (lf 58041037) (lf 58041037)) (node (lf 17074789935) (lf 8316593774820412) (lf 17074789935) (lf 17074789935)) (lf 203659))) (node (node (node (lf 52236935) (lf 27691621428) (lf 52236935) (lf 52236935)) (node (lf 15179472425) (lf 8952247060316206) (lf 15179472425) (lf 15179472425)) (node (lf 114375) (lf 8596414117465108) (lf 114375) (lf 114375)) (lf 6705727163172169780)) (node (node (lf 75283) (lf 23099627544) (lf 75283) (lf 75283)) (node (lf 8809175004832922) (lf 15349711927304) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 17622443339984) (lf 8175715625236516) (lf 17622443339984) (lf 17622443339984)) (lf 26405625716832)) (node (node (lf 5263725831013024772) (lf 6133921711937566) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 20746823) (lf 17620552187952) (lf 20746823) (lf 20746823)) (node (lf 63296231) (lf 9021515756511274) (lf 63296231) (lf 63296231)) (lf 206149)) (node (node (lf 31859235499) (lf 14045636759592) (lf 31859235499) (lf 31859235499)) (node (lf 32132402831) (lf 7330599735944200) (lf 32132402831) (lf 32132402831)) (node (lf 8953355324476622) (lf 8601229849581628) (lf 8953355324476622) (lf 8953355324476622)) (lf 203137)))) (node (node (node (node (lf 9735) (lf 13423693290526) (lf 9735) (lf 9735)) (node (lf 14914708015) (lf 11980288580652) (lf 14914708015) (lf 14914708015)) (node (lf 28105874121) (lf 9023985094289416) (lf 28105874121) (lf 28105874121)) (lf 17343765073)) (node (node (lf 73355) (lf 26221279290) (lf 73355) (lf 73355)) (node (lf 32527697042) (lf 34124396596) (lf 32527697042) (lf 32527697042)) (node (lf 63003) (lf 6909076073117716) (lf 63003) (lf 63003)) (lf 125657)) (node (node (lf 6564361) (lf 14182424) (lf 6564361) (lf 6564361)) (node (lf 8471207455) (lf 14523743364132) (lf 8471207455) (lf 8471207455)) (node (lf 100003) (lf 6274935152992294) (lf 100003) (lf 100003)) (lf 220441)) (node (node (lf 6587436581) (lf 12803044305950) (lf 6587436581) (lf 6587436581)) (node (lf 31325522569) (lf 17623919951980) (lf 31325522569) (lf 31325522569)) (node (lf 61707947) (lf 8177091625394224) (lf 61707947) (lf 61707947)) (lf 218465))) (node (node (node (lf 83603) (lf 27700010024) (lf 83603) (lf 83603)) (node (lf 23802500751) (lf 23117982764) (lf 23802500751) (lf 23802500751)) (node (lf 109267) (lf 9019312975142926) (lf 109267) (lf 109267)) (lf 34557255377)) (node (node (lf 12336655) (lf 17484854656096) (lf 12336655) (lf 12336655)) (node (lf 7395364375) (lf 16517671477306) (lf 7395364375) (lf 7395364375)) (node (lf 8811378329097370) (lf 8385310030842916) (lf 8811378329097370) (lf 8811378329097370)) (lf 17488499299514)) (node (node (lf 29577262228) (lf 14181197181976) (lf 29577262228) (lf 29577262228)) (node (lf 34275686047) (lf 15349719791654) (lf 34275686047) (lf 34275686047)) (node (lf 64346853) (lf 9020140830095398) (lf 64346853) (lf 64346853)) (lf 203051)) (node (node (lf 5372024290913567754) (lf 16513913380894) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 54367883) (lf 6274106492733448) (lf 54367883) (lf 54367883)) (node (lf 16524545476812) (lf 8175854943239218) (lf 16524545476812) (lf 16524545476812)) (lf 197999))) (node (node (node (lf 43330181) (lf 23128242220) (lf 43330181) (lf 43330181)) (node (lf 32123997839) (lf 17478134033454) (lf 32123997839) (lf 32123997839)) (node (lf 45591) (lf 5992633124538388) (lf 45591) (lf 45591)) (lf 6669628066400871474)) (node (node (lf 7259959083209862) (lf 23365963800) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25685227179) (lf 8459670947676244) (lf 25685227179) (lf 25685227179)) (node (lf 65119) (lf 8315628480913444) (lf 65119) (lf 65119)) (lf 34560925375)) (node (node (lf 22051) (lf 16522768597016) (lf 22051) (lf 22051)) (node (lf 11428729413) (lf 16385210637354) (lf 11428729413) (lf 11428729413)) (node (lf 62770887) (lf 8315766725174314) (lf 62770887) (lf 62770887)) (lf 217399)) (node (node (lf 14641550885) (lf 28476205096) (lf 14641550885) (lf 14641550885)) (node (lf 62233285) (lf 7330049980126216) (lf 62233285) (lf 62233285)) (node (lf 34288819947) (lf 8176268602279996) (lf 34288819947) (lf 34288819947)) (lf 211325))) (node (node (node (lf 43855495) (lf 32255041588) (lf 43855495) (lf 43855495)) (node (lf 29647405) (lf 24979729460) (lf 29647405) (lf 29647405)) (node (lf 126615) (lf 8315214016566292) (lf 126615) (lf 126615)) (lf 33353331)) (node (node (lf 47001235) (lf 14179318126616) (lf 47001235) (lf 47001235)) (node (lf 8202775085) (lf 14521858541582) (lf 8202775085) (lf 8202775085)) (node (lf 58987) (lf 9020140561659940) (lf 58987) (lf 58987)) (lf 67501809)) (node (node (lf 30646815394) (lf 7048715393062942) (lf 30646815394) (lf 30646815394)) (node (lf 60661447) (lf 14526165583932) (lf 60661447) (lf 60661447)) (node (lf 61197001) (lf 6626917657633840) (lf 61197001) (lf 61197001)) (lf 212301)) (node (node (lf 49636013) (lf 26876088360) (lf 49636013) (lf 49636013)) (node (lf 8389164252630158) (lf 6909074462504968) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8953355323415726) (lf 9021518440865854) (lf 8953355323415726) (lf 8953355323415726)) (lf 23128201240)))) (node (node (node (node (lf 69253) (lf 14182426123294) (lf 69253) (lf 69253)) (node (lf 14910510631) (lf 7893279647489068) (lf 14910510631) (lf 14910510631)) (node (lf 32405562063) (lf 6625951021549582) (lf 32405562063) (lf 32405562063)) (lf 17343762993)) (node (node (lf 44899979) (lf 14596229081166) (lf 44899979) (lf 44899979)) (node (lf 8201201173) (lf 27412961334) (lf 8201201173) (lf 8201201173)) (node (lf 113355) (lf 9020138414176276) (lf 113355) (lf 113355)) (lf 119513)) (node (node (lf 79507) (lf 30089963544) (lf 79507) (lf 79507)) (node (lf 17062194735) (lf 14527769911332) (lf 17062194735) (lf 17062194735)) (node (lf 30724709) (lf 8315628749348902) (lf 30724709) (lf 30724709)) (lf 202021)) (node (node (lf 14105727527) (lf 7894102402167838) (lf 14105727527) (lf 14105727527)) (node (lf 8177645701663940) (lf 6624438387743752) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16806894125) (lf 8319478382252080) (lf 16806894125) (lf 16806894125)) (lf 200035))) (node (node (node (lf 9703941) (lf 34134096936) (lf 9703941) (lf 9703941)) (node (lf 32124526247) (lf 12804940657708) (lf 32124526247) (lf 32124526247)) (node (lf 109141) (lf 8175712672446478) (lf 109141) (lf 109141)) (lf 32408720049)) (node (node (lf 23529856651) (lf 11840967949336) (lf 23529856651) (lf 23529856651)) (node (lf 10915272581735462) (lf 8458294947518536) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 32817757) (lf 6626366291203108) (lf 32817757) (lf 32817757)) (lf 17346910781)) (node (node (lf 25677344399) (lf 17479744648216) (lf 25677344399) (lf 25677344399)) (node (lf 97969) (lf 14523744937002) (lf 97969) (lf 97969)) (node (lf 64342693) (lf 9020278269049894) (lf 64342693) (lf 64342693)) (lf 198961)) (node (node (lf 31590275755) (lf 23367539752) (lf 31590275755) (lf 31590275755)) (node (lf 14651005509) (lf 8314800089090056) (lf 14651005509) (lf 14651005509)) (node (lf 16317982808236) (lf 8599304362041394) (lf 16317982808236) (lf 16317982808236)) (lf 209263))) (node (node (node (lf 6033927) (lf 12805219316782) (lf 6033927) (lf 6033927)) (node (lf 8385998717799566) (lf 7262022797924398) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 111315) (lf 6696320571557908) (lf 111315) (lf 111315)) (lf 65922739)) (node (node (lf 25103) (lf 27400359960) (lf 25103) (lf 25103)) (node (lf 33738290859) (lf 16522771751008) (lf 33738290859) (lf 33738290859)) (node (lf 130783) (lf 6697284791723044) (lf 130783) (lf 130783)) (lf 9024756338244798)) (node (node (lf 87715) (lf 17486992433176) (lf 87715) (lf 87715)) (node (lf 28642218693) (lf 12942905735216) (lf 28642218693) (lf 28642218693)) (node (lf 8671741968485542) (lf 8175716430542890) (lf 8671741968485542) (lf 8671741968485542)) (lf 215355)) (node (node (lf 14645748269) (lf 24979729448) (lf 14645748269) (lf 14645748269)) (node (lf 14919441935) (lf 6697143594672136) (lf 14919441935) (lf 14919441935)) (node (lf 32409243343) (lf 8177093236006972) (lf 32409243343) (lf 32409243343)) (lf 219517))) (node (node (node (lf 10760713) (lf 25007256630) (lf 10760713) (lf 10760713)) (node (lf 32392961709) (lf 15420031537204) (lf 32392961709) (lf 32392961709)) (node (lf 23374409) (lf 6626776460582932) (lf 23374409) (lf 23374409)) (lf 126695)) (node (node (lf 11422411283) (lf 23117977624) (lf 11422411283) (lf 11422411283)) (node (lf 21723557161004) (lf 15349713500174) (lf 21723557161004) (lf 21723557161004)) (node (lf 124645) (lf 8599302482993188) (lf 124645) (lf 124645)) (lf 67494625)) (node (node (lf 7394316839) (lf 7893140329486366) (lf 7394316839) (lf 7394316839)) (node (lf 10890808901) (lf 15972898492476) (lf 10890808901) (lf 10890808901)) (node (lf 29153899) (lf 9019454977500208) (lf 29153899) (lf 29153899)) (lf 212309)) (node (node (lf 62216869) (lf 16520084232232) (lf 62216869) (lf 62216869)) (node (lf 13040393801) (lf 8386818101245960) (lf 13040393801) (lf 13040393801)) (node (lf 17343766125) (lf 8390126299830352) (lf 17343766125) (lf 17343766125)) (lf 51144728)))) (node (node (node (node (lf 99973) (lf 21918971934) (lf 99973) (lf 99973)) (node (lf 8468057615) (lf 14041878652972) (lf 8468057615) (lf 8468057615)) (node (lf 32405562057) (lf 8385307078052878) (lf 32405562057) (lf 32405562057)) (lf 6633810031208865840)) (node (node (lf 88715) (lf 17482447125582) (lf 88715) (lf 88715)) (node (lf 15717393941) (lf 17484844941366) (lf 15717393941) (lf 15717393941)) (node (lf 128735) (lf 9023436949084180) (lf 128735) (lf 128735)) (lf 32831035)) (node (node (lf 41760395) (lf 24979729432) (lf 41760395) (lf 41760395)) (node (lf 50165423) (lf 16247770109988) (lf 50165423) (lf 50165423)) (node (lf 28625445) (lf 6697285060158502) (lf 28625445) (lf 28625445)) (lf 197927)) (node (node (lf 14103628297) (lf 7895339352758302) (lf 14103628297) (lf 14103628297)) (node (lf 8177645701663880) (lf 5780425768183816) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6561611630829422636) (lf 9023440707180592) (lf 6561611630829422636) (lf 6561611630829422636)) (lf 202089))) (node (node (node (lf 18106885) (lf 26217572396) (lf 18106885) (lf 18106885)) (node (lf 25681548967) (lf 14591647066156) (lf 25681548967) (lf 25681548967)) (node (lf 32940337861) (lf 7331425174977550) (lf 32940337861) (lf 32940337861)) (lf 32407659185)) (node (node (lf 27824823943) (lf 12803044293656) (lf 27824823943) (lf 27824823943)) (node (lf 8471737907) (lf 8459669337063496) (lf 8471737907) (lf 8471737907)) (node (lf 59095765) (lf 8315216164049956) (lf 59095765) (lf 59095765)) (lf 6849983639568037948)) (node (node (lf 15281266961550) (lf 14595931543576) (lf 15281266961550) (lf 15281266961550)) (node (lf 131773) (lf 15349989276714) (lf 131773) (lf 131773)) (node (lf 27577895) (lf 6697148158074922) (lf 27577895) (lf 27577895)) (lf 197939)) (node (node (lf 8245123388097674) (lf 14042147085352) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 31863445189) (lf 6203875186985992) (lf 31863445189) (lf 31863445189)) (node (lf 17075330607) (lf 9023990731434034) (lf 17075330607) (lf 17075330607)) (lf 212339))) (node (node (node (lf 18632199) (lf 17480965225518) (lf 18632199) (lf 18632199)) (node (lf 90673) (lf 7895478939196462) (lf 90673) (lf 90673)) (node (lf 111255) (lf 9018489146722324) (lf 111255) (lf 111255)) (lf 16807945781)) (node (node (lf 41481) (lf 32526360) (lf 41481) (lf 41481)) (node (lf 25145726619) (lf 15346490689544) (lf 25145726619) (lf 25145726619)) (node (lf 6345578553394901072) (lf 9019453366887460) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 17347443313)) (node (node (lf 6050564613) (lf 21220577310) (lf 6050564613) (lf 6050564613)) (node (lf 8036082504795268) (lf 15972895346736) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 12674084653025320) (lf 8316591358901290) (lf 12674084653025320) (lf 12674084653025320)) (lf 222127)) (node (node (lf 31856089771) (lf 34124360744) (lf 31856089771) (lf 31856089771)) (node (lf 32132931275) (lf 8315624722817032) (lf 32132931275) (lf 32132931275)) (node (lf 32409231023) (lf 8319479992864828) (lf 32409231023) (lf 32409231023)) (lf 215423))) (node (node (node (lf 4758337233296296964) (lf 42793014) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 7933291059) (lf 16520352668724) (lf 7933291059) (lf 7933291059)) (node (lf 59093717) (lf 9019313780449300) (lf 59093717) (lf 59093717)) (lf 64875241)) (node (node (lf 55913093) (lf 12805191785496) (lf 55913093) (lf 55913093)) (node (lf 49641133) (lf 15346493835284) (lf 49641133) (lf 49641133)) (node (lf 124647) (lf 8601226628356132) (lf 124647) (lf 124647)) (lf 207763)) (node (node (lf 5299825683971458054) (lf 6556271619103774) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14114132489) (lf 17617452574268) (lf 14114132489) (lf 14114132489)) (node (lf 62773995) (lf 8175717235849264) (lf 62773995) (lf 62773995)) (lf 210263)) (node (node (lf 6589011495) (lf 16520352668712) (lf 6589011495) (lf 6589011495)) (node (lf 29663823) (lf 9020274242518024) (lf 29663823) (lf 29663823)) (lf 15195755089) (lf 27431573528))))) (node (node (node (node (node (lf 9733) (lf 42792984) (lf 9733) (lf 9733)) (node (lf 6589009423) (lf 17486992433192) (lf 6589009423) (lf 6589009423)) (node (lf 25469513) (lf 8599298724896776) (lf 25469513) (lf 25469513)) (lf 17343765097)) (node (node (lf 52499078) (lf 15419384053818) (lf 52499078) (lf 52499078)) (node (lf 32664020627) (lf 17484844941364) (lf 32664020627) (lf 32664020627)) (node (lf 111305) (lf 8597238751192084) (lf 111305) (lf 111305)) (lf 67496665)) (node (node (lf 41758355) (lf 16516057685016) (lf 41758355) (lf 41758355)) (node (lf 8471211567) (lf 15347303339044) (lf 8471211567) (lf 8471211567)) (node (lf 120483) (lf 6626366559638566) (lf 120483) (lf 120483)) (lf 205077)) (node (node (lf 15828877395078) (lf 15414394382366) (lf 15828877395078) (lf 15828877395078)) (node (lf 31327621829) (lf 17620555857982) (lf 31327621829) (lf 31327621829)) (node (lf 62772939) (lf 8316592164207664) (lf 62772939) (lf 62772939)) (lf 213345))) (node (node (node (lf 75403) (lf 42757160) (lf 75403) (lf 75403)) (node (lf 5444222897855679502) (lf 14179318131756) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 16522794080456) (lf 6697144399978510) (lf 16522794080456) (lf 16522794080456)) (lf 32409246385)) (node (node (lf 27425576068) (lf 30107564128) (lf 27425576068) (lf 27425576068)) (node (lf 10840916898629652) (lf 8459667458015290) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 128715) (lf 6696460157996068) (lf 128715) (lf 128715)) (lf 66975419)) (node (node (lf 96917) (lf 32533528) (lf 96917) (lf 96917)) (node (lf 66944671) (lf 14522670142502) (lf 66944671) (lf 66944671)) (node (lf 64344805) (lf 8316453383075878) (lf 64344805) (lf 64344805)) (lf 216361)) (node (node (lf 5370334616419582986) (lf 8459663699918878) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 61709003) (lf 5851894024521736) (lf 61709003) (lf 61709003)) (node (lf 32408718029) (lf 8316454993688626) (lf 32408718029) (lf 32408718029)) (lf 203117))) (node (node (node (lf 76421) (lf 15416291016748) (lf 76421) (lf 76421)) (node (lf 32123999887) (lf 17478134032430) (lf 32123999887) (lf 32123999887)) (node (lf 8600133718083732) (lf 8388193296097294) (lf 8600133718083732) (lf 8600133718083732)) (lf 9023792384942256)) (node (node (lf 14179603649670) (lf 21238922264) (lf 14179603649670) (lf 14179603649670)) (node (lf 5660817894048293930) (lf 15420575760460) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 113357) (lf 6697147352768548) (lf 113357) (lf 113357)) (lf 6886012574026480702)) (node (node (lf 49689) (lf 27681397784) (lf 49689) (lf 49689)) (node (lf 102083) (lf 16246161070122) (lf 102083) (lf 102083)) (node (lf 64869095) (lf 9019316733239338) (lf 64869095) (lf 64869095)) (lf 219445)) (node (node (lf 8200149547) (lf 17478134029352) (lf 8200149547) (lf 8200149547)) (node (lf 62235341) (lf 9018624975064072) (lf 62235341) (lf 62235341)) (node (lf 6597710796861000782) (lf 8386962519522364) (lf 6597710796861000782) (lf 6597710796861000782)) (lf 215971))) (node (node (node (lf 39657095) (lf 27700010036) (lf 39657095) (lf 39657095)) (node (lf 29647407) (lf 16516060864558) (lf 29647407) (lf 29647407)) (node (lf 126687) (lf 6204151675507732) (lf 126687) (lf 126687)) (lf 64349909)) (node (node (lf 13380115) (lf 12804923349016) (lf 13380115) (lf 13380115)) (node (lf 8809175004828826) (lf 14527762571272) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 52837) (lf 8316453114640420) (lf 52837) (lf 52837)) (lf 67501809)) (node (node (lf 5263726380768838660) (lf 11840970053662) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 54366919) (lf 17622162800688) (lf 54366919) (lf 54366919)) (node (lf 61198025) (lf 8601227433662506) (lf 61198025) (lf 61198025)) (lf 209221)) (node (node (lf 62216875) (lf 14183076237352) (lf 62216875) (lf 62216875)) (node (lf 8389164252632262) (lf 8597237140579336) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8953355324476590) (lf 9023442317793340) (lf 8953355324476590) (lf 8953355324476590)) (lf 26213891096)))) (node (node (node (node (lf 9739) (lf 21918935070) (lf 9739) (lf 9739)) (node (lf 14911036943) (lf 6556273498151980) (lf 14911036943) (lf 14911036943)) (node (lf 32401366733) (lf 6624851509913614) (lf 32401366733) (lf 32401366733)) (lf 17343765041)) (node (node (lf 79499) (lf 15420057501768) (lf 79499) (lf 79499)) (node (lf 16655124874386) (lf 15418152481846) (lf 16655124874386) (lf 16655124874386)) (node (lf 6237280849675981850) (lf 8175713477752852) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 67490521)) (node (node (lf 9857674860046344) (lf 24979728408) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17062196783) (lf 15348377084964) (lf 17062196783) (lf 17062196783)) (node (lf 8530729332999330) (lf 6626778876502054) (lf 8530729332999330) (lf 8530729332999330)) (lf 218399)) (node (node (lf 5513169417) (lf 15414394383390) (lf 5513169417) (lf 5513169417)) (node (lf 29180138121) (lf 5850382196022280) (lf 29180138121) (lf 29180138121)) (node (lf 121453) (lf 8317829114798128) (lf 121453) (lf 121453)) (lf 220075))) (node (node (node (lf 99987) (lf 30107549736) (lf 99987) (lf 99987)) (node (lf 32124526251) (lf 7260785578898476) (lf 32124526251) (lf 32124526251)) (node (lf 108227) (lf 6697969033705486) (lf 108227) (lf 108227)) (lf 32409232049)) (node (node (lf 20725263) (lf 17484863044704) (lf 20725263) (lf 20725263)) (node (lf 8470154775) (lf 8953348182564922) (lf 8470154775) (lf 8470154775)) (node (lf 113245) (lf 9018628733160484) (lf 113245) (lf 113245)) (lf 17346917997)) (node (node (lf 81439) (lf 15418152481816) (lf 81439) (lf 81439)) (node (lf 34275679903) (lf 15972892725286) (lf 34275679903) (lf 34275679903)) (node (lf 62245573) (lf 8175853332626470) (lf 62245573) (lf 62245573)) (lf 204075)) (node (node (lf 5372024291182003210) (lf 8953344424468510) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8247326714725514) (lf 6625950216243208) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16524545476780) (lf 8316592432643122) (lf 16524545476780) (lf 16524545476780)) (lf 201071))) (node (node (node (lf 51718789) (lf 26217609260) (lf 51718789) (lf 51718789)) (node (lf 32128196239) (lf 7894104549651502) (lf 32128196239) (lf 32128196239)) (node (lf 60999) (lf 6203739358644244) (lf 60999) (lf 60999)) (lf 65923827)) (node (node (lf 7689) (lf 13651992) (lf 7689) (lf 7689)) (node (lf 25416263339) (lf 15421649502292) (lf 25416263339) (lf 25416263339)) (node (lf 48671) (lf 8597103459721252) (lf 48671) (lf 48671)) (lf 34291441343)) (node (node (lf 26147) (lf 30097326104) (lf 26147) (lf 26147)) (node (lf 5840188786643076100) (lf 16795916888106) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62770855) (lf 6697972791801898) (lf 62770855) (lf 62770855)) (lf 219447)) (node (node (lf 14645746219) (lf 30089963560) (lf 14645746219) (lf 14645746219)) (node (lf 62241485) (lf 8596687384761352) (lf 62241485) (lf 62241485)) (node (lf 32409245391) (lf 8317006091683900) (lf 32409245391) (lf 32409245391)) (lf 212349))) (node (node (node (lf 52252295) (lf 32263430196) (lf 52252295) (lf 52252295)) (node (lf 29647401) (lf 30089964596) (lf 29647401) (lf 29647401)) (node (lf 8670640303869078) (lf 8596688995374100) (lf 8670640303869078) (lf 8670640303869078)) (lf 33353271)) (node (node (lf 47003283) (lf 14591636559896) (lf 47003283) (lf 47003283)) (node (lf 16793237045) (lf 14522663851022) (lf 16793237045) (lf 16793237045)) (node (lf 6381115388755739682) (lf 8316590553594916) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 67494625)) (node (node (lf 30644978820) (lf 7189452882466846) (lf 30644978820) (lf 30644978820)) (node (lf 54365831) (lf 15350799304764) (lf 54365831) (lf 54365831)) (node (lf 63296201) (lf 6697286402335792) (lf 63296201) (lf 63296201)) (lf 218445)) (node (node (lf 31859237549) (lf 17481623703592) (lf 31859237549) (lf 31859237549)) (node (lf 8389164117101710) (lf 7331286930716680) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8953285932850350) (lf 9023580025183294) (lf 8953285932850350) (lf 8953285932850350)) (lf 26217568280)))) (node (node (node (node (lf 71301) (lf 14594742986782) (lf 71301) (lf 71301)) (node (lf 8468059663) (lf 8456229605104684) (lf 8468059663) (lf 8468059663)) (node (lf 30253882057) (lf 8314800894396430) (lf 30253882057) (lf 30253882057)) (lf 15194169905)) (node (node (lf 53288587) (lf 15420862808142) (lf 53288587) (lf 53288587)) (node (lf 15719492147) (lf 15421642156086) (lf 15719492147) (lf 15719492147)) (node (lf 128733) (lf 8598063384919060) (lf 128733) (lf 128733)) (lf 17625267687640)) (node (node (lf 79499) (lf 32241641496) (lf 79499) (lf 79499)) (node (lf 17062194719) (lf 15352403632164) (lf 17062194719) (lf 17062194719)) (node (lf 27576901) (lf 8597103728156710) (lf 27576901) (lf 27576901)) (lf 204069)) (node (node (lf 14103629321) (lf 8457052359783454) (lf 14103629321) (lf 14103629321)) (node (lf 7614145052117128) (lf 6694807132445704) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 15195216429) (lf 8389847126954032) (lf 15195216429) (lf 15195216429)) (lf 202083))) (node (node (node (lf 18092549) (lf 11980317154348) (lf 18092549) (lf 18092549)) (node (lf 25682075279) (lf 7895341231806508) (lf 25682075279) (lf 25682075279)) (node (lf 15725791765) (lf 8316450161850382) (lf 15725791765) (lf 15725791765)) (lf 34557254353)) (node (node (lf 27824823947) (lf 11978407427096) (lf 27824823947) (lf 27824823947)) (node (lf 10915272581735446) (lf 14045649344584) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 24422989) (lf 6696735035905060) (lf 24422989) (lf 24422989)) (lf 16807942717)) (node (node (lf 15277104901262) (lf 14595394670616) (lf 15277104901262) (lf 15277104901262)) (node (lf 131775) (lf 14525087119402) (lf 131775) (lf 131775)) (node (lf 60132005) (lf 8389845784776742) (lf 60132005) (lf 60132005)) (lf 201009)) (node (node (lf 25144678027) (lf 23368064040) (lf 25144678027) (lf 25144678027)) (node (lf 11688645606021706) (lf 8385168833792008) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 16524543891628) (lf 9021516830253106) (lf 16524543891628) (lf 16524543891628)) (lf 211313))) (node (node (node (lf 10228231) (lf 14182430317614) (lf 10228231) (lf 10228231)) (node (lf 8386960926004366) (lf 7895341500241966) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 114393) (lf 7329639273875476) (lf 114393) (lf 114393)) (lf 8813030826419378)) (node (node (lf 41487) (lf 28476198936) (lf 41487) (lf 41487)) (node (lf 25684698795) (lf 8953353282838624) (lf 25684698795) (lf 25684698795)) (node (lf 114335) (lf 7330603494040612) (lf 114335) (lf 114335)) (lf 9024755801373886)) (node (node (lf 91811) (lf 34124396568) (lf 91811) (lf 91811)) (node (lf 30789702341) (lf 14525088692272) (lf 30789702341) (lf 30789702341)) (node (lf 119401) (lf 8316453919946794) (lf 119401) (lf 119401)) (lf 203069)) (node (node (lf 14645746213) (lf 27400367144) (lf 14645746213) (lf 14645746213)) (node (lf 6020685853485732934) (lf 6908249828777992) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32409243311) (lf 8317830725410876) (lf 32409243311) (lf 32409243311)) (lf 210303))) (node (node (node (lf 19149321) (lf 27700010038) (lf 19149321) (lf 19149321)) (node (lf 63267503) (lf 15420568410164) (lf 63267503) (lf 63267503)) (node (lf 23374361) (lf 7330463907602452) (lf 23374361) (lf 23374361)) (lf 66973427)) (node (node (lf 11422413333) (lf 17477865592856) (lf 11422413333) (lf 11422413333)) (node (lf 11126790997698604) (lf 15349981936654) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 117443) (lf 9021514951204900) (lf 117443) (lf 117443)) (lf 199555)) (node (node (lf 5298136284355380230) (lf 11840988928030) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 14114132549) (lf 16246165788732) (lf 14114132549) (lf 14114132549)) (node (lf 28628523) (lf 6697973597108272) (lf 28628523) (lf 28628523)) (lf 214357)) (node (node (lf 62225069) (lf 27412961320) (lf 62225069) (lf 62225069)) (node (lf 21274185) (lf 8597924335351816) (lf 21274185) (lf 21274185)) (node (lf 15195757137) (lf 9023445002147920) (lf 15195757137) (lf 15195757137)) (lf 25007256600)))) (node (node (node (node (lf 71303) (lf 26213939230) (lf 71303) (lf 71303)) (node (lf 14914706983) (lf 15416273430572) (lf 14914706983) (lf 14914706983)) (node (lf 15421268400328) (lf 6204150870201358) (lf 15421268400328) (lf 15421268400328)) (lf 6633810030940430384)) (node (node (lf 105099) (lf 15421668114516) (lf 105099) (lf 105099)) (node (lf 8201194005) (lf 7895343110854714) (lf 8201194005) (lf 8201194005)) (node (lf 114331) (lf 9023986704902164) (lf 114331) (lf 114331)) (lf 33355379)) (node (node (lf 49102491) (lf 27400367128) (lf 49102491) (lf 49102491)) (node (lf 50165407) (lf 16795915315236) (lf 50165407) (lf 50165407)) (node (lf 30722629) (lf 6697972254930982) (lf 30722629) (lf 30722629)) (lf 200999)) (node (node (lf 14105727497) (lf 8458289310373918) (lf 14105727497) (lf 14105727497)) (node (lf 8177645701662856) (lf 6624850704607240) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6561189211801688108) (lf 9023578146135088) (lf 6561189211801688108) (lf 6561189211801688108)) (lf 207209))) (node (node (node (lf 70277) (lf 23128206380) (lf 70277) (lf 70277)) (node (lf 23533014671) (lf 8459665578967084) (lf 23533014671) (lf 23533014671)) (node (lf 32939281045) (lf 7331837491841038) (lf 32939281045) (lf 32939281045)) (lf 9023792654438608)) (node (node (lf 27829018247) (lf 14039999593496) (lf 27829018247) (lf 27829018247)) (node (lf 8471737899) (lf 7895482965728332) (lf 8471737899) (lf 8471737899)) (node (lf 59095757) (lf 8596691142857764) (lf 59095757) (lf 59095757)) (lf 130687)) (node (node (lf 7824008685366414) (lf 15420568410136) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 131761) (lf 14526160865322) (lf 131761) (lf 131761)) (node (lf 29150759) (lf 7330466860392490) (lf 29150759) (lf 29150759)) (lf 199987)) (node (node (lf 8245948021818506) (lf 14179586563112) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 53843653) (lf 6626087655197704) (lf 53843653) (lf 53843653)) (node (lf 15195741743) (lf 6909218880781372) (lf 15195741743) (lf 15195741743)) (lf 202101))) (node (node (node (lf 37556871) (lf 42757172) (lf 37556871) (lf 37556871)) (node (lf 6589012521) (lf 7895891256059950) (lf 6589012521) (lf 6589012521)) (node (lf 108231) (lf 6203876797598740) (lf 108231) (lf 108231)) (lf 15733664309)) (node (node (lf 21258761) (lf 34124353560) (lf 21258761) (lf 21258761)) (node (lf 33737762475) (lf 14522662278152) (lf 33737762475) (lf 33737762475)) (node (lf 15491736383696) (lf 6697971986495524) (lf 15491736383696) (lf 15491736383696)) (lf 17347443297)) (node (node (lf 13569905189) (lf 15414394376222) (lf 13569905189) (lf 13569905189)) (node (lf 8036632260609156) (lf 16246162642992) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6489131342348980264) (lf 9020278805920810) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 198981)) (node (node (lf 45438629) (lf 15418152481832) (lf 45438629) (lf 45438629)) (node (lf 28105870991) (lf 8597099701624840) (lf 28105870991) (lf 28105870991)) (node (lf 34288293551) (lf 8389848737566780) (lf 34288293551) (lf 34288293551)) (lf 217471))) (node (node (node (lf 35982468) (lf 34134096950) (lf 35982468) (lf 35982468)) (node (lf 5514450355327091730) (lf 15421642156084) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 56994505) (lf 6626913899537428) (lf 56994505) (lf 56994505)) (lf 126709)) (node (node (lf 28493292676) (lf 13767268129816) (lf 28493292676) (lf 28493292676)) (node (lf 96955) (lf 14522665423892) (lf 96955) (lf 96955)) (node (lf 118467) (lf 9023439096567844) (lf 118467) (lf 118467)) (lf 209815)) (node (node (lf 5299825684776764422) (lf 7893277768440862) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 5912387943877872648) (lf 17620555333692) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65919723) (lf 8316454725253168) (lf 65919723) (lf 65919723)) (lf 213335)) (node (node (lf 8468586027) (lf 16522768597032) (lf 8468586027) (lf 8468586027)) (node (lf 21273161) (lf 7331836686534664) (lf 21273161) (lf 21273161)) (lf 15195755057) (lf 27700010008))))) (node (node (node (node (node (lf 34309) (lf 51181592) (lf 34309) (lf 34309)) (node (lf 14911036967) (lf 34124396584) (lf 14911036967) (lf 14911036967)) (node (lf 29663817) (lf 9021511193108488) (lf 29663817) (lf 29663817)) (lf 15195230801)) (node (node (lf 52499076) (lf 16518895689786) (lf 52499076) (lf 52499076)) (node (lf 25011504274) (lf 32244817972) (lf 25011504274) (lf 25011504274)) (node (lf 63051) (lf 9019451219403796) (lf 63051) (lf 63051)) (lf 131829)) (node (node (lf 41758343) (lf 23386414104) (lf 41758343) (lf 41758343)) (node (lf 8471211551) (lf 14523474927652) (lf 8471211551) (lf 8471211551)) (node (lf 124611) (lf 6696735304340518) (lf 124611) (lf 124611)) (lf 206101)) (node (node (lf 30913938566) (lf 16513910204446) (lf 30913938566) (lf 30913938566)) (node (lf 28104297097) (lf 17622166470718) (lf 28104297097) (lf 28104297097)) (node (lf 62772907) (lf 8386960908909616) (lf 62772907) (lf 62772907)) (lf 215393))) (node (node (node (lf 83595) (lf 25007256616) (lf 83595) (lf 83595)) (node (lf 23802500775) (lf 14591636565036) (lf 23802500775) (lf 23802500775)) (node (lf 43603) (lf 7330463102296078) (lf 43603) (lf 43603)) (lf 32409244369)) (node (node (lf 73231) (lf 30097326147) (lf 73231) (lf 73231)) (node (lf 10844766129644564) (lf 15418159841338) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 104091) (lf 8174203796737060) (lf 104091) (lf 104091)) (lf 65922747)) (node (node (lf 113301) (lf 13768878748696) (lf 113301) (lf 113301)) (node (lf 25684696735) (lf 15348109172774) (lf 25684696735) (lf 25684696735)) (node (lf 61196997) (lf 8386822127777830) (lf 61196997) (lf 61196997)) (lf 197931)) (node (node (lf 5372024291182269986) (lf 15414401744926) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 53843595) (lf 5992631513925640) (lf 53843595) (lf 53843595)) (node (lf 32408717997) (lf 8597929972496434) (lf 32408717997) (lf 32408717997)) (lf 207213))) (node (node (node (lf 84613) (lf 15419380383788) (lf 84613) (lf 84613)) (node (lf 25681546895) (lf 12805191789614) (lf 25681546895) (lf 25681546895)) (node (lf 45639) (lf 8389842563551246) (lf 45639) (lf 45639)) (lf 124531)) (node (node (lf 14179607584394) (lf 17475986537496) (lf 14179607584394) (lf 14179607584394)) (node (lf 5660817894048293914) (lf 8952251086848076) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 49759) (lf 7330466055086116) (lf 49759) (lf 49759)) (lf 6886012573489609790)) (node (node (lf 18979) (lf 15421642156056) (lf 18979) (lf 18979)) (node (lf 104131) (lf 16247771682858) (lf 104131) (lf 104131)) (node (lf 61198023) (lf 6626916852327466) (lf 61198023) (lf 61198023)) (lf 213303)) (node (node (lf 14642600491) (lf 14182440) (lf 14642600491) (lf 14642600491)) (node (lf 31867640517) (lf 6204150064894984) (lf 31867640517) (lf 31867640517)) (node (lf 6597710796861000750) (lf 9020281221839932) (lf 6597710796861000750) (lf 6597710796861000750)) (lf 199555))) (node (node (node (lf 43851399) (lf 30107549748) (lf 43851399) (lf 43851399)) (node (lf 12868137) (lf 8953346571952174) (lf 12868137) (lf 12868137)) (node (lf 126663) (lf 6274520420209684) (lf 126663) (lf 126663)) (lf 64342741)) (node (node (lf 39660179) (lf 13766999693336) (lf 39660179) (lf 39660179)) (node (lf 8809037429298330) (lf 15352396292104) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 54885) (lf 8386821859342372) (lf 54885) (lf 54885)) (lf 67501793)) (node (node (lf 5263726381305709572) (lf 11840970577950) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 60658375) (lf 17622163324978) (lf 60658375) (lf 60658375)) (node (lf 63296229) (lf 9023439901874218) (lf 63296229) (lf 63296229)) (lf 211273)) (node (node (lf 46488229) (lf 15420031537192) (lf 46488229) (lf 46488229)) (node (lf 7825252091006094) (lf 9019449608791048) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8460704723606702) (lf 9023579756747836) (lf 8460704723606702) (lf 8460704723606702)) (lf 42749976)))) (node (node (node (node (lf 34323) (lf 13425303909406) (lf 34323) (lf 34323)) (node (lf 8468059687) (lf 7048854711065644) (lf 8468059687) (lf 8468059687)) (node (lf 30253883081) (lf 5851894829828110) (lf 30253883081) (lf 30253883081)) (lf 15195218481)) (node (node (lf 87691) (lf 16520106008652) (lf 87691) (lf 87691)) (node (lf 16655124874386) (lf 17479744648246) (lf 16655124874386) (lf 16655124874386)) (node (lf 114397) (lf 8316450967156756) (lf 114397) (lf 114397)) (lf 131817)) (node (node (lf 15482395) (lf 27400366104) (lf 15482395) (lf 15482395)) (node (lf 17062196767) (lf 14525085546532) (lf 17062196767) (lf 17062196767)) (node (lf 117349) (lf 6697147621204006) (lf 117349) (lf 117349)) (lf 198949)) (node (node (lf 14103629349) (lf 16513910205470) (lf 14103629349) (lf 14103629349)) (node (lf 31327621769) (lf 5991119685426184) (lf 31327621769) (lf 31327621769)) (node (lf 16805844525) (lf 8388197859500080) (lf 16805844525) (lf 16805844525)) (lf 221537))) (node (node (node (lf 6836920372497540) (lf 30115938344) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 25682075303) (lf 7894104281216044) (lf 25682075303) (lf 25682075303)) (node (lf 124627) (lf 6909075267811342) (lf 124627) (lf 124627)) (lf 34557254377)) (node (node (lf 20733455) (lf 32263436400) (lf 20733455) (lf 20733455)) (node (lf 15988452903) (lf 7262026287585352) (lf 15988452903) (lf 15988452903)) (node (lf 25475669) (lf 6204153822991396) (lf 25475669) (lf 25475669)) (lf 17346914925)) (node (node (lf 16530959) (lf 16517668303896) (lf 16530959) (lf 16530959)) (node (lf 97981) (lf 14523476500522) (lf 97981) (lf 97981)) (node (lf 62245541) (lf 8386959566732326) (lf 62245541) (lf 62245541)) (lf 208171)) (node (node (lf 25144679083) (lf 17475986585630) (lf 25144679083) (lf 25144679083)) (node (lf 105037) (lf 7329637663262728) (lf 105037) (lf 105037)) (node (lf 8460567284127916) (lf 8598067411450930) (lf 8460567284127916) (lf 8460567284127916)) (lf 203119))) (node (node (node (lf 51726981) (lf 23396640814) (lf 51726981) (lf 51726981)) (node (lf 6697148857535630) (lf 8457054507267118) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 60951) (lf 6274108103346196) (lf 60951) (lf 60951)) (lf 64349875)) (node (node (lf 12852745) (lf 14176280) (lf 12852745) (lf 12852745)) (node (lf 33738290867) (lf 8952252160589908) (lf 33738290867) (lf 33738290867)) (node (lf 115423) (lf 9019315927932964) (lf 115423) (lf 115423)) (lf 9024756340350174)) (node (node (lf 84643) (lf 17484844941336) (lf 84643) (lf 84643)) (node (lf 5840189336398889988) (lf 16797527500842) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64868007) (lf 6909079025907754) (lf 64868007) (lf 64868007)) (lf 220471)) (node (node (lf 8200149541) (lf 32532520) (lf 8200149541) (lf 8200149541)) (node (lf 8318658068976836) (lf 6274931126460424) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32409245359) (lf 8387374836385852) (lf 32409245359) (lf 32409245359)) (lf 213919))) (node (node (node (lf 70153) (lf 42793012) (lf 70153) (lf 70153)) (node (lf 10703752285149224) (lf 15418152481844) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 111193) (lf 9018901463585812) (lf 111193) (lf 111193)) (lf 126707)) (node (node (lf 7400970914441363) (lf 15416273426456) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16793237037) (lf 15347297571854) (lf 16793237037) (lf 16793237037)) (node (lf 118501) (lf 8598065532402724) (lf 118501) (lf 118501)) (lf 131825)) (node (node (lf 15691169481860) (lf 7259821627168798) (lf 15691169481860) (lf 15691169481860)) (node (lf 60657287) (lf 15352409923644) (lf 60657287) (lf 60657287)) (node (lf 16524007557320) (lf 8315767530480688) (lf 16524007557320) (lf 16524007557320)) (lf 210255)) (node (node (lf 62218925) (lf 14183613110312) (lf 62218925) (lf 62218925)) (node (lf 107089) (lf 8175711867140104) (lf 107089) (lf 107089)) (node (lf 123505) (lf 8319482677219408) (lf 123505) (lf 123505)) (lf 26218093592)))) (node (node (node (node (lf 75397) (lf 15419376713758) (lf 75397) (lf 75397)) (node (lf 14914706987) (lf 11980306930732) (lf 14914706987) (lf 14914706987)) (node (lf 32401365705) (lf 5992769758186510) (lf 32401365705) (lf 32401365705)) (lf 17343750705)) (node (node (lf 44906123) (lf 16520374444110) (lf 44906123) (lf 44906123)) (node (lf 7126927893) (lf 16522768597046) (lf 7126927893) (lf 7126927893)) (node (lf 113307) (lf 8599300335509524) (lf 113307) (lf 113307)) (lf 33356411)) (node (node (lf 95899) (lf 32532504) (lf 95899) (lf 95899)) (node (lf 17062190623) (lf 15972892200996) (lf 17062190623) (lf 17062190623)) (node (lf 27576869) (lf 9019316196368422) (lf 27576869) (lf 27576869)) (lf 207141)) (node (node (lf 6587435529) (lf 12803061609502) (lf 6587435529) (lf 6587435529)) (node (lf 8177095005538440) (lf 7328125834763272) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16805829165) (lf 8390122004863024) (lf 16805829165) (lf 16805829165)) (lf 199017))) (node (node (node (lf 9710085) (lf 13423696960556) (lf 9710085) (lf 9710085)) (node (lf 32128197295) (lf 7895890987624492) (lf 32128197295) (lf 32128197295)) (node (lf 6128983214411523140) (lf 8386818906552334) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 34557254321)) (node (node (lf 27829018251) (lf 21220047896) (lf 27829018251) (lf 27829018251)) (node (lf 10915272581729302) (lf 8950876160432200) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 32815701) (lf 7330053738222628) (lf 32815701) (lf 32815701)) (lf 6849983639570143324)) (node (node (lf 15281266963606) (lf 15420031537176) (lf 15281266963606) (lf 15281266963606)) (node (lf 67468977) (lf 15349720840234) (lf 67468977) (lf 67468977)) (node (lf 118375) (lf 6274935689863210) (lf 118375) (lf 118375)) (lf 203057)) (node (node (lf 6556273527833738) (lf 12805191785512) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 11688645605233732) (lf 8596275067897864) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 122479) (lf 8601228507404338) (lf 122479) (lf 122479)) (lf 216433))) (node (node (node (lf 18616839) (lf 15416559452206) (lf 18616839) (lf 18616839)) (node (lf 8386960926002318) (lf 8458291457857582) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 111303) (lf 8314801699702804) (lf 111303) (lf 111303)) (lf 125557)) (node (node (lf 21258767) (lf 30089957400) (lf 21258767) (lf 21258767)) (node (lf 25684694683) (lf 17484844955744) (lf 25684694683) (lf 25684694683)) (node (lf 115297) (lf 8315765919867940) (lf 115297) (lf 115297)) (lf 8989227831901374)) (node (node (lf 84517) (lf 11978407432222) (lf 84517) (lf 84517)) (node (lf 30791801541) (lf 12942908880944) (lf 30791801541) (lf 30791801541)) (node (lf 15194165801) (lf 8386822664648746) (lf 15194165801) (lf 15194165801)) (lf 203071)) (node (node (lf 23801976485) (lf 30089964584) (lf 23801976485) (lf 23801976485)) (node (lf 6020685853485732878) (lf 7330462296989704) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288819919) (lf 8388199470112828) (lf 34288819919) (lf 34288819919)) (lf 211867))) (node (node (node (lf 19157513) (lf 30107549750) (lf 19157513) (lf 19157513)) (node (lf 63267501) (lf 27412961332) (lf 63267501) (lf 63267501)) (node (lf 25473609) (lf 8315626333429780) (lf 25473609) (lf 25473609)) (lf 66973415)) (node (node (lf 9716666117399556) (lf 23367539736) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 11126790997698604) (lf 16385203297294) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 117411) (lf 8319476771639332) (lf 117411) (lf 117411)) (lf 201987)) (node (node (lf 5299825684777029154) (lf 11978409008158) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 10890807817) (lf 16247776401468) (lf 10890807817) (lf 10890807817)) (node (lf 29152811) (lf 6909079831214128) (lf 29152811) (lf 29152811)) (lf 218453)) (node (node (lf 8316454742348964) (lf 17482160576552) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 15192072783) (lf 9020136803563528) (lf 15192072783) (lf 15192072783)) (node (lf 15195757105) (lf 8390129521055848) (lf 15195757105) (lf 15195757105)) (lf 26221245464)))) (node (node (node (node (lf 75399) (lf 17480961031198) (lf 75399) (lf 75399)) (node (lf 14910508559) (lf 16515789252652) (lf 14910508559) (lf 14910508559)) (node (lf 16520780028104) (lf 6626363338413070) (lf 16520780028104) (lf 16520780028104)) (lf 32409246441)) (node (node (lf 88709) (lf 16522781974624) (lf 88709) (lf 88709)) (node (lf 15719492133) (lf 7895480549809210) (lf 15719492133) (lf 15719492133)) (node (lf 108235) (lf 5992772710976548) (lf 108235) (lf 108235)) (lf 33355323)) (node (node (lf 49100435) (lf 28476206104) (lf 49100435) (lf 49100435)) (node (lf 66944699) (lf 16797525927972) (lf 66944699) (lf 66944699)) (node (lf 30722597) (lf 6909078489036838) (lf 30722597) (lf 30722597)) (lf 202023)) (node (node (lf 10417878186084360) (lf 14040012199966) (lf 10417878186084360) (lf 10417878186084360)) (node (lf 20748875) (lf 7328538151626760) (lf 20748875) (lf 20748875)) (node (lf 6561611424266754092) (lf 9023990462998576) (lf 6561611424266754092) (lf 6561611424266754092)) (lf 209257))) (node (node (node (lf 39129733) (lf 26217573420) (lf 39129733) (lf 39129733)) (node (lf 32123999911) (lf 15416280793132) (lf 32123999911) (lf 32123999911)) (node (lf 8600134121530564) (lf 8387368662370318) (lf 8600134121530564) (lf 8600134121530564)) (lf 9023792654438576)) (node (node (lf 27829026447) (lf 14589757504536) (lf 27829026447) (lf 27829026447)) (node (lf 8202774059) (lf 8458432923343948) (lf 8202774059) (lf 8202774059)) (node (lf 115421) (lf 9018903611069476) (lf 115421) (lf 115421)) (lf 17347436095)) (node (node (lf 15897) (lf 16520084232216) (lf 15897) (lf 15897)) (node (lf 34409642160) (lf 14527771484202) (lf 34409642160) (lf 34409642160)) (node (lf 31247911) (lf 8174891796815914) (lf 31247911) (lf 31247911)) (lf 202035)) (node (node (lf 8245948290253962) (lf 15416541862952) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 62233291) (lf 7329775102217224) (lf 62233291) (lf 62233291)) (node (lf 17074804271) (lf 7331431348993084) (lf 17074804271) (lf 17074804271)) (lf 205173))) (node (node (node (lf 39654023) (lf 25007256628) (lf 39654023) (lf 39654023)) (node (lf 12869165) (lf 8459665847402542) (lf 12869165) (lf 12869165)) (node (lf 126675) (lf 6274245542300692) (lf 126675) (lf 126675)) (lf 16807930421)) (node (node (lf 41521) (lf 11980286482456) (lf 41521) (lf 41521)) (node (lf 6697975103968410) (lf 15348101308424) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 17622443342040) (lf 6909078220601380) (lf 17622443342040) (lf 17622443342040)) (lf 17347437153)) (node (node (lf 5262036981152760836) (lf 16513910198302) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8036632797480068) (lf 16247773255728) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 12674084653010984) (lf 8317828309491754) (lf 12674084653010984) (lf 12674084653010984)) (lf 200005)) (node (node (lf 31855040165) (lf 24997033000) (lf 31855040165) (lf 31855040165)) (node (lf 32132931215) (lf 9019312169836552) (lf 32132931215) (lf 32132931215)) (node (lf 34288291503) (lf 9023167439884348) (lf 34288291503) (lf 34288291503)) (lf 219519))) (node (node (node (lf 26879528068) (lf 14044994508858) (lf 26879528068) (lf 26879528068)) (node (lf 5516420955310679586) (lf 28486707252) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 111317) (lf 6697282644239380) (lf 111317) (lf 111317)) (lf 67497705)) (node (node (lf 77335) (lf 14042147085336) (lf 77335) (lf 77335)) (node (lf 49641133) (lf 17622155460628) (lf 49641133) (lf 49641133)) (node (lf 118435) (lf 9023988852385828) (lf 118435) (lf 118435)) (lf 222127)) (node (node (lf 31050256007) (lf 8456227726056478) (lf 31050256007) (lf 31050256007)) (node (lf 5912387943877871624) (lf 17617452580412) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62248651) (lf 8386823469955120) (lf 62248651) (lf 62248651)) (lf 210267)) (node (node (lf 6589011471) (lf 30097326120) (lf 6589011471) (lf 6589011471)) (node (lf 25469517) (lf 8177086256685064) (lf 25469517) (lf 25469517)) (lf 17343766097) (lf 28505319448))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e38e1e3e097da3839d7a70edc3a0b15d7b37f975e28f9d7a6024e0f0aa8dfe5d783820e183a25e598020478e0d75ecdfe5d79d1f28b9ce173ecdfe5d79c3b01b9cc93e0c2aa37f975e0a385d20e793666028c9e70e980228d8f820b05c3b0aa8c9e37f975e0a3887a0af8f836fd9c4d21eca5637f975e018807601b97fa5cf868621e8f814d9c28e28f853e0b043c75df97ae0aa8dfe5d783c614385162798a02327980a7608dfe5d78a3e15c8e4e0a39c3a5e5859a5f6853e0b08e223898f923e18e6a3aa84de4d98bde60083ca2d65c3b3938e360d3834a27480120bc536715c8dfe5d7828e7318f7f5e5859a74797d90f1ce4e5df97ae0aa8dfe5d7828e012802e01681c607681d6074973e01b936675e85122798a023238ca63288c9e6028a3e15182ca3898e2a3e18f623d28e0a3df9d86762837a73e97da0f1980207b8dfe5d78a3e57295ce219886a5fe86ba1af9c3a1d797fe3048b3973ecdfe5d7854628f9d8e6008d6a73e8b3d763cdfe5d7854601b95ca57381ee219886a5fe87761af5d8b37f975e01b828e1518a3e0b28e2a3d88e0a3938e365eb9796751834e0d48a7629e801204497fe60182ea5cb9d8a76383ee73781ed763cdfe5d7806e0a3854628f82ca3888f9239a83ea60084de3068d1e6035d8b573941212697f2183826e4b25d8737f975e0e083860de979575ecdfe5d79d7a760c39e0e19c6175ec57237f975e5cf806e0a3834e5e5859a5f69c4e17982bd4d9cdfe5d781d25cf806e3938e365df97ae0a389ce27482ee0bc801202c972e4d985724e4979616697da713839e0b285e73898f863aa85e54e4c28e0e183494d9cae237f975e074973e07581da01282aa5738512327980a1519d7a60093664e49d7e5e58aee601849a5fc860e09b92b175ecae22ba9d7a0df979575fc3ca0de5d7b2ba8ae65e5848a6015d7700f850d75cc8fa2365d6f3289d6b34988d9759cc3e2b75d633449809757c0da0c35d5b0a88c9e33e851600f81d60c39d572a888d9754c09a70b5d4f0a88dfe5d797da713852214f97c66028c9e6fd5d4b04581813cdcf863cd5d470a58e3639382f20048351750ce5637c819174fcaee6015d3b2808bc972bc47a0339cad74dc4161375d332c08b5974bcc9e6025d2b2978b59749cb0e0a7812612283ba0dd5d237479809099c2660605d1f35a85ed746c2920fc82ee0bc855202c97f2120972d745ca722fe8ab5744cb122555d0f3e18f49742c3827255d07069972d737c86621a97fa6ffc6863e0c7961af4e171a08a3a21a86a11e3c29e6ff47771e387762554dff0239cdd37dcdfe3854cc733181ee37d8f8173eccc61d79cf9740cae629c9d010b6c29e0b65d032cd89da3d08f8e3c842db29482d9737dcaa0a782da2948a5e5ff9cde3778c89737dcd260282d25f6980235a9caa5eb8c12737950d73fca5e346c29e0b64cff2a4830e03580da3468cfe2365cfb219886a1af97f90f8c6861af42d30a7808e0f882d173dc0ce0c25cf33e48e6973bc3020c1803a27c837d733c29e7335ceb343980d2dac29e2da451b074851937ecdfa3d45ce73e38e35729c29e0e09ca5738cd125ff5cdf0a79cce734980a71f829e27983e25f6852a15097c6736dbf65cf5cd70a7809e29a82d9734c29e2999ccf02382d937acdea38d5ccb092973d37ccdf238f5c637189795731caea0d35cc32d59cbf2be8afe2555cbb38d8f8e3995cb737c8f362ad4e0f1668e0d37acdea3cb8ab572cc02600a9caf0c289f20dd5cab0f39c7d729c08e0b45ca331b8b59727c22e1715c9b2999c950b7c29e0b75c970a7808e0b74e0f2c0837937dcdf638342d70a78a520b55c933e38e4d723ce3a3e48e79722c24a5f65c872618885720cf863b0451b327851971fc08e71d5c7b114836d71dc29e0b45c2b0a7809e70a5c733d29c6f3e18e2571aca3601b82cd719cb1604c8379718c59a5f65c5f37c8f2a2765c5b2c38375715ce4e3e38f412dac50e144802e27982dd2d8cb622788b69064c29602c84220bc418f063803a0645c4f5d797da14e973d557dc4e55795661f89571557c8021fd955d714c2aa089822e1465c4f20387fa1fa957d712c0aa29d82f1711c1262c0837d710d1be50481ea50857635df97ae0fd97955d0c3260c597615cdd7365d0852e5db573714d85325cd5c3f08882691f5c9a21f55c3b1c487022365c372c38bcd70ccb120dd473b3548d4e286423708d805d0bdca760bd472f1ce88ae1cb5c2f1a1887a29886bd70aca6a0b74ee72c28b06255422b089822a0174ac33e78ee52afcac22728abd709cf9e3c247571d587d9708c9a21b2874620587cd1f5c6ca1f55c1f3528da5706c7461e74bd72c3837d2f4cbd627c8bd1170c36e0dd822e2c48b1625545a3168812e0de45bf170895216f5c1729c8aee2e45c131258311703c23a09b5c0b13d8569701c20207a8219700c22209b412360198022fb97ad046c11a04889556ffc0960b75bfb0a5842e15e834d6fdc1d21455bf30a382c5) (ReplayFast.packedGroup 6 0x5df459f1658dfe5d7828e1678f8639593665eb83165df84921238f79167c59600197c637f975e3898f2a75e859e117846e5df98060c78aee29e97fe758828e14c8c9273682cd167dd7a39f8e261658dfe5d797ae0cc97fe00197c637f975e0a38d12602853232482ce002806e141973e15f9c89165c0065f18dfe5d7828e165977e1178476124848e5eb9796601972e0e18aee3b18e563978f863ac8e263d482be14c980a747806300197c637f975e0af8532602852e5cf828e0b1806201d887a5fe98020489c2e1d78b39165c59673297d9165c5965e580065f18dfe5d785220e4859d732c0065f18dfe5d79cde1678cc314b9cc9167c5965e58dfe5d782be3308e1e5cb8f8e126859e6015cdf165979637f975e0e186625eb5cdb00389d9165c0065f18dfe5d782a611484865eb980629e9d1a38d8f8e3879cda0e783a25f698021659c79736c0065f18dfe5d782be148865e5f65c7b2c0811e75f5c6b73c8e21718c3ea713ca562d9412f04b89556fec11e71e536711b9d3e4d94e0f0aa8e0d4d9cdfe5d7828e0fc846a0d481125cb43d70fc844e0f597951ddc90a23642bf37f975e0a387760af9cfa5f652ef2808b593dfdc6a732451b0aa8519167caee1674f7b601972e3b1caee10c81120d44eab1188cc72a49cf51ddcdfe5d7828e1dd4cc302c84220a38cc20bc89ca27482c23b185ed330c28e38d8e3a3e38f923878e520b089ce17b47770b093660af8a36602887a6004633074850f0aa850d17cca862f245ef04484220d4459f1098a7a751459304987750f5cdfe5d783920a39bfa0d2980604484725cb435727482f909ec11e05241db0978631001c5f237f975e164980200183aa0e59c61001c5926008dfe5d781da3e0980a28f85f215c827a0a38cc60f597da17b8d6a1678592600827a33183b25e58aea0768f8260283d65f68d6a17b8dfe5d78a3e17c85720aa828e001806e0d5973e3959bf63e18c8e3de8cc1331c59260081da3e0980a37f975e331806e5cf824a5f685ee35a9441331c1da3e0980a37f975e33185ee7634cc7164980237f975e0768f826028a3e17c85720a382ce3898f863aa8f7e3878f8e39385926008dfe5d785f215c827a0aa828e7318cc619997f13b1dc92387459317c8ec608b85913e0c2aa3278515331c42a1078cc65cb80ce5df4ec70768e2b0aa8ca6145459357295ce1428591382cf023b147771158375164c27a0f7859117bc2aa37f975e14f9d2e14545eb2918b55179dce6387459f0b38e263e18eaa17b459307682aa14581ef2798a022d941db17c8dfe5d795ca573804a00b81da07b838217997da166859e5e583961649801179c38217c8dfe5d795ca57383920ea979660085ba164c14a142c77e1e6895507bcdfe074973e17c850a071857216497da71385ea60085e66028a5637f975e01b828e07b45e737f975e01b828e28f85e60b345eb0748dfe1649c4e5f6973e17c85725d7828e71a8e263e18eaa74881d237f8592713975e0a3973e71a8e263e18eaa5f685f215c8d0e6038d6617a459337f975e074973e01b85f214281da00f857209e82aa0a395ca5739d7a166859216797965fc8cc6382854660287766009cc63958f8638982c63448d165ff9d5a0c7977d1ddc3da2958cd2345898622089561dd8afe2d94e0b37f975e0a382ce3878f8e3939cc60d3834a6008aee04483da601972e11c9411331c3f210783025df45f33e0827a19c867a60397da0aa8dfe5d785121438c8e32781c607681d2602973e7138a3e358806e17c8cc51dec77a25541ef334886607b8e0a3d88e2a75e82cd3e0c27a0aa8dfe5d78cfe5e583923e04cff33f8f8319c97d933fcdfe5d783aa600811e2c08cfd1afc0b20be45f3016802e01295ca573886621a97fa1af85f25e546bf0ec8cfe71989e22c486be1e4895517cc86a5fe8dfe5d7828e28f806e0b38e263e18eaa3d28f82296980235a85f13e0c86a5fe8866016802e37f975e28f86be737875e6008d6a2cfcaea2cf4cff0ec8379104cbe274043c71a0886a1a7427b5eb8dfe5d7827a0c5977e0aa83325ff8a920c380d6036803e57295ce75b851509ed7ae0aa83c675d857209e979633f830e37f975e27d8a9a2a498065ff8a2e1044cff15c80ce0c4972e3278f82602427b5eb83c675d827a0fc82aa37f975e57295ce11f859a60197da0e79d822fe8c025ff8cfe603427b0aa827a0c48301104c2aa37f975e0a383861008aee0d38e563e18e260b1806e73643130aa803e145427b15c82aa57389f6327831260280d6033972e3e0979616685aa16d9d4e5fc827a104825e4bb4f8337f975e28f828e0ff8386044834a3958f863898f820b09d8f5f685467325d8b0aa89f2280831200f851d75dc2aa7639d767625d8f0aa89f61445d8b0f182aa0c35bfb2bb9bf9761c3c20de5d833e097633889cf21374e0f00e804a0c489f614743c75eb82aa5df83c60fc840a5d8840e101972e60197f20498b0e16a837d0f1d7ae37f975e0a383c6)) (q (ReplayFast.packedGroup 6 0x269864a7004f173518d422864eeb2178d4232a4eaf10c9afd36bc9a6352865636b4887215888521fc6a621f4e9f2918b593a0c85621f4e7f3c68f15048caf630f8121196c9a61968bb236a410f08386d2236410b042802604344ff2b384fd39eca862919d6539dcbba2ef8a19292ca4a3344e5b2e58ba22864e532dd8d89393c5a24d8828a4644e433ad8e9d168c99e24185a138fcb020dd4e373eb8fa9389cada3224e1b08e89aa70385c60828515384cd0e19f4cff2658cda18a8d85167c99e23f89761674cc31829b612a8c97e26f4a271b28735275cf9e3e649cf3ba8d723e28fa121ec4f615345a325f859f37889bd165cf9a3e78fb1141cd4a33889a6374863e36845037098f9913fcce22698ac62868d462e58d9d13ec8563338ee628643db3c68e190f5cd2e35c42c701d82c50d5c9821a988810d3c11e11f9c590bdcb0e2f242bf2898ab5072cf82327805a28640630a88aa2757401b3399d55005ca0a27c80c20c2400b00197c637f975e0a395ca573800a5eb806200583820e183a20e7979660097da0a98b0271e85a2169850a092973e01b852e072801a0af82ca3878f8e39d85063249c4e60242bf57395ca00297ae37f975e00583a260083865e5839e5f683820a98b021689c7a169850a2878b65006c00a5eb8dfe5d780160e898020cc97fe0e095ce57283865e5839e5f682a62c085a271e85a61428a462d94017018800a5eb83f200197c637f975e0a382f6005977e0d597fe0cc82be3878f8e3938e760d3850600693920f5434f0bd800a5eb8dfe5d783565ff83320af8e223e48e6a3878f8e39380165df80620fc828e275834e5e5847e6018bfa13743d75e5847a741435b3c68e110d5c2f6005977e2a4800a5eb82a20c380ce74142f700197c637f975e1488cc25f6401700297ae37f975e0c580065f185965fc855201883f20a382be3878f8e38d8e760ba801613e41db27289ce2e341232918b5d018c5965fc80065f185825e5806211f82a615d97da15c800a5eb83f237f975e71e980204883a20768e223e48e6a13797ae37f975e0a99c7a60083a204883c20bd943e19d8c81076c00a5eb8dfe5d785965fc80065f185825e582a615c9c7a60083a215d97da0a381da3df82f75eb8dfe5d783325ff80065f1853275841db00297ae37f975e16597f200197c616097960a9857271e98020e88a3615d97da0a39c39018c5965fc80065f185825e582a615d97da15c800a5eb83f237f975e0a3977e1548316076972e122980629e82ee38d8f8e3d08e1e71e801e6008ae228d83a201841db00280065f185965fc85765f685825e5857205384ae036cb0e007c2a60479d85002c5965fc83f200197c637f975e0a381da602853228f8c92007857216097960a98456113845a5cb977e60180b21548a7a0be8e3638e8f8e3e48e1e39e85020028cfe0b3401f00197c6076980a3248dfe5d78a3e14c83f20a395ca57383d65e583565df82a211984620bd98065cb81120d68e563e18e7e3ca850600789da29b8a720c397fe03680d63419d690d5c3d65e580065f181da6028c9237f975e14c85965fc83f20a3855213f8e823d88e4239683565cb84726018aee29e859d0d5c11202c83560d643d700197c6076980a3248dfe5d7853216597f20fc828e115844e116972e5df980615480b229e84fe72382f90d2c3b674c41db37f975e0d29d1e076434b16597f20fc80065f18dfe5d7828e2b889d20bd977e15483da601845a11c83d65e5972e600858202c81122958c4a0be8e3a3e48e520d286bf0e08b590f6cae22bb8ae65e598020ed8a5613a8b590bdc44e1199d3e5e541db07682f660184665df8a7673842f729c9ce1076c1da60083d60bd98050f5c5965fc83f200197c637f975e0a3845a11984725e5977e5cb83da15480b23958df20be42f7076980216597f20fc80065f18dfe5d7828e0f58f9239483da5e58456113972e5df80b215482fa38f8f863d782f50f6c28e160839673143d7076980216597f20fc8f5a0bdcd0e6038d7e2f98b8d076c5965fc83f200197c637f975e0a3887a29581da5ff83d65f683da0bd979616086be5df846611898065cb81120d68e523e48f5a73a8c6f35f8bf22e346bf16597f200197c607697fe21e83d65f683f237f975e0a385520c782ee38d8f8e3878cc20b242f716597f20fc80065f18dfe5d7828e115844e1168b025cb977e6018b5a02c85520c78bde31b82f6603866338f8d7e3e18f5e2e343d716597f200197c637f975e0a385220f583925e58456113972e5df80b2154831e0bd85e60b241db21e85965fc83f200197c637f975e0a386625f685760f583925e58456113972e5df80b215482fa38f8f863ab81d90f5c0065f18dfe5d7852216597f215d83f20a382ce3878f8e38d8e4e0d383d65e5977e11585521af972d198c3da3198a562d68afa2d895ca5738246142459f0be80120d6459737f975e165979616783865eb839219897d9165c59637f975e11484765eb8316) (ReplayFast.packedGroup 6 0x17e82553a2c60a0d19ab9153c84e3a2854d77dcb2e35d487b3a2887977cc8b65e1532f4cb92620a0954d77bc3860e8839e6aa5deb0e483966be5cc70099cc5779c0964c5ca660b752f377992f218b861a4c552f34bc861e5235de74cc861218a92f5778cb766f65333188860a1899331777d29e09f9351026c09a0f84a8f2088c852a2ca8e2a288d94c1c95e213521f4c1827e4875ddb4a5827e4d25dd74a982824d65dd30a583860b15da70e4839e6a24f7f7699dd23df9b51774c52a14c99d5769d9fe7699bd1773c28a48c4fab3ea898d772d24209f9319771d32609f9259390ce423bc5dc34c29dbf09f922576ed22e09f931176dce7e2635db33288da976bcc9e36a5dab1719bf616f49c320989c138fc3ca38f5da71489b75768c35e1724fc302281f93adce423f04e8b3ad8e8920cc832270487b1768879767c1ea6425d9b38d9c39765cdfa2ce5d932ec89013eacfaa3c15d8f00a80fd761c4ca2dd8c35760c1260174f270498f2575fc7ce70d5d2b2c09d2975ec11e0dd5d770309c8575bc516012802e0525d6b1a38955759cbae1f25d6332f8d71757c6462f08901756ca863c54d8b1868d89755cf163675d4f2959d472bd8a1935ccd3635c5d3f1198bcd74cc98a2555d2f74b91da23c946d74bc8ea23891dd3b2ceca38c5d2329686b5747c97e5e1491b34d89191acc6ca1f2417302486b1059c16605c805d21cc0ce21c5c1b2069c19746cce23675d0f3368995741cee23c45d031b2884173ece363b78d2e2dc8d8222687b173dc2020865cf302486b5716cca636a4d6f7168d6d73bc1160525ceb235826d738c96e07a8cbe2135cb302180fd72bc0ba03f5c4b1959c2f3528da1362cb763625c1334b8d81243c90e3604b9b04681491d4c7522e687c9701cd5216447c33b987c21d65bfb2958b595d0c20a017499734b89953ebcb2230c4f9f3bf8ab53e4c20a0774f8f29386b53e1c73e1ea4d8f2dd86263634e5334b8e513ddc6ca1c94f7303188d91abc6ae3a04f672958a5a34a88ce1c944fb33284f9170c2a61704f573369c2d13fcdca13f41cb0aa81c931bca7231b4f4723a9c050b1ca420b1410f26a810d3cfc2a673b4f270a99cad3c8c3b26fe45ef0a485ed364c3225d04d870ca9c4926dc2a672c42eb0a482e921cc2a270442f30a482f10bec2920be42ef0a482ed0d4c2960d4469b1a086991a7c6821a746a31a086a10b0c28e0b042cf0a382cd213c84e21c486f213886d263c98e26d49972658d85098c99a0984d8b2658d89360c99636049932658d911ecc9921ec47ab26487a91ebc9921eb42cb0a382c9008cf860084def3e48ded3afcf923af4e233e48e213c0cf923d14e4b3dc8e49325cf9e3254ed73e78ed53a1cf9e3a1491b3eb89193acceb23d94eff3ac8f3d3b2ceb23b24e033c08e01276cf8e2764efb3e38f55325cf7632549db3c889d937bcf26276491b3bf8919228cefa228402337b80214d9c98e4d95cdf16a8372280836e012851d711cc9e075851521fc8fa260887d363c9963634e1701c8e15331c2a23314ec70a58ec5164c2a61645c3f0a89cf50d3c2a60d35c3326a9c3d707c2a67115bf70a99c315f1c9a6707475726887552f5c2a62f546bb1a186b932ac85e32a41df21881dd0c3c2a20c3436f0a9836d270c99e270430b0a883090c1c2a20c143030a88301222c856222488321588811d6c68e1d646b31a186b11adc6861ad47cf26887cd271c99e271437f0a9837d0dcc2a60dc437b0a983790ddc2a60dd47d326887d11f2c9a21f247db26887d9367c9a63674da72698da5001c0065f1451f0aa851d145c2aa14545130aa851136ac2aa6fd427726a827509ac9aa09a426f26a826d368c9a636849032698da920ac90220a4eeb33a8ee971ec2a671e4eab0a88ea9719c2a671949bf25f899e24089bd736cdb22a85ccb267890626f5c0326a9c01731c03e07e5c8f2b68d29722c23a193827326a8271721c07a03e4f1b26886ca2364ddb1c188d920ac99e20a4837267890a37688353b0dd0e3b04edb3e98f1a3b65c5b3ad8fa53e2ca522b749bb0b99a5520dc836271482b25e882a26e4ed33e28ed13eacfae2658faa3615c4f13d9ad570ecd3e26586123368d855e1c99e26f4eef1b186f93adcf1a3bb4e073ad8e055dad8125da831e5e14edf3eb8edd38fc2a638f5c2f18997fd709ce363da5c0f34a8eea13f456f225889215b487f215887d0d5c8560d54f6f3dc8f6d603cce62b18d29602da366988532652580726a9c0d5ffc2e615b4e633dc8e6135cc5da35c57fb24a892e17157f31ef818d5ebc58e3a38ea33e78ea15e5c84e1a5886d33fcd2e33f577f01e81495d7cbba573573f045805d3bdcfae3bd88a1573ccea33b8a19572c8567214ee33dc8ee14e4c9aa1959c0d394c99618b8e514d9c8ee20189b54d8c85e25551932a48add3e8c1660174aa326789062a84f9b26a863a7034f7f14f99b53dec56a3a4cf8a3a44f633398cde2864f53269864a368895209b4f2b))) (q (q (ReplayFast.packedGroup 6 0x35589555ecdbde6c58bee6f857832f287d942dc28609f90012decb7a2dc90b55d2d81269a831a67c4d935d297b2364994e0cb978116bc5ae2555f6738f867d7d6deb20fb5a231a3868a75957b35d297b2664831a6885d9f7d69d9d7d8d03a0a0900d220c8fe2205f5f216805a1a2804608488d97d6cdc22869f470a2900d767ca1a76790d17b0cb5a1778b266aa5d9f7d68a1a7d18672016851e442866600d8d1a36c8686011830e41790f213d9ec24568ce24549d9e36885da23f892a68c99a23a0831e3449b457d1c5067d15f5b2868036016804614590d2346905e0c390f27d690b20b984c6685994213d82b2148910a42385f66865f5b4348db21a1915236d915a3388506191910a368867e13d892a7679f5723f824a2205d9f45490024348036016913a33481fa32f9d9d7d2c63619f58bf638989e0c598bd7d1d15a7b0cdb64545bff09f902d59bcdca7464faf7af8b562be8d9d3ddc8e22634d6f25b8d6e21349172008fad194c8223dd458b1949c2d161c58a2458585598c4d62c98c31584c1262c39ec1582d612598966e0e79609598c38a7d256135ac96120e4966138fc11e38f863671e56cb4ba91e60a0947d5afc02600e814958ddf4658d839e0ea96bd58dd6120e99635547c0922969bfd4c8d6465c0839e5b24bab2ea8b9e28653030a2918d420c9a226790814bcc9a626a92f24c093224cc861654754b705694b55c1c4325c1569735f96954c8c9a626a93024cc92f24c857175c597020ea96455a3c11e38f4cab32a8a19361cd8659b83965bb4d870e483aa5a342930a48d8556fd5c6588831a59555b756d95bd7d4c9f20dd5f4f0a9837a281805d7d2c3865885f475bb96b20e896217d0c11e0db5f3f2a483057ceca5258bc0820b755d33be8f2d56dd5b6574832e58b55b70cc95b57cdca9a0c35f331c781017cbde8a77256b727e82fe01755bf58495be0cd96b57caca920c35f2703080ba1295f232a480c20c35f1f2ba835156dc33a56d5c577158ec57c6ca9a0c15f1703383017c4d4ce36e8db652f5eef2b98b394c0c9a626a92f24c09eee5255f0f1e99c155a5c25e4c0565b58896b20c59655593c0c20c25603030830157bca920c252c34b095ee580833259655ef0c9831658b52c358496b60c7964d4add2b64b086224ed52b718b86264ad55df57b95de110969557bc42e10a95ed7c2c5e67bc5f0702a9ee57c0ca9a0c25eff2bb83517becbfa7bdca722ae5ef302c843e7b95eef18394a1228cc962285eeb2a189a22698af630f8bc57b9ca7a0bc52f326989aa4bc5ee304581857b7c1262f55edb0bc8aba7b5cefe391516302e8185227c5664ae828a45845670a1827e46b4563159889e1585ed324281057b3c12611e83757b2c0666fc5ec771c8b397b0c48a0dd49cb27289d22ce5ebf2bd8b551b5cba61b587c97aec71629380861ae5d072918a5634a48ef23b896626344132888411362cd3e3624ee31fb8b722238d82224889a2639d061ea488f3ee8fbe3b88e7e1ea888e2635eb723b88063ea5eb3047837d7a3c08629387161ad5dd777595a97a2c28645c5a93116837569fd05e0a28fd169bcf6e3c45a070a982a20aa9e8a6a49a061019a6d5d2da7e0cc83260ce974969fda7e0cd831e5dd5a7f7a3975165cd9726a999c60e19af565cda7e0e2839e65c5a7f664839269f5eaf2c39d797aacbae20e8c897a9c6e21a65a5b18282e66965ea30c783266615e9f0b98e4d788d1b20a092bd420c78a210507b41e908267683a666e50830e783a26e1507b6629b0a0ea9ae941cd07241e84f64205dc7771828a788597b65e99f60e3999964ec53264e5e9b52183465375e972c383717a4c38e64f5e8f0ca99416dcdae666d83a26dc59636589e8e6b7838666b5e8f0e3839666059636a59a6e0e899617a2de8a0fe841e6855e8b6b683f668d5e872979c9521cca9a21c497725d88f65e15e831ff881249f5c0708e85c616f9c0609c5e7f05d816a0175e7b20e9e7732287be31f5e73025809e22054ef2618e8150dd4ee2c98b2250d54ef53b8b2a5105e6f0aa82a616f90bd5cfc232700822207d820e5cf827179ac27625388d21f64ca31448ca63288da13e8c2327929c02088827207d820e3e85e6724a892e172435723e8355798cdd6797c64a19f5e5b02280922205e571779505794d78e08598c9716c5ca71685bd08dc23209d82720838235793d5ce2405e4b2619c0208c822222d820e09c888204580920175cff0239cfd791c1160625e433c5975f368975e3695e3f17e867d78ecefe38c5e37088898a0955e3334f8fa978bc63a08e85c578ac23a09c5e2722d88d21cc596b0e89969788c28645d423308c820a09b5e1f04f805d786ceca1a64f9308c8f91785c20a3e658cf0e198cd784d24a13d9261783c7be2105e0b14585c508fc23e14557430839741781c8b222d8f5173ac92e24a864a73a897b1928da120cc97a20c5e0334d8b2235d5dff05f827177ec4f618385da6d0422708982556aec22e) (ReplayFast.packedGroup 6 0x365849a2f4590b11e8cc51aeca4e1ae58fb1d986ee1a6589f22d80d7018830e03588d9150df0a0b2453b150853a63e853e1489909150d89e15099d214d99a1150c52615099b1627d89e628852a62c58fb14e98fa14c992114ec54614e852e6d360db00e802a03e60d72fb9eed834cbea7bb5917834806e01d9915834d8a201c99bd833ca3e151806e0b260cb3918e5e004c2f20048351270cde62705dff1909dfd831ce3636260c302e9e452cfc3962cf60bf0c6832e68b5ac78299ac621260bb82ea0be62d852666d60bf14e852264360bb675992614b9b5182dd7ee1bc9ba182cc6ce1cc60af014803605260ab01380320524a632989cf1829c90a2418849828c0763888ebe0b18b2a1a6609f00f804a062609b6f183062a495b5825dcd63468a521cc6093049837d823c4c6687608b0b99a653e9cfa639f8f21821c0820b660830b993990dbc1260db607f327851181ec21e081860e09846ab26286a981dca2229d86f63038ab981cca2a0a4a06f1a6a06b3af8e39812ca423888ebe81282c9819cb120de55731fc9571818c28640c5d6b26a822275a605f17584f60ac99a11ebcede38d87ad816c22273b8269112c2e611249c724189c51b6c7ca1f486da06060572208cd1814c0b210282f17edc22209c43732c48371697cc9a7ed8cd15cfc8562178cd11ecc22218e9e1617e9aba5cf8fc11ebc7b21eb889a2435a2b18982e66974d9f3528d9d62ec53a14f852262e9a2a76b9a15813c02e009851627d830d812c1ea1a74bd71bc869916ac5aa2f560472418dce5e160432c58375780c9063739d1d05ec17a7804acb2b58aca3c55ff3010804e0605faf2598dc27fc46af33388fe1ab412b25381293d9c90a3d953072389305762cb167eb4e0f11d85aa3839d8a0df5eb736f9eb5386e0063865573204880a55c56473388dd2591603f042800980ae02a4aa603b2d28c891f9caae1f960372958cd135dcd2e35d6033218885e145551334188d9543d50e5458dc2544550f36f8dba543602f80a92a637092a980acdbe809cdba4a8602370884721d45e031d19e01807c046014868a06087cd75ac85a75a43d725983d5806c7461f445031408d757fccd362c99ff1246c74624660171e2877e1f260133af8f314d8c0ea00247531d188161ac46d726886d64d846ab20687461b589a21b287524d88b4a1aa9c194d8ca1a1ce9361759c7462069d651f0c7c2368600f0198a360b25a6f3ac8e45025c09671d4c3769b8c35802c3227c160070aa82a616f60030259f6d7ffc92a36857ff08186225ff5ffb2968a563a05ff727c8b597fcc5de35d484f25b884d7fbc0ba0175feb1e081717f9c0ce0605fe33ac8e317f7c3ba09e5fdb2c587597f5ca5a2918725213c1ea2135fd30e199d573ec97273e5fcf1b78aa5006c01a0c358132838a061a398115e0c9fa1a28a061a39781026c9de0265fcb00981497f1c3b62d85fc30f38ced5b3c0ba06056471919d9157fd64657f852e5b35fbf0258d197eec4ca5315fb727889e63555bff6ff90016f1c3020c180d60065b336f19b320e799f57ecc2422555faf04c837d7eac39e67e5fa72c0837918bc62e18a94917e8c6022d85f9f7e7861e18395357e7d55218a95193e3c27e4a6470b1c28f8d7e6cdaa1735f9702e80f97e4de666ae5f8f0ec82797e2c4ca4815f870f78b617e0c8aa2555f7f2699c66047895635183797deca562968889266d22617692591d5c99a1d55f772c083717dcca5e0b75f6f2998d197dadf6a187862e5265f6b55486165315eab6ac9a8a0e7997d780c6da1f65df7261895577cccee6755deb0d784a176dc63e5f15da3249894e0955cfb34d9cf92d1cb462865d737aa8c7d740c28a45f5cfb1779df5738d1c60a092cd6f8c4ea19f5bdf18f9c2d6dacb2e1da491b20889196b2c28a4a841cf0889c0209c81160735ac71cc9d021cb5a9734b8fa96a4c0c20405a871f487da1b288494f4c0ea4f45a6b1779b8507dc02600a818107cc1f207d805d3f0cfc209558436658e526a045ff08b85fe768582b61a982a0e4984115dc5766ad9b5a15f9b8515dda6a6aa85766a55a6b160857a6d259f31a2885a236597b65e995765583a20e19ac9655db320e59a853ddcf760c3594f1cd872a29383e15dac0ba5adc07a0404ea36b19b6a15f9bb1163cfb23a8858d246cbb61ac4757087891905bc16e1d5503740d903a0174c337098c31193c64e601515f09c827624b9df1073c20e073805d3b8cdbe3b8512325c9e01447cdb673e412b24981293d9ca463d94f770a896b5363ccda3634e530e19de9325cdb639448532148c953c8c95e3dd4da72c39a9133bc08271d4ceb23a9ce10b1c28e0b14c3b0a98f211f9d3662018f123db8c391f0ccee33a8f163968da51eac85675c46c71f986c61ea412b04a87c1426c8f223a9139421d08642691222ca915d213ccbe21349cf76d8fa5213c9ce213509323f94ed421d0862c88b2e42450874478b26421574b5d2976a0ca83366555813)) (q (ReplayFast.packedGroup 6 0x23f9e064b28cbe24288de0a081fe03c92d5086c8fe24288de68d8e4e36c942650b91be507942203c941232f81fd072c1ca68d8ce23938db241c821a41b942641a942e50a941614191be506941224384fa25e82824b144fb2e8941246f906a41b8ce2269892a2548d4213f8d2a32b84fa5089c4221e490f17684f61419d1a2229f0a2438d42197866672685122da9ea26d150732699f1a6f18f532509d19086da363388db26f7821a68d8e4e197864a3d4945251f945e50e82e62da4f537388e4e0b98f5247282824b44f534ba8b6a366cf524704b6b13d85da68c851218c8b6a32798c26518546694421b0729a363938db22229c2e7a59c2e328821a50e94524c1945d086dc2e086857f0a291c9086dc2e328821a41c857e36694321769a326d0841e6a3457f15f90770a291c515fc2e61829a0e15f9a3941cdc2e3288ce23688d422228672425907241f82e613d860a41d943e68784fe3969c0e6968a660cc994941fdc2e3288ce23688d42254892a22289a641f509770b8ca23388da2350895224a888a2699a06366907f49191c650c907e2e884fe3969c0e23c84fa2998cae5138d9203781fd366c2e684e421b515930651041cb68d89a6393850668584c685581ca2508d420dc85123668d166f1909647986720868dc251594664c1c2e684f51e76859a360728d422f785060dc89a62508d9a3459bc613ca159425c65e199a159366da3614181ca35085120dc89428559a162698db2366888a19786668569bc60c088fe0099cc671d8539366ceea68d85060728d421448d4624aa1566858ce23938db27c68d9a4258d2a2a19d9e2948a4e3a091e6370945651982e61829809479d45251b947e51782e632f860a698509768d8506144a15639384c636c9e064259452086947e51792e619c9df9425cdc24ba4eeb4228dc242541cb6858bde68d85063388e4e36c9d1a3689f1a7a5865e199a15a27989f62178a027258bce3ba81ca143803e00b81d64799ed23498d91479cd2a3c68add3bae15a2799c968558e4e1319a361418eea32b8d123328d9274b80de47994524c1945d479da3636c8dc247981fe51d615b8558e4e1319a3614185120868dc251594664c1c2e64c1615750e8dc25105a175098dc250b53076809a1a15f9a154b8c86221589463f052cb0a092e13d4c2824b2421b1418512517945213d82e668541ff07a8ce20a093063bc8df63d1821a07f8f524b3614f01f81f968dcdb22a89a3647a8dba852c28a47951eb0a291e968dcdb2514948268d86061898612509945e51f8db651e84ea78f5a3751f948285292e636c8db651e9a36853a15317ea135853d452477820250e8e4e5098f563a38ac233a946e423908a26187b168dc9aa51491de0809482336943a423908a393945e13d85da15a8e8e2b08cea51b885623f8fa25099bc60b984c268d865e1999a1968dc2321439a353e8c6423e8614b09f91dd851c21e5ebd7ae1584a9f0c19f1a2a7890109dc27609c88d62548979850c3067c5830227e802608d613f13da13b1829a3584dc4ea7d2605b088a05a84cc08a095612f20c8b654bad2ea0a091e584ac1ea21ec87a33a61272918c3e2d661232bd8c4a6fe470b1e08709847ca4e73c611b1199f011dec0921de8b99845cefa2e4611301e9f950f1c752052407301c83c57b6c0be03e5e730c78a7602c9ed9748c7160424e031c380fd03dcf323cea04a38080f54c5ca7637a40870219d212afcd2a337851521de0122af478f1e39316334a05621d9e71843c4627f9610b290869e3b2ceca0b1610720094e9840d7422365b6b1cf9b69750dd423c85c0f3389c0d265cdba438490f3388dca7c28d290cfc2e60cf456f26587fe3ed8faa3a4856d1b1c90e1b15c2f3389c2d712de3a2af4b0b3389c491d6cb0a1d6552f0739e49491d246168828a54b604769c866e6ac473724287357ffc7be2f4588f3389ffe81158834df828a465587f61f861a18993a561fd38a4f093b718293b561ecdbe36d93fd2f5c43a35f93892a2ca2a2f549d308e8d4a19585c9004ca7a2bb842600448c77399c9206489d217b470723188ae23488ba2a287062b74deb37a82f15ccc7ea5cc8c5a61e98815ccd88e61f86f25cc587b5cb86f261e46a726086a61e760ff6f39ab21099a5580ce03236a8ca6255444b130844983ec0ce11e830104bdc662c0812e0de5ff7010804e062531f4c3932a13d931d523c9de7fd4ee7160841e154948d1edcee61ed8759509c5a250960f73789cc9394e0f677b8e5269c60f766199ca0e3996583cdbc669560ef36d94c183ac63a14460e701f9f95838c59a14760df1038b913e1cb721fd8d2e2458f6a226cede38d8f862268d8151ccb2e2c89471073c08a0735be31909be120ccde620c5f7b8278fc1163c4f61639c395c2d70a6f19a656c4c65e19d86726c45f0b13f8d4259b5d431eb8f056d3dbca67583966ac59b32d28a19648c37618d837923edd4217b488b3388901221df7a22288861e588fa73c4d97) (ReplayFast.packedGroup 6 0x8e8272062850628189fa2f184721cf47af18e823a09c814e141915a223908e1eb889345085fa42647af2818a0e28589fa27a87f676787ae3da9662454488f27e8046138830e77a473f3779e3d12acffa153825a01480463fd81862de84aa3ff85062db825a1fc8286408903a40f8dba34b873d12adf6212a8286407903e139cce23728d9d12ac28634b8dba1fc9022407873e2e1901682b84e612a473f258873e223889a3608f06224898d12ac35e18d84a92dec9ae2108046014818609687f21538a0627e90061418bc62de815a408903240f8ee240e4b7b27a8a062d587f2621988a421a0622de8bee138984d401c9ea2818b5643f9116407910e0568b226214ff73fe9f4640990ca096828a4018ff63b8850640450d32428731432d026014804618e85fa78a909a06250ab27e80460c34ee3258873e34b8ee13fed026096805201187f20a1828a3f28ffa051863a17e900e4048fda78a8dba053818a42690062dc911e3da9661426cdde6f846c733686c5415cb723368d81409c54e0a28fed3ffc28640746c72dc86c53bbcaae3bb458b33885893fecd4a269868e216822e74c4ff30d182e612e9a01256c28a40b47eb6a89a7a0e7996d15cdab26c1838e6f2454f09687ea1fc854e16885721a18036281805227e804625680fe3fe8ff23f480ee002837e062830a3f7815e130972e5c7971a5c888461098c765cc4ffb0a287e9256c54e09687ea1fc8ce226985a21a180361a2804624299f225680fa1cc872a2108d1221f828a2818a0e28589fa27a900e4018fe63ff9d9e37947eb1538ce2168857200d8a06283805a285868a27e89ea01190023749bfe192897a14787ea2429202256914276780fa43c89fa011905e0c380e65e297f615497cd256c90a1a180361a28ada7b687311fac5a2153825a6ff864a43c900200d805201180fe44687ea03a800a06290b2057860a5ca400b5918009125c496062454f09685a23fe85722818a0e4098d5641590d2153895a75a9bfd153c5a24009bfe1769d6a26190f244e909a13d8cbe07a854d415c7f236e90b60a28fe63f28de675a89863ff50271689f464544ffb404828a4564ef31fc8de537dcdd2222465b03997ed002c846002459f3388dca196425b43a90ca096912600d8a0e01689fa27a80463fe81fa07a88ea44c8cd232f8cea3bc8df6415830e3469cf6631831a62c425b0168a0e145859e44a868609691024848ffa4248282409863a16f8e120ec9c05096c59e44a90ca44c825a44d8dba43a86124c18ff9096c05a283857214790ca44c85da484859e44a88fe2818a1627e89ea2698dd233899f243a84f66d4825a767902644b864a4839b4218290a9096c05a011825a08452131a189867d5520f36e964644d5203250893623651ff2b98a362cd9c727b251fb2c09ecd47cc5fa16f4b472d38b453eac46270f4fa73ac8e5d35cc3ae58b454b19091fa15289c30a291ed152c9c247e854a18e8642192860635c924652794ce36e93064824d7347e864235c91f1379c9663e99d6135cc606192864218e89c247e91fe370896648491f634f9d0e33685da2048fb27ad8faa27588e235c91224808cae37951ff0a291fb27085a2152863a190864a181949252694c652f8db652193064814de747f887e47e49c3168864248394c1152c54a379897e2704de7088854a379942e09a88b6747544f0b694437db8d2950fd7a250cc1a65c9542f190a09e1528de6197897625f8fc13a1c1167f29e45152c54a3a18642483c28a4834e8718e86423a1942e36e8dde197863a190860647c9d0e0a28fb227594320f58cae47b84f632f9b5248086324b2543317691ed47cc28a47c542f190864a0a292113a1c28a47d454b190920618e8642526949252184f619294c6336866618189aa4b58e8e3a682223a1835a197937e0398f4652e885623f89865309bc609585da07886321529ad60c59a3150adb060c99a55508d75a0c89945507ddaa0dd8a0214547ef1fb8b72750541b1849307336930670e541325587722e653073ad92d54bae14a168947d4b5c20270252cb23f95c94b1c17e72251e71799ec9425c4560db507f1c7884941bcce63378c8a7538c8541ac2023d54eeb18986125064d9b0a18b6b0a291652b4dc720b14a8b01a8a89243cad280e487b32fa12913ec27e4b9421b338888a7568da103cdcda03ca14a51f40f368d8db233880f21918da23508952250888a2ee8bbe1628ca2591821a73684fa3baa1567678dc227a91de51484f621e92e677e860e19c9ada3068c266d6a1266d5487b39384da39380e62ef86462698fa23ca823209c946e627847205981ea5e7807e02098bd13ed47a0a291e1086dcda68d8ce236c80f2162945e5198dc2591946107fda1a611842269c40f368d9e0203c41cb254826d03cda363938db2072821a78181fe03c96c907fcd9a50e40f3781850603c91ca471916634d860a13d85da0b9a14503cc50623f80f2514945e51b82e618284f633a8e4215840f3)))) (q (q (q (ReplayFast.packedGroup 6 0x39d9e4d56edf1661c551718292f953fca7623e54cf6e394ce6d454e30a882a61284e5b3508d463969e4d51fc4f651f54cf1609ab151fc60a0b997ad515e002515526b49a9779519c68a056912a2eb87d9140c5022634cc313d8cc12adca222b98ab65748b8d37ac0b229d840a37a526b49a9a45518c87269554577358a66815542f108843269353075e8832a6bd526b0cd9945405c47a0db4fab4e2862a4ab4d9758783325b84a6f0c9946528fc7be3158d95123c48e7c549cb2a684920c248bb1009efd218ce0a3d38f3a2728ab9149ca3e58182d214945cf8048ab9149c946250885e218852614585cd149c85e218851e59988ba597946259a8a3e5819cfe149968a59a8a3e58188564058a6e735969a57e967a35a94fd22eca3e58183ce22e452728f9606149852a57ea0025a648bb28f9606726969a22e8a3e025960522eca3e58188ba0b5968522ed5fa28f960670a967a21a88ba2298faa2aa873256e967a1bc885608592693eaca3e5818cee28f83ce5814a6f020885621881f928fc8562188a6e28fa14e57e4a3f51595da28f81a65974a3f29b930628f964a138960128fd456576806e3ea96860c78a7602c8a3e3879ce650b82f1519ca7681454575159f9629b545701e8a6d50bc43619996714e5ca2e0c78a762ae4fab29b93060e088567ae967a01d8a424e595fa344969a15182ce38b8e0a3ea80714e5d39629b4fab1b8810929bd4565978a6e54595ba019894625088be3ea8eaa199964a59c831a28f8e1e73994e219e867236885ca61f98813ead5da06695b929bd5ba5a1942e5a195ba019833628f8e323bf8a2e515965e4c18a6e59f94665a48a722ae8be251f4a6f56e80660cd8a3e38c8efe28b9456597930606895da0f7968a303a0762ae964a29b8fa9519d5ba51994565978c5a5a195ba0cd95165b29e0d515d5ba51595ba533819e57654cf56e94ce50b968658b8c4e1b895161ef884558bd5ba533942e5a186e2019832e28f8e1e7399692559964a0678a92576962e5988bee5a254cf56e832e06795da54596a25a196ca53396623139e0d598d68656e96625a454cf2f79e0e5a48c0253356cb4c183825b256a30cb806628f819e5768e323bf8e1e7398a2e7be9692125964a29d82921328ab9545d5165a895b95b2c75e1e08f6a59e56a306c965d598c0660cb8a3e3888e6a3879ce64c183825599d3659296721239f3d58bca463188add559c40e802551724888a619e978528fd3060e09bf228f8a2e5a68d125a154e30fc847211896927c19649216ca86216547f0f7968950bc85651f5397215886285350eb1bc90e94c1d3064e58946250893e22f8922199867a19c967236885ca22696a259a8d6214f9312545861e53853075a6913a50b930659a86724e5542f50b96994e5d65e4e5969a44e968a0e8942f03c8d0e5a85397597962e0e8968a4e583320c5832e5a1964a7c895b94e5d56650b8856547967a2159396092886a57e542f151942d53fc86a53f562f59780f25a88d1e5a18332393556755996860cc966a0e78e4d559d66a0e780f2533cd1e5a8485b217885a2919d4552ec07a0309f31527c71e5ad547f1b886f21bd967a7fa967d51dc9ca2ad546706695d9518c1b256e545706e967d50bc24a57e539301e885a21881167fb53070ea83925a252132299f81483c31a450ca7a7bc9a6e2e44d6f23a8d6d44eca565cf513727789e22f251332028812559512f2159df544ac0460148181449c8e65e5511f2008812558511b0b18d826e645af16c85ad445c6ea3da50b342c9b2a3029b2d42ccbe62fc9b253f7c5a242c828a3f7510f54082b24fe51033199f85125c1161ef80ce12550ff3169e0d3e1cdb63e148d7235989d43ac06a81c50cb290a0a142ac06e8124f6b01d8f6912ac97212a508718e9e3d09dc64a09d503f01da10940eca3263e4b3f28d8b3d1a8ca421a84b7b0e38b790efc3be74a50271249f19373caf68494a3b373988d01cca3a01c45ab12185a93ffc68e3ff50235e0815904ac93e04a50170209f6d404c3ce0b5413304c9fd9401c13281046af26086ad400da220564f773dd83013ffe01e05643d736e83d51a8c0761a84ffb0a292293fdc82e389cdde38943e326289860f84f6b2909e1a0b14daf030a119360ca366fc4b7b0ff81127c74a1714b853667f49fb4fe987a500489b26a8956230826d224ca022788cd1223de824a5880249e47af0a9802a014812608d473f1ff87fa49b454f28d9ec912ac7e26da425b1229edd065c85a604416336b88d64e4415b16884aa153910a0568506456415b1eb84aa153910a35e873e40b825a281805227e8046056863642c81962f690f20c2816260d82e6417415b12a873e40b825a0148046061815a00d804643c900203e905e18a80e65ca47af12a854e442873e09680520118b6e2dc8b8645090b218d90aa13a818612b473f16884aa153910a141915a18e823a09680520118272062873e1eb8b72224473f014804615384aa442863a) (ReplayFast.packedGroup 6 0x196c75646096464ae9bd61965bdb191867d6f5d2ba4c692fa58089b96dac25e6e381a66b9c6666c1589f5069501163d2421639225132d58613294a951ed34a13292f94cdd41a4c24bef0fd83fe1009ae51d5cbee1d585a24d3947a6f293364d288023eb9bb11d5cbee16887551d8cb6251a9bc91d5ddc6776989e3e396f625c8b224489bca3e587621d5589f09f92793ebcce2829989d1d8cce23eb9d06296a0a66e887626ec5923210957a1fd9bb12fbcaa22fb9dde7719dda7e19b067729c3a3ec8fbe27583da64881a681e59234d391224cd4bef6f28bee51a58d70fb9f5a7629d112fbddda2fb9b06138971e5c6c6666e34bef06f81a62fb9bb261c9e0e6f3547b4d28b224cd546b51a95a6635958951adb6a51e8b2251a52ef27992ed59fcb1235553c35c693c20e1967d171c74a71999221715b6b2c98b2e561595b0c899594a8c626743527f6da92a22cb927d6dacb262ca92816d6c67a6be5b5713284c24fe56d34ff953253086260b996d26e39a3a3489bc553dcfb63a48f55186c61a18995192e1cb762e194f56d1c64277f817e79a5b4382197ed6b9dbce518d46261c5ae35e89af21bb9aed6b6dae614b999d69bcaee02a8a7a10982f269b8b8d6adc34654682e64ee5a873988e9521ac86a6bb5a7f2979ebd69ed88a1e75a3329ea0dd163cd3e16347b724f87b559aca2259a52e32fd9a31235c9224b848c323088d5631c32a81d566337498c540ec066598406b01a90391c2c0921c2412b24c8129698c4725fc570f04d8b615c2d70e5c246c736f86c503dc06e03d5a5b3729c0d163c61216347b724987b51e3ca661e35a530a8a14168dca2e79c5a3310c9f0d213c8ea2135a231e9843e450575f1a2868e61f4e7739d975d632c7be6f55363202936108fc5be08f85c951cd8ca51c92e9685c47e2f6593f2e1993d683cc5a6ec55272159ffa73054b352c95260b993e9680deb257459ff49194be0b993f967cd4aa54882e64f847cf1f38159676d552531834652059b372f8b592d1cce63378b4565ad53650082e6531594b6e999c20c79a41194cada2428651293ca4e2b746ff2ab86fd072c8b222d81c93abd8463ab9a7164fc15e11259371dc878625554671a39465072c1ca36858fb82094d963bc90a34a46cf1b38bd9635cb2a4ba58cb51c8b2a56858c73389d5d62fcce2627dd063eb4e5b6a18841171c94a25385c51f0ce5a1f043730dc9d19140c96634d85da140588f36f8d8d622cb4266c58870e59b3561fc7da056490f20b890d560cf62236517f0a1917d187c61e0878d3e61f527749d85a20a2958161fc5da16347b31ec85fa18ea0053b2ceca1a858370a982aa18d85bd414d0522029059604c51614e563b02382d9586d7ee67583366ef47eb1fa961a0e49811586d83667056171519ae157cd5f2585853658e55f758695f614d963d5e3d7a20e4978d613d8e60e198d1610daae106983d60dc7ea0e2998d604daa20e19af1602deaa6029fd26c1580b769838a66757f71a2868e1f28159394ce525fd980a0e283a665d580b665839a65757f73949dee0ea98415f3df9e4c6932618493515ebc11e0de5127047992125ac96a44957973208a86322578764f99420e299455e0d782682838668657830e783926804bab2ed815a2ea571f5c79f6a4be861a4d4571b5c698995cfc40a68252b3466939a0a092b15ccd95e16099815cbda8a0e89acd5cad97e0e3999d5c8c0827dc571f7da93255a6c16608d568b5a296990e3c3860e399f917ccaf630f85f1535c61a18994d55a6d69a662571b4f0838e62b56cb0e899355a8e066255569b6c2839669d568b5a299da0e19ab55a2c38e65a5687144850e280804a0de567f0e598ed4f0d8d663283a262553b709b8e4d4e9cdc280a52af4ab82864df536f3708de54dac97607e51a34ee915f0a291a13eac9f674e4e2b4ff828a46d4a3b4fe828a46c49fb16f8e2a17249cf4fb940a2c8940d245c8121ff93e5241c812273481f3388da109bc4e213b867219e866627e891628ea0f63ea936a24b826e083915e08c892a24189c679997fa38696663e08abe27989f62078add4dad3a64da936e18493894e9d3a618693b54e9d3a618993c1245c9fa199867a19c84e2620889e245968661f491719984ee138867a27e967e62084b6141968a05189154f4d3d246c49fb16892b6199867a13884ee12d81467ed969a620967e24591ae46e888e2dd8dbe6f59e0e6f649170a293ae50093e24ff89fa2dd8d8e70989155a6d2b6199867219e96870889cea0959a7e07396863f35693370940d4adc5a22274fab4ad8faa4da568b465919e18991b95a1c28a416567f46c827e0a292be4fe9d1e22d9c01260c98223f8e814bdc2864bd567b2428ce23729c8d59cc48a02e87be599566b2f89eed599c126062566328b83366fc565f26989a22f4564b5cf8d2932ac2a616a8ca958bc8fe23642670328265581caf617a55fb2428729576c15a2f39e422f155d30fb8e5203c4e773508d46)) (q (ReplayFast.packedGroup 6 0x7f79ab209a9bbe0c9856769580c2006deda040871a006426b2ba871e527884a20e976a0308bde31387a261c9a566f38b7a3e99a3105ac9ae05a9bb201e9fde6ac826a322891509adbb26c19bca7a39ba224587663208b5e1fc93762ed93dd05adb0601e9fde15c816a1b8871e1c4826905ac07a7f79ab26c19bca212883a1e88a8261c816a2de9bbe31f8e562e98bb637c964e159416b2f79f3a5278c4e0ee80c26f3a0fe05a48c36c1806a67588c20cc83166ef8bef7c89a55230dbca6c199d601a812a2308bee34e4f7706b987134edb06335c1be6ec4cc71d98f692fbc6e20e8870e1c79ba26ef82c63049c49230dbca6c199d60e888c26ec8b163228b8b1ff91312c5de8e6e887662028f69230c9ae212883a6f2807a6c199d61e888c21c08cc661c48c32f783a27a38c4e6e89bce0b18ae63878efa68c80af6a49a5501ac06a72a80ad209dc2a6e8469f53f9a5502bc06a02397ee04a9b0602b833a0b69bbd02bc08e02b838209e857102bdb065fb89ae58e80a26c197ee1a786e202b87136f29bbe2889b06304808e045814a0ee9ab22ba871269584966f38c7e7be8a7210088423cb87a284547130fd8a762ae8efe832469f6c1869e5fb470379e884901ad7ee04a806a3dd469f212883a79d80af0679871028c1ba6ec406b67597ee6f2806a0e59ab2028961a0c69a56029ca921138305028dbca675806a0e59ab204783823699bce28d97ee26b80a61b880ae6ec9f8e02280926499ba21a79bbe78987aa3cc80f638880a202aa00e61c9a5682ea10e1159cde700469f7e380926e886e20478da66f38c7621087a213c8ae60fc84561139872695920e7bc90ca38e40af0e59ab20e087de02b81a261c40af0478da616484562c586b23a140a76f2811e3699bce2b98a36019828e26b96f65bf87126ec9f8e212883a02280922f78c761e899266e89bbe1a087021bc8a723cb8f3203d89da3be8e223af80a602b8b8a803a0ce1a78cd634e852e23888a11c4c7126e880927e347132099bca1d993c501ac9ae01a9bb21c499d65fb96fa5c0961a0c68c7669588422128a9234988c21b295111c4c71204f8e4d1eacbe27bd47135fb819a61c811609b81491c0cbde31d8c5a6ef9bce1bc9ef501ad9d65fb97021f7806a6e880922fb961a0c6a11e1c48702695994e2a488c234187a92fbc09228d97ee1538e3237e89bb1ff88127e389ba2ce406b6758a365fb86ee1d9806a3da8e0a586831a3d39a568349bce1199f3d2d7c3fe0fd94612c2cc4678348c743f8dae61c9a560c788c638782c52afc6ea1a64a830209cad29bca863e249bb2ba9ab123dc3822d848372969cf1209c6f61bb9bbe8479ba11d8cb5e2c09809097d7ee675961a0c68a464649a5505dcd06035416b6958ae6450412b2a8817604a816a18e9086601823213b8bee22d9c067118ada2af417705a812a1d8822e5c0863a421823278a8b0a1389f1669599fe67c996a5b489fa2c8817504ac16a097812902dca8202d82f1159ca6e695425f84d825e6c196fa5c08bee227890a50aa0f1097c4ea09785666da987209f89b918bccee5fb45674ae931a6f582e65fb9a5606695b9097d2fa09f920505dc3b66f2412b05a81767d2812905dc762138812b05d8762776812a6c1947a09f9f8904ad7022fb86ca1999b8e097987207d9f9604a9dde772862e18992f904ac22e6f79db635288b2698812a44b994d097c25e4be842a0ec9ab109ac1a661c416b05a8566088826a74789c625f883622d88f620982567009c320229cae5fb9f7a11a8f7706c9b0509ac26a1599be205a4cc70699b0530ec3820524bef3dd810a5fb89cb039907109ac56605a926e09a9b0619f854a2fb9ab22729c1e0968c7e6f38cc630e49cb61c89ca70c426b13b826a0db9f166ac9a5667693366ad9e9e5145337526866652486126e3426b5be970261c9c327ed88b61529bc6695842209a526f159875605a49cb083841a1029bce2729a5526ed2427c589ba46b4f7704291ae49b97ed30ec40e6954757088827673a864a095867e022811613b814905acaa205a465b2c4a09105ac16a15944cb06a987109acc3a6ac416b05a81772109bb205d95861f8959105dc8426ec8802648416b0889dfe05d826a6ec888e1968756200953a132952252a816a362465b09a9bb222381760889dfe491954a56a94be70e81be05ac1aa06d8fb66c198725fb8e9205a807a052906a09b426b05d826a491954a186d5aa627929509ac1760889dfe1d5826a6e3861a196426b1528b766f387be61c826a08389ca695840a6b947577ee858e5c69b05196d49a1849491163d55254d860a53141770889cea09d864a1d88136095817619f823209b808a0f3a0e63dd99d65fb831a6954567159865a1689dc6777821e09f858d196c5a24c993524c6933646045671688756159865950ac3260c583226ef9b42675507303a93cd159d6467718566772860e6e39bfe2b6890a1999bbe41c94296ffc56604297ee09f926f03b926d) (ReplayFast.packedGroup 6 0x6758a361d7834e6ac83e261c8ec63978dfa83482f26ec43e328d80ba5da949e1b887166ec9ba283480763b086990d3d9d628d8ae61d796fa5c083b2047898a17083f2115844e61c9a5629e82f26ec8bea83487a68458f410bcc71e04242936758a366f380a201a82926ac834e695a0fe02a831a29e91e60bc434f0198a361d78eaa61c8ec63958e5e71b9c8237e82ce8348b3e6ec87826e886a232f8d126f4429302883b20299a560c68e4d029c0a6028c0a273f8291028c4ca0f89bb20a49b0601a99d60289bbe30a85560e0980a0d396121e5968e69598726e883f21ba9a35155d9d66c180a26ef83320f89bb20a4806a1d78555028d9d60a484ca028826b0e08dcd028c06a02882921329b0609a9a560c5875e1e59ba23da86e239e426b30f8a862918af60a88e7a59388727088269132c3e26ec8292028806a13283825c89bce6c1875e5be9702675980a1e59ba201d8a4215c9bbe0cc86ea1a6a0127be45731e6877e71e85ae5a3807a7c89f9612b44cb0a49cfe0f89bb20a49b0601a875e67584ca6ef8332155c7964459ba1132d9d66c19bce0a480a201a875e1329a560c587961559ba26ac8f6a1b8869d155c3ca39344cb7c880a10f8c16a0a443537359ba10a4c3e20a480a201a9bca6ef8a226c18c121d784ca0d4838215c834e5849a5661c832637a43532889b06304875e1559a560c98a760d49ab20ee8e4d155c0c27cd44cb6f29bbe6c180826f3855669584ca0c98a722888c120ba9669155c08203080f9132c38271d43e30a4a08602840871c780850d4caea0fd9d9683242936c1829233542eb72d8f490b5c3160e88a36834840e3d08f4a7399c6e7b9800236042936f29b0667583a228d80a201a875e1e09ba201d82926ef8c120cc8d8238c8dfa3bf94750a4d9d601d9bca6c183a228d8aaa52e9a560c58d823da8eca3878e322399ce637ea0d66f382920fb8e4d0a4c7de03796f65bf811e59c987210280b281480b60ba8a7e1be8ece3bd855a1559b8e16a9b5104ac8762a240a30289cfe04a426b12495d905ac78a01a40a36f2812a5fb9b06028838215c826a6ec816a7ab834e0fc9a560b59bbe0a49ed6631416b6f39c2a05a426b5fb806a1d787826e8816a6f39eae0d383f269590ea0b59bbd05adba228c97ee01a875e0b59bbe0ce80af82d8a8a80487a9028d7ee6c180a26f2812a5fb9b0601a875e1e09ba228c80ae0b59bbe304833a82d88622a2412b5fb806a04a9b061e280a104adbca02b99d66c183a25fb832e39340af0518069021cc4e29b406b04a806a02183de05a807a052811602b84ca6ec40af021816a01e8269021dcfe05a83526ec9b0601e808605281163dd408705a83526ec99d66c1807a0e083ca04d9ab202b9bbe30a833202186e21c49ba21a1951e29683e222e883669548bb0cc83f61d848370a880c208a81f2095476328b8a764e58f2e3cc9ce638882f21d0c0026fc40870cc8c2a0219ba21ba9c4a77440af0f29ab20e09e8e6e880ae6f38c3e1d08b8a1b89e8e1c49ba102bc0ae1b887121d0c3162fb47131ff8f6902bc07a1a7831602b469f7748e1e7248ec65da98710d4d9d66c1807a26b835209e9ab21c49bce3118b610d4c9ae1a79bbe0cc87de2c683820f29ab21c49bce3119e0e21298721b8870e0ff81126e89dd240f8f6a387895e3c89c923c283523b58af21da47131a79bbe28b83321c486e21c39efa6e88f323889dd11c4c4021a79bbe2fe833220e80861e89ba27059fe2774469f318907d05adcfe05a45671e9914109ac3de31c970e052416b67585666ef8a2e586826a6ec97ee05a83de5be97021a7872e0248a5a0f88b9a2be8b651a7c6f626b8b8a20d911e3129ba26f38a722ae8f323af87fe2a24567440816909ac16a31c9f8505adcfe5fb9b0602897ee6c199d60cb806626b816a6ef8a2e09a86e2159903a0b28382602827a00b808a649a0ba8338f826f4456728b832e38c8efe0679efa61c8b0a6f3426b6758a2e5fb9b060cb884a3119bce20d9ba282d9efa3cb8f327398e220b1819e0e0980a61c91fa5599a5505ad9d66c18a46318816a0e0876105ac70a6e88a4226b8c6221286e21f7832e2c69eca40f8f6a387895e3c89ce67248f0a0678ed661c876a2c287426f388ba5599ab2695847a5a3406b04a806a05a9fc26f299d61a7826a6ef831e75d9a5509ac9ae675826a6ec807a7e39ab20e58a367a39ba201d876615986e21a68e0a3d389b9159de8e6e8876601e9f8e6ac8aea2e2976a2f78c5261c8b3a7159bcd09ac07a5be970209a9bbe0c785651a7dbca01e9f8e6ac839628d89ae1c49bb22c59bbe303869e1b8891631e8dae69593963cc8f0226e469f6ef9bb26f2807a7e39ab22ba8b8a31e976a36b869e61c471301e9f8e6ac839628d8aea09a9bbe1c486e21c39ba223182c66f3871b38c8efe1ea471309a9bbe01e9f8e6ac884a3169bce29c976a040987203088fa695426b31d907d05ac06a6f2812a26b9b06230816a335807a5be9702))) (q (q (ReplayFast.packedGroup 5 0x4ed42b76e8871629342931168b0e0d340af00580a2314806a119814613c40a71738a89005c01673f80166f3806a67580a66ef80ae695878a1e581e66ec9ba23828bf61ba8f3a4e541e728b875e1e287966ec9ba201d8abd02bdbce0299bbe29c99d628b8016028806a1d780ae6ac878a1e59bb26e88bf601d86ea1a68eba3828efa3ce92e22ae98720f8961902bc1e600540a767580a60059bce028806a1d78c660a49a5602ba0fe1e287966ec9ba20ad81c65fb42b729080760c680aa1bba06e7b942933aa98721e29bb20689f225fb41e7028844e5a341c713ca11219984b102bc0a20058c660298b023a740237209c6e0a3868229086a200882ce21981c6079a14e64940a700583de02840176f380a201a9bca005838202980ae6ac839677c40af0e08cee0e09bca5be97026758a36047898a17083f2115844e61c9a5602c80ae6ef8be20c7931502bd9d6262838204796fa5c085c21139a5629e845661c80b21149b8e0fc8a362b9875e5bd96fe02b82b60bc9bb22fa87a62e48f5e3d68df27208f020be8b32156855e15482927489ba10a4c28e1a086a21a68dee2398cb21b98d3222840af02c8a362b9875e7b98e3a0a49ba202b87822fa9bb10a4cebe29e828e1a080761a88dee0eb8541029c0160e09c7e02940af5be97020a440a75fb80160e09bce6f28ae6028806a1d796fa5c099d628d83966ac80a6695831a0d49bbe2f880ae0a4c7820a49bb268898710d4dbce29e831a6f280160e59ab20198a360e08ae601a835261c843e1509ef238e84ca6e887826ec8bea15944cb3af9bca28d828e2b9875e1a086a237b83af2198cba3238a4a6f443530a980a201a96fa5c08456164900627c8a02281829213c8c762629a790a4c4560478291029dbca00599d60e59ab20478a360e09bce028806a1d796fa5c0844e0299bbe586829202bd7ee02b9ba1029c0166f283960299ab10a4c79217040176f39bca028806a1d782926ef966a3d08f4a7249c8200583525fb80821328d720eb8a6629a9bd26e88e160259925132dab23b19f9661c43530059bce01a875e59a8f4a7208a8a0d440176f3806a1d7966a3d29c6e3d09c9273980a2675903a5fb80166ac8ec661c83e2695831e00443e311880ba79187525da401701a875e59a8f4a71b99d640e97ee3cd8f427398be20059a560c793967bc82c61b898726e880ba72c4017675903a5fb80a211380160d3c3b275e42930a4901202842936f29bce028806a0a497ee) (ReplayFast.packedGroup 3 0x580a201a9bca0089bbe02b99d60f3862e02b99d60f3875e0449a560ba82ce6ec42eb0a49ab21d787826e890ea10882b661c42cf6318f323af8a8a20942b711c8c5a1ef9a627ff9e460838f29044c46621c98720689a0e13c40af0a49ab22ba875e0e580ae5fb8dae695831e36b9a5629d82926ac83962ba8a2223e987211c80ba79187be6ec8c0e0ba8b3902bca221d7903a38b8e323828dfa2a28b3a6e88c0e1e09bb1008c016028806a02b9a562a18c526f2875e40499d60a49ab22ba83960b3831a5fba11261c80b204485ee39582b601d80210b3d01267582926ac8396)) (q (ReplayFast.packedGroup 2 0x695831e6ef8a461c18e7a1c88d06236816b01e9ed9044d9d62bd8c4a037831a586825e6958a863aa9c2274f40af0088016028806a02b97ee0449ab236b9a5667583de05a98723739bbe29d81e681a819105ac3de312847213c40af02b81b66ec41130088016028845a5a340af05a8023) (ReplayFast.packedGroup 0 0x170089cfe00580a20088c4a01a96fa5c099d602b81125fb8dae)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14311925769224),(2,2356002356412161237000),(4,5378642594998538279),(5,34409087036),(6,4006599572064636036),(7,31456588971),(24,102055),(28,22280832846357),(33,16455282543241),(37,45173397),(38,15902706862741),(41,529875341137587553456137),(45,20213067698215),(53,8671190866568359),(54,32127677611),(60,45154860),(61,3330936772472681533958),(66,102537),(67,8670227179323015),(70,17209723298955),(72,16455825725612),(74,2021312224493326345),(75,2310120247737564354731),(76,27702433451),(86,105667),(88,34288006815),(89,3500961729889246852),(90,77449),(91,16383070527115),(92,28507738309),(93,8213794029413543),(94,16383072362119),(99,27694546063),(100,10351220562611727),(101,8952115813512346),(113,4331841709310299273),(114,17626468547743),(115,13357122403989),(118,12886153900116526),(119,12252775786643),(123,32677140652),(124,7507624615810182),(125,23395376773),(127,1737170469836129591343),(134,4620674075600714914),(137,29577259155),(138,13353362459780),(140,49888915),(141,6838846670838916),(143,8812748686325418),(150,32126883471),(152,10066995192540174),(153,13148813598346),(154,32140284461),(155,46488104),(156,25543128206),(157,34426666638),(158,27425592964),(164,62743211),(173,32132915855),(175,12674429190720552),(176,10280715588489253),(177,20075359784997),(178,10280715587439108),(180,96933),(181,2003438907601210917),(182,61164164),(183,30646815364),(187,10351222040580135),(188,61186697),(189,8953355323399339),(192,45698694),(193,60382375),(194,30915776134),(195,60378758),(196,63530631),(207,5334200404125435912),(210,16524543877803),(211,31453437099),(213,28642218644),(214,219929),(219,12805221734031),(220,4620674413555701931),(221,16103756617354),(222,16105367230090),(223,16105367754378),(227,4620000817427274283),(239,32274470565),(241,8388132511749252),(245,13378805574976060),(246,219935),(260,1145755686969908156450),(274,5444222898795205134),(291,50155151),(293,32132910735),(298,22831664241197),(313,34288819387),(318,7893140329486361),(319,8988677403673762),(320,1182847227120903550517),(321,130747),(322,8812409389685402),(323,48850578),(324,63534259),(325,63530642),(326,32932193941),(327,32529540754),(329,55399466),(334,8597929985124405),(336,1025597568283200200196),(338,50150958),(339,10281332988987913),(344,21311373730854),(347,158763983609901656440152026662),(349,4258096022131628091),(351,12804933579820),(353,11052161512006698),(354,34426681007),(355,4583551325965959231),(357,196477),(359,34288787103),(360,225),(363,4006951489216804523),(367,13081982624938),(368,4006951485453719178),(369,3700107065175398026),(377,151333),(378,16524545479372),(380,17486887375534),(383,17205419663021),(390,2347067843113887233591),(391,2310320022336858655),(396,48850581),(403,25144671894),(404,32400839364),(406,17273598858895),(408,2723222556571671756334),(422,11406618723912196),(424,22276404709925),(425,8318177032639689),(426,2226568868008444118170),(427,60140237),(428,16383207118025),(429,15695473642116),(430,16040144767620),(431,16524545476653),(433,3529349403374287360567),(435,4584082394396855982),(437,298910405483810527054027113626),(438,4294759446740548746),(447,3027304756852055626248),(448,1211106722651470253088911),(450,61186757),(454,5282131733122158632),(459,15970888681608),(461,15970888682632),(462,8847113526539938),(463,15420027607576),(464,10280714513697287),(468,31998188233),(469,9024755121354911),(470,16451657373322),(472,1034911716413032910373),(477,8670639496203414),(478,4511425704496552090),(483,16868810250405),(490,6489096433257451560),(491,25546276491),(492,29578851999),(493,4313266564174263434),(496,4620674625356528802),(498,16383207118022),(499,14320815146638),(500,16383207117966),(501,16383207117454),(502,16383071587470),(505,1182631054339324796969),(506,3753621669412905005),(507,2310319202811289102),(519,34426713278),(522,59087561),(524,63292109),(531,2310249450925222425),(532,14680282805364274),(534,16455825729186),(538,1811173826644409344021),(539,11970670340647492),(540,62738063),(542,4403895599917593),(543,32805067465),(544,29583837332),(545,16799419706004),(546,34426707134),(547,16522792706584),(548,64345812),(550,8811238468959898),(551,58801192),(552,295536211217073629822477334),(565,108220),(571,12393711870976073),(573,32274487341),(576,17626476174526),(577,13414057050945624),(579,9023791438336688),(581,16520080302632),(582,16589230805679),(598,15419376679961),(602,23380213668425),(605,67224277),(606,17626477227167),(608,32805067460),(611,12393708111573072),(612,13449173917031486),(613,8948049132175924),(614,7894097972984344),(621,11980319313541),(623,67224265),(624,23379339310),(625,67224272),(626,15420031513097),(627,8953350598482472),(628,17548748608671),(629,213885),(630,7011619336587609122),(638,6697975101863058),(645,4620282292405036565),(649,8177645703238280),(654,32271032360),(655,17693038444175),(664,32936923333),(674,22279223282185),(675,4620181838529139376),(679,17626461461671),(680,131297),(685,1164166402246608182312),(688,213845),(690,8989294796833954),(692,25091881586725),(721,8707133160381090),(728,32274487468),(730,11840981850142),(737,8458422588303407),(738,16520107311697),(742,4511425704498387076),(746,8531211577286306),(756,17487022103726),(757,4581788181879083047),(780,6904026008852144176),(781,6363594053566636080),(782,27416660013),(795,6597816280586419758),(805,13449174318341663),(808,17626461467827),(810,310080955790626680631388362378),(816,2364612248773882309167),(817,1966424328747634725),(826,23381421615641),(831,13449243309403679),(838,59853444),(859,1182847721010468499988),(861,6849983777409644604),(864,10281332988987908),(865,8318861533796901),(866,13449243306260015),(867,13449243306257967),(868,8174891275718697),(869,4186777297999651369),(870,23126917676),(871,17626476174523),(872,17626477227198),(873,16447756654218),(874,63530645),(875,32124522121),(883,32140284588),(886,2273154701721233337481),(889,2310247732943550005),(890,2021313870666157583),(891,7083676930625537058),(892,203559),(893,66968766),(894,208749),(895,14315832778760),(896,14388847512708),(897,221969),(898,207685),(899,25682597543),(900,32933247152),(902,8812748686325407),(904,201509),(905,16593123906224),(906,58783784),(909,211839),(911,62226091),(912,174903),(914,217897),(915,45111336),(916,8316454741559341),(918,4331844944100693134),(920,217903),(925,4620673727438872226),(926,32140284616),(927,220001),(928,16797136956100),(929,14183638325391),(930,2364611967298905595437),(932,215863),(936,2364936863241665028155),(939,2198555455842092605487),(940,208751),(941,196407),(943,201541),(948,215881),(949,213837),(950,195405),(951,211791),(952,4477020381945421),(953,6556258866583079),(954,3356812040319299116),(955,3027304756852862243336),(956,2310247732943287861),(958,199535),(959,208745),(960,201581),(965,8989294401258658),(966,8670227180917398),(968,24206461151824),(969,23130361487),(970,66928278),(975,25010198183),(977,9857472736277000),(980,34426707155),(981,10915890115400214),(984,17005177570466),(985,17624055783625),(986,2678969353654309),(987,217969),(988,4439367835568378503),(990,14820737883595798),(991,4620283948412502069),(992,64317074),(993,4477020377225776),(995,30097326111),(996,23932512403),(998,49102486),(999,14327750141200424),(1000,14663332742303),(1002,17487425035950),(1003,9024754995798732),(1008,15146788402322),(1015,51207214),(1020,1626381770900662671913),(1021,16593123119792),(1022,32241664564),(1023,27968494750),(1024,34288804035),(1025,27291900075),(1029,12804953034383),(1032,17487010552974),(1033,62750375),(1037,2851421384130754590),(1039,2960444330364965),(1044,15420049105448),(1045,6886012574027259447),(1050,10915890115400217),(1051,1211208414530771687661730),(1053,23110904876),(1054,4258096021861596205),(1056,32274497233),(1057,34408849567),(1060,64072388),(1061,12805624387215),(1062,32395845279),(1066,7082196636039131669),(1068,4295746323644473904),(1069,58820127),(1076,15969948371080),(1082,3699591022661129),(1087,8424486197093007),(1088,31870785713),(1091,8459657521682981),(1094,1381111266239533025348100),(1095,7895344994361928),(1096,6849983638351935547),(1097,31457106091),(1098,26218151055),(1099,17209721459866),(1101,17487022115502),(1102,64346835),(1104,1035021001272032513551),(1111,24989955112),(1112,14177456166025),(1119,14589760940056),(1128,30113559592),(1146,17477865620012),(1148,25550480554),(1151,1145719658164695091721),(1152,17281662946454),(1155,529930752651280512196105),(1156,17209454072986),(1159,27421874228),(1169,62971958),(1178,2143214871364120891942),(1181,28507678796),(1183,16520083429912),(1192,13449243309403695),(1195,15416558115880),(1196,30106216488),(1197,80936),(1200,8178122433841193),(1201,27832180383),(1202,64072340),(1205,5588619562386745881),(1210,45152300),(1211,32677943980),(1212,29979401279),(1213,6556271629333550),(1216,17475986571806),(1217,2143215221273492738599),(1221,2021313870263504390),(1223,8457052359779870),(1224,4619545076330201133),(1227,15418168768570),(1228,8949633556180527),(1240,7330393581982233),(1241,12393710260369481),(1242,17622424167556),(1243,2255782324950038069),(1252,28362481289),(1253,12674084645129765),(1257,8953340528738840),(1264,4257602202086955540),(1268,16519547342857),(1284,2309849960703845282948),(1286,4512334934207001),(1287,898987000514606046717066),(1288,1736990112672209195556),(1289,11980299590700),(1291,4294052922707957263),(1292,6624438387761672),(1293,14041888381492),(1295,6626775675205640),(1296,9024135441238660),(1299,17625260313220),(1301,32946895013),(1305,17555864247454),(1306,8459669889669728),(1308,8458840944453709),(1311,1126334332071501910554),(1315,32274501292),(1319,31327588998),(1324,14042159683623),(1325,4042485216860192271),(1326,31327604361),(1331,2364612604068494342203),(1333,12798884866095),(1336,16380783058595),(1339,32805857988),(1341,13484349277884950),(1347,17486993211956),(1349,2069175407332450659870),(1351,62236869),(1353,2217886527369828997274),(1355,14663336674463),(1367,16520376848465),(1369,20218437193225),(1372,16520375747153),(1376,1107140692626651061240982),(1389,8178122433302569),(1391,4023836959047710761),(1394,32805857940),(1395,8989020060222626),(1396,4258024827678425660),(1398,1211143742593697291271330),(1399,8389227854724655),(1403,31318429318),(1404,4402949392941738532),(1405,4403371605406804516),(1406,14320680929416),(1407,4619544387520626741),(1408,45698697),(1409,16524814701260),(1410,7859057904404525),(1412,32123213455),(1413,2253715536025596480021),(1419,8670639901215894),(1421,8318861535430701),(1422,119461),(1425,66970287),(1426,9024135444410579),(1430,4023837646518253609),(1431,32275021486),(1432,66952879),(1433,14179610992262),(1435,34291180270),(1436,16452051345033),(1438,34289607369),(1439,17488499274923),(1441,25011509419),(1442,4258095196422569005),(1443,62217387),(1444,8945712264167976),(1445,2345876570712280161295),(1446,3501490389229839492),(1448,1050398291188904394306698),(1453,52499078),(1455,53565575),(1458,2365439855572811008532),(1459,11978432910473),(1473,4295286025266943503),(1474,4619298922886626342),(1477,4620004879959654445),(1479,4583551325974347839),(1480,31854774921),(1482,2365440843636904319524),(1483,2365440843632050721829),(1484,1644936749319539417124),(1485,4401293662086260232),(1487,1737062235410834150415),(1488,6836922120737924),(1490,4295601049061874729),(1495,62490254),(1496,10316724192172072),(1498,52502153),(1503,27425576073),(1504,3392911073873251365),(1505,1737170469839078444068),(1507,1737170467761924885000),(1509,9023792384680112),(1515,31455795371),(1516,2199422119911302156368),(1521,17626474052795),(1523,8952248679317567),(1532,16452052139151),(1533,62496963),(1534,15212555105970),(1535,10915271640109599),(1537,25550470806),(1538,4618312797868064813),(1539,17624998465240),(1540,4404040795671307317),(1546,2180108500249846241806),(1549,25282043555),(1552,2198555242800705986090),(1555,1737170468588169218580),(1566,15410510225960),(1567,16382399448718),(1568,30110407720),(1569,2365440840735095281189),(1570,4367980190407951522),(1571,13449172703538735),(1582,3176378942449798181),(1583,9024754995802316),(1586,2365495978919538499646),(1587,1644827881036393499156),(1589,292691653196186262622231152794),(1595,17625267687625),(1598,15406061346343),(1602,31317642895),(1605,6909078241572869),(1613,8811376986659482),(1614,2365583970761425308180),(1615,5444822202293444137),(1618,2143575933531698788393),(1621,4403828865601919525),(1622,2364179410627099641865),(1624,4257672983957496877),(1626,8952247060316199),(1628,4185967233640484909),(1630,4403828865614538797),(1644,2217886738614036551834),(1660,7895341500241959),(1663,8459665847402535),(1664,1116640152277191303955004),(1665,13080365655087),(1669,4584082397619377831),(1672,2021525393510518287),(1674,2198591129836156902953),(1677,2021311946117892623),(1684,25547067039),(1686,4602273197143450786),(1687,17488500074682),(1690,2180145159680927757869),(1691,2273762495512464905),(1695,16524814686373),(1697,159535),(1700,26887393924),(1701,605636534014242895994942),(1710,57767572),(1713,4331633837868157064),(1714,32244818017),(1718,2364396008106186006549),(1720,1921998832548505221168),(1732,25400736816),(1740,2254760801819425822765),(1745,31998172831),(1747,2365441265849369393197),(1749,16522764378671),(1750,9058626684614704),(1756,2365440914417965360173),(1777,15284770004135),(1782,17626460938415),(1784,17624581889695),(1789,17271987721866),(1790,16868546303148),(1792,49888918),(1793,3429363253233670303),(1796,13449243309436014),(1798,8495681052187332),(1800,27836912270),(1802,51730597),(1803,34426682555),(1804,41757838),(1805,8460704180427947),(1806,26268053304887),(1811,1737206702443975174704),(1812,63530651),(1814,6697975101863061),(1815,7155734524663464994),(1816,16868142848189),(1817,27295045803),(1818,156453),(1819,203557),(1821,45173380),(1822,62223531),(1824,203589),(1825,70278),(1828,199467),(1831,17205419931314),(1832,9058701609624236),(1833,84525),(1834,90789),(1835,26881102468),(1838,156455),(1839,8354875116201114),(1841,55650951),(1842,67224284),(1843,116901),(1844,125605),(1845,101029),(1848,11840981855276),(1849,199463),(1850,34426698399),(1851,27425578628),(1853,9857678887364616),(1854,13378874284209709),(1855,121509),(1856,14589760940062),(1858,59853357),(1859,13449243309407287),(1860,4241209726855632538),(1861,12674015932998184),(1862,34426713326),(1863,67224280),(1865,32122948239),(1869,5480325432886974504),(1874,23395376774),(1876,32936921749),(1877,2365785584796439774370),(1879,17626476158639),(1881,17555867409094),(1882,33612203679),(1883,32534259372),(1884,1211282129273552777613488),(1885,85641),(1887,1135576492449437673150094),(1888,3500820990655270020),(1889,6633810993684193327),(1890,27295046827),(1891,26880053894),(1892,9024755802143919),(1894,28398357083703),(1896,53311636),(1898,1755833985655236539530),(1899,64317077),(1900,64841365),(1901,34426707131),(1902,41482292),(1903,30089963551),(1904,30106239028),(1905,30113610810),(1906,30106239030),(1907,34124382772),(1909,8953353291234416),(1910,16522780663904),(1911,17484853345376),(1912,2365477362123944524847),(1913,32928516757),(1918,1755833665338289711647),(1919,27829026458),(1920,130785),(1921,34426696351),(1922,4512127327398605970),(1923,8460703375923343),(1924,12798479590936),(1925,49102483),(1927,6837678436324486),(1928,16513910227496),(1930,25550470798),(1931,17205151229087),(1932,605636407174237379394619),(1933,27563998868),(1934,185125),(1937,27694538374),(1938,7507628377325204),(1940,3176525669672703001),(1941,7887904620439597),(1942,29584632453),(1943,17626460938399),(1944,17555862413471),(1945,15212555105962),(1947,13081976271924),(1951,3735817413582200452),(1953,62216357),(1954,21231856664),(1955,31326309001),(1956,1570969414151919914020),(1957,16448965138603),(1958,4041781529419995691),(1960,3392910653373043239),(1961,11413562613336580),(1963,32123738283),(1964,31455796395),(1968,297672465148727416129361566250),(1969,5282166917628467244),(1971,16103487917711),(1974,39654020),(1976,27690344070),(1977,10351839440555526),(1978,32140284639),(1980,20218434833935),(1982,6489096157701104168),(1984,32123735686),(1985,10351839440555529),(1986,8988608281543842),(1988,2347067846277272494126),(1989,45698703),(1990,62741671),(1992,61165193),(1993,8385998717784711),(1994,61165190),(1995,30106217496),(1999,61168807),(2000,25010198699),(2002,17617468088495),(2003,3356741605425482884),(2004,15897598187146),(2007,16934844335774),(2009,17624045019307),(2011,64309892),(2013,16311526185131),(2015,4601426637877237402),(2019,27426903684),(2020,13081982620820),(2021,37556868),(2022,4512127189820978325),(2024,32274487485),(2025,16311525660298),(2026,2365440418530687476269),(2027,13378666520409645),(2028,8811378329097365),(2029,49888910),(2031,59853461),(2033,16524537586347),(2035,8671741968469127),(2037,8354461990884038),(2039,27425327748),(2041,11979644804746),(2044,23396695183),(2045,27694548623),(2049,25550747299),(2052,185157),(2053,16387099433670),(2054,16383207119502),(2056,14252499100335),(2057,8453131188879896),(2058,8953340531622424),(2059,17486993211928),(2060,7826076047586453),(2061,32946903764),(2063,14320540622856),(2065,3447376476770426922),(2067,47009413),(2069,8636831934548116),(2070,7754605910900374),(2071,1737206280162253232681),(2073,17273598334602),(2079,64320691),(2081,61164169),(2082,2364611826561819893289),(2083,1755617069519477690918),(2085,7613663604445316),(2086,1996037588076756799529),(2087,27694540431),(2089,32269247180),(2090,53565603),(2091,53577388),(2092,8178677567555720),(2094,4618312934497517621),(2095,4617889892538796553),(2096,27694538377),(2097,14539958841013807),(2098,3746602165178009931815),(2101,6561154026617987628),(2102,71305),(2104,16655527532178),(2105,39132809),(2106,32530851487),(2107,4041356228755243054),(2110,44912271),(2112,595841864647958121852769412),(2113,7895333312963124),(2116,73353),(2119,31326310597),(2120,16868412056236),(2123,8495751656227500),(2124,29577262213),(2125,17624581895855),(2132,34423010991)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25099,get4 s25099 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25099 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29082c601a8e326ea9bb63bf86ea7be409b574811e04489c611e807a0a980ba017809a0b39b7d0f8c47a4e0435311e82ce6e4406b28d82c638c8dfa3bf806a1d99d166e9400f07680665f6800e06b9725003c06600582ea07697da5f897e6003977a03c97f6574990a5f782c25f5811e04480ce0a9813e0178232026c47a03382a63838f920c281f202642d71ff94bd0b3c9166d593810b0c6ea331400f28d8ae60a38a7a10382d65d8876636082c25f58002003806e7b9973a38e9d523c08dee5fa8cb62cd41db00581da164801607682ea019862e0b3975a0f88351150d07a29c8d7e2ad43e3574811e58d838258785aa0fc99ca1e1877212080f641e994635f83e229e8ab6671447735688a10b3d6360e087861dc87820ba95d204782a60e896ea5f89b9a01e807629085aa1b9854e09794ba030847631f822a41e941235fa0663529409097c2ce58d8382047825e12b854216ba0660de94122788a020909c5281585391b9d5d204796360e083a25ba87826e687861dc875e03d825e0f89bb61a786e25da469f29080761a6a0124e5462f00581f607645cf01a8f423d29ce671b82c63609a3e000840e7b941db07685ce069986d173c01601981da5f995d201e855667382ea83e9a4e72b86e21c7870e6ee9b9e1b99395076c01601995d2076845b03c827a01e81e75d683a25f841db07681e60d4c1a660941e707699ca2b980665d6838200582ea574a0fa6518a7a10385ce12099ba35f9d362e38eb239c41db0e080160ba806657481da0798c7e0d4841a5d88459106c40e1069831116c2c650c845a1c3817225d884917bca7229e9a450d4d5d20e081e60d484cb06998690d4c13e0e0811e0a983520fc97620b1845a50c80c2380435328d83820d482c6360806e4e0841a5c9985e60680c21c3868607c81710d4ce323bf93821069d1661941e71c281e61328351179def217982c5132c40e1c297620b1845b069985d0d4da3e60c82c61069761079c70a52e97d60b18e2239a9d365f484767cf41db0e080160ba806657482a611681e65f883521329a4a10385ce1209b8635f9d3639b8e6671b8df23be9ee60768741173c0ba04f811e0a996ce3f7805e1528231132d6ee0e095d2047847a04494ba6ed8a2e173897e093884a64786e21c3806e7be9e3a446435301997e202e949e31f41e700595d2019813e0e082ea079a0fa13283f212080ae1a485ee5d88d8200083527b944cb57482ea83e8a3604f8382132897e093884a1b8869e18b9a4617b9efa1b9de3a0b1469f1c2871e645977a44686631039761132d5d20baa0fa04f84ca17b862f103938117bda3e5de870e72b44cb57482a6116838204782c63888e6a13296565de96ce173c22242198d5116d39257041e700582ea01995d231f81e611640af02b97620b18d826de800274d9cba7b940af68f80ae68e445b1c2813e11697d61c79cad116c3820b18e2239a845a132c40e137445b5de83e31c79769079d90a31f406700580660f881e61d799866be9afe6bc8bea2b984ca0e096aa5ac95d2047819e11685ab26285c1116dafa2b995d211e845a686419f0679af1164c55607dc14603c41e70f881e60f88016019814607d80f10f8c01601987721e181b21d799866be9afe2b98be613283e20be457311d85ae7d0454f1a2987d0f8c3826be8be62b996aa5ac95d204780f60f89a19132ca367b1854d0f8c45a17040f74059ece044823a744406b28da0d5019c016019806a03d41f70e884c903dc0f231f95d203d99866bf9afa28d9af609e808a02498e66bb86f21ea8f3242a927d03dc0f2574855603d802267299c6288827a02499be1bc9efa3cb9ce655981f503dc0f257483a26ed83e228b83a209e808a024991e6e686f27be80f602a81f73c9825d044c47a7f9406b00580660e081b26619afa6bf9af642c8a3647f854e3578e326c08efe1ea86e21bc8a626bb406700595d20478066320806a04480f258d81f66bc9afa5aa9afe2fa8ae6688984611685c225f856726c946907dc016019806a04481f6132c1ba6ea41f700580f20e881e706e99c1044c3820449af26619afa6bf8bea0794113044956638e8e2206e99c21539ba901ac01601995d201a81f668643af1d99aed07ddaf2642819f068984501ac06601a813306e819e618411306e9bad01ac01601995d264281ba690406700595d2047806a06c99865ac9afa5aa9afe0198a362b98be629e83ae07d98467bc843e150920e39187a23ac81322e38d7e6ba84ca151811107dc0f26be9afe2f98ae6574845a09e9f4242181f5155dbc20e899cd132d8e6090824e16b96a1116ca7a0fc84827c1866241e43e306798690ebc70a0e081b26619afa6bf80664468a362f98e3237e8d1202843537398e66137425f097994501ac01601a81b20bec19a61142eb3068c026f042cf61183a261a425f68683a269241e747f8d5e044cd126c040af0b19c6a74d40a36be9afe6c08ae63578b3501ad5d264281b268640230679825) (ReplayFast.packedGroup 6 0xf89eae39483530b79c2a27789e27068bd90b3df6e59e409f2428412027890a82c8082104429b00080160a68bb22e585a21419a020b3963a75c42cf73496790a6c002005829a02382ce0b68c890b3c016000829a02385a23138352208890a10483fe2f69be27348d2a22f88ca233a0960069f960b343ff02384190d4c5a20d48bb620e43531688c4e1c0829a100867e40982d615282cf069889d0a6d5d20b38e260a6848a042806d0a6c2ce3228ace5e595d22c3811e0a99eb2421829a3d8873a19f8d1232a42cf5748132574845a20882ce047875a24286e23138b0e2f79eb27ab8bda0d4838227789f66038cd2219898619f9aba0ff9d52588965a40f96d9116cc4e5748b0e168883a2ed9eb2421810a01a889d106c9e2346441726aa101104df6e603440f5d09c31100c3ba7ab43ff40985ae365961e5ba96e2578965228d8de90f8c13257443535fc908609641a706998660c998310b5c2d660f83f660c432f126867d0b5c3fe5cf4133121867d01bc13201b42cf2c38a9a685429b2838baa3ff40ff03992a5025daca5694003005800203f82ce2a89afa6bf8be60b59af67359aee1a082f20cb9d1a76d892a2548d4214482565159ad60259b020a68c920e08d5e104432f2f982eb0bb82e90bcd5a63579cd26c042ef36e9ac90bad2a60a295a90b5dafe2f98a523448d267ef9b025729cd66398d5e21a95a10b3c00258e8c7d03fc0fe00082cb02382c30519c750afc646222428f36e9dd5097df1253241f773180f902bd40602b93f9062c8ae22c8aa675540ff06280fe000801631f82ea0239fde06b80fa7e59f2600381e7482828a52f41af26f8109062c0fe821800103fc0fe000801606281ae07697de0c99779076c33a0c89a4506bd63a000418b0239fde0ba818a129800e4e082da31f418b0239fde045814a0e0963a06c82ea5e497e25f997de5de84262888aea29c8f9e83240eb06280ea4f540ab02a9315062c17627280ea061cdba4f6417746b8dba46e40135e497e65de83f61378e6e3998df27248011044d7e235797e903fc0b603dc1b250c40b7123867d02bcdba50240a32a48d2605d400f61084020ff986d000c00200380a202b9a1a7a89af60bc9af284481aa61140af75d80a300397a2005800e5749986000831a68683366bd990a0be409b672856667040230e89bb5003c00200880a202699467a899c600398260bc81ae670400f02e949e003409b0058022028961e58895d200699c283e8099028c0020cc831684480a260c9a460bc81ae69040a3000a1120cc9f226198d965b9801a06b9ba5006c0c201e801901bd72606b97d901ac06a5d6833a671406b0cc832e5f7402301a806e008975901bc06a000832e50c406b0008066005a0fa5744067508832e0c59779000c01601980026be9afe5e88be601a838201b80a23209af202b984680687a64fd40af0288c825fd838201b807a6be9afe2f996aa5ac818657440a30e0806e1d7807a6be9afe2f9998628d96aa5ac95d204787821dc878616a9aee0fc8076028825e52e85721509af5028d98601d86820fc83826be8be628d8ae60a396aa5ac96a65ab95d204780f61209a1a41e8a7a35f8b8e3d78f5a71b8df27209c5e3c082ca02d82ee1a686a22cc8552156855e2398cba11d406f01e827a574406b000801601997a203c806a3209af20519afa6bf8be6661806e6bd9e8e6bb87664f9406f6be9afe2f98a3629c82c26bb806e3cc82be1ea9b021b88a6101bdafa6bf8be628d8e223c08d82028806e75498e501ac01601980025e8807a6be9afe2f98ae666180ae01a98460448c7e6bd80fe0309a1a10f91421d887a21b8883d03fca3638080fe6bb86e21c682c5044c70a52e9aee1799a1902bca361d787822ce8ad26bb406b01980025e880ba01e9afa6bf998628d8e026bb82c638c8efe72b86e21c787aa6bd4003019801657482ea07697f6320800202b8112155806a58799c2062809901ac112155801657480660768c8200080ae5fd82ea0e896ea01a818b58d838201e818704782a602e898a16a822a120907a35f940a5f19f7d044c01607d800102bc1e607d4003005806657480020e08459000c1da000800d026c1ae609400f06f99c1000c016076800e000809a6eb81ae61b409b00581da00380020ba9d7601a81be28d841a690986202c97620b19b927a380ad01adbaa06b9869000c07a32082ea574811e02e80026f09bae01a9a4e0269b9e7a39bba5da86e21d883f25b3818a1ac9086762409b0618cc501adbae11e89c60b3400301e95d25fd8c820ba806a0269e8e04480026ed9a4a1d881871b89cad044c40e06f9a41000ca362b99e8e17b80ba04782a65d88d82000806e02b811212082d606187a22e48f5e3be8df23999ee674d9a390b5c17e073955e630991a1b88761044c11252b40af6e99316690409b02681be6ea409b173809a68f9b9210380ae120811327182d5026c2c61d98662690406b32097f60ba95d264289c60f884160268352)) (q (ReplayFast.packedGroup 6 0x4c40a71d780d202984e5027c09e0fd455b2b68c7904ac6f204a441b5e4841a5f940a710080720a5854e29d86f202944e757195c216a8541126d8260c69831124d9c20c69a41110c132068843d10ac4926ee98661109b81033c0ce79142970a59b99108c09e6e583f71bd97d50b6c42a139409f1ba86ee5f7401b1268016006809e13a84ee5af9f0213b8c5a0a484ea3148bde15680f204c82da03c807a052811615542db03c807204c83f63a187c61cd82da1fe87fe4f343f701c8402153843e10883f5156d6be72180d1155c1aa10f454f2888a2e67244031009bb5108c07210f8422068979110ddba667083365f6442b10a9832107983d10ac43610a9a09150d75a5f883965e444e76169a3a1089a9904cc1326ea44a76a699ba0e59b85027c09e126dcaa006449312383365f9972611097d1123d9ce609844266e40d3034926911dd12e334443b0c0830600e9f510dcc4e60dc409f00684ea027407301c9a49100d9c60e59aa50cadbb66729a3669240d3100831e0ca9759027c0d2005801a10e809e049c66637d409f5af9c8602796be11d848e03c843e12482c2199889e5d2969604944935af8301123c3027ed82c215244770278c7a5af80f204582f2752814a088802e0229f161d5825611d86660a6417705d91b511dc54a7999882049974a35f948a14394a28179495116c926253a132052443f61a98260e5983d10ec4ee006442f5e497e610c9725106c4265de440367197de0c69a450ffc85658b429b0ff829a693841e6ab43ff6a69b8a1099a390cccf52269890222c9bc50bcd76a208a0c10a6c43a10b9a09049db8268e832a5f440d3005801a0278c7a04783b27e3802e01e809213a834e4019f42280822e5af80d2752829a049866676a429b1f690d220e412722b88ce3e08d29034c63a1459c05032d00642581260bc80ca03487ca3e6818d027cc762f7829a6f09baa67283326aa8aee13b84ea5af95ee6928426027986a1e9920e72197e1027c4ee5af84ea6ea9bc20279d4a088875615285ca6e189b235f858d0ccc29a6728c766ea9bc22f7811e0ec9f8e5af807a5f884ea26d834e7d090066928ae20bc831a68898690a6cc760a684ee13a80f204c96be03c8ada84782961d98ac60c280720b6c9b267c429b31d8bde04783b27e396be01e809213a89b60d39f424018ae276d82f22b682990b3da425de81a260c429b1f482ce0b683321d9829a0ff986e06897e50ffc43a10f8666616433366f9b9e5f5985e0c69a210bcd66606087ca2348f990b6dbae67097da0c68bd61999b7d0b3da425de9a3e0b686ee558956a36e956d0b0c2c26939a0a10c98310b0c2c250b842661b42c36ab843e60f429b52987f252a429766f83966a741336a88396670409f5af894a24a9e4604581821f288d281640736518396682401b2a88001002d47249d40030279bda0068016000800a0a681326be9af630282ea0bc401b0278016000800a04c9afa0cc8bb62e7829a3229cd26c0808e6bd8a220568bde5aa96b20b086e2242882e34a9fde2338cde3d89a7229a82962ba9aee1cc86820069a1a29d8ab23cb8f322768ebe32480726b58daa63942c30b28839027c016000800a04c9afa02782c20a69af63028ce20239c765108146242841a0429af25e8888e03993d10b0c09e0058002002845a04c409f005800200281320a682ce0a6800a005800204c808e0b08c8a100809e20883fe2f644031009afa6bd8a223228bde1c09f1a0429a1a11d83ad0b3c08e0b382ca75c43af6119a1a07f83f50a6c00a000801658e813357481320a642f77a893150a6c29a14183ae5749afa0bd8a862a69af66868c0a7a880ad0ebd5d27ab814604f829a6be90860eb9af67c69a1a7a8889d0ebc5063138ada0eb9af27c69a1a52c99f236e880a55b43af2b38c4e2b69af21ad83ad121c31a5e844770ca97a10fdc0b24c543e35e483f65de43330a782a6574429b5748b0e68041a706983160c999c5069d9460cc9a45002c002005829a002898a7328146050813a03c83e206984d611d41a71628bba0de81a511dc14603c84ce02b43e305181427ab81a771d95d1002c1a678080090b6da421d99a3d002c016000829a0698ce20b695d20a783e22f08bbe2ee8842734847619195da2948d2a242810a557800a6e9833a4f443e3574841a11d83e27c682d6079441b0238ce2829944d0f8c08e7839f960f842db00580020a681a633882da16284861228bc23688842254894224a8ce27df813e01b80fa0429eda1b4890a48042db2c38ce21419a02096837e762802a7dba0da0b69cd63468d2a6b189de22b9d7d104c2d67839aa20fd9a410f8c1b206f8dfd069c29a000801610683e21048aa202b867e126849206943e300580020a6963a0f8841911edba66909b9228a931511dcc1a30b9ba9106c41a116d136733441b57482f62a1841216880ae130825d104cc1a3099bb50a6c002005829a1048bb2051814203c9eae71d8e51104c2ca262814605080f2) (ReplayFast.packedGroup 6 0x3fd3060c983225f740cf019848666140af09b84f1029c0a602b40cb4df938636e938902fc66678240ab242873628986cd029d87a5a49401028c4661178889026c5063cf4073776801b0a19185000c09a0b2809a051801a000807202f8002005809a051807203c80a236b887215540a3005809a05180f2079807202980aa23580a1029c0720268146006800202980bf11384f1029c072005809a05180f200080be36b80a502fc07275d8072005809a05180f2006800215084f21178df603f80ad02cd3a64a68db64a740a70a485560ad848d01cc002026814600684f2026801a005800203280720a98292114845637d975e02980ab05a8125029c13a050817901dd50e540407303280020fc8016026814603c875e0068072100854e29d811211c843e02980ce30287826729aaa6e6831e01d819243a8e3a1508ebe7a98109029c016026814603c8072000801a032811211c843e02c846e1008a7615381e60fc875e02a80a64c59c861b8890a0c780be0318ab20ca961e6599c022368f322ba9dda3388f020a38b31044c0f2100816a0fc80f207180a9032c002026813a050801a00580ca0a98292114845637d975e044817a0fd840e22741132628112721810a02f80c62428ad61c5879e24f89321d2958105ec40e77682ee77540cb0328002005809a05181fa03c40cb05e809a00680160328112026801605e80ca1e0800205180f226285420fd84e611a8d12260889e08882323f0417b005809a05180f2000817a07ec47210f81e60868559079cd86588417b026801a00580020af814603c80ae19984a612ca11215082960398d7e4a941131c78111049dbb62f99bb9044c142040817a21140ab100854e01c80d202a8541026c09a02380020f39c75026c1260269f1a044416f07e853905acbf23029bc1044c126044801a21089a20269f16396893e8299bc5049c002044801a210884a1b2809a13884661188e5a05b845903fc0e603fa0264a54113005800202681120499f1a0324127000801602681127c68002005809a0449f1675d800200680167cf812609780ae1998429044c4e211384620dd80f1026c01a000809a0ba813e0ec8112079823e829884a210870e199801a005816a2359c867e58f1a00f82da3388cde33e85164249cc614e950e521423f006801603280ce597821b3418d2605a88d63dc9c85079c11200082ea0ec813e026801a19981e67e582d9044c0020ba826e02682ea00083b20d48112006884a00583f603490fe1998d06344870a2b582da4248fde08f8da2086892a25480563f0423f0348a862f28faa2c1823e144831a06684990c6d7925de97d23b997c1044c00200680160c690fe09b80d21998d120b681110d4c0020ba8016157835209b45674df8dc24e143531248c160d4455f00082ea026826e00680160348d1249181120b9977a06d9a41044d4ca48280e6044431b000801a005866637d829a09742eb026801a13c8001026c00213896be721800200682ea02682921159f8e396808a768409b00082ea00584e203c854202682b6139409b005800213880f2150801a0ba884202683f6139817e22742eb026800213896be00580f2032829211c843e72180f204c81a2150409b00084e20068016026884259880f20ba946a44399c9026c00213896be006801602682927218319026c002138801603c809a01ea1127e38375026c01600084e203c801a0c684521158df602b809a7ed9dda0ac828e76e431b03c81320c689164fe431b03c854201c831a026455b0668541124c4925f6455715084e7066843d123c13206d8541110da426a884266eb443b203911d0fdc2962f983536729a4a0c697e10a5da4e673831a5f940cf0339baa3029ba5033cc163089bb5032c0ca6eb8be66ea40cb2ff8c166f040a74c5810a034401b00681460509c7600680a620b8002051813a0328da615640cb00680a620b800213a801605180f204e813203285565b3a0e678d40cb006814604e801603c800213a84e6029882e0fd40a700681420519c76006800202984ea05180ca10e814604e801603c81426a484ea13980ce316887211040cf100854e13a875e2f78c7a2068782033829610f8a8a1bc8eba3828efa3d3855e0cd866667299ce12399ba0d48b1e31b455f4dc815e4f2435367299662ba8b31032c00202984ea7cf40a700681420519c76032800213a8016006814603c813a0298c5231682922eb840204c856603484e61bd93ce1fc93c9032c00213a801a050814626280ca0d4800203282923168c5213a8016006814603c813a04c840215785675da8555157c0f203484e61bd81874f381864f540cb00681420519c76029c00200684ea005814603c813a2f780ca31e8782042875e13980a615985aa59596225b6855e5b94567594961e5b596e2157c6f21a740cb13a8bde31d810a03243771558131032c14603c813a050898a13983f60dd90067d09bf60328ae21e7822e1ae912e59595be5bc96de68895e50fdc1b6))) (q (q (ReplayFast.packedGroup 6 0x2b80c900fc0ea5d78062004800200f809a746800e03880ae07d403f00f818903ac0627c68011028d8665f781a26e940630049d7603d84e213a801211980620008b621df878a1f4800213a84e22d8878a1e5872e73f801211980a20298436049957203a40f70049d7603d40af73f8069018c06200480ae030807a04040af01880023188c6606740630049f2200080ae1388b620048a922918ade03f879601895f903fc00202b84e21e28b6102bc0127c8819e004800229180fe1e280ae2d540ff7ca80462a48a462b7890a0a88af62169eea3d880d503ac42255d40e30a88a922918aca2b740cf27c8b6502ac75e1e5812a6e7985e10c9a9d019d23248b8dba489403f5a3800d004c002004803e0198bb22eb80aa0338b4e2d28e85033c03e00480662eb8bb202a8002311818e7fd90022e88af63c595ce25e40ab00480020198c3e31281da033803e2ec968e2eb8c462f7816a4df937a1fc98626e999c269081520a34067000806602a84f20048af603881460f48b5617a8f6604280e9019c0aa00f89a6004800203880fe07687960199c8601e809e010885a0444067019819e05b810628e416f2bd8a8639e8bce1f195f903fc0e202a803e0048002338850669f960604180ce4e093fa24582866bc9a424af8412101840a192897a1969875038c03e000878a3eb800102ac03e00080122bd86462f08bbe02a80e211c84e23738b5a03f80023d9827604280d222740ff00f800203884e2004a1223738bc22118ce263b40e36f6803d02acaf60a78a5e576406f075850d00fc00205b8a5e01b8002004803e03880aa06180fe029416f02a80e200f8012000816e061c32e17c40ab00f80aa029417b78893f9041c10630b8c226bd41076bc8c266e940ab000817a297810603880a905ec106038803e05bc0ce029410700f80020048af62918a8639e8bc67088b5503ac0d209b40e300080e200f81fa02980d283683de01e814a1e5878a02740e300f80020048af629185f22a18e7a2f1a0222d540ab03380fe01bc082346403f000803e0048c3e3129cfe033806e2d4825e04181160f28c462bd80e2032817605ba11202a80ea0f8416f3118c4a5ac96aa6869af269c841e1f887fe1fe9aea41793f24f382662d187c61dd40e3004800230f8c4a73f80ce00f806e2d383823118bde0fc8baa337829a5478176027816e1378e6e71b817a06e80e211e416f0339a1a6619af66b88761041c00200f83e6004800230f8c4a033803e311823e01b8b462d383ca05a80ca2ea829a547809e03d406f418906636e905900fc00201b972200080122bd8c4a30f8c4601b80ce00f80c71e5809f0429c8624280c61c9403f2d98a5629689e601e8f660ad810600f9092145816d01bc00273f80120008c3e31280fe03c8c4606187961cb809e00087961d7801230f8c4a3118bde01b82ce6619af66b8869e6bb4187004800230f8c4a03f80f23118af62d98a5a3d981a6027d61265c87ea02781850add39e4e88dba4e641a7004800230f8c4a03f8af62d98a1e03c8c462f781a601b83ae65c429b23f8cca34a428f28b82f508fc68a1a387cd004c23e00080123388d9e71e423f00080120a3823e0ef428f0a3829a033823e029429b00480020ed823e0a38b027f183be2d686ae02980d283681c67e9898a6ae403b00e9d8d0a5cdb6542428f00080127d9823e0008a460d28011097d3ee4fa8dba4f8423f00081a600441ff047977d069dc7a84d968d040cada04040ff03f81a668641fb0f49e85069c0fe06941db73f8001069c1da5de40130009cfe004418b097818a36fa0ed062d4c637094d1049cc222ff9bb902bcafe396401302b8126000801207e81f605a829a04580a6746864a252818e1b6878a3eb401302b812600081fa08f8b4e0048d7a2698f5222281a6338864a519828e05a844204581fe7fc818e1ee826606288d90a3c88a086c64a4ab40130e080ca05a821a2f781b206f80120bc844108fc12602b81fa08f888a192889d08fc0ca03c84be08641fb04980ae12883f2152889d07dc5664e040af04981f602b812607d82be02941f704981f613b84ea01e81fa0b0976a83081160f141f7049800231c81f607ec4ea62041f711081b61064127049806601e80ce596823e04496520c5961d071c07e07d412704980020f780f207e91021e281c60a584922ff89b244381b65d641fb07180d1049c1fa033812601941fb0008c6631c84ea13b80d207e994a199829a26c90ae06a807a0a394c635f9f96616428f01e97f61f089022d288b223396be7f5810108fc0ce019965a5aa8111086da1a69c84266bf41ff2f78c622b69bae6909aa25da9a6e5f641a759b8d421f78c865fd8ada41484fd033c1a66869ea26bd4067033806668641fb6939bba0c799cd003c00e3ab406b01a99865e883366bd419f01b819e5e840f703d943d05ec17a5d640f703d82f9079c1b66ea41932a187be70d417b0b197d505ac2d607f41272b68109044cd063499eda3768109) (ReplayFast.packedGroup 6 0x3a85a2180816203d8dc21769229058c146168888e03a8966180819204381624a9922a3369c3a18484f605bde323ed88963de4163064816219a866615286420804163180819208c9fb614384da058867a13881a20c191ee05b923253598ca0624163700820e7ed823218081160588fe63f89e1d058c5da713410f1928dd209d8ca237d867e09690fe3a840eb0a28966088814616881924978fee22392523fa8dc21368b221f9924e02592663b8925677f91f62dd8c32623409724286022358222338864a3749cea043823204d825607c8fc101cc07216880963e3934d025c0720a282b501dc09603a85da01d40eb03a9549025cdb6370950a176955101cc09601c860216880f606481620bb85da0a29501058c09601c860216880f6370816217682f5058c5a20649dc501cc60216880f6064899a3708071025c5a2180819205880960b8866a776807277182820b0930d0b8d246168819201c82e20a2934a540954a0bec61e56a42e306485a249180721808dd2328867e13882e20a09dd90b8d2fe4ca8cc24c3416305885a20b141631688602064816219a86660be82e20c2819218085a219a86660b8830226182260a29dc60bd830713d85da6d4430306481460c042e31369b0677185da0b842fb058866619a85a21808192191800e0be830a080828a52682c252142fb0be82027cb42fb47b85da47d420313182e608042e30be92250b0c5da0034163168860206481460b0867a13883060c4898623f822605882e208192f25c24307138867a16886020648ca22078d4604d837e0f7800e77185761768b2248742c3168867e374831226182260b0830a7cb42c30b0828a77182f65069dfa4d442c377182c2460830648942c30be85da77e82c24c043130c082f20c2c28a77243030c0828a7779dc650682f50c0c88e0c09182489925a0c1c61e4a7430377182fa4db917d0bec28645b42f3223923e49092163799235058c2f25c781626d89dc677284f60bdc27e4c242f30a29e8a0bc91f647b9dfa45a42f34cca0890bbc27e4ca42c70bb828a0b142ef0ad92990bacd360ba422718c822614342eb176884d0b6c66a08042d70b5931a18594910b5c60e54542cb0a292650b0d18645c84da1849ae90abc6965ea426713082e6097426313082030809a2d097da1e3cf9f1a7c59a766c3843261242033cf9f1a7c59a8a6ce84326154163490918248181624a541e308081e282f9959064c5a206442070c19f3e6f189de3399649080c1e25dc83165e241e35efa0be6674193078863a785822e17d819227e83b242141e30b0825e17d81e2261898a080860618f82620814203078898609785f679983421418202098c89e09f92fa4d4934e4c693464c2821b41a8e4233a420349091ae48191824a78cda0b986225ff84c20559a8611141e309785f60b2860618f86660519aba227820623581e209992fa4d4934e4c6930a09880e613082023d582e603d8e9a3a5835a3929cf60cf88de0ab821a62e426709f8205098c28e772420746b92064a691824a7924249e815608182663d5897203d8d6602c8e8e3a68e964a58ed60f68e62098810624492861da876e1cf869219442cf0c1830227d83110b2c22e17d9aba04f88d671683b20ee867e3408d22347889e0868d924b09eda3dc80f90b1c27e4d3425f09782c318d85f60d79e6647c85fe0afcd4e36a9ab9097c25e18e9e1608b85f627e8366064834e42141933e688b6785863a08b85f63438192386892a3f087b21a194ed064cf9a18e85f6283813e064425f0a2825e0adc286462425f0a29e8a051850622789660a1916a463825e45e82e634b8dba336856d0a6c626822428f41a86263ad9d0d099c20653d8cfd097d1721899169086d602826416318882e605886220b9a08d07ed12a40841b713681b507dc1f64d78dbe4d541f73708dba4d641db03b8eed075c0ee1bf41bb3478d9106dd3662018aae30d41a726590dd00fc64200f41a31189a51067cbe26c74193801823a08297420d889f9062c626778418750789f905bcbd246691ee48c8b8668a416b1958061026c09a623416319e9a65018c16201889d102ccbde02c41671d385c5054cdbe1fb412b1228191049c9321ed411333d906d041c62664f41035e0978503fc17e0568165000c0026c140f736c800103acdc236e9559038cdca7a58371033c2e60d19a11032cdc225989067eb40b76cd838e6b340ab07a9545004c96e004403b2c98b2e4ce402700980465ad40275ad803a009804202e840d028d742700409b1658d75018d61278a403f08c9699005dcfa3b684a9004c97249d400f0058003004800200384627c5400f00480b6000c0120008062580400303a80620048002003803e31c8c66028833273f864a026889d028cc6631c8bde028968e73f83de02680ca10b80aa5af830a02bc9de033409b10d81b606a972500fc00e01880020f784f1003c0ea5d7806200482a2000803e02683327c280ae5a3800e086409b067968e318800e)) (q (ReplayFast.packedGroup 6 0x4d98f0638d9c3a15f4013018895e03c82024d98f0638d8ede2f786e226b822e4ba821a0758e4e03b8cfe1b1801277f810a211936247540ef0189ce2080806225780f24d98f0638d92ea08681d603b822e053dfb677f814e0549449086c06203c8d8e41d41d7018828a46f40ef03c860618e8636743821a5054013018895e03c93663c78e063c38ed220188e21368aae07581da06d80ee1a592de2db86fa4b686c21d180121f6421b03c8c9636392cd080c0620a282020818dde01888e225780f2471880a2638f0638d9c3a472a15218e8e4e46f9a520a642073668061080d1e206ec28a018c5a201840ff08c80fe7ed409706e81e1018d452477806251780f202594825069439025d43a37494524ba91de018945e422908e03c887a064827e4b98f2a1928fa201b8cc2509406347785fa025948218f827e01892e5025c4fa50e85fa08b908e03c863a78587b24ba89fa261898a34b87ae0648096061909a51a41c32599a95068c44a3934193064828a476419f20288ee4ba4193168946d05bc4b605b8171062db4e06299fa0e6997d062c3920ea9acd05fc17e6c59b262fa9b2905fc17e3038bf66cb417f0679b1905cd7b23018c1e6fb416f2fe8c2a6f9416311584f1051c4ba662995e107994104fdf42394413705594b502ccb8a02c410f039a03d041c22e17240b310e95761fe9585026d50256582ea552401b776828a006409732f81ea35b40770a1931101cc2d64c982d65268622546406702c9295009c296540401305381c1001c60200184ee0099e6205181921688dde19f8606152801238a8bde0199506553953256b929a451914e13d941a3368d3e03984c241a8dc603d8e8e3a58e923f18e4a3ed833e264853e0ae8b7e2e08852717406701d80660a29249019c16234f828a33682e648b9e1213085623a58e923988fb604189924a28b6e01c810a49c806603b8986089979d019d2924a0810a05c927203b82ad004c00613b80261808dde1689e620648012019939a46b93ba4eb809a5004067457828a0b09199004c02600184ee1808dde19f854a181909a1689e62088814626a8192004898623f8136065820604f800e019899a04385da63e90ce03984c2025410f546910603984c20b980971039f965dd406704380660a2921613085da0004067043828a0b080660254013377816e062801249094da05f9529004cdde05b818a00482c2542922653a94fa025906a23a80f63a38e963588ac2398896a21b8106539869219494f1062d552496951a550821a537416f043816e36e80960a2923a48f92161ff8de505bc28a05b417f17680f60ba416f0b09231043c18a0b28dba025c2e609984c20b640274ad85a200982c501ccada2a340270018dde16884ee180819202580265918072043828a4d4930a4c6809b026941901cd16e0b09175009c072043828a009809a4c2410f0a2932501cc07245b9176026c5da03d409716880960a1827e496929e490899a48980f618740975918286771821e09f8d364819242266947e48940770a292a9009d31a00992f901cd16a45c80270b98261001c60206485a20018026051826e02580724e793fe46d93b24ef941a245810e503407323585a2468807601c409736c9e5e0294077168807649193ae4e393aa23c89162c8850101dc5a201d93fa4e682b60b8407725988f2245898e0438f0638d9c3a4e889ce1404073168919e46b91b23f48fce46691a62238966370936e1768b2204391aa46e8fa20269195009d2b6001c5a20648072051807605b8db205f9152553929a569914a541953256284f6039880200195ae3368d3e18492d63a68e920d68fb63d189925668b763e894c1001c146168864a09d8df60259e0e009800505fc16e01c80760a2900a403a02a1928f2a08c820e04d9e1d05bc07201d81461688602064816e553929a569950654c958a506880204395ad05bc19218085a201c814601d81620a2924a48b92822239e12258810e4aa8cda70e861205b41630a2926103acdd273a407701c8146168860206480ea080816236c80f635980761929e0609d8ca237d98be0968575058c5a205f9246058861905fc8d616881a205f90ee53690f254882ea176880254a91220438fa23e59536831949105fc5a213682b60b894ea542828e3e1854a521817e53c42e308889aa168941a21e85da4569156563959e2c8898623f8fa25499bc665a9a490adc64a3748ca2043830684141a308889aa168899a22381a249e91220438f96766929d080c0ea01c81461688602064925a546954a442910654e80e62c888020808db203d80761929e0609d8df602598be78380266004203168954a54e88022c884da08095520a38f86152949a54f817f05f9fb5080c64a3749e0609d8df662f9e0e6fa40eb01c822205189aa180819203a9246370818a0a281a349185a2485923a0bc84da1768b2226188fe5499b5a6f2418b0a2923503ac0720a280e9058c2221928dd273a8ca20c1825643690d607340eb) (ReplayFast.packedGroup 6 0x27b82aa00c85fa41384f665882520918b5a2d9877e5918d56226889d00cc00600482b20aa829e16882a617e803244184f6052996100cd4e20a882a612780060048a0a0a7803227b80b605182a60a782a25a285526549e92650414b53882a20a9849e282829e00c89ee051cb5a30f9f9636440b7001801228282a60a789ee0aa8149018c04e015804216880060048a0a0a9829e0a889ee0aa806202d82b205190ae17e90a613d814b65899b62d9878a26c99a902dc0620138056010904268184f617e904d018c65e010404f010865e01585a201390ee43d800600482a60a780320a8904a0ac8146428849e5388bb243e8dba7e581e1013c05616880060048a0a27b8b5a0a9829e43d804e4918b2602d405719c8041013d0ee4918dc243d4043284829e015803227b82aa010804e01889764da8cd214e4063378804f001801201082a60aa815616f816a282829e27b80f6056814a013806253399a20e59ca215d415b001801201082a60aa815616f816a03d829e056980905ac5e21759111056c2a60a780060048e5227b8a0a3778b59055c042001801228282a60a789ee05686663948b5a37782a60a780060048e5227b8a0a2d9878a1fa815660285e226c9149056c666001801228282a60a789ee394a12e2d6415700180120a9829e03d8666602414b05282a60aa85be00180120a782a241382b266e994615490e5052c2a60aa85be00180120a799a20ac904d018c04e010800600485d60a7805600c858266e867a14b80624da9911013c042001801217582a60a7805600c82aa6a3996614b98d219e94ce4da80f5010c042427804e19190e205280f2001801228282a60a789ee4378b5a36d8e5219b8189013c042427983642f814a001801228282a60a789ee0aa804e055857a16099a20e58b5a15d4157010909e60d90be05280f2001801228289ee4378b5a2c99a69013c042427983642f814a0564043010804e42f863a79b404f0fc814a05a40430fc804e010901a060815605280f2001801228282a60a789ee4378b5a2c99829052d0de00180120138042052909e06490be79b863a42e901a060815606582e641141970a9829e0a8982e60c839260741930018012052909e0a982a2177834668290460b990b9052c00600482a60a7803201384ea394814a1e288321fa90ce1fc880a431891a430416b42780060048346056c0f243780060048a0a0a989ee7b0414f543802654140f33fe85a254040eb00d82a6760406303d9b8d016d3c2658853665e40530ea999d011c63a79940370168046001815a018822277f803637480ea05a900213c403701882220018036016815a2688052065898a052405b011800682b898a016822e05684f277f806316890b62568fc9016c15a1a1868a7068c4a80540470018036014814a03c85a2001801205689a21a18a06283898a7068046374805a355819675a8242220814d016c5fa08b815a001805a014806218e9dfe061406317e822e0118686262805a01889823f0406305689a23428cf27d74047011850617e90867d28061011c0f22628006004815a2688036016805227a80467d3819206582460b78e51064c98a1a1868e03c879e05a804601680060569c1a1688012268868a33882120ff814f42d814d05ac15a2688222065827619287be37d40f3001815a2688a061a2805227a80462d98b5a2629d6605a8dde03c81820889086065416b056881a2ed97f5054d9826668536626414f00d805a014804640a902e40c903640788e203240f30569022206823d018c15a07e881a3ff4013018801247a8206053806203c8f2a19292ea0828152143816a0a291c64728dd233091be03b96620648ef2475416b018828a3f5415308185fa05a414f018828a47040ef0889dfe0568fa1004c0620a280620a1916647180f23f6801206489861ec91ca70e8fbe39f8fb63a491c213d8fd63e891be1898cda01880ee47489621ff898e225856903bd1c603c8fda004819226187b24729c3a3ec89d6470806203b91ce21f8cae4ba85da0f540ef004819247180f23f689861ec91ca70e8fbe39f819e01840130048f0638d814e03c815203b8b6a01840ef4ba80ee0048f0638d814e33685fa03c92a27048b6e06e91be6d191d62dc909a478415333f92e9004c0620a280f20188f2203b801208b806220487fe1fc8fda3f591ce47491d61aa91e103bc06215f814e33680ee01888e225780f21849e321fc80620a291d6018895e2388cda03c861278c87fe0a2801247491ce478806225788e233680f21849e3206a828a70e8fba39887522db891a06891bd053d07601840ef01888e225780f203b9446204828626392ce3c1822238d8d8a505854a05340ef4ba8d2e03b8cda01888e225780f2204828626381c24b48f063ba822238d9dfe415945903bccda01888e225780f2184881278c40133938012018895e03c82024d98f123db8f0e3b488062388aae03b9d8606d81da0a194162db944a6d192cd03bc06225780f2)))) (q (q (q (ReplayFast.packedGroup 6 0x3728205054c15209d98e214c98f109dc52e585425f09d825d0dbd97e63785466b4436766798f61519b3d0d8c02634481810d4cc9e815420f6b698f5013c04e66d820e6dd427709d99de14d99a509dc54614b9b5d097d8fe629853264a418306099e666a853662a41830609b6614b992d083c546643418314c8546640417f166831d05cc4561149fb5032d7365d540b700c8159009c0b600285a20098032056814502dc0ca16892264e6817e051402718180266c485a2051800612f8549009c0ca168922616880ca05c80b6009939a05fc0e605f402705c80b616880ca54180320d4802505fc00616880ca4e684ce08885fa19c865e09c817e591818284497a505fc0ca16894da537948618298fa097417303285a276f40cb17e80c903bc28a48540cb0a180b60328db2038864a3ca8276083828a36c888a48b8dc203c96462eb9e45038ddce0a28dba48b40cb02d80ca00c80ee0a2921a47b921618291ee00184be6c440cb02d85fa05c828a486800648b921603280f246684ce03892321849b11038cdde001864a16791ee0388e8905cc8e223c922102dc5a202d9309026cb0e026416f05f816e30481710d7c2120ff435b03d96f90d4c64a05680090d2c63a05642670e08265098c3825eb41ef0e08261018c38201841630e081ed004c3820584007001801102bc38202b43430e09ced038c38203841870e081850cfc38252343330e096bd07fc38207f41670e08165048c382048432f0e094690cac3824bb43270e085a90c8c38266c431f0e0968504bc38204b431b0e09f410c5c3823a143130e0878d0c2c3821de43070e0a0650c0c3820db42fb0e0a0a90bdc3826fe42f30e09f7509ec38209e42ef0e08da50bac38258442e30e09e850b7c38277942db0e09d6d0b5c38271942cb0e09bf50b0c3ea00442bb0f08011043c38213c40ff2d4801103ac3822d9409b0e0837900ac3821704017491802a44f801618d9dda4b1864e03f815a4a588b6234807a024884201593fa1ca810d005d54a03c809a0059dd9026c2c2569800600485de03d802a19086460be9349005c2c2569800600485de03d802a44f822277f815a5648016561402b03c929677682c20018222026863a3e69e2a785820e06189fa00a80e9026c2c2001801256985e203d913e552809a50682ba00d42c3001801217485fa03c954a13d82c252f860a0d185863a98e9267f85610b0d29617e954a03c95a644f887a56580ee77642bb19295a90adc0f66ac42af17585e2555429b14d99610a5db2263a8546663428f149828e0e28386587428f5aa8392583426f1e28021099c08a090850a2e6426304785aa5af425b4c2950a18a94d908fc0f66f242370939fb102ac0aa486422b6ea99c20e89af100dc03654b422700d9e7d00fc03600f421f00d8415086c036622421300d8f61081c0361f0411300d8111080c0365d041fb00d9a5907dc0361ec41f300d86d5073c03607341eb00d81f1078c03679241db00d8235075c03613f41c300d822906ec0361ce41b700d8a19017c03601741a70018b61068dea2651402306899c60089af5068c1a20e783aa6c941a367b83a6664419f0e2974d065c006449419367499f60e9999904fc00604f8011062ca0227980062d9418317e85a2537950a18494d905ac5fa71e415b04e8142028c036028414b57796765c195e9051ddc20a180b70a2916d02ac5de48b407377185de0b1403b00e8149002c2d2002800600480f250d9fa219c867601c84d66cd407319d865e19c800600480f250d9fa216880724e6950613480266c2888a14180aa53794da6b7860a15485825219a2611f9a8101cc0f2370828a48b400b17e8009019e02e019400b19c824a001801202d80720029fa24f0854681f995502dc0720029fa2001801219c865e19d968a5ca80ab168850e328823205a407300280060078a02838802e09e400b00d80b67e880320018012056867219799625a2824a4f0852e14d997a0029e4a00d865e19c8db27e8803216880060048d12333816a39d80722a7818249f82824c7803a051400b19c80060049fa214d997a14b865e5a28d12002999665d99ee1608c2602a925d002c006004927e07a8009060d99667b9952309832605e416b05597cd056c006004867219d99625ca824a14b96ca63d415707d828280b40cf589962a25540b702d80067198246094801e2788a022c48cd24849e5a09e40b7197800602d80cd052d356051cb2a4cf40cf09295f657c806102dc03600180127e8867219d803216882b20929f4200789e239d80a66dc8a1664e4063719811e09182525a8405701880561f887f256140631fd88022049579015d5921ff957d013ca1664e98b5010c3ee394801100cc04219d804219c804200c904601385fa010865e001801242f90ba0a8829e41181e20a980ce427a112127404f43785a2433800600482a60a881a637080f2141964642e90be3fc909d00cc0421978062013805601085a200180122848a0a0a9829e) (ReplayFast.packedGroup 6 0x20a9aba0b1810a20a889e071806a1a982b2178871e068826d01ac10a20a8145008c0060278676025867a03b811e005802201a864203881fa00f808a14e815e02680f203380923788d1e05b9e366b1415f19d97fa07d40e319e8676008809e03b8016047806a1908e1101ac00603882ca78b40233778dd23788676025867a03b8006005866a3438d1e41e815e0b1806a178802205e8b2667285326d2415f19d92b2096802201d409f19d867a02580ee0104097013809600c866a0564097025809d035c0d67409345035c28609f928d027dcfe05740970a5867619e9c7a086804e38f878a727893625082a6022820273f87960018db23788dde3408d22347809e0cf889e03580950a5c04e1e69aba71e421b73f8015064cc5e3109fce08640170059dae19d867a0058c9e0649c52095898638480162248195064c0160aa867a19d8042057804e0d2851a78d40170aa867a0018676005804e064960a057828e088850a0568ca683a4193001801604b8192013898a19d8fc2001801604b804e26286760748255064c016013898a00188560a5815e04b81923a088aa0a6dc7a16e85090a5c04e26289aa088877e80c8885064c79601341630dc850904bc95224e894624b85b604b406b0649b31008c376008806a0ce83366658d6a666401719d800619e8042047837e58d8db21688d1e3748dde0e0831e16d82962628c3a07f80928139ac6025801605842970019aba0c281d24248fc1064c1920ea83a26c0427b249898a396427709d827a6db852e64c427b1518532641427767d98ae14d99ad093c24a0098062093829a4f0424f018997903cc03603c424302e80c2127809a12b422b00c8cca333835e1b781b5085c2165d6976e14a9755085c2165f2853e5f0421714885325fa41fb0a782a601041c31e288f5058c22a0de83a60e799e1052c9a629582760c8408f0238341046c35a59083aa5c440c703183b1032dbb643a9b99011c5fa011405702e805d013c122013867219e9cfe001805603288a6248894674783b6095800e149808a0e4834256c819a575405700183320138672199867a73f891e26a899e24d893a268800e0ed9ee2015810631284ea00d814a17592f652640cb00182fa0138672199867a032808a0739f8e05888f631c89c604682da16f418b17882c5046c00e001831a00d40cb0138672199800623d84ea5a39f92013867200188f6058802e0cc9cfe03280361478539013c00623d80361688032013808a73f800609e811a057866a073411b001804e092800e178867e046863a0b1411b013824a001824e090818a73f808a09e800e19f828e30e960a0469cbe01c864a35541a7590839e5b1404f0139c7a17e800623d8e3e377867d067d9e60a583866b0404f01381230ec8005033c53a00d404f0019cfe013828e582802e0cc816223d803660480cb0588032295a03634580ea2619e5a0709cbd013c0060cc803273f85a219780ae058804e80d8d12078830e0cb404f001816200b85fa14780ae19786760028026168833200c9cfe032804e0c38122364889e05d81ca07e40cb00180ca73f80ce1688246094865e44e9c622bf8afa72f8d1222695b622740cb001819e73f816203280060b081a6085979a0e197b90b0c5fa0098006151853214498ce05440cb17e80ca009425f62c82165db40cb144815206c80c9067c00673f80cf0b0825e033821606797510b0c2c20d1821661343475e383865e442c362882165d6425f0e7839279440cf626838a6254057268893a24c899e01590825b780ce0e49681069d8f20e198d9048ca460b080ea0488246092825206989a63d49cbd069c5fa29182c203a8afa2bf81620028c6200985a2197889a1448362344804e09789b25f3415f378815e37781a6001867a05786763778d1e0a3960a1e287960cf8d22340809e035832f364889d0c6c5e2175932d0a0c3865a7415f19e8676010403b00e927e0a0832d04cc84204c413704d92fa0579341089c23208981d90bcc15a006420360187ae08040b31f780561f580b1005c91600588024f8420b2c086bd04cc05604c820a0e683aa65b420b6af8392678413f178814500dc5a200d404b0e5983900bc04a00b8c3903bdca600140e300182f204f403700d814502aca561e5835100dc006009820a011831a009820a01180060ee84be00d8dde0ad80ee0a280e248680aa3a2834681142b70099e9a537950617782b5061de565374047785822200181f618e80461eb8185082c026426403708880323758f2a1929cea08280363f043bb16889c252143b7095808a09e43b30cc9c85018c0620ae416705980050e0cca60e0412b313812902fc67202f411333c81110ebc03207343970e498210e0c5ba59f437f0df960e58c83a6587437f0df839e0ea96b90dfd6ea0e896a90dec37a6c643770df83820dd97510e0c3a20e997590dfd7b65d9839e5f8437b0ea998d07cc7462d281f10ddc3aa5e84127322812631f430716983050dccca63554277)) (q (ReplayFast.packedGroup 6 0x12c03e010804e20c800e262800603b8666009822e1e2808226c808e18ea1522d081f2063813606f8049010c04e20c800e04e81422629aba8548b4a01f91f201680560749db23128c6606e82ce7f3805d00fc0ee00f866601085a2003404301d91f20af8055000c002014806e01040530149fa9000c0020149b35022c00e03b800616c8666022400b0028215024c00a04640030028001023c00a03d408b0029809021c00a040408300287e901fc00a801407b0029f9901dc00a79940630028f7d010c00a675403f002804100dc036053400f002800600f806203d800e03b8016675980a0009c7a01bc3a200c400f002867a00f8006003806306185e2175954d00fc0160028062001803e177800d00fc062001803e178828a48640630a292620a28016001922e175803d016c00a19f40530e98051015c00a041403f002800d009c00a03f980a4c8883200f802604b829900fc00a0698359009c00a00d82e23df802682e403300280326be84ca002805a6f0803e168823e31580321ef9e0e211875e1b880566728042125812a59c82ea1e080d201b4057002805a6f09d26002803e0169bc2168823e3159e0e00c87821259a4a0459afa28f9b866aa83fa1ef875e07e806203297e20248055018c00a00f805a6f080326be8086018406f3da9b99016c00a01697e200c81b26be405b00280326be84ca2db805a00180820a78056045808e5da8752458a09e19080a1016c006002805a00c80426be81fa00f806e120806202e805607f807a08c9ee22059cad01bc00a016803e04580426be96ea5bb83020b281ee752823a64d81fe018c1b25f8403f00280625f8803e0029baa06f9af9018c00a079405b002805a1329af9016c00a016803e5f8405b037800a61a819a5f8403f002867a06b823d00cc00a19e85a208f402700280260b7803e23d82f6582828e1df8afa08d402700c800a29582de009805a00f960a01b800a0b7960a295802601681b632682661e680e9016c00a217828e0a98b0206d4027002802602b878a20c82de00f980a03d828e27f89f20228a560848ac63218a9604e8d1600d821e062402700282de295803e582828e01b80ea01889f627f802633c8d0a01d813a016407727f89f66f1819101bcafa2bf8235018c00a0b7803e0a3960a29580ea1df8236326803206d402731a89fe02b811204e802500fd68e2c08072343803d009c9f6009805b07aa03500fc00a84d8261009c2fe06440230029715007c00a36a9c9d002c2d20928022007803219d8026001867219785fa00f822202d81e27009fb6013800a01b811601682523449a5e049889900fc06209280764b2800600f8026168809622782b2097406309280764b2867200180220188026168817613382b2025999901dc5fa1978672001801e00985a281f9dc622782b21339732662406b01f810a03e81c67b6822a21f403f092806a00c8d1219c800619785fa00fa07e048810a0d5889201d878a031407717e865e001802201885a23fd815601d406b197806a00c92ca00f809700985a20b18cbe035406b0078026001867265e806a013878a067809606f81aa6144097013879a01e802200c80564e485fa0919eda0779cbe058403f01e803e0768226830406b58f82825b04023018865e00840630b4806219d8026092809619c81b20d94063001867600982d209282520918672018804e295913a026877e1e595fe01a8955026c0aa0134097025867600997725d1854660540970b4800619c8062013878a09286760948096026838606f99e9026c676009836602a820d025c2d20018672018804e1e2824a0078676009836e34480c5018c01e19d972a018972d015c07a0458055024c232458406300786765ca838e621401f0ae867205a865e19d811e0c1881e00985a217e824a09182d600780da2788a02742817e0188d12224847631f95fe00280a60d5810a56d406300789e2742824a009815209d83a257d95f20184073295820901acc9a815402301a800600880067298db22078ce201c800600c820635081d6764888a2eb895278086722a78092243815a042832d024c3160ec82720cb407300c807278080920bc800901cc0723709e02024800a00c815a0b14093001806a008407301a8db20018072008c0ee0084073001881e350892a00280720c486722079c2e001888a2c19e02328807700c8026007815a6589dca13d9dc501cc81e70b800625089a619c8ca2729824d01ac00636c888a09a881e254894224a9e023389c2e0138032052806a34a86720b881ca328807200981c209281820548c2e006406b01a804d01ccb4a081402336c881e2228b0670b826236c881e254892a00883ae095402378080f636c9c2e0c69e0203d8db2338806a00d80227578131008de0236c9c2e00d80220ad8dc201d406b7808db270b80f600c814204e80a201c40230ab80f1005c676001867a02581fa0278022047807a07f898a03b801658d837e059832600f866a03e810a0308242) (ReplayFast.packedGroup 3 0x2c9813e00c401300280060048279009c0ee001801e00285a20008292009898a043801205c80b200e9be9009c00616880ee0078002199800a047802200382a66ae802a073845600682c62c99bea06a9891007c5a2003800a0a980ee001804e2c0832a01c898a0d281966ae801e16e8062051400b168803e013898a03b8006009832a003822e6ae807a1df89363528d520bd804a01a804200da032002404b00f804e2628006003822e009832a6ae807a0228daa47c404302980e6019402700180ee00f8042199804e0098832003878a02089b2854804a0a8905a43b90ae0b98085))) (q (ReplayFast.packedGroup 2 0x38002023801a18d836a01682ee05c9db6004401b00085a2023800e001850601180130628035000c5a2003822e00280ee0018012854968e0008022024811e0d383260b28a0200b80bd004c5a203b8006007809203b8006007800a16880020a4866600382a600980126ae81ce00682c6) (ReplayFast.packedGroup 1 0x5800a00185a2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  intro h8 h16 h70 h78 h84 h90 h92 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u91 := (R u124 (R u96 (R u92 (zu 27 1 [26,31,59] (by decide)) 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 (zu 27 1 [31,11,59] (by decide)) 92) 96) 124)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25099 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1152,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z1152,Z1152⟩,⟨(R u8 Z2065 8),(zp false [3,39,53] [] 0 0 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(zu 55 0 [54,63,23] (by decide))⟩,⟨⟨(R (R Z190 u72 72) u84 84),(zp true [28,38] [32] 0 1 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1278,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),Z1278,Z1278⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u124 (R u92 (zu 59 1 [58,63,27] (by decide)) 92) 124)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u96 (R u78 Z1559 78) 96),(zp false [17,18] [46] 0 1 (by decide)),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨bk113.1.2.1.1.1,(zp false [18,20,23] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R (R Z983 u84 84) u91 91),(zp true [14,22,62] [] 0 0 (by decide)),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1866,(zp false [29,63] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨bk113.2.2.1.1.1,(zp false [23,29,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [19,22] [16] 1 0 (by decide)) u84 84),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1168,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1168,Z1168⟩,⟨(R Z2099 u72 72),(zp false [6,20,53] [] 0 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zp true [47,55] [32] 0 1 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1326,(zp true [28,41,47] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨bk109.1.2.2.1.1,(zp false [17,18,23] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u91 91),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u96 Z1606 96),(zp false [17,63] [40] 1 0 (by decide)),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨bk49.1.2.1.1.2.2,(zp false [18,29,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 18 3 (by decide))⟩,⟨⟨Z1042,(zp true [14,38,47] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨bk45.1.1.2.2.2.1,(zp false [3,9,57] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2763,(zp false [24,29,30] [] 0 0 (by decide)),Z2763,Z2763⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [21,28] [16] 1 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1188,(zp true [21,47,62] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z2203,(zp false [6,39,51] [] 0 0 (by decide)),Z2203,Z2203⟩,(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨(R Z347 u72 72),(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1477,(zp true [37,41,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.2.1.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u76 76) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [20,39] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.1.1.1,(zp false [20,23,53] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 24 3 (by decide))⟩,⟨⟨Z1095,(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),Z1095,Z1095⟩,⟨(R u70 Z1982 70),(zp false [3,18,51] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2805,(zp false [29,30,51] [] 0 0 (by decide)),Z2805,Z2805⟩,(zb 57 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u8 Z1207 8),(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨bk107.1.2.2.1.1,(zp false [9,18,29] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u60 60)⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R (R (zp true [11,21,25] [] 0 0 (by decide)) u76 76) u90 90),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1514,(zp false [3,29] [40] 1 0 (by decide)),Z1514,Z1514⟩,⟨(R Z2485 u80 80),(zp false [17,29,39] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(zu 63 0 [61,55,47] (by decide))⟩,⟨⟨Z905,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z905,Z905⟩,⟨Z1784,(zp false [23,57] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨(R Z2654 u60 60),(zp false [20,39,57] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩,(zb 33 2 (by decide))⟩,⟨⟨(R u70 Z1129 70),(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2038,(zp false [3,24,29] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2833,(zp false [29,53,54] [] 0 0 (by decide)),Z2833,Z2833⟩,(zb 62 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1156,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1156,Z1156⟩,⟨(R u8 Z2069 8),(zp false [3,51,54] [] 0 0 (by decide)),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R (R Z1302 u90 90) u91 91),(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨bk45.1.2.1.2.1,(zp false [9,29,30] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R u124 (R u92 (zu 59 1 [57,51,27] (by decide)) 92) 124)⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1585,(zp false [17,23] [46] 0 1 (by decide)),Z1585,Z1585⟩,⟨bk113.1.2.1.1.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 11 4 (by decide))⟩,⟨⟨(R Z988 u91 91),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1877,(zp false [53,63] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.2.2.2.2,(zp false [23,30,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1176,(R (zp true [21,26,47] [] 0 0 (by decide)) u91 91),Z1176,Z1176⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [6,23,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,(zu 55 1 [54,51,23] (by decide))⟩,⟨⟨(R u8 Z307 8),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1371,(zp true [28,47,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk109.2.1.2.1.1,(zp false [17,18,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1613,(zp false [18,29] [40] 1 0 (by decide)),Z1613,Z1613⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,29,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 20 1 (by decide))⟩,⟨⟨Z1065,(zp true [14,47,62] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2776,(zp false [24,29,63] [] 0 0 (by decide)),Z2776,Z2776⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zp true [21,55] [32] 0 1 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1192,(R (zp true [22,26,47] [] 0 0 (by decide)) u91 91),Z1192,Z1192⟩,⟨bk43.2.1.1.1.1,(zp false [6,53,63] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk49.2.2.2.1.1⟩,⟨⟨(R Z351 u72 72),(R (R (zp true [11,19,21] [] 0 0 (by decide)) u76 76) u84 84),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1493,(zp true [38,47,55] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,23,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u76 76) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1731,(zp false [20,54] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.2.1.1,(zp false [20,24,30] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z1100,(R (R (zp true [19,25,28] [] 0 0 (by decide)) u84 84) u90 90),Z1100,Z1100⟩,⟨(R u70 Z1987 70),(zp false [3,20,29] [] 0 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2810,(zp false [29,33,39] [] 0 0 (by decide)),Z2810,Z2810⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1214,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1214,Z1214⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,21,37] [] 0 0 (by decide)) u76 76),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1519,(zp false [3,51] [46] 0 1 (by decide)),Z1519,Z1519⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(R u124 (R u96 (zu 63 1 [62,59,31] (by decide)) 96) 124)⟩,⟨⟨(R (R Z930 u84 84) u90 90),(zp true [14,21,28] [] 0 0 (by decide)),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨bk107.1.1.2.2.1.1,(zp false [29,30] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2666,(zp false [20,57,63] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 35 2 (by decide))⟩,⟨⟨Z1134,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z1134,Z1134⟩,⟨Z2046,(zp false [3,29,30] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2837,(zp false [29,57,63] [] 0 0 (by decide)),Z2837,Z2837⟩,(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zp true [14,37] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,(zp true [21,22,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2081,(zp false [6,17,23] [] 0 0 (by decide)),Z2081,Z2081⟩,(zu 55 0 [51,63,39] (by decide))⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1312,(R (zp true [26,37,47] [] 0 0 (by decide)) u91 91),Z1312,Z1312⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u124 (R u92 (zu 59 1 [63,43,27] (by decide)) 92) 124)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [11,25,41] [] 0 0 (by decide)) u76 76) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1589,(zp false [17,29] [46] 0 1 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.1.2.2.2,(zp false [18,23,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 17 1 (by decide))⟩,⟨⟨Z995,(R (zp true [14,26,62] [] 0 0 (by decide)) u91 91),Z995,Z995⟩,⟨Z1883,(zp false [3,6,23] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2748,(zp false [23,39,57] [] 0 0 (by decide)),Z2748,Z2748⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨Z35,(R (R (zp true [19,61] [16] 1 0 (by decide)) u84 84) u126 126),Z35,Z35⟩,⟨Z1180,(zp true [21,28,55] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,29,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨Z320,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),Z320,Z320⟩,⟨(R Z1381 u28 28),(zp true [35,37,47] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.2.2.1.1.1,(zp false [17,20,24] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 61 0 [63,57,29] (by decide))⟩,⟨⟨Z750,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u76 76) u126 126),Z750,Z750⟩,⟨(R u96 Z1653 96),(zp false [20,23] [46] 0 1 (by decide)),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨bk113.2.1.1.1.1,(zp false [18,30,57] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 22 3 (by decide))⟩,⟨⟨Z1076,(R (zp true [19,21,47] [] 0 0 (by decide)) u84 84),Z1076,Z1076⟩,⟨Z1944,(zp false [3,17,51] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨(R Z2784 u126 126),(zp false [24,30,63] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [22,26] [16] 1 0 (by decide)) u91 91),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1196,(zp true [22,28,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨(R u43 Z2225 43),(zp false [9,17,29] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R u8 Z360 8),(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1500,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z1500,Z1500⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,24,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u76 76) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1756,(zp false [20,63] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.1.1.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 28 1 (by decide))⟩,⟨⟨Z1108,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u84 84) u90 90),Z1108,Z1108⟩,⟨Z1996,(zp false [3,23,29] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2818,(zp false [29,33,63] [] 0 0 (by decide)),Z2818,Z2818⟩,(zb 61 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u96 Z1229 96),(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,23,24] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u124 bk107.2.2.2.2.1.2 124)⟩,⟨⟨Z459,(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76),Z459,Z459⟩,⟨Z1537,(zp false [6,29] [40] 1 0 (by decide)),Z1537,Z1537⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R u124 (R u96 (zu 63 1 [59,47,31] (by decide)) 96) 124)⟩,⟨⟨Z936,(zp true [14,21,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1837,(zp false [29,51] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨Z2681,(zp false [23,24,57] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 38 3 (by decide))⟩,⟨⟨(R u70 Z1138 70),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u8 Z2053 8),(zp false [3,29,53] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2841,(zp false [39,51,54] [] 0 0 (by decide)),Z2841,Z2841⟩,(R (R (zp true [11,25] [16] 1 0 (by decide)) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [14,55] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1164,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u90 90) u91 91),Z1164,Z1164⟩,⟨Z2089,(zp false [6,18,29] [] 0 0 (by decide)),Z2089,Z2089⟩,(zl 55 0 [54,53,63,39,23] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1316,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u91 91) u126 126),Z1316,Z1316⟩,⟨bk109.2.1.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,bk45.2.2.2.1.2.2⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1593 u32 32),(zp false [17,53] [40] 1 0 (by decide)),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,24,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 17 5 (by decide))⟩,⟨⟨Z1002,(zp true [14,28,62] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1887,(zp false [3,6,54] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2755,(zp false [23,53,57] [] 0 0 (by decide)),Z2755,Z2755⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [21,25] [16] 1 0 (by decide)) u90 90),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1184,(zp true [21,41,55] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2178,(zp false [6,29,63] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 55 1 [53,39,23] (by decide))⟩,⟨⟨Z343,(R (R (zp true [11,14,26] [] 0 0 (by decide)) u76 76) u91 91),Z343,Z343⟩,⟨Z1466,(zp true [35,38,55] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk45.2.1.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zl 61 0 [60,63,57,45,29] (by decide))⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u76 76) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 (R u92 Z1662 92) 96),(zp false [20,30] [40] 1 0 (by decide)),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 23 5 (by decide))⟩,⟨⟨Z1090,(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),Z1090,Z1090⟩,⟨(R u70 Z1973 70),(zp false [3,17,63] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2795,(zp false [24,53,63] [] 0 0 (by decide)),Z2795,Z2795⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [22,47] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1200,(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),Z1200,Z1200⟩,⟨bk107.2.1.1.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 57 0 [56,61,41] (by decide))⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R (zp true [11,19,55] [] 0 0 (by decide)) u76 76) u84 84),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1507,(zp false [3,17] [40] 1 0 (by decide)),Z1507,Z1507⟩,⟨(R u16 Z2455 16),(zp false [17,24,57] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z894,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u84 84) u90 90),Z894,Z894⟩,⟨Z1779,(zp false [23,29] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨(R Z2649 u60 60),(zp false [20,29,63] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u70 Z1124 70),(R (R (R (zp true [19,26,61] [] 0 0 (by decide)) u84 84) u91 91) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2021,(zp false [3,23,51] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2822,(zp false [29,39,63] [] 0 0 (by decide)),Z2822,Z2822⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [26,47] [32] 0 1 (by decide)) u91 91),Z161,Z161⟩,⟨(R (R Z1250 u72 72) u84 84),(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,23,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u124 (zu 59 1 [58,57,63] (by decide)) 124)⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [11,22,26] [] 0 0 (by decide)) u76 76) u91 91),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1545 u14 14) u32 32),(zp false [9,17] [40] 1 0 (by decide)),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,51,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨Z959,(R (zp true [14,22,26] [] 0 0 (by decide)) u91 91),Z959,Z959⟩,⟨Z1853,(zp false [29,54] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk49.2.1.2.2.1,(zp false [23,29,39] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 41 5 (by decide))⟩,⟨⟨Z1148,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1148,Z1148⟩,⟨(R u8 Z2058 8),(zp false [3,30,39] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(zu 55 0 [54,51,63] (by decide)),(R (zp true [11,35] [32] 0 1 (by decide)) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1153,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u84 84) u126 126),Z1153,Z1153⟩,⟨Z2066,(zp false [3,39,54] [] 0 0 (by decide)),Z2066,Z2066⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨(R (R Z191 u76 76) u84 84),(zp true [28,47] [16] 1 0 (by decide)),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1279,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),Z1279,Z1279⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [9,24,53] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,(R u124 (R u92 (zu 59 1 [58,51,27] (by decide)) 92) 124)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1572,(zp false [17,20] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,20,24] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 7 5 (by decide))⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1873,(zp false [30,54] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨bk113.2.2.2.1.1,(zp false [23,29,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [19,25] [16] 1 0 (by decide)) u84 84) u90 90),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1169,(R (zp true [21,26,28] [] 0 0 (by decide)) u91 91),Z1169,Z1169⟩,⟨(R Z2100 u72 72),(zp false [6,23,29] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (zp true [47,61] [16] 0 0 (by decide)) u126 126),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1327,(zp true [28,41,55] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u76 76) u91 91),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u96 Z1607 96),(zp false [17,63] [46] 0 1 (by decide)),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨bk113.1.2.2.1.1,(zp false [18,29,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 18 5 (by decide))⟩,⟨⟨Z1044,(zp true [14,41,47] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨bk109.1.1.2.1.1,(zp false [3,9,63] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2764,(zp false [24,29,51] [] 0 0 (by decide)),Z2764,Z2764⟩,(zb 53 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [21,37] [32] 0 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1189,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1189,Z1189⟩,⟨Z2204,(zp false [6,39,53] [] 0 0 (by decide)),Z2204,Z2204⟩,(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨(R Z348 u72 72),(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1487,(zp true [37,47,55] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [17,23,29] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [20,51] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,23,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 25 1 (by decide))⟩,⟨⟨Z1096,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u126 126),Z1096,Z1096⟩,⟨(R u70 Z1984 70),(zp false [3,18,54] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2807,(zp false [29,30,53] [] 0 0 (by decide)),Z2807,Z2807⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1208,(zp true [22,47,62] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,18,57] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨Z406,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u76 76) u91 91),Z406,Z406⟩,⟨Z1515,(zp false [3,29] [46] 0 1 (by decide)),Z1515,Z1515⟩,⟨(R Z2486 u80 80),(zp false [17,29,51] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(R (R (zl 63 0 [61,59,55,47,31] (by decide)) u32 32) u60 60)⟩,⟨⟨Z906,(zp true [14,21,22] [] 0 0 (by decide)),Z906,Z906⟩,⟨bk43.1.1.2.1.2.2,(zp false [23,63] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u124 Z2659 124),(zp false [20,39,63] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩,(zb 33 4 (by decide))⟩,⟨⟨Z1130,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1130,Z1130⟩,⟨Z2041,(zp false [3,24,39] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2834,(zp false [29,53,57] [] 0 0 (by decide)),Z2834,Z2834⟩,(zb 63 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zp true [14,22] [32] 0 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1157,(R (zp true [21,22,26] [] 0 0 (by decide)) u91 91),Z1157,Z1157⟩,⟨Z2076,(zp false [3,57,63] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 55 0 [53,63,39] (by decide))⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,29,33] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R u124 (R u92 (zu 59 1 [57,43,27] (by decide)) 92) 124)⟩,⟨⟨(R u16 Z576 16),(R (R (R (zp true [11,25,26] [] 0 0 (by decide)) u76 76) u90 90) u91 91),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1586,(zp false [17,24] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.1.1.1,(zp false [18,23,24] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 11 5 (by decide))⟩,⟨⟨Z990,(R (zp true [14,26,28] [] 0 0 (by decide)) u91 91),Z990,Z990⟩,⟨Z1879,(zp false [53,63] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.1,(zp false [23,39,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1177,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u91 91) u126 126),Z1177,Z1177⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,23,63] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨(R u8 Z308 8),(zp true [47,62] [16] 1 0 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1374,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z1374,Z1374⟩,⟨(R u109 Z2328 109),(zp false [17,18,54] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1614,(zp false [18,29] [46] 0 1 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,29,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨Z1067,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1067,Z1067⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2781 u126 126),(zp false [24,30,51] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1193,(R (zp true [22,26,62] [] 0 0 (by decide)) u91 91),Z1193,Z1193⟩,⟨bk43.1.2.2.2.1.1,(zp false [9,17,20] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨Z352,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u84 84),Z352,Z352⟩,⟨Z1494,(zp true [41,47,55] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,23,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1742,(zp false [20,54] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 26 3 (by decide))⟩,⟨⟨Z1102,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u84 84) u90 90),Z1102,Z1102⟩,⟨(R u70 Z1988 70),(zp false [3,20,39] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2815,(zp false [29,33,51] [] 0 0 (by decide)),Z2815,Z2815⟩,(zb 61 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u8 Z1217 8),(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u91 91),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,20,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk43.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1524,(zp false [6,17] [40] 1 0 (by decide)),Z1524,Z1524⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,29,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(R u96 (zu 63 1 [62,55,31] (by decide)) 96)⟩,⟨⟨(R (R Z931 u84 84) u90 90),(zp true [14,21,35] [] 0 0 (by decide)),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨bk107.1.1.2.2.2.2,(zp false [29,33] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u124 Z2668 124),(zp false [23,24,29] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩,(zb 37 1 (by decide))⟩,⟨⟨(R u70 Z1135 70),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u84 84) u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2047,(zp false [3,29,33] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2838,(zp false [30,39,63] [] 0 0 (by decide)),Z2838,Z2838⟩,(R (zp true [11,21] [16] 1 0 (by decide)) u76 76)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [14,38] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1161,(zp true [21,22,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2083,(zp false [6,17,29] [] 0 0 (by decide)),Z2083,Z2083⟩,(zu 55 0 [51,63,23] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [38,41] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1313,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u91 91) u126 126),Z1313,Z1313⟩,⟨bk109.1.2.2.2.1,(zp false [9,29,63] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u124 (R u92 (zu 59 1 [51,43,27] (by decide)) 92) 124)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1590,(zp false [17,39] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.2.2.1.1,(zp false [18,23,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 17 2 (by decide))⟩,⟨⟨Z996,(zp true [14,28,47] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1884,(zp false [3,6,29] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2749,(zp false [23,51,53] [] 0 0 (by decide)),Z2749,Z2749⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [19,62] [16] 1 0 (by decide)) u84 84),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1181,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1181,Z1181⟩,⟨Z2155,(zp false [6,29,51] [] 0 0 (by decide)),Z2155,Z2155⟩,(zu 55 1 [53,51,23] (by decide))⟩,⟨⟨Z340,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z340,Z340⟩,⟨(R Z1382 u28 28),(zp true [35,37,55] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.2.2.1.1.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 61 0 [63,53,29] (by decide))⟩,⟨⟨Z767,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z767,Z767⟩,⟨(R u96 (R u92 Z1656 92) 96),(zp false [20,24] [40] 1 0 (by decide)),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,30,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 23 0 (by decide))⟩,⟨⟨Z1077,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u84 84) u90 90),Z1077,Z1077⟩,⟨Z1955,(zp false [3,17,53] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2785 u126 126),(zp false [24,39,57] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zp true [22,28] [16] 1 0 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1197,(zp true [22,37,38] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1501,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),Z1501,Z1501⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,24,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1768,(zp false [23,29] [40] 0 0 (by decide)),Z1768,Z1768⟩,⟨Z2626,(zp false [20,29,51] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 28 2 (by decide))⟩,⟨⟨Z1110,(R (R (zp true [19,26,28] [] 0 0 (by decide)) u84 84) u91 91),Z1110,Z1110⟩,⟨Z2006,(zp false [3,23,30] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2819,(zp false [29,39,51] [] 0 0 (by decide)),Z2819,Z2819⟩,(zb 61 4 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (zp true [26,28] [16] 1 0 (by decide)) u91 91),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1231,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1231,Z1231⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,23,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u124 bk107.2.2.2.1.2.2 124)⟩,⟨⟨Z469,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u76 76) u126 126),Z469,Z469⟩,⟨(R (R Z1540 u14 14) u32 32),(zp false [6,29] [46] 0 1 (by decide)),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,39,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R u96 (zu 63 1 [55,47,31] (by decide)) 96)⟩,⟨⟨Z941,(zp true [14,21,47] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1838,(zp false [29,51] [46] 0 1 (by decide)),Z1838,Z1838⟩,⟨bk49.2.2.1.1.2.2,(zp false [23,24,63] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 41 1 (by decide))⟩,⟨⟨(R u70 Z1140 70),(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2054,(zp false [3,29,54] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2842,(zp false [39,53,54] [] 0 0 (by decide)),Z2842,Z2842⟩,(R (R (zp true [11,25] [32] 0 1 (by decide)) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1165,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1165,Z1165⟩,⟨Z2092,(zp false [6,18,54] [] 0 0 (by decide)),Z2092,Z2092⟩,(zl 55 0 [54,51,63,39,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zp true [38,62] [32] 0 1 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1317,(R (zp true [26,47,62] [] 0 0 (by decide)) u91 91),Z1317,Z1317⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,53,63] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,bk45.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u76 76) u91 91),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u96 Z1600 96),(zp false [17,53] [46] 0 1 (by decide)),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,24,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 18 0 (by decide))⟩,⟨⟨Z1005,(zp true [14,37,47] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1888,(zp false [3,9,17] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2756,(zp false [23,53,63] [] 0 0 (by decide)),Z2756,Z2756⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [21,25] [32] 0 1 (by decide)) u90 90),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1185,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1185,Z1185⟩,⟨Z2195,(zp false [6,30,39] [] 0 0 (by decide)),Z2195,Z2195⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨Z344,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z344,Z344⟩,⟨Z1467,(zp true [35,47,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk109.2.2.1.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zl 61 0 [60,63,53,45,29] (by decide))⟩,⟨⟨(R Z775 u80 80),(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u96 (R u92 Z1664 92) 96),(zp false [20,30] [46] 0 1 (by decide)),(R u96 (R u92 Z1664 92) 96),(R u96 (R u92 Z1664 92) 96)⟩,⟨bk49.2.1.1.2.2.2,(zp false [20,23,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 24 0 (by decide))⟩,⟨⟨Z1091,(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),Z1091,Z1091⟩,⟨Z1975,(zp false [3,18,23] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2796,(zp false [24,57,63] [] 0 0 (by decide)),Z2796,Z2796⟩,(zb 56 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [22,62] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1201,(zp true [22,38,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,17,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zu 57 0 [56,61,25] (by decide))⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84) u126 126),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1509,(zp false [3,17] [46] 0 1 (by decide)),Z1509,Z1509⟩,⟨Z2456,(zp false [17,24,63] [] 0 0 (by decide)),Z2456,Z2456⟩,(zu 63 0 [62,61,55] (by decide))⟩,⟨⟨Z895,(R (R (zp true [14,19,26] [] 0 0 (by decide)) u84 84) u91 91),Z895,Z895⟩,⟨Z1780,(zp false [23,51] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨(R Z2650 u60 60),(zp false [20,30,53] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1125,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u91 91),Z1125,Z1125⟩,⟨Z2025,(zp false [3,23,53] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2823,(zp false [29,51,53] [] 0 0 (by decide)),Z2823,Z2823⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨Z165,(R (R (zp true [26,61] [16] 1 0 (by decide)) u91 91) u126 126),Z165,Z165⟩,⟨Z1255,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),Z1255,Z1255⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,23,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u124 (zu 59 1 [58,57,51] (by decide)) 124)⟩,⟨⟨(R u78 Z503 78),(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u96 Z1547 96),(zp false [9,17] [46] 0 1 (by decide)),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨bk113.1.1.2.2.1,(zp false [17,53,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨Z960,(zp true [14,22,28] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1856,(zp false [29,63] [40] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.2.1,(zp false [23,29,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 42 0 (by decide))⟩,⟨⟨Z1149,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1149,Z1149⟩,⟨(R u8 Z2059 8),(zp false [3,30,63] [] 0 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(zu 55 0 [54,51,39] (by decide)),(R (zp true [11,37] [32] 0 1 (by decide)) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (R (zp true [11,61] [16] 1 0 (by decide)) u76 76) u126 126),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1154,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z1154,Z1154⟩,⟨(R u8 Z2067 8),(zp false [3,39,57] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(zu 55 0 [53,51,63] (by decide))⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(zp true [28,47] [32] 0 1 (by decide)),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1299,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1299,Z1299⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [9,24,57] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,(R u124 (zu 59 1 [57,63,43] (by decide)) 124)⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,22,55] [] 0 0 (by decide)) u76 76),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1583,(zp false [17,20] [46] 0 1 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.2.2.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨(R Z985 u84 84),(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1875,(zp false [30,63] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.1.2.2.2,(zp false [23,30,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [19,26] [16] 1 0 (by decide)) u84 84) u91 91),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1173,(R (zp true [21,26,38] [] 0 0 (by decide)) u91 91),Z1173,Z1173⟩,⟨(R Z2101 u72 72),(zp false [6,23,30] [] 0 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(zu 55 1 [54,53,23] (by decide))⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1328 u28 28),(zp true [28,47,55] [] 0 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk109.1.2.1.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u91 91) u126 126),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u96 Z1608 96),(zp false [18,20] [40] 1 0 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk113.1.2.2.1.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 19 3 (by decide))⟩,⟨⟨Z1063,(zp true [14,47,55] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨bk109.1.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2772,(zp false [24,29,53] [] 0 0 (by decide)),Z2772,Z2772⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zp true [21,47] [16] 1 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1190,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),Z1190,Z1190⟩,⟨Z2206,(zp false [6,39,54] [] 0 0 (by decide)),Z2206,Z2206⟩,(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨(R Z349 u72 72),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u126 126),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1488,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z1488,Z1488⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [17,23,30] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u76 76) u126 126),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [20,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.2.1,(zp false [20,23,63] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 25 4 (by decide))⟩,⟨⟨Z1097,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1097,Z1097⟩,⟨(R u70 Z1985 70),(zp false [3,18,63] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2808,(zp false [29,30,54] [] 0 0 (by decide)),Z2808,Z2808⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u8 Z1211 8),(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u124 (zu 57 1 [56,59,41] (by decide)) 124)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1516,(zp false [3,39] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,29,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(R u124 (zu 63 1 [62,59,55] (by decide)) 124)⟩,⟨⟨Z907,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z907,Z907⟩,⟨bk107.1.1.2.1.2.2,(zp false [23,63] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u124 Z2662 124),(zp false [20,53,57] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(zb 33 5 (by decide))⟩,⟨⟨(R u70 Z1131 70),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2043,(zp false [3,24,57] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2835,(zp false [29,53,63] [] 0 0 (by decide)),Z2835,Z2835⟩,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76)⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1158,(zp true [21,22,28] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2078,(zp false [6,9,29] [] 0 0 (by decide)),Z2078,Z2078⟩,(zu 55 0 [53,63,23] (by decide))⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zp true [35,47] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1305 u90 90),(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2312 45),(zp false [9,29,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 (zu 59 1 [63,51,43] (by decide)) 124)⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1587,(zp false [17,24] [46] 0 1 (by decide)),Z1587,Z1587⟩,⟨(R u113 Z2521 113),(zp false [18,23,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 14 4 (by decide))⟩,⟨⟨Z992,(R (zp true [14,26,47] [] 0 0 (by decide)) u91 91),Z992,Z992⟩,⟨Z1881,(zp false [3,6,18] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2734,(zp false [23,39,53] [] 0 0 (by decide)),Z2734,Z2734⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1178,(zp true [21,28,38] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,29,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨(R u8 Z309 8),(zp true [47,62] [32] 0 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1377,(zp true [28,55,62] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨Z2329,(zp false [17,18,63] [] 0 0 (by decide)),Z2329,Z2329⟩,(zu 61 0 [60,63,53] (by decide))⟩,⟨⟨Z724,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),Z724,Z724⟩,⟨Z1618,(zp false [18,51] [46] 0 1 (by decide)),Z1618,Z1618⟩,⟨bk113.1.2.2.2.1,(zp false [18,30,51] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 20 3 (by decide))⟩,⟨⟨Z1068,(zp true [14,55,62] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1939,(zp false [3,17,29] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R Z2782 u126 126),(zp false [24,30,53] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩,(zb 54 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1194,(zp true [22,28,47] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk43.1.2.1.2.2.2,(zp false [9,17,23] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R (R (zp true [11,19,25] [] 0 0 (by decide)) u76 76) u84 84) u90 90),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1497,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),Z1497,Z1497⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,23,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1754,(zp false [20,57] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.1.1.2.2,(zp false [20,29,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 26 4 (by decide))⟩,⟨⟨Z1104,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u90 90),Z1104,Z1104⟩,⟨(R u70 Z1989 70),(zp false [3,20,57] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2816,(zp false [29,33,53] [] 0 0 (by decide)),Z2816,Z2816⟩,(zb 61 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u8 Z1220 8),(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u91 91),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u107 Z2241 107),(zp false [9,20,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1526,(zp false [6,20] [40] 1 0 (by decide)),Z1526,Z1526⟩,⟨(R u49 Z2505 49),(zp false [17,30,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u124 (zu 63 1 [59,55,47] (by decide)) 124)⟩,⟨⟨(R (R Z933 u84 84) u90 90),(zp true [14,21,37] [] 0 0 (by decide)),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨bk107.1.1.2.2.2.1,(zp false [29,33] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u124 Z2671 124),(zp false [23,24,30] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩,(zb 37 4 (by decide))⟩,⟨⟨Z1136,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1136,Z1136⟩,⟨Z2048,(zp false [3,29,39] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2839,(zp false [30,54,63] [] 0 0 (by decide)),Z2839,Z2839⟩,(R (zp true [11,21] [32] 0 1 (by decide)) u76 76)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1162,(zp true [21,22,55] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2086,(zp false [6,17,53] [] 0 0 (by decide)),Z2086,Z2086⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(zp true [38,47] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1314,(R (zp true [26,41,47] [] 0 0 (by decide)) u91 91),Z1314,Z1314⟩,⟨bk109.2.1.1.1.1,(zp false [9,30,57] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u124 (zl 59 1 [58,57,63,51,43] (by decide)) 124)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [11,25,55] [] 0 0 (by decide)) u76 76) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1591,(zp false [17,39] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.1.2.2.1,(zp false [18,23,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨Z999,(zp true [14,28,55] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1885,(zp false [3,6,30] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2750,(zp false [23,51,54] [] 0 0 (by decide)),Z2750,Z2750⟩,(zb 48 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [21,22] [16] 1 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1182,(zp true [21,37,47] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z2175,(zp false [6,29,53] [] 0 0 (by decide)),Z2175,Z2175⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨Z341,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z341,Z341⟩,⟨(R Z1383 u28 28),(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.2.1.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R Z772 u80 80),(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 (R u92 Z1658 92) 96),(zp false [20,29] [40] 1 0 (by decide)),(R u96 (R u92 Z1658 92) 96),(R u96 (R u92 Z1658 92) 96)⟩,⟨bk113.1.2.1.2.1,(zp false [18,51,54] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z1082,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u91 91),Z1082,Z1082⟩,⟨(R Z1967 u6 6),(zp false [3,17,54] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2786 u126 126),(zp false [24,39,63] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩,(zb 55 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [22,38] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1198,(zp true [22,37,47] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1503,(zp true [47,55,62] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,24,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u76 76) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1769,(zp false [23,29] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨Z2628,(zp false [20,29,53] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 29 2 (by decide))⟩,⟨⟨Z1113,(R (R (zp true [19,26,37] [] 0 0 (by decide)) u84 84) u91 91),Z1113,Z1113⟩,⟨Z2017,(zp false [3,23,33] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2820,(zp false [29,39,53] [] 0 0 (by decide)),Z2820,Z2820⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (zp true [26,38] [32] 0 1 (by decide)) u91 91),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u96 Z1236 96),(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨bk43.2.1.2.1.1,(zp false [9,23,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,bk107.2.2.2.1.1⟩,⟨⟨Z475,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z475,Z475⟩,⟨(R Z1541 u32 32),(zp false [6,30] [46] 0 1 (by decide)),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨Z957,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z957,Z957⟩,⟨Z1849,(zp false [29,53] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.1.2.2.2.2,(zp false [23,29,30] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 41 2 (by decide))⟩,⟨⟨(R u70 Z1141 70),(R (R (zp true [19,37,61] [] 0 0 (by decide)) u84 84) u126 126),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u8 Z2056 8),(zp false [3,29,57] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2843,(zp false [39,53,63] [] 0 0 (by decide)),Z2843,Z2843⟩,(R (zp true [11,28] [16] 1 0 (by decide)) u76 76)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1166,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1166,Z1166⟩,⟨(R Z2097 u72 72),(zp false [6,20,23] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(zl 55 0 [53,51,63,39,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zp true [41,47] [32] 0 1 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1324,(zp true [28,37,47] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk109.2.1.1.1.2,(zp false [9,57,63] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,bk45.2.2.2.2.2.2⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u76 76) u91 91),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u96 Z1601 96),(zp false [17,57] [40] 1 0 (by decide)),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 18 1 (by decide))⟩,⟨⟨Z1008,(zp true [14,37,55] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1889,(zp false [3,9,29] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2757,(zp false [23,54,63] [] 0 0 (by decide)),Z2757,Z2757⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(R (zp true [21,26] [16] 1 0 (by decide)) u91 91),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1186,(zp true [21,47,55] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2201,(zp false [6,33,39] [] 0 0 (by decide)),Z2201,Z2201⟩,(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨Z345,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z345,Z345⟩,⟨Z1468,(zp true [37,38,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.2.1.2.2.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z776,(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),Z776,Z776⟩,⟨(R u96 (R u92 Z1669 92) 96),(zp false [20,33] [40] 1 0 (by decide)),(R u96 (R u92 Z1669 92) 96),(R u96 (R u92 Z1669 92) 96)⟩,⟨bk49.2.1.1.1.2.1,(zp false [20,23,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 24 1 (by decide))⟩,⟨⟨Z1093,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1093,Z1093⟩,⟨(R u70 Z1976 70),(zp false [3,18,29] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2797,(zp false [29,30,33] [] 0 0 (by decide)),Z2797,Z2797⟩,(zb 57 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [25,26] [16] 1 0 (by decide)) u90 90) u91 91),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1202,(zp true [22,41,47] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,18,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zu 57 0 [56,41,25] (by decide))⟩,⟨⟨(R u8 Z372 8),(R (R (zp true [11,19,62] [] 0 0 (by decide)) u76 76) u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1510,(zp false [3,20] [40] 1 0 (by decide)),Z1510,Z1510⟩,⟨(R Z2483 u80 80),(zp false [17,29,30] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨Z898,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z898,Z898⟩,⟨Z1781,(zp false [23,53] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨Z2651,(zp false [20,30,63] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 33 0 (by decide))⟩,⟨⟨(R u70 Z1127 70),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2029,(zp false [3,23,57] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2828,(zp false [29,51,54] [] 0 0 (by decide)),Z2828,Z2828⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (zp true [26,62] [16] 1 0 (by decide)) u91 91),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1275,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1275,Z1275⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u124 (R u92 (zu 59 1 [58,57,27] (by decide)) 92) 124)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 (R u78 Z1548 78) 96),(zp false [9,20] [40] 1 0 (by decide)),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z962,(zp true [14,22,47] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1862,(zp false [29,63] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.1.2.2,(zp false [23,29,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 42 1 (by decide))⟩,⟨⟨Z1150,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1150,Z1150⟩,⟨(R u8 Z2062 8),(zp false [3,33,39] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(zu 55 0 [54,51,23] (by decide)),(R (zp true [11,38] [32] 0 1 (by decide)) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(R (R (zp true [11,61] [32] 0 1 (by decide)) u76 76) u126 126),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z1155,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u126 126),Z1155,Z1155⟩,⟨(R u8 Z2068 8),(zp false [3,39,63] [] 0 0 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(zp true [28,55] [32] 0 1 (by decide)),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u124 (R u92 (zu 59 1 [57,63,27] (by decide)) 92) 124)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u76 76) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1584,(zp false [17,23] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,20,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 9 4 (by decide))⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1876,(zp false [30,63] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.2.2.1,(zp false [23,30,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1175,(R (zp true [21,26,41] [] 0 0 (by decide)) u91 91),Z1175,Z1175⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,23,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨Z300,(R (zp true [47,61] [32] 0 0 (by decide)) u126 126),Z300,Z300⟩,⟨(R Z1330 u28 28),(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk109.1.2.1.1.2,(zp false [17,18,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1612,(zp false [18,23] [46] 0 1 (by decide)),Z1612,Z1612⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 20 0 (by decide))⟩,⟨⟨Z1064,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1064,Z1064⟩,⟨bk109.1.1.2.1.2,(zp false [3,17,20] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2773,(zp false [24,29,57] [] 0 0 (by decide)),Z2773,Z2773⟩,(zb 53 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zp true [21,47] [32] 0 1 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1191,(R (zp true [22,26,28] [] 0 0 (by decide)) u91 91),Z1191,Z1191⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,51,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R Z350 u72 72),(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1489,(zp true [37,47,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [17,23,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [20,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,24,29] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 26 1 (by decide))⟩,⟨⟨Z1099,(R (R (R (zp true [19,25,26] [] 0 0 (by decide)) u84 84) u90 90) u91 91),Z1099,Z1099⟩,⟨Z1986,(zp false [3,20,23] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2809,(zp false [29,30,63] [] 0 0 (by decide)),Z2809,Z2809⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u8 Z1213 8),(zp true [22,55,62] [] 0 0 (by decide)),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,20,24] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u124 (zu 57 1 [59,49,41] (by decide)) 124)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1517,(zp false [3,39] [46] 0 1 (by decide)),Z1517,Z1517⟩,⟨bk49.1.1.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(R u124 (zu 63 1 [62,59,47] (by decide)) 124)⟩,⟨⟨Z908,(R (zp true [14,21,26] [] 0 0 (by decide)) u91 91),Z908,Z908⟩,⟨bk107.1.1.2.2.1.2,(zp false [24,63] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u124 Z2665 124),(zp false [20,53,63] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩,(zb 35 0 (by decide))⟩,⟨⟨(R u70 Z1133 70),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2044,(zp false [3,24,63] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2836,(zp false [29,54,63] [] 0 0 (by decide)),Z2836,Z2836⟩,(R (R (zp true [11,19] [16] 1 0 (by decide)) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zp true [14,28] [32] 0 1 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1159,(zp true [21,22,35] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2080,(zp false [6,17,18] [] 0 0 (by decide)),Z2080,Z2080⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zp true [37,55] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1306 u91 91),(R (zp true [26,28,62] [] 0 0 (by decide)) u91 91),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R u124 (R u92 (zu 59 1 [63,51,27] (by decide)) 92) 124)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u76 76) u90 90),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1588,(zp false [17,29] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨Z2522,(zp false [18,23,30] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 17 0 (by decide))⟩,⟨⟨Z993,(R (zp true [14,26,55] [] 0 0 (by decide)) u91 91),Z993,Z993⟩,⟨Z1882,(zp false [3,6,20] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2743,(zp false [23,39,54] [] 0 0 (by decide)),Z2743,Z2743⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1179,(zp true [21,28,47] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,29,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨(R u8 Z310 8),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1378,(zp true [35,37,38] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 61 0 [63,57,53] (by decide))⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u96 (R u92 Z1652 92) 96),(zp false [20,23] [40] 1 0 (by decide)),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,30,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 20 5 (by decide))⟩,⟨⟨Z1070,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1070,Z1070⟩,⟨Z1943,(zp false [3,17,39] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2783,(zp false [24,30,57] [] 0 0 (by decide)),Z2783,Z2783⟩,(zb 54 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1195,(zp true [22,28,55] [] 0 0 (by decide)),Z1195,Z1195⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,17,24] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u8 Z359 8),(R (R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84) u91 91),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1499,(zp true [41,47,62] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,23,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1755,(zp false [20,57] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.1.2.2.2,(zp false [20,29,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 26 5 (by decide))⟩,⟨⟨Z1106,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u84 84) u90 90) u126 126),Z1106,Z1106⟩,⟨Z1990,(zp false [3,23,24] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2817,(zp false [29,33,54] [] 0 0 (by decide)),Z2817,Z2817⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),Z141,Z141⟩,⟨(R Z1223 u32 32),(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2242,(zp false [9,20,63] [] 0 0 (by decide)),Z2242,Z2242⟩,(R u124 bk107.2.2.2.2.1.1 124)⟩,⟨⟨Z455,(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),Z455,Z455⟩,⟨Z1528,(zp false [6,20] [46] 0 1 (by decide)),Z1528,Z1528⟩,⟨bk113.1.1.1.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R u124 (R u96 (zu 63 1 [59,55,31] (by decide)) 96) 124)⟩,⟨⟨(R Z934 u90 90),(zp true [14,21,38] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨bk107.1.2.1.1.1,(zp false [29,39] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R Z2677 u84 84),(zp false [23,24,53] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 38 0 (by decide))⟩,⟨⟨(R u70 Z1137 70),(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2049,(zp false [3,29,51] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2840,(zp false [39,51,53] [] 0 0 (by decide)),Z2840,Z2840⟩,(R (zp true [11,22] [32] 0 1 (by decide)) u76 76)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [14,47] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1163,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1163,Z1163⟩,⟨Z2087,(zp false [6,18,20] [] 0 0 (by decide)),Z2087,Z2087⟩,(zu 55 0 [63,39,23] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [38,55] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1315,(R (zp true [26,47,55] [] 0 0 (by decide)) u91 91),Z1315,Z1315⟩,⟨bk109.1.2.2.1.2,(zp false [9,39,57] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u76 76) u90 90) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1592,(zp false [17,51] [46] 0 1 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.1.2.1,(zp false [18,23,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 17 4 (by decide))⟩,⟨⟨Z1001,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1001,Z1001⟩,⟨Z1886,(zp false [3,6,39] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2754,(zp false [23,53,54] [] 0 0 (by decide)),Z2754,Z2754⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [21,22] [32] 0 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1183,(zp true [21,41,47] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z2176,(zp false [6,29,54] [] 0 0 (by decide)),Z2176,Z2176⟩,(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨Z342,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u90 90),Z342,Z342⟩,⟨(R Z1385 u28 28),(zp true [35,37,62] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.2.1.2.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zl 61 0 [60,63,57,53,45] (by decide))⟩,⟨⟨(R Z773 u80 80),(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u96 Z1660 96),(zp false [20,29] [46] 0 1 (by decide)),(R u96 Z1660 96),(R u96 Z1660 96)⟩,⟨Z2575,(zp false [20,23,24] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 23 2 (by decide))⟩,⟨⟨Z1089,(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),Z1089,Z1089⟩,⟨(R Z1968 u6 6),(zp false [3,17,57] [] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2787,(zp false [24,53,57] [] 0 0 (by decide)),Z2787,Z2787⟩,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zp true [22,47] [16] 1 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1199,(zp true [22,37,55] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,17,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R u8 Z363 8),(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1506,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1506,Z1506⟩,⟨Z2435,(zp false [17,24,53] [] 0 0 (by decide)),Z2435,Z2435⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z883,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z883,Z883⟩,⟨Z1774,(zp false [23,29] [46] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2647,(zp false [20,29,54] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 30 2 (by decide))⟩,⟨⟨Z1122,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u91 91),Z1122,Z1122⟩,⟨Z2020,(zp false [3,23,39] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2821,(zp false [29,39,54] [] 0 0 (by decide)),Z2821,Z2821⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (zp true [26,47] [16] 1 0 (by decide)) u91 91),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u96 Z1242 96),(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [11,22,25] [] 0 0 (by decide)) u76 76) u90 90),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1544 u14 14),(zp false [6,54] [46] 0 1 (by decide)),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 0 2 (by decide))⟩,⟨⟨Z958,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z958,Z958⟩,⟨Z1850,(zp false [29,53] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk49.2.2.1.2.1,(zp false [23,29,33] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 41 4 (by decide))⟩,⟨⟨Z1143,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),Z1143,Z1143⟩,⟨Z2057,(zp false [3,29,63] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2844,(zp false [51,53,54] [] 0 0 (by decide)),Z2844,Z2844⟩,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [14,62] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1167,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1167,Z1167⟩,⟨(R Z2098 u72 72),(zp false [6,20,29] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zp true [47,55] [16] 1 0 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1325,(zp true [28,38,47] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [11,26,41] [] 0 0 (by decide)) u76 76) u91 91),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u96 Z1602 96),(zp false [17,57] [46] 0 1 (by decide)),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨(R Z1010 u28 28),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨bk45.1.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2759,(zp false [23,57,63] [] 0 0 (by decide)),Z2759,Z2759⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [21,26] [32] 0 1 (by decide)) u91 91),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1187,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z1187,Z1187⟩,⟨Z2202,(zp false [6,33,54] [] 0 0 (by decide)),Z2202,Z2202⟩,(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨Z346,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z346,Z346⟩,⟨Z1471,(zp true [37,38,55] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [17,20,63] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u96 (R Z1675 u80 80) 96),(zp false [20,39] [40] 1 0 (by decide)),(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨bk49.2.1.1.2.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 24 2 (by decide))⟩,⟨⟨Z1094,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z1094,Z1094⟩,⟨(R u70 Z1979 70),(zp false [3,18,39] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2802,(zp false [29,30,39] [] 0 0 (by decide)),Z2802,Z2802⟩,(zb 57 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u8 Z1204 8),(zp true [22,47,55] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨bk107.1.2.2.1.2.2,(zp false [9,18,24] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (zp true [11,21,22] [] 0 0 (by decide)) u76 76),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1513,(zp false [3,23] [46] 0 1 (by decide)),Z1513,Z1513⟩,⟨(R Z2484 u80 80),(zp false [17,29,33] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(zu 63 0 [62,55,47] (by decide))⟩,⟨⟨Z904,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z904,Z904⟩,⟨Z1782,(zp false [23,53] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨(R Z2653 u60 60),(zp false [20,39,53] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩,(zb 33 1 (by decide))⟩,⟨⟨Z1128,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u84 84) u126 126),Z1128,Z1128⟩,⟨Z2032,(zp false [3,23,63] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2831,(zp false [29,51,63] [] 0 0 (by decide)),Z2831,Z2831⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(zp true [28,37] [32] 0 1 (by decide)),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1276,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z1276,Z1276⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [9,24,30] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,(R u124 (zu 59 1 [58,63,51] (by decide)) 124)⟩,⟨⟨Z512,(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),Z512,Z512⟩,⟨(R u78 Z1553 78),(zp false [9,63] [46] 0 1 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk113.1.1.2.1.1,(zp false [17,57,63] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z981,(zp true [14,22,55] [] 0 0 (by decide)),Z981,Z981⟩,⟨Z1863,(zp false [29,63] [46] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.1.1.2.1,(zp false [23,29,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 44 0 (by decide))⟩,⟨⟨Z1151,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u126 126),Z1151,Z1151⟩,⟨(R u8 Z2064 8),(zp false [3,39,51] [] 0 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(zu 55 0 [54,63,39] (by decide)),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
