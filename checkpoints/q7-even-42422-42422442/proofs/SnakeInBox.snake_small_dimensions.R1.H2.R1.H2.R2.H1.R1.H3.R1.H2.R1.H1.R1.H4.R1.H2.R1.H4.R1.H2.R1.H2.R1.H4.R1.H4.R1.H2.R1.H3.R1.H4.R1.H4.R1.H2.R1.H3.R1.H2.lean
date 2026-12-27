import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s10114 : Store4 := (node (node (node (node (node (lf 1106053) (lf 8523800631) (lf 1117002667073142856) (lf 1106053)) (node (lf 26941055131685) (lf 3359055) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 8855337958876459368472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 761931) (lf 136347898544158) (lf 761931) (lf 761931))) (node (node (lf 5033517067) (lf 14020102025499227619420) (lf 1117015861212676192) (lf 5033517067)) (node (lf 2007205) (lf 3408249) (lf 2007205) (lf 2007205)) (node (lf 44535523156041) (lf 1116976278794076184) (lf 44535523156041) (lf 44535523156041)) (node (lf 778271) (lf 100060658925622) (lf 778271) (lf 778271))) (node (node (lf 663561) (lf 70927023743041) (lf 828759092217905172) (lf 663561)) (node (lf 11584834533905444192282) (lf 10939269150) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1745107) (lf 116553870163998) (lf 1745107) (lf 1745107)) (node (lf 16712081641) (lf 131949851967546) (lf 16712081641) (lf 16712081641))) (node (node (lf 4228112399) (lf 3440927) (lf 9003074054247129382960) (lf 4228112399)) (node (lf 11806492703664705568816) (lf 1080947480969183256) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1777753) (lf 8322121758) (lf 1777753) (lf 1777753)) (node (lf 111225898279995991998988336) (lf 1117005965339246656) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 1597579) (lf 113643749955258445950812216) (lf 123153758814284) (lf 1597579)) (node (lf 105015240155279) (lf 3391829) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249052440094493458500) (lf 1080947480969445400) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 614427) (lf 5100797996) (lf 614427) (lf 614427))) (node (node (lf 13624500363) (lf 115457138711704186634616894) (lf 1117024657439916144) (lf 13624500363)) (node (lf 1515577) (lf 3375485) (lf 1515577) (lf 1515577)) (node (lf 7583965263) (lf 116553870049310) (lf 7583965263) (lf 7583965263)) (node (lf 106390194929471084095537232) (lf 1116992771199598646) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 12282159251) (lf 70926889590849) (lf 7010555471708161441828) (lf 12282159251)) (node (lf 35738356244511) (lf 83566776270872) (lf 35738356244511) (lf 35738356244511)) (node (lf 1098997070630109380) (lf 109955995140126) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846250155) (lf 1008916274136809536) (lf 16846250155) (lf 16846250155))) (node (node (lf 532511) (lf 3440961) (lf 532511) (lf 532511)) (node (lf 46734412161093) (lf 83567179153432) (lf 46734412161093) (lf 46734412161093)) (node (lf 8120967257) (lf 113258019799070) (lf 8120967257) (lf 8120967257)) (node (lf 141303419314353) (lf 116556554731584) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1613957) (lf 9445854497302006923448) (lf 113258154393678) (lf 1613957)) (node (lf 7583703085) (lf 3391835) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465414) (lf 8855364980474223640600) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 137453853360330) (lf 131948912050220) (lf 137453853360330) (lf 137453853360330))) (node (node (lf 5301985295) (lf 70927023841401) (lf 1062924286098046984) (lf 5301985295)) (node (lf 16711622839) (lf 3506557) (lf 16711622839) (lf 16711622839)) (node (lf 62128917192777) (lf 8456077342) (lf 62128917192777) (lf 62128917192777)) (node (lf 140752589668560) (lf 113254932676666) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 3825410057) (lf 70926621089889) (lf 7010555475006696325162) (lf 3825410057)) (node (lf 69823350956063) (lf 927825091356770328) (lf 69823350956063) (lf 69823350956063)) (node (lf 103367511432038938879508502) (lf 123151745286174) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727060930605) (lf 113254932774976) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 794649) (lf 3408201) (lf 794649) (lf 794649)) (node (lf 6912811079) (lf 83567984508952) (lf 6912811079) (lf 6912811079)) (node (lf 16711885013) (lf 116556688949278) (lf 16711885013) (lf 16711885013)) (node (lf 2007157) (lf 123153624596544) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4899151881) (lf 8523833403) (lf 116556689277012) (lf 4899151881)) (node (lf 12282388627) (lf 3228003) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297862) (lf 9150539907251877609496) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389369933) (lf 136347898544172) (lf 8389369933) (lf 8389369933))) (node (node (lf 113261375774858) (lf 70927023808625) (lf 7674728314962298044424) (lf 113261375774858)) (node (lf 1515673) (lf 3441023) (lf 1515673) (lf 1515673)) (node (lf 132506252353743) (lf 1008906378532012062) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443547845) (lf 136347495432250) (lf 16443547845) (lf 16443547845))) (node (node (lf 972878684850667656) (lf 141303956250849) (lf 8707691961886615994416) (lf 972878684850667656)) (node (lf 69823216705567) (lf 1116976278524903448) (lf 69823216705567) (lf 69823216705567)) (node (lf 1777815) (lf 8456241182) (lf 1777815) (lf 1777815)) (node (lf 16108069092) (lf 136347495530560) (lf 16108069092) (lf 16108069092))) (node (node (lf 15637717129) (lf 3375437) (lf 15637717129) (lf 15637717129)) (node (lf 114912455598217) (lf 1080947480969347096) (lf 114912455598217) (lf 114912455598217)) (node (lf 15101272217) (lf 123153758814238) (lf 15101272217) (lf 15101272217)) (node (lf 16712114389) (lf 131949851967552) (lf 16712114389) (lf 16712114389))))) (node (node (node (node (lf 1138821) (lf 16712130743) (lf 1117002667207360584) (lf 1138821)) (node (lf 59926672416811) (lf 3408207) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893197963) (lf 9150485864056349065240) (lf 13893197963) (lf 13893197963)) (node (lf 1007709) (lf 100059853537324) (lf 1007709) (lf 1007709))) (node (node (lf 1171595) (lf 14020102025499227553884) (lf 1117015861346893920) (lf 1171595)) (node (lf 134152768077988) (lf 3424633) (lf 134152768077988) (lf 134152768077988)) (node (lf 62127843434573) (lf 1116976278928293912) (lf 62127843434573) (lf 62127843434573)) (node (lf 1843423) (lf 954863182198341686) (lf 1843423) (lf 1843423))) (node (node (lf 115460667523219) (lf 70927023611969) (lf 855785088431357972) (lf 115460667523219)) (node (lf 11585104751532957909034) (lf 123151745286179) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728659) (lf 123151745237022) (lf 1728659) (lf 1728659)) (node (lf 16712016073) (lf 109956263641152) (lf 16712016073) (lf 16712016073))) (node (node (lf 86441664369572064459407374) (lf 3473695) (lf 8707718987882426777656) (lf 86441664369572064459407374)) (node (lf 614467) (lf 1116976278525018136) (lf 614467) (lf 614467)) (node (lf 5973385289) (lf 8456339486) (lf 5973385289) (lf 5973385289)) (node (lf 111225898279994892218925104) (lf 113258019799104) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 7158066364012550996100) (lf 9445854497302812360888) (lf 136347764326476) (lf 7158066364012550996100)) (node (lf 1450033) (lf 3473749) (lf 1450033) (lf 1450033)) (node (lf 12249124497688531386436) (lf 1116976278525280280) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007643) (lf 113254932676652) (lf 1007643) (lf 1007643))) (node (node (lf 1130628) (lf 115457138711704186097745982) (lf 131949852065904) (lf 1130628)) (node (lf 66524816023607) (lf 3391869) (lf 66524816023607) (lf 66524816023607)) (node (lf 62127843418185) (lf 123151745122334) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153045214564909264) (lf 100064014368822) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1253401) (lf 70926889525345) (lf 9002803831672416895012) (lf 1253401)) (node (lf 69823350956091) (lf 83567178924056) (lf 69823350956091) (lf 69823350956091)) (node (lf 118761551708356) (lf 5100797982) (lf 118761551708356) (lf 118761551708356)) (node (lf 15772246187) (lf 1117002666804314176) (lf 15772246187) (lf 15772246187))) (node (node (lf 794655) (lf 3522881) (lf 794655) (lf 794655)) (node (lf 954873085387358340) (lf 83571205685272) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8120901705) (lf 1008922871206674462) (lf 8120901705) (lf 8120901705)) (node (lf 141303419117745) (lf 116556688949312) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 9597689991) (lf 9445854496202495295672) (lf 1008922873085821012) (lf 9597689991)) (node (lf 16174686383) (lf 3490139) (lf 16174686383) (lf 16174686383)) (node (lf 100948774286038799349235726) (lf 9150512885654113337368) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389402717) (lf 136347495432236) (lf 8389402717) (lf 8389402717))) (node (node (lf 113811198697611) (lf 70927023841393) (lf 6789194527430081380360) (lf 113811198697611)) (node (lf 12416639129) (lf 3359103) (lf 12416639129) (lf 12416639129)) (node (lf 6510223433) (lf 95661806960670) (lf 6510223433) (lf 6510223433)) (node (lf 106994141370981130044981282) (lf 116553870213178) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 101165338640520) (lf 70926621089857) (lf 9002803834970951778346) (lf 101165338640520)) (node (lf 34638576148511) (lf 954846689523646488) (lf 34638576148511) (lf 34638576148511)) (node (lf 1777875) (lf 131948912050206) (lf 1777875) (lf 1777875)) (node (lf 62129722466349) (lf 116553870311488) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 794689) (lf 3424585) (lf 794689) (lf 794689)) (node (lf 13893181639) (lf 927825091357048856) (lf 13893181639) (lf 13893181639)) (node (lf 14564368537) (lf 1080987063388209182) (lf 14564368537) (lf 14564368537)) (node (lf 68727329415253) (lf 123153758814272) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 10268778629) (lf 16846307562) (lf 9150666047623862812768) (lf 10268778629)) (node (lf 2007219) (lf 3375473) (lf 2007219) (lf 2007219)) (node (lf 8781650092566125265038) (lf 954846692208443416) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 794719) (lf 927837185984954414) (lf 794719) (lf 794719))) (node (node (lf 113261375774854) (lf 70927023808609) (lf 9445615746041636225032) (lf 113261375774854)) (node (lf 2039993) (lf 3473791) (lf 2039993) (lf 2039993)) (node (lf 132506252353737) (lf 1080963973643681822) (lf 132506252353737) (lf 132506252353737)) (node (lf 1908841) (lf 8322023482) (lf 1908841) (lf 1908841))) (node (node (lf 972878684850667656) (lf 17249009904) (lf 8707718983484380266544) (lf 972878684850667656)) (node (lf 69823216672799) (lf 83571205455896) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728663) (lf 109959484866590) (lf 1728663) (lf 1728663)) (node (lf 1957999) (lf 8322121792) (lf 1957999) (lf 1957999))) (node (node (lf 15637815433) (lf 3391821) (lf 15637815433) (lf 15637815433)) (node (lf 128106595131529) (lf 1116976278525181976) (lf 128106595131529) (lf 128106595131529)) (node (lf 16711885001) (lf 1117024657037197342) (lf 16711885001) (lf 16711885001)) (node (lf 16443547861) (lf 136347764326464) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1597573) (lf 2039929) (lf 109959619510344) (lf 1597573)) (node (lf 59926403964965) (lf 3457359) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 900803496679899160) (lf 59928551710789) (lf 59928551710789)) (node (lf 680011) (lf 4295442476) (lf 680011) (lf 680011))) (node (node (lf 1400971) (lf 14020102025498824900700) (lf 123153759043680) (lf 1400971)) (node (lf 7010591510958326464662) (lf 3449251) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5436465229) (lf 83571340443672) (lf 5436465229) (lf 5436465229)) (node (lf 1827023) (lf 1008906378532094006) (lf 1827023) (lf 1827023))) (node (node (lf 3691241495) (lf 70926889590897) (lf 7010528450110397169700) (lf 3691241495)) (node (lf 11585104751532957843482) (lf 83565836746776) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 102762974726248130400632900) (lf 131948912001054) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7315742795) (lf 927851479636181056) (lf 7315742795) (lf 7315742795))) (node (node (lf 253977) (lf 3391803) (lf 8707746012778725933118) (lf 253977)) (node (lf 1614019) (lf 83571339788312) (lf 1614019) (lf 1614019)) (node (lf 8120901717) (lf 954876376337989662) (lf 8120901717) (lf 8120901717)) (node (lf 141303419363505) (lf 113258154016832) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 1122437) (lf 9445854497302812229816) (lf 8456732748) (lf 1122437)) (node (lf 4362477613) (lf 3490133) (lf 4362477613) (lf 4362477613)) (node (lf 12249124504285802504266) (lf 83571205832728) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 104576584825608356753915930) (lf 116553870213164) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 3154370575) (lf 115457138711701987074490430) (lf 136347898577016) (lf 3154370575)) (node (lf 66524816023577) (lf 3416479) (lf 66524816023577) (lf 66524816023577)) (node (lf 5436448841) (lf 136347495268382) (lf 5436448841) (lf 5436448841)) (node (lf 123709958062288) (lf 109955995140154) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1677893641) (lf 70926889525313) (lf 8707718976887310499876) (lf 1677893641)) (node (lf 35738356211743) (lf 900803493189894168) (lf 35738356211743) (lf 35738356211743)) (node (lf 134154915848402) (lf 113254932676638) (lf 134154915848402) (lf 134154915848402)) (node (lf 1941613) (lf 109959484866624) (lf 1941613) (lf 1941613))) (node (node (lf 6510092319) (lf 3547567) (lf 6510092319) (lf 6510092319)) (node (lf 1026930679425286276) (lf 83571339903000) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8120901657) (lf 1080980466318344222) (lf 8120901657) (lf 8120901657)) (node (lf 16846332147) (lf 1080987063388209216) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 13355786375) (lf 8523849851) (lf 1008922873220038740) (lf 13355786375)) (node (lf 16107577518) (lf 3490145) (lf 16107577518) (lf 16107577518)) (node (lf 100949364644900102929465358) (lf 927825094444171288) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 6241820749) (lf 8322023468) (lf 6241820749) (lf 6241820749))) (node (node (lf 113811198697607) (lf 70927023841377) (lf 7010591485112017682440) (lf 113811198697607)) (node (lf 16711622839) (lf 3383707) (lf 16711622839) (lf 16711622839)) (node (lf 7584096337) (lf 100059450884126) (lf 7584096337) (lf 7584096337)) (node (lf 1925349) (lf 123151745286202) (lf 1925349) (lf 1925349))) (node (node (lf 118757524684936) (lf 70926620958785) (lf 8707718980185845383210) (lf 118757524684936)) (node (lf 69823216705591) (lf 1008889885857398808) (lf 69823216705591) (lf 69823216705591)) (node (lf 1777863) (lf 136347495432222) (lf 1777863) (lf 1777863)) (node (lf 68726792233005) (lf 123151745384512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1400995) (lf 3457353) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 954846689523925016) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15101272265) (lf 1117015860944044062) (lf 15101272265) (lf 15101272265)) (node (lf 68727597867093) (lf 1117024657037197376) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 13490135177) (lf 114852675792889672658419804) (lf 1080987064193646688) (lf 13490135177)) (node (lf 1515685) (lf 3457393) (lf 1515685) (lf 1515685)) (node (lf 8781650092016033906830) (lf 954846692342661144) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 778319) (lf 100059853570102) (lf 778319) (lf 778319))) (node (node (lf 122889) (lf 70927023808577) (lf 8707691943194918322190) (lf 122889)) (node (lf 16711622809) (lf 3506559) (lf 16711622809) (lf 16711622809)) (node (lf 131955422773448) (lf 100064014286878) (lf 131955422773448) (lf 131955422773448)) (node (lf 66528037642313) (lf 8456241210) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118759605084296) (lf 17248944352) (lf 9445588746434104508464) (lf 118759605084296)) (node (lf 1564854) (lf 83571339673624) (lf 1564854) (lf 1564854)) (node (lf 1630359) (lf 116553870311454) (lf 1630359) (lf 1630359)) (node (lf 69826572574799) (lf 8456339520) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1400875) (lf 3457357) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 83571205734424) (lf 1663051) (lf 1663051)) (node (lf 14564270233) (lf 131949851967518) (lf 14564270233) (lf 14564270233)) (node (lf 8523817079) (lf 136347898544192) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1138823) (lf 113643749955258445950943320) (lf 123153624596556) (lf 1138823)) (node (lf 59926672416805) (lf 3375445) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 900803496814116888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007691) (lf 109955995140140) (lf 1007691) (lf 1007691))) (node (node (lf 1663115) (lf 115457138711704186634747998) (lf 1117024657305698416) (lf 1663115)) (node (lf 9076653869361651925158) (lf 3506553) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5436465225) (lf 4295327774) (lf 5436465225) (lf 5436465225)) (node (lf 1843297) (lf 1080963973643763766) (lf 1843297) (lf 1843297))) (node (node (lf 12282175639) (lf 70926889590881) (lf 9002776810074652622884) (lf 12282175639)) (node (lf 35738356244535) (lf 783709901133430808) (lf 35738356244535) (lf 35738356244535)) (node (lf 102762974726248130400632852) (lf 8456192030) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846282987) (lf 954873077803057216) (lf 16846282987) (lf 16846282987))) (node (node (lf 6509813785) (lf 3375425) (lf 9445795919713545322558) (lf 6509813785)) (node (lf 1613893) (lf 783709902341521432) (lf 1613893) (lf 1613893)) (node (lf 6510288969) (lf 1117005965339246622) (lf 6510288969) (lf 6510288969)) (node (lf 141303419347153) (lf 1008922871206674496) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 13221568645) (lf 9187586568371679461560) (lf 1117005965608026190) (lf 13221568645)) (node (lf 62126769446957) (lf 3424599) (lf 62126769446957) (lf 62126769446957)) (node (lf 12249124504285802504260) (lf 83571340050456) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 2056395) (lf 123151745286188) (lf 2056395) (lf 2056395))) (node (node (lf 5301854223) (lf 2105473) (lf 8781289765007005958152) (lf 5301854223)) (node (lf 12416639129) (lf 3473789) (lf 12416639129) (lf 12416639129)) (node (lf 7583965261) (lf 8321859614) (lf 7583965261) (lf 7583965261)) (node (lf 140752589668568) (lf 5100798010) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 3825410069) (lf 70926889394241) (lf 9003074047650059616292) (lf 3825410069)) (node (lf 69823350956087) (lf 83567984230424) (lf 69823350956087) (lf 69823350956087)) (node (lf 974919) (lf 116553870213150) (lf 974919) (lf 974919)) (node (lf 68727060930637) (lf 109959619084352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 532505) (lf 3375433) (lf 532505) (lf 532505)) (node (lf 5302198343) (lf 900803493190172696) (lf 5302198343) (lf 5302198343)) (node (lf 15101272277) (lf 116556554731550) (lf 15101272277) (lf 15101272277)) (node (lf 16846315699) (lf 1117015860944044096) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1122313) (lf 8389615675) (lf 1117009264142909524) (lf 1122313)) (node (lf 1466419) (lf 3514795) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 8855392002071987912728) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389369941) (lf 8456241196) (lf 8389369941) (lf 8389369941))) (node (node (lf 95667109314694) (lf 70927023841345) (lf 8707691939896383438856) (lf 95667109314694)) (node (lf 136901614297241) (lf 3408255) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709085573321) (lf 100059853537310) (lf 123709085573321) (lf 123709085573321)) (node (lf 15638241477) (lf 131948912050234) (lf 15638241477) (lf 15638241477))) (node (node (lf 118759605084310) (lf 70926084087873) (lf 9003074050948594499626) (lf 118759605084310)) (node (lf 69823216705583) (lf 1080947480969068568) (lf 69823216705583) (lf 69823216705583)) (node (lf 2023641) (lf 8322023454) (lf 2023641) (lf 2023641)) (node (lf 16108069098) (lf 131948912148544) (lf 16108069098) (lf 16108069098))) (node (node (lf 12282355879) (lf 3244363) (lf 12282355879) (lf 12282355879)) (node (lf 99135754527527676485861384) (lf 1008889885857677336) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16711950553) (lf 123153624596510) (lf 16711950553) (lf 16711950553)) (node (lf 68727329300565) (lf 131949717749824) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 900803497552822404) (lf 14020102025499227619436) (lf 1080987064327864416) (lf 900803497552822404)) (node (lf 2007225) (lf 3482023) (lf 2007225) (lf 2007225)) (node (lf 1712209) (lf 1080947481775046680) (lf 1712209) (lf 1712209)) (node (lf 1040479) (lf 100064014319670) (lf 1040479) (lf 1040479))) (node (node (lf 401417) (lf 70927023743073) (lf 8781587005880947834894) (lf 401417)) (node (lf 16711622809) (lf 3539327) (lf 16711622809) (lf 16711622809)) (node (lf 696403) (lf 4295442462) (lf 696403) (lf 696403)) (node (lf 136905372803273) (lf 123153758814266) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3959676955) (lf 3252619) (lf 7674728336952530599984) (lf 3959676955)) (node (lf 1564846) (lf 83567179038744) (lf 1564846) (lf 1564846)) (node (lf 2023575) (lf 136347495530526) (lf 2023575) (lf 2023575)) (node (lf 69826438094895) (lf 954876376337989696) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 128654337392778) (lf 3490125) (lf 128654337392778) (lf 128654337392778)) (node (lf 5302231115) (lf 83571339952152) (lf 5302231115) (lf 5302231115)) (node (lf 16711884953) (lf 136347764326430) (lf 16711884953) (lf 16711884953)) (node (lf 8121147447) (lf 8456732736) (lf 8121147447) (lf 8121147447))))))
set_option maxRecDepth 524288 in
private def p10114 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3ce0b8806505fe019406c80ed056e000c0fd82f4801703cc0054335825e074c08640e781ce07c419a4397842a085c1de420983fe02ac104439580ca098417b439183320e420c0c18101da0fca0b3c167051507b60c083b501a20efa0c0c0c901b20fca001c1a100be085c001410f82de0a8c11582248217042c0c0810e817307b410d4051809e01442184035842e08541e0403383ea02e2005c033023600d40054393835a04221c8c217052d0e3e06c8184871b0754086410580e20be201bc06b06a5000e109846d033205940fa8145068e041410e40018002000c01b438b83fe07f41d5438986ae019417e4387805e0d3a0f0c1d303c10e161ac806505fd0ace0618173045308ac151405582a6056c02a408784520acc043808108ad0ace230808508a5055e0ab82b2870701a4039836a868f04fc0ca81a4806700cc08142ad803a0ab2070c08f01c10b6e03482da858b01a416242d5811a0382130c06900e60b52067c0cf04c1088611e821901960d1a088c1dd022208821a3c1fd044d0a860fe82a100fd05d60cd82b0826f05d409b8140866b05bc0a4422582de03aa061c17301d50306061818b0181087e04883268307087c0c18224864f07440f042df80d60d6215ec42b0486107215cc34f01d20d22116c2b904c208b41ac42b9818e0cdc1d582ab81b20e72131c06b06ad0336017839a818f031c06880cf01960cd2063c0c7073e032419e40c7818e03341a3426181b6035419f422d81a60ef2108c2570482093421241b784aa092421240fb82fe0842076c231045902e60b180b8801f003c0db80fb01d908a6223844f0106112a0c3c16f055506160fe822882a3098c0b38261034200bc0778151030a044a088c18702210a9604384448173065407480b8831b0634158429783aa088a13ec46b00fd09de0ea80e908c9066e14a819a84e704e40a5405b803a02cc023805a836707d410441018366040208cc1550231070e0e1821080af0a9402b822f052e06e60bc82aa80af015c1528297002305e407582a3037209cc00880ec84e705e415180eb00ea03e404f805280af015c19341b1805e09f202bc057072902e60a281b1021d015e1c68389032a04fc14b82a502f211e405c81410706015c0b18387026e0e2c1cb80ff04ed015e14b82a502f2050408f84790706065416f838b026e04e41c3839101d20af40a78057072607d40de814508ea081a02bc39708e20adc15c846d04e6015a16fc0ff032a04fc14b82a508f202e41c1839704ef068410a827708e10af6152829708f20e0c0d0813f072e0aee02284710402054415c40b980be0e1200dc17301d60a8c0dc80b900a6006c07642ad8172014a008c01101d5039600880e480af0a5c0a281f1017a015a04cc201013102fe0bf80bf00b10a961c7806b064d0a7e05e8052852f0b7c032832683f705bc15180eb03f600440764293835a043a105c20b0575004e009801e8523091410a81fd03ba072a147c1870395009e013802a8417059c08a40f7842a07f40e5404981ee082c0a240438092010a003c00d0056001c00f427d81de044a13dc00f01c906c60d8828a84ef063415e422d83fa026610a822680870264021422b837203b2114c219044d06a607f8110833b003c075405782fe015a089c19d0225051e09f8146828b04fc0a2419b833606a2113c19f0451018e0d080628443067c11541cb833e089a08bc19d022d04460ce8110822b067408a418d852e06320d8c29f04f905461528150834b0ab40d241ad855a09ea0c6c29303190696148818c82a30a3c0a8410184ee0402098c19b0261050e0cf822c816f02dc0e54103834a040a021c1430085052e0d181b08283068c0d640eb8282052a072c0e501d503b607280ec8233069408c411b834a046a08ec1a502390176023805c835f068c0ba81ae82e3068c0ba813b035905360b8814103f205320dfc22f042a097411081bf03e2083a02bc05700a6057c00b820f037603da23dc2b104ff0a5c13f446b851a0ac20ecc0ef08d603d40ec827a814f029c11040af815e11ea134c26901c109ce1528272856b08640cf80d5040208a2137c28104dd0aae0d181ae851b0a5c1464281856a0a0214ec29f053908360ac815f04190a8610480a7814e0aaa136c14104d9029e15682a0814b02940af80a688f7011c0b9805688f305e423bc047015e015a23ac46d054106460fe819084cb0ab41324473827e03a40a24471842a099a136c173029906ae0d1813b02ea06aa135c26d04d50a1615d8167853e0a12098c167026206a2237c17f041a0ace0af8056854f068c0bb81ae836b06d415942a3828205320a4c14102910a5614b8294853305fc02b41cb82fe072a144c17b037e0842138c2b50565099e0cf820101b608a212fc201019e0642109c2ad0555082e14481d9855a09c20c8c19f042a08dc0c8822903af0aac15682b68397011c02b41c9852a0a5c15341b5856a099a0c8c23700ff08541104075834606d2012c075004900a6105815704250096012802900fe07240c84029839600a403f41b384be0a640d941b582de06b201dc1d7036a076201cc039000e00ea134c2a3054a09a213ac29f04e9016e0be805a88db0ab4144446b81fe0422081c1030239017605b817f00b5014e02e815900a511a6234807300d20dd2234c35500d60fba013c0270321) (ReplayFast.packedGroup 6 0x7ec016c0470196064401640478592011c1a040398332053a016c06f05a500060f5802d03ca068c04980390002050408c8153004d04d61ac800307b904760fc82ca823701a408bc06f05b9010603782da805b07ac0f28259045e024c02081c9005a04061aa806505f500b60e48385039207f40b8811b005a04040328357069204741a68215022d040617e82e705de0bcc10a81348083024c0f581e50392040408d8041007a01bc034843f05a20b1c0ef82dc820307ac0e4809303ca046c037806905a20b1c08082dc82ab01bc03482d88237046c0aa8140823b0d341ac81df066502b61e383cf07960f340cb81f502ca0a8200ac015023900a601480ac82e7019417c40cd81d20c02018c0cd0061044e10d817303960924215402f805e044a066c0cd081208dc20340cd849e090c206403187b60f7411a83d4805b00c401680cc80630d34018833283a701bc0e941f985e2000c17d41d3859e0b4c07482cc8383019417840d18332050a064c1c101a203241fc41c186a60df4065834481a3034406c83b68367036406883ba831f0ae41a5418b87660ee40fa83ba8303060418f81d5061106060e881d3061905d623580b28247048c0e881d307b5048e1fb81d507ad00ce17882f3024600ca0a3c011044504860e782f0822305940fa8146821302ac13482088017066400540ef82ea0602071c195021102fe07180ee801708dc0884005800a002a04ac0cb0685003e05e81f9041a003a014c121036608dc209400f83f2025405e80bf001e00a2058c2030162083a090c1b30829044e0b1812102250626196836702560d7a0a3c27d028d05d610882bd049e08dc20f415980d20dc20a8c15f02b202ec0e0820e829f0d7403483d2826b077c08b412b824a11ec105403383ba08540cc81cf01fe053c13c82a9006502b60d983e68107065410040818102020a042c12b02a1020e224845b010a1142040c083089a020422a408381060a92053c13502e901c60a0821d0295011e0cb8215046e02b40fe81f5014e011a004c009031201c40328350831301bc004410d8312062c113810c8233063c08c814084370fe41fb823107e906de07c827a82e708f40db416b80e6015a078c0f102e605ac1f740db81b60f72078c20501e205cc11d823107e108060b18472839706dc214824d085906de11b8241084d05ce0788243047a08dc21040b383ea02ca097c0bd08dd04960cc8124821f05bc08740f7846203da079c12f01e5041e11a8106828b03440a2411783960a1408b4125824a08a20a4c357069e07d41aa410183be00c4217409583f205cc0a4407780ee0252078c0f102d6108a064c0c9078103c60db83ff048e0fca077c0ef01e20402089c0ef01d203fc02c826f022505ee0ca817a83df015c034832e8223048c0e78215022207740a782a8838705c40ff4045805e01120dac06900ad05ee07481b48093065402441278172086c0f780a281b701a41b140b582f6080c05a81c280c707540854045808a080406d8062822f03bc0938116845303fc1c6422788f6088a10ec17704b5085e1d38069067507fe12d81b88323065c0fa819082a303a4085406382a2018a0d4c1990719012609680e90091053e14082710352053c0e541bd847e07f40de41c982f205020d0c0bd053103ae0ce80ea821f0674087418183020fb41f9823307e104560d081c903fe094411c83f2822308dc0a1406184e20a040ee811500c20442084c1ad0211081e03782c480130984165806b05ed00160048005005506860d082070482095c21142078836090c21441ff83920fe411d83ec839308f41298255083d06860d083ee837b05a40de81310392081a084c0e9021104561408271022e04540a7828e836706cc121824f083106ce1f4823507d505ae0b5824f036507860c9824b01e907660ca829282a3049c0a841bf833e0aea024c163009106d609081d883670fec121842c8287085411141118286053c08841a187fa08fc1fa418183020ffc12583f8830308fc11a83f682d70ff411a83fa82cf0a240bd81be820f064c03f40f5842e074411140f381220782075c22901d5039e00183da80b303bc09080f4808f05940d94033820e039c10e4011853a0aba001c033008e004400180690066011c1d9805f08f20e8c069804503fe05e40a081b9040a0ab41e3816b04b6047c09c83df070e054403140038066011c0bc814103720814034847902ce096c1c5813900b2051400183ad01e60ec2001c1a100be086411382b700060d1c07f83e280b30ffc0fa805882cf0ab4019414581b60aaa02cc13b02720f3c1f280e90362059c02c40b381d20162023c069008d01660b281950289011e02c83a507e206641f98471056e084c02383e703ea01fa023c3f100b20e941f98471056e084c019804702fa0664151805b83e201fa02cc03300b6011e1f8819900660f240b58047074a006c1f380e903ea0514143827108e20fca023c033079205ac1f88199008e0f9c07481f5028a0a1c13883b503020fc2023c1730566067402380b300b1038611081b501c1082e0cc8296806700cc1ca40f3832a049407f80e903620e4c141403380d2019417e80f305f204bc01982f301fe00bc17f829103ba082a019c13700ca0bf407982f9039e04bc01982ee81e7019417e80f305d100ce0fd803305e906c609680ff0361)) (q (ReplayFast.packedGroup 6 0x4c08981ab02da002c11883eb079e02cc00c80e9051609d402c827307c9002e00380010026044c0d5816d001600641f4800102f609cc1f1400781b608c41ed40058002061c00681a700ee0034032834f000206bc0068015032a001c1e680ad009e0012003c0e90032001c072843a802b069c015400d82aa01bc000800d030e06bc00a808b06490056000818700d200b4000814b023e061c0d782eb061a0c6c182822101d20adc04981ef03b204e40c04013848a08e41ff400d801a0c8c1248324801b08f411b832080170f34202823d0801001611881108003001403a8005039205e400081a300160964009800d0279004e000801d0009004607680990751002e00281c903fe079c09c81c3000206dc08f800b045e069c23c805700a201dc06e822d072e054c0cf810d02c609dc1e8834b075e01141d04005800a002c000822f05e20bfc009820502ee018417e809d05620abc13f829d002a00cc0cc819d000a002c1788001045e015c19a801101e50056002800b00260814030804d045e00d402b4013800a002c11781a70239004609b80fd03b6007c0098014800b00040028225007e043a002c065004e002c1cb822f000a015c091802f0022088a017c1970071004602b8123056209fc038811f00220d2c09b818f021500461a98359069e0d340e881970022027a002c00104b2009c005822f034e015c03b802b03aa034415482b104e209fc146812500ca0b041aa833f069a061407b8139011208b40ed8043005e05bc0ce800501d500be12c817102920d3c04183488057012c02340278136002e005800100560724013802e80170964005802b01b6000403a81c9036e079c09c81c3002e08bc23c804101ba05640638055073209dc201405582ca07d40348055011a0cc2020c42d080a106404284108057002c08d401b84320312005c00b00360104013c1a3000205e412d800d834202f40ad815d02be0032011c0a100f10036006802b004e008c08181c70172049c03cc079041d010600581c90002006c017c01d0279006e00581c90036000400b822f04b205c409c8075025a0dfc200840b081e00bc20b400b80de0244020825b010e08bc0a6817700160502048c01b023101d60e48179000209b4061819d01f208aa00dc07503920814000801708f2096c0e180c70272006c048806901da064415b832906ca053c0d68124812301a41b7835b06c20da4042c16502f501d6102825b00ea0104034802c80eb01d4000813b021d018617c825905f501761388098807f03e403a403d83ee07cc09f8163017e06fa01ac2ff05fa00fc09b8084800300d402b8001045e069c091803d07ee0f5c1a9800307ea0fe410a80d1055209c4133805c80a3039c1fd403d807a00d4000822f00e2096c0308137053e05341c283890076015c0918051010b0bbc17882f5013a11ec0424061823e00ec02b81230152014c02882ff05fa0b2c179809100c100fe17f82fd05d20bcc17a8219007d026e032835681170c8c071830e807b000401e803506a6022c12d405d842e01740b9408b800200d414f81728113036406b833280ef04d41fe404787b2011c1a5404580be011201ec03d000202ec12d404d82420bf201ec04d01ba000412d80df006a01741c4805703a2015c02e80cf011200ec21b803d08790136000825b029a00d404d8359077a08bc00080e104b601dc1d580d3009901de1ff83eb032e0ef4038811f02ee022c02b81d100ee03d204dc00104b60534000825b01c200d4117809b009b10d402b829f0076110c0268462813701c408f81770116033407f8057021207440cb814300ef0abc14e81e3037602c404d8077014900460088142821306cc1ab40ff869e03641d940cd828a0332070c0350002096c02b829f019f0244219803b08821164026c04d03a20bf2066c0cf066d00d6000803504b500fe0e8803e80c7065c07a403f832e051c04f4035807e00041178035029a0a7c038806f0017047c066820700d20b74005809d026e0ac40e9827f00c5033603482ce806b00fc000822f006a053414f8071023e01bc18b830905c2082c09582b1062209fc09b80cd00c501860ee806105360c9a04fc1dd0252087a04ec1cf01a1002e168800b059d021e034806f05ad01560638109067900fe0208001053e07fa012c0cb01c1000601f825900020d5412c803f00020fec03282fb0392070c08f813907960f641f080ff03620a0c0d681a900ad000601f822f034e04d401f800104b208bc08b81c90272079c0e1801b00ae069c073815300a601540fa809f013a009404340e781ce0d5a0a9c3b3029e0f7c1c8847b024904361d683c3078e0f140cc81d5072204fc07f810d0319045e01f822f00ae045c1ab834b03aa0344158827f051a04941a6813902e201d41a480b3069d045e0d380478006070201fc04704b200fc0348380807f045c0238259045e00fc0e48139025b08540348188807f045c023800104b208bc0378215007e04e4185831302560b8a01fc171060601d418c80e5061604b40748439007e117a08cc25902a9045e023825900d20dfa071c2ed060e0b9418e81750721024e175830506360c3418a822101fe038c15b404782e2000402381c902f211dc0f3805300aa0374063801b013a009404081ef00d20ca40c88330804b068c012404780d2045c020806902e2) (ReplayFast.packedGroup 4 0x15c005838f03a2075c0c1400f800a000412e80ef0012004c0da8009017a0014000825d01de004c06c800f011e02dc14f815701ba03ec03d845c801f0024000825d001e001407780b70021004e0008351003e032c009801d06ea0644012836b004702ac0578338803b003c1b5819701ea0aa413880b70039007e0008342803b0ad419c401180220e9415480d500b9004602b806307cd0016002807304c50016008801d000a007c05b80af019200dc036837b03220db200fc00500e60412002c01d002200240c980b708ee02bc0be800500e60ee40c581bd0759001623b8161046a01cc002805680130004004401d803a01cc1fc401d8022000412e80730496064c02b83bd03c20ac414a8131079e007405a83fc803b092c00e401180e6004200ec1690009004600881930002097407780dd045a0b7c00e8353042e019c23882f9056e04bc109805a803b015c0e8803b08cd004600c8001022a08b402b82df00220adc10981e107ea0d4c033800705f10066035833e802b05fc011805280270004195400d827e065c0d2400782d201ac1568193001a001c1a4400d867e0e441a5400b83e207d413683e6800f0ac4099819a800b064c05381e080030004153800103720034080800d000a0bfc0d382fd04620472002c005001a00040c380070002))) (q (q (ReplayFast.packedGroup 3 0xd441f382b500be065c15b82650426003400d8391044601fc0b381c5004200f41e44019816e002200ac1ed01960d42003c073003205ac00a800900e60004078800708d1005600a806b00e60d6200ac009017a055c00a817f08ee0374002802500d60072012c235017a055c0bf819301aa0ad415b82650426041c0a181f1039a04bc10780a3012e03040f4807d0101007603983368017055c07d400580020014005801387e201a41bb400b8002001400583f3002301a41bc400b800a0004005837300d20fb2005c0050016000412e80ef0012004c034800f80020ed2005c0050002097407780090026003c034800107de) (ReplayFast.packedGroup 2 0xe000800501e2001c1f7835100060f52005c1ed012900160038005001e01a400f4005803205340048001000e005405e8005053e055c00b800d045e08dc014812f00160a240f881bb07920124018400d817a055c0d0814d001a00041c1819700d2000419c825f03e20542006c215033e000402b82c3074a)) (q (ReplayFast.packedGroup 1 0xc00080070022000c003800107e5000e003800100060014034832a800b0004003800501e2002400184690016064407682bf04d601a41b5802305a9) (ReplayFast.packedGroup 0 0x30002004c03982630007))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10114 : (runProg 5 (evenMask 217) (s10114,get4 s10114 0) p10114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h79 h84 h90 h94 h102 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s10114 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u43 Z3018 43),(R Z5814 u126 126),(R u65 Z19 65)⟩,⟨Z1096,Z3680,Z1096,Z1096⟩,⟨Z1913,Z5025,Z1913,Z1913⟩,⟨(R u45 Z2299 45),(R (R Z5311 u79 79) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3181 u30 30),(R Z5866 u126 126),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z3859,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨Z2050,(R Z5054 u126 126),Z2050,Z2050⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5664 u96 96) u102 102),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3273,(R Z7228 u74 74),(R u16 (R u8 Z371 8) 16)⟩,⟨(R Z1487 u30 30),(R (R Z4214 u79 79) u96 96),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5262 u79 79) u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u84 Z2672 84),(R (R Z5749 u93 93) u127 127),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u16 Z732 16),Z3463,Z7683,(R u16 Z732 16)⟩,⟨(R Z1647 u30 30),(R Z4962 u86 86),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨Z2242,(R (R (R Z5290 u79 79) u102 102) u126 126),Z2242,Z2242⟩,⟨Z2864,(R Z5771 u96 96),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3075,(R (R Z5831 u102 102) u127 127),(R u65 Z30 65)⟩,⟨Z1182,Z3708,Z1182,Z1182⟩,⟨(R Z1965 u6 6),(R Z5032 u102 102),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u45 Z2310 45),(R (R (R Z5465 u86 86) u96 96) u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3234,(R Z5870 u127 127),(R u65 Z239 65)⟩,⟨Z1413,Z3873,Z1413,Z1413⟩,⟨(R u8 Z2059 8),(R (R Z5216 u79 79) u86 86),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2456,(R Z5669 u96 96),Z2456,Z2456⟩⟩,⟨⟨(R u107 Z554 107),Z3277,Z7426,(R u107 Z554 107)⟩,⟨Z1575,(R (R Z4926 u79 79) u93 93),Z1575,Z1575⟩,⟨(R Z2202 u110 110),(R (R Z5268 u79 79) u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2725 113),(R Z5756 u96 96),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3616,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1742,(R (R Z5002 u93 93) u96 96),Z1742,Z1742⟩,⟨(R u43 Z2248 43),(R (R Z5296 u79 79) u126 126),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2884,(R (R Z5777 u96 96) u126 126),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3103,(R (R Z5852 u126 126) u127 127),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u8 Z1217 8),Z3735,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2017,Z5038,Z2017,Z2017⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z5469 u86 86) u96 96),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩⟩,⟨⟨(R u8 Z310 8),Z3265,(R Z6760 u74 74),(R u8 Z310 8)⟩,⟨(R u90 Z1443 90),Z3878,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2066,(R (R (R Z5221 u79 79) u86 86) u127 127),Z2066,Z2066⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z5710 u93 93) u96 96),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R u16 Z582 16),Z3281,Z7570,(R u16 Z582 16)⟩,⟨Z1582,(R Z4930 u79 79),Z1582,Z1582⟩,⟨(R u43 Z2225 43),(R (R Z5272 u79 79) u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2749,(R (R Z5761 u96 96) u102 102),Z2749,Z2749⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z3653,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u43 Z1792 43),(R (R Z5013 u96 96) u102 102),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u107 Z2271 107),(R (R Z5302 u79 79) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2946,(R (R Z5781 u96 96) u126 126),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u45 Z3121 45),(R (R Z5862 u126 126) u127 127),(R u8 Z159 8)⟩,⟨(R u90 Z1283 90),Z3769,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2043,Z5044,Z2043,Z2043⟩,⟨(R u45 Z2337 45),(R (R Z5507 u86 86) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),Z3269,Z6863,(R (R Z350 u72 72) u79 79)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z3883,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨Z2083,(R Z5253 u79 79),Z2083,Z2083⟩,⟨(R u113 Z2556 113),(R (R Z5714 u93 93) u96 96),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z615 u74 74),Z3307,Z7648,(R Z615 u74 74)⟩,⟨Z1588,(R Z4934 u79 79),Z1588,Z1588⟩,⟨(R u107 Z2230 107),(R (R (R Z5276 u79 79) u96 96) u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R Z5765 u96 96) u102 102),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u84 Z1031 84),Z3671,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1876,(R Z5017 u96 96),Z1876,Z1876⟩,⟨(R u107 Z2275 107),(R (R Z5306 u79 79) u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u90 Z2988 90),(R (R Z5785 u96 96) u127 127),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z3035 107),(R Z5815 u127 127),(R u65 Z20 65)⟩,⟨Z1099,Z3682,Z1099,Z1099⟩,⟨(R u109 Z1931 109),Z5026,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u45 Z2300 45),(R (R Z5444 u86 86) u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z3182 u30 30),(R Z5867 u127 127),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 (R Z1357 u74 74) 90),Z3860,(R u90 (R Z1357 u74 74) 90),(R u90 (R Z1357 u74 74) 90)⟩,⟨Z2052,(R Z5055 u127 127),Z2052,Z2052⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5666 u96 96),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3274,(R Z7249 u74 74),(R (R Z455 u74 74) u77 77)⟩,⟨(R Z1488 u30 30),(R Z4569 u96 96),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5263 u79 79) u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u84 Z2674 84),(R (R Z5753 u96 96) u102 102),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z750,Z3464,Z7744,Z750⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4963 u86 86),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u43 Z2244 43),(R (R (R Z5291 u79 79) u102 102) u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2866,(R (R Z5772 u96 96) u126 126),Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3100,(R (R Z5835 u102 102) u126 126),(R u65 Z34 65)⟩,⟨Z1201,Z3712,Z1201,Z1201⟩,⟨(R Z1966 u6 6),(R Z5033 u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u45 Z2311 45),(R (R Z5466 u86 86) u96 96),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102),Z3235,(R (R Z5871 u126 126) u127 127),(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102)⟩,⟨Z1420,Z3874,Z1420,Z1420⟩,⟨Z2061,(R (R Z5217 u79 79) u86 86),Z2061,Z2061⟩,⟨(R Z2482 u110 110),(R (R Z5671 u96 96) u127 127),(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z565,Z3278,Z7432,Z565⟩,⟨Z1576,(R (R Z4927 u79 79) u96 96),Z1576,Z1576⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R (R Z5269 u79 79) u96 96) u102 102),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u113 Z2726 113),(R Z5758 u96 96),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3619,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1779 u102 102),(R (R Z5010 u93 93) u126 126),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u43 Z2250 43),(R Z5298 u79 79),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2886,(R (R Z5778 u96 96) u127 127),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3104,(R Z5855 u126 126),(R u65 Z115 65)⟩,⟨(R u84 Z1234 84),Z3739,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2018,Z5039,Z2018,Z2018⟩,⟨(R u45 Z2332 45),(R (R Z5470 u86 86) u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z342,Z3266,Z6819,Z342⟩,⟨(R u84 Z1447 84),Z3880,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u8 Z2067 8),(R (R Z5225 u79 79) u96 96),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u49 Z2505 49),(R (R Z5711 u93 93) u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z3282,Z7576,(R (R Z612 u74 74) u80 80)⟩,⟨Z1584,(R Z4931 u79 79),Z1584,Z1584⟩,⟨(R u107 Z2226 107),(R (R Z5273 u79 79) u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2750,(R (R Z5762 u96 96) u102 102),Z2750,Z2750⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3654,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u107 Z1815 107),(R Z5014 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u107 Z2272 107),(R Z5303 u79 79),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2952,(R (R Z5782 u96 96) u127 127),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z3153 u93 93) u126 126) u127 127),Z5863,(R u84 Z181 84)⟩,⟨(R u94 (R u90 Z1340 90) 94),Z3826,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨Z2047,(R Z5045 u126 126),Z2047,Z2047⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5544 u96 96),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),Z3270,Z6868,(R (R Z351 u72 72) u79 79)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z3884,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨Z2092,(R Z5254 u79 79),Z2092,Z2092⟩,⟨Z2628,(R (R (R Z5715 u93 93) u96 96) u126 126),Z2628,Z2628⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z3312 u96 96) u126 126) u127 127),Z7663,(R Z616 u80 80)⟩,⟨Z1591,(R (R Z4935 u79 79) u126 126),Z1591,Z1591⟩,⟨(R u107 Z2234 107),(R (R Z5283 u79 79) u126 126),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2787,(R (R (R Z5766 u96 96) u102 102) u126 126),Z2787,Z2787⟩⟩,⟨⟨(R u84 Z1034 84),Z3672,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1879,(R Z5018 u96 96),Z1879,Z1879⟩,⟨(R u107 Z2276 107),(R Z5307 u79 79),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u90 Z2992 90),(R (R Z5786 u96 96) u126 126),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3052,(R (R Z5816 u126 126) u127 127),(R u65 Z23 65)⟩,⟨Z1102,Z3684,Z1102,Z1102⟩,⟨Z1949,(R Z5027 u126 126),Z1949,Z1949⟩,⟨(R u45 Z2306 45),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z3184 u30 30),(R (R Z5868 u126 126) u127 127),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1407,Z3861,Z1407,Z1407⟩,⟨(R u8 Z2053 8),(R (R Z5056 u126 126) u127 127),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5667 u96 96),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u43 Z531 43),Z3275,Z7415,(R u43 Z531 43)⟩,⟨(R Z1490 u30 30),(R (R Z4922 u79 79) u86 86),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨Z2176,(R (R Z5264 u79 79) u93 93),Z2176,Z2176⟩,⟨(R u49 Z2687 49),(R Z5754 u96 96),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3591,Z7799,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z4965 u86 86) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u43 Z2245 43),(R Z5292 u79 79),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2875,(R (R Z5773 u96 96) u127 127),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3101,(R (R (R Z5837 u102 102) u126 126) u127 127),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u8 Z1215 8),Z3713,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1967 u6 6),(R (R Z5034 u102 102) u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u45 Z2312 45),(R (R Z5467 u86 86) u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3236,(R (R Z5872 u126 126) u127 127),(R u8 Z308 8)⟩,⟨Z1432,Z3875,Z1432,Z1432⟩,⟨(R u8 Z2062 8),(R (R Z5219 u79 79) u86 86),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z5708 u93 93) u96 96),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u16 Z576 16),Z3279,Z7464,(R u16 Z576 16)⟩,⟨Z1578,(R Z4928 u79 79),Z1578,Z1578⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z5270 u79 79) u96 96),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2734,(R (R Z5759 u96 96) u126 126),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z787 16),Z3620,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1780 u102 102),(R (R Z5011 u93 93) u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u43 Z2252 43),(R Z5299 u79 79),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u113 Z2924 113),(R Z5779 u96 96),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u45 Z3108 45),(R Z5856 u127 127),(R u65 Z118 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u96 96),Z3762,(R (R (R Z1251 u72 72) u86 86) u96 96),(R (R (R Z1251 u72 72) u86 86) u96 96)⟩,⟨Z2020,(R Z5040 u126 126),Z2020,Z2020⟩,⟨(R u45 Z2334 45),(R (R (R Z5471 u86 86) u96 96) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z345,Z3267,Z6840,Z345⟩,⟨(R u84 Z1448 84),Z3881,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u8 Z2069 8),(R (R Z5247 u79 79) u93 93),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u113 Z2507 113),(R (R Z5712 u93 93) u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z3283,Z7608,(R (R Z613 u74 74) u80 80)⟩,⟨Z1585,(R Z4932 u79 79),Z1585,Z1585⟩,⟨(R u107 Z2228 107),(R (R Z5274 u79 79) u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2754,(R (R Z5763 u96 96) u102 102),Z2754,Z2754⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3656,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,(R Z5015 u96 96),Z1859,Z1859⟩,⟨(R u107 Z2273 107),(R Z5304 u79 79),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2958,(R Z5783 u96 96),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3179,(R Z5864 u126 126),(R u84 Z187 84)⟩,⟨(R u94 (R u90 Z1344 90) 94),Z3829,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨Z2048,(R Z5046 u127 127),Z2048,Z2048⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5653 u93 93) u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3271,Z7133,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1455 90),Z3885,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z5257 u79 79) u127 127),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2645,(R (R (R Z5716 u93 93) u96 96) u127 127),Z2645,Z2645⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R (R Z3314 u96 96) u126 126) u127 127),Z7666,(R (R Z617 u74 74) u80 80)⟩,⟨(R (R (R (R Z1621 u79 79) u93 93) u96 96) u127 127),(R (R Z4936 u79 79) u127 127),(R (R (R (R Z1621 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1621 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u107 Z2239 107),(R (R Z5286 u79 79) u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2795,(R (R (R Z5767 u96 96) u102 102) u127 127),Z2795,Z2795⟩⟩,⟨⟨Z1042,Z3675,Z1042,Z1042⟩,⟨Z1890,(R (R Z5019 u96 96) u126 126),Z1890,Z1890⟩,⟨(R u107 Z2277 107),(R (R Z5309 u79 79) u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3005 43),(R (R Z5787 u96 96) u127 127),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3073,(R (R Z5830 u102 102) u126 126),(R u65 Z24 65)⟩,⟨Z1108,Z3707,Z1108,Z1108⟩,⟨Z1964,(R Z5028 u127 127),Z1964,Z1964⟩,⟨(R u45 Z2309 45),(R (R Z5464 u86 86) u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3232,(R Z5869 u126 126),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1408,Z3863,Z1408,Z1408⟩,⟨(R u8 Z2056 8),(R (R (R Z5212 u79 79) u86 86) u96 96),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2435,(R Z5668 u96 96),Z2435,Z2435⟩⟩,⟨⟨(R u107 Z548 107),Z3276,Z7421,(R u107 Z548 107)⟩,⟨Z1573,(R Z4923 u79 79),Z1573,Z1573⟩,⟨Z2178,(R (R (R Z5267 u79 79) u93 93) u127 127),Z2178,Z2178⟩,⟨(R u113 Z2718 113),(R Z5755 u96 96),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z784 16),Z3614,Z7814,(R u16 Z784 16)⟩,⟨Z1731,(R Z4969 u96 96),Z1731,Z1731⟩,⟨(R u43 Z2247 43),(R Z5295 u79 79),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2880,(R Z5774 u96 96),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3102,(R Z5850 u126 126),(R u65 Z65 65)⟩,⟨Z1216,Z3719,Z1216,Z1216⟩,⟨(R Z1969 u6 6),(R (R Z5035 u102 102) u127 127),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u109 Z2325 109),(R (R Z5468 u86 86) u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u8 Z309 8),Z3264,Z6745,(R u8 Z309 8)⟩,⟨(R u90 Z1442 90),Z3877,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u8 Z2065 8),(R (R (R Z5220 u79 79) u86 86) u126 126),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R (R Z5709 u93 93) u96 96) u102 102),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R u16 Z577 16),Z3280,Z7484,(R u16 Z577 16)⟩,⟨Z1579,(R (R Z4929 u79 79) u102 102),Z1579,Z1579⟩,⟨(R u43 Z2222 43),(R (R Z5271 u79 79) u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2748,(R (R Z5760 u96 96) u127 127),Z2748,Z2748⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z3652,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u43 Z1789 43),(R Z5012 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u107 Z2269 107),(R (R Z5301 u79 79) u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2937 113),(R Z5780 u96 96),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z141,(R u45 Z3115 45),(R Z5860 u126 126),Z141⟩,⟨Z1254,Z3763,Z1254,Z1254⟩,⟨Z2021,Z5043,Z2021,Z2021⟩,⟨(R u45 Z2335 45),(R (R (R Z5472 u86 86) u96 96) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3268,Z6844,(R (R Z347 u72 72) u79 79)⟩,⟨Z1449,Z3882,Z1449,Z1449⟩,⟨Z2080,(R (R Z5248 u79 79) u96 96),Z2080,Z2080⟩,⟨(R u113 Z2551 113),(R (R Z5713 u93 93) u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z3284,Z7628,(R (R Z614 u74 74) u80 80)⟩,⟨Z1587,(R Z4933 u79 79),Z1587,Z1587⟩,⟨(R u107 Z2229 107),(R (R (R Z5275 u79 79) u96 96) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R Z5764 u96 96) u102 102),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u84 Z967 84),Z3665,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1863,(R Z5016 u96 96),Z1863,Z1863⟩,⟨(R u107 Z2274 107),(R (R Z5305 u79 79) u126 126),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2963,(R (R Z5784 u96 96) u126 126),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z3180 u30 30),(R Z5865 u127 127),(R Z189 u72 72)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z3830,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨Z2049,(R Z5052 u126 126),Z2049,Z2049⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5662 u93 93) u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3272,Z7160,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u84 Z1459 84),Z3886,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5258 u79 79) u93 93) u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2671,(R (R Z5746 u93 93) u127 127),Z2671,Z2671⟩⟩,⟨⟨(R u45 Z634 45),Z3322,Z7667,(R u45 Z634 45)⟩,⟨(R (R (R (R Z1622 u79 79) u93 93) u96 96) u127 127),(R (R Z4956 u86 86) u96 96),(R (R (R (R Z1622 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1622 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u107 Z2240 107),(R (R Z5289 u79 79) u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2807,(R Z5768 u96 96),Z2807,Z2807⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z3677,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u45 Z1892 45),(R (R Z5020 u96 96) u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u107 Z2278 107),(R (R Z5310 u79 79) u126 126),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 Z3009 43),(R (R (R Z5788 u96 96) u126 126) u127 127),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10114 ok10114)
