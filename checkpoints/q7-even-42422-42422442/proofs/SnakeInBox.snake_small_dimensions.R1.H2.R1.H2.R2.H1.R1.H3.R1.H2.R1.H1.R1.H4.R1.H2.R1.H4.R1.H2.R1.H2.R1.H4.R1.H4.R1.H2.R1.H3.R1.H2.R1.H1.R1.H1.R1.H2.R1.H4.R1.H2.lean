import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s30529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375437) (lf 57349) (lf 57349)) (node (lf 15100747921) (lf 136349643374616) (lf 15100747921) (lf 15100747921)) (node (lf 8560262142083443769480) (lf 1117015861212676192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257863) (lf 1098953083654209544) (lf 15638257863) (lf 15638257863))) (node (node (lf 79790579942186610048679940) (lf 878285499884830736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919873962120) (lf 8264898036627138740254) (lf 92919873962120) (lf 92919873962120)) (node (lf 1712209) (lf 78070896099342) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 1098959680723943444) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 81605370723237347941498886) (lf 954870335869190202) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325524299827) (lf 8265096200508301541416) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827015) (lf 122606687060006) (lf 1827015) (lf 1827015)) (node (lf 8389615725) (lf 130849266171952) (lf 8389615725) (lf 8389615725))) (node (node (lf 954862087049461892) (lf 810727106085814288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1423171021246464028) (lf 109963377180726) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1040479) (lf 130856044576824) (lf 1040479) (lf 1040479)) (lf 3440927))) (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 1008898681950502940) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 950352988990685192) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 1044912086343614476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454313395251101828) (lf 878304192119652376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906201765) (lf 837756400431480862) (lf 15906201765) (lf 15906201765)) (node (lf 123709085556937) (lf 1004396185324437524) (lf 123709085556937) (lf 123709085556937)) (node (lf 112434676557187076642734132) (lf 90163980468260) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 26939175837705) (lf 14228676692) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573461) (lf 918833285130780718) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272277) (lf 116009885696042) (lf 15101272277) (lf 15101272277)) (node (lf 17114783983) (lf 1044942872669356092) (lf 17114783983) (lf 17114783983))) (node (node (lf 6715326495144419672198) (lf 136349106503696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1613893) (lf 7822338323837052616762) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 1062965524495695952) (lf 942183) (lf 942183)) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 100616656707719) (lf 918833285130780700) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306960662733) (lf 1062972116733624328) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 765690006005432334) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 819744752982736926) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810447) (lf 1008898681950552104) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 1071979316793688084) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 1044926379994775590) (lf 17114800375) (lf 17114800375))) (node (node (lf 114908697043081) (lf 79167924437008) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577388723) (lf 123153624596526) (lf 16577388723) (lf 16577388723)) (node (lf 104576584825608356753915930) (lf 116010422517808) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3350935)) (node (node (lf 972861642219094152) (lf 7379409281792660979736) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13893181639) (lf 113263120072776) (lf 13893181639) (lf 13893181639)) (node (lf 1990851) (lf 6567680476157833232392) (lf 1990851) (lf 1990851)) (lf 3277107))) (node (node (node (lf 9597689991) (lf 3228021) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999399) (lf 112158508154908) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028197523471) (lf 1044957718492545036) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726093) (lf 7231862348601457147924) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731940485) (lf 13087244334) (lf 9731940485) (lf 9731940485)) (node (lf 92487031301390908245950482) (lf 7527109343968265453608) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002017000365523092) (lf 1044951123033391140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521933528) (lf 882798990016872490) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46731190542357) (lf 7822176171160722800656) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 113261777895476) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 134155384815664) (lf 6510321741) (lf 6510321741)) (lf 3457297)) (node (node (lf 10478164998020038606860) (lf 8264952076524132401176) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 99135754527527676485861384) (lf 1117004866096398412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 8560036922513145774088) (lf 15638241477) (lf 15638241477)) (lf 3178813)))) (node (node (node (node (lf 155655) (lf 3440975) (lf 155655) (lf 155655)) (node (lf 303139) (lf 1143997876692549656) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 17046683772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 8781587002582412951560) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869320014209030) (lf 756683906732064784) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127554691563656) (lf 837756396002197534) (lf 127554691563656) (lf 127554691563656)) (node (lf 53331750412361) (lf 1004417075643023374) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 747687701318516772) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600770206283894702214) (lf 13087752250) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538930286613) (lf 123156577386536) (lf 33538930286613) (lf 33538930286613)) (node (lf 2023575) (lf 1044951123167608870) (lf 2023575) (lf 2023575)) (node (lf 8389566525) (lf 1071954575231483954) (lf 8389566525) (lf 8389566525))) (node (node (lf 2080579607) (lf 819734305340571664) (lf 2080579607) (lf 2080579607)) (node (lf 1532063) (lf 113261912113206) (lf 1532063) (lf 1532063)) (node (lf 2089183) (lf 116011630624828) (lf 2089183) (lf 2089183)) (lf 3178789))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 15369314469) (lf 1144006672784883740) (lf 15369314469) (lf 15369314469)) (node (lf 100344827885064449117683724) (lf 116007603994632) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108474212521) (lf 882782497342455820) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1138699) (lf 10939990040) (lf 1138699) (lf 1138699)) (node (lf 15839084708) (lf 9371873817837565493278) (lf 15839084708) (lf 15839084708)) (node (lf 1008921229322191048) (lf 1004400583371014164) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905641205941) (lf 1098968476816965668) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10035244958226898321416) (lf 123158389555296) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134152566751380) (lf 12214255662) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101272265) (lf 950367284923760682) (lf 15101272265) (lf 15101272265)) (node (lf 8523817057) (lf 1062963868517138492) (lf 8523817057) (lf 8523817057))) (node (node (lf 10330428896601853558792) (lf 1143993478646038544) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681115943859833552900) (lf 8265069188806141919290) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 1062977070374420584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309867))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 1035920284480454790) (lf 837769590141796380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793800333) (lf 1004384090159480844) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 801718803024461838) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 954870333990141982) (lf 1155085) (lf 1155085)) (node (lf 26941189333009) (lf 6862999535715749363752) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762974726248130400632900) (lf 1004393987374891044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 91263492096038) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 79173158928400) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 136347764326446) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056413) (lf 5570527280) (lf 2056413) (lf 2056413)) (lf 3293449)) (node (node (lf 1946378251) (lf 6641584554839210524696) (lf 1946378251) (lf 1946378251)) (node (lf 13893165191) (lf 13422788680) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 666607515668217864) (lf 7315726437) (lf 7315726437)) (lf 3408183))) (node (node (node (lf 10134610055) (lf 3449251) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128485) (lf 15033171996) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929432590) (lf 1004384090293698574) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438324271) (lf 747678906030800916) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (node (lf 6863008549520194945170) (lf 837761897989619752) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 680007) (lf 1071972720797663268) (lf 680007) (lf 680007)) (node (lf 136905708339416) (lf 1071950177185005610) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 83417800140907063963435012) (lf 756683910557270032) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104750433446281242) (lf 1008905280899776564) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8389369941) (lf 122607492366386) (lf 8389369941) (lf 8389369941)) (lf 3326229)) (node (node (lf 1288081172555055126) (lf 100065759117336) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 128107132035269) (lf 123159127523406) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 74770817613832) (lf 15906676901) (lf 15906676901)) (lf 3309885)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 86869740339228) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 1004379691844468744) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 666609714691473420) (lf 1908841) (lf 1908841))) (node (node (lf 92918464454789) (lf 918841536031588368) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994736881380318601250) (lf 9150395795362336374814) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 44535388905489) (lf 1071972719321268238) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329415221) (lf 90163711967268) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 927828394254614662) (lf 954873085252239432) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864341) (lf 136350717116456) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120901717) (lf 1071972720931880998) (lf 8120901717) (lf 8120901717)) (node (lf 68727329235005) (lf 1098976173398392882) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893331) (lf 8265042144118633463824) (lf 10268893331) (lf 10268893331)) (node (lf 2089119) (lf 136351656640566) (lf 2089119) (lf 2089119)) (node (lf 15101305041) (lf 127558314950716) (lf 15101305041) (lf 15101305041)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 109955994992668) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323595) (lf 950367282642059272) (lf 130306155323595) (lf 130306155323595)) (node (lf 1049465172316979368) (lf 1071933684510588940) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2885804043) (lf 107214866432028) (lf 2885804043) (lf 2885804043)) (node (lf 26941189349415) (lf 136350046027806) (lf 26941189349415) (lf 26941189349415)) (node (lf 1008921229322158224) (lf 122605479100436) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1117027414004498612) (lf 1062939679261163556) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10035389090457605734408) (lf 17047249022) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339772796967) (lf 102262903357486) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711884953) (lf 1044951123436044330) (lf 16711884953) (lf 16711884953)) (node (lf 3162371) (lf 1099005860212703292) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988168) (lf 810731499300290584) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747289221) (lf 123157785346106) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 1099005867393450088) (lf 1876163) (lf 1876163)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 100063880069148) (lf 26940786663461) (lf 26940786663461)) (node (lf 8117504253868195217548) (lf 1004396184787566604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 882783596854083598) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887580933094851559428) (lf 92363473403944) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 167129056133136) (lf 9150395800859894513704) (lf 167129056133136) (lf 167129056133136)) (node (lf 134704738771141) (lf 950357388916310052) (lf 134704738771141) (lf 134704738771141)) (node (lf 2039929) (lf 936839987327369254) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 6715326490739862650896) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 819754096549871668) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826971) (lf 116011630624816) (lf 1826971) (lf 1826971)) (lf 3244301)) (node (node (lf 12550627467) (lf 8264898033328603856920) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 113263388508236) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 738665109437841416) (lf 7852630117) (lf 7852630117)) (lf 3211577))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061833) (lf 17046683676) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858267791) (lf 1004393985898496014) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503516619794991923246) (lf 801722100888240148) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 43431850270727) (lf 1008913531129298998) (lf 43431850270727) (lf 43431850270727)) (node (lf 8929061901273685835922) (lf 900812292772921384) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777875) (lf 116009617195046) (lf 1777875) (lf 1777875)) (node (lf 8389615675) (lf 1071954575231434800) (lf 8389615675) (lf 8389615675))) (node (node (lf 117108257235091) (lf 837748699420803088) (lf 117108257235091) (lf 117108257235091)) (node (lf 16845856947) (lf 139650057355316) (lf 16845856947) (lf 16845856947)) (node (lf 8389369885) (lf 1071972721737187378) (lf 8389369885) (lf 8389369885)) (lf 3375389)) (node (node (lf 1302679) (lf 9150422813661565763608) (lf 1302679) (lf 1302679)) (node (lf 128107668971721) (lf 123159530176596) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892455) (lf 7674647250169005228040) (lf 1892455) (lf 1892455)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 837761893560287260) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 950349690455752712) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282128667113555558440) (lf 7231862344203410636812) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110512261177481) (lf 734173610880778264) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772115115) (lf 819742001921966110) (lf 15772115115) (lf 15772115115)) (node (lf 123709085573325) (lf 1004392886789505044) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727329169461) (lf 801730897652367396) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898509) (lf 13691805772) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 9372062974519473537064) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288921) (lf 116009885630506) (lf 6510288921) (lf 6510288921)) (node (lf 8523800687) (lf 129749620326456) (lf 8523800687) (lf 8523800687))) (node (node (lf 12282159251) (lf 927820696397660176) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 1144014369366966326) (lf 614467) (lf 614467)) (node (lf 876645) (lf 130856849883196) (lf 876645) (lf 876645)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 376860) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 130305886871693) (lf 1004417075240370184) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 738668408241160206) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 1597468) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060967) (lf 1144001175227432990) (lf 61026184060967) (lf 61026184060967)) (node (lf 1745107) (lf 1044957719029415956) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 765703200144965670) (lf 2023543) (lf 2023543))) (node (node (lf 9731956873) (lf 684626311284719632) (lf 9731956873) (lf 9731956873)) (node (lf 11437512781245968695318) (lf 13825065006) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 680011) (lf 1071972721200316458) (lf 680011) (lf 680011)) (lf 3252619)) (node (node (lf 10268893321) (lf 83571205439512) (lf 10268893321) (lf 10268893321)) (node (lf 8412670170696942895236) (lf 139650460008506) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 7674476113383164837896) (lf 1892547) (lf 1892547)) (lf 3326257))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 102262903357468) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898083468) (lf 116007872462860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639370194860933196) (lf 1071934784022216718) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 9887797112474236461060) (lf 100066497314862) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 32439284441139) (lf 8264961092519480180776) (lf 32439284441139) (lf 32439284441139)) (node (lf 9003002018649834406084) (lf 122606552842276) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528306077753) (lf 1098969576328626214) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 6862945479326081286160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 109963242962996) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056395) (lf 127558314950704) (lf 2056395) (lf 2056395)) (lf 3162383)) (node (node (lf 51131384569869) (lf 837753097467314200) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259970569) (lf 1008918475039309900) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 747672308155727880) (lf 7852564517) (lf 7852564517)) (lf 3391803))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 6715371534432717832222) (lf 92919941079177) (lf 92919941079177)) (node (lf 8191291231262545068174) (lf 122605076348942) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654017663206) (lf 801722101290909716) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 43432789794827) (lf 13087719478) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579221) (lf 8265069178910537269288) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777815) (lf 122606687027238) (lf 1777815) (lf 1777815)) (node (lf 17114816699) (lf 107756703416368) (lf 17114816699) (lf 17114816699))) (node (node (lf 117110136283269) (lf 79173159075856) (lf 117110136283269) (lf 117110136283269)) (node (lf 33539064504349) (lf 7822257256844736544822) (lf 33539064504349) (lf 33539064504349)) (node (lf 123160135106764) (lf 127557509644344) (lf 123160135106764) (lf 123160135106764)) (lf 3490077)) (node (node (lf 1302681) (lf 113259898847256) (lf 1302681) (lf 1302681)) (node (lf 8560262142083443769540) (lf 1117009264142909524) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449927751) (lf 936823494652952584) (lf 7449927751) (lf 7449927751)) (lf 3342661))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 90117) (lf 90117)) (node (lf 1843353) (lf 10201563160) (lf 1843353) (lf 1843353)) (node (lf 8560262142083443753096) (lf 1144037459111149664) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257831) (lf 7674728314962298044424) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760533807327459983364) (lf 107212047613968) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127554691580068) (lf 92369580261406) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535523156041) (lf 116008006680590) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 882786895388966932) (lf 7852679219) (lf 7852679219))) (node (node (lf 113809185431691) (lf 1008908582051905594) (lf 113809185431691) (lf 113809185431691)) (node (lf 29140480991253) (lf 116559507521576) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023647) (lf 950367284655325222) (lf 2023647) (lf 2023647)) (node (lf 8389615677) (lf 134148203708464) (lf 8389615677) (lf 8389615677))) (node (node (lf 954862087250813060) (lf 9371756716550672252944) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1423205656064114740) (lf 900819989354315830) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 778271) (lf 130856849883192) (lf 778271) (lf 778271)) (lf 3473695))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 10773348927598900822020) (lf 11274616860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162573) (lf 1004396184519131144) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 801717703512834060) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454317793297612932) (lf 900827138058944536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906201741) (lf 109961766567966) (lf 15906201741) (lf 15906201741)) (node (lf 114912724066449) (lf 116008409235476) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641320661) (lf 936838887815708708) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44531361882121) (lf 116561319788628) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 12080021550) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368585) (lf 122606955462698) (lf 14564368585) (lf 14564368585)) (node (lf 1148555360443678942) (lf 1062957271447273532) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1253401) (lf 9664692240) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 112162668904506) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 1071972723750453328) (lf 942187) (lf 942187)) (lf 3195179))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9463472261) (lf 9463472261)) (node (lf 127005875314855) (lf 1008905279020367900) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510062301325) (lf 1071972718918615048) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846266603) (lf 8781415869095107444750) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 900827138461597726) (lf 11476885643) (lf 11476885643)) (node (lf 61026049777679) (lf 11274666024) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610181) (lf 1098994317488193556) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130791) (lf 1062940778772693030) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940557) (lf 819734300642738192) (lf 14026940557) (lf 14026940557)) (node (lf 12282290327) (lf 16643981358) (lf 12282290327) (lf 12282290327)) (node (lf 1827037) (lf 122607492284464) (lf 1827037) (lf 1827037)) (lf 3383707)) (node (node (lf 1269787) (lf 86871619387416) (lf 1269787) (lf 1269787)) (node (lf 15503794375) (lf 116561655005256) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 639585917635510280) (lf 1990819) (lf 1990819)) (lf 3309875))) (node (node (node (lf 10134560903) (lf 3277173) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 13825064988) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465414) (lf 1071979316256817164) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 7674584206371291693076) (lf 15906676941) (lf 15906676941))) (node (node (lf 112709673787525) (lf 819754099167117364) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031319405306755432466) (lf 7600896320263237877800) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729159) (lf 1044957720103157796) (lf 729159) (lf 729159)) (node (lf 136905708437736) (lf 936842186350624810) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 46732801155093) (lf 8264898028930557345808) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064487979) (lf 927840487606960180) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389402717) (lf 116010422566962) (lf 8389402717) (lf 8389402717)) (lf 3522833)) (node (node (lf 10478164998020038557708) (lf 98966247473176) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 128106595147973) (lf 1144026463994871884) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 765686707470549000) (lf 15638241445) (lf 15638241445)) (lf 3195197)))) (node (node (node (node (lf 155659) (lf 3457359) (lf 155659) (lf 155659)) (node (lf 319523) (lf 756691601501437980) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 1144050653250683000) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 9002947931467330224136) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605869320014209028) (lf 819744752043212816) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 10603577374) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 1044951121556996110) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 747687701855387684) (lf 16577880243) (lf 16577880243))) (node (node (lf 927820697673220230) (lf 107214866972730) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64325524332597) (lf 9150593959243499175976) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002143725928598) (lf 1044957720237375526) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389500989) (lf 1098976173398360114) (lf 8389500989) (lf 8389500989))) (node (node (lf 1677910023) (lf 8264979093723850162192) (lf 1677910023) (lf 1677910023)) (node (lf 2089147) (lf 116560447045686) (lf 2089147) (lf 2089147)) (node (lf 1826975) (lf 122608700391484) (lf 1826975) (lf 1826975)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 98959536537628) (lf 125906229469349) (lf 125906229469349)) (node (lf 100344827939109294114947084) (lf 122604673761288) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 936825693676208140) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1006739467) (lf 13087473688) (lf 1006739467) (lf 1006739467)) (node (lf 129753781928076) (lf 116558836432926) (lf 129753781928076) (lf 129753781928076)) (node (lf 8265082710607389065360) (lf 116008409301012) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136905641074869) (lf 882795691481989156) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10035389073414974177288) (lf 16644595832) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098977826827436180) (lf 100063880069166) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711950553) (lf 1004410480452206634) (lf 16711950553) (lf 16711950553)) (node (lf 8389599329) (lf 1071971067906097212) (lf 8389599329) (lf 8389599329))) (node (node (lf 10330573011789929414664) (lf 711652306021744664) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111747322053) (lf 113262180548666) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1071984268823871592) (lf 1892581) (lf 1892581)) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 954863182198259740) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886822541) (lf 1004392886252634124) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 8781451897892126474254) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 10940039198) (lf 15944059559947) (lf 15944059559947)) (node (lf 1369121227842846736) (lf 7379508369780556333096) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 102762089264516544363790356) (lf 950352990869733412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 1044926379994841126) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422740499) (lf 6198817656675055681552) (lf 3422740499) (lf 3422740499)) (node (lf 31339772813337) (lf 139646433460270) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 14160461872) (lf 1810587) (lf 1810587)) (lf 3326217)) (node (node (lf 3959660571) (lf 6862945483724127797272) (lf 3959660571) (lf 3959660571)) (node (lf 8486430125394151096454) (lf 139651399532616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 7674512142180183867400) (lf 7852597349) (lf 7852597349)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 123153624596508) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405666967755) (lf 950349690858405902) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 6567806583544469602324) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 17043571204107) (lf 98966986260532) (lf 17043571204107) (lf 17043571204107)) (node (lf 8929061901273753084066) (lf 9371783751342576058408) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 581655) (lf 1071979317867429924) (lf 581655) (lf 581655)) (node (lf 136905574121688) (lf 1098971775351881770) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 83418980840614172431630340) (lf 9371702673355143708688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104750433446215706) (lf 9371954894725486215220) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6241820701) (lf 950373882530496562) (lf 6241820701) (lf 6241820701)) (lf 3375385)) (node (node (lf 1288081172555055118) (lf 819738703387082776) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 114912455598217) (lf 13825441870) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 936823494652854280) (lf 16443547845) (lf 16443547845)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 1368227) (lf 1144001175226662940) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 950337595827666952) (lf 13893197963) (lf 13893197963)) (node (lf 66527500509225) (lf 7231790286609372577804) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110512261111941) (lf 1008913528579162128) (lf 110512261111941) (lf 110512261111941)) (node (lf 10994736874783047434250) (lf 810734802667208734) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750395921) (lf 1071979316391034894) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727597867093) (lf 90163980402724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 13423370312) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 11275305000) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973385241) (lf 1071979318001647654) (lf 5973385241) (lf 5973385241)) (node (lf 114852565098911132447113276) (lf 107756703416376) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268893319) (lf 109960827043856) (lf 10268893319) (lf 10268893319)) (node (lf 17114292407) (lf 12214829110) (lf 17114292407) (lf 17114292407)) (node (lf 15101272273) (lf 129756532932668) (lf 15101272273) (lf 15101272273)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 112155286683676) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 936823494854443016) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129196200) (lf 8781587004781436207116) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5033517067) (lf 112163272884252) (lf 5033517067) (lf 5033517067)) (node (lf 26941189349391) (lf 10604216350) (lf 26941189349391) (lf 26941189349391)) (node (lf 1008921229187940496) (lf 950367283447365652) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1117027414004367540) (lf 1071946878650122276) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 79724190736521) (lf 139651063988348) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 13422362670) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 1044957720505810986) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 1071986461069115452) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560971784) (lf 819738698689249304) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412670172896167502018) (lf 1008908579434659898) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 1071986468652433516) (lf 1876131) (lf 1876131)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 1144014369366392860) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707800064226900869260) (lf 122604942131212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 936826793187835918) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797105876965343236) (lf 107213658374184) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369121227842846736) (lf 810740300225347624) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 134705007206597) (lf 116009483042852) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440295481) (lf 1044926379994873894) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10403111059) (lf 86871082516496) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136281) (lf 8264979113515059462196) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728715) (lf 122608700391472) (lf 1728715) (lf 1728715)) (lf 3260685)) (node (node (lf 837756402512576650) (lf 92369177608216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729796874309) (lf 116561923440716) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 738665109706276872) (lf 7315693637) (lf 7315693637)) (lf 3227961))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 57728186064937) (lf 136347764326428) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967695) (lf 950352989393338382) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485263) (lf 81367618945044) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 25840603766799) (lf 12214255651) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 112161460944936) (lf 1482805) (lf 1482805)) (node (lf 1827033) (lf 122606686961702) (lf 1827033) (lf 1827033)) (node (lf 8523833403) (lf 4026990640) (lf 8523833403) (lf 8523833403))) (node (node (lf 117110136283283) (lf 1008885487811018768) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550758555) (lf 1116991671956865076) (lf 12550758555) (lf 12550758555)) (node (lf 15101305045) (lf 14160461880) (lf 15101305045) (lf 15101305045)) (lf 3391773)) (node (node (lf 1302671) (lf 837753101896597528) (lf 1302671) (lf 1302671)) (node (lf 119311039013001) (lf 136353669906516) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449944167) (lf 74770817679368) (lf 7449944167) (lf 7449944167)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 1138823) (lf 1138823)) (node (lf 10773132748219717271556) (lf 918826688060915740) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 44535388921869) (lf 1004392885984198664) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196222757367775272) (lf 747674507984289804) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 110512261243017) (lf 878288798956634136) (lf 110512261243017) (lf 110512261243017)) (node (lf 15771984011) (lf 7822257243650597011486) (lf 15771984011) (lf 15771984011)) (node (lf 114912858316945) (lf 950350790772703252) (lf 114912858316945) (lf 114912858316945)) (node (lf 112434676557187077582389300) (lf 7674647265562168016932) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 26939175854089) (lf 112163273277516) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593337364) (lf 1144006672785571880) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8120901705) (lf 122606955397162) (lf 8120901705) (lf 8120901705)) (node (lf 14093884496544902529118) (lf 130849266171960) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671546503) (lf 116557896908816) (lf 10671546503) (lf 10671546503)) (node (lf 1614019) (lf 8265042167208377647162) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 134154579509308) (lf 942181) (lf 942181)) (lf 3260711))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 8321875996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301381) (lf 1044951121154342920) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742795) (lf 747675606690611214) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624254603) (lf 13087244316) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060943) (lf 837761893560336424) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728707) (lf 1062965520469164052) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 801731996492890150) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697059465) (lf 83572547584016) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437512781245968597014) (lf 113258019799086) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 679963) (lf 1071979318270083114) (lf 679963) (lf 679963)) (lf 3285391)) (node (node (lf 10268876937) (lf 1143997876691763224) (lf 10268876937) (lf 10268876937)) (node (lf 8412670172895966150788) (lf 1116994970491748410) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 6124958618387998687240) (lf 1990891) (lf 1990891)) (lf 3162419))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663433) (lf 13422362652) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 122604942229516) (lf 1695823) (lf 1695823)) (node (lf 1639378441399517260) (lf 8781587005880947834894) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 9731940491) (lf 107214597963822) (lf 9731940491) (lf 9731940491)) (node (lf 63225878437907) (lf 100066832859176) (lf 63225878437907) (lf 63225878437907)) (node (lf 8117540287063797563540) (lf 950367284521107492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121032761) (lf 93462515286058) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 7379454313390888255504) (lf 1220629) (lf 1220629)) (node (lf 11511025036863824265240) (lf 900818889842688052) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1663131) (lf 129757338239024) (lf 1663131) (lf 1663131)) (lf 3293455)) (node (node (lf 10478020865789331144716) (lf 10200924184) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729796874249) (lf 136353133035596) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 747672308692598792) (lf 6778560549) (lf 6778560549)) (lf 3473723))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402149) (lf 6862945487022662680606) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297806) (lf 950357387439915022) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407344877774) (lf 7674647256766074994708) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 43432789794823) (lf 107214598537270) (lf 43432789794823) (lf 43432789794823)) (node (lf 64325255864371) (lf 113260972589096) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728711) (lf 91265035632678) (lf 1728711) (lf 1728711)) (node (lf 16846315707) (lf 114354578489392) (lf 16846315707) (lf 16846315707))) (node (node (lf 810731505810817156) (lf 6862999522521609830416) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570860085) (lf 8264979114614571089974) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 127558314950712) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 1302673) (lf 116558433779736) (lf 1302673) (lf 1302673)) (node (lf 7969930299079227113608) (lf 136354475212896) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 1044909887320457224) (lf 7449927719) (lf 7449927719)) (lf 3408201))))) (node (node (node (node (node (lf 548869) (lf 3457357) (lf 548869) (lf 548869)) (node (lf 1843345) (lf 139648178307096) (lf 1843345) (lf 1843345)) (node (lf 1663051) (lf 16644014200) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 8560226073697495678984) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605864921497911300) (lf 878288798419763216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 756691607138664478) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750412365) (lf 78071701405710) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 1098959680723976212) (lf 16577896691) (lf 16577896691))) (node (node (lf 113809185431687) (lf 1008913531397734458) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987412517) (lf 954855488301465640) (lf 64324987412517) (lf 64324987412517)) (node (lf 1826967) (lf 950373881725190182) (lf 1826967) (lf 1826967)) (node (lf 68727732084797) (lf 97860561862706) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 1423205656064065564) (lf 112162400469046) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1843423) (lf 134154579509304) (lf 1843423) (lf 1843423)) (lf 3490079))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 12148088997) (lf 1116985074618007580) (lf 12148088997) (lf 12148088997)) (node (lf 59928551661581) (lf 122604673695752) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 76969840934924) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454317793767399558) (lf 918841536568459288) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15906152589) (lf 112160789856286) (lf 15906152589) (lf 15906152589)) (node (lf 123709085556881) (lf 122605479002132) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905641320629) (lf 1044925280483213348) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 44533509398541) (lf 15033983072) (lf 44533509398541) (lf 44533509398541)) (node (lf 99517749035156) (lf 98964368425006) (lf 99517749035156) (lf 99517749035156)) (node (lf 16711885013) (lf 116009885728810) (lf 16711885013) (lf 16711885013)) (node (lf 8523849849) (lf 1071964470836232252) (lf 8523849849) (lf 8523849849))) (node (node (lf 31337759301641) (lf 139647641436176) (lf 31337759301641) (lf 31337759301641)) (node (lf 97926681079912863791333380) (lf 9150503897146556252218) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876611) (lf 1071979320820219984) (lf 876611) (lf 876611)) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 819747502366670982) (lf 12080021532) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 130306155323533) (lf 1071979315988381704) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 78069352497166) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 918841536971112478) (lf 13624500363) (lf 13624500363)) (node (lf 11142049619144025096206) (lf 92367298609192) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 64327672045589) (lf 1099000914557960212) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 1071947978161651750) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940553) (lf 927820693310242832) (lf 14026940553) (lf 14026940553)) (node (lf 16577388711) (lf 1015854) (lf 16577388711) (lf 16577388711)) (node (lf 1810643) (lf 14160429104) (lf 1810643) (lf 1810643)) (lf 3178761)) (node (node (lf 2080612379) (lf 711652312329994264) (lf 2080612379) (lf 2080612379)) (node (lf 13490512007) (lf 123158724870216) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 639585917903945736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506485))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061861) (lf 14227767324) (lf 31339370061861) (lf 31339370061861)) (node (lf 100948774286038799349235726) (lf 1099000914021089292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307833233612) (lf 9002749779680795328532) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13758505101) (lf 954870335466537012) (lf 13758505101) (lf 13758505101)) (node (lf 102816619602099) (lf 8264979106917989695528) (lf 102816619602099) (lf 102816619602099)) (node (lf 974937) (lf 1062965521542905892) (lf 974937) (lf 974937)) (node (lf 136905708437720) (lf 1044928579018129450) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 46731190509573) (lf 92368640737296) (lf 46731190509573) (lf 46731190509573)) (node (lf 33539064422427) (lf 116560312827956) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321693) (lf 122607492333618) (lf 6510321693) (lf 6510321693)) (lf 3227925)) (node (node (lf 1302559) (lf 9150395792063801491480) (lf 1302559) (lf 1302559)) (node (lf 128107132035271) (lf 116562057658446) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443613413) (lf 7674611221371986198536) (lf 16443613413) (lf 16443613413)) (lf 3244349)))) (node (node (node (node (lf 548883) (lf 3539279) (lf 548883) (lf 548883)) (node (lf 352291) (lf 819741997224149020) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 116007604314120) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 639588116927201292) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001325703) (lf 878304191582781456) (lf 92919001325703) (lf 92919001325703)) (node (lf 58827831861259) (lf 86869740470302) (lf 58827831861259) (lf 58827831861259)) (node (lf 53331750412305) (lf 1044957718626762766) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 747687702123823140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927828394321764490) (lf 1144021520219095098) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339638464533) (lf 1008898683830009896) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288981) (lf 1062965521677123622) (lf 6510288981) (lf 6510288981)) (node (lf 8389369917) (lf 1044932977064640562) (lf 8389369917) (lf 8389369917))) (node (node (lf 3691192343) (lf 102264245534736) (lf 3691192343) (lf 3691192343)) (node (lf 1499295) (lf 123157516910646) (lf 1499295) (lf 1499295)) (node (lf 1843297) (lf 116012436029500) (lf 1843297) (lf 1843297)) (lf 3227941))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 100059182383132) (lf 12148056197) (lf 12148056197)) (node (lf 100344827939109294114897932) (lf 116007604027400) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020816129425608) (lf 1044912086343712780) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 2885787659) (lf 107212585271320) (lf 2885787659) (lf 2885787659)) (node (lf 15839084684) (lf 123155906297886) (lf 15839084684) (lf 15839084684)) (node (lf 941365585509941392) (lf 122605479067668) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 134705544077493) (lf 936838887815741476) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10035389090457605750796) (lf 1335420) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134152566636692) (lf 12482723886) (lf 134152566636692) (lf 134152566636692)) (node (lf 16711885001) (lf 950373881993625642) (lf 16711885001) (lf 16711885001)) (node (lf 211114689265784) (lf 1062977062656868412) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 10330573028832560988180) (lf 756688302966538264) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 117111478853765) (lf 927843786141843514) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 1071984269629177960) (lf 1925349) (lf 1925349)) (lf 3457327))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 1008906378532012060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629901) (lf 1004393985764278284) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 78069352562702) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 13087522846) (lf 15944059559941) (lf 15944059559941)) (node (lf 167129056133160) (lf 8264952085320225423400) (lf 167129056133160) (lf 167129056133160)) (node (lf 102762974726248130400632852) (lf 1004396186398179364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 1098969576328593446) (lf 17114783927) (lf 17114783927))) (node (node (lf 10134659219) (lf 711647909048991760) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 6863008549512073887796) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827019) (lf 6375833648) (lf 1827019) (lf 1827019)) (lf 3178765)) (node (node (lf 3959676955) (lf 7527028270378879615000) (lf 3959676955) (lf 3959676955)) (node (lf 1646665) (lf 1117002667073142856) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 6125057697579801018376) (lf 7047258181) (lf 7047258181)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 16643981340) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912858300559) (lf 1004392886386851854) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584176538450182222) (lf 765693304271880212) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 43431850270731) (lf 954870335600754742) (lf 43431850270731) (lf 43431850270731)) (node (lf 8929043885775664726162) (lf 8265042157312772997160) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974871) (lf 950352991003951142) (lf 974871) (lf 974871)) (node (lf 2056315) (lf 97860293378096) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840616371454885892) (lf 810727101253926928) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12550824107) (lf 136351522422836) (lf 12550824107) (lf 12550824107)) (node (lf 8389369933) (lf 1044951123972915250) (lf 8389369933) (lf 8389369933)) (lf 3408153)) (node (node (lf 1288081172555022350) (lf 8264979098121896673304) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 128107668906181) (lf 139651802185806) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 1044909887320358920) (lf 16443547813) (lf 16443547813)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 92362064068636) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 1004380791356112904) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196222757368004680) (lf 7674512144379207122956) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 92919001391241) (lf 13087408144) (lf 92919001391241) (lf 92919001391241)) (node (lf 10994736881380117200906) (lf 6863008537417445982238) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53331750363153) (lf 1099000914155307022) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867061) (lf 1044925280483147812) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 954875282128011340) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299813) (lf 139649252048936) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288969) (lf 1098994318696153126) (lf 6510288969) (lf 6510288969)) (node (lf 2089087) (lf 114354578489400) (lf 2089087) (lf 2089087))) (node (node (lf 12282175639) (lf 112159850332176) (lf 12282175639) (lf 12282175639)) (node (lf 139650460467358) (lf 139650191573046) (lf 139650460467358) (lf 139650460467358)) (node (lf 1013431976714764496) (lf 129757338239036) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 113254932529180) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886871749) (lf 950373879711924232) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117020815994978472) (lf 6567707501054132387854) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 9597722763) (lf 123158389325852) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060971) (lf 139648580960286) (lf 61026184060971) (lf 61026184060971)) (node (lf 1728595) (lf 950373880517230612) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 1098968476816998436) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9731956877) (lf 684626310076760080) (lf 9731956877) (lf 9731956877)) (node (lf 11437233557518980268054) (lf 13690830894) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1007709) (lf 1062965521945559082) (lf 1007709) (lf 1007709)) (node (lf 3219847) (lf 1099009158747635772) (lf 3219847) (lf 3219847))) (node (node (lf 10268893333) (lf 954846689523630104) (lf 10268893333) (lf 10268893333)) (node (lf 7822338331541218279556) (lf 136351925076026) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 1099008066416705644) (lf 1925351) (lf 1925351)) (lf 3260721))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 1008908577555300380) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 1004400582834143244) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1044913185855340558) (lf 1941613) (lf 1941613))) (node (node (lf 9887797112474236461066) (lf 878301994170105896) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 167129056083984) (lf 9371756729744811786280) (lf 167129056083984) (lf 167129056083984)) (node (lf 134705007206549) (lf 122606552809508) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131113) (lf 1062940778772791334) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013723795) (lf 711647914283483152) (lf 12013723795) (lf 12013723795)) (node (lf 31339638497305) (lf 102266661453876) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056403) (lf 116012436029488) (lf 2056403) (lf 2056403)) (lf 3293453)) (node (node (lf 33537051025421) (lf 756688308603781144) (lf 33537051025421) (lf 33537051025421)) (node (lf 44535120437257) (lf 954875279510765644) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 7674584199774221926408) (lf 7315693605) (lf 7315693605)) (lf 3277113))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727649128457) (lf 139646433460252) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532684431) (lf 1004396184921784334) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452495) (lf 81367887380500) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789811215) (lf 12215148598) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538930286643) (lf 918826691282436136) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777863) (lf 950357389050527782) (lf 1777863) (lf 1777863)) (node (lf 17114816755) (lf 127550328602672) (lf 17114816755) (lf 17114816755))) (node (node (lf 117108257235077) (lf 9664053264) (lf 117108257235077) (lf 117108257235077)) (node (lf 16845856939) (lf 7379535399074901999670) (lf 16845856939) (lf 16845856939)) (node (lf 15101305037) (lf 14965768248) (lf 15101305037) (lf 15101305037)) (lf 3440925)) (node (node (lf 10671579279) (lf 109961363914776) (lf 10671579279) (lf 10671579279)) (node (lf 128107132035209) (lf 14228095060) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 936823494652919816) (lf 7047274535) (lf 7047274535)) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 10773348927599102173218) (lf 927833887449874460) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 42336231399437) (lf 950350789967396872) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196222757233557544) (lf 765688906493804556) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 6198790635083801870468) (lf 819744752580083736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944578863022218) (lf 8264979101420431556638) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 123709085573321) (lf 1004393986301149204) (lf 123709085573321) (lf 123709085573321)) (node (lf 112434528969722038816768052) (lf 8781451909986754379812) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 44531361898505) (lf 13826023502) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 819754091852234798) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973286937) (lf 950357389318963242) (lf 5973286937) (lf 5973286937)) (node (lf 17114816759) (lf 134148203708472) (lf 17114816759) (lf 17114816759))) (node (node (lf 12282224791) (lf 123154966773776) (lf 12282224791) (lf 12282224791)) (node (lf 1630403) (lf 109963645616186) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 134155384815676) (lf 827427) (lf 827427)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 139646432821276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323589) (lf 1044957718224109576) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 747675607495917582) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403045515) (lf 756691601501478942) (lf 10403045515) (lf 10403045515)) (node (lf 25841409253391) (lf 918826688060964904) (lf 25841409253391) (lf 25841409253391)) (node (lf 1990867) (lf 1062972117538930708) (lf 1990867) (lf 1990867)) (node (lf 8523800631) (lf 91263223595046) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940559) (lf 684626316519211024) (lf 14026940559) (lf 14026940559)) (node (lf 12282388647) (lf 14227767342) (lf 12282388647) (lf 12282388647)) (node (lf 614427) (lf 1098994318964588586) (lf 614427) (lf 614427)) (lf 3293443)) (node (node (lf 14563877013) (lf 711652307095502872) (lf 14563877013) (lf 14563877013)) (node (lf 1630279) (lf 1144016568390221882) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 6272532570977943535624) (lf 1925315) (lf 1925315)) (lf 3195187))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128487) (lf 109959484866588) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028331806735) (lf 1004410478438940684) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429788191944845590604) (lf 738671706507608084) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 112709673787531) (lf 1335342) (lf 112709673787531) (lf 112709673787531)) (node (lf 92484965266054652776169490) (lf 819747499480105000) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9003002018649834406036) (lf 1004410480049553444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775554793) (lf 801734196187250730) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 46731190509587) (lf 7527028265980833103888) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511308765289750364200) (lf 112162266251316) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 9224371956932425629850) (lf 130856044576816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326223)) (node (node (lf 10478164980977407000588) (lf 1116976278525034520) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135164195684672269221896) (lf 13691224140) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 747672308961034248) (lf 15906709733) (lf 15906709733)) (lf 3506491))) (node (node (node (lf 40134926016521) (lf 3244417) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402121) (lf 7600815249972386922526) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 116008006647822) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654017663182) (lf 81367887446036) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 43433863667727) (lf 900827140340645946) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661834789) (lf 927833890537193512) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023635) (lf 116009617293350) (lf 2023635) (lf 2023635)) (node (lf 16846250171) (lf 127550328635440) (lf 16846250171) (lf 16846250171))) (node (node (lf 954846693886673028) (lf 7379508356586416799760) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723570860061) (lf 102266795671606) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 129756532932664) (lf 794719) (lf 794719)) (lf 3359007)) (node (node (lf 1843359) (lf 123155503644696) (lf 1843359) (lf 1843359)) (node (lf 8560226109437932765320) (lf 15033401440) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927463) (lf 1062924286098374664) (lf 16040927463) (lf 16040927463)) (lf 3424585))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 90119) (lf 90119)) (node (lf 123155906756752) (lf 1116976278794076184) (lf 123155906756752) (lf 123155906756752)) (node (lf 5302231115) (lf 139654620758136) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 8707800026287440527368) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605869319544422404) (lf 756683904920084496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127554691580040) (lf 9371702681051725103134) (lf 127554691580040) (lf 127554691580040)) (node (lf 44535523155985) (lf 122605076447246) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 8781587009179482718228) (lf 16846332147) (lf 16846332147))) (node (node (lf 711647915559436422) (lf 12483584058) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 33538930286629) (lf 9371900844932887904296) (lf 33538930286629) (lf 33538930286629)) (node (lf 2023623) (lf 1004417077253636134) (lf 2023623) (lf 2023623)) (node (lf 8389566573) (lf 936846584397103154) (lf 8389566573) (lf 8389566573))) (node (node (lf 1677910035) (lf 9150404794865009737744) (lf 1677910035) (lf 1677910035)) (node (lf 1532087) (lf 918834387863830582) (lf 1532087) (lf 1532087)) (node (lf 1827023) (lf 134155384815672) (lf 1827023) (lf 1827023)) (lf 3522847))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 11342749829) (lf 92367298560028) (lf 11342749829) (lf 11342749829)) (node (lf 100344237589254090412032012) (lf 950357387037261832) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 936825693676175372) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454317793767399556) (lf 954870333587488792) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11409850508) (lf 113260301500446) (lf 11409850508) (lf 11409850508)) (node (lf 123709085524113) (lf 950357387842568212) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905641205973) (lf 1071946878650089508) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 44533509398537) (lf 123156242071648) (lf 44533509398537) (lf 44533509398537)) (node (lf 134152566751396) (lf 837769590141796398) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564368537) (lf 122606955495466) (lf 14564368537) (lf 14564368537)) (node (lf 8523849825) (lf 1044949469739221052) (lf 8523849825) (lf 8523849825))) (node (node (lf 31337759285257) (lf 1116971880747565072) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926681115941660810297348) (lf 918836586887086138) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942147) (lf 1062977069569114216) (lf 942147) (lf 942147)) (lf 3260715))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981128999074) (lf 98964368424988) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306960629957) (lf 1004380791624548364) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1071934784022118414) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 927828389891956766) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328842871013425166) (lf 1144006672784932904) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 64327135043605) (lf 950350791846445092) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 801731996895559718) (lf 17114783987) (lf 17114783987))) (node (node (lf 936828446616682632) (lf 9663905808) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107986125593821334) (lf 17046683694) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 14965735472) (lf 1810635) (lf 1810635)) (lf 3227913)) (node (node (lf 1946378259) (lf 756688303369289752) (lf 1946378259) (lf 1946378259)) (node (lf 15503843527) (lf 136352864600136) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 7674485120582419595272) (lf 1876069) (lf 1876069)) (lf 3359031))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 116556554731548) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465358) (lf 950340894765252622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 6272640663966070390804) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 12080930868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617462112403) (lf 102265856147496) (lf 100617462112403) (lf 100617462112403)) (node (lf 729111) (lf 1062972118612672548) (lf 729111) (lf 729111)) (node (lf 1121531563521933528) (lf 1062942977796046890) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 46732801187861) (lf 9150341744470226436112) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624059232299) (lf 123157382692916) (lf 67624059232299) (lf 67624059232299)) (node (lf 6241820749) (lf 116010422599730) (lf 6241820749) (lf 6241820749)) (lf 3277077)) (node (node (lf 10551960965571011592206) (lf 810731504132325400) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595147913) (lf 954876379022393422) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 74770549178376) (lf 15906676933) (lf 15906676933)) (lf 3277117)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 417827) (lf 10603446300) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 122605479288852) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 6051198665889813790732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261111943) (lf 900827137522073616) (lf 110512261111943) (lf 110512261111943)) (node (lf 10994520702000933650442) (lf 98966650126366) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53331750395977) (lf 1062972117136277518) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 8560036937906308562980) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321764486) (lf 918844288233209928) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 64325255864357) (lf 9371954888128416448552) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 1062972118746890278) (lf 5973385289) (lf 5973385289)) (node (lf 68727329366077) (lf 1071954575231516722) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691241495) (lf 837748703850086416) (lf 3691241495) (lf 3691241495)) (node (lf 2089143) (lf 1008906380411404342) (lf 2089143) (lf 2089143)) (node (lf 12986944728738600517712) (lf 127557509644348) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260709))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 102258474074140) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082885) (lf 122604673794056) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425576) (lf 1062926485121630220) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5033271307) (lf 107212987154460) (lf 5033271307) (lf 5033271307)) (node (lf 15839035532) (lf 1008893186271871006) (lf 15839035532) (lf 15839035532)) (node (lf 1008921229322190992) (lf 116008409333780) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1117027414004498644) (lf 1044925280483246116) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10035389090457605750792) (lf 1597564) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1499191) (lf 1116994970222805038) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 1004417077522071594) (lf 14564270233) (lf 14564270233)) (node (lf 211114689232992) (lf 1071984262045827132) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 84628054252196339615170568) (lf 83565970948120) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 125908377247941) (lf 116560715481146) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 1099005866588143720) (lf 1990885) (lf 1990885)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3260781) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 12214255644) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132676) (lf 950352989259120652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 936826793187803150) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143965709) (lf 107212987924510) (lf 42333143965709) (lf 42333143965709)) (node (lf 1369121227842846736) (lf 98967321215016) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 121510599237829) (lf 122606552743972) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577781943) (lf 882796790993616934) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 6641539514444890226704) (lf 10403094675) (lf 10403094675)) (node (lf 31339772715033) (lf 100067638165556) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056415) (lf 14965768240) (lf 2056415) (lf 2056415)) (lf 3195149)) (node (node (lf 12550627475) (lf 7822176175558769311768) (lf 12550627475) (lf 12550627475)) (node (lf 44535120453701) (lf 1144024264971616328) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 738665108900970504) (lf 7047258149) (lf 7047258149)) (lf 3178809))) (node (node (node (lf 11208417415) (lf 3391869) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 1015836) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967751) (lf 950350790370050062) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503584176538450182190) (lf 765693304540315668) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 25839664226311) (lf 1008906383028650038) (lf 25839664226311) (lf 25839664226311)) (node (lf 8929061900174174208146) (lf 109962437656616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038938879508502) (lf 1004396186532397094) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523849851) (lf 97860561813552) (lf 8523849851) (lf 8523849851))) (node (node (lf 83418980840616371656237060) (lf 819734300642885648) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12550824091) (lf 12080611380) (lf 12550824091) (lf 12550824091)) (node (lf 6241755165) (lf 1062965522482430002) (lf 6241755165) (lf 6241755165)) (lf 3424537)) (node (node (lf 10671579279) (lf 102264782405656) (lf 10671579279) (lf 10671579279)) (node (lf 128106595131529) (lf 1117005965608026190) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 801715504489578504) (lf 15369543845) (lf 15369543845)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 819747494782369820) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 950340894362599432) (lf 1679437) (lf 1679437)) (node (lf 13282196222757368004648) (lf 738667308729532428) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 110511187435657) (lf 107212048400400) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550758539) (lf 100066161770526) (lf 12550758539) (lf 12550758539)) (node (lf 114912858317001) (lf 950349691261059092) (lf 114912858317001) (lf 114912858317001)) (node (lf 66528305913909) (lf 801730897383931940) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 26939175854093) (lf 954875284275494988) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325524299797) (lf 1116985074887098408) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967257) (lf 1099000915765919782) (lf 8120967257) (lf 8120967257)) (node (lf 8523833455) (lf 127550328635448) (lf 8523833455) (lf 8523833455))) (node (node (lf 10671546515) (lf 113259361976336) (lf 10671546515) (lf 10671546515)) (node (lf 565315) (lf 1116992771468492854) (lf 565315) (lf 565315)) (node (lf 843877) (lf 130856044576828) (lf 843877) (lf 843877)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 116553870065692) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 936823495659749384) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 666610814203101198) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 1335324) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 1116979577328959518) (lf 26941189316623) (lf 26941189316623)) (node (lf 696403) (lf 1044951121959649300) (lf 696403) (lf 696403)) (node (lf 1117027413064843444) (lf 765703199339659302) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 114908697059469) (lf 6198790635077291409424) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437512781245968695334) (lf 112158508154926) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 761883) (lf 1062972119015325738) (lf 761883) (lf 761883)) (node (lf 3227907) (lf 9003083079038570184784) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 10200776728) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412634141899923931268) (lf 12483264570) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 630578718649188360) (lf 1990887) (lf 1990887)) (lf 3309873))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 12482723868) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854107422429315212) (lf 122604942196748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639378441399517284) (lf 1062927584633257998) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9887797112474035109892) (lf 900827139132686376) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1466419) (lf 6863008542915004121128) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 116009483075620) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131065) (lf 1071947978161750054) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013756563) (lf 756683905322778640) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119897) (lf 837768495059386420) (lf 66524279119897) (lf 66524279119897)) (node (lf 1728667) (lf 122609505796144) (lf 1728667) (lf 1728667)) (lf 3326221)) (node (node (lf 33537050976269) (lf 9371702677753190219800) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166948361) (lf 123158993305676) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 8560027915313891016712) (lf 7852564549) (lf 7852564549)) (lf 3326265))) (node (node (node (lf 13745036271621) (lf 3441023) (lf 13745036271621) (lf 13745036271621)) (node (lf 57728185999369) (lf 756691601904173086) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297862) (lf 116008006582286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 1044916484390125588) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 43433863553039) (lf 12214362166) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638579237) (lf 9371864816135868874792) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023641) (lf 116009617260582) (lf 2023641) (lf 2023641)) (node (lf 17114816747) (lf 129749620293680) (lf 17114816747) (lf 17114816747))) (node (node (lf 117110136316053) (lf 1116971880478523408) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126002723126591642) (lf 7527109351664846848054) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832804045) (lf 116011630624824) (lf 14832804045) (lf 14832804045)) (lf 3473693)) (node (node (lf 10671546511) (lf 112160387203096) (lf 10671546511) (lf 10671546511)) (node (lf 128107668906121) (lf 139652204838996) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986864231) (lf 882780298319200264) (lf 7986864231) (lf 7986864231)) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 10773348921001831055364) (lf 954855485616750620) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162629) (lf 1004393985495842824) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 76969840869388) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379382255801213173892) (lf 878301993096364056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11476967565) (lf 102265185058846) (lf 11476967565) (lf 11476967565)) (node (lf 114912858284177) (lf 950352989795991572) (lf 114912858284177) (lf 114912858284177)) (node (lf 112434676543674628493180980) (lf 9002812838871671652388) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 44533509398543) (lf 1008922877850550356) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573477) (lf 837768490630152238) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901657) (lf 1004400584847409194) (lf 8120901657) (lf 8120901657)) (node (lf 17114816751) (lf 936856480001851452) (lf 17114816751) (lf 17114816751))) (node (node (lf 12282159239) (lf 1008885489690476560) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 900822188377571386) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 1062972120760156228) (lf 876647) (lf 876647)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 819754091852234780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 1062965519663857672) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960491) (lf 8781397854696597929998) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 89620801241118) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 927833887449923624) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728659) (lf 1071972719723921428) (lf 1728659) (lf 1728659)) (node (lf 16712130803) (lf 91263492030502) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940489) (lf 756683904920027152) (lf 9731940489) (lf 9731940489)) (node (lf 12282388631) (lf 15033172014) (lf 12282388631) (lf 12282388631)) (node (lf 1007643) (lf 1099000916034355242) (lf 1007643) (lf 1007643)) (lf 3326211)) (node (node (lf 14563877001) (lf 6862900447727854010392) (lf 14563877001) (lf 14563877001)) (node (lf 5302198343) (lf 112163608428616) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 639585917098639368) (lf 1925283) (lf 1925283)) (lf 3227955))) (node (node (node (lf 2617368583) (lf 3195253) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174537) (lf 13690830876) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556239) (lf 1004417075508805644) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639378441399468108) (lf 738671706776043540) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 13758472331) (lf 1597486) (lf 13758472331) (lf 13758472331)) (node (lf 92487031319406406334308386) (lf 9371765736944066543656) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9002984002601856041108) (lf 1004417077119418404) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641238745) (lf 93462515351594) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 29139004497941) (lf 7600815242275805528080) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511308765289616048152) (lf 918833288352202804) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510321749) (lf 130856849883184) (lf 6510321749) (lf 6510321749)) (lf 3375377)) (node (node (lf 10478164998020038606868) (lf 83571205586968) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 99135754527527676485877768) (lf 139651667968076) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 7674593206973476683784) (lf 16443580645) (lf 16443580645)) (lf 3522875))) (node (node (node (lf 40134926082057) (lf 3277185) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 7822176178857304195102) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092016033906830) (lf 122605076414478) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139654017630414) (lf 936830091722686484) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 81604190059559036492267526) (lf 918841538850160698) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538661834773) (lf 9371873823335123632168) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728663) (lf 91265840939046) (lf 1728663) (lf 1728663)) (node (lf 1144052310303654074) (lf 129749620326448) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 954862087250813074) (lf 98965710602256) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 68723570810909) (lf 837769594571014198) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 129757338239032) (lf 778319) (lf 778319)) (lf 3408159)) (node (node (lf 1253521) (lf 1008889887736987672) (lf 1253521) (lf 1253521)) (node (lf 8560262138234951729288) (lf 139653010145376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 1071931485487333384) (lf 16577798375) (lf 16577798375)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p30529 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd9c7df8df91482382c703870f0ba2002c6dc8f3d1f2a37c418e8dcb03ae0e1461b87e69f2b37e45208e0b1c0e1c3c2e88f3d0d063e54426873910c230ca7caca411c1637e4703870f0ba2197a1b3cdf91482382c703870f0ba2002c6dc8e03084a0d9c61bc73b109e197a431c5fd0c610d9e701800b1b72381c5208e0b0ba237e43878b211e7a0d9c6e5821100a208c418e8df10d06218c619c6d70d351d0e2fe862e898b1fd442c886286cf109401d83970e1e17440eb84c7070a0ea47c887e4801737e45208e0b1e7a0844026829f054a37947e68e07041a1c3c59082310016372c18e8df106cb0d8c7ca8faa801737ac6fc804d054a29047058e070e1e2c842e8829f1bca18f41068fcd019230dc619800b0982131c2628e0307360eec20b865d1092212c39987350f421ec47d5829306ca0d9c05980b10a8220743a1875f02560b42005cdf9054a29047058e070e1e174414f8de50c7a08347e68f3d1fba195c424884d0e661ce43d0876510c20a4c350800300160d640b54fdd9482382c6fc8e070e1e174431e8deb1fa7195c7e7c2cd1f933f644254b219e7a37ac2f1822f1c0a09cc5674a419bf23f3c150829f1b7229047e48b211e7a37ac191831f1b9637d46f881d7006e083c0a483810fc21f8c3f287330e6a1ce43dd87b10eca0b74166834f02d13f261b08a411f9e0a8414f8deb04223f7405f867f053a38242da8fdf1bbe082c2fd8b21063e37d46f882591fa63f22590cdb91c0e3cf47df8e0308a610945904fdf80d609227eecdb91e7a37ac6e38147022e02ac4b683231b96075c01b80d105a23f6e3a78fd990da1ec2520cfcf1bd6084452083611fae377c7ea8249003601ac33f8dc7057638227ebcdeb04220ae415b8e091b8e02fc33f4fd59bd608442da8609053a382405f82bb1b8d3f4e19783311bbe3f461228247003616d414e4a419f9e0a7c6dc85ed05423cf41088a4104620c8c18f8dcb1bea37c40eb8037041e05241c087e10fc61f9439987350e721eec420876505ba0b8c0b4832f0662166c2d0834f06a6377c30b82470c063812520cdb91c0e3cf402a822d00a2380c2298dcb084a075c5204fcf9f9a379410685ed1e7a37ac1088fcf1c0e18f46fc82ad1fa201347d582310f421e94191831f0e661ce46e58df51be21ebc42487bf02920b4416e82e3059a044c19783310b3609cc6ef86591c0a105c30180e70036092a7e8cde50bda08441b182ad1be2013418f82309f9f37942f682111bf23f3c1b083631be20c7c7c7801504613f3e1528db91bf23f346f2820d1e7a3f3c1918fa31b953f366f28deb0c6a0acc7e6806b1b8d3f3e1528db91bf2379410685ed1e7a0844118801100a2372c7d18fcd9bca37ac1088635056a09243048e089f670d8c6fc4fb18b763ebe1c786789e7b37e479e8fb890a71d044294f3d9e7a05447d74f3d9f623cf41b082f304223eca7e4cfc905993f2e43587949f630bcc108820d041e37946f88df51bf20c241858dcb1c1605441b68f8e9f5f3ec46e54f3d9e7a3eba7dfc21100aa17bc1184faf9f7e0bcc10885ed046201447d78dca9f931ecc11c87998e721e627dec7ab107b16a43a0883c9e7b3cf47dccdf11bea0bd46fc4607873a01b423a860707953cf66fa8faf1b960bcc1088fb91e7a1a247de8e0a9f8f1e8439987af05993f163328fc38c8619142ae4fb99f7237947dd8fab0f421ccc3d78fc1849e0b346f54fbf9c1637d47dec30b1bf13eee19e86349f733ebc6e5815105e608446fc836d1f673e3c7d94fb7859a3ed63ca886b0f5d3ece705830b1be93ec61848df49f5f3ebc6fa4fab9f560a446dc863d054a381a7d7c3091bf13eb61278deb0c6a0b327d5c0ad051d3ea63cb8fa790da1e8a7d2c6030c5d0b760a482dc8f831cec3e04fa383ae02b41c0828f1f361f827d0cf9b0e993e7e1cd80550bde0eda7cec39b00aa17bc1dc4f9b90d61e823dec86d0f793e66107800900b20b84197824a9f2f3e1c22cc7950e6620fc30b445388b2151c2294755904e1d527cac7a10e661f841c14f938ea23e4643387f29f1f1a241774f8d909a3e2e433878c90771ce441d85a89f131e8443588489f0f083402f82bd04753e163af8f8390e61df27c0c5e10c59043e277878110d22062086c10d0036043a4cbcf831f02265424189969f07264c5df848717813e06248848b17a13df636a8f7c9eff01742fa823a9efb1c1c6024f7b850e0a042f1862c9ef31a242ef86ae9eef02fc323829c9eeb18247b9c6410d0118d66ef8deb05623792319c6350b5618ca7b8c585097214842854dd784ba09446eb4f5b8b0e3d6a7b7c3ed07c6142a7b6c64d0cf535466a98d510a153dae1b682f10b760a7237ec6490ced100e37e86fb0b890ff620184f507f93da61cd84d70bd60eea324c64b0c92157230ec8711021186e30e85970c353d9e2b584cb03ba204c43487749ecb15940ee858f1ec71dcc438882a9ec3101c2134f5f82ee07027aec5870782102c24b84789eb70f0423e4f5987823d5e2c2849d08f13d562c284a10aea165233fc64d053919f633f85b50cf93d4e0d88f518efa21cc3b54f4f8f0a20cc43c4f4d83960de41b44f4b8c7a195a7a4c5df0c593d1e2c181c51e813d1616c83389e87141c27b809b07fd3d060c781e89e7f02dc05d855c9e7b05441764f3b8412087a79cc04b01cd) (q (ReplayFast.packedGroup 6 0x19927ecc06b0e660a241224fb39bea002c6ea8deb04ca045c1dd878d059530d66fa800b1baa37ac1328f6907751e367ec878a8e67180c39943bb9bf237d40058dd51bd6099418383ba8e6b0d846fa800b1baa37ac132820906da0dc41b78de51bf20c1c1dd878910d61e8439a8e09056a18fc14847359bea002c6ea8df9060e37ac6f2826507761e3443387e507061e2443587a1186a30e439a86370c7a381c7d98fbb889a0a9a39ac00b1baa379410b8209052a0a4405886351f761cd27ffc6d90c2d3ff636d86169ff7030c2ae4e03842e380a7fcc52d0a153fde29881c09c171a2c3724dcb9bea002c6ea830d061e372c1908e0a9feb109432c4321842e0c827f9c5eb0d611bee31f86fa9fe318fc16080b105250eee0058dd504120eea7f7c05f057a08247f7823b0b2e167c10e8fd71fd53fbe10487950f2e21ac43687890f4608742cc8fea8777087479e821b0baa382c1dd8e069fdb041c034850a8fcf21643f34f8f8bfa19e2190c15106423e3a3e8c2090b9e1b6c10e835d0f1621b43e84feb81620af414946fb857e17ec37d4fe98e160e0a7f3c57309b93f961cb842507513f860f981069faf3e6c3c44fc18022041a3fbc8270fed3ece33285e50e12382a7d8cfcb0f11113621c844d0ab93eb61e2802a9f570e5c26383a69f2b085c2da85bb049a00741784f698f163f641664865842e2194701c01b004609342db82f090cb085c701824d003a01ac1788dc70b760acc4324e038b6a182414e8e09056a37921ddc5e5001637540168041007a00e47018dcb1b720e6c26b83ba9e7b08242ec8315043937c631c8656963b02ac08b80d090cb0a746f248438a46142a3a0c5df0c6107460298f688017074400582251e7a2c8a0e8cf951bca07447dd8df11f66002c1128f3d16aa0e1c0e847398e822192375c2cd0f661ce436d88430c2d1b8e37184f70dd5290630b87b3051b219c42141d1851a3e546f28deb042229020e7c1d1039e00aa520c2b50566382439acdc70c121cce035824c851b3e5431a8ddf1bca0834005824f1bea3f841468df1066208e43cb87350f463f0237dc20d0f2a1e8411d800705250a367f08f950c6a377c6f2820d0016093c1468e090c7e1bec11d80071f5a0a4a37dc00b049e3edc6f5428d801608947f082871f2a18d46ef8de5041a093c2fe828d065e08e43ca87970e661cd43d787a31f560d8437d8dc701620a4c31e8e07054a290237dc32f001608941088b1d003a3ec2146cf950c6a37941068fad1f561bec1468fe48df7084400582251f2a18d46f2820d1f5a3eac1b082e902a2372c14385fd049e37ac149863d1c0e0a946fc8db9006e075c37d82cb1fb603423a7c86d0e9d1bee37d8deb0422044c08b8fd71b8d3f866fa8f950c6a377c2cf8fe1065e0cc46f88fe51f5b1e8439987af1f593f9600582251f2a37941068f3d04223eac1498361015a0bac6dc8689054a382c6fc8e070e1e2c927d6c00b1f2a3eb27ebcfd7003a041c1c883890cf216ec1754fd79fae0ba27f0c00b1bbe3e5431a8de5041a093c6f58fe1001608946ef859f1f2a18d46f2820d049e0a4c3d087a30e661cd43d78797046e016402f8dc7163b1bec7ca86350016093c79e8deb163a0b2c0898fe3871a041a7f0c0071f6e08da7e0cf951bca08347d98faa963f1e943cc8f868df737d400582251f2a18d46ef8de51e7a1bec6f88331163a37e41b18387163d1bee00582250152008c7ca86351bbe3794106824f04223f0437d82e905de0cbc2db82390f2e1cd43d18fe1052618fc70446fb9bf2002c11282290152008c0098f950c6a377c6f2820d049e3cf41088c3518720d840e8828f0f461cd43cb82391f0e0cbc6e382ed016a03042dd86fb1b720ab42ae8fa30cca372c2bb81809f8302a47ca86351bca08342cf82930f421ccc3d78fc100153f8601182111fc20ba47d8cfb105dd3f8601183871faf0e2c1768fd58b7619e2398c731001d3f3608b82ca9f2b3cf400582251bf20a84703870b16dd30de105833105bd29066dc8f3d1bd6371c0a38117056e25b20fbc1f7020d217e327855c8f77219c42647539f6a0b4a39dc39b0777112c1dd469f872e175c26383a88b3b111c21a855c86cf21ac3dd400b801637d21b2c55908a9002e6fc8a411c16002c6dc83670d3e16642ce85d71c063efc1508de51f9a02b414987a10e661f8439d8dcb063a1c241b2473b9b7237e47058f3d03ae1c241c2469f9bf22904705870906ce17a40058db91bf229047058f3d04220d9442f823105420c746f28fcd1b96083405681d7006e0e143f087e50fce1ccc39c873b0f4221843a9829301ae168c20b869f0982131c7018b2187360eea42fc00b1b7237e45208e0b1e7a01540288e031b96075c26383850fca1ce443086d70d410d966f8820f06ce37e479e82a11bca3f341b24367801636e46fc8a411c163cf41088c351872381c2e8870f16420d9c1cd80551f7e217c1568c37082e0eec7cf84c10a463e5418e8df10d061a7c43087390fca0e0c1b08fd71bbe3f547e88249068a0d0c7eec0710a15217e1b38fbf00aa0e6c6f58df91482382c703870f164217440058db91e7a30dc20b83bb09823e5418e8df10d061a7c42f88610e6a1ce43d887e5070a033c1684f958982382c38785d11b96075c01b8385144e1f9439c876510c205bc1ac86a0986f) (ReplayFast.packedGroup 6 0x8547e848478b9237c241cc20b1fd520de2e98fe49067096c6eb42dd841e0b723f6c2631efd07ae2c181ea846f082c11b42e1841e0b8216fc20f05bd0b8e10782e28477082c11d423f841608fa11cc20b04710a4e1068292851f08341474295841a0a52148c20d05210e961cb83a4874f0e5c1d343a9872e0ea210ec2090439088e104822288cb15fc23244cd896e1332264c4b70991079e2c181e683db160c0f6471b8b021c6a234c57f08d1118e2bf846288cf15fc23342218412088210dc20904351f7e3f687de903720cc40d477990661de239bc8670e6d1d9643387648e8f219c3a347d390ce1f4a40fc86d103d1fc643687f08fc721b43f1478b90da1e2a413c86d1095201642e88048ec321743b0473f90d21cfa3ffc8710ffd200e4388802903321cc40c47eb8fd6216a412c7eb108d1fe63f587f88813209c204475b904e1d6a3a4c8270e91208e42c887e8fab21643ea476790b21d9a2d4c86b0b511cc64358730904321ac42a475990d61d622d4c8370b51207e41c85a88a8320942a0481d9042150240dc8230a81206640e85408fff207c2a044ef903613ba39fc81909dd10263ff8408801f1cfc00747378e6e003a840c5f5047b082c11e41e98b0607a283fc5190b1f15f42c744d98a4615dc26c46cb8b121b2a83ec53120c11a7e01f869e8e67084c3994ff1841a3fc27efc2131fbd3dde10a8f76a0f718247b6467f842a19fa118c21104610ece1cd83b287730e6c1dc468d897a1a320acc4bf02b1092e109824a849b084c12645958b0a1652124c2130491091e1098246848b084c12244e18972138226dc4b909b5137e25c84de882b0e7c20a43b587360ed21dbc39b076d11e62c3847887970e741e5429d842a0a7223dc58708f511de2c3847688fb161c23e447f8b0e11fa391c5890e450bbe10b82ee85e3085c17842ed842e0bb2174c21705d10bae10b82eaa0371b1c80d4f558a523d521e1c3c30a1540860f3853d08c930d60c685190afa06c48108c34a0f3102c22a4df5828a029219dc18d06751b2e3658df4a0ef161c1e0850a86330c4418c8ea0a0eb1f643bf507387ce142a838c34f031a38223f9c6590f771eec3f9506f8ae2072c1be81dea0d31a64834506d8bc618c2835c195038141a62b8837f20ad419e80981a8a0cb160c0c481e8a0c708d475f47fd90d21ff23bdc7ed0ef51efe43387bea0c31b14374505f8de63d32071c0e30055132e25b84caa0bb033c0f0505b8ad639de0b08e089c4339dc71081d71df941062b790409c0b15ac70250598a621b9282bc1671c09415636086e4a0a7059c0ef50518f021f2c19d473d801e209c39e504f8bba1712826c07903613d0625b815b099920562c18f40900f20cc40a47638fda1d8a0d9c873100d06a60d984e7035114fe29f853503bd412e27384e50675136625c84d890cb12e443244f989f21424372502d8a2640b2824ced50846386a823c23506751eb642e87aca08b40440d6417382f205cc015504383960de40af81dea083033c0ee503f82e200aa81ec1670ad61a5c70247a38ad605840c48e088c6b18d43d1503b8ae2147c3499004a07311cc0865037867240d61b487c98f921f6643887d88f8f21cc3e350338d8e1b2c2e2503185ae0ce2405c85d101540be03d81b0a05b05840d64f458d760d347a24f4d85b23d32815c4bd0ab940a63018630a04f1b14372502580f606aa811c515092a163a7f3c4b91fcd1e1e3f687868f9721a43e55021905a1dbe434876ea03f1b0c35f85c490c3219c4305003831a407a800c57d039a163c4148873031240023bed0030ef9407e28c857d039a3ecc0f4501d8dee1bd42e2501b897a1bd4346501985823c0226ec4b90aee137280bc4b909b913661d584d8a02b12e426c4831906620c2809c1df20231dcc3b6500f838a06246ef81e89f673d440d640a783123eca052c0a50022029a806c5fd20171774318500980f60f72803c6a50d521712802c1611c0b12dc702478585b21e147a688330fb9400e4398828a0031df40f44fe18d721ba2704c513096e38227ecc11503b93ee60e686f10b06063c16c83690fb221c43bf81e890df21c44374fb38b0607340f4431b85b20c6a409c8691025382626681ad10232044438876c9c0f2044438877e9c0b133440988690eea077a6fac5fd0e4537ae25c86a70c9217126f2c8330f091dce43887729bbf077c6eac77d10e61dc26e5c6c11b8f1aac6dcc5250dc930e61df83dc986b14642c7421f8082087a432c5770756136a3d0c60d0c16142a3cac64d0cf116fe2e586d50c2d055e2dd85bf02ae0bba39ac3bb1f711bee2ee862e8c6b21b43d882ce87771e846ef83bb0f1221ac6fa800b1baa37ac13287351bca1bec70482810c6a234c3ca821704120aa43208865047617c42fa86791c0a1c842ee85c50c5e18c4344852d0dc921964328dc71bea002c6ea8deb04ca1e8439a863507760a9c05a878b10da1ec4165811300b23f8239ac8651b8e1e846ef87351bd6085c05f867f1c120ae461a48658f42377c39a8dcb07761e2443587951bea002c6ea8deb04ca085c10482b71fde017c6f2823b0bf6382433f80b91f6636e23d0c73507761e2443587a11bd6085c0058dd5041230e419e88651f2a380c7ec829d1b8e37940588ff10526382431e86091c0e09341238071051219ec2ee84790816))) (q (q (ReplayFast.packedGroup 6 0x398e17b82f91cc52f06242848f178146a63208664a34f11dc23f813b096546961f785e100920ee28d0c53102ee13748d084dea117177484551a3853a02e41574c378d0630da8d0c6c5032a1b9c0e0919f809217841f783b6a31304fc0a284509b9f23e44558353124223e44558e77117137366e7826904ba09d46e64dcf9b9e09bc12b8dd89b9f46246e74fc19f82039a8cec32d02a20bc28cdc013004605f28ccc011003a05f20f7c25704ba3a4a05ec1ef017a041a8cbc445095d46560dd809c803f007c01090329c2700f402080391c25464e476890121862322864c50d2191464636d8e24a26b143489a518f86f221fa098c0cf0261463624c8594a27b44f43bf518b85b20d2c4f850458a2e0d5c0c49044a18f1dcc863518984c63a22886c565221a438a8c3c18d0a32411281ec02303011446288903ca1ab012c0c041e38c1243520edc1db0a6e078a8c2c4670a66163a8c1c04f230302d4073517f8172039a5b1c67516c5170e028805509b516ce2d980170b8605ec3589016a2fb122480245398f06202c3c0858301ea0efc39f853908c942f685e877ea2f71dfc067856f217945e628f81aca2ef14842b99175a02a405c029817aa2e7104c01551718a4621928b7c04b009e136a8b6c61922d720943c95169905a4012082c3c9020a11e27dcc37b1f71459e83a8368a1eb43d41d251658a1a15943bf8f830ee6187441481dd099610842c748458e922112822c15f0aca4114821516388e612ba8b0c0b922bf010c0735155880e119a0cdd1550f9a430a0cbc19b032d3ece0b08513038a3eca81ac2d9206a4552506c18d031228328aec9a50e4a268a8adc37916fd39de2b5818d1ced45660e29064a2af147c03d9090a2ab063c7a24e0982c638226f2c4150ab91f366f287cca24344840f34fb3831e3ecc40a43f1877e0fc23e2cf8b0ea10c6e3e2831aa2a705340d0515183123ecc83250b780a62c821f8c07b216d0f961f883e50a15453e30085ff0a1545362af84cca2971b5430d51498b1616241ca514793521ca44cf4e098ad238228a2c0b105660a3a403c2990b891f1640387c486370dec18d47c9831a0b6435e905f0f920ce28a1cfa70f6145060e5913f8ae20df40f0511d82be447289ec77303c144ee0c480a70f021b5c3b7902ca273404c0d5513782c215ac38488728ef31de43ee51358efa444a0c1c079035105fe0c1801502fd44ce24980cf10cd38260c686991c1144c638481dea25f180c126512d8026027a895c52b204d3f660c481c50a2605842b58811099a203c40b8f830ef63f640f34e0783d2381c26651298d1e4152893c77303bd44967a88f46a21b44343b851238ff2003a890d0a108d138261a58e08a23f151c2ca511d869606b2826c3592099446e3e3876aa2330e7c2ae51178bda1aba88ac07d025d444e2af858ea2233e0c4148854a21f189c371510d9f06430a885c5fd0bbe1712884c0f303d9441e80e87228c47188c31485c4a20b3e0c05351038bca440632085c4a18303d48608466a1ff18ac37450fd8a7a10aa87dc0f503cd43e61f48f14a1ef3e441d250f58ff21e4a61ac0790ac630d233ac6750ce61712406c7230cce203423450f3838a07a21e5c3cb0a152036406878703d543c6359869902ce0dfc74250ef8ee23e0c0d990c5a18a079a876cf8303d543ae2ef8f4921d316dc35843b38bd60eca873c6870d6143961e08476a1c707140ef50e1811a064c7fb50df809e0ed286ec55b08a9436e2f583b8a1b3041401550d78772179c22a50d580d60932847c3d30c220f6484750d38efa163a868c6c10e45433e31385c48bdf17bc59050cd8926163a7bcc3251ef20cb2865c80b105d4326266861d218f20ac2c750c589d61192231c48508c5430e0e68814a18314f40f350bf80ca0a0a85ec77303b9427e067909ea17706341a9902ca173013c1db50b7831203d40d590b58ede2022859c3bf01ea42cc404481190221332859c7fd07bd42c60b18811215f15a40b186990999425628e868f09c20e841f0909507b942b639e87b6a15718ac31383b6a153018404f50a7813e429600e817aa1471c8c33381ed08ce428640587829e831a3c7a0509f8ade1dcc40181dd0a7a109a84ec6390b92186432c909b904e210284cc61d0991425e022809e9baf008c0bd41998b6e1aba0acc19902b120263c088091bad425627586d90361424e1e08478881f103c2285091831a0d4c0d8508f80160a22846c0490769422e2f286e6a11310342ae4df1833e37c2843c52b0b290b9e0c481c503cd065e0cb802a82b30b9c0ac50858bd60eda3ebc68f0caa1c4a39cc69b06ba1ce43eb46b7881611da359c6b70b5e1aca841cf3b20ff1e3416a50578a7a11921ddc3bb00160c9a811c5e1076d204640881aaa04315cc290859488c7101c231500f863a09ec1a350058aca41fa7f5c5250dc6405480b86271fd5400628386e89fd7014c1db4fe58d561b8a7e8c5750b290ff631583fc9f471cdc3a84f9987820fe261ac34f18693dfe022804909b53dae0cf8f6780ce142a7b2c3af202937c60cc802a9bd71a8c6f54dd78afe408243fc56b20ad21ce2c1900e90e315ac80247d184da1f42436c2131f3121ae1068fa290d312dc7b348678afa3d9242ec6bd208d216e28c900090b3085c7b54319862e0c6242ac57d2045087e2ed821e9097) (ReplayFast.packedGroup 6 0xf3420b84aa92b3161c2c4895894f7161c2c58a7b15be31b253dccc919c6333c15b91810506257a4acc64d10c9150e22e8542917b161c2c4864d0bfa1a02444c13f0501150e0a18cde81d70894075829f2392150c1b088890b12161c57f858b150e2b1c07e8c47017e46fc33f8c4d0572318a444c22501d60a7c2a18af506c2162c2c28a810b0e2be42c48b0f158219ac07e8c63188e1fd605f867e8a8703ac14f82250b0e14042c485850b1613cc2a18b0f15f22a045728299158219ac07e8c63188e1a0408685fd027204f46308c110802317c1ed8aec8a8703ac14f82a1044a22242c3854d0b12162c2a18af515fe2b1c07e8c47021a04f462f8455090a2bda07cc10d188d03ae11285510a9e162c0758c51117a01cc62d87f502b60c740dd837718aa03e41b18a7b1396062428c81ab0eda1dcc50c81c50aca07723fac0eb117a31442c385890b0a162c3fa8207022604e462982ad188e02c415991ad0596167c31f87b318c61e647c38f7518991fd611280eb117a150c62482f30b0e15342c281a303fe256462f87f5095e12c41f584568feb315c2c38585095e12c420b843d079a0fd462e8c61007e17341d287f50faa25a636d835e92b325942c385851612123457d48bd81d6314411285510a9e316c45e8959063a0ddc62a836315d1256662b8c110a0a13cc62481c114f922f645e8c650e12316a45ecc5b182231442a8854f0a0a13cc18f83230382315c1bb8c551892069c1b189ca81f3316c62885510a9e16141bb896918a903ae11285510a9e161415280eb01f2353c45e89591a6e0ddc6a1896986c62b924acc58b0b0a2a042c38af9027e258c07a8c79016a474245ec2a501f2356c6a780eb044a161c2c58d1f117a0c7c69b8d61027e1c3c542896901ea2bf245ecd4f0b0e15442a783771a860d8c45e8ae312b2050c0728d57090a2b8269bcc251ab6353c28284f3063a0c7c6528d611a8e07043878a7c9a3f03e42c3858b18f22b7e09a810c94fb069c4ea415d905229fa07cc0f902ba2b7c53e4add8aa2153c56e4adf844a2b7c6d98d370b0e161468f91cf095e161c2c5810d191136ce2c38afa9a6f03940784d1f828604d4644848515e52b7e2c3858915fe25ac0a180e5026a2bdc2428c8894fb08942c28b0882bb03e4112815d14fa073456f81eb0efe1dcc57a8585161a44fc5104af58e4e2c4a56fc1cd0b0e16242c28b0f15fe123468f8adf15ea43b44144af58b1216145878a7f160e2bd428b85191632275c35591a09a3f16242c28b0f0b0e2bfc246850509e6430c3c18f830ec220a4095807314fe2c1c68f85191ebe275a68fc5890b0a2c3c2c38aff091a2bd62c78563163529fe286911294fb08942c385510a9e16242c2854309e629fc5878aff15d612341bb82e5063a0c7c56f9017031e29f45834a7f844a15442a785030b0a13cc53f8ae506ee0c7c58687250dca2c2a53fc22514fd2b76172837694ff29fc3938ae894ff161c2a8854f0a8613cc1bb82e5063a0c7c80b872715fa2b74582848d031e29f628691130efa07b20aec225111103e6075822502ba04fc07c896192c222262c58585150216244448a8692c3161c2c4858501ea221c57f495f8b0e162c53b80f5157d22f62c3858b14f603d457148898e4e2a12443caf90e4e2bf20aec0eb01620acc15285870b12057408991ad059618dc2cf863d0c7e1ecc6d987991f0e343c432c6090d01057607580b105660a9411280f90236310431e8fc7052503e6159895681e31c9c4b440eb854a08948e58af501d6308c0788c750236349c69b850509e607fc0e083231a7e1c3c4b440f19a4e34dc2c385030a0a162c2798135016a04240358cef1a460704191831d1a7e347c1a3870f01db0cc456e40eb95ea068c112822d05e6161c2c5813f0376348c45e80df01d6474463a40eb8b0e162c07880eb129603e44af40eb8b0e162c07580ed14f903c62c3858501e202840328cef056e057408f84b11a5d05762c4858512d6258c16587b30fa61ca41af40f19942161c2c584f310ca03c44a5888912be24fc443896101fa03ec0ae8165215a0b2a078c5870b16047c69783eb1a560e5c01f80f115f522f609f8bd118ea22f4697811f239d22f62c28587095d03c607a80f101ee22f45058a7f059a05748564af595ea473465051d180c204228e7c5870b0a258c4af848512b947362c2858b040e044c09f814301ca04d46118d2f18ea016c01882d50f661d1c04283cd07aa3e7c6954af59a4e0a9469b82250b0e16142c58323040e34fc0a180e50e1e34bc5868afd090a2bd28e5cd1b23930a7c62951c78162471615991aca38718247ef51c18072086a8dfc5870b1602fc035811089db13b46bd8d4704d233528dec5310dd11b56184830d1d6913b62768d5904da333a276c26504e6338a19bc6d51ab10cd619b84ed066946ee2968531014506de0db9152a3730c9c26b8324a36f00cc79d51b580e201ac23c51b39f1a19628d8c0ad235f18fc15a91ad859e450c149518180be46028d5cfdb01a546062fa82b71f6b0b3c7da823a9e0f165c2cf86589d47021474dc7f90e95245e05682b105251f261a587c8922b245c48a802a9cff1424391860906860932731ce631cfe3a8c1818f0697a3010c099918097832f045df848917a139ee2ef85fd0c9a3d2435185c49cc7398c73d830d1d35)) (q (ReplayFast.packedGroup 6 0xbcc11282af054e14046548c8f23821e4c3c588250f6203bc6498c7f18f2219464688c705960ae42d4827d18e1231e2c38585022604840928c1515da3222432c5cf0be63ff22d4cc79182a048416a40ef991e47043c587b101de0b6e08b82d481df21940558c8f23821e443a487550f1e1f9c3c48fcb007203242c385850b16357c6a78c5f19e603bc612811500b602140698081079a105c0d182070952051a077cd5f015600e410485870b12162c13e8d5915d2173c2f9838101a20d8407980f701de452455488c7067a19a43988d4305b616a2432cc8f23821e2c3d887910e921d543c787e70f123f2c01c8af91f9a317c6a38d4f19e6219413e8d5915d20e041b09149065e1f42574c1d7194a06ec57448659f9a309408a805b0102068c4324c8f999e33ac63682bb191d32a68df80bf19c60a02647cccf0b0e16140558fcd022e1ecc3d787b10e8e1d643a78c8f183600bc02d808501a604041e68417090612a466f4c8f99d6161c59c897508ba051466f4af995f2357a63ac11500b60202628c72715892c660eb8a20961f16242c28b0f16322c6e3958b1a988f3d3c38d4bc1863e0c8c6544a298e121b5c58b4a218b1216145148a210e4e289a575c5890b0a2b94575872707052be66758c9323821e347e64af78662285a574c0ab0b0e16142c58ae901a6105c1038099028a355c5e0845d17d12ba62c2858b15bf044c103486590ca31e460a8121059521962c2858b040e02ac06485870b0a044c0a382cb01a6309420b805b010a0f34254450195d22be2255c6830d3503e612480210b8903ae02e8ae081b7161c2c480f9199a03ac06d850101f212ac179803304361e247e5878b0f6221943c787e70b0e162c15180b915be044c08d810d191e324c6438c510cfd2b7e28084ab05e6036c019907f0435219610482a9054e2b7c4328af715d2311c167811b191a1fb46384c47859e044c093858b0b0e02d408480590c8216242c286770be208ec683844522c52bde2c385850596044c0938d0a90cb161c2c58af710ca324c57ac11b05952b7e2c3858b15be31d2255c0f90a02036c07582f30b0e162c25582a9054e2bd463a80b5188e0444611806b0562307a63ac5870b12318c7ba8ce718ea0ac46384ce785660adc6774c639a760acc6494af598c634ec622813f188e324c7f78d130086339c57a8dac9a17465c6d24ce780ca09f405083f51b4a047c4b24c478b0e162c6234c638b0e162c5748af51a6630f46318c471919318e5748fef10ca342a623c0b519cd2bd62e78f690439219632085870b122192255c0f90a02036c17984ab0546318c6088ae918c2173c10e87891f962bd462389591899311e2c3858b0bea08ec02c805f188e02fc0884af58b0e16242c58f75189a0adc62380bf15e912ae07c850101b603ac17982af017212ac3c587b1059a2a046228ce31926161c2c582d501e603dc5534ce38b0e162c57ac061022112ae10e84ab0baa3652576c3f50961171e4ac83468957082410f821b043a3cf401e85cf0baa2bd207cc0db0a0203e417985c719c60a8c25582cd05e60ae415d8d2b191e2bb46434d2b8b0e162c08691bf0266307a255c2a305e6171c2c3858b1a560aec255810d02260b52255c03304361e4c4298c8f0956321a695c2f30b8e0b32671c2f301b6140467180f89a3f18fc1494ce38b8e338a673c13323a1338e62482cc98cb173c2f9916d043931762f986189893161c2c582b505720aec6778c7515ef01ac05a81108b8f08243d987af1f163e6c10f821b043a000c019803d0b8e16642e785d90baa2bd41518af7056a0a4a57bcd2b194234fc22584d7216d2bd657b8da881f3140406d82f319c62bd410d878b0f6203e257ac5d918ca173c63085db18ba00cc01e8c1115ea312207cc5870b1603e2671c2f30b0e162c10e878b0f6203e616682d50576044c07c4ccd8cfa318a62fc05f05862b82255c5d50c7212aa62accef1fe231c2280c0db01d60bcc2c3858b18a6353c62a82a91a3614043c48fcb1f362a046af8ff118f202d4088806b00b233cc15f8ae098ab314c06d80eb0546315262dc06500550036171800d107931561798d5b0baa08743c787e71a9e31441798d5b0baa08743c988531a9e468c31b84aa98a30d847f44c4b8ffe20aa57cc9590505140610485010a061414279821f04363cf46a8803d1ac2112c0e88ca495ef310465e8db51b3e2bd626b91a495db175431c821d0f26214c255c70b0cad036e0758c4b0956036a574c5fd0b0e16247b94ae39f6e08e206dcccd0b0e16142c58ccf05522a04675863f056a036c0868c6d016246b408f919719bd036e15a863f0b0e162c08980db235a0b2c00380b10f6631b43cc811100d63324570c5fb04752a062c385890cf929ee09f828892bf19842e244ab81d612ac62549578e522ff22a1c5fb12ad12ae66780b90b0e162c25588bd19d6150c66482b90bf6255c636810d0222044c02c8fb492af017c7db823a8a8722f46758ccf0b0e46fc63682bb14f6257c55f854312ad29ee45e8ceb199e46fc63682bb04fa306c08d8975117a33ac66782bb0b0e050c66f845d167112ae66782a319ce33646718a7b237e31b44ac8ceb057612ac08982cf0f62209c38588468957338c67585f3199e0aec673863912ea17242c38585023e337c16687b30f620a3441386190cb2) (ReplayFast.packedGroup 6 0x15468a389a683b336b41398d8282b3036c07888870956031c2c385030b1613cc0ff815906461b9419b82c9133203f44aa415983fe036c07880ef110e16a4255822d0422031c12782f30aa2141427981590382019412485b90c06182401580a9108e0a7c0ec8864908f211c1398dad18c232e415d811703ae2502423ccad18ae00dc0eb8117143912ae27680da870b182412343378b1216145a58b410e522d2211fc5890b0a2e5c5c78729173103c66a780f1018e036c12782f3047e31e42768d4712c2357c4b58d5904ee3094032824512c6346c8e582a11ab6211c2e4884d109e21843f3838503ae329418e83231a86358419b84aa92d725846af80db09da03c463c823f018e093c1798603048e09240328c2512c6472c055802f022a25ac50ec38501a2282e3aa87e892d725846af8d4701b613b406385870a06162427981d7194a0c8c6b086e50dae302c5a4866b17dd258e7f887a70fce0e0c1b1833d1a8525860788c79047e031c06d824f0b0e162c4ac86091a36091c56e833d1a860d8c5d68b3101fa2a82463c2c110c922f638b8c44847f03c406d8c791a8e33cc1308d59047e0b0c15e8d5f117a346a11fc5870b1208fc33e8d5e847f03c463c8cf300be036c27680c705e617ec11f8ff12396231c65281d71475231e6798d470a06141418e8d43068e0cc4595423f8f4a1e9c3cc87e7047e0e0c1978361229103c606d85870b1603a446340c781b6161c2c580c701e231e4463c10d110e33cc6a3825f118d03c606d896101e213b24b0c0ef01b503ee035824481e3036c06388870aa2153c28185890a0a162c07d870911a20c7c1a380f091a3361c12c8d16910f093c2c3858b110e31e40868fdf0c0635646a38277118f04e46124887849e16a44438c8d0c0609240328c7f04e23052443c27318fd16a612785870b1604347ef86030272221c2d48c3c910f09d41388d7a90cb161c2c58975151603d459c47e38c7219622d4c27304ea30aa2bdccd91a9e094468040f98c0603e2276c4ed0b521f8c2bd8d468b5313b41278865199d031e06d824f018e16a427687e310cb335412c827119921c5c60d47e3849e0944132826719f21c5c61545a9818e351c66780db0af7094c135824f09da33cc38b8c248a9b0194124445f80ca09120eccc4918c503c61bb8394818f036c06380ef9aea353c3f182591a01031e07d8a8105e6117c15280c701e2346c6af8c53063e0c8c1608d43194a0d8c43540c78e1203ec17980c71b06315c0778d231b0e0aec435831f06c63592063c0fb0aa203a42a680c7045a036c127825904e209cc2bd81d91a26313462a8ce7022e14020ecc06503b115ee6088c451846045c15d8ff10a03450c16841d98422154412282490b72180c01581d90646056222fc0fb01b615442a785030a0a140418f83772292117c1a340fb81b60a842d480fb0fc6117e22f857b049e09c4139886500ca0924301870b1b5121963858c408fc7093c6a78d7504e209cc6178d910e2f01942e3c603049114062808d9d0e0e36522d4c5a91a9e09646ba45a988be09642bdc70b1afd140638587091b69117e3858d5a83b336443848db081f734043858d0e81e31c246b040ef995a1c241918d8681b70bcc2c280db01de1404443896110ca16a407d80f11a9e35d416a896b0f660c8c3e98cb112c6076436886ab0e4e0d7c0b08b0083b3161c2c581d881e303bc28080f1064625aa0eccac515fa03f454240f181b603bc280888712c2219407880fb03ae0bcc2818505194a25ac16a831f17821ec43f188c707060d841b191490b8e328207dc5870b16282a078c0db01de140444380f103fe287406d80ef0a02258444388650b5202ac2c3858b14421c5c4b5831f064607646588d4f1ad200dc0a482d50576083c3db8a7711a22afc07d873c83b3161c2bd858503b2075c0ea8c0f194a0aec5608abf138e117c22e8c4b200925ae28184f312d5287606d80ef0a02140c2798d991442075c5148cc09417282c50a80fd1439258606d80ef0a02221c0788139150e25843f387b501b603bc28088870a0613cc51081d714520b546524a8781b603bc28088871a9e30bc16a87b315521f4c5434aa981de258a543cd7505e6140c27986d10dca0d7c19181a7196125860778a210a0203bc28184f312c228a6191896b8dca258e2c28b0f12c61c9c3928b0a92c72c5c3948b0c92c3036c0eb80ef0a0613cc65689610dca28a4662496181b6075c28080ef05e6140c282831f1782231c1c1836106c6452465091bf068d231e2a8854f0e160df465e8aeb05420dda078c58512c61624078896a910f161c2c5811312c20434432cc8710ca0c8c58c8c6890cb31fc643850309e632543728a288a03036c06485870b160abc1538501021a3ddc05f811119c6044c1b0836d10ca0b5402c811305e61ecc3d88f8b0e8e1f8c8e08cd918360e040178081010a075c0d18c99027a46641938cdf09ae0f5466e486580b2044c1798ccf1a9e309401c91c10f1e1e443f387490702020404281d70346329409e9199064e355c26b83d51aa5140606d80ef05e6161c2c4850110ca19f46758d5f2382045c83f48658a0216a42c2886518a22b02432c5870b0a19ac44345a98b0e16242c58a8715fe03f4563450198da31e48e087930f1620943d882d5118e32345408c9310ca31fa077c0db0192)))) (q (q (q (ReplayFast.packedGroup 6 0x119a83fc561219940ae2e28403205541d620380f5218941763c18f83101620a48c25051a29e18ba826c1610999411e00b802702f540d62f38b20a04701440c0500f8baa08724acc05312b14026143900f05011e7e3f5879e9ffb136c842901690af209c42b417589122aa202bc52f02ea015a7f9c1c502be45427f8c25b01d53fbe0748f5c9fd3063c8234fe78bce179480a4fb5831e205411a90509f67012c0be4fad890a03f48aa4f5383123d4c0f34f8989460eac2284f85814e3dd683a836a9ee701840154f638312063c4f54f5fa1ae11426d4c43f21bd206e6d481ea8fbb206c3ee4f4b8b9e088a79ec49d17113c7e11289ac9e1301ac08343ada2de039a02bc3ad1efe45bc2e18056875f0ebc60749f993ea27e4245893a9ddb136c7f99016906703d420390ef03c11b3e4198a2287871b3c1e14ea78f321d426c8c5291b21105632884149d3b121c7b04e7f9e3e10947154e0789fa1c8a6adc5211fcd1a566ad869516dd37b629483c1093a0fea6f0c39d1f5937363af812e9b6b12448044db382b6258a6d8c52122de344a6d6c5e70bba0fe26d4cf850259367e33a872288cb160c20380f5090e11940f384e91b3b1ffc3bf4d91893a16526c3c1631d09360e04c8d7f8bba18b26bdc32d0bca30526bacd4b0ab935a614582a69acb01fc0d84d618b5643a2189cf1d06263aa26afc5b10b821ac26adc6950d2e2fd26acc24d078e182423f4ce78b56339a5d6c5c10b7a0e7c5d64d57a29e18b26a9c2810e660a2258cc5b9073a16f41cf8b189aa302d46a3c061020d17be02a85ee9a87191c14e481d8e7e207269fc35706a62d4269dc051046134de1fa86329a6708941964d2ba33a0c9a691c0b5020d346e656808f0511345e122824700de1e82689c5211fce42144b143b787d63dfc1db4623818a0a72299c211042a0a9a216c2890c46343a214c4290a6610b217fcef305fe3bb2687c2890502180c7a44d0b86da0aa2683c225055d33e61f4902299e7179c322866499df17a41184ceb8c8e1992673c5b50cc9338e2d685bb0d61337e34386ff0b5a439a66ec061013933562d685bb0d5d333e19e82f0999b17ac0278b20997b16bc65e4cc9831243ea662c689194116be2d785bb0cc9040e08190d8998317b41184cbd8bca1aba65cc3c908fd210e2c383c1108532b66568288996329d41128cada17e027a654c8f511f200aa209c3c10825329603280a0994317b43584c9d92ca01ec57746958d261a545b24c9984220c9264ac0f303d5324e649835306ae2d3a649c9e3069a27a2647c0110026041a232c40701ea079c8508464991b08941404c7f873a12ec2854c79842e084c1a34c719df23c0c636c4c71ce931a677c8efb083e3bfa632c40107f61784590408b896e159c3ff4089811200040454c63865a0c9434482f081f3084c07c4c6184d2319262bc25d230131561a6918a98a7073481a4c518ade4172626c5132161312e0c6911c9893147c8264c45808a465236ac55f21910c4618886d49883063c8844c3d8a3e4242204c56521c50e661cc840892b317ac4ac4c2b8bfa1bea612c5752319308e0378e7e836f018c0db4c1f8a56415260dc513215d087e104821e906f00ec41b49638a42258a23ec47d08f60f248b948438972210a60ac32d064a1a243574c119e3238942128f12923f1464289891e981f14842b9901497df1b048de4bc1873617042d8852709b640540bb86b0975b1bfc2ae4b3b8de61bbc4854b2b853a0a9a58cc67908fd2be633588de9067373457c88331d1e099c6f04b1787360e7429783fe961f44144074b0b86e6157257fd1a305512a1e2b58a8695bb1b3456e4afd9df239441598ee095f337346f68e9504aa3b02576c1cb10e12bae29284da95d314c425d839d0d8a2b760ca850a957f40147b19042955344d40f44a8782ce07147034a75844a0a22514c52d21fd28862989054943b0e2c1c782f093bf277c50e8ea705fa3c6a50ec2f705ea3aca4efce9d1e120c1c7874999844a0c9a209c103082611e24b5d1a90cca190c39149638ae6136a4acc4d7077123468a9814d002205ea45ec621219d21c628988708e77013c2f3873a910f2d1c423cb3f0e522d0a3f6cbfb0b5330143938c068aa3194c2e2450584161fb2281c065013913ce8b586168957180c12343378f221d24040424b87ea218a11fc3f5014107667c48f4a82b30d3c7d940f18c06092a077c1cb2075036e31e8292818f036c07881d9018e141444340c782b2036c07880ef03b212ac06383370592140c27988d10dca08fc2a8823503fe33e436b834f140d0cde06d82c9064616a453789a303fe211a0ecc0c71689056607880c701b6056419b88870a0a2a040ec85870b0a162c1c38b3b16822a344ef8b31147611740e68865a0ca1df48024505849e0aec15981d912b21824691824904e2019461141d9849e360c0ec827111790cde25580c70a0614141a3831f10ca140c27986e5066d211e2c2858b03ae211c103486581b603c425585050a060d1c18e85a9063e031c164886492c329c4534872914d9219607785030b12161427986e50aa2211c0eb8a7314ea1ca45354847908e33e462b825b027e30aa423c25904e2313409f8c1e8b5332b412c8c9c8aa316242c2855082b312ac07880c701b6140c2c485850a0a13cc0ac8347063e07fc37283370592) (ReplayFast.packedGroup 6 0x20ac3b9868f07122df49098e9f170a13645c0807b212a2e44865815b23f9425684a815b035206ac36c83de9d3f293c8ce89e90a323a7c5c95213a33a27a428c8a4f0aee2e4c74f8b84a4232e1426c8b80a41f3e0c8795207a40e12545c0519d80ae4672906d1411725481e24990ad1eba2e128ffd1ff149d48160ad904080af015c9038b9480af0e4402b4833838a033c2438832a393025c3b851bf9eaa2e1202bc057233b080c5c6518f992a37548a04057952e481402b8b9288cf325424990d280af163402b8a21237d015e2c691bf00ae463c47a88f923ea1a9486886750cce2e2423381ff1309463e2a485550dda156437c86f717262df48ce918f0e5614345c886ab171546765c98a212391463e527837d038a162447a88f90d1e1cac8c78b9121e614c45f79007030a453a02bca4f038a162447a88f9233a015c39185490dda156437a86f717261cac5c88bef144222f4312868f170214548c791f50c6243cc0c285550a62453a8c7ca4f0aca1dfc7c1877310de20a40f087130b1e032432a8423090211545c240578b1a015c86fd18f1721015e8ce8b4f149e071447a88f917de28848fa85fd0d1e407402b8b8b0a1a21fa02bc667149e071447a88f90d4619d45c490df08ce07ac4c284e30912015a8ced19d1725015e2428b8100ae2e12902c6c1240a2e426cfc52d0d82415437486a90d4a18946cf520b8a5a1ba2904c7271729481e3938b92a40b1cac5c9520396fa0e2c5ca52018cd61bcc38d51ff8ee647f68378b92a3f70e245be51f98a5a1002828c5e320a134ee2f68d3aa22f173488b4de18bf618fc15f8de09f0f3f2c7cd8f870b3e20e222cc459047547de0e280f51ea543f62ee86649ff315dc1d5844e90cf033c87e88669d4b0b247524fe1822a06aa05bc0b701cd3d9e5478a9f05b22a5a74ccf9301ad2b762c48adc8327064c7b346958d2a30145b6869917e53a5e3628dc69cbb14e43088fe0950f18c431786c51ff10c662898189038a059c8a3915106162a1a18ac6db23ed0c4e72e831906250c1618a8e9686030c0417e42fb860a0bec1878e98860b3a841828f04a3ef1b5c7985121877e122c07a9120a3eb46f42ef8a20a0a715ac82951f388ea04328f8c53121fd47be15c8670a3db072c1be914106d635a60648d688faf0ab43eb8328a3d706040e043698de20df40e58368a11342242e251e980e209220d6c18d06a606b28f3c73d0f5147962b98f7f1a25478e2ee86e2963f2c7c41c51e18c063f7a2a8c4bb097a154c2aa8550898b175c26251df8bc20ee28eec41f07aa0e92262c4c71f56131435051db8c7a0a528ecc1c51f69475e394872b1351475600d8013013941d677c8eab04a23b3a741d075007a010474150759cbe00fc755416b829205aa817c01b0491088612982209bc308ec0038292881f460c5e883fa82e31474817409783663e0c0e2907480af025c2978577075645c4251805707f605c46f080dd081d05a60a481688bd717ac85c51d38a5a14ac25946b18bbe1b7435851d1a3962c228e7c14f03a5473667386faa3972c443958b12a39316348dfd18d17214686108821305012f662b7857117b14676527837f169d465e3958a6ea32b02fc14e518f972646363958b8c96372c4458487291635462e144828300ca093274dc5cd07b2022474d83a4a3030a3c7d48238a2e71cac3928bfea2db33bc156516b808e44ee2f18230a18f2d9c3958b6e9e2312fc25c81809e1735e436b8dae9d6b0df475f4ea98d120baa74fc56d019e431c8a04d3b864634ea1efc51d09d606941ef4b0f8a2615ac89d8b0f20990bf617e8e9f1e220c1c78542fd85fa3ad417b8f1c85fb0bd417e8ea8a2ab12045544ea5846a0b1a1e4c47708f60f240834e618d6a2bac35840d1806e075c0684e198156034a709c05f056e08ea707ce131cc2383c01f8e189cc300dc01d8e609d233a44752825d1d1545363d083caa28f057c4394f99892e3e628a1c14f02f544fe25c913e908741dc421913f897a1ad289ac49321a6310288ec6bb06a23fa2366c3930d9a0a743278722a2331be4391511787b20e92889c36d0cfd441617482eb003a16dc1264e5d9cfa3a0418a8e5ca1df072c8c750bf82c24542857d0bf065142160b08872a0bb06543628c788c4b189430f901c9f2b06cc7c1908489c71e0c82e880b09c611a27b2c6a70a4a3d92679c50d2299194628690ae886b10d467946238ca2188a701c33d06da380c7ca829c801b083c00645b3804e16ca73dc2151cf514e624585389023144c4085001891a29fa29ec31f0d121ad20f6c4f52001057624681ed02b9119e07a848d08ce139c27190a30a7a4482876c85516b107b624681eca1af435c50446d582c61b5239ac49500f61cd2874d1711799439e36186e8a1c7187c37450df971203f459450d996e21c9c5b750d78e4e280a42ec34f10b9433e501872714092fb65f6872717d532e62058cb8a19b22f414450c980f24322865c52509b943261a781b0a0af0084012839d020e11e20f6c1b31f0603d40f681eb09d6415a862c18903d9104e24f8412a18312ec88c50bfa22e0c9264cc217193142de205847aa16301cc0748146a15f157c26450ad891a2e22848c3b109b51fc63f88840a10b03d486084eb08d132560e68c948a6f102c24b90e488cf1c8c333905d03d614dc29e858f2196)) (q (ReplayFast.packedGroup 6 0x123407b812f0ebe1d840d9882f23091cc62b590848da715bc4194615838a4542309c4e5206d173602d83d9010a211430d45938b9a0f4c1d287f10c2913861e4810c899710fc67c44698db6186a214c5e12171109e2fa82611f2d00c60d38031010d0f862fd845d020219c43f5875c8107068c04143df807e3eaa1eec745010d0ec63fc874b010d0ea62fa8458838f1fc430d4197851a1e920c5c529093a447c87241878a5a1b1487f4173832e142a0a6c6c50a6241f43a086e4819b0efc245846881971554868407782c2132a03ac52520a9003e5c980cb1716293c8ce89e902c2003c5c6872700ee2e545be807520dd003e102800e8197003c1028b9301962e348c687271722372c5ca40cb97262d3c8ce89e9149e2e342b88727172a0e2c5be904300eb1dc47c1919d13d2029c1c88a96801f23d447c8985019612040079021171a481c24a8493215a01d45c08b8508160f0429b83ab0a4645c42bb8ff91f320fec22885e50c8217f47bf8061016a171465481730d0a0534421400f801e293c8ce89e9171615ac0b08513099a205c3bd80cd171a2e4c393906f240504b62b5904c819b032c24081868197032c527919d13d226140668b7d039604b40e3818b17123d540c38b8100f607f42c98a97031243ec29c90b323ee1ae430886d30dd22e420c5c499030f003c4c2919d13d2293c8108b8b03fa3f6454b412d949e03345be81cb019646744f48985170a04b43b88f8303fa419454b412d949e033c90640cd8196003c527919d13d226141c48a97038a3f645c58187170a033c8328b290efe1e0c07987730ec204b4820812b0592056c0af81a700e601ec56d8963169e2e0453a80cd07d2393a0c3c0cb149e26148ce89e9001e0e2454b8fd9171606240e3818b030e1e043fe876f035606c40ad815f1ab6258c8b88b4f07422e0435583e10db62e420c5c985233a27a403d818a838f46744f4851d03173d545c04187949e26148ce89e9038a062443340cd930a293c5c280cf0ade46744f4800f1fb22e2c0e28189019603a40f3877f0f061dcc4018761208204ac0ad81a712c60e848c18f611e7a389a065ca4f233a27a45c6856501962d3c55f81c68197003c8ce89e9149e2e342b28519200a20ac30e904d1716109c5c28577105a1ff44c280cd09b2032c5c0815b00f61fec2708b9107420ec41f086110c2632c456d40cd801e46744f48a4f171a159428c90051056187482684291715032e3bb800f233a27a45278b8d0aca1464802882b0c3a41345c58427170a20b43b787fd0ee6261447b88f309b22e0403d81ab035213ac0c3818b07be0f742e680cb03ba072c8fd40cb819a032c39887ef07511fee35590ca8eef46744f48a4f171a40144148f8322b22a5a214c6ab21bd109e5c6842708522a5a3b6c043013e1d8e00d80e688532e4c8ce89e9149e401441589850ee6293c067914123f5109e4328a4e877b40144148f8322b1003e527919d13d22614347800f152e06240e28763077a01ec5c08427171a1594802882910563e0c3b9880321f6079c5c480e9022a3d7426081dd03c22e145c5815b0a46137c1d08b930e1e10a2213c985233a27a41de807b170201cc3b1800f152e1a3c8df8a4f038a46744f480cf084e2e2c0b0851310d213041d087711bda025c5c44427949e033c2b781c5233a27a40c48c0f1ab60e840ad909f20821dfc3bb8c3903ce20145c480e9084e10147ac43bd8ec6293c0078a97038a46744f481890d1e261441a8b8b1a662e142b780cf1d3a303c6ad83a102b6427c820877f0ff61db43bb8c3903ce06ac4028b8901d2147421383bd170210147ab4e9d949e1d8c0078a9710cb07148ce89e910ca2e32699c985001e2a5c3b18835171646744f481890d1e293c26c8b810a3a34cc0d5815b1ab63a745c687fd22d134ce4c2800f152e293c0e2919d13d206243b58f8310cf079c0798b28906b293c0e2919d13d206242b581610a2606ac3b5876d0ede3e0c3b9861d105a43ec2609041099640145c480c9170a0e845c6840b0aea12642284763949e003c54b81c5233a27a40c4868f130a1d8c41a8b8b02c2144c0d5876b0eda3e0c3b981e70232130241ac9850d1e120403a902117191d8e52781c5233a27a40c4807b024604745c081e70efe1dcc2608b8b00ea13645c68b85240a356a260c56b02c207721d3c62b23f1003e1d3800f171626145c9868f0d262e440fe8b8d092a1c9c5c08b950a5a41521d3c3a703fa2e321d3c00f171647f40e3cb7d172601de1c59208801f3a7c074868f130a07f45c68b29001e01d624a84932421003e8ce89e90a3213043478a4f11ee23cc802882b105a20d43fe876f0ec6003c5c280cf025a04ac164807700f601d456d81c702b6057c6998b4e838f200c3b9856510ce427c82085d1074e071c0e49122801f13043478a4f233a27a447b88f3082e136474e8b8102b601ec09581a90356033406584eb030e062c1ef800f07ba172c3fc83a89d3b1a3c8ce89e909b215dc8658b81172201ec84a4db58cd61c6a1ded19d13d20ef41e08b810a3a36d261cc777100a1dd43fe919d13d2293c74e8b8509b22e0428e807b091630e274ec56f019e3a7274fc1fd130a2e3474f9207171647ec8feca4f233a27a40b085650a32163c8ff882a9d3f2e344c29207149e46744f485650a32163c416876f0ffa) (ReplayFast.packedGroup 6 0x7ae0e281ea8acf1af46238f4689c7022c1c48908836706cc49243bb8c5602720d9c92b011606cc48441e781fa07aa0f2c57715d506ce2de85b90afe1be433d90d0833b15940e2848d01ea138c7ca81e68117022c4958175123a0e6c4928203117222ac0e5892f06fa1c944988391119a40ec490896302b6081483788950ee23e0c0f241758e5624ba085c51f06b21d2a045c08b033a22aa045c361011606740ba88970ace220c340810b0d82162463f852502260064010809f123a12342dc838f049a12c41c881b3077623a444087350abe216c46143bb82260064010809f1eae0eea0d9c6df050d042e08980190042027c48e80251136042c2dc8021049216f4012829d091a1704014838f05e2227c07b8dbd1b8636ec6e08331057e06cc46a489f91c2234c61a88da913701ec03c88d68d03067434088969107225c3608589033a14b44414681805200841c78391034107960e68cc882eb1a0449888b9033a224c1c781cb123a022c0ce892503ca229c1c8889f0d82162447b889b0a5a063c0ba88a283cb022c0ce891d124a0d840f2816107221b042c488f7232614b47c18911105245f20f2c08b03ca247444a8029124a247c1b085c105e2072c45d81fb118a077c3b88f83118e464a462c1fb0b7a00640ce802902fa1a043688361004a00841be872d1ce2208c3da82d1053a044473582b31c6922ee1b088bb118a41bc49148c58ee23e0c1c891929177022c0ce81e5123a0064014817d124a247c1b085bd004a231414e81cb118e0df41b188bb11f5231e70281df0d1e1dcc82a882b0a5a40142448912918b16e4010824c9177399c1988e6c915f0d2c16c8e7891271b042c4852511070e44441488191da248c4648fb911c91a0646f88810e2a16e42de868106c2009414e891d0cd600840fd8111072a224c7218e591c8e0d8c1588e4b067a38fa449c5bd06c2009414e80fd115e224c774837d119d224e15e82b31d8a0cf478083631de122060458881112506760ce808b124a0e442bf419d833a225e0458885924a15fe2bf893091031c9c44b419d8b7206740ff808b123a16f433d90d10dda233445c90c31f0620a43bf87d91e9a23a46e58895124a4004490430585fa220418282fa91030bf418582fa833b07fc298808b06c224742de84bb073a00942dc80211102221456e8ae9033a042414e8681118a12c445d8925091212344c948c5813618ac58b48bb9b4a32244638d2e910b015c4784881811624941b080570b8200a42dc8021032a2ba43628249068e031c1774819a1a643ca2bfc727125d159e045892483cb079445a8571125107962b185651175022e101808b11f2220448e808b03ca22ac2038417003223e4014817d0b0a0d842bf8025096e159c0fe8205115e039c44281cb02c2121c06790411c2a1dc42c888190dda1ff2440c1fd11910796045836103ca07f448a41e583fa2312045c91d110223e40f288b3175a24cc04588ac975b1bc404588aa916714ac2c288b28117101c0e6857f014e1dfc045892088cb0624232488183ca0d8448e8881122b15d42958585097600a401281d3175a22ce3608883871e23da440c881039a006401480250042229448d818921f623e4459877f122a0df42b88161224d2206448857503ca14ac2c28361097600a4012820503a623e44418881112e266c5d6837d22522e42448c205112124ce37986f1126526161cd8019005214942bb898520293d867aa89129eaf01ec48948f987360064014896311f2303a404c6ab10112f062b98bc09013149c4044f3d84fe45aa0cec6c50b16067463f4ef58a1e1a6443f4ecb838a45ec879454f8aaa153c2854ec78c72175432b8f8d236d2afe2b28abe8b87170c89d4c39831230e21f0c63907c114f62f6853c9d7704e475bc1f31a8d3a7e09282d49d3b0e440fe883d907a2cfa29fc3791e9a059c29f4a319e720a9a515ca3114660e8c51b431783ae0c5c5154e4f8e4a2d1a41ecb450e4e2d1a105c20b0bf620f2713cdd304b63a326edc281225e0a226e8c24d1ef537367b58f7f013920ce1298ef4901305dc26f47fb82ee1fea0b8c07b0a36062485986db02e114ee03d80f52166202430886e90d7214e439f853b21f520060e291c9208115b628e902482e303d424583bf031242d40b8442b8ada101c2438097019e20cc400842a9a670e3c0074ca9a286004c8e74c398a3a01ec8594c1b842608441414b9583e604325c9cfdd229910ae385842a972307144384b8da042303c2f083e90c612e2e0e284091baa07a25c4c27d0e2d2e1674583031d8d13362b484cc970340440d5485d831a21725becde71bb609446e84b4f8696461a594c045214d2b6e7c6821e952f158489a4a4f8aca0714869881493d300d488b498589b623e6355817a91ef008401481a118fd0c6e34c816318360d2c18d48f5869e3af2479c5250dd121a6360852d0c4a1ba2433cecb04d23af2266c50f0999163e197823506920b640658ec683cf079c41484e70b1d219675f8e45057a3b6a065c589070a032c68b48459d6e3afc1b18eba9087071428990be906b1464625482f831a43223e6c18d10ba1f3488448178ae20dfc8a348059fd21f3462048038d7a47623fec0250052074c86047f1838a41a23bbc07920cd1d7e7a880a68ebb03d47ca8dcc8e9701e43a0c1cd1ea506ce28c80790592))) (q (q (ReplayFast.packedGroup 6 0x994043821b043a01042ea8d34809308641548049008312e402080391a521cec627404980a633b42ec8c2100ca346413280871a62173c10e8793104a214c3c88755042612ec25c84bf0bce012418383eb206a1cec0158d2d082e313c054812501a5179e2ec8c211a62086469482a700a633b40328d1904ca021c2e7821d0f1e1f54021813f1186327c2f383cd013e068c4b445e79a32099404385cf043a1e443fb805319da084c25e84bb18c20f7c69c8d3d0c12440a2eccd311a32086425c80730512176415383d90e7634a21edc3cd07b20f6c6948da91a591766019808704ca086c3c8874900a633b463083b51a72470c63943b580b6046c0424307809212e486d908d077234f420b85e70db234d47838616844334c427e84f11a7a1b9c36c8ad080a7014c043c3071a49014e12984b904421e443a480530bb617542ec85cf1a5234d469e8d310e7646946278c2100720174309808501020f340d38959193d014e12982210f221d240298d290082021c62783b50662347410b88b3118a308402e8619016a08cc10c8d190502228c15481f3088a3f02459c253044231cc3c587b11a320adc16648a3984234a427d84f11a5a0fec1ea812712b518660898137010a0f5469643b5810e313c110878f0faa1e247e5825306b6068c3be8c9f1166069c61088c518e6017c11b82b71a310cde0228f10810f032410c82a680a71e443a48087189e014c3c9882504a612e41da8337184246941f58d3121b617d42df8d3c866f00e412984b9097e017430983370102327c0d1817c80a701240298c21193e017419b8613824234621dac087189e00e41298d2d076a01240298c21193e01740918336876b34b46278793104a1e443a48553097215143098d310bea18641e68f5f0769184e25c91a523be30841e6805d1145021e3c988250f221d2412984b9009e232469891a523be30841e6803300ba021c30981a3119f1df464f48c98972013c2fa86190c2e0f3436c90db1a79088611082530972176c2ea8d291a6a1cec8e08c4e844308840168033007a30844618c9e918f469461048c5808612ec25f80b51ee5230e25c84bf117706ec0be48b389fa13fc10b8213193231e468e8ced0662238a3bec4b9097e3eca3a0ccaf034e30b219bc25500660c340d3833704410f8608c83e08ce317ec62f879f0ce1141e2d585ad0cf10c4e78586db1b090c460108025020d0c3e3be8c94861701ec3a043018a0e1c8423b42fd86260c2c1888e5f061e3a1217dc30105f60bf2182c01d0046041a180c30106090c2e1898311060e0c2c73248b18f322132148c2bf052122b610f857f1e45229e31f82bf114d22ae31f82bf015a229e0758fa9052522961ba8b0a9147048c04243e180be0b0c05583e0914305440be44c5807e131218cc56b0631227e01a8e9a8b6301042d8489b805e31d20d6c51f0359225e05f8eb680ef144c03b48958a424792448c5d323b9223e36091f4911b04cc6a8412d8a2604b21efc5d707bd1ac634286b0910715945ec4833873e20ca20acb19011503160628414910315dc7b2442da19a10b2433c0111a3520ce82b808a903315dc7c448018ae636c23a5d149049a01bc7ee473f8d86180c8de47398b5616dc36186210e6b23cc35a46818aca206232ec5d10e0e1b5c39c4613834e021a2e0c63d015a1fbc3fb87f91f3621443ab82950cba0df406b45b18bb643d410f45959d3a0e522c7c63f056a18d4148457f8baa3cea058c2b30162036a29acb4516462cf44ed851b9c12003a271c5772121095e27182571d2209641308e9489c7138c433826504da3b02271ce8b1d1209cc747425784a2095c41944878baa46da241cacd15a61c9c56a4465844a18c21f8c6d916210eee0078235162505d61bc82d9039a063c1a591470c2a14d430940979682163c586408b8116025c0ba8924836708947bc408b840a17042d880970da20fc41cd86af12c6056c0458bc10ae614841c585950366025c48e84650942457445589130a360eea232c481117206cc04b891d22ba200448c43f1925e025c1f8839b181e1a4c23282031b9d11961c3808a87f3063c39f87811e8d0fc61cd8c0f12410eee24583f0862f15d42ae408b811624220d9c1b30116025c4668391121a1c9448541b387122332084c39b003200a40bd8d5f09bd025e27188cd012e11941c58930812f06cc271892b123a00642de8029004a16e42d880210e2a025c2b9857507f20eec241810901ce080c2c8817d0cee0c5c24386310dc61a3c45c8921112a3f6445544878b6216f43328d06862f17042d886b515f2396c7198e871e563cdc07e8316890708140d943bb836608140d98097125614ac1cd8019073a0084101859107750fe6295839b00320e740108481040a080c24183bb87f20eec1fd448389062244245890e8907121c241888e812f24ac0d9820311f2248445c81b3040a22540e281b31256080c2958595090224742bf8681012e033c3b884c1085622b2340c56b038a22940c481611fb243ec3bf87732262246a2bfc91d036622ac289816107e23d82232c92b036614ac2c284e30116247445881c50afe243410188a111f22404289856b02c21a0410287fd0b2a2234376848108ca0fc447f8f5511f91a06458820311f224042b588a1038a15d459d88ff08ca0814446457f836624ac27182031165) (ReplayFast.packedGroup 6 0x28da200c0ad0eae1da43d58b1d02de13ec648835b83460cda148c03b015a1a7c3f787f91f361d5c27d80d703ae365a110c68f0076352c0eb82211d321a7a110c4fd09e210841488d5484170844076808704fe175c1cb8041015a083411084170842082c6ae8d4b1946355431f831d07ea350480583630d0617c47de829484171a3c1ad827f008e082c18e8cb507b70fd4673900a84170104056871709f61e943cc87ab0c7e0ad4106820b0b421a0c6b18cf51ad609641fa91ad0476044c02c80a0841720ec10585f11a0a0fd4805435b8422021c13f84fd09e2368c148c6e51a6d088610880ed010e09fc02385d700760e8402080ad01920bcc2a985450442100418e835b08a20fd4805860307b61d443a687bf1f360a4427d8d811ae234441b18c3689f70ad468f42919aba3504678863f06c60a421edc3db01a5100601d80ad197e328c15a863f05261e943d48f910eaa0e9406983cd07ff044c08b80a100c2319a1adc21101da021c13f85d70076010405685570aaa0c741bb835b06c635046b882b50c7e0a4c3d287a91f221d541d280d3079a0f6e08981bb01490d6e25c8ba10d1e13f427886e5174e1a4c5d242218422021c2eb83970bc608346578d4b1b2e0c7415a863f1ace0a4c34187a51f2220ec1d285f1079a18c2076c27f07420324020855309fa13fc2a2845704420d6c21283db1ae632bc18e8d6701da0d1c67e83310e0e2e1a1edc4250bae1a3c01d84fd09e217041d283cd0dca18ca1adc0c90a8a0e842a984570082155c2aa84b909fa13fc6c98cbb1afa0c741bb80ed1ade0d1c686836306622de45bb83a308422dd41fa8da08443151406483a10aa6115c25c84c70442364c0eb870914cd088626384b9084a1c1c5ea40ed84fe1c5a029c425113d010668c804119960844692822105e60f6c1ad8323063a34f468e8d210d060a94112822f1a6a1c3c07683ff1842014c1388d310c0615441c2832f0cb90ffe1ed804119960d6c02688c28707105c2f74053984234640208ccb0c2209d402983ff15e10d6e64f804119960884200831f1a7a348427d85d906b634a426384b917e90d6e0208ccb04420c7c69e83db05e6349468c84bd097212fc2f7873b082e34d42e8865f109a213c3e987e707060d84178832f06b609cc13888c71a61176669e8d2107b634640208ccb042212e427e84f1034e3084462813f18e617646948f9d234a0fac69886e71a5a1b6408f89a68bb30f6c0d38c21027e068c69e8041199601341108d190972131c112809d160a019412c8cec89f734f43848d2488030f6c692804119961004152870b1a6910062008c9f1a42088468c84bd097213f427f84f1215e1ba40768b89184207041388a7c81db34746908d1909fa13fc676834704b203b21edc3db1a32348427d85d904b22e2467645d987b612e427d91a51a5234842008c4f044234940208ccb09fa13fc2f38c9f03ae287c2638d3d063e176468e45e78082332c1ed8047118517665c48ced068e2bda27dc04119960f6c02384b9097e22ec68c8d211a6209cc2008c4f1a4a13f42788c9f03ae1ba436d8a2488030884020822519950f6e1108041199608946278c21005e346409082210082332c25c84bf09fa13c4156822d1a4209c427d8323063a34f468e83db1a621b9c36c896703fe05f21edcd1904e20104665822f05e6084420086d1010e34e41ed8ced0c06346413884010da21a0c31883cd0bb21d143e7808506ba016419780f08bb30d9c43680850e921edc16a44fb9842346469082711a4a313c1108041199613fc2788c9f0382075c0d38f1e87b734641ed8fcb05950f6e02e8d1904e20bcc0208ccb0e8a1f3c040835d034e0cc41ed8c9e880334646158fa51a7233b416582b90ea50cde09c8cdc844312fc25e85550aae08841bb838705d90bbe25c84bf09fe13c48f54221897a12fc1778337044234846278d1d1a4a010466584fd09fe0bd41a386131842011c13c916c844334746928041199613f427f804d0c3234841a382f5044209ec89d42218082332c026840104410cde25e84bf05de347469285d9097a12fc1778d1d066e313c690861918420104665804d1a3209c427d913b0bcd13ee69286190082332c1528d35080209ec67683310e162d42200cc210082332c1528d351a62014c1ff8229227e2d6c3878d3c87ff12e427d84f107fe100421f85ee8c3334646928041199601341088f3d118a34c463985d91a4209cc110827919da17d415b833115c5088668c8d3104e601046658cc104410cde25e84bf05de347469280411996032430c8c21008e45b413c8ced1a420cc417a8d25066e327c0eb8a3e8c3312f425f82ef1a3a34942ec861380e634940208ccb09fe13c46908613193e07040eb81a71361184e25c84bf2045179e69880730082332c27d84f11f7e34a41ff83d91595176617a8d2087b70c7468e43078bea384a165c2b91fe1021e2fe85e680a712e41ed4049948a05845b240419a4208640298ced0426021c68c82650092180c020878f0f161f543d883070596176463982bb1a720aa42f3c4bd0976177488045d98c061ccc7ef832f04fa0d6c61081a3034e327c3be82a6860f34642ec8c7300d60c1a2ecc113022e046c08f8c4f184234b4021806504fa08fa183c6030492093413e832f18420d6c09081a3034e233c62740419a32)) (q (ReplayFast.packedGroup 6 0x44c08b8c7b010707cc81c40098106014405680091ae233d415a84fb1f361ebc6b18259059900266b48083015a0a2c17984b9063e08941168197001232ac6c08cf71b0a00dc0eb84fb0f4a1ea43cc87550596034406b8c29024a105c1ef85ef1aed00260418d69032e08940048cbf1a22075c1588259142900260418d69032e0c7c056828b09720ad427d87a91f361d543d780f10296326c68a8d09006e075c004831d01ad052e0418d69032e0ad405684fb1f361ebc07887a50f3208b4112828b05e612f425f85fb04b20b2c11c91af15c20cbc089812500b20bc41b0886b196e052c11f8cb4832f0c7c056828b097233f46cb8d9b1ae609640cb88a71b1e30b400491a51b1107566c284c71aed020e02880831ace0bcc0ea820b015a365c6b98cd709f63f5c076420b863e366a0eac08304260a2c25e84bb097207541058d8f0c06178c00485510b8a362433085ee84171a3c19641d5815a065e2e58d971ae613ec0cb85f30415020e02880ad0106180c0ea8cbf196e0ad427d8f9b0f5e03c465541d5815a07541b082df056a13ec16e8f9b1ada1ebc0788d6285bf12f425f82e083ab075c01b80ad05160bcc2ab85550702075443587e50fc21fa41bb82e5056a0acc7c58f9b0eaa324414a80d101f616640908223188609e467440838aae014414582f30aaa020c16f836106ee0b9443582b5056609340358c9085c3333c6b842df815a0a2c06482dd1ae213ec3d4875501a204846138401054d0b7625e84bf199d020e02880ad097a12fc6538cbf056a13ec7cd87af199e014465382e5049a091c035824f1f9a319a028c0ad05160bcc2ab855505ae020c1b1837703aa32ac19282dd197e0ad427d87a51f361e643d782e301e2326c65b860304f6100402842dd81060d8c2ab80c90aaa0a2c16b837703aa32ac64c8329015a0b742f885fd0c1232dc64d827305620cc48c042dd82d60ab2115c22f09690756056828b01920bcc0eb82a7044a286443582c901a2282c1c040838106086416b832482d712f425d910281070bcc6b981d5192e05240418cc705620cc41ed87c105c2168c2d089171f520b7a041c1d5192e00dc6b982d70656020c05682f3097208ac67484fb0f4a1ea43a387650eaa0b7460c812104e2069c04480d302d60f3420b83a30766336a16ec0ad029203241b0828b05e612f425c82ab0bca1abc36882dd1712338216ec4fb0f4a0a343df82b504e60b742f986170e2a166c2ca832f05c108ae109828b01920d9c261806505561954320822a898733841398c9709fe13c460c81c10512069c8e189c7056631aa1b3c0870555075616b828b019212f425d821103aa0d9c1948d970bda182425ac5c5083b1904156440184f215321b3c367056233f21b3cd7303aa0d9c67e43db8f361e9c16f859f122d0d9e1b3828b00190d9e198821105e612f425d85e91b2e19042e285f105be1e5c3de8fa7122e168c1708149195d07566b980ad056a13ec3d2879903aa0b8c67e431d8706340a171c259066217ec11c42df84b20cc411c41d5815a13ec3d48667044a08bc11682df0c06075216fc211015a0a2c10684bd097612e42e285510cc240d46578d89006e05241cb873d00b2092216ec63f09f617cc3d587eb0cdd0a3e2aa8e068443097467040839ae60b5c056820d05e6020c110878901da32bc01b8149051e0b8c16e85a70b460cbc19882950f4a1cdc02c8cfd05231824126428f841a1f0c3e087a723b60a5414786370b4a0ac439e805919fa08ae25e84bb0426182412485c504560cac2f28ce484433e6c1b38295051e45142d182b105be0b8c197814918ce078c64d40838106365a105c2731ffd020e05682b509f61e947cd87af03aa020c65740ed8072099410d40838f7e3e2c056820d05e600dc0a482dd05c60cbc198859b0b4e088c39b805901da093c04140ed9f9a03b46358733198d075615a80ad09f63e6c3d78d8f01e309cc16640ed844a020e0788cfc80a313fc27881c100a2310c60b82b510d5014609082711396163c0d38cbe80130024006c0c9055900261128211010e010407685d700760e5c05682f30bc6083425c84bf041600346148cab1ae636040908051063a18fc27d8d630f4a0d8c34187bf0e8e20ec17185f1001218c41e6808302f9003607680410422021c10580ad001a052c09081d5063a46bc65f41d581da08440438041041600340a581210bae0e5c05685570aaa0ddc2f18211097a12ec27e84ff235e365c6b883630d06075431b85c50c060d1c688833115ad07568d7820d052a46b48e287a50562324441d8d110be23f7a0a5c0410aae15546218c17185a0ad418e8377184e0d8c55d400d8422021c2eb803b015a0bcc2f184b504e209646068c43182e3074616863f09f60c7430187a50f561e9c613862f0f7e3e4443087e706c61a0c31886d10d360e04171800d0d3a0f34388870503aa052c2fc85f709860e9420e881c84171a3c26384f109fe056c0e080ad09720ca410581d7143e26d41108c291b02048427d8fa101a1088625c827104b20d3c60e833d1495082e27884ff038212e46b98c2d0e8209c44e740ed808202b41798211008e09fc076808704160884148841708420f7c1ed8d8c87bf131c01d8041015a12e40eb84010ff20f7c1e685c101a21d443a687651f3605bc27d81a31bea368a2e0ca1f0592) (ReplayFast.packedGroup 6 0x1b646cd40f1819208e410c8051001a088411180f103ae08945114223801a014411c8221019215142a9821908ae088c12b81d7047a305a110c0c90a8a154c10c84571b263624110842504fe2bca12bc27f008e03242a282390aa6086422b8051001a088c0eb8cbf197632cc2e98197007621344288f910eaa0e941e683ff12ba034c09c80ab18cd08f606485450472154c10c845700a2003411181d7197e32ec11e8cb30ba6065a11ec02f024221244288fcb0eaa0b2c0698c9b015609ec3018fdf18cd088e1128a1a8443364c6168caf1b2e3624090802f0ba610940cb884d10a23e443a38755106e034c06c800702c20202028c00900820884150805104a20964669422180a2094412c8cd300a2097412c800d0192154c2a28221195636046be8d7903ae0ae410c8457044635da110c05104b235ca028c22100a203242a984b90a8a08f412b85ef1f3a086422a8d0907d609d460e425780a208f46868221193600dc0068d11049e0bcc68185d3084a065c42688511f221d943aa869f19fa34540eb831f163a036467a8c6f024208b40b4835b183908f6110823980120a84020422180a2331c1328cf6832f18e47fa40598e0e195a029c215097a12ec029405180b2065c301822100a23382110c26504d235e20cbc059049e15340cb41d59c060c920cbc197183209c4669419784ca099c614416b99ae09946b9405982d6100402c8c2d00b209c46b94059801201040b5819700b2093c00682150192154c2a281d703aa40bc1108c43187e30a41398c3b23c20864609845718620aec111c4251465088625d84bf008e316a107cda70e1e36ba0eac197049e09c413a81d503ae00dc064831f1ac635e4107814923c2086463e82211aed07560ea8d84844302ac02d8b1d072e3e8a0eac5450192154c25c8d790432115c6bb8d7d03aa1c3c2128bd48433154c25c85450bde3e741f48454832f085425e84bb0c8e17a42e2416b8c0605ac13882751af105ae301816b187609cc614416b8012010402384bb097e0854032802b017e180c0b58c8b04e631f20b5c60300b200340cb8dab02d6363a0cbc059001a09cc6c08d7302d70aec0eb8a3880b301643018cb704e632aa02cc2f30012010402c8401182e09c46554059849e085425e84bb0972034464b826904ce32dc60b91e10c0646946338cb30156045c2ed82230f221d5406980f100a7191c827400d80a600346554053801a35cc02c81d700a60024020821501921fd41578087001a03441b0816b032e0884179838104321f92110c2510441065e1798197198e086c3c787e7070105ae304816b0659065e12791c30479016602c81d7032e08e40298009008203241578215010e0cb40b58609047b331c1348d088473014c068800d05e631f458e875104333e2c8e08cd2832f003402980d10012010410a821904a20bcc10d878b0f62065c63e4219819231ac58e87510f320864670822b84ba0c1a10cc087055d065e08b82b7059d01660068d7280a7002402082150c9a014c0068d79195612f425d8d7303ae089411785c50c1233dc12e8a2280a712f425d85fd0bc61712006c00d001201043268215097a12ec029860900b1014e00680090082193410a84bd0976014c02cc22f0b89014e00680090082085417984bb097e17f4115823906c2014c67e8c9b0432075c01b87e90fce1d543da8b1d18de02fc116802b00c20b540908c1c80a708e42fe85f1001a08ac0048041042a0bcc25d84bf054208941168297005601640cb806104ae014c65b8cbb182e1724090802f05aa1ecc14687990e8e185c11e83530101014e27884ff038203242a984b90a8a075c6c78d93185a1d040908053126e362409e84550bdd095e27884ff038213f44d6836d068e285c1988ca7034e309a0cbc3610556065c07681d70fca1e6411e832f06da095a11cc5fd04560034004804109fa13fc3fa822504720aac0cb81d7142a0adc645814b063e0d1c12b41979906065c6c742ab98ce065c65b4257942e285419882b718f508e61158cfd193631bc01b81d7163a3f6c16d422b84b209cc684400d801a0c94004836d0081086667e8c9b01db075c1c0400d8012010410a864d065a003406482af02d6182412b82830be2034417984bf0fea318c197821901da1e243c88fcb0eaa08ac7098b1d19fa075c64d422b8fa2322a10cccd7192e31ac66381d7056e2852105c01b0cfd065e08b8c5681e332ec2128cb2801b12f425d910a8013032414582a7001203c4304800d042e0a2c06484bd097608aa078c0c901e2003410b8009051613f42788d69063e089415680870dce065c11c82730432288c0eb820a8473363c68481d704b2288a10cc27307e1065e27884fd0dce330c64d8cb704ba0fc20a5c4f109fa1b9c1398a250db20c4a078c00d00120a2c0788cab042e03246b98cd303ae12f425d8225045e0ab432080870b8a288c6bc860904ba33da078c2191ad1035e06486550555034601c8037192d01461398cd2801b002402880ad0516032425e84bb194e359c06b8d6b024a03443aa87b7001a1904153822f0422171404386091ada33d4158825d059d035e0288ca70012359c0eb8037015a0a2c06480d701a21d44156828b01e235b40438211054d03c67c582f301e23d2c66840f18c8212f425d82110bd208942e2860919ea0ac412e8a1481af))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16568a1855c8b1f07347ba90c2833316ac0cc44a1a04215cc29084b90b0a3dfc04f84a11b220fac4b18185228637922abc6c1241515568e58b0c8aa73d3c88444ff8b6e3f5225dcb1509762c4a27ec3f1162513ee3938ac689cf32744e944b5961212d458944c38ab21c7c23f44bf8aee149480a44bb8e4a2c42241c39107e32a0c58491cb001e2b9c51183f109062c2425ac7271629120e510868f21861dfc3ec84598de207141be836b051615c4861877f0ee621bc8a0871301920ffe32a82ac87e30df41ff83f106fa1bc40e28571031e430c10d8b8b0efe056c3b987d90c3a21bc8a0836901920b5c22c89c91b960ca44e7868f15521c4c32884810caa108c1d08453139911661be87311606372c56743ff86fa1bc40c78b092186086c5c587270efe120c0ad89d70fb21cc41b48b0705ae1aac19443f193a2205c3988acd1b962c021efc2eb1d521a2c82c43db8a5630921dcc17f11420c9a1d9c4fd0c92407a1c1c8bd0dc50e062e9803b07490d8e2f08f6f0a1618b429283b8860f149428542e18aee41e20fbc06903ed052e29683fa81e3046c1598635016103be1be80ee81af1ab480b40498e5627f200cc38f0092239c0a58049208e0b8400c80f101ae0df42b88307113a0e447dc8898860f085c0af8307115e23bc1c8820511820cac445430782be23640ba8391117d035e03a88a88093035c1c8804902960b8407886ed071e270c172c21b001d035e1c782e10092057c0788019001e0b6411c4075969e003a024c391151e0b840a585490dda1bd400c80f1071e0c1c38e837d039615c437b800f13c623a486188730efe01243ec807505ca0dac34785c50516035c39c8220860f0df40e58a8f0ae22db4183836313c605ec0ad887286cf0d3c00743638d2a278c4388b6483c31dc4273920e81af0df40e58571014e1dfc3b9886f03c2035c389435b80224292085c0f302150d5e0af83550eed0c3e18782bc8657072c6ef8c94863b3ee4699414b80320b840788203072215c40ff838f0e3e052c5b388e7151e23a44bf800f21861cac7c18b6d105221a4876414b8df21bd4175837d0dee003c7dc82d902962a2a189c72b16d90c1e3958b66844334ec11041858026375a078c2e100321be4183831d176203c41c88a9e81e31be4483890906fe1bd437b85550a9216243958bb5102e27bc5108bef0a62223c0788625117a03e4318914f0d6a2cb41c78ae7030a170c007823506920c4a18ec6f9060e0b8400c839104062a7c40b89ee85cb14941724313970a2e2a183c6f916a90b9617186a70dc103c637a86f901e20baa028c34b00a10b8637c8a57071e00645228391141e3ee400741f1814e295a04bc1f1204d0066537839100322dbc17086f50dee1be4376838f04060bac1728b8f176624a44938bef0a6222f404b414b9e1e3bbc15a82bb02950b861708ab285c717842ef901485c300645b7838f00ae1be4376821b176d083e1bc9146803300641c8830716de14642b2815f0df20e3c107861510e60d2c8ad420f95422d3c54c401987222dbc183815f0df200645d98aaf02ea0e3c5c7401987222dbc183815f0df20e3c102801906f22a845bf898f0696062417140198e3e0e3c1c88b6f060e057c37c820f003239f41a582e116fd083e1c7815f0df20c4c28f83570dee1be430a8f1b1de6083c546431382be2eec55b8175172d0c1e5b7830707222712183c6f913e61bb41c7821b13d50b965d98aaf18020b945c742f1a1de2eda172c37918a50b8e7658615174e14747aa8b9e85c3057c559838f02ea003a16fc0e510310b761ab9178857b159442a42ab80be17d415b845883e3177c37440198d821bd437b85550a9216240bf90470a4a00646dc86a70b8a1ba48a781f111a1098e2f6901c847341bc117c77906d105ee2908eec803300a400c839b02f62baa110cfbf0bda398210dc7851e8d083e15a82bb1dbe465472641d5857a0b0476b414d9d7e0b0c780414b9c92465476e40f18dea1bdc2aa8589032a14c483e8869117a453c0a640ed9bd2098c77e40d18a62409a028c2d91e09003637881cb0fba0daa004c0f101920abc179805101e203440a5821b0f161ec40048041001a0b5416d81130242319c44b8c16801b0bcc02880f101a2052c10d878b0f621e3c3f38009008200341b082db01da320c16a81130242225c616400d85e60024020805101e203440a5821b0f161ec47bb82db01e2034417980510296086c3c587b1001a00240208c91059a075411c414b81e20034674814b192e03440288009008203241578cd703ae0884635822f041e331c07d8257870e3dda11ec3eb211908be1928e030505088e15d82ce8443045c111414b81e2052c06482ae829703c40068c970012010466b81d70295083e67482b91429052e67480530c06331c15c8a3881e308940a580f100a2003400480410542083c1108cb703ae288a110c00d00a203c40a5800900820a841078a2303ae32fc65d82210be617240cb909b0c2d088625c8cbf197632cc2f985ef1f3a105c1e6909c841f12e46c98d971b1e18e42f985c90c2e210441381970cb20e0c6c4414b80a20894117800900820a8436880f1097a12e4357814b196e330c36c8caa82971b4425c84bd0d5e08840eb8a1f144e1a4c107814b1b0908e615c82bb18dd088e15d8b1d1fb60b3a110cd8f1ae6) (ReplayFast.packedGroup 6 0xcc456878f0ece02e444e85db1146393470190831c92044c17b81691e7238da0b4c1a702d122ee09b82a8916702e40358fe30e6522be7288e591cae176c3f148a99d7e3a3476a8ed71c7a121c3c6822280b33bfc7808f030c72016209bc137017207cc7e048a79d263aac7598ea11c72046c01a822300b61ecc3a38081034e397c025814301cd228e08d88a2913b00cc7918ef91ca2175444e48a38bb622860199082913b046c841413b80c204ea44cc3f510bd225e304864d15fe09341c98678912b09442ea87e3057221244268fcb1f162b84000857e847f019413e823e91231fcc4f4488b87d23e7a11fc043028208fa2d8c41f0b6121b601a8ea30f851e7e165879f0f9d088e08d822290d700ec21283811f26036209dc13b0141217e2fe827f20d9214622e8a62909f0e2c3ca407b928e296c03d89b6907711cc7b6483784160a4207ec837128a03f44a0483781e603d451a481d8c8e188c40ccffb0539055e0ab855c8d371b048e9869a863b0c74522480f839a3672406c2a915fe2026311885e8dff193c37f4801808632b2376c4ed0dd91fe66ef82e68fd70b2458447ab89721eaa3f4c15b02c2432c02b47e786aa0d2c56c41058cd62d8206ec40b0936041406e47e59bd23bec1ea8ef88fc337a408a8e448fbb1acc781463f8c7e01742fd82bf0cdf08ec3cf866e8fa32ca444a45618a4215cc8b780e7030a2002233c56108cd1f3e2fd91ee88fb178423e40978d8a025a1c0c42507010c7e18f8cc480ef15ac03b47c3806a2242265c04f09951f0605f8eba8a870adc2a147bf86fe3bd23dec48b18711ede2b98521055e0aa405c83ac8f573cfc1d646ad88ba0b0c33843af8d5a0eba171c2e30c591e9e0bc84e281bb03740a340cd8cd603323cdc85521d11e161ce839f0d5d1de66548dea8483067c12083468ecb1aac3b244099baa10223bbc6e50dc61b0c318476589f21d923b8c4b91b991da67b5809c8ecb1aac3fd817710123fdc8cf86e28ec712e44408577080642223aac4b91fce3f1211cc23916cd1d3623c808a84730b640af82388e83103480f473d8cc22caa35bc6b7064d1cee2f4918a892310947674131892201f4098473798da3be238ec29905591c4e2878bc48e2308d46a28d171d791c3e0b3816113c51c160d5812309811ade7a083248933126435b46ed8a161e848f443f98d7a16041fc46638cc6257a117c22f22811b867ae86648d17391480c8eda829b053472243cb803a06441e545938be6164a308d01d21a113ae1f88b0c894b0fc4542442d894a3f4207bc40701fa203427590a2819b03dc06643ff854e0a6421640e384a23ab202bca6500ae0ffc0714547844a341c215d17f05510ffe10183fe80af038c0fc80570856266c5d78bd3019e2aac3088bf4885707fc071c0e314c9103e6ed829780221d8a071c68b071227ec34580e300ae2f4c376899b0dc22fd45558bc3085614a45f283c1093a36440c5854708f2103c6478c651a8e0a5c1568dad23511b8602b8bd30dda266c067849100f62aac59e80f30dc20b9a376c20501c51b863c1876102551a2e07181fd17ea038c02b8bd30d162ebc4fd8aab06fa029c3bf877318a208144cd469d8d821a6e845896a8d1707140e58a9a8c23463c59e418386aa060a071c0e307ff1a2c5f843bf8d7a3ed2071ca65175e27ec5f883bf0722038a1dfcbf1077e038c370805717a61bb45558f83105240142478bc317ea003c29683fe8a7720bc88d885c877f1a745f84057877e080c02b43bf877e015c7aa8bc28a731b8c35f86b4877f0efc29c805707b60e2c34d8bf4877f015c0fe8aab00ae15d429d9087090214ac102899b17ca0efc4fd453b80ae07f455589fb00ae14e4102899b0a760e2c34d453b8c222f9a1dfc1890a3a160c1df853a8df303d41df848b101918460b88bf88a73015c102899b03fa18445fa8f550d360f6c5558baf13f62f0c5fb8be50312147405385390e320734890469b97e61c945fb461180ae07f434d8bf3155627ec2ba908709020f6c7aa820513362f0c360852b0dd2184461c8be48d37015c102899b03fa3d544fd8baf17860e3c00786ed1ea2455a1ffd0c30efe1dcc8a080c910de0df4378858f051615c482a868f07fe1c4a02bc41700ae2fc22d0c15f0ad9015e02b8a6488b315242ac845080af168434d869d01c60e3c1c88aab0dda1dfc3ec8a210d1e2fd422c80568ddb003c8618aaa8dcf063462445a18b421b861c780e28b431a6c5e9800f01c627ec5a78b6517ea16841c8858d040d16861be86f1031a159407281fb1556430c2c785a117161dfc14582d702b621bc3eb46d98722081a1d3c09b074d1abe23f808a8d170e2c071c68b17ed037606e80e28d3f10fc157469d97ea1cac5f9469b8d162fdc1c58bae8d171c9c5fa465d8de247b20b8c48b02e119568928c3c8c6b3d1488d82dc8c330abc1538fe719d5184e06288a48bf30d0c1a28b928bef013489d45f19dd20aec72045cd806a17322f3c2cb1d7117861ce839f08ee022a184c145050d0bfe0c4812d241e203a013c51f1fe5005e00b802702fa326217cc48f0d010bd617c82f51ce50be617f82f585ea0c2417c8eee85eb39d417a8e708bb30adc75c417582be05d22e5c531203e1b922e0c565228d169e3208f8e8b4b026c31582888b471bcc2d0c1cd22ce029a2cdc0132079)) (q (ReplayFast.packedGroup 6 0xa7c07380b5032304dc51c416f9bc637f40588dc4826f17c415a82b31cb1013e7728dfb1e5a03c472a40018002013c749813702de3afc1298ef2826f04dc09f82ae82df04dc032816f055e010c0278d4b1a9e000412782a90172085404e80a10a5e14dc045802b03221e842a6416f826e0abc09f82af041204da0a0cefd04da3bca09bc04f1d2600046f4826b1de5013e00082af009e039401e405b84b23a82027c00105520abc05c804f02823ac402d8e8d03de3abc8cf8eab026e05b4756405b809e0504000805b1d5e09cc750414180020aa415780b904d209440a08ed31daa467c76781371da205b620f8a5e8283000413282691e2e016e000824f0e2d016602c8dd304ea3aba02cc26904ce37ea027c001009e374c1388ea0809f000413382651be500f64a38033859228e2002ce2704ce09446ee400180023bfc7808e930baa18e40198de9055e001477d803d082e039432c884d1f16087c77c84370892088c1578d4b1a9e0aa405c816c807b3bfc78086391d260abc5e88e450d5a3afc01e8efd233e09f477c841f15e500f677f8f010baa17cc02d8ef9007a21042df8c5d1e060f342f5403d9dfe17543c588270afe016401e81d11ce900161578033000237a40218eff1e0218e474982a90172050407385d5082e10fc32c8adb1df1000615782a90066013c002823f01ca251c0008ead023e1f0471c4001809e001415780e5128e0aa4019823f00023cac08f87c11cb100060278005055e03944a38a23055200cc11f841702de42dc53183d30baa1f8c424884d1f963e2c2bf800107460b3c71e811f1da10b3e13e82ce87a73ca408f8e56859f17543f1884d051a0b3c08f848b18ba3952167ce531e4e1abc78a416d914a05b211fc4170172374c6fc8dfd1bfe22546ee80e5128e047c0fa8dc4800b00cc15782a9000a374c09f9160800b0014157821d827e0abc104c0430855001602780331bf237f46ff80051b8a0aec08f845d059e1ecc3d78f8b0eb215fc00080030201001615781350066013c6fc8dfd1bfe00146ee82af055222cc6fd805b230637da0b4c97509262cfa02dc3d30b6100162ea8639041217ec15c88951ed2107c2bf821d1bee0004002803d15c237243cb81d1104e207c70086910cad013e01982af009e105c21f81691e663acc6ff8f250baa087c3c98853104a3c1c0b78e5900b63cbc30b86db1e3505be3e082a882d30abc0278443086610fc20b8033055202e4072816919b2335c7588dd31d5618e42e9865910a61ee4452816d1c720aec166416d82de351a0b4c04f055e10fc20b8033055205b43e081690852395c2438ed482d308fc0b48e571e5a3c6415d85cf0bb505a62ea8169109a3e2c10f8e511e423c4c357c2bb0bb510a60b48849109a3f2c7c5821f0afe3b3c00083a385722b820b6cdfd1bee2b6c0b4404f80660aa415780b9009e37fc09bc0430282039a02dc4cb047e3c9476b821f056e3da2027c2af028600cc15482af0172039c016804b0086013c6e98dfd1b9237dc45685d50f1e1e4c3c5876710a620943d8816900b637747018def060605240b683a318ba37ec09b84288bbf0ae415d8e3c8bb717cc37544879e46317c7d8821e8853132c11f8df71b8a087c15d8f6880b70ae4166403380b600cc21442239c8a42dc42840338066016c15782231e56049c072894684470abc02d8033082e03944a381271d5a088c79440338066016c214cf01082e3a4c77f82238c72088a1dac39d0d5d088e2ea91b3090d00ce02d82af088610cc21f8417055202e407280331e663acc2ea84870f26214c32c86371b2e3664452829c83eb07cc784403385520abc05c803319b2335c7588eab0c72174c32c884910a63f2c3dc82cb04463a340fa8e3880670aa415780b9006622b43c487930f163f2c42987b10596088c45781691b26365476a81f59e1222940b7c1f5101905a62ea87e280b7016c03982891445016e157816f00b6017415781691df63a4c77f8f01090e3b1c3c887070fee1d2478187c31df210a40e883cd1cea00c4779416980ba05a47998f2b1d66049c01984870f221fdc3a487c3010a3c941e6842882d30b2c15c87971f961e2c3d782cf024e3ab42438f2880b70abc0b782a902d23a4c77f8ebf00663c0477d80b9090e3b1c3c787910e0e1f543fb87491e061f0c2ef8ef9009e10a459081d1079a408473a83b51c8a016c08e8084876b1ccc19786cd1de645cc186835c82d30abc0b785db115205a479983b51d6505a6157816f055222740b483b508523ca472b8f5b10a1227671c82bb14711e7e093811b1ca50ed615782a9006605a42ea848708521e441e68749076a394c09390828bb70abc0b785db1e663cac75985d5024e22822edc2af02de288c03982a901720a0403587330d9a29c444e85db0f3e3ca244ecead0f3f049c09a89468bb700cc2ea8ec70e4e29a484181fd0226041a0b7c5db02dd1e3631c879e8bb7132c15485db1d263c0401988ad0f123f2c62f81371c89176e2ed88bb113a396475982b715ea00cc3c688ac913b0b2c3cb8fcb0f161ebc24382231c71176e7998eb1059600cc7d888ac85ef0b2c15c8fb682df22ec45484cb055202e445384cb017200cc456878f0f221e4c3b3874910a605a477c8e451dfe3c0477985db00b618e40a1865901ce012c73a830d034e00c41d1816e82d3) (ReplayFast.packedGroup 6 0x154c38d478d8bfa09ec3ca878d05591e3e154878f0f3f17f43ca47978036004c05142e19f3e0b847ce46138d4636e2062c0c50c2620623c8c38d20fa081a3c7c2a90c9a2bfc1c381708f1b013414f80e7016a164a019c78d144610ac0198205128d1e363a1842b0ed207f41c5831d94de295c507822506391e2e14f81350b25002e24c800a878b0a7c09f813507f6164c1e282488ed31d0c3b3c0010dd71bac154474394da29bc3928a708e733adc143426984d2094412e8eae84d33a341348ed28e6b011c10887350dc6401c6604735808e084489d885f07ee401c82a46eb8c9a0e2c57f466d9c7a094471c44af847e12bc0c845f3896a20f416483ec8bb3178c3a1458b8e721b8a0b9c58b02e5100630484008b27164c72082b11c79164e15985d8895337141598de28933049c0908e2a86eb38e472483031c6d06463cf8df9023e37120b8c2830c12462a07cc21f201e3c8a07ac801051100060c880f906ea12645318f55000205c4295842d128e080c0fe807b141e37a407a8047215239120b8c49914c63d5452d8a6d040605c44db437581f200042158a6914de22e4108872714e20e4486886c1071e0e2c50785490ab20064434800f14ae063c0e68dc71f3a29948aa844e85b31a1c1ba86fe81f3064477f800105b229bc07c87071e060c8e1918d3b1cea288c2958d4b1a9e3bcc1018205136e164c1a78355034e3bf40078a451bd21b741168768864714ac1128ef3148a080c10289b70696003c0c386c500f61ba413f8de881f33c0453488b914de1c1c3938f0314e228e41c885ed21a20e3c1c586f70dea12a400783f1064608d407c8ebe8b2709dc1308de91d7e140e023850286473bf486885590d823c041088ef310d21ba4191827709ea469c6f444a98dea1bdc38a86d10c72084412788bd1dfa17242f98617107e2084336845b06473bf437a86c10da2084443483231f3e12a473a8ef91df600fc20f859285b3064477f800114da29bc38387251e0629c418f838f07163bbc0078a5705b229141128ef306a2288a337cbdb17ae1cac5ee43479be20d1a32bc42508463be44458efa8bf70b0c72245db8bf619ba0c8c1910bb6195c7aa83db0406081429581fd14b6298c4db8947141e03d428e81890f7a39748624657800206442ed8a690cae288c53788b904221c9c51c8a710592434436089470a92156400c88691b8e03947ce84568caf00042ed8a690cae22e410885e30c421baa2edc19114da465c5348f550406296c4db849914c605c610281fd128e05c45074499893213d461240d987e2289a06ace9d03e604da001c7b10e9e035400180d8876b0c441da449197ea2fc43938bf687db26944d1872713390e8e4bb89790e5625ca0c8c00103220e8c24883ed0bb6251c5118a5f008e07fc10289b714d2465c53686e319821aac53785ef0e4e3044538834f1a65176e2488033144512460c883ed055a1f0400083ed04f2124222ecfb917610fb61d1845d07460644156800107da0a1c2ed820514d2195e37185ed14de1c9c5388487844a121a2edc9470afe07d605f81f487db176c536820507d9021601780848be338c415c8e1a8bb70e8c0c882ad128e29b42bf8a6f017e1c9453883911e120a1a191c6e90dc614942f683230d69173e30791068747064415683a30f822e24248c6cd1471027603181b901390e8e00085e303220ab410883a30226173c45c8a5f0922176c2f78fbf0d56372c0fd87348bb7288c2f882710bb5124600081910bc6173c52f8a230c6618bc53683cd0c06124434883ec8923195c12d8e1b09223b5239acdb91d2e407c14c83948e6740bc12484ab002200741c3913b03a60a74063864f0aba00260048c588be338946f98f1b1e323044789802f01b2174c3ab8853032d173e1d181130322173c1e6862b14be1ccc7128f190be2108c87c45cf800209ec1d181130bc606441088f9f0b9e08143998621117229a4375c6110dd629c2399c1ff040a29a44db8a6d0e520d4c6998a708d9b177c76b82b71cb1173e6f98e251e363044764802f05963a9c06c442b94da0fb68cb8a68874710ac2e7800103220ab41d185ef1f7e0fb410c8691018e1b346e5871794e229a4375c72714dd1b3682886af0afe251a357c0bf03ed0e8e21583cd0b9e064432b83a30be209c449f45eb8b7e36dc6fe8dff1bee377431c85d30f9e215c0cb442b80023e7c2e785e303220e8c31889650c0610aa1d1c57f23c20e8a215c42b04e217aa1d1c57f172a116c2df83a31b6e37f46ff8df71bba109415c8abc8d5b3b6476784c71cd11a462f783e92041195e6db8dfd1bfe37dc1c08639084a174c3f945f19c4a3c644358f128bd73b24608825b12b9176e6db8dfd084a37da005cdb7024a002a2e7c00104f606444a3857f172a116c51c85bf1bfe0ae46ee45bf824238c4717878d1c3515fe2bf8db7022e37122bfc11b02423832236c58708da22948ca448b96862cfc3958b44890f1b8c86886c10dea1cd20e8c6250327028405285310325064600081d1053e064222ec2091445064609a819084eb09d412d8ed287470e8c215cddd085309646f943a384b60b3e1388ec884db26748eb89a084cf1fb48b98957181108fe4d1899d0e562682111cde31bfe377415882cd0f661ebc3cc8f9b1bc108261048dfb04e23c5a104c27504e637ca0e8c001009a))) (q (q (ReplayFast.packedGroup 6 0x27474e8193040e3c74298876503761c1c3bb91a51cfa0f342628f128bdf3cf406385e3008e176469b8d731e320b3c78d8f15055a38943e083e11c99092e77f825b00b600042f782ad1c3e183c3e08e450c5e051477d83e11e021e84125462f9a963cf40638047013a18bc0c987ce8c5f268c067811917ba04ec77d460f8bb234dc3e08f011df60f8472245ef9dfe352c12d805b1e7a031c2f18047053e0b3c09f86d11db618f46a580c705e602740c98f030e0e17442c88e4510ca20e474e87a5040e21843b281bb0d42469439b459183e622320c9c6dd0dbe064a167c6330c5e0fdc8a7813f0139097e2c88e92832741cc0c9425b84be0b3a076c0ed04ba096c6fd42cf9d7e0b3c6ee4429955e2e3c0ac89fe8267044c14f81331dbe164c72685010161097e12f825b0851097e6f4825f1de5166e02d8ebf1d1a0994764405b8b22016c749459184a60944779454b800a2004749408580ba021227dc6c117de0e4a09dc04711320fd425880a1027632e2160c7170582033c1f644a7894e2584067826c89e711fc25844a797b62f5c3948bde88ab14942968f9c86cb15241b2442da2321c8c311854908a907462a590dc80671b042c487850066434414788dd03a1092e283824b04a9109e56084fb1589107e0378a86872f12c465c84b2864718241c2832304910e4e374852d01490c8e00d83930cfd0c1e82a86e30a5a178c43142c197ae2f743938bde809328040248a02850b1c9c4fe4263a1b22d9a130c38f070905a60b48b3484ab17f433e86790a0e192c849886282e705cc7f64247881646d20b6cde302da37fa100c2110401091675082551d9100c60188ed0841b1b6c21341499c62386c15f8e1c807f00fc79481491c5d080636090d10dc607b43078262803f212c1228247053244642d5801e83ab356412685590c161c8a0b6c2bf1bb9058e25c830682931084791403f9cfe108c20f8e28806700cc76b8eb9058238f2019c03303aa0afc72c40339dd20b0c72040319e560b0c729400184c200cc0008667006200fc2958fd1085a30942408a63128e3d5410181fd00f61d74507403f84c200c47aa80331dfe000441285fd0d9d00c6142826100663bfc53787071e060c8c019882500663bfc1308285082600042f18031029200fc0b6816310c505b634884a702da3be20b1c225028608040b14149850a00cc77f8e1f0cae297a01fc5e30bfa352c6a7804d053e039c76d801b004a02a405a80bb041a18f472284f3203a3cfc2b985ef1df20e5c2c8859b0c56307c29e8d3b1dde39d4124803f02923afc02f91e7107116462f78ef90bc63d64515881910c513ce02680e7016a0a7c05d80b70bfa352c6a784f30dfa15cc2f78ef90b2205b60b68efa8b3712b44cb8efa89e7178c7ac886304f6219451c4031850a178c00085fd006609843a1862d0bb20f34348824f04f609fc11382251bda3bcc75f8de9003213cc102803089e717f47b682ac806301746a58d4f053e039c76d80b51e7e39142b98f870b361d14018428584c200cc77f800105520abc74985d5050a1b5c77e87690da214ac7e88c25087e41ec77c8ebf03de17d4279821e8daf3d5432685fd0d9e14ac612867a8d9f3d24781870714e61b5c7794163a042058c53242858ece0abc15480b904c200043cf8285040a039a142c2af0022010c44b82850d9d1e7e000879f0551214632685fd0cf510065138851147509ae13582531bd2153475f42618066100477e8717085600041c58553109a098451144018e2e00cc51c840114460e3c2559063001d100651c842b0e2e1b040198d4b1a9e0004315840104f60e4442b82ad10ca02d409a860703ee081c298850a90af000438b84010e3e0e3c215838b006609fc6f4827b1d7e3bcc31585fd0d82352c6a784130c9a3db414f867f0c461fd470f80130046009406182251c8a0ba445e855d022a3bbc80d86130af20cc486d84530936250a200c0010dd61c5a0b1ca45136e05fc0b18e7484c33bcc13082771d7e10046f44851846a2942426cefd0d821b441278a291de61b8c3748391071e14940078f9d0a7a3be477783311d7e09e40f18de91c8a0f642e68b3301e62a8a018c0311ce9209677e8a6d0db63bca410cef306623afa40fcf7d1e05206613d8864900309546f447e18fc2387a3fbcefd0fdb098477947e39de63afc3eac3311ddd1f3e3838f02823b04747224303860639d23dec09b040d1e2e6f182b11bb917de0df81b90a15104e108821505510f163268f6d08260a7218ec7f5053e15fa019c3c514de1ef418e80330bee081453445f78716295c3788bef136e1b042b185f7055a03941c88a5f141e216c247920b14b517de52b828b0722283c0e68f84878b00042fe87bd063a00cc1c585530bc61e2c3d08863055a14b42fb80e5147241543558ccd02860f123c5c0010f7a00cc1c58553042217f43608589063a09ec13f8391071e07fc51c878b055a19347b687f5053a051c112801b0046009423782e9034222f480d84bd0dbe142a3dec31d0f1b081438b431d863a1e3451c47a18bc6218c2fe8211071619347b6829d002600946cf913a8aa70aa43268afe863b154c1c5800107220c7437545539472154c3c6c9470592288a2a9ca39000219f4019871707b614ac333878f040607f43c686e914de251c53889b7141e1ae436286ef141a) (ReplayFast.packedGroup 6 0x17d436d85c917f6185c2b28841104e197c32c863b04ce00341c58bb481bf093c77f8ef31dfa391406f86db0b92017c1678f0081d7000411f80eb0556045c0678e551c9a1b6c5ed40eb9de63bf470f86db019e2f6a06fc2ad049e3bfc7798efd1c8a17d436d85c900be185c41f8fcb21020cbc1988eef22260db40118d0705d1036e01a83e081773a744a6403580560abc156800100b609fc01a823f01062e5435781f308b6081c64780bb001609cc24b85eb1ef6086421d85b508d902ee2c382af0bc609fc6a58de91c3e048c77d84971a0e355c29381bd00ae43ac8ef8c70810715fc3f04035855e08fc01a8b9503e6116c041800b1116458c2f54083855e08fc77f8de91c3e195c253812317b62f5c552838f0a2e293c00740358afe3bfc6f48e1f1c8a195c08a89948057016c041813f005609fc01a808d816a1ce201ac05b010600ac13f829f049e036a015c0830086016c01a813f055202e414180bb082e18ac31087c10826093c06f839b0996469421b84490972149407580f91d3a0b344ba82070f661ec41e9808d03761e64413802b21963c1c36e8e7b1c2611ec64383ca81d712e41548d4f1c8a3bec45280eb0586154c78040eb8c56065a06fc08300b600d409f82a9050602ec20b86210f821b44000824f01be03e474e82cd01d6081c3d981bb1f1607947418057115a059c72f40f98d9a1bac3c740eb9d3a0b3410387b303463e2c3e980f906be3a8206fc24f1dfe3a4c7228ef90baa087c3c487931f96214c62f86591e0218dc3758678810703ac07280828113046c6f4408381d6105c01a805b050e18ac140804d0826093c14f80df044a0e0404481f3040e0bbc04184cb23be087411582b11a4607dc6938ee300da058c09386c107d908ae02e8975059a049c3d987b11e521e644138f07047508760f98d4f1de6348c0fb830500da058c36286bf001e0bb43ea419792ea2ccc24a8b3e8107105c315824f032e12c404184730bdd065e0f982070a62105c315824f0762181c6918a8110660c140b990e10dba12fc86a408984ba022477f8edb0be23912044c05d059a1ecc3d88799104e08ec2cf8f07011103ae02d80350502013414390ab053e1b44000824f01d6044c0ff8143026a0974112822b05a21ecc3d787b50f323e6c411816f00ba08dc41e871507161cbc59189db169e2cb208dc05d0bf503ae02d80350502013414390ab053e18ac12780e7096602d4115825d032225d201ac05b049e00d4075811b075204fc14f80df0e72036a08dc03500b609fc15487c104ce122c1c585530d9a092a075c03500b6093c05d859b00b600d414180bb84fe087201ac035063a04d414f816881133b9c1328e56806b016c143805b049e0c74026829f0176132c01a84170702020c17b85d904ce08fc0cb848a81073bfc76d80eb0be2020c722403581ce12cc05480b5079a097474e820703460e0402e8035059a1ecc3d787990e8e3e6c11d80890b3e046c1498e40806b017476d8ef91c8a00d47c383dc817702ec02d831d009a093c112838107c617f423e823f024e165c245447d882e16c41d586950fb90f8e1f182f71e56049c11f43e39db63c0431f871504cd0ec602e85b101aa0bdc1038f331e4a3cac0d180350f860f541d8416984ba122a05dc05b063a01340008413049e0a7c0738023016a02ec12e8e9d08fa17f47bd860f07c611e425781691df5183e1158191047d11f623e8b3912ea2cd43698a8a87570eac7c045fb9dfe3bec77c87e510d917c631e8f87163e212478345ef85ee17667998f251dd2174c158863d059a3f2432c40eb9dfe3be476d8f010ba618f415f80eb116219622d8ceff1df63be476d85d30f8618f43f942f98a2a0be2061c55d114a030c33f459b853e2f4406d459785623b8a165c5f10ea636dc1658e30855738b47178e0d2322172415544c58476165c2cf8fd284573bfc6f48e451db63bec77c8f870fde1f0a106ceff1d2637a477d8ef907aa16c206dc25d041a0b343d987af0f323e6c1158f871cae395406d85f5000e08ea115cee504563902241ceff1db63bf477c85c90c7a22421f0c28700b50ea6141805a870337a46fe8de305620b343d987af0f621e647cd882702de036c05a800701ce08ec20b8f06823b047477d43039dde0c0c749431d8502016a0e3c3d9038e27a2167c2c3075109ce2fe883a84cb046c8e3425d8b2621920a6c6cd0299092e2fd8f00841b3bfc75f8efd1de6391476d85c9041907666a78d4b0bed065e1c8838b20720c742c9405b80b6064e25a8b1307160e3c2414133834e21ca02dc05b1d7e04cc0b2ced304e63b22099c25b0b3604cc02d8ebf1daa00040c982ad1c361f0471e80ab022e059476c870717fa268c2b281ff03f605145018ab31da221cc21187e917b9059679e8d3b0d5639a48d2805702ca3b3c2e9842501a61d443ab8f9110a60e040cb83cd10be3b5a0c9c0471d7e340467e829f027e3ae404e8591032638f476c80b10e0e17440ec413380b63b5412d863307de3b3c2e983cd1a0233f475f8ec904ca3a3402385e30bb20b3c76b8e1b032e1eec1c0405b80b61fdc080c25d04b23c5a02dc25b00b6092c12c85ef1e3204cc1568e250f82393402f82b70156045c16887af0eb2040422d8975028a3c541f088511e3504ce6b986d11e7a031c17985e3008e0a7c0998edf0562)) (q (ReplayFast.packedGroup 6 0x84c34786dd0dbe015489f80ff1bb60e341c38207234641ac2dd86b5009640fa07fc07100de0e5c28581911a9d01566e3832500ae056c2b581db0eea204c35b8cf30e2500d6301860b0e7e28a407a401f83220832006c007003e0e141c78007003e18241248297006a10fc20b80550a9a470c00685f3017d007e00f829f000e03c407f810f071e0e4436084ab237a081a087c5f30d1620f207fc0ff071e12ac22f810781d2474207fc887163609b4164868a81e301ac0f98d2281d3082477e8ef304ee37a200fc007055203a400f800701e2064c3c880f988be016200fc38f003d03c64438b1b04da0b24075c1411d2503a60038603032612ac1c785f301d1016602c8e931bd209bc77e40e99d2609ac77940df98d216c2020cd931ae6320c6a5804104e203c206dc1c7095102fe2418de88163001c13d8603205e171c2558011003a0e1c1a2913b03a60a746e380c70c9e15e48cc87331ae902ae13d91e0811b1bb40b58d4a811337a47228ef31df23bf436d85cc80db12a46f44069832204746f4405f9bd212a46f4850102dd016e30185c700e2107a02ac60906461e5201fd1bb0dd100d6304824904c2091c33e402ba0fa1cfc126400d8a0e19f47ae8862800f016c127800d1daa3afc02a86d1000e3b4c1438283006a0ab470d87c11c7a00ac16d403585060a1c127803e800f015402d800d1daa3afc000824f0c56001c0648069009a09fc6ee805f01d202d409a81f301ce0a7c20b8eb90c7a01b40938ed1099612c476784730ba63b5c01a865880db26744a98565038a44f40f5405f849e017a034c05b001a001c02a862b1d921b4475f824f05523a3414080430f8204fc07c80db059a081c3d981a303761f4c1af830d1cd100ae2e4802a80ab003476a8ebf00b6093c02a82ad055e386c0038ed30b9201a476487c10db638f416d802b8f661ec414688270c36185c1e6802b1e0d01a6006805b00aa0a1c003ced51d7e386c1578cfb19fe0004127827f1bba3b2409082d50f661ec43a3874f104e001c824842500563b441f48ece800f00bc0698115000e072405785710e0202042a081a70ef6077a02ac00d1daa016c127805500d201b401fc13f053e023401f406d875201a602a800d1d7e016c13f82a901721f04133848b071619fc366405580b60a1c0068ddd1daa016c127828100aa04d402fc29f007d01560268ed51d7e0a7c75c803f0c7a02d40f980e7082e08fc0938ed109963b3c2e9865910a61ee416682b520723b5a01fcebf1d7238f412e8fc7016100d615a8fce8057105c2128f9f1d9d0036209800100b600ac157800d01d607fc0fd803504fe02640a286e30bda0154540803f08a607441cd84551f3a134c1d986e8807f341c01f405580560abc02d80eb006a09fc15687c101be1e1410086cd107900d602d80eb00560ab41438621006a046c02d841300560abc006811301d607ec1438035055a02fc09e80550c56189c31081ff000217843088d07044e00fc229821908aa0b848ef883d022215dc15c801d00da01a48ba8d990dba0d8a01fcf9f007e27dc5eb8aa50b822d7202ac62b0c4e18841278d4f1a9602241cd805521560b848ef836503a204442bb806d00d215743a08362806b03ac02d82870c56188400681fb03fe044c01582ad08260004127814700be00d4083405f8c4219345408f6d0f2a126c235846f09861b041c7838b0cfe006c0118025034222f40b184bd0af2030a01ac2cb0d9a0b4c01a87b30f5e017c2a180ab0f321d1c3ac8dff1e663c6c262889b01fe15c40994107828e120408982af055a35346a48eff1bd23bcc70f8e45020e3c047b6879509360e3c4458657001e3be45eb8aa5177e0ccc1eb8680820f02ac02e82c318be18e43ce86710bb61d243ad84610e32021444d80ff0a3a0694087915881d7003401582af055a016c12780eb04fe1f040a280df0556122c15b8e551cae393472985f50db617245208e9e81d7016c143802b055a03ac08385fd0237213c3fa410780b600ac006811303fe03ac09e8107055a093c16582d50f62209c08d8dfd05ee3cca08dcd070236105c08a826709161c1c21682b90d623cd208dc66f0916108c15c8f2a822b196c2cc865e820f093c77f8de91de6387c0448efb084619bc1b2826700921b2c0d383ab1cea341c0bf40eb80b600ac156800d028e041c07586cd091503ae77f8de91c8a03ac78041078bfa3dec24f8f6c81d7017412782c30c72211c2ed40359b8a0bdc72c400d80b6003401582af055a093c01a827f0f821e4437180df0556003c07581171c9a0cc46838e4906da3aa2075c05b00560ab40068035055e011c13f87c101be03ac06d820717de0fb206dce9d01b61b32075c05b0056003401a82af04fe155c1f640db83f20e24105809e806b016c006802b055e0ab42098001050e1884313803501d202fc5ca86af03e6116c2c38207191e0c4408383050a623fdc036815b01b603ac005883b0c2216fc41e82b91bfd03ae4ce8953081207aa06dc0bf1a963bcc0b986c5001e21643ea4035855a0a2c041803512ea268c1f682b7071e0e2c1c88e57001e26344a987010b1d00d604182ad05163bfc4d183ed0e020e3c1c58391001e26342c78952801b00ac156800d0f82036a006c03500560ab4145800100b6093c0758417047e037c15581171caa395c6428c811c9a) (ReplayFast.packedGroup 6 0x12fc0c0412784b612d208dc00b07d9041e0838085021f3afc76d8f011bd222ac70f40ed8d82121c01fc047007d03061128018810b03b40878ebe80e33be42108efa80bf021402f848b0272097202fc2670236000401985e90422049c02f8391091608fc12e81490e722e5418880c100e211c407186610cde033c215405f891608fc02f87eb0592472a093c267010a0e44446816882370214019800104fe0a9437d86331a6e0fbc13386cb08b24732042c085050e046a08ecebf1db63c046f480ed0c7d041e08781070169043e076810e810b00cc08e811304ce049c12d91d10266089400c86cb1ef60f34245814902da0b543d987990e8e04040428ed6826704d40b4411d823a049c245814902da048411f412780be122a08ec033054a000208dc25b23a1043e13a8ddc820f0b5411187b30f32040476b8ee91e5e0ac42824101a362179a078c0f102020592078cebf0fda3882005c00b1bd2387c0918efa81ab38c470d8e1d0c7e36da05ace1f0596386a038c47706020f1c883403380660a9c44482a70066000406a80b521a2190c37a8283008601c431088df11ba171205ac0d5054e00040788439088a122c12e80b507221382078c0d5054e122c12e80b507223f02071d0330b9d03561538033107a01c612e805f01aa2234140403381c60a9c01980f107160e3c1c8807107e22b12078c0e300660a9c038842681c70a9c01980011586097405a91d1096a43441c88559021a0f24070c4450d35037e1118de8808717948f14033854e001409f82a7000a013c021809d0af6000405c80df011203544468033021d037e37d863307ee453a05cccfd19ae094c6b9408984be3afa038c13504b9017e75f8edb057e3c0202dcefb01c63b42027c2691d7e07bc77e40058a96001475f40359dae3acc1298f1a803f10c4279401187ea37d2006c13501e1001e02d84aa8003007c0038011006a02fc13d838b071e20dc02f801f006a001c00880bf07160a7c1c7800f1c0600340ff827b049e044c0008049044a0064391804109ee182c126835b009e137c26e8f9f079a01c416a87b3051a2184044914b1e5a3c3478b87070ba231543418c3281133cc42348f1c80e33bfc40f8e20809f015c34a81611d0901063428ca0806b004400f800d0226000400382ad006a1b443608041049e09ec13c8bef0dd211542928135071e022402b804f00be0a448cc82250a6a1c3c57e84a90b9a38da02fc6e30bda121a020c011055a0034003813f071e12ac0748192806b007c15680110b1200340898007042600d4127827b04f207ec09a814307160e3c24580ff0c121c8438f82911846006c00e802100e2074c05c8229044a039402f91050082406c28585c50c9215e4267852301122bf4058908f009d02e612781130bda089489f86b30a16148c268805f01be02c457e83d9009d00d61568011001a00d400340b1978e2f243958bc4806b04fc1c784ab020d004600f800d0002001c1098267006a004413d86e30d1e17b40ff81fb0156015c35585250d46162c830824d072a008440340ab815602c45c88285140902c655a8727155902ae5598b911405004601a82670326007c0038011053e02ac0748065023902ae003800d03f607fc00f8603015612ac5c485e30c62051c1c384a30c4602c201ac267003e003400382ad006a09ec0f68135028620f407f86090cfa19e42088478806b0ab400684b5006a20f202ac0fb070a03fa01ac13f026a050c074825501fd007e15782a90172038401a838b0cfe007a01ac0e1055e0324154800d0002001c01a811b049e29ec09a813f03fe380c313862b107a044434782d90dba0154131913f13be049c025835b02fe25648a18ddb09aa0e1c311855d19b230bc6438d4f1146362a093c30305760dd208dc00701c20abc0c9811b00b20194021811da376418422f411b89560d141a1838709da023457f84f10b5a016a070c2af055200340038267017e29ec003800d055e0aa413380bf0b1202e4301827d028607ec701838b071e2bfc33f8ddb0b5a193c14780e101ca0074038862d0e46074c27b880d07f6319426991b905f6431c5b640db827e016200fc6c121a2446437b8afe801b001c00682ad055e007c05f827b04f207d41c88083040e2fbc11f40bf87160e3c425401f801a0abc1568007003e09e40fa808307d901364ce897f0a1a21fc87781c5131a0e244a9401f800e00341338193055e0fb400f8065171200ac281401f855e03a405580828023004402385c701d10036003800d049e007c30480bf01b60a7c026827b04f203c41c8872107160e3c103829117de0a5c112841709160bbc3a5852f0a4e3e7434a86b315fa3cc47008f1d062a071a06dc0bf0dd6007a05fc007003e1824006824f006a0aa413d82790cf219f4078864b04ce1b440f6879108f20a4414b8417087e20f457e80bf01b6013a01ac6090f29007e0648001000e00d41c5838f001e007c14f80f1072203fc59f8b2d151615940e5913d2185007e01a838f07160a3c2c4800d049e001c10982a915fe02e42d685b50b7a18441268391003a01ac032829703a608fc40684430892007a01ac007006a0a7c0788115907a03fe09b868a806b003400382a904ce380c1f68035022203fc3c8918a82230bec193826281ff0034313862b000e09f407887850552380c05c80c90002)))) (q (q (q (ReplayFast.packedGroup 6 0x3ee44bc4003800200a401b805d009a0e3c1c5824f082e044c0ff80e50a66000c1418281054e021c04881390c46030c33f8577088e008c054817d1c1e318c1748071001e0b548d5808080e301c470f4003800200dc026838f0d820a8411280030072162c12e80d8800700040148037009a089415080e50a6607fc089838f0d8228a41c5824f082e17f413f80d90006224c30986628007003c02b8f9d02fe018475487e301020b543c580030f6200bc387874f1cde02b406940d981ca14cc0ff88df0cc6184c29a40a184ba0a8c016408984ba00b41d1404d809a00a400080891856037c0714089811200a406f828280c331c435682b11dc239bc2638eea80bb00dc000802900c2017406c80a1072240e404280e3809e474206fc0010c8217a433240c38b121c7c06140d980ba0004014803700c20284141839120720216150816880bb017401b802900020e2c03080a107220e3c0a2808501b10176014800100c20284184400380ba000c16a40d987e21552050c6410bfa1bec6bf867b07ea11cc24f828105420a9412e80830745018601b8001005201845f780a101b2037c07185570961038e22284731eba0294042808312c9037e34d800081b3028401b8061000200a4026844117de0e2c36084810b12000437483910e3e04f40a284f1010a207412e8ac1138e29dc1de8a14809b000401486410099028601b806117de0a1c1c88145040d022e4cd897112de24e44bc831b12d9018600080290c8217742fe867b08e60184370900a80c3018401480010c8217f433d846f08d611cc01b86c10b1228a425984c3088a110404582a700a6030a045c037000200a41c58589042209fc0438083103a09744ba40618052000432085fd0cf617740504037811601841338037000200a4320804300720a1c3718c1b03fe07ec0a2868f006a407c374852501ab015c051c0ab0e2d028624d866480c3099c01b8001005219042d386790c0a0184143809585061ba48de80470a5a42a2030c0010052169c01b80a1050501360218664807f01344a34037800200a43208267012a00dc2d3812700c200fc3618678806f00a400085a7006d0256000809501430a8408d4095806e000401486410bba17f480686e10ced022e00085a70051022600080290bba46a201cc139050d00b601680d90071017e7f2805680bb386c1588e1c806b0e741cf874c805b00d47064029800200a4016838b1eee00a40008647005a0a8410a8785029a017414185dd20661c8c37a88bd091501760a6802900020a8402e804f158501760a6878500520004323802d07160a841478589042a177424590d10c4a1bd414e8ac30036004c00280a303fe037a02dc647042a40cc88c8f768073391408c8efa805b000401482a1005a0a0c0168037809e12d201ace1f023e38aa018c01b225900b60148001054200042ee80290c8e085402e82a3005a1f043c280e304ce18ac31088bd203e184c0188095012207ec02b871701561a3c1dc82fd065a098a018c0290f821e140008647042a099c80f8031086212c423f84f50dca401c344803701420fb401a8262806f06ec594403585ea045c1ba403180521f0405083ed107a1b3401881191c8900b602e805b028a016c000802900ba0a8c07184b500be099c32382150bba022c80f8417022600d406a81ff005a00e401b91a507de028c72f8dc706b5016e000802900ba0a8c07184b500be016c1fa84310962402c30087c108fd016e25a805b07da049404440e3800217746758028811716e404585370c61037e80f85c50c02187c2fb80a480e33a4c0388e451df200e410f87c51c31036609281171ca5035602d9075084200ec01ac7c1006a02242ef82d10f621d3c70c866c8143387c7188e1b00be150c70640819c3638941988e2280bf387c70d82511c2d01761408005096900ce019805d1df612646fc405d824604946f440339c3e12646db4029800200cc10885e900be00a402e90d10c860204076802100ce038a040d0d10ab2152436085e904fe3cf41528dcb234a25ac8c4813b08a1017601980010052011c02f821100ba046c0308081027207cc112858b01aa1afc05080d9110a198a06cc7bd0965028602f80290066011c02e800102360184040813901aa1afc112858b0422178433180a081ab46f405aca29013d028600080330bd2017402f8029023607cc09c81ed0cca191423b810c810300cc000805d00be0a9425a86e31a7603c438b405d80660004014804700be17a4108827f1e7a0a9408d84b500c20cdc09c80a10c3e0fd42f0805d0582198480385ca80bb387c70d82591c4900a6000803300521c54152805d023a021408380df0242035202ec05f005200cc8688391071e0e2c02e80c10d8200640ff8dc704b6015c06c83f1094a1cc44ea405d8052017c86886f50002190c2ac83910066084402e83b5117901760008033054a096c0878ac302da05240908964805300a40428287096900a60198127049e00a4089811b026a02d4112810f01be098c16a802f0f661e643a381011dae3ba478d82b100ba08dc1a580808237097441e40298002017c093862b00660a9408d84b30cc212c42c38441087a0894113824f0bd208441f68263010607cc23880df0e2e081c29880290382136c27c84910a7a059c17a81211c2100a62988f11036a142c80f86dd0052) (ReplayFast.packedGroup 6 0x15c01fca6f136e146c52240099a1e002201cc0cd2142079a016c02d140100ae0158ab0806f253c7048950806b409c74b868f1722015a019c70f19263a02016ca030e4a2812015cab50e4a2aca014c09f00c6019c7b840258a2605840d5401f87d636ca00dcd3f13ce0d344f5400d8a2605845c0906e80170a0412182e28013303c144828107d2180c7c04005831207142b58161202640b2001c6bb0675000600180050002002c00d8fdf01f601ac09c8c45001a182c30682a5008e140c6778ca5013a06fc0ec80c700120f0a00dc003000a002c03580fb0b8e0e3c07484b48017000c002801b0016000c002806b004a348c00f838d1aa5009600281350017007c005800500020a9c7bb80218716099a00fc0030002002c002806b04ce0e3c00f824d0c160304391401f8c82182433c838f03c5002e00180050016006e13c800d8f820034153400b80060014005806b03ea00340f982a704f600ac103400b800a000c000800d0016354c12b82a6801707fc00281f30002010c001806b04f61b8c347800b00ae028c1c781e3090d002e37185250d5641842c5824c800b000c005801b0a9a182403285c708be0014000838f003e221c58d826d01fe0b2415080ea803f153430580650b8e00ac1c9401b8016000c03280050002006c00f848b04ce08fc07f8589051e00a41c7838b0c8e0a8c14e860d0c1607541c8802d00461c8c2fb84b103420fcc2a7401f8006002c032827d0056001436c8003001609f40f680010086001400d8785042620f41f680ff0c8e0a8c80f8665005a28a400f401b84f209f432086091f5e05c2005c0210036002c001848b04ce02fc07f402180361e1400580050006000401080bf21a203fc01b8ac3006625d2010c83d006a0fb200dc00b000618241c280010c823eba005c00100360a8c01080ff0916000400d82a3004203fc0028025001625d2012c00100360a8c08a80218002006c0028641004208fc0348445054a43f414440218006000400280250d82182432082130716010c1c8838f052200842e284bd0e9614c410340258006182400086410cf1006e00280030002020c012803904da0e8c1c7838b01fe006c0264039804a1e1400280030426000401c90d10c861bd445e803e809b0a84144403f8d8246f436c4039810600141f640258106001411f80010086000c30486410106093c00283ed0cf646a41c586c1071e105c2058f5d003620dc374829102e21b8c53a852508aa46d4347807113362bf4240802500da0f6444f89910daa25f2012c0251df9006e301827b049a0a9c00d8d42806b020c15180fe8067020c15280588017038403440058002001401a82a500060a8c005803301fe2b0c245838f007203e2005c03500020a8c00282a50006105400580ff1586221c06d80398c0617742e384ab0c6201bc362852d011900de10986030bba18943184035806600140018035071e02fc255845f01fe03a45614035806e07fc0198785000a000c109800104ce20f425a804301fe00d43238b8908be407c37483870a5a1e5c14e403780660004673802904ce20f40218ceb01fd00d60a380e9094640a2019c00300020014304864104c219e2012ce5505663b92002c0010006001401280290c06182c67387230a92156400c80e5044a29d41538099012205148c48e0323723d7a014c38f07161e140018213000200a4126848b0036350c07f402980861842012c00500060004304864104260e3c33d8291003a008403280dd0cca43f439d40058006084c00084150016099c41e80ff0086191c1508e0303f607fc80f80050b6e180c2c583831b8e1a3c06a400584ce000c10980010086407c2e2861300ae1c5c00281108017084c32086090a0e13fc2e240058d1e02aa001c0370052000402e804d000600940058033000a112c3208391040e2fbc2fe900d0cf63d7423a8591029500ce61580e2800b002c15380250006017401b858900520004390838b0fea19fc0168965009e001405c900d07ce17dc8ea400b80020a8400182a5004a017401b80290c820e4439088330016011c019848b011208fc8f9833723a20b240ec403389f617f439a400b84b6002c4b24025804a000c026805d006e0e2c0ff80e5006e00a415387f50cfe051c3cb83c50bfa013c2ab91d0804b000c0008025010a474409c825a804b00dc1c7838b00520e4400085e900060a94150821100ba19041838d3b09fa096c0238139046200d412e9007147217f40784003809a017401b80290002000c2458039047e028401282810f820e4444682a6804b162400082110bd20a94019827f0e7200941c88721172a19d48f984bd007d00e601c8283050217f46c140398c82089411382a104ba08442c480390e421c7c0ff81390bfa021c7bd867b08160b7c359805702fe01841cd8f6f0b3a054c081403f8bee081a001c05d006e162400080290c821b0451480430722000c419808105060a042fe8207144214c40dd81b9012a1a3c89f850b0116181c12e80a11cf600fc4cd40959932401a045c38b071e0e4410383df03762c8c0cb8e628103000c0008029006e01741c7838b0d820a94150822501022fbc14386e9109a02542928593005a022a040c0010052190401b805d044a0a941088391000620cc360827f117a002c309899b040e2884347803e80e325c44b780bb12da)) (q (ReplayFast.packedGroup 6 0x3b42c48019071e43443fe800f0cce0332076c04d020200ec393837d0aca16340768103a2e2056c195883c81db0404026858d179603ae187883c819b086c0ce8b6111ce19d2058c04d007616340338101176e01bc066817722e2122c18780b0819b16340898089040d02c62c680b080df3a5c066404d809a01bc2c683ed071e268c044800f12fe254c7dc898c81a30e3c172404d83fe0132037c03b009a16343fd81ff047d01362c6806f0202159402683ed071e03444c7893d041e2602068c00f131a3ee44bf404d809a2edc026807501730e3c7b1856521e61dfc3b98b6f2086280a03ac56521b2083c86b404d809a27bc40b8b54809b01d4072804c80eb1cac2c6826716da01241c78074809b0df4393803b11022614026800f1f72063c4f188e716e22e2c1de86c100321c8c0ad87e922e21a8c5ac867509122d82026c38f038a159486c8a05157e057c28c818909020134858913880df04040338bb700ce00ec2c680b91ec6033400790c30f021dbc3e58c05140630f40d6800300e6056c1199171016201bc64691ca819b031c25c852511021aac26c86e3013a13e48a784651a5502e674b80ad871e099a033c58d000200ec393837d1772372c056403b8172015c286806702ce00ec06881c5226603341c580eb21ae0e1c04540eb838a14342b2818902062154802848d020e2f745e48bed1fde0b9a05cc0d1019a019c179805701da03ac34b80e10b520e3c05c40eb80ae00ec03380cd01da1a3c28680eb0a624154813808a81db143417840eb81a2033402b806702ce03ac1c78f6306322e2c1bc89f281d70c6486b40d181d6033603380570a1a022434c87f121de03b454f406780ce0e2c06681050076015c28680d1011702242c68ab304ce20f4079800f1882293c3c18f830902125424687ad10522f245f6808b0782199c75283a7096903461c38066819b019c1c5810500ce00ec02b858d01f2000439382670e1214c41c3800f168e1634133850d01e631045278a970efe1e0c24a848d17be18743d68bcb17da14dc328866707423a947cc862b0969019e0338b6f00ce16340558b5480cf043c5db80d100ce0454082810f0076044c02b850d011215945a280f3192a0c3c233877f0f063e0c0ae861d0f5a20a40668a7f0902003c4198bc917ba2fac0458d9f1eba199c75291cb044a026c6a940d181120e54033c38f0b1a099c08280d10d4a1a3c83e86c520ba14c40ca8115021e00ec02b858d107a031c5748bb70a1a325418784670efe3e0c0ae861d10522fb43288a7f074212045e48bdd20ee187c205866300cd045608780ea82230b24388410f8b1a0004044872706fa2a7c087811101c200ec02b850d120e24240078a4f02ba12545d58d9f17390446393858d00020df45dc410f871e2ee2083c1610efe1e043b9876f0e0904162c6808915be00ea081c82d0ede20ac3b988291f0607140b0818905ce3f84260410181122a7c05f8ab281e30e2c86c403b81e200ec1c580de81e300ec1c5858d07da07fc01d8057071603c40808387001e30241c5850d031e1a042408f470f021dbc3bf861d096e0fe42c690d702c2056403b81ab096a0e841e7807307fa2f22080c58d00021c240ff82ff219d03c601d808901db0e2c07b40cd842e084435b40b981b6003c0b38379221900ee01d80b903fe263205cc03b0b1a000402b8089153e27bc5db870905fd00ee2c6800106fa03c42c6800106fa033402b803b071e03ac2c6800106fa003c86187810ede02e485d8c0480771634000837d0396033438a80570a1a0224368838f15663d8c87986810f021dbc3bf861d0ee61434501872d02c213040968077035621f48b2803b0bae0f5487b40cd81da033207cc08901ef2ad43938ab281db015c2c6800106fa03ac07b80ed181103de50180f183fe268a076c6f30396143425b85650afa05840538189077a1dfc3c091650ee618743ff876f098201dc05781ab00760f5406987511f2204b42eb83a481d7022455940e98b7216f433c85e081c7085c108832681c32ed43958bb681bf163413340dd8b6e0664695408983f2022203ac0751769036e1898b6e81b313dc3638eec81130e441c4808881ab1af46da4089871a433c044800f21b22d3c066cbb90e4e2eda061c10516450236072808c81832cbc55d86e7164d02fe2c680aa80ab212c02a40bb85ae0ca205cc58d009102261c88088815b1634000872b06fa2ed2055c37d000102262c68088815318842c540a3876e08f2001c353000502863488f9e813b1afc30940998a660ffa04ac57302f50246116832d00960a9a046c663055d02262b28089168a280c604851903f6268c133838d001e1af40c6853b162608941c48bb703e6072c042808d10ea21dc43c87730ede20c40ee81ab02464012046c519039644cc5ee86f30e3648043338beb011620b43b7856d1eba2f22042c15b02c20214196408b857a41fc5e4853717b90226000872706fa0e245dc4087846a0d3c73b8ecd010b1aac02b40639b8e1a3c03140818a1a14644da4071890a03da037c51f06b23592036c727177101ae34786ab15da015a034c6a9221d019e2a2844e80c301848374065896e15a43ff4063825a015a019c6930065018680881ac80bb07c44db40598902408402b404f97d61b4c559404d838a1fe2023ca61170e2d7c3e48ba68087) (ReplayFast.packedGroup 6 0x7e402480f71559012601e800106fe1c0c1b0805b107a0fb41338049001e036c3b280b300ad012602480f080b700f41c580030002016c1be8bfc80b70e2c5d8403d94de043c101805b136e042c08e81fd141e251c03c803d04060e1c0328f5507b602945ca80fd1b7d019603c858314e21bbc51c805d14ae297c079877f0f0607340a98761148a04bc09481690836019402b411d821e07f4101805b136e251c007811d141e1f3451c410f8e2e016e1c7810b00b607f4101852b019600f40b6810f14a2100447a410f8a56032c0b68589007a043c03c83670a563bcc6f3870b014a3bdc7aa869c821f250c087894082db00f42958935137226cc4d789ab046a03cc75f8e3b0e16043476183db0d39043e1a7871080b70e3c36c810b0a62032c4478a2103f229bc5078a390716295c000837b0e1a1c2c4a3803d192a03cc3c18f830f5a20a40b688b5149a043c11a8ea50d4a3b0c71d866700b60c1450e884482db03cc01e8855001e22e445b8a4514b608d46cf8b951c75042e0858742823b0474529410b871610ac10181fd021629b207cc07916962ae407c8c0a82d7015c0b4c6ab1b8e1b8c3618b8c82cb26341be89a282c70d641a7898682bb1b0c29690e2819b0334000415386f60d54779411d937628f4509811d069e31043c0876f0f96412c417414d83121e043b780248217042c52b414ba2ba268207cc1c501e60d6407c414980061c5a0a3c38f096904c61c7871681bf003c5b3845d155902ce11a80df0b0607145ff80f31e8e159c3bf87830cce19a433580650ec21eb45f48405058a02cc14a87a90732033c098881b178a120487240db81b600020a2ca49192a28b20a1caaf007628420a0cd0b064d04fe0c48c491ea207a2036c06d176104f60ba8aae82772d6c5e787c9170504e65bd8a9d02b227b2081c15f176201845fe41018a2605840808843020504de0af875f030504d64d48989127a1f244c04133931e27cc5ab8b7f177a057c0c1876b0f8e21745984127a0d207848294125838a03ac5aa4123845a004c29085730f4e02ea060ca9f038a0302002c0050e121e8a060c24f102a1e043b787cb023e030441784e51f69047e4f8911d13b1047651e823514a5042e4a389b7141e042c51c411b86fa2ec208ccbb318062e3c5b487c913fd045e4c5837d133d04565bd837d171d043e5358a5506f6290a083c001020b04145d9837916d104161bf837d16a5037e06f8b3e8207255454c8a8d00f2063442e911b035d04065cc8159157103e628f8f5281d715c41bf835681d3015c0bf90f080fb01f44fa40e38592276a070c43d0d3d037e164899c81b70dfc5b340bf817e0002068cfb5164903364ff837f13c102fe601837f16d502ee1d6861881730c4420a40b7816e1d52056c58d015a02c61bf8000815b012407880028093012403ac38b0005012601d80490eca037a024c58d0112081c001858d00920082033c2a7055e0a643324049800600ec1c586ab01c6012439390cf1b8e02743718931044a0ef4361862b011a2f2c2478bde8093000c1c5803b009207142c68dc70d72433c41e84b5001e0d3c7da404d882a04f40744049870e000e0338089156602b403a806700e2000c024804d01b6066c007404d80ea072c0338071009a2f845cb8b7321860de43bf877318a207fc4d3404980923012001c0ad00e201342c680030162145c0ff823f001e063c33784930d01000e056806700ea01c42c6800f21861e043b787cb180a280c61e800300e608cc2458c8d077501262c68049208a036a056c0710b1a02b2058c06700e23012033c72b00ce01c40448ab080cf01c403380d100eb0384038c08900ea2acc0e28075009e00ec6e5801921a21b0402680b1111e02745ee892d125e2d1433a807117d502c605880750076013c6e580b881632edc03ac03b009e372c00c838f21a21494026807520aa027435380b10de2072c33380890aca15f47b38aa5119a232c1b486750fb61f7c553880b080e118c27485408163013c01d8dcb0032149403a804d20aa1a9c04e838f21a2199c0078fb92186239c5918b5d11d21e0c33a880b1f5a2d8203ac04f009a022454f81c50076372c00c90d10cce0e3c5d18909001e2d545968815102e1e0c4f7880b111e3eb4081404f809e2edc036804f8076013405f804f01f201d43b281cb21b2003c1bc90c3043607fc3bf86f313521dcc6288be280eb03e402780bf00ea4364007817521ad01d607c804f017e00ec3558dc7013a1ae469582251ec6163400790d7096a430c1a7878120061f2c0ad80bb0671013e02680bf01f201d40ca803b1d2e1b140e58525097202242b2858d21b22f741bc81ff07da3144027877320ee20ac42a8bc880eb00ec74b8074809b013406680e0809b022401d80b1019a03ac026810100324344333819d0aee16243fe88810207006486889071756027433a40eb819a03ac5db40ed83121682075c06d019b03b406681010162013401d856501d6036c1c78379001e066c861818f1f062e2c414815b0f3503b601d8881019a0404058804d0aee02242c6809d01d6162400c90d10ffa199c0ce80ed06f20002075c0b121b20de401d8101009a15942c68103019a0404026858d01d62f22076c8eb16c5033608080b1019a0346378858d04ce034418940cd809a02c4080803b11021bc42bb8089013a))) (q (q (ReplayFast.packedGroup 6 0x6641dc8c148093279407c8a90807b1db4207402b800e07f4010838b0e8600ac016881716da1c945b8402580ae1d0c01580f9005900861018007800e0094010838f016500961c38021800e00940328007004a02cc002803d000e009400180210d8201a4514820717de288431080010d82045c1be8903120a2a745cd9007203a18440e286f90ce62ea201ec049007a001c0128003072227f4007823900d901260fc803d800e009400180de804b0e2401240358d1e1aac4088056804b081c0028035044a0094010838b000e15c43b285a500ae12dc5ff858107da003c000883d155a1c2435e8f47031e03cc5e2877f0f061e1c287861d0ec213bc26684c903ae0f3c1e8812a806b009406d8006804b00840038005007612e401280c7044a1d943558999065a0db41b7837102820a9c226829719ce376c8c5862b212d00961c5800701624362010c0070042000c008401f854e198c8af401182360002006c32d02a20c9a003c717071e1c5c1c88717141e10ac00286c114520e2c4a38a690ac6001c8888a5a800f051462090c3145d00160028b13001a0014008820303fa001c00f912b0d1e00940b4805713a62a0c7ec8964804b274c5418817159d007e0068005071e12ea008c00d000a051a006c0051626003c002801103fa007c25d8007001a2a0c0c681a321e6205c3c087870ede21ec58a8ac3159e1bbc2b3816901aa199c02b8afb0316139c012401f800e00440fe800d000a00d41c58c1f003e012453c8189007901260c68a83007b1a3c7ec90f3102e015c3bf85730d5602743b987d91592088432e403592ca2b0c54181c501e60b9c007877f0f021dcc3b7838b15ce2c441be80ef00c2455c628805702b62bbc8b88af2803f0e2c03e894a802300340028007096a068c1038089000a0e2c0558ae4801b0014006820313a500360028007001a13f41c584b4801b07e404489d0800f288c002c04903fa0034559803d0092080c002838f001a280c2c2801f0a5644ac36286e9012e1a3c4d180791fb2015c25c85731d2e1dc42e1800716fa0d545b7400d807a0124002838f03fa080c0068011006a00ac4a98a9f2256072c1be80eb00d62a3a01ac38f040616140e280590a5644ac362868f006a01e40758fd900ae15cc74b877116462d54164837d1bd100d6895868f0a56025c36286e90b0a059401a8b91227e25fc02b800706aa15cc3b885c3010d01660c4814b01e201e416480f305ce1e043c1876f0ec2009402c812e80230e1c002400d805a24ec4e189db0a56038c079838713de463c64a80cf0f0627dc3b08f55184a27d44fc9114800b034402481fd040600f40028011001a02940608ab300f206248ac87810ede009402b8169026604dc5b740c192a6263c4c4813502b205aa052c02b003f03f40a5400d807a01240688005002207f4101801f018201e405280f900ae05a40078079001a0492060c953102e03e402b816912fd007e015814b038a01e409f801f176901562b8800f138607140c790f30efe1dcc3ec886f13de0df43788fb920de45041b4836b13c6056c06482d705161f5a008c20301f600b2002c0d1009207f4101803d00aa0014060852b183e032c34789a300f2004402b856b02c20bfc8388a98802314ac36086e90ae6372c81085c300222df41aa834f16a1030655980c101fb071409f8c048183269c0b1898f12aa26244bc86bb03963ed2002c1fd0406001429580c101fa003c03c8585069e00340888a8881fb01e4101852b0d82307c374868f01963f648ac881700ae1dfc2b98dcb20421dcc3ec85c3002219745be834f169903064a9807d983e1a3c29586c10dd20bfc8ac881700ae1dfc2b98dcb0ee61f642e1865d12f500160fe820300fa01e400280a5953e007e007800d86fa072c2b8818d069e003400f4005801e071403c8571069e0304002837d003f015c6f990672042007c052407d83fa254c007897502c607147da86bb1341015602482031406012406881fd040600f402a852b0196003c101893b01c607f403e89bd01fa26fa03ec2031276038c0e288150efe1f6403e89d906fa20841b4407d838a20543c187ad01e608d4752866700f903f611a8eb480ab24ec00780e31386071440a877f0f021f643e5811f06fa0da4779833106a23afc02a89dc81f344dc17f40d1809207f4101803d01fa03e41c5800f040607f4501852b0b0a0d3c080805702d2042c06881111519034603c834f038a45643c0876f105e06a4272815f01a1042e4a989a9100625e207cc38b005a00ac0a580f9001e01e432a87cd169103f602481fd0b0a00f407e852b071603ec007834f021a0444085410d801e0d3c4a9884322b2205c02b878102d21f2c4b6885d1305042e54581c501d6001402b8169164503ee29581fd0406161449d80e31386276c079800f046a3d1c3c187ad058e199c03e80fb18ee345a03ec20301c607f471d8c8f021a0cdc0c5807d1bb103f602481fd040600f41c5802d0056052c0e280f1001e1f3409f8c0681e3393c5a14087848a37ca024c03d0092081c1c4808917fa081c032c3910165016e007837f0e12021c5b3404980b600f40248387000600040328bfc8093016c0fc8049072902ce000806586fa01b2024c05b07da07e401e804900ca03dc5574065907a099c5fe803b001e022c3b284e521b20d24402404980b6) (ReplayFast.packedGroup 6 0xe2c537802580062ff2010c0030209007e0038a4700ea2da200bca6b063227fa00aca4700762da2003c005000e005400b801f040600268108e97044a148425c85850246004c7aa83af195a00240108d57033e425a010c4b9065a45c46878cad013e067c6ab401f800a001c00a838d002e15cc29084b90b0a0e1c101801f225602a447c809d0d8a061c04b86e90042411c0c2832109ae17148e78fc3004a004c113827b068d0096362858507b610342fc845700960d1a010c01f000e005c29080150d8a1ba404b8005030e027410188f9015240841c38963099614cc2e280490a66258c36285730a4212e42c283db09c6198c21785f9055a0a6c3278157068d007e00380170406001400a8387071e0e34005c521021215cc2d99021097216140058229044e00840c291431be200942c28f55184a007a010c2272042148425c80951ab616dc2dd86c90d0e0c7c12084a1004216147aa8c250bf23dea005c013001603844b140259e721d5415688090539007e5948d57003d0086030849d1a25007e2fc8286801715cc290801300562ca40058288802f00140038015004a0e34112802104060e3c0198017017201042958037200e1a9400f83252336473c01886470cc628c2018c203000a08942c28d0705521df479c86ff0c460c5a00fc005000e00540128225040600cc01080410d4a005c1c6838f017214ac01b9007030e015c16b833d191a00c400f8d07019200e411789ef01f22a7a01cc007004200940028015044a080c0198041067a32340c38031002e0e341c780b90a5600dc80386a5003e341c8af83db14e2283c4a38a57039a28e452d803914c5007e323801e80830014101822519aa2bfc6bd8cbd23323d54020400d844a0cb4006919b07723ecc0488d431a0d010684b8d0e80670cb419383b906820cfc19e8045201100960108057002a001c002838f071a080c012912b030e1a3c019804100ca07140e58a9e8067291450789b7031201ec6264021870e00560038005004200cc112807d0406408400a801300de02260bc800503fa408429084b9044a16140098f55075e03840448c0e802b15cc290822518c6258c06b801501c233e40518a74811308946588d57036e343a041c4b9044a0c94631917102aa355c658407d800a00cc1128021000e080c0fe807d010646641ca80878d82376c5149096810707f4101822518c60e5400ec015003a1b0405a8dda80fb001c019802100ab001411280dd0406462c0d991991bb6425c0228f5500a901ae2c1880f014d015600282250a8e16bc65e8d2a8067001c0fe8021006601541ca8053800a080c47c8573015214ac0fe858500321b0460f90d114521ba473d805312c6411c3bc4053a042132c20e805280ab008400381fd0406015c02a806b007d01e61758ea91c15015634c803f00aa0dfc40b8aed1c122a52020cb5506fa2bb44f14033800e07f401083950042001c00c80330ae6010406c809512c61c8c2db85bb00a74084290867b184a1274024cf9f0025010600c800503fa080c1ad9153204212e42c280491ac2338c12684a105023744143804107c901262b98521097216146ad8c0f22ee053c2ae8623086a10bc0294033800e0084101817f0d66015c0fe8079148a00cc024407982fe1acc02b80e90d32295c4db837b1b0d01862b985210972161404a8d5b0b761a1c2d780c500a71eac15640138ae614840308013017500ae25c858522e213640c28ce319be473c14e8fbb15fd008600380050716008410181fd0056089401ec52b006e462c31580b900a600f404140538a5600dc0298fd0806f1884873402b8056001c0108005015207f4101852b0716161405c8037097215cc810809d00b21f442b08feb095a468404c86a70806171411384110b2a3ff202cc09d20420e2c2c283db1102014c33e82110ec6198c20185c50ab60dcc3294037800e00141c5802103fa02e401580a9040614ac02b817f00f201f4041822900b23cf401f806b0d3201941bf8167038a39d46e48e111386048401b4083a316189c033407d81521db401e8297234208a4113829f039e100c0738377004614f417686bf0dc901e602b8007000a0e2c01081fd017200ac05482030a560f6c7e88b9500a608a402c8f3d00f200fc035869900ca0dfc0e28083006e270a03cc021000e14ac00280a9071607f405c8fd100a608a402c821108060f6c33e857500ae00ac1018585054a0a7c21986530aa2157445e901f03860dbc346868f007e0194035c9e301f22a3a032c37f0f7e21c409389c080b314e437440538aea16148c5862700b20abc15380530862229202cc5750b0a111421982a9042a0a641b9902a8057001c0108005015207f4101852b071616147aa862b145202e460d918b0dc61afc11482270d6a1714201857305321eac6c882ad0cfa2e543aa81c3039e023c02c8703005629145b8800f151e030c2b3402b86fe00aa02cc08301fe25d2015ca0f128e26dc04190650e061e1c43d8a71001e28e406a8a628043001c010802b00530014112805900ca14842b9812319620b8c2ff860300520a02032c005044a019453a886701ea425c6bd8d0680cb08940d99199212e376a02cc005044a14a402c81231eaa01862b985850f6e02dc30c4059800a08947aa806114ea462c049805880c308940d9862923363ce403340598b56)) (q (ReplayFast.packedGroup 6 0x3dc1c380ad1ec620f486b800f22b21e043b787cb106a436435586e3181221745ee84b505f218ac5e4400b800a08145348005040a1c5c5378005000e007c004820503fe158c0068dcb00ae020425b8a57136e00043818709141e297c005885b00d61dfc20c9098801b007c002820514ae00041bd8a448013001410281ff000e1b44089841700220bcc00680150032004c00d8aaf1766300c4ff81c5014e1bcc3bf87730c3a01bc02b84b70ad6144c4218009098204b403b806b005e02bc2eb80d30ea21f4c7c883a500fe0f441fc835c8037001c00281ff040a00440068015003202cc009c00501ca372c02b838f00260894275842909d602ac09c40138026008c8cd8c62803300540068011000a0394299820503fe001c1c5804d00322abc60189ff168245643bf87810c3a1f2c1c38b8f10ba12d41128d0700d20a9c330836d203e018c4cc4019800e0e2c0028011009a005400680e50a6608140ff8571000227f41c3800f031a005c1128d07054e0214330836d13321a9401a80732199005e007818d0e1220f425a805b069e12ac82d805e802b0034008800501ca07fc003800300761aac4c28db90d860072006c005040a29a400282050e2e0044002820503fe001c1c58a57136e29bc002838f141a00046e580570abe02041c580e50a6628e4384800f141e22e4005885b0efe1e04240861d0ede1f2c0068cf30ca2288c0ad83a1046a0d3c22983350362198416b807f0652296c0ae9006801b372c02b800507160394112800d00261adc3528023143900460028205000e00640088019002e0014072820503fe001c00d80a9009a007401d80db002900762998881013a198c38e85c4802b005402b401b8036006600b800501ca08140ff800707161b041c780190e4602a45148021003a010a010c5330a4a261404e8db90dd2198c73d82ac802f001c00b800503fe2614012820500420042012c5770a4a001407285330d82006482a809d0dd20884365808c8043001410281ff0716007c00084b5107a0e1c01080cd017e036c5578b69171e07143f383be8043436407b837f21ae14641aa8ff2803f0e2c00dc78d000900460088716802f00141028007002e006c00ec071020d006e00282050262015c00281ff007d005e1c58057000a08140ff87170076036c00ac015002e050a009c73d055d00460278106801305348ac4007800a00240ff82050002099c215838b071e000c0088115091630045d98aaf13fe1aec0c783532186072c28f86151f6a1e040ad800709f9002e02e8a0e80130014102800104ce10ac1c58020800f089400f4005800e002c01b8009000a004c101838d22563a5c347805714060bfc5594013800a00dc00383870049001600d8027000a00240fe800b00260e541128dcb003a318c8cc8086804f00dc00d8003000e2ff200dc0130012001400582250716006c1c4803c803700e4009c2030055002600280130016006c0138031044a0024020803280370e1c009c00b003600c402a801b004e00c4002800b044a031c29085730112004c09180d70105006e013801b0061009e1018030803f1f2c8188324803700a4005c00716de007c0fe8007156600dc003801f00360014005820303fa009c1c78a0302be02e42958097225644fc0c386c5015216140e281890632456401680570efe1e042b9809d0ee61f643b7804506f2410c37985a306d6076c2b782d7051603241208533055a17143318fc50c822cdc05e80fe808b263c0768b9e804f007c00581fd040614ac01b801b000e01e401389c515322a841bc8050804f007c0058203006e006c00381c51ec601240f4877f0f021dbc013815f063203b4765805700a600b40238f5502762e7a013c7d90ee6007c0058203006e006c00389eb13e614fc82f805700a62822005c0370036007c0038005008a009c1c6804b13ce2dcc5ab8a93071e2c3c005404b800a007c013838d008a00dc00d800700b22adc55081cb00950166002801f004e0e340228037003601641c783190017002c02b4059806e0714002801f004e0e34022801b000e281c4f9804b86f2144402b838f0015009e02280370036007c0038b6f004e07f44e28a99156e2a840af818d0c69009e7b1804921e61e043b7804b02be03b476582dd004d012e4f58a07033627ca024c93d131205d44c7401b800e2dbc1c480071566006c00f8005040600dc003838b07120e1c7b18a030632015c47c809d0ae612e40af90f30f021f2c3b780a90a56161401e8059042208a4113800f0b8a100c625834b05321eac82581a9055a08cc0398fc5050e450c0508962805b43cc3c0876f135228240af80ed1d962f3c7aa8be280370e1c0038b6f000e007c1c58389006e0114024801b172e2adc503818f0696057c7f98ecb0a3a009e5f08f551799006e559801b004e00b2024c9a7127a25544c0801b004d0116101801f800e2ff400f8007000629ba00fc387000e00ac00f80390292046453540398712081a00fc02b000e00141c5801f0d820e44514803900062da45c78bb3027a27fa01cc94914a229ac5238a59137228ec5088a5d0a320d2c079830a803f0e2c0158007003e29bc03a8b8f1802040c4ff402b8056001c0188bfd006e0014003803b00720fb40458515179100e631591f101363d0c371850909ae3fda01bc00714dd00c6133802b800e) (ReplayFast.packedGroup 2 0x140fd8005040a000c5fe8005040a0004001800b03fe001c06d837d001201b44f68a9d1b9603e402b4009800e002c0018005040a036c0008009110607fc1c5838713fa005c1128069010a019c0648aad038a42f48ac400380160024002820503fe001c001803b0716))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30529 : (runProg 6 (evenMask 217) (s30529,get4 s30529 0) p30529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [40, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 29] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6367 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h80 h86 h87 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u31 := (R u95 Z1572 95)
  have u32 := (R u96 Z1625 96)
  have u94 := (R u96 (R u95 (R u80 Z1654 80) 95) 96)
  have u88 := (R u96 (R u95 (R u80 Z1659 80) 95) 96)
  have u128 := (R u96 (R u95 (R u80 Z1661 80) 95) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3671,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z821 80),(R (R Z5051 u56 56) u120 120),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1888,(R Z5866 u126 126),Z1888,Z1888⟩,⟨(R u113 Z2604 113),(R Z6854 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z162,Z3976,Z162,Z162⟩,⟨(R (R Z1036 u88 88) u92 92),Z5203,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2049,(R Z6133 u94 94),Z2049,Z2049⟩,⟨(R Z2839 u87 87),(R Z7255 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z323,Z4532,Z323,Z323⟩,⟨Z1314,Z5403,Z1314,Z1314⟩,⟨(R u107 Z2235 107),(R Z6368 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3160 64),(R (R Z7657 u88 88) u94 94),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4836 u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1540 u22 22) u32 32),(R (R Z5676 u56 56) u120 120),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6558 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R Z5083 u78 78),Z907,Z907⟩,⟨Z1956,Z5978,Z1956,Z1956⟩,⟨Z2663,(R Z6977 u88 88),Z2663,Z2663⟩⟩,⟨⟨Z190,Z4080,Z190,Z190⟩,⟨(R u86 Z1128 86),(R Z5266 u126 126),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2086,Z6184,Z2086,Z2086⟩,⟨Z2972,(R (R Z7444 u92 92) u94 94),Z2972,Z2972⟩⟩,⟨⟨Z365,(R (R Z4680 u56 56) u120 120),Z365,Z365⟩,⟨Z1343,(R Z5513 u87 87),Z1343,Z1343⟩,⟨(R u107 Z2269 107),(R Z6410 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u95 Z3255 95),(R Z7777 u94 94),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z559,(R (R Z4898 u56 56) u120 120),Z559,Z559⟩,⟨Z1731,Z5726,Z1731,Z1731⟩,⟨(R u49 Z2496 49),Z6658,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,(R Z5119 u78 78),Z970,Z970⟩,⟨Z1983,Z6016,Z1983,Z1983⟩,⟨(R u113 Z2708 113),(R Z7098 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4206,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1164,(R Z5335 u87 87),Z1164,Z1164⟩,⟨Z2155,Z6224,Z2155,Z2155⟩,⟨(R u107 Z3031 107),(R Z7507 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z392,(R (R Z4754 u78 78) u87 87),Z392,Z392⟩,⟨(R u95 Z1399 95),(R (R Z5579 u87 87) u126 126),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u45 Z2312 45),(R Z6450 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3328⟩,⟨⟨(R Z615 u92 92),Z4928,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1815 107),(R (R Z5798 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2518 113),Z6737,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3845,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z998,(R (R Z5170 u78 78) u126 126),Z998,Z998⟩,⟨Z2015,Z6084,Z2015,Z2015⟩,⟨(R u86 Z2770 86),Z7195,(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4416 u87 87) u126 126),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1278,Z5365,Z1278,Z1278⟩,⟨Z2206,Z6330,Z2206,Z2206⟩,⟨(R Z3099 u128 128),(R Z7598 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z472,Z4793,Z472,Z472⟩,⟨Z1466,(R (R Z5634 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u45 Z2331 45),(R Z6488 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3395⟩,⟨⟨(R Z695 u16 16),Z4986,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1863,(R Z5835 u126 126),Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z6801,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3683,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5056 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1913,(R (R (R Z5871 u56 56) u120 120) u126 126),Z1913,Z1913⟩,⟨(R u113 Z2614 113),Z6871,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z166,Z3987,Z166,Z166⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5224 u87 87),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2054,Z6148,Z2054,Z2054⟩,⟨(R u113 Z2928 113),(R Z7399 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z348,(R (R Z4540 u56 56) u120 120),Z348,Z348⟩,⟨Z1319,(R (R Z5408 u56 56) u120 120),Z1319,Z1319⟩,⟨(R u107 Z2240 107),Z6382,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3171 64),(R Z7694 u92 92),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4847 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u96 (R u95 Z1601 95) 96),(R (R Z5689 u56 56) u120 120),(R u96 (R u95 Z1601 95) 96),(R u96 (R u95 Z1601 95) 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6574 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z922 86),(R Z5087 u78 78),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1966,(R Z5990 u92 92),Z1966,Z1966⟩,⟨Z2670,(R Z7002 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z194,(R (R Z4106 u56 56) u120 120),Z194,Z194⟩,⟨(R (R (R u86 Z1143 86) u88 88) u94 94),Z5297,(R (R (R u86 Z1143 86) u88 88) u94 94),(R (R (R u86 Z1143 86) u88 88) u94 94)⟩,⟨(R Z2096 u120 120),Z6192,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2987,(R Z7451 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R Z374 u16 16),(R Z4704 u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R (R Z5528 u56 56) u87 87) u120 120),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2273 107),Z6422,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3270 64),(R Z7783 u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4903 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1756,Z5733,Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z6676,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z985 u87 87),(R Z5127 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1987,Z6036,Z1987,Z1987⟩,⟨(R u113 Z2718 113),(R Z7119 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z247,Z4232,Z247,Z247⟩,⟨Z1207,Z5341,Z1207,Z1207⟩,⟨Z2176,Z6296,Z2176,Z2176⟩,⟨(R u107 Z3041 107),(R (R Z7522 u92 92) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4766 u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1415,(R (R Z5584 u87 87) u126 126),Z1415,Z1415⟩,⟨(R u109 Z2316 109),(R (R Z6457 u88 88) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3357⟩,⟨⟨(R u45 Z627 45),Z4939,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u107 Z1828 107),(R (R (R Z5812 u56 56) u120 120) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),(R Z6755 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3861,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1002,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1002,Z1002⟩,⟨Z2021,Z6104,Z2021,Z2021⟩,⟨Z2802,(R Z7206 u94 94),Z2802,Z2802⟩⟩,⟨⟨Z300,(R (R Z4456 u56 56) u120 120),Z300,Z300⟩,⟨Z1301,(R Z5371 u126 126),Z1301,Z1301⟩,⟨(R u43 Z2216 43),Z6338,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7602 u94 94),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z480,(R Z4797 u126 126),Z480,Z480⟩,⟨(R Z1489 u31 31),(R Z5645 u126 126),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 Z2335 45),(R Z6500 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3420⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z4998 u56 56) u120 120),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1875,(R (R Z5843 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u113 Z2555 113),(R (R Z6820 u88 88) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5071 u78 78) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),Z5956,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,(R Z6908 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z179,Z4020,Z179,Z179⟩,⟨(R Z1064 u22 22),Z5244,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z2062,Z6158,Z2062,Z2062⟩,⟨Z2953,(R (R Z7424 u88 88) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R Z352 u87 87),Z4600,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1323,(R (R Z5412 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u43 Z2245 43),Z6390,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3177,(R Z7703 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u107 Z542 107),Z4871,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u96 (R u95 Z1608 95) 96),(R (R Z5702 u56 56) u120 120),(R u96 (R u95 Z1608 95) 96),(R u96 (R u95 Z1608 95) 96)⟩,⟨(R u80 Z2476 80),(R Z6584 u94 94),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z933,(R (R Z5106 u78 78) u87 87),Z933,Z933⟩,⟨Z1972,Z6002,Z1972,Z1972⟩,⟨(R Z2677 u120 120),(R Z7006 u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4148 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1149,(R (R Z5307 u56 56) u120 120),Z1149,Z1149⟩,⟨(R Z2100 u120 120),(R Z6200 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2994 u126 126),(R Z7457 u94 94),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4720 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1362,(R (R Z5540 u87 87) u126 126),Z1362,Z1362⟩,⟨(R u107 Z2278 107),Z6430,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3317,(R Z7789 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u16 16),(R Z4908 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1775,(R (R Z5743 u56 56) u120 120),Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z6684,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,(R (R Z5136 u78 78) u126 126),Z990,Z990⟩,⟨Z1991,Z6052,Z1991,Z1991⟩,⟨(R u113 Z2726 113),(R Z7138 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4259 u87 87),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),Z5349,(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,⟨Z2195,Z6306,Z2195,Z2195⟩,⟨Z3052,(R Z7533 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z440 65),Z4772,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1422,(R Z5596 u126 126),Z1422,Z1422⟩,⟨(R u109 Z2321 109),(R Z6466 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3375⟩,⟨⟨(R u109 Z664 109),Z4947,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1841,(R (R Z5819 u56 56) u120 120),Z1841,Z1841⟩,⟨(R u49 Z2527 49),(R Z6783 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1006,Z1006⟩,⟨Z2029,Z6116,Z2029,Z2029⟩,⟨(R Z2810 u56 56),(R Z7227 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z307,Z4496,Z307,Z307⟩,⟨Z1306,(R Z5388 u126 126),Z1306,Z1306⟩,⟨(R u107 Z2226 107),(R Z6354 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3115 45),(R Z7640 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z489,(R Z4815 u87 87),Z489,Z489⟩,⟨(R u95 Z1505 95),(R (R Z5649 u56 56) u120 120),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u45 Z2339 45),Z6522,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3451⟩,⟨⟨(R u95 (R u80 Z756 80) 95),Z5009,(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z756 80) 95)⟩,⟨Z1880,(R (R Z5853 u56 56) u120 120),Z1880,Z1880⟩,⟨Z2575,Z6833,Z2575,Z2575⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z883,(R Z5077 u78 78),Z883,Z883⟩,⟨Z1944,Z5970,Z1944,Z1944⟩,⟨(R Z2651 u56 56),Z6939,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z186,Z4054,Z186,Z186⟩,⟨(R u86 Z1077 86),(R Z5256 u126 126),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2077,Z6176,Z2077,Z2077⟩,⟨Z2965,(R Z7435 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z357,(R (R Z4636 u56 56) u120 120),Z357,Z357⟩,⟨Z1327,Z5416,Z1327,Z1327⟩,⟨(R u43 Z2249 43),(R Z6402 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3216 64),(R (R Z7737 u92 92) u94 94),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4887 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5707 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2491 49),(R Z6592 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),Z958,Z958⟩,⟨Z1979,Z6008,Z1979,Z1979⟩,⟨(R u49 Z2682 49),(R Z7073 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,(R Z5312 u126 126),Z1155,Z1155⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6216,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,(R Z7492 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z384 80),(R Z4737 u87 87),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1383 u31 31),(R (R (R Z5568 u56 56) u87 87) u120 120),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u45 Z2306 45),Z6438,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3322⟩,⟨⟨(R u80 Z596 80),(R (R Z4919 u78 78) u126 126),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1781,(R (R Z5749 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2513 113),Z6725,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3551⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z994,(R (R Z5146 u78 78) u126 126),Z994,Z994⟩,⟨Z1995,(R Z6066 u94 94),Z1995,Z1995⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z7142 u94 94),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4374 u87 87),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1255,Z5358,Z1255,Z1255⟩,⟨Z2202,(R Z6316 u94 94),Z2202,Z2202⟩,⟨Z3067,(R Z7537 u94 94),Z3067,Z3067⟩⟩,⟨⟨Z455,Z4788,Z455,Z455⟩,⟨Z1433,(R (R Z5621 u56 56) u120 120),Z1433,Z1433⟩,⟨(R u109 Z2325 109),(R Z6476 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3382⟩,⟨⟨Z691,(R Z4968 u87 87),Z691,Z691⟩,⟨Z1853,(R Z5830 u126 126),Z1853,Z1853⟩,⟨(R u49 Z2531 49),(R Z6794 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3591⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,⟨Z1018,Z5196,Z1018,Z1018⟩,⟨Z2044,(R Z6124 u88 88),Z2044,Z2044⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7238 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z315,(R (R Z4500 u56 56) u120 120),Z315,Z315⟩,⟨Z1310,Z5398,Z1310,Z1310⟩,⟨(R u107 Z2230 107),(R Z6364 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3147 109),(R (R Z7653 u88 88) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z505,(R (R Z4824 u87 87) u126 126),Z505,Z505⟩,⟨Z1525,Z5657,Z1525,Z1525⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z6550 u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3456⟩,⟨⟨(R u96 (R u80 Z809 80) 96),(R (R Z5038 u56 56) u120 120),(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨Z1884,(R Z5860 u126 126),Z1884,Z1884⟩,⟨(R u49 Z2587 49),(R Z6850 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u80 Z822 80) 96),(R (R (R Z5052 u56 56) u120 120) u126 126),(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨Z1889,(R Z5868 u126 126),Z1889,Z1889⟩,⟨(R u113 Z2605 113),Z6863,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z163,(R Z3980 u78 78),Z163,Z163⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5204 u56 56) u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2050,(R Z6134 u94 94),Z2050,Z2050⟩,⟨(R u49 Z2902 49),(R Z7258 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z330,Z4534,Z330,Z330⟩,⟨Z1315,(R (R Z5404 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u107 Z2236 107),Z6374,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3162 64),(R (R Z7658 u88 88) u94 94),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R Z511 u78 78),Z4837,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1541 u22 22) u32 32),(R Z5678 u126 126),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6560 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z908 u22 22),(R (R (R Z5084 u56 56) u78 78) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1959,Z5980,Z1959,Z1959⟩,⟨Z2664,(R Z6983 u94 94),Z2664,Z2664⟩⟩,⟨⟨Z191,Z4088,Z191,Z191⟩,⟨(R u86 Z1131 86),(R (R Z5281 u56 56) u120 120),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z2088,(R Z6186 u88 88),Z2088,Z2088⟩,⟨Z2975,(R Z7447 u92 92),Z2975,Z2975⟩⟩,⟨⟨Z366,(R Z4688 u126 126),Z366,Z366⟩,⟨Z1353,(R (R (R Z5517 u56 56) u87 87) u120 120),Z1353,Z1353⟩,⟨(R u107 Z2270 107),(R Z6412 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3258 u128 128),(R Z7778 u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z565,(R (R (R Z4899 u56 56) u120 120) u126 126),Z565,Z565⟩,⟨Z1742,(R (R Z5728 u56 56) u120 120),Z1742,Z1742⟩,⟨(R u49 Z2499 49),Z6662,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R Z5122 u78 78),Z971,Z971⟩,⟨Z1984,Z6018,Z1984,Z1984⟩,⟨(R u113 Z2712 113),Z7104,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4220,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1167,(R (R (R Z5336 u56 56) u87 87) u120 120),Z1167,Z1167⟩,⟨Z2169,Z6226,Z2169,Z2169⟩,⟨(R u107 Z3033 107),(R Z7508 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4756 u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u95 Z1403 95),(R (R (R Z5581 u56 56) u87 87) u120 120),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u109 Z2313 109),(R Z6452 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3341⟩,⟨⟨Z618,(R (R Z4933 u56 56) u120 120),Z618,Z618⟩,⟨(R u107 Z1818 107),(R (R Z5803 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2519 113),(R Z6738 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z999,(R (R (R Z5174 u56 56) u78 78) u120 120),Z999,Z999⟩,⟨Z2017,Z6092,Z2017,Z2017⟩,⟨(R u86 Z2779 86),Z7196,(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z286,Z4422,Z286,Z286⟩,⟨Z1279,Z5366,Z1279,Z1279⟩,⟨(R u43 Z2212 43),Z6332,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7599 u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z475,Z4794,Z475,Z475⟩,⟨Z1471,(R Z5636 u126 126),Z1471,Z1471⟩,⟨(R u45 Z2332 45),(R Z6494 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3399⟩,⟨⟨(R Z697 u16 16),(R (R Z4987 u56 56) u120 120),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1866,(R Z5837 u126 126),Z1866,Z1866⟩,⟨(R u113 Z2552 113),(R Z6809 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5057 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),(R Z5872 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),Z6872,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z167,Z4002,Z167,Z167⟩,⟨Z1042,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1042,Z1042⟩,⟨Z2056,Z6150,Z2056,Z2056⟩,⟨(R u113 Z2934 113),(R Z7401 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4548 u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1320,Z5409,Z1320,Z1320⟩,⟨(R u107 Z2241 107),Z6384,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3173 64),(R Z7695 u92 92),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u43 Z521 43),Z4854,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u96 (R u95 Z1602 95) 96),(R (R Z5694 u56 56) u120 120),(R u96 (R u95 Z1602 95) 96),(R u96 (R u95 Z1602 95) 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6576 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R (R Z5102 u78 78) u87 87),Z924,Z924⟩,⟨Z1967,(R Z5992 u92 92),Z1967,Z1967⟩,⟨Z2674,(R Z7003 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4108 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u86 Z1144 86) u88 88),(R (R Z5299 u56 56) u120 120),(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,⟨Z2097,(R Z6194 u92 92),Z2097,Z2097⟩,⟨Z2988,(R Z7454 u94 94),Z2988,Z2988⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4712 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1357 u92 92),(R (R Z5530 u87 87) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2274 107),Z6424,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 Z3276 64),(R Z7784 u94 94),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4904 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1768,(R (R Z5734 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u113 Z2506 113),Z6678,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,(R Z5132 u78 78),Z986,Z986⟩,⟨Z1988,Z6044,Z1988,Z1988⟩,⟨(R u113 Z2719 113),Z7125,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z249,(R (R Z4238 u56 56) u120 120),Z249,Z249⟩,⟨(R (R Z1222 u22 22) u32 32),Z5343,(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨Z2177,Z6298,Z2177,Z2177⟩,⟨(R u107 Z3042 107),(R Z7526 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u1 Z420 1),Z4768,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1416,(R (R Z5586 u87 87) u126 126),Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R (R Z6458 u88 88) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3359⟩,⟨⟨(R u45 Z628 45),Z4941,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1833,(R (R Z5813 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z6758,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1003,(R (R Z5185 u78 78) u126 126),Z1003,Z1003⟩,⟨Z2025,Z6110,Z2025,Z2025⟩,⟨Z2807,Z7216,Z2807,Z2807⟩⟩,⟨⟨Z302,(R Z4462 u126 126),Z302,Z302⟩,⟨Z1302,Z5372,Z1302,Z1302⟩,⟨(R u43 Z2223 43),Z6340,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7603 u94 94),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z483,Z4798,Z483,Z483⟩,⟨(R Z1490 u31 31),Z5646,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 Z2336 45),Z6510,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3432⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5000 u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1876,(R (R (R Z5848 u56 56) u120 120) u126 126),Z1876,Z1876⟩,⟨(R u113 Z2556 113),(R Z6823 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5072 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1931 109),Z5958,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2648,Z6910,Z2648,Z2648⟩⟩,⟨⟨Z183,Z4032,Z183,Z183⟩,⟨(R Z1065 u22 22),(R Z5245 u126 126),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2064,Z6160,Z2064,Z2064⟩,⟨Z2958,(R (R Z7425 u88 88) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z353,(R (R Z4608 u56 56) u120 120),Z353,Z353⟩,⟨Z1324,(R (R (R Z5413 u56 56) u120 120) u126 126),Z1324,Z1324⟩,⟨(R u43 Z2246 43),Z6392,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3183,(R (R Z7734 u92 92) u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4872 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u95 Z1611 95),(R (R (R Z5703 u56 56) u120 120) u126 126),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u80 Z2479 80),(R Z6586 u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R (R Z5107 u78 78) u87 87),Z936,Z936⟩,⟨Z1973,Z6005,Z1973,Z1973⟩,⟨(R Z2679 u120 120),Z7024,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4160 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1151,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1151,Z1151⟩,⟨(R Z2101 u120 120),Z6206,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2995 u126 126),(R Z7458 u94 94),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z380,(R Z4732 u126 126),Z380,Z380⟩,⟨Z1368,(R (R (R Z5555 u56 56) u87 87) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2299 45),Z6432,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R Z7791 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z591 u16 16),(R Z4909 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1778,(R Z5745 u126 126),Z1778,Z1778⟩,⟨(R u113 Z2510 113),Z6692,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z991,(R Z5137 u78 78),Z991,Z991⟩,⟨Z1992,(R Z6056 u88 88),Z1992,Z1992⟩,⟨Z2731,(R Z7139 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z270 u22 22),(R Z4260 u87 87),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1226 u32 32) u56 56),(R Z5350 u126 126),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2198,(R Z6310 u92 92),Z2198,Z2198⟩,⟨Z3061,(R Z7534 u94 94),Z3061,Z3061⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4780 u56 56) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1423,Z5603,Z1423,Z1423⟩,⟨(R u109 Z2322 109),(R Z6468 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3376⟩,⟨⟨(R Z665 u78 78),(R (R Z4948 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1849,(R (R Z5824 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R Z6784 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3583⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1007,(R (R Z5190 u78 78) u126 126),Z1007,Z1007⟩,⟨Z2032,Z6118,Z2032,Z2032⟩,⟨Z2827,(R (R Z7228 u88 88) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z308,(R (R Z4497 u56 56) u120 120),Z308,Z308⟩,⟨Z1307,(R (R Z5393 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u107 Z2227 107),(R Z6356 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3121 45),(R (R (R Z7643 u88 88) u92 92) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z495,(R Z4821 u87 87),Z495,Z495⟩,⟨(R u95 Z1506 95),(R Z5650 u126 126),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2356 109),(R (R Z6534 u92 92) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3452⟩,⟨⟨(R u95 (R u80 Z758 80) 95),(R Z5010 u126 126),(R u95 (R u80 Z758 80) 95),(R u95 (R u80 Z758 80) 95)⟩,⟨Z1881,(R (R Z5857 u56 56) u120 120),Z1881,Z1881⟩,⟨(R u49 Z2576 49),(R (R Z6839 u92 92) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z904 u22 22),(R Z5080 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1947,Z5972,Z1947,Z1947⟩,⟨(R Z2653 u56 56),(R Z6950 u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z187,Z4056,Z187,Z187⟩,⟨(R u86 Z1078 86),Z5262,(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z2079,Z6178,Z2079,Z2079⟩,⟨Z2968,Z7438,Z2968,Z2968⟩⟩,⟨⟨Z359,(R Z4644 u126 126),Z359,Z359⟩,⟨Z1330,(R Z5417 u126 126),Z1330,Z1330⟩,⟨(R u43 Z2250 43),(R Z6404 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3237 u31 31),(R (R Z7738 u92 92) u94 94),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4890 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5720,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6594 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z959,(R (R (R Z5113 u78 78) u87 87) u126 126),Z959,Z959⟩,⟨Z1980,Z6010,Z1980,Z1980⟩,⟨(R u49 Z2687 49),(R Z7083 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4184 u78 78) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1158,(R Z5329 u87 87),Z1158,Z1158⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6218,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3009 43),(R Z7501 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z386,(R (R Z4747 u56 56) u120 120),Z386,Z386⟩,⟨(R Z1385 u31 31),(R (R Z5570 u87 87) u126 126),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u45 Z2308 45),Z6440,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3324⟩,⟨⟨(R u80 Z602 80),(R Z4920 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1782,(R Z5750 u126 126),Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z6734,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z995,(R (R (R Z5161 u56 56) u78 78) u120 120),Z995,Z995⟩,⟨Z1996,(R Z6068 u94 94),Z1996,Z1996⟩,⟨(R (R Z2758 u22 22) u56 56),Z7160,(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4376 u87 87),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1273,(R (R Z5359 u56 56) u120 120),Z1273,Z1273⟩,⟨Z2203,Z6322,Z2203,Z2203⟩,⟨(R u64 Z3070 64),(R (R Z7569 u88 88) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z459,Z4790,Z459,Z459⟩,⟨(R Z1434 u32 32),(R Z5623 u126 126),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2326 109),(R Z6480 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3388⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4975 u56 56) u87 87) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1856,(R (R Z5832 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2532 49),(R Z6796 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3594⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,⟨Z1019,Z5197,Z1019,Z1019⟩,⟨Z2046,Z6126,Z2046,Z2046⟩,⟨(R (R Z2836 u87 87) u120 120),Z7242,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z318,(R Z4508 u126 126),Z318,Z318⟩,⟨Z1311,(R (R Z5399 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u107 Z2232 107),(R Z6365 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3150 109),(R (R Z7654 u88 88) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z506 u78 78),Z4827,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1526,Z5658,Z1526,Z1526⟩,⟨Z2382,(R Z6552 u92 92),Z2382,Z2382⟩,Z3458⟩,⟨⟨(R u96 (R u80 Z811 80) 96),(R (R Z5043 u56 56) u120 120),(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨Z1885,(R (R Z5863 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u49 Z2588 49),(R Z6851 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3675,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R Z5053 u56 56) u120 120),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z1890,(R (R (R Z5869 u56 56) u120 120) u126 126),Z1890,Z1890⟩,⟨(R u113 Z2612 113),Z6869,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z164,Z3984,Z164,Z164⟩,⟨(R Z1038 u88 88),(R Z5206 u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2051,(R Z6135 u94 94),Z2051,Z2051⟩,⟨(R u113 Z2921 113),(R Z7263 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z333,Z4536,Z333,Z333⟩,⟨Z1316,(R Z5406 u126 126),Z1316,Z1316⟩,⟨(R u107 Z2237 107),Z6378,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3165,(R (R Z7688 u92 92) u94 94),Z3165,Z3165⟩⟩,⟨⟨Z512,(R (R Z4845 u56 56) u120 120),Z512,Z512⟩,⟨(R (R Z1545 u22 22) u32 32),(R (R Z5683 u56 56) u120 120),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6562 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z920 86),(R Z5085 u78 78),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1962,(R Z5984 u88 88),Z1962,Z1962⟩,⟨Z2668,(R (R Z6992 u92 92) u94 94),Z2668,Z2668⟩⟩,⟨⟨Z192,Z4092,Z192,Z192⟩,⟨(R u86 Z1140 86),(R (R Z5288 u56 56) u120 120),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2090,(R Z6188 u88 88),Z2090,Z2090⟩,⟨Z2976,(R Z7448 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z369,(R (R Z4696 u56 56) u120 120),Z369,Z369⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5519 u87 87) u126 126),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2271 107),(R Z6414 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3265 64),(R Z7779 u94 94),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z573,(R (R Z4900 u56 56) u120 120),Z573,Z573⟩,⟨Z1754,Z5729,Z1754,Z1754⟩,⟨(R u49 Z2500 49),Z6664,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z983 u87 87),(R (R (R Z5123 u56 56) u78 78) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1985,Z6020,Z1985,Z1985⟩,⟨(R u113 Z2713 113),(R (R Z7109 u88 88) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4224,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1169 u31 31),(R (R Z5338 u87 87) u126 126),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2174,Z6228,Z2174,Z2174⟩,⟨(R u107 Z3035 107),(R Z7509 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4761 u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u95 Z1404 95),(R (R (R (R Z5582 u56 56) u87 87) u120 120) u126 126),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u109 Z2314 109),(R (R Z6454 u88 88) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩,⟨⟨(R u45 Z622 45),(R Z4935 u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1819 107),(R (R Z5807 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R Z6739 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1000,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1000,Z1000⟩,⟨Z2018,Z6096,Z2018,Z2018⟩,⟨(R (R Z2781 u120 120) u126 126),Z7200,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u86 Z289 86),Z4448,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1281,Z5368,Z1281,Z1281⟩,⟨(R u43 Z2213 43),Z6334,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7600 u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z477,(R (R Z4795 u56 56) u120 120),Z477,Z477⟩,⟨Z1474,(R (R Z5639 u56 56) u120 120),Z1474,Z1474⟩,⟨(R u45 Z2333 45),(R Z6496 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3415⟩,⟨⟨Z724,Z4988,Z724,Z724⟩,⟨Z1869,(R (R Z5839 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u113 Z2553 113),Z6812,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3688,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1924 109),Z5875,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),(R Z6892 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z175,Z4008,Z175,Z175⟩,⟨Z1062,(R (R Z5233 u87 87) u126 126),Z1062,Z1062⟩,⟨Z2058,Z6152,Z2058,Z2058⟩,⟨Z2942,(R Z7402 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z350 u87 87),Z4552,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1321,(R Z5410 u126 126),Z1321,Z1321⟩,⟨(R u43 Z2243 43),Z6386,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3174 64),(R Z7700 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4855 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u96 (R u95 Z1604 95) 96),(R (R Z5698 u56 56) u120 120),(R u96 (R u95 Z1604 95) 96),(R u96 (R u95 Z1604 95) 96)⟩,⟨Z2435,(R Z6578 u94 94),Z2435,Z2435⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨(R u86 Z926 86),(R (R Z5103 u78 78) u87 87),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1969,(R Z5994 u94 94),Z1969,Z1969⟩,⟨(R Z2675 u120 120),(R Z7004 u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4116 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u86 Z1145 86) u88 88) u94 94),(R (R Z5303 u56 56) u120 120),(R (R (R u86 Z1145 86) u88 88) u94 94),(R (R (R u86 Z1145 86) u88 88) u94 94)⟩,⟨(R Z2098 u120 120),(R Z6196 u92 92),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2992,(R Z7455 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4714 u56 56) u120 120) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (R Z5538 u56 56) u87 87) u120 120),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2276 107),Z6426,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),(R Z7787 u94 94),(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4905 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1772,(R Z5736 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z988 u87 87),(R Z5133 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1989,Z6048,Z1989,Z1989⟩,⟨(R u113 Z2720 113),(R (R Z7128 u92 92) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z258,(R (R Z4240 u56 56) u120 120),Z258,Z258⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),Z5347,(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨Z2178,Z6300,Z2178,Z2178⟩,⟨(R u107 Z3044 107),(R Z7529 u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4770 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1417,Z5587,Z1417,Z1417⟩,⟨(R u109 Z2319 109),(R (R Z6459 u88 88) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3372⟩,⟨⟨(R u45 Z634 45),Z4944,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1837,(R Z5814 u126 126),Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z6779,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1004,Z1004⟩,⟨Z2026,Z6112,Z2026,Z2026⟩,⟨(R Z2808 u56 56),(R Z7217 u92 92),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z304,Z4492,Z304,Z304⟩,⟨Z1304,Z5385,Z1304,Z1304⟩,⟨(R u43 Z2224 43),Z6350,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3105,(R (R Z7633 u88 88) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z484,(R Z4813 u87 87),Z484,Z484⟩,⟨(R u95 Z1503 95),(R (R Z5647 u56 56) u120 120),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 Z2337 45),Z6514,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3433⟩,⟨⟨(R (R Z749 u16 16) u31 31),Z5007,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1877,(R (R Z5849 u56 56) u120 120),Z1877,Z1877⟩,⟨(R u113 Z2557 113),(R Z6824 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5074 u78 78) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1939,Z5960,Z1939,Z1939⟩,⟨(R Z2649 u56 56),Z6911,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z184,(R (R Z4036 u56 56) u120 120),Z184,Z184⟩,⟨(R Z1067 u22 22),Z5247,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2067,Z6164,Z2067,Z2067⟩,⟨Z2959,(R Z7429 u88 88),Z2959,Z2959⟩⟩,⟨⟨Z354,Z4626,Z354,Z354⟩,⟨Z1325,(R (R Z5414 u56 56) u120 120),Z1325,Z1325⟩,⟨(R u43 Z2247 43),Z6394,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3211,(R (R Z7735 u92 92) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4879 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u95 (R Z1624 u87 87) 95),(R (R Z5704 u56 56) u120 120),(R u95 (R Z1624 u87 87) 95),(R u95 (R Z1624 u87 87) 95)⟩,⟨(R Z2482 u128 128),(R Z6588 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R (R Z5108 u78 78) u87 87),Z941,Z941⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨(R Z2680 u120 120),Z7042,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4172 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1152,(R (R Z5309 u56 56) u120 120),Z1152,Z1152⟩,⟨Z2102,Z6210,Z2102,Z2102⟩,⟨(R Z2997 u126 126),(R Z7459 u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4733 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1381 u31 31),(R (R (R Z5562 u56 56) u87 87) u120 120),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u45 Z2300 45),Z6434,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3320,(R Z7794 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z592 80),(R Z4915 u78 78),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1779,(R (R Z5747 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u113 Z2511 113),Z6696,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,(R Z5143 u78 78),Z992,Z992⟩,⟨Z1993,Z6060,Z1993,Z1993⟩,⟨Z2734,(R Z7140 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R Z271 u22 22),Z4268,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),Z5351,(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨Z2200,(R Z6312 u92 92),Z2200,Z2200⟩,⟨(R u64 Z3063 64),(R Z7535 u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4782 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1427,(R (R Z5604 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u109 Z2323 109),(R Z6470 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3378⟩,⟨⟨Z679,(R Z4950 u126 126),Z679,Z679⟩,⟨Z1850,(R Z5826 u126 126),Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z6787,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3585⟩⟩,⟨⟨⟨Z146,Z3882,Z146,Z146⟩,⟨Z1008,(R (R Z5192 u78 78) u126 126),Z1008,Z1008⟩,⟨Z2041,Z6120,Z2041,Z2041⟩,⟨Z2830,(R (R Z7229 u88 88) u94 94),Z2830,Z2830⟩⟩,⟨⟨Z309,(R (R Z4498 u56 56) u120 120),Z309,Z309⟩,⟨Z1308,(R Z5395 u126 126),Z1308,Z1308⟩,⟨(R u107 Z2228 107),Z6358,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3143 109),(R (R Z7647 u88 88) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z500,(R (R (R Z4822 u56 56) u87 87) u120 120),Z500,Z500⟩,⟨(R u95 Z1507 95),Z5654,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2357 109),(R (R Z6536 u92 92) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3454⟩,⟨⟨(R u95 Z764 95),(R (R Z5025 u56 56) u120 120),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1882,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1882,Z1882⟩,⟨(R u49 Z2579 49),(R Z6842 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z905 u22 22),(R Z5081 u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1950,Z5974,Z1950,Z1950⟩,⟨(R Z2654 u56 56),(R Z6962 u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z188,Z4074,Z188,Z188⟩,⟨(R Z1094 u87 87),Z5263,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2080,Z6180,Z2080,Z2080⟩,⟨Z2970,Z7441,Z2970,Z2970⟩⟩,⟨⟨Z360,(R (R Z4660 u56 56) u120 120),Z360,Z360⟩,⟨Z1341,(R Z5509 u87 87),Z1341,Z1341⟩,⟨(R u43 Z2251 43),Z6406,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u95 Z3250 95),(R (R Z7739 u92 92) u94 94),(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4894 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5721 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2494 49),(R Z6596 u94 94),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z960,(R (R Z5114 u78 78) u87 87),Z960,Z960⟩,⟨Z1981,Z6012,Z1981,Z1981⟩,⟨(R u49 Z2688 49),(R Z7086 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4189,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1160,(R Z5332 u87 87),Z1160,Z1160⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6220,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3018 43),(R (R Z7502 u88 88) u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4749 u126 126),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u95 Z1397 95),(R (R (R Z5573 u56 56) u87 87) u120 120),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u45 Z2310 45),Z6442,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3325⟩,⟨⟨(R u80 Z604 80),(R Z4923 u87 87),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1784,(R Z5752 u126 126),Z1784,Z1784⟩,⟨(R u113 Z2516 113),Z6735,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z996,(R (R Z5163 u78 78) u126 126),Z996,Z996⟩,⟨Z2006,Z6076,Z2006,Z2006⟩,⟨(R Z2759 u22 22),(R Z7192 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z277,(R (R (R Z4406 u56 56) u87 87) u120 120),Z277,Z277⟩,⟨Z1275,(R Z5361 u126 126),Z1275,Z1275⟩,⟨Z2204,Z6324,Z2204,Z2204⟩,⟨Z3080,(R Z7579 u94 94),Z3080,Z3080⟩⟩,⟨⟨Z466,Z4791,Z466,Z466⟩,⟨(R Z1435 u32 32),(R (R Z5628 u56 56) u120 120),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u109 Z2328 109),(R Z6482 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3390⟩,⟨⟨(R Z693 u16 16),(R Z4976 u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1859,(R (R (R Z5833 u56 56) u120 120) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R Z6797 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3595⟩⟩,⟨⟨⟨Z160,Z3889,Z160,Z160⟩,⟨Z1025,Z5201,Z1025,Z1025⟩,⟨Z2047,(R Z6130 u92 92),Z2047,Z2047⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7248 u92 92) u94 94),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z320,Z4520,Z320,Z320⟩,⟨Z1312,(R Z5401 u126 126),Z1312,Z1312⟩,⟨(R u107 Z2233 107),(R Z6366 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3151 109),(R (R Z7655 u88 88) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z507 u78 78),Z4829,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1529,(R (R Z5659 u56 56) u120 120),Z1529,Z1529⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6554 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3460⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R (R Z5047 u56 56) u120 120),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1886,(R (R (R Z5864 u56 56) u120 120) u126 126),Z1886,Z1886⟩,⟨(R u113 Z2602 113),(R Z6852 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 (R Z825 u78 78) 80),(R Z5054 u126 126),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨(R u45 Z1892 45),(R (R Z5870 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),Z6870,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z165,Z3985,Z165,Z165⟩,⟨(R (R Z1040 u88 88) u92 92),Z5207,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2053,(R Z6136 u94 94),Z2053,Z2053⟩,⟨(R u113 Z2924 113),Z7280,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4538 u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1318,Z5407,Z1318,Z1318⟩,⟨(R u107 Z2238 107),Z6380,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3169 64),(R Z7691 u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u43 Z516 43),Z4846,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u96 (R u95 Z1599 95) 96),(R Z5685 u126 126),(R u96 (R u95 Z1599 95) 96),(R u96 (R u95 Z1599 95) 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6564 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z921 86),(R (R Z5086 u78 78) u126 126),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1965,Z5986,Z1965,Z1965⟩,⟨Z2669,(R Z6995 u92 92),Z2669,Z2669⟩⟩,⟨⟨Z193,Z4100,Z193,Z193⟩,⟨(R (R (R u86 Z1142 86) u88 88) u94 94),(R (R Z5294 u56 56) u120 120),(R (R (R u86 Z1142 86) u88 88) u94 94),(R (R (R u86 Z1142 86) u88 88) u94 94)⟩,⟨Z2093,Z6190,Z2093,Z2093⟩,⟨Z2986,(R Z7450 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z372,(R Z4702 u126 126),Z372,Z372⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5521 u87 87),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2272 107),(R Z6416 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3267 64),(R Z7782 u94 94),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z579,(R Z4901 u126 126),Z579,Z579⟩,⟨Z1755,(R Z5730 u126 126),Z1755,Z1755⟩,⟨(R u49 Z2502 49),Z6674,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z984 u87 87),(R (R Z5125 u78 78) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1986,Z6032,Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R Z7115 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z4227,Z244,Z244⟩,⟨(R Z1173 u31 31),(R Z5339 u87 87),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2175,Z6294,Z2175,Z2175⟩,⟨(R u107 Z3037 107),(R Z7512 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4764 u56 56) u78 78) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1410 u92 92),(R (R (R Z5583 u56 56) u87 87) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z6456 u88 88) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3353⟩,⟨⟨(R u45 Z625 45),(R Z4938 u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1827 107),(R (R Z5811 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,Z6742,Z2522,Z2522⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,(R (R Z5181 u78 78) u126 126),Z1001,Z1001⟩,⟨Z2020,Z6102,Z2020,Z2020⟩,⟨Z2787,Z7202,Z2787,Z2787⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4454 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1283,(R (R Z5369 u56 56) u120 120),Z1283,Z1283⟩,⟨(R u43 Z2214 43),Z6336,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3102 u92 92),(R Z7601 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z478,Z4796,Z478,Z478⟩,⟨Z1475,(R (R Z5643 u56 56) u120 120),Z1475,Z1475⟩,⟨(R u45 Z2334 45),(R Z6498 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3417⟩,⟨⟨(R Z746 u16 16),(R Z4989 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1873,(R Z5841 u126 126),Z1873,Z1873⟩,⟨(R u113 Z2554 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1925 109),Z5886,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,Z6902,Z2626,Z2626⟩⟩,⟨⟨Z177,Z4016,Z177,Z177⟩,⟨(R Z1063 u22 22),(R (R Z5243 u56 56) u120 120),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z2060,Z6156,Z2060,Z2060⟩,⟨Z2946,Z7406,Z2946,Z2946⟩⟩,⟨⟨(R Z351 u87 87),Z4592,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1322,Z5411,Z1322,Z1322⟩,⟨(R u43 Z2244 43),Z6388,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3176,(R Z7702 u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u43 Z531 43),(R Z4857 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 (R u95 Z1605 95) 96),(R Z5700 u126 126),(R u96 (R u95 Z1605 95) 96),(R u96 (R u95 Z1605 95) 96)⟩,⟨(R Z2457 u16 16),(R Z6582 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z927 86),(R (R Z5104 u78 78) u87 87),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1970,(R Z5996 u94 94),Z1970,Z1970⟩,⟨(R Z2676 u120 120),(R Z7005 u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4124 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u86 Z1147 86) u88 88) u94 94),(R Z5305 u126 126),(R (R (R u86 Z1147 86) u88 88) u94 94),(R (R (R u86 Z1147 86) u88 88) u94 94)⟩,⟨(R Z2099 u120 120),(R Z6198 u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2993 u126 126),(R Z7456 u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4716 u56 56) u120 120) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1360,(R Z5539 u87 87),Z1360,Z1360⟩,⟨(R u107 Z2277 107),Z6428,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(R Z7788 u94 94),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨Z589,(R (R Z4907 u78 78) u87 87),Z589,Z589⟩,⟨Z1774,(R (R Z5739 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z6682,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3814,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R (R (R Z5134 u56 56) u78 78) u120 120),Z989,Z989⟩,⟨Z1990,Z6050,Z1990,Z1990⟩,⟨(R u113 Z2725 113),(R Z7131 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z262,(R Z4248 u126 126),Z262,Z262⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R Z5348 u56 56) u120 120),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2192,(R Z6304 u88 88),Z2192,Z2192⟩,⟨(R u107 Z3045 107),(R Z7532 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4771,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1421,(R (R Z5594 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u109 Z2320 109),(R (R Z6460 u88 88) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3373⟩,⟨⟨(R u109 Z663 109),Z4946,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1838,(R Z5816 u126 126),Z1838,Z1838⟩,⟨(R u49 Z2526 49),(R Z6781 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z1005,Z1005⟩,⟨Z2028,Z6114,Z2028,Z2028⟩,⟨(R Z2809 u56 56),(R Z7218 u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z306,Z4494,Z306,Z306⟩,⟨Z1305,(R (R Z5386 u56 56) u120 120),Z1305,Z1305⟩,⟨(R u43 Z2225 43),Z6352,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3108 45),(R (R Z7634 u88 88) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z485,(R Z4814 u87 87),Z485,Z485⟩,⟨(R u95 Z1504 95),(R (R (R Z5648 u56 56) u120 120) u126 126),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u45 Z2338 45),Z6518,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3434⟩,⟨⟨(R u80 Z752 80),(R (R Z5008 u56 56) u120 120),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1879,(R Z5850 u126 126),Z1879,Z1879⟩,⟨(R u113 Z2558 113),(R Z6830 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5076 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1943,Z5962,Z1943,Z1943⟩,⟨(R Z2650 u56 56),(R Z6937 u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z185,(R Z4044 u126 126),Z185,Z185⟩,⟨(R u86 Z1076 86),(R (R Z5254 u56 56) u120 120),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z2076,Z6174,Z2076,Z2076⟩,⟨Z2962,(R Z7434 u92 92),Z2962,Z2962⟩⟩,⟨⟨Z356,Z4628,Z356,Z356⟩,⟨Z1326,(R Z5415 u126 126),Z1326,Z1326⟩,⟨(R u43 Z2248 43),Z6396,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3213 64),(R (R Z7736 u92 92) u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4885 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5705 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6590 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z957,(R (R Z5109 u78 78) u87 87),Z957,Z957⟩,⟨Z1976,Z6007,Z1976,Z1976⟩,⟨Z2681,(R Z7044 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,(R Z5310 u126 126),Z1154,Z1154⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6214,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2998 u126 126),(R Z7489 u88 88),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z383,Z4735,Z383,Z383⟩,⟨(R Z1382 u31 31),(R (R Z5564 u87 87) u126 126),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u45 Z2301 45),Z6436,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3321,Z7840,Z3321,Z3321⟩⟩,⟨⟨Z593,(R (R (R Z4917 u56 56) u78 78) u120 120),Z593,Z593⟩,⟨Z1780,(R (R (R Z5748 u56 56) u120 120) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2512 113),(R Z6722 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3550⟩⟩,⟨⟨⟨Z87,Z3820,Z87,Z87⟩,⟨Z993,(R (R (R Z5144 u56 56) u78 78) u120 120),Z993,Z993⟩,⟨Z1994,(R Z6064 u92 92),Z1994,Z1994⟩,⟨(R (R Z2756 u22 22) u56 56),(R Z7141 u94 94),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R Z272 u22 22),Z4280,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1254,Z5352,Z1254,Z1254⟩,⟨Z2201,(R Z6314 u94 94),Z2201,Z2201⟩,⟨(R u64 Z3065 64),(R Z7536 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4785 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1429,(R Z5606 u126 126),Z1429,Z1429⟩,⟨(R u109 Z2324 109),(R Z6472 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3380⟩,⟨⟨Z688,Z4951,Z688,Z688⟩,⟨Z1852,(R (R Z5828 u56 56) u120 120),Z1852,Z1852⟩,⟨(R u49 Z2530 49),Z6788,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3587⟩⟩,⟨⟨⟨Z152,Z3883,Z152,Z152⟩,⟨Z1009,(R Z5194 u87 87),Z1009,Z1009⟩,⟨Z2043,(R Z6122 u88 88),Z2043,Z2043⟩,⟨(R Z2834 u120 120),(R Z7233 u88 88),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z310,(R (R Z4499 u56 56) u120 120),Z310,Z310⟩,⟨Z1309,Z5396,Z1309,Z1309⟩,⟨(R u107 Z2229 107),(R Z6362 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3145 109),(R (R Z7648 u88 88) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z501,(R Z4823 u87 87),Z501,Z501⟩,⟨(R Z1517 u94 94),Z5655,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2360 109),(R Z6542 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3455⟩,⟨⟨(R u95 Z767 95),(R (R Z5032 u56 56) u120 120),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨Z1883,(R (R Z5859 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u49 Z2586 49),(R Z6849 u94 94),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z906 u22 22),(R Z5082 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1955,Z5976,Z1955,Z1955⟩,⟨Z2662,(R (R Z6973 u88 88) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z189,Z4076,Z189,Z189⟩,⟨(R u86 Z1127 86),(R (R Z5264 u56 56) u120 120),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2082,Z6182,Z2082,Z2082⟩,⟨Z2971,Z7442,Z2971,Z2971⟩⟩,⟨⟨Z363,Z4676,Z363,Z363⟩,⟨Z1342,(R Z5510 u87 87),Z1342,Z1342⟩,⟨(R u43 Z2252 43),Z6408,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u95 Z3252 95),(R Z7776 u94 94),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4896 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5723 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),Z6640,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z962,(R Z5115 u78 78),Z962,Z962⟩,⟨Z1982,Z6014,Z1982,Z1982⟩,⟨(R u49 Z2694 49),Z7092,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4198 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1161,(R Z5333 u87 87),Z1161,Z1161⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6222,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3028 107),(R (R Z7503 u88 88) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u80 Z390 80),(R Z4752 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u95 Z1398 95),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u45 Z2311 45),Z6444,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3327⟩,⟨⟨(R u80 Z609 80),Z4926,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u43 Z1789 43),(R (R Z5792 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z6736 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z997,(R (R (R Z5168 u56 56) u78 78) u120 120),Z997,Z997⟩,⟨Z2012,Z6080,Z2012,Z2012⟩,⟨(R (R Z2760 u22 22) u56 56),(R Z7193 u94 94),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R u86 Z283 86),(R (R (R Z4408 u56 56) u87 87) u120 120),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1276,Z5362,Z1276,Z1276⟩,⟨Z2205,Z6328,Z2205,Z2205⟩,⟨Z3092,(R (R Z7588 u92 92) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z471,Z4792,Z471,Z471⟩,⟨(R Z1439 u32 32),(R Z5630 u126 126),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u45 Z2330 45),(R Z6484 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3392⟩,⟨⟨(R Z694 u16 16),(R (R Z4977 u87 87) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1862,(R (R Z5834 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2550 113),Z6800,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3596⟩⟩,⟨⟨⟨Z161,Z3890,Z161,Z161⟩,⟨Z1031,Z5202,Z1031,Z1031⟩,⟨Z2048,(R Z6132 u92 92),Z2048,Z2048⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7251 u92 92),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z321,Z4524,Z321,Z321⟩,⟨Z1313,Z5402,Z1313,Z1313⟩,⟨(R u107 Z2234 107),(R Z6367 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3153 u126 126),(R (R Z7656 u88 88) u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4834 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1538,(R Z5661 u126 126),Z1538,Z1538⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6556 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3462⟩,⟨⟨(R u96 (R u80 Z820 80) 96),(R Z5049 u126 126),(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨Z1887,(R (R Z5865 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2603 113),(R Z6853 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30529 ok30529)
