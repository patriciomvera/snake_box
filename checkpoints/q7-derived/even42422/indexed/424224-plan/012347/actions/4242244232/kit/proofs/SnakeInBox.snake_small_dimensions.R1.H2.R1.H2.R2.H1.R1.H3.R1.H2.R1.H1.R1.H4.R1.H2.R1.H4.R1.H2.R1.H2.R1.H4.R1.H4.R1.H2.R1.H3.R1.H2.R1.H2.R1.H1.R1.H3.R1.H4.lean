import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s25757 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 221527) (lf 5637) (lf 5637)) (node (lf 18979) (lf 8953893374980120) (lf 18979) (lf 18979)) (node (lf 13150432353438) (lf 29972566024) (lf 13150432353438) (lf 13150432353438)) (node (lf 118375) (lf 25547589668) (lf 118375) (lf 118375))) (node (node (lf 4758337232222555140) (lf 26217568284) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5370334616419582986) (lf 17069842143260) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 5984586550283110412) (lf 16247770634278) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 66969319)) (node (node (lf 23529856647) (lf 15419384053818) (lf 23529856647) (lf 23529856647)) (node (lf 25681546895) (lf 17065011376168) (lf 25681546895) (lf 25681546895)) (node (lf 111303) (lf 8315212405953544) (lf 111303) (lf 111303)) (lf 65400553)) (node (node (lf 14430743) (lf 8738113142679568) (lf 14430743) (lf 14430743)) (node (lf 64843443) (lf 8952247865622580) (lf 64843443) (lf 64843443)) (node (lf 32815701) (lf 12253578945550) (lf 32815701) (lf 32815701)) (lf 210207))) (node (node (node (lf 75403) (lf 203117) (lf 75403) (lf 75403)) (node (lf 24337795717) (lf 22581104668) (lf 24337795717) (lf 24337795717)) (node (lf 30789702341) (lf 14523737072652) (lf 30789702341) (lf 30789702341)) (node (lf 16267907625) (lf 15966584492070) (lf 16267907625) (lf 16267907625))) (node (node (lf 3938827) (lf 33337176092) (lf 3938827) (lf 3938827)) (node (lf 11818533) (lf 6344753068134430) (lf 11818533) (lf 11818533)) (node (lf 6020121941324106766) (lf 31197061224) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32005804208)) (node (node (lf 18702439554060) (lf 27700033614) (lf 18702439554060) (lf 18702439554060)) (node (lf 46486161) (lf 8738529217639468) (lf 46486161) (lf 46486161)) (node (lf 31765077) (lf 8601222870259720) (lf 31765077) (lf 31765077)) (lf 32828013)) (node (node (lf 19253271211016) (lf 8740312165951504) (lf 19253271211016) (lf 19253271211016)) (node (lf 65360537) (lf 17479207811126) (lf 65360537) (lf 65360537)) (node (lf 114335) (lf 11703824700436) (lf 114335) (lf 114335)) (lf 197931))) (node (node (node (lf 37032581) (lf 210303) (lf 37032581) (lf 37032581)) (node (lf 5299825684776764422) (lf 23386414108) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 14114132549) (lf 14522663851022) (lf 14114132549) (lf 14114132549)) (node (lf 29153899) (lf 26352853060) (lf 29153899) (lf 29153899))) (node (node (lf 10346576397) (lf 21918971934) (lf 10346576397) (lf 10346576397)) (node (lf 23801973389) (lf 13765134290974) (lf 23801973389) (lf 23801973389)) (node (lf 13040393745) (lf 31730751568) (lf 13040393745) (lf 13040393745)) (lf 6705727369736923188)) (node (node (lf 12116140825736) (lf 34134097020) (lf 12116140825736) (lf 12116140825736)) (node (lf 8527149196461202) (lf 17477865633836) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 56988313) (lf 16239308101644) (lf 56988313) (lf 56988313)) (lf 64121)) (node (node (lf 41760395) (lf 14588952197144) (lf 41760395) (lf 41760395)) (node (lf 33737762475) (lf 14595405162568) (lf 33737762475) (lf 33737762475)) (node (lf 124645) (lf 15964972306468) (lf 124645) (lf 124645)) (lf 219447))) (node (node (node (lf 37556871) (lf 17480957361168) (lf 37556871) (lf 37556871)) (node (lf 31317118629) (lf 17479207775260) (lf 31317118629) (lf 31317118629)) (node (lf 104011) (lf 58548384) (lf 104011) (lf 104011)) (lf 12814616116631596)) (node (node (lf 10607664651) (lf 13425309676596) (lf 10607664651) (lf 10607664651)) (node (lf 20768058266638) (lf 7260372725164072) (lf 20768058266638) (lf 20768058266638)) (node (lf 32939281045) (lf 23664332808) (lf 32939281045) (lf 32939281045)) (lf 31780407)) (node (node (lf 4973805503337735172) (lf 7469963909544976) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 32930883237) (lf 17478134069294) (lf 32930883237) (lf 32930883237)) (node (lf 114379) (lf 16791211403276) (lf 114379) (lf 114379)) (lf 211217)) (node (node (lf 21381328527) (lf 7893689279997976) (lf 21381328527) (lf 21381328527)) (node (lf 27165) (lf 15420844195918) (lf 27165) (lf 27165)) (node (lf 28625477) (lf 46219344) (lf 28625477) (lf 28625477)) (lf 212301)))) (node (node (node (node (lf 9739) (lf 207763) (lf 9739) (lf 9739)) (node (lf 84643) (lf 12528165338140) (lf 84643) (lf 84643)) (node (lf 17480430476446) (lf 28355633160) (lf 17480430476446) (lf 17480430476446)) (node (lf 27037223) (lf 16791217694756) (lf 27037223) (lf 27037223))) (node (node (lf 20573393541) (lf 26220194844) (lf 20573393541) (lf 20573393541)) (node (lf 25144679083) (lf 17070110579740) (lf 25144679083) (lf 25144679083)) (node (lf 29715958413) (lf 29980447786) (lf 29715958413) (lf 29715958413)) (lf 66969263)) (node (node (lf 6132957785691270) (lf 14045667956808) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8386960926004390) (lf 6415948325611564) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 126675) (lf 12250341467144) (lf 126675) (lf 126675)) (lf 32831035)) (node (node (lf 40185479) (lf 7471888054907920) (lf 40185479) (lf 40185479)) (node (lf 48058007) (lf 7894105623393334) (lf 48058007) (lf 48058007)) (node (lf 32815645) (lf 8314800894396430) (lf 32815645) (lf 32815645)) (lf 218399))) (node (node (node (lf 99987) (lf 205711) (lf 99987) (lf 99987)) (node (lf 30783392389) (lf 12804923349020) (lf 30783392389) (lf 30783392389)) (node (lf 8036082504795268) (lf 14526153000972) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 65393383) (lf 25547592746) (lf 65393383) (lf 65393383))) (node (node (lf 40704651) (lf 51181596) (lf 40704651) (lf 40704651)) (node (lf 28596779) (lf 8737565265909790) (lf 28596779) (lf 28596779)) (node (lf 32132404879) (lf 32804528244) (lf 32132404879) (lf 32132404879)) (lf 124531)) (node (node (lf 21647138445) (lf 17072537792608) (lf 21647138445) (lf 21647138445)) (node (lf 5514450355327091730) (lf 13767013339180) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 25473561) (lf 13075796204556) (lf 25473561) (lf 25473561)) (lf 34291441343)) (node (node (lf 21649238665) (lf 15412522696720) (lf 21649238665) (lf 21649238665)) (node (lf 33333792920) (lf 7895892866672698) (lf 33333792920) (lf 33333792920)) (node (lf 30257297624) (lf 13490531108884) (lf 30257297624) (lf 30257297624)) (lf 208171))) (node (node (node (lf 39131781) (lf 219519) (lf 39131781) (lf 39131781)) (node (lf 8104385361822854) (lf 13768073439260) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 5912387943877872708) (lf 16797520160782) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62773995) (lf 8319481066606660) (lf 62773995) (lf 62773995))) (node (node (lf 27552717451) (lf 26216560680) (lf 27552717451) (lf 27552717451)) (node (lf 12117892221068) (lf 8951007962242078) (lf 12117892221068) (lf 12117892221068)) (node (lf 13040390673) (lf 11013942417416) (lf 13040390673) (lf 13040390673)) (lf 32947153589)) (node (node (lf 13383187) (lf 7469551592681488) (lf 13383187) (lf 13383187)) (node (lf 13919781) (lf 12805209093166) (lf 13919781) (lf 13919781)) (node (lf 47643) (lf 8174063136557068) (lf 47643) (lf 47643)) (lf 201987)) (node (node (lf 7612941) (lf 17475181230104) (lf 7612941) (lf 7612941)) (node (lf 17205419660442) (lf 8953899817431112) (lf 17205419660442) (lf 17205419660442)) (node (lf 124647) (lf 23665917990) (lf 124647) (lf 124647)) (lf 222127))) (node (node (node (lf 39657095) (lf 13424497027096) (lf 39657095) (lf 39657095)) (node (lf 61166247) (lf 14593515615260) (lf 61166247) (lf 61166247)) (node (lf 53843595) (lf 58540112) (lf 53843595) (lf 53843595)) (lf 62248621)) (node (node (lf 10615529999) (lf 17480966798388) (lf 10615529999) (lf 10615529999)) (node (lf 23802500751) (lf 7190416297325608) (lf 23802500751) (lf 23802500751)) (node (lf 8599858840176788) (lf 15964429144072) (lf 8599858840176788) (lf 8599858840176788)) (lf 66974455)) (node (node (lf 28635900563) (lf 6555857423192080) (lf 28635900563) (lf 28635900563)) (node (lf 64318101) (lf 8738530291381300) (lf 64318101) (lf 64318101)) (node (lf 128723) (lf 8176262159829004) (lf 128723) (lf 128723)) (lf 220433)) (node (node (lf 7824008820894862) (lf 7472851201331224) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 64029) (lf 15421649502292) (lf 64029) (lf 64029)) (node (lf 26511909) (lf 26348658756) (lf 26511909) (lf 26511909)) (lf 215375)))) (node (node (node (node (lf 71301) (lf 217441) (lf 71301) (lf 71301)) (node (lf 84517) (lf 21238922268) (lf 84517) (lf 84517)) (node (lf 104131) (lf 14519710525452) (lf 104131) (lf 104131)) (node (lf 61197991) (lf 15964957614116) (lf 61197991) (lf 61197991))) (node (node (lf 27022140041) (lf 27423184924) (lf 27022140041) (lf 27022140041)) (node (lf 31590276779) (lf 28486707228) (lf 31590276779) (lf 31590276779)) (node (lf 15145852569740) (lf 16246161070122) (lf 15145852569740) (lf 15145852569740)) (lf 34288279215)) (node (node (lf 7259959083474566) (lf 26886338632) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 23802501801) (lf 8738116900775980) (lf 23802501801) (lf 23802501801)) (node (lf 114327) (lf 13487292057608) (lf 114327) (lf 114327)) (lf 66975475)) (node (node (lf 41758343) (lf 13763255242768) (lf 41758343) (lf 41758343)) (node (lf 48065177) (lf 14043233425462) (lf 48065177) (lf 48065177)) (node (lf 30122813644) (lf 25547578382) (lf 30122813644) (lf 30122813644)) (lf 202021))) (node (node (node (lf 9703941) (lf 205173) (lf 9703941) (lf 9703941)) (node (lf 8034428933981316) (lf 23117977628) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 20746823) (lf 16247763818508) (lf 20746823) (lf 20746823)) (node (lf 65393381) (lf 16243342497834) (lf 65393381) (lf 65393381))) (node (node (lf 53288587) (lf 13423693290526) (lf 53288587) (lf 53288587)) (node (lf 14641547789) (lf 8737702704864286) (lf 14641547789) (lf 14641547789)) (node (lf 16385086166158) (lf 16795918985266) (lf 16385086166158) (lf 16385086166158)) (lf 64874163)) (node (node (lf 23798817423) (lf 30097326147) (lf 23798817423) (lf 23798817423)) (node (lf 32662973107) (lf 7895890987624492) (lf 32662973107) (lf 32662973107)) (node (lf 59093717) (lf 6906326220285964) (lf 59093717) (lf 59093717)) (lf 17557083503806)) (node (node (lf 56967833) (lf 17474107537424) (lf 56967833) (lf 56967833)) (node (lf 15492635) (lf 8952248670928954) (lf 15492635) (lf 15492635)) (node (lf 30257295520) (lf 25547581460) (lf 30257295520) (lf 30257295520)) (lf 220463))) (node (node (node (lf 51718789) (lf 13421542128656) (lf 51718789) (lf 51718789)) (node (lf 5513169417) (lf 15417347172380) (lf 5513169417) (lf 5513169417)) (node (lf 31325522569) (lf 29976766484) (lf 31325522569) (lf 31325522569)) (lf 62772939)) (node (node (lf 11839114384516) (lf 23128242220) (lf 11839114384516) (lf 11839114384516)) (node (lf 16241060825228) (lf 8952244912832542) (lf 16241060825228) (lf 16241060825228)) (node (lf 108227) (lf 8172413332232200) (lf 108227) (lf 108227)) (lf 32943483573)) (node (node (lf 7400970914441363) (lf 12388846811152) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 13912597) (lf 14179598638126) (lf 13912597) (lf 13912597)) (node (lf 38427) (lf 13079554315276) (lf 38427) (lf 38427)) (lf 209815)) (node (node (lf 19666394952726) (lf 7470652178059288) (lf 19666394952726) (lf 19666394952726)) (node (lf 30253) (lf 8741144852742220) (lf 30253) (lf 30253)) (node (lf 124611) (lf 12254925841450) (lf 124611) (lf 124611)) (lf 206149))) (node (node (node (lf 52252295) (lf 14044985595928) (lf 52252295) (lf 52252295)) (node (lf 44386953) (lf 17479744648220) (lf 44386953) (lf 44386953)) (node (lf 105037) (lf 32807665780) (lf 105037) (lf 105037)) (lf 16317982808236)) (node (node (lf 21378702983) (lf 14594749278262) (lf 21378702983) (lf 21378702983)) (node (lf 25682075279) (lf 8949634914874408) (lf 25682075279) (lf 25682075279)) (node (lf 42567) (lf 11288268785672) (lf 42567) (lf 42567)) (lf 64874167)) (node (node (lf 12389946041476) (lf 11564231970832) (lf 12389946041476) (lf 12389946041476)) (node (lf 21310432889878) (lf 8739767241971764) (lf 21310432889878) (lf 21310432889878)) (node (lf 128667) (lf 8389842295115788) (lf 128667) (lf 128667)) (lf 211225)) (node (node (lf 30241275537) (lf 14176645848088) (lf 30241275537) (lf 30241275537)) (node (lf 25684700831) (lf 17483234342996) (lf 25684700831) (lf 25684700831)) (node (lf 61196965) (lf 31717382224) (lf 61196965) (lf 61196965)) (lf 203089)))) (node (node (node (node (lf 71303) (lf 207203) (lf 71303) (lf 71303)) (node (lf 5263726381305709572) (lf 12804386476060) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 5840188786643076100) (lf 15346760174604) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64868007) (lf 12117488456742) (lf 64868007) (lf 64868007))) (node (node (lf 7048439726935172) (lf 28505319452) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8245123388097674) (lf 17484844941340) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 16247378249868) (lf 58555568) (lf 16247378249868) (lf 16247378249868)) (lf 62771889)) (node (node (lf 10876100109) (lf 14595960645708) (lf 10876100109) (lf 10876100109)) (node (lf 46489257) (lf 8738254339730476) (lf 46489257) (lf 46489257)) (node (lf 8670640303869078) (lf 16236078473224) (lf 8670640303869078) (lf 8670640303869078)) (lf 65918651)) (node (node (lf 78361) (lf 7473262444452880) (lf 78361) (lf 78361)) (node (lf 65367705) (lf 15417622970422) (lf 65367705) (lf 65367705)) (node (lf 48671) (lf 16380774112270) (lf 48671) (lf 48671)) (lf 197927))) (node (node (node (lf 18094597) (lf 215971) (lf 18094597) (lf 18094597)) (node (lf 13838868007) (lf 14042147085340) (lf 13838868007) (lf 13838868007)) (node (lf 60661447) (lf 15344344770574) (lf 60661447) (lf 60661447)) (node (lf 65393321) (lf 25548120114) (lf 65393321) (lf 65393321))) (node (node (lf 72205) (lf 13770109259806) (lf 72205) (lf 72205)) (node (lf 31856089771) (lf 8738115021727774) (lf 31856089771) (lf 31856089771)) (node (lf 13040393805) (lf 28371361860) (lf 13040393805) (lf 13040393805)) (lf 15733664309)) (node (node (lf 23798817417) (lf 33328789624) (lf 23798817417) (lf 23798817417)) (node (lf 32664022707) (lf 15416280793132) (lf 32664022707) (lf 32664022707)) (node (lf 59093705) (lf 11703822603276) (lf 59093705) (lf 59093705)) (lf 65149)) (node (node (lf 7616019) (lf 12802238986264) (lf 7616019) (lf 7616019)) (node (lf 25684698779) (lf 7473132521691208) (lf 25684698779) (lf 25684698779)) (node (lf 58947) (lf 11704364717092) (lf 58947) (lf 58947)) (lf 207155))) (node (node (node (lf 3936775) (lf 14044983498768) (lf 3936775) (lf 3936775)) (node (lf 20346478020616) (lf 12806265531420) (lf 20346478020616) (lf 20346478020616)) (node (lf 15969948371080) (lf 29973626916) (lf 15969948371080) (lf 15969948371080)) (lf 8812479994762410)) (node (node (lf 14041895736452) (lf 13770113454126) (lf 14041895736452) (lf 14041895736452)) (node (lf 14910510631) (lf 11842331105320) (lf 14910510631) (lf 14910510631)) (node (lf 15725791765) (lf 10188757149704) (lf 15725791765) (lf 15725791765)) (lf 16868812368052)) (node (node (lf 7121154581) (lf 15412515321872) (lf 7121154581) (lf 7121154581)) (node (lf 47539877) (lf 8741140826210350) (lf 47539877) (lf 47539877)) (node (lf 113363) (lf 25547577356) (lf 113363) (lf 113363)) (lf 198925)) (node (node (lf 21650814607) (lf 11840183621656) (lf 21650814607) (lf 21650814607)) (node (lf 32798261) (lf 17482160601164) (lf 32798261) (lf 32798261)) (node (lf 28627557) (lf 16240655521834) (lf 28627557) (lf 28627557)) (lf 214345))) (node (node (node (lf 9804456457) (lf 26212366360) (lf 9804456457) (lf 9804456457)) (node (lf 61170345) (lf 26876088348) (lf 61170345) (lf 61170345)) (node (lf 14649952781) (lf 16247770109988) (lf 14649952781) (lf 14649952781)) (lf 17074789935)) (node (node (lf 27829019279) (lf 17480967322678) (lf 27829019279) (lf 27829019279)) (node (lf 23533014671) (lf 14178793331752) (lf 23533014671) (lf 23533014671)) (node (lf 60951) (lf 12117480592392) (lf 60951) (lf 60951)) (lf 127609)) (node (node (lf 14592727393412) (lf 6556269740055568) (lf 14592727393412) (lf 14592727393412)) (node (lf 21318889917462) (lf 14180403944500) (lf 21318889917462) (lf 21318889917462)) (node (lf 25475661) (lf 10189562456078) (lf 25475661) (lf 25475661)) (lf 218393)) (node (node (lf 30107057304) (lf 8741137873420312) (lf 30107057304) (lf 30107057304)) (node (lf 34275686047) (lf 17488066181240) (lf 34275686047) (lf 34275686047)) (node (lf 64342725) (lf 12117487932452) (lf 64342725) (lf 64342725)) (lf 217429))))) (node (node (node (node (node (lf 34309) (lf 210267) (lf 34309) (lf 34309)) (node (lf 20003) (lf 17475181279256) (lf 20003) (lf 20003)) (node (lf 17480431529134) (lf 14522662278152) (lf 17480431529134) (lf 17480431529134)) (node (lf 29151847) (lf 23665352740) (lf 29151847) (lf 29151847))) (node (node (lf 20573393543) (lf 26218093596) (lf 20573393543) (lf 20573393543)) (node (lf 5372024291182269986) (lf 27412961308) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 31863445189) (lf 28366165034) (lf 31863445189) (lf 31863445189)) (lf 62770895)) (node (node (lf 27824823943) (lf 25007290426) (lf 27824823943) (lf 27824823943)) (node (lf 32128196263) (lf 17477328762920) (lf 32128196263) (lf 32128196263)) (node (lf 126681) (lf 25547575304) (lf 126681) (lf 126681)) (lf 65399529)) (node (node (lf 14433815) (lf 12388865697808) (lf 14433815) (lf 14433815)) (node (lf 50163367) (lf 17066621988916) (lf 50163367) (lf 50163367)) (node (lf 24422941) (lf 21512101902) (lf 24422941) (lf 24422941)) (lf 213279))) (node (node (node (lf 83595) (lf 204141) (lf 83595) (lf 83595)) (node (lf 30783394469) (lf 17477328719900) (lf 30783394469) (lf 30783394469)) (node (lf 30791801541) (lf 15348370793484) (lf 30791801541) (lf 30791801541)) (node (lf 12674634408839208) (lf 16378901355558) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 11278859) (lf 32523804) (lf 11278859) (lf 11278859)) (node (lf 6051088909) (lf 6555859302240286) (lf 6051088909) (lf 6051088909)) (node (lf 6020685853485732878) (lf 31730786412) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 62511280)) (node (node (lf 18702439554056) (lf 28496951380) (lf 18702439554056) (lf 18702439554056)) (node (lf 12186746441872) (lf 12804940657708) (lf 12186746441872) (lf 12186746441872)) (node (lf 23374361) (lf 5217064030575628) (lf 23374361) (lf 23374361)) (lf 130687)) (node (node (lf 19253271209992) (lf 14587888969744) (lf 19253271209992) (lf 19253271209992)) (node (lf 24474898584) (lf 13768892387386) (lf 24474898584) (lf 24474898584)) (node (lf 115297) (lf 23664338964) (lf 115297) (lf 115297)) (lf 199979))) (node (node (node (lf 39129733) (lf 211867) (lf 39129733) (lf 39129733)) (node (lf 24607806119) (lf 17478134029340) (lf 24607806119) (lf 24607806119)) (node (lf 10890807817) (lf 29976763406) (lf 10890807817) (lf 10890807817)) (node (lf 28628523) (lf 26356523076) (lf 28628523) (lf 28628523))) (node (node (lf 4829408839209325572) (lf 26213939230) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31856089765) (lf 14040012199966) (lf 31856089765) (lf 31856089765)) (node (lf 13040392777) (lf 16248993536104) (lf 13040392777) (lf 13040392777)) (lf 6705727163172169780)) (node (node (lf 12116140824712) (lf 34124396611) (lf 12116140824712) (lf 12116140824712)) (node (lf 8527424074368146) (lf 12392892229678) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 65385113) (lf 5992632050796556) (lf 65385113) (lf 65385113)) (lf 64097)) (node (node (lf 49102491) (lf 15413589063704) (lf 49102491) (lf 49102491)) (node (lf 13081846043802) (lf 8741144315871304) (lf 13081846043802) (lf 13081846043802)) (node (lf 117443) (lf 16239850215460) (lf 117443) (lf 117443)) (lf 203069))) (node (node (node (lf 39654023) (lf 26212317208) (lf 39654023) (lf 39654023)) (node (lf 46486183) (lf 13768878748700) (lf 46486183) (lf 46486183)) (node (lf 20748875) (lf 29977296946) (lf 20748875) (lf 20748875)) (lf 6561611424266754092)) (node (node (lf 10607664647) (lf 14594748753972) (lf 10607664647) (lf 10607664647)) (node (lf 20768058264590) (lf 12392086923304) (lf 20768058264590) (lf 20768058264590)) (node (lf 8600134121530564) (lf 25543381000) (lf 8600134121530564) (lf 8600134121530564)) (lf 31254071)) (node (node (lf 4974933052512019460) (lf 8736601314180112) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 32930883221) (lf 12531136490548) (lf 32930883221) (lf 32930883221)) (node (lf 128735) (lf 8175025209238540) (lf 128735) (lf 128735)) (lf 213265)) (node (node (lf 7821947101064334) (lf 12389939439640) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 64053) (lf 17070111649870) (lf 64053) (lf 64053)) (node (lf 28625445) (lf 31721603180) (lf 28625445) (lf 28625445)) (lf 216397)))) (node (node (node (node (lf 34315) (lf 211297) (lf 34315) (lf 34315)) (node (lf 85667) (lf 14039999593500) (lf 85667) (lf 85667)) (node (lf 35395) (lf 29966245896) (lf 35395) (lf 35395)) (node (lf 62771943) (lf 8597240898675748) (lf 62771943) (lf 62771943))) (node (node (lf 22720877189) (lf 25007256604) (lf 22720877189) (lf 22720877189)) (node (lf 31587130027) (lf 27681397788) (lf 31587130027) (lf 31587130027)) (node (lf 31863442061) (lf 14526160865322) (lf 31863442061) (lf 31863442061)) (lf 62758575)) (node (node (lf 7258857692533894) (lf 14183106911304) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8385998717799566) (lf 6556685815015468) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 108183) (lf 13494554494984) (lf 108183) (lf 108183)) (lf 33355379)) (node (node (lf 48050839) (lf 12801182561296) (lf 48050839) (lf 48050839)) (node (lf 25683650215) (lf 12806282834998) (lf 25683650215) (lf 25683650215)) (node (lf 59095765) (lf 12116945292302) (lf 59095765) (lf 59095765)) (lf 220447))) (node (node (node (lf 6836920372497540) (lf 218023) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6345029317903492) (lf 14591636559900) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 8036632260609156) (lf 15350786721804) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61198025) (lf 23666925610) (lf 61198025) (lf 61198025))) (node (node (lf 44898955) (lf 34134096924) (lf 44898955) (lf 44898955)) (node (lf 14641550861) (lf 11840988928030) (lf 14641550861) (lf 14641550861)) (node (lf 32132402831) (lf 32807673972) (lf 32132402831) (lf 32132402831)) (lf 30729779)) (node (node (lf 23794622093) (lf 17072546181216) (lf 23794622093) (lf 23794622093)) (node (lf 5516420955310679586) (lf 14041891248172) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 31765065) (lf 8172551308057612) (lf 31765065) (lf 31765065)) (lf 34290392767)) (node (node (lf 42283669) (lf 8952243033784336) (lf 42283669) (lf 42283669)) (node (lf 33333268632) (lf 14593526114362) (lf 33333268632) (lf 33333268632)) (node (lf 15491736383648) (lf 6274108103346196) (lf 15491736383648) (lf 15491736383648)) (lf 215343))) (node (node (node (lf 43326085) (lf 13420736819216) (lf 43326085) (lf 43326085)) (node (lf 8104935117636742) (lf 14042952394780) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5911824443228325896) (lf 29972572180) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65919723) (lf 16248963387472) (lf 65919723) (lf 65919723))) (node (node (lf 23257750149) (lf 17480963652648) (lf 23257750149) (lf 23257750149)) (node (lf 16241464267940) (lf 14589768017950) (lf 16241464267940) (lf 16241464267940)) (node (lf 11827525788405776) (lf 12113454045192) (lf 11827525788405776) (lf 11827525788405776)) (lf 33484557013)) (node (node (lf 47000211) (lf 10464720334864) (lf 47000211) (lf 47000211)) (node (lf 13919765) (lf 13767281774638) (lf 13919765) (lf 13919765)) (node (lf 48667) (lf 8314800625960972) (lf 48667) (lf 48667)) (lf 203659)) (node (node (lf 9998687764228108) (lf 6132958833949720) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17205014647962) (lf 17481623730248) (lf 17205014647962) (lf 17205014647962)) (node (lf 118467) (lf 25544966182) (lf 118467) (lf 118467)) (lf 198981))) (node (node (node (lf 43851399) (lf 13424765463576) (lf 43851399) (lf 43851399)) (node (lf 46486181) (lf 15418152481820) (lf 46486181) (lf 46486181)) (node (lf 61710027) (lf 31197053032) (lf 61710027) (lf 61710027)) (lf 62245581)) (node (node (lf 10615537167) (lf 13425310200886) (lf 10615537167) (lf 10615537167)) (node (lf 32124526251) (lf 7260785042027560) (lf 32124526251) (lf 32124526251)) (node (lf 8600133718083732) (lf 16789062871048) (lf 8600133718083732) (lf 8600133718083732)) (lf 65400551)) (node (node (lf 24333593221) (lf 7259544870211600) (lf 24333593221) (lf 24333593221)) (node (lf 32930876053) (lf 12806014399540) (lf 32930876053) (lf 32930876053)) (node (lf 108187) (lf 15961736388620) (lf 108187) (lf 108187)) (lf 198933)) (node (node (lf 7824008685366414) (lf 7895063669542936) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 13916701) (lf 8952252160589908) (lf 13916701) (lf 13916701)) (node (lf 62247653) (lf 15969267273796) (lf 62247653) (lf 62247653)) (lf 216399)))) (node (node (node (node (lf 75397) (lf 220075) (lf 75397) (lf 75397)) (node (lf 5262036981152760836) (lf 17475986537500) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 100933) (lf 15344344246284) (lf 100933) (lf 100933)) (node (lf 64872167) (lf 16239836569636) (lf 64872167) (lf 64872167))) (node (node (lf 5921439234722948) (lf 27431573532) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31590274699) (lf 17483234322460) (lf 31590274699) (lf 31590274699)) (node (lf 16245364197516) (lf 16383600024618) (lf 16245364197516) (lf 16245364197516)) (lf 8953285932850350)) (node (node (lf 7259959083209862) (lf 26894727240) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 23802501777) (lf 12392623794220) (lf 23802501777) (lf 23802501777)) (node (lf 126663) (lf 8176261622958088) (lf 126663) (lf 126663)) (lf 66975467)) (node (node (lf 48053911) (lf 7473125005498384) (lf 48053911) (lf 48053911)) (node (lf 65367733) (lf 14180672379958) (lf 65367733) (lf 65367733)) (node (lf 49759) (lf 23659585550) (lf 49759) (lf 49759)) (lf 204069))) (node (node (node (lf 18092549) (lf 207221) (lf 18092549) (lf 18092549)) (node (lf 8034429470852228) (lf 17477865592860) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 54366919) (lf 16385202773004) (lf 54366919) (lf 54366919)) (node (lf 61197001) (lf 8176266186360874) (lf 61197001) (lf 61197001))) (node (node (lf 44906123) (lf 12528863702046) (lf 44906123) (lf 44906123)) (node (lf 28596749) (lf 11978427882526) (lf 28596749) (lf 28596749)) (node (lf 16385086164110) (lf 31197068392) (lf 16385086164110) (lf 16385086164110)) (lf 8813030826419378)) (node (node (lf 21647137417) (lf 30115952736) (lf 21647137417) (lf 21647137417)) (node (lf 25146254995) (lf 14591647066156) (lf 25146254995) (lf 25146254995)) (node (lf 56994505) (lf 8172963624921100) (lf 56994505) (lf 56994505)) (lf 17556546632894)) (node (node (lf 56963721) (lf 11565283686424) (lf 56963721) (lf 56963721)) (node (lf 32273971) (lf 17067427295290) (lf 32273971) (lf 32273971)) (node (lf 52837) (lf 8597238751192084) (lf 52837) (lf 52837)) (lf 197939))) (node (node (node (lf 51726981) (lf 13424763366416) (lf 51726981) (lf 51726981)) (node (lf 14103629349) (lf 17066620905500) (lf 14103629349) (lf 14103629349)) (node (lf 31329718921) (lf 16246155302932) (lf 31329718921) (lf 31329718921)) (lf 62772907)) (node (node (lf 14038137640068) (lf 26217609260) (lf 14038137640068) (lf 14038137640068)) (node (lf 16241464264844) (lf 17063669198878) (lf 16241464264844) (lf 16241464264844)) (node (lf 124627) (lf 12113722481672) (lf 124627) (lf 124627)) (lf 17075377129684)) (node (node (lf 76309) (lf 12801165244432) (lf 76309) (lf 76309)) (node (lf 30698021) (lf 8951010109725742) (lf 30698021) (lf 30698021)) (node (lf 63003) (lf 11701122520076) (lf 63003) (lf 63003)) (lf 220075)) (node (node (lf 19666394952718) (lf 11565305712664) (lf 19666394952718) (lf 19666394952718)) (node (lf 30237) (lf 15420575760460) (lf 30237) (lf 30237)) (node (lf 124579) (lf 13491876431914) (lf 124579) (lf 124579)) (lf 209221))) (node (node (node (lf 6977933276680327) (lf 14594741413912) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 61166245) (lf 14595394670620) (lf 61166245) (lf 61166245)) (node (lf 14651005509) (lf 14522669618212) (lf 14651005509) (lf 14651005509)) (lf 122479)) (node (node (lf 27821153927) (lf 15417633194038) (lf 27821153927) (lf 27821153927)) (node (lf 32128197295) (lf 7472853348814888) (lf 32128197295) (lf 32128197295)) (node (lf 42519) (lf 8314800089090056) (lf 42519) (lf 42519)) (lf 66973415)) (node (node (lf 14588969297028) (lf 6133919832889360) (lf 14588969297028) (lf 14588969297028)) (node (lf 21318889923622) (lf 14042964990004) (lf 21318889923622) (lf 21318889923622)) (node (lf 8811378329097370) (lf 8600948529221644) (lf 8811378329097370) (lf 8811378329097370)) (lf 213273)) (node (node (lf 30241272465) (lf 7895888303269912) (lf 30241272465) (lf 30241272465)) (node (lf 34275686071) (lf 17072527568992) (lf 34275686071) (lf 34275686071)) (node (lf 64346853) (lf 16248977021032) (lf 64346853) (lf 64346853)) (lf 211285)))) (node (node (node (node (lf 75399) (lf 201065) (lf 75399) (lf 75399)) (node (lf 24338846373) (lf 13766462820380) (lf 24338846373) (lf 24338846373)) (node (lf 5840189336398889988) (lf 14522663326732) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 60657319) (lf 12255732720678) (lf 60657319) (lf 60657319))) (node (node (lf 7048439728771718) (lf 30107549724) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8245948021818506) (lf 33318563868) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 106063) (lf 28371411012) (lf 106063) (lf 106063)) (lf 62247601)) (node (node (lf 10876100105) (lf 27431598156) (lf 10876100105) (lf 10876100105)) (node (lf 46489233) (lf 12530062748716) (lf 46489233) (lf 46489233)) (node (lf 111193) (lf 16373517950984) (lf 111193) (lf 111193)) (lf 32828013)) (node (node (lf 19244814706696) (lf 8739899849088016) (lf 19244814706696) (lf 19244814706696)) (node (lf 47534745) (lf 8952248134058038) (lf 47534745) (lf 47534745)) (node (lf 115423) (lf 13488097363982) (lf 115423) (lf 115423)) (lf 200999))) (node (node (node (lf 9710085) (lf 199555) (lf 9710085) (lf 9710085)) (node (lf 5298136284355380230) (lf 14179586563100) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 54365831) (lf 29972569102) (lf 54365831) (lf 54365831)) (node (lf 61182633) (lf 26356572228) (lf 61182633) (lf 61182633))) (node (node (lf 10339228165) (lf 14044987168798) (lf 10339228165) (lf 10339228165)) (node (lf 23264578189) (lf 12390744746014) (lf 23264578189) (lf 23264578189)) (node (lf 10892384785) (lf 16246167885892) (lf 10892384785) (lf 10892384785)) (lf 16271059509)) (node (node (lf 11014615144584) (lf 33318563907) (lf 11014615144584) (lf 11014615144584)) (node (lf 32664020627) (lf 8952246791880748) (lf 32664020627) (lf 32664020627)) (node (lf 65389273) (lf 23664334860) (lf 65389273) (lf 65389273)) (lf 33354337)) (node (node (lf 7616011) (lf 13764315330584) (lf 7616011) (lf 7616011)) (node (lf 33738815155) (lf 14045649344584) (lf 33738815155) (lf 33738815155)) (node (lf 6381115388755739682) (lf 23665393700) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 210231))) (node (node (node (lf 10228231) (lf 15415078076432) (lf 10228231) (lf 10228231)) (node (lf 20354934524936) (lf 15417615608860) (lf 20354934524936) (lf 20354934524936)) (node (lf 8177644761352328) (lf 29974151206) (lf 8177644761352328) (lf 8177644761352328)) (lf 121453)) (node (node (lf 14041896524420) (lf 14044991363118) (lf 14041896524420) (lf 14041896524420)) (node (lf 14910510607) (lf 11979770059816) (lf 14910510607) (lf 14910510607)) (node (lf 6128983214411523140) (lf 11291504691208) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 17075373451444)) (node (node (lf 11416121877) (lf 17061789054992) (lf 11416121877) (lf 11416121877)) (node (lf 47539861) (lf 15416549228590) (lf 47539861) (lf 47539861)) (node (lf 113355) (lf 23659061260) (lf 113355) (lf 113355)) (lf 203021)) (node (node (lf 25677872795) (lf 8948670694709272) (lf 25677872795) (lf 25677872795)) (node (lf 32798253) (lf 8740320487450702) (lf 32798253) (lf 32798253)) (node (lf 30724709) (lf 16790411339818) (lf 30724709) (lf 30724709)) (lf 216393))) (node (node (node (lf 9808650761) (lf 17480959458328) (lf 9808650761) (lf 9808650761)) (node (lf 61166217) (lf 17481623703580) (lf 61166217) (lf 61166217)) (node (lf 5984586550283113540) (lf 14522670142502) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 66969323)) (node (node (lf 23529856651) (lf 13770116599866) (lf 23529856651) (lf 23529856651)) (node (lf 25681548943) (lf 14591110195240) (lf 25681548943) (lf 25681548943)) (node (lf 6165082517612825622) (lf 6907837511914504) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 31780469)) (node (node (lf 14592728181380) (lf 7471063421180944) (lf 14592728181380) (lf 14592728181380)) (node (lf 50163379) (lf 14592720807988) (lf 50163379) (lf 50163379)) (node (lf 32817757) (lf 11291506264078) (lf 32817757) (lf 32817757)) (lf 220441)) (node (node (lf 30107057296) (lf 15413596438552) (lf 30107057296) (lf 30107057296)) (node (lf 34275684015) (lf 9639002118152) (lf 34275684015) (lf 34275684015)) (node (lf 64342693) (lf 11704343745572) (lf 64342693) (lf 64342693)) (lf 221525))))) (node (node (node (node (node (lf 5639) (lf 212315) (lf 5639) (lf 5639)) (node (lf 22051) (lf 11978407427100) (lf 22051) (lf 22051)) (node (lf 17480431529118) (lf 29976760328) (lf 17480431529118) (lf 17480431529118)) (node (lf 27577895) (lf 15966583967780) (lf 27577895) (lf 27577895))) (node (node (lf 22720877191) (lf 24201947164) (lf 22720877191) (lf 22720877191)) (node (lf 5372023466279846922) (lf 17482160576540) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31863445133) (lf 29976777770) (lf 31863445133) (lf 31863445133)) (lf 62770863)) (node (node (lf 27829018247) (lf 26221279290) (lf 27829018247) (lf 27829018247)) (node (lf 32128196239) (lf 7259960945171500) (lf 32128196239) (lf 32128196239)) (node (lf 111255) (lf 23658012680) (lf 111255) (lf 111255)) (lf 65399513)) (node (node (lf 40185491) (lf 7471613176998928) (lf 40185491) (lf 40185491)) (node (lf 50163351) (lf 8953897133076532) (lf 50163351) (lf 50163351)) (node (lf 32815693) (lf 16376747580430) (lf 32815693) (lf 32815693)) (lf 215327))) (node (node (node (lf 99979) (lf 207213) (lf 99979) (lf 99979)) (node (lf 24338844293) (lf 11980286482460) (lf 24338844293) (lf 24338844293)) (node (lf 8036632798268098) (lf 28369819660) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 12673603213496360) (lf 16791218219046) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 11279883) (lf 42792988) (lf 11279883) (lf 11279883)) (node (lf 14641550885) (lf 11566111019038) (lf 14641550885) (lf 14641550885)) (node (lf 6020685853485730830) (lf 31733932140) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 62509232)) (node (node (lf 18702439553032) (lf 28505339988) (lf 18702439553032) (lf 18702439553032)) (node (lf 91699) (lf 7472853885685804) (lf 91699) (lf 91699)) (node (lf 25473609) (lf 5780013988191244) (lf 25473609) (lf 25473609)) (lf 33355375)) (node (node (lf 42283671) (lf 8951418400057360) (lf 42283671) (lf 42283671)) (node (lf 33333799080) (lf 14043770296378) (lf 33333799080) (lf 33333799080)) (node (lf 12391577405141072) (lf 12253580518420) (lf 12391577405141072) (lf 12391577405141072)) (lf 203051))) (node (node (node (lf 43324037) (lf 215423) (lf 43324037) (lf 43324037)) (node (lf 6415535501558918) (lf 12531118139420) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 14112033289) (lf 15348371317774) (lf 14112033289) (lf 14112033289)) (node (lf 29152843) (lf 15969275138116) (lf 29152843) (lf 29152843))) (node (node (lf 4830535840238408708) (lf 17480961031198) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 31856089741) (lf 8739901728136222) (lf 31856089741) (lf 31856089741)) (node (lf 10891858449) (lf 16799283079276) (lf 10891858449) (lf 10891858449)) (lf 33484564181)) (node (node (lf 75283) (lf 34142485628) (lf 75283) (lf 75283)) (node (lf 8527424342803602) (lf 12530331184174) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8741146621743256) (lf 12116676331532) (lf 8741146621743256) (lf 8741146621743256)) (lf 62049)) (node (node (lf 49100435) (lf 17062862796824) (lf 49100435) (lf 49100435)) (node (lf 17205419664554) (lf 15420038889544) (lf 17205419664554) (lf 17205419664554)) (node (lf 117411) (lf 16377289169956) (lf 117411) (lf 117411)) (lf 205117))) (node (node (node (lf 43848327) (lf 11222520970264) (lf 43848327) (lf 43848327)) (node (lf 23800925833) (lf 14043757704220) (lf 23800925833) (lf 23800925833)) (node (lf 54368971) (lf 58555552) (lf 54368971) (lf 54368971)) (lf 12815647311435820)) (node (node (lf 6316368399) (lf 24201984052) (lf 6316368399) (lf 6316368399)) (node (lf 23802500775) (lf 8949222598010920) (lf 23802500775) (lf 23802500775)) (node (lf 7755433910044820) (lf 13490527963144) (lf 7755433910044820) (lf 7755433910044820)) (lf 33353271)) (node (node (lf 4974933053048890372) (lf 10877037198352) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 47532693) (lf 7190417907938356) (lf 47532693) (lf 47532693)) (node (lf 114331) (lf 15968456724492) (lf 114331) (lf 114331)) (lf 215313)) (node (node (lf 7824008820896918) (lf 12527378394136) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 23069) (lf 17482429036622) (lf 23069) (lf 23069)) (node (lf 30722629) (lf 31990038638) (lf 30722629) (lf 30722629)) (lf 210255)))) (node (node (node (node (lf 4650039322884967428) (lf 213345) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 87715) (lf 14177439071260) (lf 87715) (lf 87715)) (node (lf 101059) (lf 16247762769928) (lf 101059) (lf 101059)) (node (lf 64869095) (lf 16243340924964) (lf 64869095) (lf 64869095))) (node (node (lf 27017941637) (lf 26221245468) (lf 27017941637) (lf 27017941637)) (node (lf 25144153739) (lf 17482429013020) (lf 25144153739) (lf 25144153739)) (node (lf 31867640461) (lf 28364546090) (lf 31867640461) (lf 31867640461)) (lf 34288293551)) (node (node (lf 7259957204161670) (lf 14595423774792) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8386960926004366) (lf 7471479496140844) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 114375) (lf 25537060872) (lf 114375) (lf 114375)) (lf 33355371)) (node (node (lf 41758355) (lf 7191375148781584) (lf 41758355) (lf 41758355)) (node (lf 8668436843023510) (lf 8949636793922614) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 59095757) (lf 13079017966606) (lf 59095757) (lf 59095757)) (lf 198949))) (node (node (node (lf 68101) (lf 199029) (lf 68101) (lf 68101)) (node (lf 8034429471640226) (lf 15416273426460) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 8036632797480068) (lf 15972885909516) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61197993) (lf 15966585540650) (lf 61197993) (lf 61197993))) (node (node (lf 53287563) (lf 34142485532) (lf 53287563) (lf 53287563)) (node (lf 11815437) (lf 8948671500015646) (lf 11815437) (lf 11815437)) (node (lf 16385086166214) (lf 14526162962482) (lf 16385086166214) (lf 16385086166214)) (lf 64349875)) (node (node (lf 21647138441) (lf 30097326115) (lf 21647138441) (lf 21647138441)) (node (lf 5516420955041973266) (lf 7895478670761004) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 23368217) (lf 8313288797461516) (lf 23368217) (lf 23368217)) (lf 17557085609182)) (node (node (lf 40184457) (lf 17061790150672) (lf 40184457) (lf 40184457)) (node (lf 95803) (lf 8741142436823098) (lf 95803) (lf 95803)) (node (lf 15491736383648) (lf 8596276678510612) (lf 15491736383648) (lf 15491736383648)) (lf 216367))) (node (node (node (lf 51714693) (lf 21915252752) (lf 51714693) (lf 51714693)) (node (lf 8104935922943110) (lf 14180391872540) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 5912387943877872648) (lf 14522665423892) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 62248619)) (node (node (lf 27552717445) (lf 12392634017836) (lf 27552717445) (lf 27552717445)) (node (lf 8315629705185420) (lf 8741138678726686) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 43603) (lf 6905775927597064) (lf 43603) (lf 43603)) (lf 33484556981)) (node (node (lf 47001235) (lf 11564209944592) (lf 47001235) (lf 47001235)) (node (lf 30698035) (lf 14042159683630) (lf 30698035) (lf 30698035)) (node (lf 42571) (lf 8174200575511564) (lf 42571) (lf 42571)) (lf 206083)) (node (node (lf 81439) (lf 7258858749180952) (lf 81439) (lf 81439)) (node (lf 8809174868251802) (lf 14183625169996) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 124651) (lf 22322126886) (lf 124651) (lf 124651)) (lf 202053))) (node (node (node (lf 52240007) (lf 13425302336536) (lf 52240007) (lf 52240007)) (node (lf 23800924809) (lf 17067426214940) (lf 23800924809) (lf 23800924809)) (node (lf 54367883) (lf 31733923948) (lf 54367883) (lf 54367883)) (lf 62245549)) (node (node (lf 21378702987) (lf 13770115551286) (lf 21378702987) (lf 21378702987)) (node (lf 25682075303) (lf 7894103744345128) (lf 25682075303) (lf 25682075303)) (node (lf 45639) (lf 5992631513925640) (lf 45639) (lf 45639)) (lf 65400503)) (node (node (lf 28635902613) (lf 7470651104317456) (lf 28635902613) (lf 28635902613)) (node (lf 16791892478100) (lf 13768087081012) (lf 16791892478100) (lf 16791892478100)) (node (lf 128715) (lf 16236615344140) (lf 128715) (lf 128715)) (lf 205077)) (node (node (lf 21650813585) (lf 13764328984600) (lf 21650813585) (lf 21650813585)) (node (lf 11126790593468444) (lf 17070916956244) (lf 11126790593468444) (lf 11126790593468444)) (node (lf 64344805) (lf 16244145182788) (lf 64344805) (lf 64344805)) (lf 218447)))) (node (node (node (node (lf 83589) (lf 197987) (lf 83589) (lf 83589)) (node (lf 5263726381306497570) (lf 11842310131740) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 11428729413) (lf 29972568076) (lf 11428729413) (lf 11428729413)) (node (lf 62770887) (lf 8319476771639332) (lf 62770887) (lf 62770887))) (node (node (lf 7047339141565572) (lf 27700010012) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6556273527833738) (lf 17072526508060) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 16247378252940) (lf 16795916888106) (lf 16247378252940) (lf 16247378252940)) (lf 62773993)) (node (node (lf 74257) (lf 17481641819208) (lf 74257) (lf 74257)) (node (lf 46489261) (lf 8949223134881836) (lf 46489261) (lf 46489261)) (node (lf 102039) (lf 8316999112361992) (lf 102039) (lf 102039)) (lf 66975419)) (node (node (lf 48049799) (lf 14038133151760) (lf 48049799) (lf 48049799)) (node (lf 48059033) (lf 14592989243446) (lf 48059033) (lf 48059033)) (node (lf 48719) (lf 25538633742) (lf 48719) (lf 48719)) (lf 207141))) (node (node (node (lf 5511685) (lf 203659) (lf 5511685) (lf 5511685)) (node (lf 85543) (lf 12392873352220) (lf 85543) (lf 85543)) (node (lf 60658375) (lf 16795909023756) (lf 60658375) (lf 60658375)) (node (lf 61196969) (lf 16240641876010) (lf 61196969) (lf 61196969))) (node (node (lf 53302923) (lf 13424767036446) (lf 53302923) (lf 53302923)) (node (lf 23801976485) (lf 8948808938970142) (lf 23801976485) (lf 23801976485)) (node (lf 8389164117101710) (lf 31733939308) (lf 8389164117101710) (lf 8389164117101710)) (lf 125557)) (node (node (lf 23794621065) (lf 17484863044704) (lf 23794621065) (lf 23794621065)) (node (lf 32664021683) (lf 8951422158153772) (lf 32664021683) (lf 32664021683)) (node (lf 65385173) (lf 11291505739788) (lf 65385173) (lf 65385173)) (lf 8989227831901374)) (node (node (lf 7610840062175368) (lf 11840162641944) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 32273963) (lf 8953897938382906) (lf 32273963) (lf 32273963)) (node (lf 54885) (lf 25540206612) (lf 54885) (lf 54885)) (lf 199987))) (node (node (node (lf 6907426824589445) (lf 13425300239376) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14103629321) (lf 24191723548) (lf 14103629321) (lf 14103629321)) (node (lf 15971962424516) (lf 16247765915668) (lf 15971962424516) (lf 15971962424516)) (lf 65918635)) (node (node (lf 7189451020506244) (lf 13424771230766) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 89647) (lf 8953894180286494) (lf 89647) (lf 89647)) (node (lf 108179) (lf 9776440286216) (lf 108179) (lf 108179)) (lf 17075377129652)) (node (node (lf 11415071251) (lf 13763241588752) (lf 11415071251) (lf 11415071251)) (node (lf 30698005) (lf 8740316192483374) (lf 30698005) (lf 30698005)) (node (lf 6237280849675981850) (lf 8174475453420556) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 222127)) (node (node (lf 19666394950670) (lf 6345027140737048) (lf 19666394950670) (lf 19666394950670)) (node (lf 64059) (lf 17069843214412) (lf 64059) (lf 64059)) (node (lf 8530729332999330) (lf 22858997802) (lf 8530729332999330) (lf 8530729332999330)) (lf 211273))) (node (node (node (lf 70153) (lf 15415080173592) (lf 70153) (lf 70153)) (node (lf 31317117577) (lf 15420031537180) (lf 31317117577) (lf 31317117577)) (node (lf 10891856397) (lf 29976774692) (lf 10891856397) (lf 10891856397)) (lf 17074804303)) (node (node (lf 23529857679) (lf 24470419510) (lf 23529857679) (lf 23529857679)) (node (lf 32124526223) (lf 14041354377256) (lf 32124526223) (lf 32124526223)) (node (lf 60999) (lf 12116943719432) (lf 60999) (lf 60999)) (lf 66973367)) (node (node (lf 14592728181394) (lf 7259819748120592) (lf 14592728181394) (lf 14592728181394)) (node (lf 21318889923606) (lf 8950873476077620) (lf 21318889923606) (lf 21318889923606)) (node (lf 113245) (lf 8601223407130636) (lf 113245) (lf 113245)) (lf 214297)) (node (node (lf 21650550928) (lf 8740313239693336) (lf 21650550928) (lf 21650550928)) (node (lf 25684696735) (lf 8953903038656608) (lf 25684696735) (lf 25684696735)) (node (lf 62245573) (lf 12116951059492) (lf 62245573) (lf 62245573)) (lf 212309)))) (node (node (node (node (lf 83591) (lf 209257) (lf 83591) (lf 83591)) (node (lf 23264053893) (lf 15415736553500) (lf 23264053893) (lf 23264053893)) (node (lf 5840189336935760900) (lf 15347297047564) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8671741968485542) (lf 25547590694) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 7048439728771716) (lf 30115938332) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8245948290253962) (lf 17488066179100) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 14919441935) (lf 29982023748) (lf 14919441935) (lf 14919441935)) (lf 62511336)) (node (node (lf 10876099081) (lf 17482178690124) (lf 10876099081) (lf 10876099081)) (node (lf 46488233) (lf 8949360573836332) (lf 46488233) (lf 46488233)) (node (lf 25473621) (lf 16785836384264) (lf 25473621) (lf 25473621)) (lf 64117)) (node (node (lf 9857674860046344) (lf 14175572106256) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 65366697) (lf 17066890424374) (lf 65366697) (lf 65366697)) (node (lf 114383) (lf 16236883779598) (lf 114383) (lf 114383)) (lf 202023))) (node (node (node (lf 18098693) (lf 201607) (lf 18098693) (lf 18098693)) (node (lf 5299825134215644166) (lf 15416541862940) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8106588688450694) (lf 15346492262414) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8741766846058664) (lf 49897552) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 10342375949) (lf 14594742986782) (lf 10342375949) (lf 10342375949)) (node (lf 31855040165) (lf 12528183700510) (lf 31855040165) (lf 31855040165)) (node (lf 13040393801) (lf 16247778498628) (lf 13040393801) (lf 13040393801)) (lf 16807930421)) (node (node (lf 12114126772360) (lf 33337178232) (lf 12114126772360) (lf 12114126772360)) (node (lf 6556824359486610) (lf 17065548247084) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 59093657) (lf 13490529011724) (lf 59093657) (lf 59093657)) (lf 65145)) (node (node (lf 15482395) (lf 14039194286104) (lf 15482395) (lf 15482395)) (node (lf 25684694683) (lf 8950876160432200) (lf 25684694683) (lf 25684694683)) (node (lf 118501) (lf 12254120535076) (lf 118501) (lf 118501)) (lf 214327))) (node (node (node (lf 10231303) (lf 21915301904) (lf 10231303) (lf 10231303)) (node (lf 23800925861) (lf 17066889341980) (lf 23800925861) (lf 23800925861)) (node (lf 15971962424456) (lf 28364587050) (lf 15971962424456) (lf 15971962424456)) (lf 16805829165)) (node (node (lf 73231) (lf 26218133550) (lf 73231) (lf 73231)) (node (lf 14910508559) (lf 6556685278144552) (lf 14910508559) (lf 14910508559)) (node (lf 6128138514200037396) (lf 11428943645704) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 126583)) (node (node (lf 11422413333) (lf 19359873040) (lf 11422413333) (lf 11422413333)) (node (lf 64318131) (lf 8952247060316206) (lf 64318131) (lf 64318131)) (node (lf 128733) (lf 15966577676300) (lf 128733) (lf 128733)) (lf 206093)) (node (node (lf 25677872791) (lf 7259958260816920) (lf 25677872791) (lf 25677872791)) (node (lf 32798237) (lf 14596210468942) (lf 32798237) (lf 32798237)) (node (lf 27576869) (lf 49897632) (lf 27576869) (lf 27576869)) (lf 221513))) (node (node (node (lf 9808654857) (lf 26213891100) (lf 9808654857) (lf 9808654857)) (node (lf 8174891678910600) (lf 14183613110300) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5984022775292528652) (lf 29976775718) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 62772943)) (node (node (lf 27824823947) (lf 14044994508858) (lf 27824823947) (lf 27824823947)) (node (lf 32128196267) (lf 15415743922216) (lf 32128196267) (lf 32128196267)) (node (lf 111315) (lf 11700585649160) (lf 111315) (lf 111315)) (lf 31779433)) (node (node (lf 77335) (lf 8737700825816080) (lf 77335) (lf 77335)) (node (lf 48064167) (lf 8741141631516724) (lf 48064167) (lf 48064167)) (node (lf 25475613) (lf 11428945218574) (lf 25475613) (lf 25475613)) (lf 212253)) (node (node (lf 15414813339792) (lf 8952244107526168) (lf 15414813339792) (lf 15414813339792)) (node (lf 34275683999) (lf 15343269451784) (lf 34275683999) (lf 34275683999)) (node (lf 60132005) (lf 8174478674646052) (lf 60132005) (lf 60132005)) (lf 210263))))) (node (node (node (node (node (lf 9735) (lf 215387) (lf 9735) (lf 9735)) (node (lf 26147) (lf 12390725860380) (lf 26147) (lf 26147)) (node (lf 17480431525022) (lf 29980430344) (lf 17480431525022) (lf 17480431525022)) (node (lf 29150759) (lf 16241461876772) (lf 29150759) (lf 29150759))) (node (node (lf 27015844487) (lf 24470383644) (lf 27015844487) (lf 27015844487)) (node (lf 5372024290913567754) (lf 14596199980060) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31867640517) (lf 14523744937002) (lf 31867640517) (lf 31867640517)) (lf 66969295)) (node (node (lf 27829026447) (lf 17480968371258) (lf 27829026447) (lf 27829026447)) (node (lf 6697148857535630) (lf 11980306930732) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 108231) (lf 15966576627720) (lf 108231) (lf 108231)) (lf 17144231350488)) (node (node (lf 41759383) (lf 12526304652304) (lf 41759383) (lf 41759383)) (node (lf 64847543) (lf 17478939375668) (lf 64847543) (lf 64847543)) (node (lf 24418845) (lf 13078749530126) (lf 24418845) (lf 24418845)) (lf 217375))) (node (node (node (lf 83603) (lf 209261) (lf 83603) (lf 83603)) (node (lf 30783396517) (lf 12392604915740) (lf 30783396517) (lf 30783396517)) (node (lf 7473132551373956) (lf 29980432396) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 6489412817325690920) (lf 15965226049574) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 37558923) (lf 32540188) (lf 37558923) (lf 37558923)) (node (lf 11818509) (lf 7893140329486366) (lf 11818509) (lf 11818509)) (node (lf 6020685853350202382) (lf 32002367598) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 61984944)) (node (node (lf 19499129481) (lf 17483252431956) (lf 19499129481) (lf 19499129481)) (node (lf 7933291059) (lf 7895066353897516) (lf 7933291059) (lf 7933291059)) (node (lf 31769177) (lf 12113723530252) (lf 31769177) (lf 31769177)) (lf 13449173917031518)) (node (node (lf 40185481) (lf 8741136799678480) (lf 40185481) (lf 40185481)) (node (lf 33333799064) (lf 14181209250874) (lf 33333799064) (lf 33333799064)) (node (lf 30257033889) (lf 25543387156) (lf 30257033889) (lf 30257033889)) (lf 204075))) (node (node (node (lf 51712645) (lf 217471) (lf 51712645) (lf 51712645)) (node (lf 8104935923207842) (lf 12805997094940) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 14114132489) (lf 29980433422) (lf 14114132489) (lf 14114132489)) (node (lf 29152811) (lf 31188373584) (lf 29152811) (lf 29152811))) (node (node (lf 23257750155) (lf 13425306530856) (lf 23257750155) (lf 23257750155)) (node (lf 31855037069) (lf 14177451154462) (lf 31855037069) (lf 31855037069)) (node (lf 13040392721) (lf 16799286225004) (lf 13040392721) (lf 13040392721)) (lf 33484564149)) (node (node (lf 13380115) (lf 10464695169040) (lf 13380115) (lf 13380115)) (node (lf 92725) (lf 7260785847333934) (lf 92725) (lf 92725)) (node (lf 47691) (lf 13078749005836) (lf 47691) (lf 47691)) (lf 199555)) (node (node (lf 49100427) (lf 20433614872) (lf 49100427) (lf 49100427)) (node (lf 17205419664538) (lf 17069306343496) (lf 17205419664538) (lf 17205419664538)) (node (lf 120551) (lf 11704633152550) (lf 120551) (lf 120551)) (lf 209815))) (node (node (node (lf 52236935) (lf 13421544225816) (lf 52236935) (lf 52236935)) (node (lf 31319216807) (lf 14181197181980) (lf 31319216807) (lf 31319216807)) (node (lf 61709003) (lf 29982015556) (lf 61709003) (lf 61709003)) (lf 62248653)) (node (node (lf 10611335695) (lf 26219706420) (lf 10611335695) (lf 10611335695)) (node (lf 25682075307) (lf 12529525877800) (lf 25682075307) (lf 25682075307)) (node (lf 8600134121530516) (lf 21510529032) (lf 8600134121530516) (lf 8600134121530516)) (lf 65400563)) (node (node (lf 24333593235) (lf 6344751189086224) (lf 24333593235) (lf 24333593235)) (node (lf 64318117) (lf 7894105354957876) (lf 64318117) (lf 64318117)) (node (lf 108235) (lf 16243334633484) (lf 108235) (lf 108235)) (lf 216337)) (node (node (lf 7824008820896910) (lf 12802256303128) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 64045) (lf 8741145926484052) (lf 64045) (lf 64045)) (node (lf 30722597) (lf 32795345012) (lf 30722597) (lf 30722597)) (lf 213327)))) (node (node (node (node (lf 69253) (lf 215393) (lf 69253) (lf 69253)) (node (lf 91811) (lf 17063668104220) (lf 91811) (lf 91811)) (node (lf 102083) (lf 15343538936844) (lf 102083) (lf 102083)) (node (lf 61198023) (lf 8176265381054500) (lf 61198023) (lf 61198023))) (node (node (lf 27017945737) (lf 26894700572) (lf 27017945737) (lf 27017945737)) (node (lf 31590275755) (lf 17070915889180) (lf 31590275755) (lf 31590275755)) (node (lf 16247378252996) (lf 15971283161130) (lf 16247378252996) (lf 16247378252996)) (lf 34288291503)) (node (node (lf 7259959083474570) (lf 15420049113160) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8386960926002318) (lf 7893691964352556) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 126687) (lf 15968455675912) (lf 126687) (lf 126687)) (lf 33355323)) (node (node (lf 48049811) (lf 7472850127589392) (lf 48049811) (lf 48049811)) (node (lf 48065193) (lf 13768355516470) (lf 48065193) (lf 48065193)) (node (lf 58043085) (lf 13079554839566) (lf 58043085) (lf 58043085)) (lf 199973))) (node (node (node (lf 5509637) (lf 202101) (lf 5509637) (lf 5509637)) (node (lf 8033879178167428) (lf 17065547159580) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 101959) (lf 16246153205772) (lf 101959) (lf 101959)) (node (lf 33481412297) (lf 16241463449642) (lf 33481412297) (lf 33481412297))) (node (node (lf 44899979) (lf 13422887981086) (lf 44899979) (lf 44899979)) (node (lf 28596773) (lf 6556271619103774) (lf 28596773) (lf 28596773)) (node (lf 15283559959694) (lf 16246163167282) (lf 15283559959694) (lf 15283559959694)) (lf 65924851)) (node (node (lf 23794622089) (lf 30107564128) (lf 23794622089) (lf 23794622089)) (node (lf 25146780339) (lf 14179330202668) (lf 25146780339) (lf 25146780339)) (node (lf 31765017) (lf 11015017211916) (lf 31765017) (lf 31765017)) (lf 17557085600958)) (node (node (lf 42283657) (lf 8953892301238288) (lf 42283657) (lf 42283657)) (node (lf 15492651) (lf 15418159841338) (lf 15492651) (lf 15492651)) (node (lf 30257297568) (lf 12116946865172) (lf 30257297568) (lf 30257297568)) (lf 219439))) (node (node (node (lf 43330181) (lf 26210220048) (lf 43330181) (lf 43330181)) (node (lf 86569) (lf 14592710305820) (lf 86569) (lf 86569)) (node (lf 5912387943877871624) (lf 28366153748) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 65920747)) (node (node (lf 27560059533) (lf 13425307579436) (lf 27560059533) (lf 27560059533)) (node (lf 16241464267916) (lf 15414401744926) (lf 16241464267916) (lf 16241464267916)) (node (lf 109267) (lf 9639001331720) (lf 109267) (lf 109267)) (lf 33484548789)) (node (node (lf 47003283) (lf 11976528377872) (lf 47003283) (lf 47003283)) (node (lf 15717393941) (lf 8739903875619886) (lf 15717393941) (lf 15717393941)) (node (lf 63051) (lf 12117481640972) (lf 63051) (lf 63051)) (lf 207763)) (node (node (lf 10069194215795726) (lf 10878110940184) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 30261) (lf 14595942033484) (lf 30261) (lf 30261)) (node (lf 120515) (lf 23666966570) (lf 120515) (lf 120515)) (lf 204101))) (node (node (node (lf 43855495) (lf 13770107686936) (lf 43855495) (lf 43855495)) (node (lf 31319216805) (lf 24997032988) (lf 31319216805) (lf 31319216805)) (node (lf 8247326714725514) (lf 32002359406) (lf 8247326714725514) (lf 8247326714725514)) (lf 62233261)) (node (node (lf 27821153931) (lf 14044993460278) (lf 27821153931) (lf 27821153931)) (node (lf 23802498703) (lf 12804403786792) (lf 23802498703) (lf 23802498703)) (node (lf 45591) (lf 12116675282952) (lf 45591) (lf 45591)) (lf 66973427)) (node (node (lf 28635900549) (lf 7892863572529168) (lf 28635900549) (lf 28635900549)) (node (lf 93751) (lf 8950598598168628) (lf 93751) (lf 93751)) (node (lf 104091) (lf 8319473550413836) (lf 104091) (lf 104091)) (lf 206101)) (node (node (lf 30241275545) (lf 14039206893592) (lf 30241275545) (lf 30241275545)) (node (lf 25684700847) (lf 8953901428043860) (lf 25684700847) (lf 25684700847)) (node (lf 61196997) (lf 31180509264) (lf 61196997) (lf 61196997)) (lf 221519)))) (node (node (node (node (lf 99973) (lf 202083) (lf 99973) (lf 99973)) (node (lf 5263725831013024772) (lf 12392068042780) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 11428727301) (lf 15346491738124) (lf 11428727301) (lf 11428727301)) (node (lf 62770855) (lf 8601226628356132) (lf 62770855) (lf 62770855))) (node (node (lf 7048438653193348) (lf 28496930844) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 8245948290520738) (lf 30097326108) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 8318657665534092) (lf 29977305138) (lf 8318657665534092) (lf 8318657665534092)) (lf 62773937)) (node (node (lf 2285640201) (lf 14183643782220) (lf 2285640201) (lf 2285640201)) (node (lf 23802499729) (lf 7893829403307052) (lf 23802499729) (lf 23802499729)) (node (lf 126615) (lf 15961199517704) (lf 126615) (lf 126615)) (lf 65922747)) (node (node (lf 6414433838244998) (lf 8950868644239376) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 65367721) (lf 8741141899952182) (lf 65367721) (lf 65367721)) (node (lf 65119) (lf 16243335157774) (lf 65119) (lf 65119)) (lf 208165))) (node (node (node (lf 9705989) (lf 214393) (lf 9705989) (lf 9705989)) (node (lf 7394316839) (lf 12805191785500) (lf 7394316839) (lf 7394316839)) (node (lf 52792967) (lf 16797519636492) (lf 52792967) (lf 52792967)) (node (lf 65393353) (lf 8319477576945706) (lf 65393353) (lf 65393353))) (node (node (lf 7118946179815563) (lf 13425303909406) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 23801976461) (lf 6556683935967262) (lf 23801976461) (lf 23801976461)) (node (lf 10892384841) (lf 32002374766) (lf 10892384841) (lf 10892384841)) (lf 16271074901)) (node (node (lf 23798817421) (lf 33318563875) (lf 23798817421) (lf 23798817421)) (node (lf 32662447763) (lf 8741140557774892) (lf 32662447763) (lf 32662447763)) (node (lf 56994457) (lf 11428944694284) (lf 56994457) (lf 56994457)) (lf 33356385)) (node (node (lf 8141339) (lf 12389920552984) (lf 8141339) (lf 8141339)) (node (lf 25684698795) (lf 17479744682042) (lf 25684698795) (lf 25684698795)) (node (lf 54887) (lf 13488902670356) (lf 54887) (lf 54887)) (lf 202035))) (node (node (node (lf 69127) (lf 13770105589776) (lf 69127) (lf 69127)) (node (lf 14103628297) (lf 17478939338780) (lf 14103628297) (lf 14103628297)) (node (lf 14870436743304) (lf 16795911120916) (lf 14870436743304) (lf 14870436743304)) (lf 61707947)) (node (node (lf 14041896524426) (lf 13425308103726) (lf 14041896524426) (lf 14041896524426)) (node (lf 6319525391) (lf 17475986585630) (lf 6319525391) (lf 6319525391)) (node (lf 109141) (lf 11015016163336) (lf 109141) (lf 109141)) (lf 17075377121460)) (node (node (lf 11422411283) (lf 14175560022032) (lf 11422411283) (lf 11422411283)) (node (lf 15717386773) (lf 14591915501614) (lf 15717386773) (lf 15717386773)) (node (lf 114397) (lf 8315212942824460) (lf 114397) (lf 114397)) (lf 206089)) (node (node (lf 21650814615) (lf 7893139524179992) (lf 21650814615) (lf 21650814615)) (node (lf 15493661) (lf 8953900354302028) (lf 15493661) (lf 15493661)) (node (lf 117349) (lf 15965777612842) (lf 117349) (lf 117349)) (lf 213321))) (node (node (node (lf 5509489161) (lf 21917399064) (lf 5509489161) (lf 5509489161)) (node (lf 46486153) (lf 17069305270300) (lf 46486153) (lf 46486153)) (node (lf 14651005453) (lf 29980444708) (lf 14651005453) (lf 14651005453)) (lf 17074802255)) (node (node (lf 27824824975) (lf 26220230710) (lf 27824824975) (lf 27824824975)) (node (lf 25681548967) (lf 8950871865464872) (lf 25681548967) (lf 25681548967)) (node (lf 36375) (lf 11425707740168) (lf 36375) (lf 36375)) (lf 64868023)) (node (node (lf 7471476828873860) (lf 11839109879824) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 10915271640894486) (lf 8739904680926260) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 25475669) (lf 11015017736206) (lf 25475669) (lf 25475669)) (lf 217369)) (node (node (lf 15414813339792) (lf 14588962711576) (lf 15414813339792) (lf 15414813339792)) (node (lf 34275686063) (lf 17484844955744) (lf 34275686063) (lf 34275686063)) (node (lf 62245541) (lf 11429465836580) (lf 62245541) (lf 62245541)) (lf 214357)))) (node (node (node (node (lf 99975) (lf 199021) (lf 99975) (lf 99975)) (node (lf 30781297317) (lf 17065010286620) (lf 30781297317) (lf 30781297317)) (node (lf 28642218693) (lf 29976762380) (lf 28642218693) (lf 28642218693)) (node (lf 119401) (lf 23665877030) (lf 119401) (lf 119401))) (node (node (lf 71179) (lf 33328787484) (lf 71179) (lf 71179)) (node (lf 88621) (lf 34124396572) (lf 88621) (lf 88621)) (node (lf 6020685853485732934) (lf 58548304) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 32005804208)) (node (node (lf 18693983049736) (lf 27691645006) (lf 18693983049736) (lf 18693983049736)) (node (lf 46488209) (lf 7894104281216044) (lf 46488209) (lf 46488209)) (node (lf 23374409) (lf 8319473013542920) (lf 23374409) (lf 23374409)) (lf 64109)) (node (node (lf 19253271211028) (lf 7895887229528080) (lf 19253271211028) (lf 19253271211028)) (node (lf 65366681) (lf 8953897401511990) (lf 65366681) (lf 65366681)) (node (lf 130783) (lf 11291507836948) (lf 130783) (lf 130783)) (lf 216361))) (node (node (node (lf 18106885) (lf 213919) (lf 18106885) (lf 18106885)) (node (lf 5299825683971458054) (lf 17065815596060) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 102985) (lf 15346760698894) (lf 102985) (lf 102985)) (node (lf 120427) (lf 31725281388) (lf 120427) (lf 120427))) (node (node (lf 10346570253) (lf 15415081746462) (lf 10346570253) (lf 10346570253)) (node (lf 31855040141) (lf 12803061609502) (lf 31855040141) (lf 31855040141)) (node (lf 10892382737) (lf 16795923703876) (lf 10892382737) (lf 10892382737)) (lf 6705727369736931380)) (node (node (lf 12116140825740) (lf 34124396579) (lf 12116140825740) (lf 12116140825740)) (node (lf 8527424343074466) (lf 8953896059334700) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 65385161) (lf 15964430192652) (lf 65385161) (lf 65385161)) (lf 65121)) (node (node (lf 41760403) (lf 14176633763864) (lf 41760403) (lf 41760403)) (node (lf 33738815147) (lf 14183088299080) (lf 33738815147) (lf 33738815147)) (node (lf 120549) (lf 22053691428) (lf 120549) (lf 120549)) (lf 217399))) (node (node (node (lf 18632199) (lf 26210269200) (lf 18632199) (lf 18632199)) (node (lf 22726658697) (lf 24460160028) (lf 22726658697) (lf 22726658697)) (node (lf 15971962423432) (lf 29975199786) (lf 15971962423432) (lf 15971962423432)) (lf 12815647313020972)) (node (node (lf 6312697355) (lf 17480965225518) (lf 6312697355) (lf 6312697355)) (node (lf 20768058266662) (lf 7190003980462120) (lf 20768058266662) (lf 20768058266662)) (node (lf 6128983214411523092) (lf 11703821554696) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33354359)) (node (node (lf 11422415381) (lf 17474107488272) (lf 11422415381) (lf 11422415381)) (node (lf 24340417173) (lf 17065816682542) (lf 24340417173) (lf 24340417173)) (node (lf 113307) (lf 16241455585292) (lf 113307) (lf 113307)) (lf 208141)) (node (node (lf 25677872783) (lf 11977622576152) (lf 25677872783) (lf 25677872783)) (node (lf 27181) (lf 8741145121177678) (lf 27181) (lf 27181)) (node (lf 30726757) (lf 26352894020) (lf 30726757) (lf 30726757)) (lf 211277))) (node (node (node (lf 4757210232804084740) (lf 23128201244) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 87595) (lf 14595931543580) (lf 87595) (lf 87595)) (node (lf 5984586550283113484) (lf 29980445734) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 62772911)) (node (node (lf 27829018251) (lf 14594750326842) (lf 27829018251) (lf 27829018251)) (node (lf 32123999887) (lf 8952246255009832) (lf 32123999887) (lf 32123999887)) (node (lf 114393) (lf 8174474916549640) (lf 114393) (lf 114393)) (lf 13237654830239832)) (node (node (lf 8139287) (lf 11976548834320) (lf 8139287) (lf 8139287)) (node (lf 48064151) (lf 15417354534964) (lf 48064151) (lf 48064151)) (node (lf 24422989) (lf 23664335886) (lf 24422989) (lf 24422989)) (lf 215325)) (node (node (lf 30107054224) (lf 17062863892504) (lf 30107054224) (lf 30107054224)) (node (lf 34275679903) (lf 15343537888264) (lf 34275679903) (lf 34275679903)) (node (lf 8601235784829092) (lf 8315216164049956) (lf 8601235784829092) (lf 8601235784829092)) (lf 214359))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad99b20e49dc611499e210086ba68e8bce1a3807610c8f2241a8eb64108f1a41d8f326828bb631f8f3a3029d537649a2d3cec41e11499e21008f3a14e8042057868a66a86de02e847d3cec452678840216a85d23ce4c7f6678f4211499e210099fa051818608a8c7e754850931fd9fa11485aa16c9a361918d2e1684bb766780161ad99b20e49dc611499e210086ba68e8bce1a3807610c8f264148eda3c8906a3ad90423c690763d08f326828c7e2ed88e2766818608a9dce67e850a16a85b268d8c921688645773cc7e11499e22f38c9a68c8e4232f5d9b2e78b7e11499e201d841e100800a00481460b299fa26b89b23299a2268d885a303802611f86de1a24bb731f84526788bce062814667e8c9a76640171ad99b20e49dc611499e210086ba68e8bce1a3807610c8f264148eda3c8906a3ad8f1e41e90363c6907640a9a0a107849e13c84c61c79a2e67b868a3028026014828a0b289ae26c9a222ed8b7e31f885a21588e221f818a313801635b8b752edc9b268889ae302839211499e21008bce01d84323c8906a3ad8f1e41e90363c690763cc9dce06288e2213887e2ed5dcf11499e2100813e002814611e99fa16a8539772c56e14d5dc7682868e1ad99b21ae9a3a76f845267884022f3807610c8f2241a90427648dfa68b5dc321b805576fcd5211499e21008bce01d84323c990524188e3a35f5d9311499e22f38d3234d9d9176ec81626c883576dc4022f386a610a5db368c9daf3909cb5764dd9268c9a363208cbd76ac90e2165da73348ba9768c0e21255ceb0289ce9684c68e10584526789d1a1a486a66849a3a1be8d5a7285d9f0e3838a0155d9b68c9d973908cc5764ce4268c5d8f0e2878d762cd5a68e5d870ef99cd760c9ae26c9a2275fc81a2458859243c90e2418ae53d9d0763d94ef70d08eab3aa8ef5419cd860b28e9f3a7906575ecc823018cbe2dd903e41d902975dc81a2165d73205883a3618f9e75bd0524185d6b0358491413cbf610486ce1164ea33a8904d759d0763cc5d633da850d757c4120298bfa1184f3b11e80ba66a4e973a58f39756c81e036895630a88793a3cc8614144536828e8e1145d570a38651754cc8e3219a3634b9a31753c81a0298bfa2145d4b20680a62fe8855751ca6a2745d430b18e9f3a78edd74ad05a3dad0763d04ebb41e8f6924cc26e673492724c8ab62494e8f1048586160856a68c999e67e9d4274a9a222fe8e8e13584613a3dd2a6888bfa1619a32160999e15a99fa7508c8614f868e1b299b23a386b26844eb34048eb93a3c06a0e4881a051840a1d7828e1438f423a38eb23b5818a0b288e226b885974ac582667856a67e81461619a32321840a14f8bc223c807274a9d46684875e1438f423a38eb240f818a331839239099b21b59a39751c07220586be1b099b268e839226c818a20e8eb63e6d06a3e65d2b160999e01c858668c88f22f0881615a99fa7508146321840a14f841213584622e08bf668e8e42331903e4108e8e3a58f423e6850e20e875a1d789b26849d2a66c5d430518c86102853e104802601680a6112809e68899b22058bc223c83920628eb23ad8e8e3a58f423e6850e20e875a1d789b26849a3a3568685114c4d61049d3e6889d42008805a025809e66799b2114845a1a386b21b39a1268e840e0a38d5626c83920b28ed63a38f66196875a1d799fa68685ce14a445302799b2025999e016802600888161048b7e2e08bae2f88bee2fd845268b9a3268e88f226c883a3e58f9a3a38e963cc902a3ad9d4667e814615583920625d4714c85aa17585d21729a3666a99ee3208c0602e84062dd848235586de1a09a11750c4d674f9a221048456117868e1b286b21b38b7e2eb8bee66c9a1268e9a320a389b21038d563908d864168e8e3d9865a1d6875e67e9a1a173852d74fc4120298bfa1175d3b4109d3741a8f2174ccbc601d843174bccae05a853574ac2961a15d273d0907640f5d232c58a622d55d1f3b082234218f01087c21e00c8221746d9e21a899b1745c15e3268539744cc2e3248d25743cb363968ada2564fb74158fb5742cb3629d8b59736cb367365d07055856e068593b64e993628c584b612984e28c5d0332a853173fcb3e20498ed73ec79673dce3238b8ba973cdcb20f59cef0e0805522fc86a21b849922cc8be28088b173ac81a2708bf22164bb72ed8dfa313539716a81ca4e5539b3288c9e2b953974e581d24e65ce74069ce341f8fe93fbcb0626e83963fb8eff41c8efd3f6c8c623e4ea73a98fd9737ca722cd9cd62ad8b51736c8ca2575cd72198b362575cd338a8e61733cb362c68b51732c8ca2475cc73298539730cb3229782fe0ea9cbf0d09cbb3c090863b8509337a880d1e2cf1240990911e1c78a2b8878572dcc8632f5cb30c6837e0f5545b72c94d61e8945972cc7a61f2963d72bcb320db9ca572ac3860f2464f19386e9729c3060e8415b2c98b2a5ef4153054815a2b95ca30a58681727c40210b5c9b02481a5) (ReplayFast.packedGroup 6 0x3ba5a3735e8f3968ccdd63738ba95fdc17a29680f221897f60d089f63b890863fe507b34389593c0d07a3c05a133898e222ea5a0b2698e2235959fb2c989862d259ef2679d45673c1ee25759b32678b1e27359ab26789cd271c83e271599f03a8341664c99e27155b372e833d3e1c2fe3e1413b2cf87fe3448e6504dc13600781393c8cc623c8542b50a87d256c4d1f3468d1e2ea58173638d9a2ea58132f68db156ec65e1e1542f33d90833408ba941ed08640550630e081da0f14f3b291899a3ce505f326853140dd086420502f31b8d4d409c7e20c99ca93e8cc6e3524b6f1f98b6d3e2c86622e4f872cc837a0e84f4705e80f26644f4341f8fad3cec9be0cf8f333fa907e3b94f233748b3e3148baa3898cf63964f134098f113bed07e3be4ef30c39ca93b7cb367484eb72948b4910bc07e10b4c7f2c7883e2724c4f297834130dc8da7354c3330d8c3228c4b6f38a8b6b37a8e5d1ddc77635680522ea4b671058c3676845171458ba924cd0263bc490f05581a106dcc9a055857e14d41af06b802206d477332385b60528509133c5de30884ce75a46af02e85ae100877211e8b662db842a1ab829d1dcc4023cc8f3641d907a3c68f4610a8b6a0a740d308480d228c474b2808a0674345074148f890a7c14a16b85090a2c41e1768716123405b2c589cd005c15e141400731f8452678800668c855e11499e21d2999e01b800668c828a1dd9a3a2f380161d6841e100829e39084323c88f2641a90523e190621f6839201699b226b86b67288d52361474b0019a3211499e20a2877668e8bce005875a68284021dc856e67e829e3908c861d284323c68f2241d906a3d090423a3850e33185aa04f814a2389a1a66a8256069801e76182111d2c00668c9a0a1dc856e67e8c860a2877668e8e420a784526788bce005875a1078402000807614399b23d286b6728906a3548f22417842a35f849e37c87491dcc00668c828a1dd9a3a11499e21dc807666c86b60a78e4258947730a2829e11499e20a2877668e8bce005840210c8f3a3c8906a410800668c8452678828a1dd9a3a2f39dad1abcf6a3c6400700586ae0018772686485b00782111ddc41e1ae8d5a1a046af005877668640070a29a0a107845267898126058006238890e0b29a226678bd201f86ae24c885a24c8452678807e2f488160a284020a7805a10c89ae3ca883a301d0123e84933114855a678485b11499e2100818a3ad906a3c8829e10c46af04f814605099fa66a857232685071748531016c39266c99ce1ad83560ba4007005875a682805a001429f1078452678868e1a99d8a1a0405b15c99fa162999e0518452678806e14f840234d8d2e68b9a360a78c8e7588f19001c016313845267899fa1508006016801e67e80161d69a0a1078452678840234d8d2e68b9a360a78c8e3c690763d0850616a85b21ab47832e08b9a33840071e0813e67e80161d69a0a107845267884021508d3634b9a2e68d8bba3238c061438f4a41a8f2240b829e00180762dd99b235486b6728429f11499e22ee84020a7478367e9a0a1e0999e24c81a91e0c4526788542005875a682840201b814634d8d2e68b9a362ee8c8e1438f4a41a8f220a7c43210b9a122ed428b01080260a7828a14f801611499e260498161568542157999e67e9a321e081b20b2c90a2468ae50a2c4520a599b20058676199829e0a280520098042682841e746903668c942e2169a3a2f9845267880761008daa36c8e0626b9a2e0b28bba3b784324048f29216c45267880761008bce10c8f264148eda0b282c226b89b221683326888c961d387462fa88562ea8a7e13c886a22e542f0e499ce667826e16281a140dc2961149d1a678840266c9d323c8906a41084526788bc60058e3e72d8f3b67e8c4f1db9a192edc4a667b485b604981626b89b26888bea76a46af67b84c61224017682845267880161078c7e19f8d5a68e867a0a599b21ab8bb676f8df21008bce01d84323c990523b6829e0a28c4e1d383920cc999e21682c53c7d5ba1e9942d313cbb60059a0a1078452678840219f867a2e08ba235680260a2829668e99b22f380761ab84323c78f2641e905240d8eda0b282c226b89b20cc9a221d387462158df212784f2131887e68b99ee3028c4d2edc452678841e2ed9a09005da0a107845267880162edc55a150855e66799fa68c81563269dc9005c6ba68e86b666c9a0a1079dc60058bb61a28c7f1bd9a192edc45267884022f3868e01d84323c8906a410804200999ce09b9d0606881a667e858a2ed485b0148026010981260589ae26c9a222168c7e67e485b15b9dca74b8b7e32a885a2448ae531fc9b2688845267884022f3807610c8f2241a904231f8bea76c4c7f26c9a2226b805200984526788bce2169d822edc8e268c8e423218cc5005ddc611499e210086ba68e8bce1a386b666c807610c8f2241a9042682999e0058c7e67b8bb61299d5131fda0a10786fa1a2803612285da6864bb76678016)) (q (ReplayFast.packedGroup 6 0x7b6cfd63c35ed70ae8f397b4cb0e3be8fc20e58aa223e409302481a17b3cde21988d657b2cbaa7b1c8d633e895938cce320055ec30e183d57afcf0a3f490557aedd8a396539b2098925254d39a25488dd7adc8662575eb30c083417abc862250432b023884d0c7c32a0c75eab29d8b517a9ca022d45ea33f18ff17a7c31a0155e9b2b789697a5c3c60e1880536dc8ca2564daf36d8b8236b5e9329d9e357a3c8c62505e8b2a88941784c31a0a8500330b84991d9c76640050072c382b67844e9b3a690057a1cc7622c433b3cc83397a0cb162988b5179fc0a62fe846524fc8c624f5e7b66499aa0b78851028c0a22145e673cc89b9784c82a26e8ff63aa9d6175cca767335d570c09d6174bcb0679d901e68e9d6173fcbde2125cf331b908721988a941cca6a41c507f0338a3141dcbe62fa8e0e28988a941ccb162d4431f0c7805541bc8f624f906b3f28fbd415cb2a799489b25f8899414de0e784503b2f29d7140ccb4273c4fef2668fed227ca3e227502b3729dc51ddc41e1dd50132d09cfd2c9cb2674b442f2f4842d0a7c4060a7500f1039d553a3c40a3a343a72cc83a511dc40611d46571038655196c40e1964653103865111ec40611e44831018481142c40a14245031028501143c40a1434833205883120dc81620d483b205883910ac40210a44331008431250cb2a25049bf26689bd26dc99a26d439f2cc839d0eacb320ea4e4f2cb8e4d253cb2a253494b2ca894924fcb2a24f49472ca8945109c402109401b41a80193f1d0563f14ecf4158ecd3cfd0563cf4e9341c8e91402d07241b4fff41f8ffd3f0d07e3f0500342190013e3cf8e40e4fa73e38fa53abd0123ab4edb4148ed92ddd07640a8b75401d0322dd4aab4038aa9400d0062aa4fff4028aa927dd00227d4e933ff89f5006ce92006447f302840611f43a32cc83a179dca522d2cb262d25e731db852e2e6852a0108685271ca662c789c5786ca8278647731028771005c41a0055d6b1059d69745c41a74548bf10588bd740c41a7405cd32cf9cd1731c41a73144671048465118c412118484b2068849215c81a2154d672698d650a8c9aa0a8445b1048459117c41211744571048455125c416125449b105849914ac41a14a4b5f2cd8b5d2d5cb362d544931058491123c416123448b1058489275c99e27549cb26789c9274c99e27448df20888dd213c81a21348532068851257cb3a257487b207887914ec41a14e452f106852d14dc41a14d45331068531258cb3a258495b2ce8959259cb3a259496b2ce896939acb3e39a4e5b2cf8e59398cb3e39859e311499e11a1c41e1a1468b10786891a0c41e1a0467b107867919fc41e19f5ca31079ca10f4cb420f443c72d083c572acb4272a43cb2d083c90f3cb420f34e5f2cf8e5d399cb3e3995dab1f89da9682cdde68241b710681b5133c4161335e6f29c9ccd72ccb4272c489f262889d0f5cb420f55e6b20a8895799c39e2a88941798c0360bb5e5f0c08eb72948b260d09d0e3ad5e5b2328929795ca7e794cc6e3835e4f0208125780c2ba7805e4b3068c79791cb167615e432ce886628c5e3f3748139418cb424185e3b26c9951748cb367484b632cd8a7e2d84feb3fa907e3b9833578dcb362d84f432188fda2258f423f05e330c39d5178bc3de0444ef32cd83de3bc5e2b2cc82fe0e85d331049d31789da3a0d04fb341c8fb1788ca5a0d05e1f0759cc1786c30e0f6811e0da5ddf1ff9ddd3dbd06a3db5e172cd83e22d7489b03d8899784cb3e3438e5a3988a2637a880207c8965673cb4221999cd227cc4203d882a2274b6b2d087fa2da5e0f2d08d0e07b8e5a2898965782cfca3ea5e07066805526ec99a26e5e0335d8f392d4cb362d44ecb0ad8f39226c89a0918fb241c8ec93d6d0563d685c577fcfca3b05dfb0d788b977dcf0a3de86f177ccf723a6c01a4048e9977bc2fe0cf5ca703b83412dbcb3e2db507b2cc9ca53e4c86641e4ed33e48ed1417da3a3b24fcb4218fc90d1c41a41743370d189de0cd4b5b2cd83de2d65deb3839a0a3c85ddf2cf9ddd779c9822be8b262319de23b08ece42190563f2902225089da2d249c726789c5778c17a25d824131fc99e31f489b3108a5603d886225f8899777cd123985ddb3758c523835dd728c8e0e31b8879711dc326c585b67115dd32cf8dd23975dcf6819c3a1289c01772c1ea0ff5d632919d613d8cf923d85dc711b86f176fd0563d649cf26789cd3bfc09a09e4eeb2c3817a3ba8efe0e55db30b782d20155dab2d083260e183d5768c8ca2b95d9b2c182b60bf8f39409caba2af878d044cb42409410704481060155d93266882a26d4f774218f752d6ca7a2d64d1b3469d893fed0863fe89f5762cdde3798ba9761cb3629c8b51423d08e3f5d0563f55d8303c8341758c2b60cf464f370864d754cb421fc9ca9273c2da2735d472698ae574ccbe21165d2f29289922d2405b26780593c5cf923c55d232c68b55746cf0a1ba8f7b41c8f79743d01e68ed072) (ReplayFast.packedGroup 6 0x63e85b211e442f2ce8b3e2d08d2a3249d12349994263e8c022ee8c4a64f86ae2239886602824e087400b002994e181860a63e86ae621400b16a8c8e1dc850a621800a180847a63e442b64c983e404853e1a3857e6528bc610a8f1a759842e16a85f617b85fa62198fa65380ba11e442f1a3994a2f1842a3c68f6664c8b3e2d0881220386de1d6876e64b900e19598a235586d265544031008a1a2878a2227f842e1099db664e8076655891673a98a1270c40214f842e109842a01880762ee8bce2f1982e606858a61597fa60989c261b581b60698aa663997a270c9c2215582f661858a616568f38f8cbd404d2d260b901218a98e911ecc0e11e50132cf8b4263b9012557e0ba20352f32ce8b42557968e07392f160bd2d260b856e63a58471c883f160ecb3a2cf8ca630b8d25575cb3a2cf8ca63058d254b4e0ae4b455d30579cc5551c6de20452d34b495464b4983a10d8aca2b186b21e598461d795dd551c6ce38e986d4b4c4362b28ac62cd858282c92d21ac879664b875e57652d3160a0b210da0aa1ac8b3a2b28ac61e5992e1d7954657592d2067993e25c95d182ae0aa16098860538252112a0be06960c34059f7182ecaca2b1a0b982fcb362d0819e0fd5f7328e9f7182ec65e1e555472ce8b4255181ce57560b72cd8b420fc60b382b990a160983982bc56a15d983d82ac43660a857616398da62f8aca2b186b21b398c61e598e21d78e4257760a701b84251b9cb3a2d0815e03582251b8c6e627c86e1828ca7e2a18131827c0e2035895d826cc9a15c801574ecbc68269d3a330609b01b9c9d825c5fe14c6093218897a250608f3568681822c082093a045821cd0621c8959211cb1e2328cd6211891d215c8a22f7808e215490328f8901820cbd62f98e0d75ecbb275e607f03586ed3c0c9da27b8b4a3c083a181ec52e14e8156169607715d809606c5c6315ea055704c5d614c5beb6fa84ae12999e96fadbea6775ac3704855a6b0485b21681a5716dc0a1509c596ffcca67e25abb6ae855a7025aaf6b19ca26995a976a5854e1569bfd6a5daae1509a956a8daa2718854e6b35aa315485666a860532fba05211760732fb845d0bdca3a0bd606f05e824981acbf6116606769c854269a60630258455817cca614b5beb12a9be9816c4da11560572fb8459814c02a00b9d8938cc3861e3878638c83cd813c9462a3ca8e2d24a9b2a68e91081c20607e8055812c09a811c14e069604305581a51bbc49a3798c2e39a440f20f9b49101c40610386ed80fcf0e3f58f0a2cc81ce2188e9280eca9a2505ef33c1817a2c39ef180dcaba2af879180ccd123998e622818de62ae89ca66a8bf2684602f236805531fca6631f601b14c8ca63268d4573be01a0f483ce0c89ced80add8a3994117045810a0155fd30259fd1346ce5e3468e617f5c9927f560273438d49808c1220a0601f3128f8e3cb5e870e183cd6dec876079895d6d2c1227a15b3f6d286966cf5b4b6d286a26de601b0df831a0f2601737286e9784c37e78460130df8ae5803c082069600b2318945801c17a20a9a61193c64e7f99ef93cec2ba3ce600314487857caca727ca5e9f0c89e9d56cc2b6291836e56c5fff33c9b09504c3020bf94117fec1ea0f45ff71699d161645ff33ec8dfa2245fef2c68b5d3b2cb060c08ec978ac36e78a5feb29780f27ac464f0c1864d68dc2ba68d5fe73c48f817f8c1d67e6df9a0e749032bf882a2405b3f1a49b3d3cecb023ce55b30c195b241e4dbf3708dbe5d05e6379885421569a9d798da8a1539bf14f9c01e7984a4f29393e57f7c2fe56c9e297f6c1f20a05fd703c8eb54f9ca4229793e5306cc1e3068a314f5ca3a2918a3e4f553eb4fa8a525f35fd32fb858e119433f0c0833d7f3c82a26e5fcb008853168dcb0268d5fc715f83457f0c5121e45fbf1478ba97dedf7a22a5fbb3448e657edc2b20cf5fb33438db50bdcf027dc42eb0bd80260ba5faf29f8c6e22a5a370c09a357eac6721978db17e9c15e0155fa308389697e7cd163525f9b7b689497e5cab62d45f9331d8d4d7e3c2ba0cf5f8b05585317e1cf763b85f833458961793c0ca7935f7f50b8e597dec08e75d5f773449cd17dccaee2d25f6f34389597dac1ca0ea5f676848e597d8c0961195f5f2f98c922ea5f5b03b8eb57d5c65e7d4ce2a1e35f4f073839d7d2c0ee7975f472fa88517d0cdc237f5f373968ce67cd89497cfc36e0e85f3b21e8a317a8c1ce7ab490326d9ea22405f373f78f160e95eff7bf839d7cccfaa2245f2f2fc88497cacc7622e5f2721989597c8c09a213493f218893d7c7c1e60155f1b2158bea24a5f1707d82020155f133c08b497c3cdd23965f072d08a262839f057c2c6723595f0739a83b62b95f032fe9d75408cfd6408501b26e9ce24068b497bfc9ee2505efb0de90797bdca7278d5ef33be83957b4c17a7b45eef1fe83c97bac14e06a433b0ce89bd7afcb020ae8d7a26f5e277899ebd7b9c7f27b8ce2a3975edf3968ce60ea8946))) (q (q (ReplayFast.packedGroup 6 0x2ab864617b8f2606b98b61d998b202084a606898d600c8d3604b88a224745ef2b28ac61ac85ed270d8b6600876612a840263545ef1e385ce1e545cb3ae800a10a800e01b85ca191826a09b85ee62c980212b98d63088c4612346af1978811172caca2b185da172879118bc26a793442b182873e10a45ef01b800a0038aca2b180961ac845e1e387962df815617b853101bcb422cf806e4b498c915fc09681c44032f882c3025845d01bcc46202400b002840262398ca3c9826264c400b100868e2cf8b362d0800a1ac86ca1b3806e6079876622987262483f201a83920a38d560cc87220b0880a3b5875a3d9865901bc00a1ac8aca2b18b3e2d0806e204880a17d879501bc6ce2cd8b421c987220fc86ad002c4022ce8b42002806e62c987a11fc262178821d01bc402002800e2cf8b4201b981e61d90125ff855a18b942a128857e11f987d18bcb3e2cd8b421c78736204862e0fe406f100800a2ce8b42178821e0988c81002d83e4bc98ea01b98c2621955e602800a12789c212898fa1808706575cc22123400b003868e2cf8b4250a84261c78f1a2049d663da85f60029909557cb362d0835e09683f94bcd83e15698e9100c4024b4cb362d083f21cf86093cdd67239f96813aecb3e4b48e7e3a1960539dcbe213a8c8f022845d100c4026308c832cf8b4263286362048c471c98609100d82a10098de630800e34b98d263682321598e3e4bb440360a800e100855a15398b263098be1358c45100d82a0038aae27f98c210084d674f98ce1b286ce62599aa638839226c9455100c00e1a398b210098be311849e8298f1a7598c8e13198b5311c64617398c9100d8b201b868e1dc8f4a74d84322ee8bc663598da34d98c1003c00e18a8401288ce6e45646af55786ad100d8c21008b3e2d099325768809100cac62b2800e14487961ae840263049c363a980a12b9941194cc22125440382d873e10086ad182cb3e2cd8a221ab8e8639c97e9142c6523db9041003cb3e2d0800e142881264c450b1c8800e10ae0b6630400f10a800e2cf8b421828d3218f850a20487261abcb3e2cd8a225fc8e7e5f9450b2cd8b4214287220fe98c9142c49e1b9996663f84aa142460b2d0863e1ab8b3e65b860a20446af18f842a3c998ca2d08b3a0878b3e20487261c1987662d85ba1ab476762d98b212898011d8dcb674987711b9cc2e12346af2cf8b365b096b639d96bd120c6b21e3442f035848910ac48210b9932120800e2cf8b42203842a14686e6270876263e980a12898e910bc48210b9885120c42e2d08b3a18f821e3c9987510bc6ae10b84822b28ac61d9879218f87aa4bc46af10b84822ce8b3e1d9991216d85ae65b98fe74486ad303cc82330476715c86af38f9969120d93210bc00e2cf8b42204880e10a86de1d6865e1c1876210b95d61ab98fa02e868e64b994e10085ba30386d212098a23cd8eba40346af10a8b422cf88122cd872215c83f2311442f10b85721ab968e12987655fec0ca124568f38f98f1578c0ca122555f38e98e1311ce3e636476315e87611d9ce3e66147631b38e3e38e998d1abce3e640442f63a994212998f9100ce3a655400f10b955e14f868e00386263c998ca62c85e217385da61d98be1ab98b5003c42e003955e10081722cf8b42164851264c86f6202442f003955e100817210b859264c8b3e2d0876e203442f10b842a18f876110bc42e18f8f2510bc572557840214f868e2ce8b3e62c98da8298bc63cb8f8e10b98de32995d634998d63008a22311442f1a3a0a63cb8ea26368bc610b47633c998c9195c7621d9400f0038f26578865618f9931578c00e576cb362d098453c9cb362d083f5003c00e63146572b28ac62cf8b42202862320480ff1448795003c68e14f840255798b28298f2a3ab8f2675b8f1a3d9806e2ce8b4218895e21b498e22f38d5657687a61f4865a1958d7e00386de37c87520cc835a60080fe08a822e630987618a821d578d8960e495d9188cb3e2d0871e63298c21888811557caca2b18b3e2cd8b4255786b21e5878e15a851220487220fc98c1557d55e10d87a6576cb3e2cd943a39f9445557c4362cf8b365768e7e57855475118e7251052d32cf8b3657e8e7257f46e717c86e511ec0b611e50132cd8b4209c83f5288cb3e2cd8e7a287ce8a3a097ed286c88e31249c32ce8b420308225182cb362d098de1c883f9142cb362d098ca603835e0fe447f1c18811100d01214f868e2868a1e28889fe10089c23c68f2e7598ea2142857215b98626128bc6173847e60c983a10b986511fc5ce15b8b3e2d0860a60780ba3239866575985a551847d323c0ba16e8479182c5ce2ce8b4218f821d142c40218a850915fc57e17885da61f457f62385de63f450b1a3901210089c23cb8ea214f842a6139912162996a2f18e3e72d442f320968d10acb3e2d0955e204440340492d214f868e2ce8b4260f993210a859664284023c68f2e7598f6a3e3800a10b994e1dc9886053822603580ae) (ReplayFast.packedGroup 6 0x738a4a2c988624058a8e3f29055579cd127c352db4b680f257960eb348a0e92ddcb7635f61233748e0e31c8745847c1d60ea611b4088941845ca6a66c611331b88b1797c0fa797610f00f804a20782122575e8b3f2822207383aa0e989ee7a2610b0bf83a9841c1ca09060fb319a0f906ac09606a6103282871983fc1ca6c860fb3158ba9234c8d205b60f7337892983cc4ea35360eb07ca0e93b6ceda3e760ef2bb89b583ac8ca25848472678b3a232a0862115da32ce9da1839cb3a232a0867328cd63339d45838c8ca7e0533b0759339837c37a6384a8f3c382223f590162a38941836cb3a8219d4575fc3a61709dbe3c34a933968ce681383a62a48aa22d2902225148472119d7d210c8ca8218b3a2199ec67518cd62109cc9751cbaa73d9d45835ca922d25eff23181ce7bf604f3c382223f590168135c4f31988a93e4c8ca3e45c2321c896568bda2e70884a271360d321c8a311e2c78a0e75a0b682942d26fc2b626f415305481b160bd82e39760cf2fa9d75832c09e0bc60c7280895d411c50641146232af862240958b30b398b182fc64a74660bb0c183a982dc41e1058719816c65e8166023190a02161fc86661f60b3107841a1e160af337863e1694897218896e2255df7396983a50b5dc70c19dc541ec30641e846e77d60ab3f78f160e760a72aea0973978e5a3448801824ca262819d1331d9d1172fc2fe72f839d81dc2fe0c193c9736c8767365eb354894f220a95054cad7467ac97494c8d3464c8882a4ca58b30e298b17c6df1a2484b772dd905981cd6a207392fd793de4e0e94d933648d65750c7ee8004f730a3805e7508f71816c7de800602f539896e543602704882857f6c0d60845ceb20a9cea7ed5fcf1d28d0e2ad8aba2569fc72898e597edc96e24f58872c6988636d5faf1f094dd7dec2fe35e5d5b7568a317ddc51280d5e8f25c9e8d7d5c8627b65ceb73a9f557dbc82a7d55f6b3b48ff57c7c8c67c75f572908afe26d44871f7848618c861d7b6c1ce2319ed906ac57606a5f432fa88494eec1ce4ee5edb0ea9eda7c748df32b88dd3f6c9763f65d7f73d8ae5279c1ce2318b0a2cc837a38483a675f8f062798ffd7c7c9762505ea326288c67a85f032848e597bbc7ee7dd405b29880597afca7221988ad770c81e7705ebb2198a727de98d57acc82a5d547f737a87f67ee5e4f74782416f4dbd273f9bdd1d2cd0e1d28b5175fcb3275f5db737a8e5975fc8c60738976634839e2789d3b3ff8f0574dcc763505d273ab81011abc7961ab8791744c12222e5ceb3f58ff1710cd0e2585c13025993136acb862e88da94e8c0c208452934e880f64a44e9b0299f010aac2aa3a65c0b41782456fac6ca698c09e1185a0f0538211663cb6e5d75987122848e0378c3165ecc9a14d596f104841a16442970a586b61a0596b2fb8461659c1ce250595703081250b0cbf616082c1653cbf20269d75652cdea39949ff27f8ae5650cc9a14b593f2fb846506ac15606a593b0779f1d64ccbf6118592f2f98da5640cd0e640591334581f2258590b1448611640cf928098ada2358c667ae58ff5c780f24c358fb3498d4963acde22e998e963cc86a30e58ef32e817e23f58eb2199e423ae831d638c1ca0e958df44c98db007802208458d729c8f89634c8c6073839e633deda25058cb1a18719631c79e1ea87a258958c33168c6a68458bf703854271758b720789a228c418f063819601558b319998a162acb7e2e38c79628c30a0a8516b18d9fd944cc8ba22b8bde75d512f44b9132015510f444910e0155167459916a0155897460918601558931fa9e85623c7ea72a588b07c9eb5621ca022d5587f07c8d22259587b2d58a02282895e2b783c561ccafe7f34f3b1589d3935ecd7a3ce586f0c09fb5058cab605850772f59075619ca5e7d053eb29393e9618c3067da47e71f99f55606ca5e7ac462f2cf9819132c4ca18b58573299c11613c15681d584b022a059611c3267bb583f2919ebd3e4cb3e3e4501b28e8aee4064cff2988cfd60ec66a6825833259896221da02d60bcde63779a1250b8e61254cae6058c162254506f231906d60ac3860f15827231a091607ce863a29279606c9a22078a863748a31603ce86492580b2988b166645803136845d5ffc4221579a955a3c77a2b949032628901582e07a16552d305e9a6148bcdea4b4521748b8972261921548bd22e25e9211576c8222079f6d557dbea6839c0a1289c414bcc81a2079fad4bac4de10052e72a189a22078dda4b4c31628c50130ae82b244c42f70bd83a13c9c7f20fc4ed748e922a20a924d3aec1de236895d33fcb162724c83144844e1644c471fb9ee12b2caca58281ca4ba4acb07581ce4b94aaf0578ca682549c30268bea75f48a33428cfe2ea47670078022089460b074958d17bc72620445cb0559fc510ac41e106879501bcd662ea400f32c8ba9002c00a1ce8609002ceba172842a002800e01b826a09b89c101bceba172842a01b800a0038ac2)) (q (ReplayFast.packedGroup 6 0x20ec18608742c726c8bc20a382c632e88390b0c7061b9407b154a25232d853e6dc8d8621f9ba26e99a720259b9e135807a11586ca6d0407b01e82c16edc07a76e5ba38949b7214f9d3e1359b9d361e2526dc9b9e135a2526dc8cb614f8d866eb840269c4d878949b7214f8d863e7c09e1b28455361e26e66fa2526dc853e74f9ba622280666e78cb66d09a720b0dd3e6e98bc202582c21159bb61a389b276e8f9e75b8e423618d561ac9ba189bdb9e8949b7214f808a32d84da69c826a89b6273031834e049626f6a581a1894ccb66ec5a738949a721549a8189adb721549b856ecc55e1509bb1899c4ee0d68755600c08a60062632898e0d897c54e1569b71896c6ce135a055895c54e6eb6253159854e6ec506714f81ad1a7c9b201e828e355869e419503b26c807a355869e40e624f3a097b1892c3e204461fb0dea1f9891c5de7f65f9729c9f967c962238889871611d8462b88b69890c3fe0fd830e7b0623f7a78a3188ec86225f894988dcad27c358ef23198ed77acdd277a6233374a1c638344b311b84b188bce865c3622b1fa8ef1889c2b626e62233f98fca7ed621f3749ee1886cb162988d9e602a1f279e49bf2c189bd845cd9e8456217020812a884c032069620f3749ee5882ddb266a62070c383da60a62030f98995273cd9e27361ff2ac8a31747d8e2747a10587ec2ba7f761f707a989187ccbde38361ef2de8c1636c8e0d87aca7e22e4bb32fd8bb16fbc38638a87f21e444ab87a9bee12a9a2d87ac42212b9a2d85dc8c685d894125ac7fe0838e6a2b68ae225a8a2a0f561e72619f712a6cf0e3f58f0a2cc88620758a9a25361e30ad80fa3fa61df1ea87ce59061db00e8046086479b107841a1e661d722695dd874c9a61a161cf0c383c5872cb9a1a261c32c298ed48bcb3e48b43130c4907d7f8c5566fc560f3439f0d512d44a1f4960d408dfb62928af24085dfb09b82560f15d3334ca1c54d2c3820f153471379d314d0ccfa7c9533f0f69e31194c3de265447f0ef847d134c4d219453330d8834a28c53270c383de60a531f2188a5e27d8eaa728530b37090794bdc8627f850234088b49384ce124cf8e864d152c327a894d384e1ca4b08b324c2837a4d18e1239c8e824d2934229da1c27338ce63448d0e4c992f64cc8b0a07588c685593133c18f0e3ff8fd6278894d4c2d34687393124d1a1d28758e2a87292c229d8dd28598c462db8ce64bd930a0c19cce34393264cc81d62319efe7b78f0e25b8fd64c7894e0fa8c6e2179df9875d3463a09e924d061cb4d1a1ca874ce824d061cb872934a39c9345873ce724d240e30388491872cdd27b993121ea9345870df0e4d18aba7aaa1c1871cf223889f0d870ce864cf61bf29d8dd238361bb3358ba9772c2ba3fa53d30f29dca0f552db3748e65003c9a22698ace2b4800d4a4d2924b680fa03b931d4a4d2924f45c17239888620c499729e9e351c4c93a26540df28287120375bcb321850d125ccde24940df2d984960378a316d9d81e4998e824955b5b6d68e863a096b16d6d6be3a296b56d5dbca6bf85ba6e45b474ae8e824ad5a9700c802204b5a776d1839269d46a76a586a21a986926d95a976a586961aa9c156a5db561a69b596a1c7a61f49645229da9615985526a143670d988a604d61b7812a08a22b587b0c9987a86ccae20f55eff075a0b9760cbde31e5ca32969d81633cd16351437f0df83c53facfea61c583f0ae8fea60f4edb3f282220db9efd3a7c1d60e98f0263342c70a389b235582c63a78d8520ec2c63b688391b1c6c672861af2c38b125e961ab0578539869c7f20e19ee27348a2e2ab83d565ad96a1678455868c08a862cbe21185a6305785292ecc6d66984a1b2ec8c0a2866187862a185867c0f6262845181fc3e27bd46ef1bba07e0c883d5273ca6e2734cab32a8535866c1ea76a619711b85c5864cc9a3258791061c95a2588876084406b01a8392061618f1b39931862c55e1569abd861dc0e1599a89860cdca1bc617f32a852d85ec8c625d81d2251a17777f9de17a5c99e2698db10f4c3de0c39e960f461733709dc561ecdea39a508f07b987a0f88ab62af895e2a9ca2a0f149f30ea83a627b89f22a88aa6253908e393616f260a13e813a16b40589dd0f4c30e0f783d1859ce2a3966163009801e1a08b921254e8f1548e8d857c76e7314caf32b8531856c2b67f761570de83a584cce7e3a197e1835ce8684c49df0ea83a6277a0d5813cf0e8138fd62768949854ce865d9612f3a1a12d61ec3e261e41632b7816141dca7e41d60ef28ea0ed7c2cde27c2587328f9871775ddda775603f25fa03d401ca46401433b29183393d0c96e3d04a8f29289920738a8d853c6c2852cd5a36c569f07381ca5a760c3260a13e83061471e3879617d881182ac1ce82a8945850ce2a7c34f5b3d68f0d7e6c1ce2608a9227789da7b78aa27e64a8f2188a8d84fc9827a2613b0758a9184dce7e4a0613339f979584bce7e5fc612b3358d4d849c982) (ReplayFast.packedGroup 6 0x7264f137fc8fd1361c17a79349cb30f8d6a61949bb319a129252c9ca1c7cd9e0b8463300f80520cb98b5103c0f221881d225f824677f89490cec40e50a863226e8dd20ce8c461c78d861fd813a8258e221ea8f1143fc0fa7884f13374813a1fd8d1259c91a646896365558f227be8f0a68e8f124ec873e6314f1358892ee18d8d49361c71e18c89ba374833a311963e3a196451c7c63226e833a1c787f629d8dd23118a938298b511c7c63226e8dd204e833b18c89ba374833a1c78a9243f8f127b98d853c4d1a24698f1143fc6322a4871e0ce89ba1f48dd243f91023c49ee61ea94513d6c3e27a44f1329d8dd22d48aba7c3a0963408cf66058e0e3189df52a4d6161f187d2513471f18c89ba2db87261c7433b26e86320ce87262db9ba618c833a26e8b6e1c996110cec6322a48a860ce93b23a193ad0cec40e50a8a92512863226e8a861d18e0a29a8a7e28d8a023c48e8658b964e59880fa0ce44b320a8f410cecb020c0846e0d08ee23bb8f763cf86e212c864a1088e3a1b682a60ce4f1359c963659496662bb9e5e25e89865979fb25954a9318c89ba1038aa22a494492a8cb3e1b9a2366614a9318c89ba374840e50a961a518a1661fc8ce63438a923a19636555965e11b81d63d69efd2a4d62e553965a11b83062a485c63d78f563c48ea63de839e1bc8aa24b0546318c89ba103942a5198e8658d964611b94626318d0e5978d0233d91a24698dd26058e0e31b8d32594897a70f54633a1963646891a618c89ba88c8d6a6e9873e36793b25998eca518561b26e8632887961a3a19467519963d586cdd23978e2288792da46991a23c8942e3838d9a6e954671ea96713cddc321d79c3526ec9ba18c8f3629d840e50a946639c96265949cce595961a4eca1e269c56330f99e91589d46639c94614edc30272849bb3cd93b626e946751987d25a049bb81f863229d9e6e103942a39c965651892ee7bd9d8631b8b0e05e83de2c593b25998a460ad80ee0cd8ee63bb9ce23b389ba092882625d908659753b73cd86324ed8e725559d862c59462599955a4ec961b1cf87c2589555b0db8a4685653b73cd8632556961a58e87261cc93b60bf9d865a08b166e8561b3cd86327618b16519966a1f095b2586873e4ed562b294986d588ca52554c30272948472c788452a4c1ba075965a3439c422598ada7f1463318c8a91517cf7a1b84f3b2f68da62b2cb9231e463318c8aca10389961d446338208a921038aca1d486320f78f3a76e836e103942a3a09636370907a5129eee6a14ef32639f492b2c6322db96311c7d8c66a19451103c40e1cb871e18cc632554471f103871e1cb8b6e5888e826e9440f5178742103863339c8e7a59e440f51786321d0840e7b68ef258a8f3a2b2955359f8e825a04f3b5548e825554acb1039cd218c8ef229e9eee343944a2b283e678d4acb18c8a7a7338ce6103849e06b821e2b29a5282e9b223c384d634b9dbe6c39b2e6ca85c232188ee3ce5edb517874258ccd863a0a1dd58ad6323a09635517d45e1ce840e18c9eda58aa1fa513879e51461fb517873a10386327b69a8658ae21e58e93b60c0962a5a05edb39c962639c9ed9584c7c65845677291a1f959bc0f2772545f517966e3a08e7a5a0566f51786323a094627a0a26e6a1961f8699bed18cd61e18c966e3a0967118cd61e3a18631587c73a59d961e3a1962559dc73a3cd840e3749ee21f19ba54dac36e7f7440f103936a59d87361c7945e3a08e7a820a2765a087f21e9964589dde8289bd3b258d955656c9665820d45e3a094614c7cb2a4c75f9b03c9c0a728545f5179dbb1f4967959dc40e59d962358887c251756773a096177b69625584d6161e9944d4dac40e2a4c6323a18e8259b463359c8e8a59e440f18c85aa1ce872e1d0936a5848f363749676589963659c8a5276e88025558e2a8598ce6343965e0759efe7e68a923c292ee25c897a68e96565949dee10382ba5995dbb1ce96261fc9db959dc73a1cb87425848e861ce87c65874f373cd8e8639c9675584d36a584961a7b68e7258e830258ade826e8561b5898e7258a561329d936a82096128488d6a5138eca7a09619894c1d2218a175820ca764da87c658da12235a94623b29a717b6c7c25185d6f362942d4eac1d285d536b4da93a91d2c74a3439b432ae9f0d4dac7c24da4feb03c8fe9590dd0e0cf52f72bc8b491fbc36e4bd47b333ca179193c3067b6463351286321cd87421ca864e39c8e8259f96227bb87b2590464f59e962658d8e7a5a09eee1ff9646193955518cdb421ce872e18c93b258996361fb968275b95561fa9dbb59187ae5185d6f39f96727a0966656c94611fbc7ee6e9d8c659146333a18e7218c961e59d9eee1ec963d18cc6327a09ba518cc6324ed5ba718c966a58a9a3658e46333748a7631c86327338d127c38d3e325a0823385ba359a8d7a58a5b436d08e723a0967e7bb96421e9945d6d0d67a39e96827bb8d87361964569cde825994d871e99461)))) (q (q (q (ReplayFast.packedGroup 6 0x47b90f275c92f274283023b792364898a8e40192492a3cb1a2c590c616ed2f259a43ef4508f5a08596820fb44872c683e274243ef085914259683ee1218f5a480448788391410fbc2164508f5a49a4217450912a206802e2e780522e582160fb84862d08af62bc897239b8a8e4bca20e48a8a4a3c08d2616e963a1c992e629a91d20b890f63b590126db45bb2bc897288392f248a8a4a3c08b9600f91f212685ba0f68b4a43d8eb645645bb8838af225c92f248a8a4a3c091be2e7804a4088b4a4058fca60981ba16d85ba6d59b8e18f85313c0d45286690f647c915a79d8eb7672964139bce466974af759691fa39fa20e48e448708591425968af6121916e8508e6d121d12a596914208592f24858af659ca142121821645092f24858e7e48e922a47c8af22928b4a405822272b9159121e1424bc8f0229482fe3ad8e7e48e922a4bd886240582223f2a11e41591be06e84853adc2fe39f923a48a91962bc80fa3ad4f038508e7e1cc90f52bdd2f2485965a44a8ce62bd8f0245d902245c4f034bc8f024848a4a485965a44a8e7e48e8ffe3748e2a46d4f034bc921644a8ce64088af223192f23c092260db8e9e46c8e7234492293c0ce864544af747e91f6288ca4a7ed8fca5ff43ef0859142596912a0fb8af63c08a22339912a85b9b5139bd8964614a23288920a8509a5d288ce6e288916e8509189288d672850923a4698a213ffd1fa6c192393c0c1ce433916e4619b066254af74509a5e8838a8f3a1965a482462f0c3804a00f8ffd085d14246782160fbce8642f4217450919e2d183ee6e883f60859b2242a421700f919e0129ba2085912a00b80522e590ce61d92e61269afa18b8a2e2a38af6459846e1d0915d2bdd12a42a8a8e433803e467804a0858b962608b9e4348af63499ffe47c4af72d1802e014804a00f8e2a2bd8f0244350d326098628138ce6859912d2a3ca8e4584f030db8f027cd4a8f2608a8e4bc91b118bd12a6e890ce00f919e01282162e58b9e18b8d266c290d244b8e6e46f512f2608cf24628a8e4bc9229434d28a33c91b9433c1ce6c34fff3ff821a60a43ef450912e0fb90aa43ca20e39b90f50fbd12a260894a4399f72405822200b80520b990c64678b46012803e08590ce0fb81ce0db9aee7d382be0c190d21c990d544bd142470919e42a917a2d1912e0ff811144bd12a25290aa45e912e8839b2d44bca522608b462bd8b4a4079a3a4058b2a00b8052012803e0c091c644b911e26688628838ffa3729159471ca5258a833e0ad924a471a20e39b9241470d2f2450517b4678b4644a8af625292f229489822d29016088802e01482e62d183ee00f812a45e82fe7d3a1260db911d45ed17243e917a03c99ad42ad19e59692f247d911a42a8b4600b805200f887e47090da252812a0ff80f20b991fe66bc2b666b51c31cf87c247056733a19209467d672596911a20684961f2919d6e8d67a697567359c9b236979b073748c4559cda5e59c9b222d189a22078b3e37493320fc56730129b2200f822644a96726d49b060758e8646e5b533a1918559cce8659c4a2328891516cbd1ee39b91f16c8e20e697ce7e3a19289672c2b249091d149eccf26cc514345087d249e4f4700b803e04a881a014804a3b782e63d1911e44b909e20a80f26724f476978e123d19219697c81a0ad9b52697882a05e90ad6c3c1d24585a7b0f6830e1ff9ff969cce824545a5339e8e824a244970678495634c63e0ce58c72c69e1562dc3e23b7587b1fe987946de13a46d524f43c80f2489524320682a60ad924249357ff40592f5229c33a5ff88a5625ce6e462588f7c49f3d2c4c02e014804a00f98952bdcaf644e8b124994af72bd8afa454565b1ea965961bdd7248d58673ef8fe623d8e3626d56a739c92695a0ce72499567f4568e7245450c3206802e0128f5a75c92f23b790c248e81a63b5817a69e567b0c3862d59cd12a25e92f2489566b00b8052012803e443912e427912644783022919ca203c882a3bb8fb73ed8895252c81a00b805229a8b1e252999142cdd7242c52f725c92f5599ce720cc965e1c79152598d55a492565f39c8e7e499565b1e991511c7c81a00b805233f871e6024ddb376964d595ce4223d524329a8d9e274512b44a87d249056532db9ee618c564f2cd8a7662d564713aa1a158fdbb289a563b3768b420c998b558dc36e7bc9f3d2b1cad22b18a3158bc1ce5a94a1f287a12e5fa56273369da5586c5de75a56172fda14d584c4e286355578638e0d250c86220a88c62259e0a250554f02281312ddc9be8898bca2dd54672b7891d518c2da84554530c383da623544f367805923fcfbe23f4fff0c3988d392c2ba77b49e32c3836e2cb88c625d98d27d3a0aa2788f063928ffd512c7fa652542b3fe8fe67db53b372e9ca1469cb0a23189763b6817a3ef91a54ebca263739ec94bbc2b603c98724b0df6a81b51a738f88fd356c9aa80446c735686c52a3c1ce2a3a13e85a51a30c09029440c14e) (ReplayFast.packedGroup 6 0x38d8dfa58084a663d50d72b48a123968e5e1798d6a28389fa1918d2e34c84ee648991a6478e0e60188ba38d8dfa223978d369d92a43890d62f99906441833a156983643e98ba269899e0ff873e36951072ac89fa2d450d764a90d6438d0e20ce50fb09b98b943dc9a6267981143cc88e64650e716683390b9d8ba26789aa0d482e5438c55e150992127fc9fa27f471308d88e61c450df43785661549a9d437dabe1539c5d436c8f265c50d72f99e9523bc8ee65d50d328f9d91425d59a3a195a51c3c2a661c447f09883be0fa83be098847e1c383f511fc3be098847e2ce83f64258a7a2d48ab62ae8e5639689564cc50cf5e38e865e14e572898e5625650c72ad8959430c36e75f4a1f28790bf39f8e7a39c97e536be24e5eb4b132c4970a39c97052c4ce7a3a0970d1c3de820ef85e2204870e20382622c490be11f8b3a1cc83621ca87222d4864636b8ab22ad89d64cca08603689560848d3a011962542fc47e17882620ef8d320fa83f67f38a7a20388122d48ab62ae8abe061815e1bd879542cce725f650af4d68e724d750ab39e953d429c0360108211428d6f620a96d9427cea233150972ac82620ef83ea0fd909329e8b51415c80276d880d408c87e7d1501342488013f8c77e5a347133d088863e68fe21c44fff0e19f513e9e07207293393e5c84a7cba1f1037ca2e03743ef2c283ed1a7cbca1a74ef32bc8ef13d1ca468894f432f09c153c0c7ca6a14ed7073a16d0b0c6060b049bf29189bd3adc8d64d0436713d836539bcbca6ed45fb17ea15d376cafa86b4b132088b11058cace0584dab0229611237c5824ba457f163857d05ac16a2374caf05a8cad361d5da00b4d2300b9dd533fce2a77d4c4726998e92e7ca5e7f74b97067a0ad2c4e10e00b4af72be988d275ce2e7c2496b861881b16983391fbc4e686347bb32181463e58c063e98f6a4128ebe1438cc61ee818917fc1ea69843cf2d08ae628583c9012c41a008804a0579ced0e0da6214a83820f343ef25d98ed046ca820468369085c5fe574412b348830e1ff820e25a83d62899e9900bc12a37c981e00b403f07583a500bc12a00f83ee1fb89d608590f25988df2206802d1fbc12a275912a04a803e0fb8a7a0dba2023a090be73381ce48d86d325d8d8516cca422668b2a21894290fbda7204a43bb29e83e900fc7ee16c803e275812900bca6233f980a1b4802d00fc12a0fb803e0ee8a0a78d4a8f28b9ee50eeca2e0ee9ee2694403f0fb804a00f8a8e1fc9d527b083e20869cd217f9bed2a3da5204a49d73a092651fbc12a5968e82482471f37083023fe40531af86c2275402f206802e01482e236a89d118be2427a145b304a8df260743ef46182173a0812b04a965a0fb916e450821644a85b24628e722c445b375c91764bc917225b886229d8b363748c46594963243e90a2433a1750fbc2162cd9142596912a0fb8dda4b982fa16c862e436920e75c92f21fd872e47e91f646b918e218896e29681d603e9e2518bc5b245082160fb912a2cd92e6206802e00f8b6e43d9d724bc872e48e922a465813225b80fa7a08ed668845b345082160fb8e722cd92e64bc872e61b9e8245490f2489919287892490fbd142085965a44a83ee4759d724bc91de476896e16c91f2374a1667bb964e33991aa0be87ee44445b375c91de4bc91da18b85b2429462f58c966643545b30739ea23f78f16444836e0e943ef59683ee44687d248243ef0fb91426c18216450912a59f87d272b8f0e3f585b242f96321c790f256c924916cd2f275c92367a892250fbc3ee46e87d244143ef00f8b96126804a04a8226450821629d8b36596912a2e781d60fb880214e9b1a6c7846e16c918e6cc87423498dd218c43ef44a81d60c191420858a762cd83ee18b8dd2594963275c92f242791267d5911d18bc03e2e5804a04a822644a8b9e349881249e91590fbd12a0759cae3c39dbe1f491420858a762cd812a0fb8dd28599652339874286591910fbc04a00f822644a8b9e2e58d26204927a4a2421708592661f4913904ac21604a965a48091420fb926516ec07a6f143ef88396a504ac3ee450965a44a802e0148a7658e862e0f7871e0b98a8e04a85ba29d963a596912a00b804a00f9d724bc81a659a8af68839e3e47f8e6e08691ae0ad81d26914af7206923a3b599ca4b445bb43da20e436412b29d963a0f78a8e1c7812a43190e675c92f22c190e2437817a20a8a3e3d08e72493412b1c78a7658e812a75c85b904aca7658e8a8e00b80521c782e6206804a04a91e275c92f20ad81a6477a006476412b29d963a2a38302372871e2ca802e012803e75c92f2069812a2bd92325fd92192bdc3023728b2a2668a467588ee23fe8e7221892252a3c71e4298e12425909e42c83024bc900642b462f0fb91422bd8a76596802e0128b562c681a618b920e47e967a4bc8f46436462f29d8af62d5963a44a862e88390c22a34e6f446817a47e4af75968af639c92092bdca7658e912a18b8e72)) (q (ReplayFast.packedGroup 6 0x1ea87a645251ab7f491aa09e808a65a51ab1049fd20458279469d3c23a193c5467cd067085197025a1892eec41e10486a5162c7c616244cf1338bb9464d3c61f4936d463d53239c952d462d0f219081160a0518739fa22d45ee0221d14aa707b89622598ade2a951772af879545cdc561509c052b2cb822b2516f15099f1459ca022818c3943cc82243c51632078822256802d457c33a454d15270385526fc515315798bd437d0de0ce514319a874d44ec666763512f3428c563525093055909144ad11e2565127280a261447caae3458cae257511b04088a9444cc5a2ea510f10690e281751072bf90d143ed0e235150f73518c1635350f3207895e00b50e3345802e22850db09e821635150d72e48dee63242f300a804e0bc509302081b1420c1ee258456314a9a6205983c5151c54642085627f850836a2854a6a74c1b3068c79413c04200981a1406c82a261901919fc67e19e8b9a01085353ffdbe66f688826f84f8f14483393cbd6be11b97393cad3be5a295665ab95b25204efb0bf8a522bd4b4b37485de397439f19a8d650e5cafa0db8ee23b99a3a0888efa407839e0e582322d24f1b2ae8e593bace2a60b478b256895e33981ba1e28e4d3acc2b63ba9d61151dc0e71785466af4eaf3ab87c21e794d93abd4a61e996d10e3c53232b852e0e38ae5028ca7e3749e51016d80a0288059369c7f23ff4d1f1b0993132ccbc201c8831086c15e0864c4b6f099c208d9afd308cd3222e466f2fb858660085867529d3e13788b917ec66e359406f10685fa01b4a4f4fa8a4e28e8a464fc4c0f3888e26347a02923bce2238988ed302ccde06789292f4ca6a2f48d963834c0325e9e5d2f6c1d25204bd32f78bda6644bcf34397b9268ca2639945df1778e2a2688bbb5b587a652a4a1b42483e9268ce2a17784cd23bd08280a48eb30a8879177c7c617743cb0c383de0f2469f2ae9d850acc2b22e746871648607798833917ade820ba45df38a858b1e79fad133c7d21ea948d132c9aa874449b12690da66044c70d78135129d8a666289b265d44a315e8339126c8ea23b447b30b8606126443326989a27d7442712f97f9108cad27c042ef11383390b9c44a0ce40772b3899e2ac80750b1c4360ce41830969955018c06264140cb139a18901aca0e27e88b9018c06263984d601898e62b58ad226989aa01a86b21a1868201fc6f61e4406b01898e601a8586648858260d8ace2678ab264380ca1b286ce626992a0e48e421a7807d032c062639806a64380ca2b48ad61e58586648858260d8ace2ac9d5e645892e23c96ca2ac8ace757892e1e99495032c06263986961a6989a2ec992901ac062639806a413806213598e501ac062639992a01a84d60188f9e639406b01898e62b58ad2267989a1359d3e64589b201a991e100934660d86b264387960e4869e53487b6515406b626806263984d674f991626c806a601805e2678a0e27e8c3e22288b659280ca0cc818260d809615f8456648868e1ac82c66434183267964a2b38ab205c81822489771060c18253940cb28389fa01a8c3e22d9806645888a2b3899e2ac929262e826e60d991a24888ea5dc406b01898e602284da2b58ad2267a18e64a806a62680ca600984a74f8bee1ac9916648990e1e589b2390869e1e99755032c062639806a626808a136a18e64a8ace2678ab2160858660d9922390839254889b201fd91601dc92a3a6406b022899e26a86ca0d682ed018c06201f9899018d8ba01d806a6478bba018835e64184ee09c813621f80ca63d84a6302a01e10940cb01882720d784ee04d806a28389fa032814302388a9040c08e833406b01f806a626407f01880860b9406b6469906369853e018899e215991601f8bd21a884323cb8ea23ca8eb211e842201a810234d85a1040cace2ac8082162814e24781a501ad91614f988201a983616299222398c0e34c992501ac232050806902dc87e04d40632b38a0e2ac89fa60180b66468102620823611e80622f58bde648891e64588ae23988864c6406302d980601884a263d8c22105990634d8d32003406311e991a6018102620823602c8a0e2b3895e64180b613c910601884264b592de3ca897a749447b369863e641410364190e260180b664184ce63d84a201884263c69d6611e8f2e3a88f2a301991a369853e2b48ace26989a22678a0e34d8d3264899262568cb22f18f42303a1da83e99162389cfd02dd80664790f2647991a02d980601884ae1098f2e3e38bba6418da608e823660d9882162992228684c502dd80601884ae1098f2e3e38f2a3ab8bba641991a223810202c80b662084c763d84c65868c023124427369853e72784262f38bba1a3992a43d991d11ec5aa17a85de649847a63d40cb26889aa10580ca0158ad62b384ca049825e05b4da7369990644190d635a89fa2848a1e3839dda34d8c626488e3634c800e84d925d438c26262e50d76418da64358ad22848e5e3968d6a27e8d2e34c8642648991e38382c2) (ReplayFast.packedGroup 6 0x19ec532008845d10cca8e0ff82620af434f1fc9cd10c4c7fe187430b3998e6228ba1b10afdee61fc8a2e7b0411b26b82be046a2021cf830a2e28ba60c48db286f431375c802a011841a10485de7c393960c4430b0af811a194873e1779f0e3408cf6344874a75ca2021d08dd20d3873286fa0961b9830a2f98d2e1dd9e927aa835e2af8cb61e59c6255787c255092ce56f95c225d88fd0c2c2be1d0811a26b86521cf85de7c38d120d38732374a09686f874a3408ce675ca20210c9e92191835e7aa8ab22af830a585856a1e5430b1cc89ae0c288b2653867a168430b1778a863748b3e0c2a08e1e5867b13f87c21f4926a5a18fa643044330af811a0d38d4d0e5c0826a581a50d3c73e1779f0e340874a0b28a861cf8742417431334c8395046c2be1d08a8637489ae1cf85de7c3811a2e28ba60bc8db23838d3234a841a3c0841a10491522ee411b0af873e04693190b2c73200b8a863748b3e31b8e063c89dea269830a19e411b0af873e1779f0e3438ce6439811a1f287c21f4924e5bc833a3b5863e4fa411b0af87421cf8b4a2a18dd24178e0e1779f0e343802e4579ee60b087323408cf63448b3e4328be610c8776046993281a8daa15e8022009876646a83f631287d24fa411b00b955e0d7835a0d3831228c887a0469d9e62880560b2851a73e42cb33882ca69d515f1f087d257150e70af873e51550cb0af873e2a18742353905f1779f0e2d28d0e00b8c623818d2a34c9dea1db8f02116915d3c0c596465859d0c2c0360c29f392a4c596704859d151c5964574397069854643942bf0af839646483965568a923c091ba55b4f033c08a930e5955a51543971d2802e29d8dd20e5839a2d48ab22ae8abe7c38cf634087264608a910e5d05e4b4874a00b8a76374a1427b98cf63408b5243298162ac8395417c7264698f030ad8a4675c874a29d8dd22a49e3e3c087a61f4933a5c5974e5d2833e074905e778539734a9b427aa51a71d2802e29da14238a8cf63408b522ac8abe460c39610a98150e5cb6e3749ee61d2802e29d8b3e86f983a3c8803a013832e34842bf26b942a08a83fe0e582ea1779f0e3438d12460839a556821e46982be6bb93964ee518351593190e5c726460942a4f592d229182b60bf87a656c9dee0e597114f5d4fe4f5518346087264b4918250a8b061e987d254c80a24d09716574d7460c09fd554cc7d21e98d6a3b2971550ad42a54c955a464556f1e987c255b553350a945650a9319515cdd27b9926950ad42a1c994563c094ff35aa14233d8d02361981676687d243b54573c093d702893d68508d0e55687d281d93f64f693e225e8af550ac7264608f031f487a626b92d23c092ea5c591f60c08eca5d28d6a40180a25d15183374a1427b98b6e3438cf6340802e1f4939e567958e55e91820c0981674b80a225e958145fd17e3a191814fac7c24c153c36849f0d4d7c7a61f4957d4d0c7a61f4975d4cec7a61f496914c6c7c213343c72b583c54bccabe0f152eb1e987d24c552e75d397468889749320c6260638c814b7c7a65d749532c889514b4c7a61f493cd49ac7c21f49575493c7c21f496fd491c7a655f51931f09191490c7fe0f2cb5a2af83c90acc2b242cc7d25f649cb0489f290acd26a49090b249392467f392d248d8b6e3a08a5e56597ba5ca836e78a82fe2e782b20758dc241e8f0a0a996f672f95f64028f7a03a86ea1bc87ca192846a27283394b5ccda31a8d4d42cd24e48d92de5aa92d642c97de1fc9fce2a39ee673497b628183e23399cce384a17a46d52df48d924e490924638a87f27f38e5e2a39cd228183e23399cce38491b64b4a17a3a097b94b5d1d25f3524347492414b4ce825ab49cb18e843613e89ca1b652932ca8a5e7fa897e2188ee23f2a03a1c7524f4939eee48d527b3a0959549ace824fb524f49190b25f7524739e8e825f852433a097d148dc7a648d523b07880e548dc7d25d552331fc862d48ac7ca0ce52270f8a1f53bdcef63ee521b8108595485c86a3494edb3368c663534b0f007a21123fc17a2c388c63b688fd484cada2b7878d483d5527e191a1480c37a387878923bc8ee60b485733784962158d4d47fc7fa23b8b692f3c7a62f351f73378496067863e40b8d4e7528856166d0da1664bcf2f391f547ed51e3a0952147dce8654851f31779f0d478ccce86e51c739c95952f3cbce474873e47151df1f087d25bd51db3298c2a34951d71259d5e2e551c71f08e865bd51c33378d3d46fc192781448312084f92f3cb462f383f284c91c688391d12f3cbce84c8a8e4714bcf47091be4718bce474ce863a297d9471ce865d54bcf603a1328508e8633d8d0256592465488bce3be981625e80a25e051c33a195221f096f546fce864fb4a8f2a39d5146ec7fa1c98b4946dd4fe1f4979d46cd1b215785666a451b36b7855a70a436b29e83de0c38369466cb1a76842e3013802a0d582e12eec41210786da2ee9199426d0ba1f4909946bd1ae44587d248151af))) (q (q (ReplayFast.packedGroup 6 0x1ea974126fc726464472f1cb80de04689be46483863d69d7229d89ae35f8b627618c6e1ce8ab62ae8c8a39c92960238d9a1ae9eba1e393e21fa87b24ef408f31b9dda0234d7f3d69d722c1873a3228d7e35a8e724a593da4e9898a43480f64b04d7f75c8f5a1ce8c8a04d8e724a593da4e9882a26280f681b8ec67b4a19e00182a61b64c8b39c93dd26fc72e04685e71f49405023ce0e28b8a2687a88aa023810275d81823538d3a2df9ec27ad85e6349472f0e180de04689ae0ad8c8a1f88d7e1cb9d8631b874a2ae8d6a26f8ff63aa8ed51cbc72675c8e321f0872e1c98e72571a1e25b64e331f08e725b94d7f1f8872e1c982b60e18f5a75c89ae38c8d6a26f8ff63aa8d7e7618c6e2ae8ed70cd80ea22c8bf27ea878d38cc72e75c874a35fcd7e1f096de87895c935fd7b257b977a4cb96ea03d983d322c2b60378f5a0468c8a35a8eca26f8ff63aa8d7e39c930e1f096c61ce833603b95cd35fc7d25d04c8b1d680de75c811a1d28c8230487c21f484065b14c131a3873a1f48406322971e87895cd101cb2e291899a3b283027558dca1dd8ee23b99a3a3fe88162f28f7640d9ce2860840630486e9322ce725c84c831f48a1732097411d2c2b629d8b0631b8e0e289a1ea22a80ea209874a0cd461f31b861d11cce7235f40df04680de11c88a339c8e7e4b7447311c87a65db44731e98e865d840df04680de11c862e2288d7e26b82ea0ad815a1f89daa04483fe0989b61228ce7218bc7d212d4473037811a11c84d339f924d11cc60e0c0847212dc7c25c344733a18d7a5c040df1c9811a056811a037868e13484722c18c8a183830275587763bb9a3a209873a3cf901e1f496065b097ee11b9f5a03b8b2626084b683597ca30f861f29f9085134c11a037868e134847339c8e7e5ad84724fd44d31838eca0c09d561dd8d6a3b888263dd873a1f496c258187ca11b833a1bc849636e9e563204473498925a0a440df1c980de056cf3218740df1fa847218b820e00b83fe056831a0c88a2e28287262d080de39c8e7e49793f67c582b63b29b4e35a86b61b280861ce8e0e134a00238c9dce57e40df00b8a2e2858a0a1838eca35a873a7768e0e0378c6248a862a800990a107866a2284c8b4d88e864d544731fa815a1c98b4207a863643c847235a8c8a3b58f3339c8e7e5cc4ed739c8eca35fce7e4fd4c8b2d0815a1fa81ea18d90f211c8d6a1c9860e3b2861f5d08e865cd460f5018e864fe447328b8a16282873a7768e0e0378c62183861e10688a273d839d0bdc7ea800841e0bd42933729d563b283021e98ee23b99a3a1dd8f7640d9ce22f2a1821ba84720a44c13304829130cc7a61f096cd2ddcb0626b817a42888f92aac20a73640e328c8c3203842933558a462cb8b062668b7635f8e1a4168e4e3d98c8a19682922aa4eaf0e187ea7f04c835ec940618697951b4d40656c95ad186c30240142f718985120e181ea51487ea0569cb2183879218683223208c2e73d415b0e187ea4f4411b04682f63ab87c23cc815a3b58a3a29e82f604695724c0836e7f39eee73396ee5a786d25b84f33056a2023b5c2f604687c25be8e865c142f705687220bd4e9f23189723a74c4b85497590bdc15a0bd8a7a04687d22ee973a28e8c4a569935a72b8f0e3b39cce5ea9fce7bb97c63e99de1312e2020564a3b0f79e310bdcf323a1922a0468c4a6d9973a56992720db9cae0c18f0608882f67389016264935a18f8ed628e97aa33784963518d4e2098bde33da0ee23b9d8a35a8cfe2004a3b3a192726d98a3a87992f63d1d0ce64097c53b5ce86264935a28e9eee3b597aa87992f6433987e5f14f2f1f497e53b5ce8649c9b66344a0ea18d97c6351897a3358cce4339d8a44b9a128254c4b0468c4a05687d23cb8a11264c982264898e3b597c53cbc30e1fc9ec26fb8da60d381ba13f864a339973a5af873617096023d58f2e5174f331f4811a5f94ed74338f925ea4c4b1f4815a046922a04a802e1ff9272344862a23b8cda351415b056811a2db8bb9254c3e2611415b046815a1f493fd056c11a05687d2254415b312811a0569fce7bb8a8e0f8834e3399ee62819cce1f496be4d697c685e97a9312c11a2eec7d22844a4f2c69e5923fc63a4b5415b04688fe056811a2ee8a4d254d5a656c9739056c11a05684322548e86284415b04688fe056811a3128bbb2db89523a1811a2ee4c4b0568a4f0468a4e3a18bbb55695a5293cbba5cb415b046815a23fd3f23a193fd056c11a05687f2293415b0468b3e26b815a37a83265128b6a611a0b66d98d022b48ae268483fe0f588fe0968c663538bea22c415b046815a293c9523a1811a284c7a65d949531e99759056c11a26b8a4e2cf8e2a0e19ee60d38a8e0af879a2818a122898dba3778de634383fe096825200b815a3a189ae5ce89520c091e24e68775056c15a0ad899a5cb97be0c0833e1dd8ee22098ffa22b88625e14bbb56c95992a2c3fe61148ff2a29d591ddcb06758874b3cc8f45) (ReplayFast.packedGroup 5 0x7c38a6a8488d8a50b91ca1eb92050a4e1161b28b9648a411b121a20e2f391f65d4811a1ed8339046cbce5f440ff2f397d5037c0fe0468a7a73380de880829218589ae1348e724d695a65af97aa0db81ca1ec817a63897c67478f0e2628ece5e3823e737886603a98dd046c11a39c829203788e2569411b0a480de04695aa55694010a4c29226f80de046878a0a4c0fe19484d239c829218680fe037811a4d697aa4ff872e5ce87e21f08b12197902676185e65e3429303f8b1a2d684d239c9cce28d875a18580de04693fe5af926e49d82b61f087ca48a82921018b121f8865e56e921214248c33378339186c61a26f88c1186c0fe0f89fee81fa24a880861a39c87c2101461b037811a5008dae5e4861a5cf4617250861626fce720378a11250c11a18580de1e248e355693fd230c0de046878b1e99769185c7c203f878a29e9cce880a22a1348e72037811a5c195a64d697aa48aa05a144862a5ce8dca72b83063c289e23de97c686086ea345846a1928b521858aba2afa1451e2c4d239c80de5c184068169229134c0de04684d11c3ca3e25b894118bcb1a83d450b2388cde83d891e05c856e15d882671c9c7e7008fee2f183721428cc9101c0de4ff84065ce45e726292ed041c1e20f9830e418908e00b8105101ce72101436b1c38369041c10601582d60da44071e98405134c7d25fc40ff0468a1e037c0de03f85e618b84d21f089be1e287323ca478b58c9d723729cae0c187d25b993061e28b6231b835e63589e25bc478b3c18fc23c2836e2cb899a5b68a3e262a03e3a48b765bc885e2a788c21e24f2b39c96c526fc7c239c9575134c5e618b84d1179c0fe04685e518bc73e03f45e71cf862d11ccdd6373962503fc0fe4b4811a03f8ff630440ff037811a3e485e63d5847229d8b522ae8abe26f8e7226b93ca81d87c23729cae4f18f0a1ce8f7a4e987ca40a86ea0ce8f2a19280fd3e4c0de0468f923fdd55a0378ff61c992693fdc0de39c872e55e4f9355687d256b4c131e98c113d5ce724e74f3f3a195ad38cce72567482343888227e8802d037c0de1948e313ccc63a0ce44b73a18e7e12d4ed739c935138cc0de046873e35fc7c235f8e7246196fd35fc7c288b9701322d73657f846e5ae4c835fb897a5f2474b12583391cbc7a61f08405037c0de1cb92d21d287264c64c131f4976d1d2c11a3208c8a35a874a0468c8275c931a1e98c11322ceca1e98e725c54c8375c8c8a35a874a3204c8b3b2971a)) (q (ReplayFast.packedGroup 4 0x121c2f603792350bdc0de03f82f61f087d2883970e1cf87265d08d9e5fb8afa4d894060c09fd65e589c65ec8ef21ce96050bde20e12140ff3d680fe0bd8e7e1f4924e1cf93f50bdc0fe22880fe39f82f6493450f31488790bdc75a03780fe0468a6a2678b421a38d9e1c987ca1f492660bd973248a96b6372863e1ce95fa6619dda468846e3df8f7a70e9b927129dbe42283be6c5861639385be3868e160528d8274a850d185c63e4978ce633c9c465f0877e1db89663518a263649625179d9b21b28b950bdc2f648a411b3918e7284c97d103fcf5a04680fe037848617984b649385e729a8dda1c9815a367873e1ce860e0a48e8669792825ec960648a863e134a0d631b8d4e11c8e0d134c986797448784c97d5046cdd203f9ee604684864c6440729aa1223658405121ca6a36191ba78f8dd27b98dda367873e1ce80a23838c6279e8aba7c39e0e3398cf634a8d324d08e8612184d277a86b25829229134d222288923d121d79a4f7972257a8c025dd411b0378dd27b9923503fc0de121811a03f8c1212184d212d848649384d30e1872636794621ce815a271894a18382922bea0d63a1928258188463209e5d0a4c7d25fb411b883811a0a49319101c5de) (ReplayFast.packedGroup 3 0x101c302384898a03c9ca23bb8ece81b43370f79e910bdde8288382031f497e107dc2f639f93420bd80de03f8e7e07d873e49341f739183fe044815a046924e39c93f6499925e0ff81123b58a6a2678b42367873a57e80ee48a81f65ad9986468846e66e8f8204d89322718c6e0cd8e0e0a9839228b89d269ba04a60a41f71fa989207d82027dda2090bdc2f61218c1203f9342101873e4c644073748a6a0ff8a8a16f8e8647b91ea4f28406367873a0288e0e04d98fe18545bf2a285bd185dd3267045bf1e98afa16f86163a1920a101461736780a23a195d24f345bf3a19315))))) (ReplayFast.packedGroup 2 0x3376848cfe82542f739f95ad07dc0de03fcbce1f497d1023c08e7a081f5023c0de03f81f648d90720cd82f639c808e5ca84071c991dd023d1de0bd8e724fb9d7246d8e128838a7610197822d89d8631b873a2ad808e36686ba7ae90265ee87ea1ec96ad))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,24060665864),(2,114357),(3,4295746193206367394),(5,16104159270543),(6,7154040715702963204),(11,105667),(15,19664385883674),(18,13079693835915),(20,7755225462302373),(22,8600685085300936),(24,55399466),(26,31193928328),(27,310080955790626680631388362378),(29,16246168177292),(30,22859012653),(31,8808968173212826),(35,33461956637),(36,11839786261130),(40,34290919625),(45,11565311005257),(50,31320001156),(52,595841864647956746922434186),(55,31500829),(56,2272956331814239162006),(63,30120388637),(64,16315023723145),(65,2078525025237789647503),(68,25146769567),(69,3500750621911618697),(70,30120410708),(74,17551295594137),(77,13766483845257),(78,34290097823),(80,8177644761322117),(84,2309849960703174187652),(86,34150116406),(88,16453804856975),(90,27702433451),(96,5922058785329796),(97,4294723915008778378),(99,3500891359399975558),(106,14041767813261),(107,27425579149),(109,31858448013),(125,30120407069),(128,17483234322461),(129,3735817413582200452),(133,32126883471),(134,7259960828305030),(135,14179607584911),(136,211743),(162,8105555071946919),(164,17484844941341),(165,32528492181),(167,10492233063878159),(168,12252775786643),(170,72387552951062352637191292193796),(172,17070924277789),(175,34274623118),(176,32128192679),(177,24337795628),(178,1206504278230375882376345),(184,24202003093),(185,24336730668),(186,28501422229),(187,30783392300),(188,28501427861),(189,17475986047518),(194,17555460275854),(196,4602057618634653326),(199,6838365632402564),(202,14595962014345),(205,617716124812370854458770590),(206,88108),(207,19253279076884),(209,16309915047562),(211,34288006815),(217,31329689737),(218,3140005337042775218761),(223,11016496293518),(224,3429291990329409695),(227,2310066204542032763051),(229,7191378387868297),(231,8813030826407605),(232,38394410006),(233,38394409998),(234,38394407950),(238,15491049798800),(241,14521326185614),(242,30248877721),(243,4511354096107732634),(244,4583586235468821134),(245,13078081645710),(251,11689812091492881),(256,16034767653517),(257,17139651880989),(259,3875719578661393),(264,66968787),(265,15828877396617),(266,33603536538),(267,12530342776463),(268,8987433190637208),(276,22181617672),(277,12392635386500),(278,15692245061797),(279,15691170269828),(280,15692244011652),(281,15692245060228),(284,8777914221419170),(285,10347922430381574),(286,16449638321798),(287,25682068111),(288,605560254647100357425575048),(290,12530342776454),(291,15829952975015),(292,15828877659782),(293,27566103185),(294,16246167869965),(296,31854512684),(297,4403831274281687125),(298,4185192348235354633),(300,850138490570293909512),(301,34138538525),(305,13766486204553),(306,28368791731),(307,48850996),(308,1750638918863966745),(320,10488934797694474),(321,204605),(322,9599824548576779472694121533444692783413780),(323,8776947989581446),(325,2236207379967984883362),(330,12805221734026),(331,16105367754923),(332,16103756617354),(333,16105367230090),(334,16105367754378),(337,31721608356),(344,3356812046250360470),(351,31853726349),(354,95285),(358,2180072683180497639560),(364,1118157802722487996950),(366,16241463476269),(370,31855302285),(375,66975412),(377,4403127725495507601),(378,30246252693),(379,8953967343393950),(382,8813030826404499),(383,6556135951508111),(385,12117758003340),(386,3716533751274545679),(387,17484851772440),(391,33474581188),(392,2347247885609731709598),(395,15489449941644),(396,4439367833563511960),(403,2784866204401169),(404,59063961),(405,7443260248609551923),(406,10774259677816338),(411,4277026866274329253),(414,4223403268374352037),(415,6556824359491755),(416,16654588274322),(417,23666968716),(418,16655125669522),(423,65913545),(425,16791486146613),(427,2347246688927687982234),(433,32931145365),(436,2345588129025488088605),(440,41621939238),(441,16448428265639),(443,2356470166586377715354),(451,2996110820121608),(452,2003438906652758532),(455,3811435706829984263705),(466,27566088748),(472,2237698384333919759),(473,14179607584389),(476,20493313791503),(477,5850289943062),(480,32677140652),(481,25550480554),(486,17205419656858),(494,2999563005081141647876),(505,17548613347994),(507,32944507524),(509,66940591),(518,16241461893164),(520,4367520108805702815),(524,11406618723912196),(525,11406619797654020),(526,4294546066851831434),(528,2032878055234493826202),(529,3844364161122124954),(530,15696548434117),(531,14595962014340),(532,15695473642116),(533,7473198043308681),(534,3681070253720017546),(542,15833181032070),(549,5911824375046506504),(550,4262747670061582),(551,5912985871642284561),(553,16240926607500),(556,31191304328),(559,13839371951271),(560,62233132),(564,7224499296082059),(567,31319214733),(570,16451656322694),(571,17554119163042),(575,60119721),(576,2093475990794936844),(579,11842739051140),(585,31729223820),(591,11759150178277961),(593,11759150178276366),(595,11759150042745870),(596,17553713610385),(598,31998186694),(599,27836124302),(600,31998186638),(601,31998184590),(602,31721605260),(612,2356435330065013973521),(613,59064473),(616,34288012990),(621,11970670340647492),(622,30789702320),(624,31865277069),(625,32805067465),(626,15488912020113),(627,17140733536921),(628,16796599290004),(629,32812922551),(631,12404565785722382),(633,4403485700013585),(636,10071472575626766),(637,7786378383466204182),(639,17209454072986),(645,1201366263838128179554845),(646,15491452451984),(647,66711776),(648,7572182309449),(654,17553714658969),(659,16248049867404),(675,34274623647),(676,4421843539809621160),(678,1356409523169436475604502),(680,4602447396448325799),(681,16383060557457),(682,15489719164551),(683,32123213455),(689,17281662946454),(690,17075106320552),(701,3418942152129046),(707,27418237575),(708,34156406836),(713,24202299085329),(722,34290891956),(724,59095256),(725,30256771232),(726,30256742041),(727,59095200),(728,33479299744),(729,26757124263),(730,34291150495),(731,66942647),(741,27560069265),(743,8319224263188),(748,32927468181),(749,2995182453471332872),(750,33334816797),(756,17144227412181),(758,6130612569121295),(768,1750639056302920217),(769,207685),(770,15145852557969),(771,4602518591441034914),(772,34140126237),(774,1173300048544921586585750),(776,8423935365964424),(780,15418174521373),(781,15489718099083),(785,2245177812037482128004),(786,17072543821882),(787,19257700396040),(799,28642218644),(802,2346778138162727796775),(803,15691170269833),(810,17273598334602),(811,27291900075),(812,11407237199202829),(838,4602483407068946082),(839,16860340898436),(840,1178142607094646497160326),(854,8811378326978195),(857,17212950832818),(862,8601357005334),(863,34150115357),(865,130755),(873,34274632863),(874,64309897),(875,17488086629452),(877,31998188230),(879,17479207285367),(900,28491950096),(908,15414402531358),(914,9857682921242137),(917,17556672713919),(918,34291182830),(919,34291182782),(920,34291178686),(921,34290130110),(922,17557085609150),(923,22280832846357),(925,31317904009),(931,20493049027627),(933,203559),(934,28507736741),(935,1750639056837688858),(936,208749),(937,219983),(938,221977),(939,17205013863071),(940,1533935066317859857),(941,61710025),(942,27835048587),(946,7982882241049),(947,217873),(948,221969),(949,15412523483152),(950,30788640941),(951,59091616),(954,8987709011490466),(956,3418182885061137),(957,22620525571080),(958,6676534802969),(959,6943435428270213),(960,4259608400108016808),(964,3092013497195602152516),(965,221983),(966,34290130141),(967,12806025930792),(968,8989158574228642),(969,8987433730130584),(971,17072526508061),(972,46486060),(973,6274935720277542),(974,8742591878238376),(975,17475986571806),(976,11407237869474308),(977,617725384427545716139793480),(982,33479278225),(984,221999),(985,199475),(986,199467),(987,203571),(988,5533379409930627593),(989,211767),(990,215863),(993,38401752601),(994,15971963998856),(995,25144677932),(997,4494255456309579973),(998,203589),(999,23129574037),(1000,33482707632),(1001,7259957199126031),(1004,215881),(1005,7659221030466258952),(1008,213837),(1009,217933),(1010,211791),(1013,217935),(1014,5984022706571452940),(1016,4006951489216804523),(1018,2995972831717393),(1022,7444104811786046486),(1023,8319481080240201),(1024,16448428265094),(1026,215929),(1027,10770410850248213),(1028,16999395187870),(1030,6677217972756),(1032,16313948112969),(1033,29712021170),(1035,33482183344),(1036,1792762621681473227908),(1038,4370912536454677),(1041,187197),(1043,23124058253),(1044,17557075358865),(1045,8812473942105246),(1048,11016496292491),(1049,27418237485),(1050,171853),(1051,1016519721563463126084),(1053,33482459849),(1054,4155541796699674),(1055,4439367835568378503),(1056,16383071567505),(1059,30253334161),(1060,14041903602313),(1061,17072536481822),(1062,42803216),(1063,7336230560174479404),(1065,11978433962127),(1066,34123870748),(1067,17488070897680),(1068,17070915889181),(1071,65126527),(1073,32001859270),(1075,17072547491912),(1077,2134028233123330337938),(1078,4257954459063490696),(1079,16241464005772),(1080,16662251265698),(1084,99982),(1085,61984432),(1086,8530866489876130),(1087,19251262140950),(1088,14038809517709),(1089,23380213668425),(1091,8531072650926251),(1092,4367733624654090914),(1094,2190126127609115151497),(1095,16451790002347),(1097,33484296391),(1098,14252095658155),(1099,31057076399),(1100,3898583210733932676),(1102,17205419666067),(1104,8742448257394328),(1108,16241463478317),(1112,122051),(1113,16386434642598),(1114,14248461804168),(1115,6204150064105992),(1116,12117487951917),(1117,17209580414122),(1118,3627310047146615438),(1119,30107581470),(1121,34138538548),(1122,3050144231130995850),(1123,34150072348),(1126,8811583144565402),(1127,60661390),(1131,95395),(1132,8319476780027949),(1133,28507678796),(1134,34290888351),(1135,3699788614818142854),(1136,16386427805869),(1137,14589768804382),(1140,33341620820),(1141,14111697358993),(1142,8953282166611115),(1143,28501387293),(1144,8530935485400226),(1148,34290916532),(1150,33341614108),(1151,8987709009642655),(1152,1912883895376754261526),(1155,2290928621338243601),(1156,27296102066),(1157,4584082394396855982),(1158,2180396942353668053636),(1161,15487026937489),(1162,88093),(1163,8986886527348377),(1164,8987433185910926),(1165,28502960157),(1166,3572702457211719815),(1168,17553711513241),(1169,12803061595165),(1171,30112006173),(1178,24200625181),(1182,14589767231518),(1188,2182526808952676878),(1204,25004358168),(1206,34290916542),(1209,974692672799196394583060),(1210,25002261008),(1212,15208520952974),(1213,24202298039885),(1218,4261094912966170),(1220,1356446416869584292819982),(1222,48850973),(1223,1118156606040701152273),(1224,3826243859171543568),(1225,15487022740110),(1226,3826243864808688186),(1228,8670639495398041),(1230,25010134045),(1231,17548607042193),(1232,30113579037),(1233,16035843758245),(1234,11016496290955),(1239,25005931549),(1242,6051482317332),(1256,6132957785691273),(1258,1443936746960861713),(1259,4494291604902610082),(1260,19732294282257),(1261,19251265810961),(1264,4602448914733434018),(1273,14592728181383),(1284,12528158519831),(1291,8988677133927586),(1298,34288004767),(1299,17141404625556),(1302,30113618016),(1305,16247378249883),(1361,34135363612),(1363,7048441475699334),(1364,9857678891561489),(1365,4494256556348623492),(1366,11416648217),(1367,8174891275718697),(1390,13081847360170),(1397,16036111405223),(1400,12530342776457),(1401,34291184303),(1410,4259643996797229732),(1411,34291184335),(1413,32939009701),(1415,34274629791),(1416,9858297366852113),(1417,8530935482505890),(1419,2346453594199646020111),(1421,2711330852710417),(1423,16240656597037),(1425,31320001161),(1429,3064415438953954710596),(1431,58820223),(1435,2995972839059985),(1437,5849088278041),(1439,66684444),(1447,4474830784305046031),(1536,15691842407049),(1538,32808217284),(1541,4494221511301360290),(1542,19257708261896),(1546,12872058743950),(1548,4294723363639204996),(1555,27425327757),(1557,16447756654218),(1560,19661164658193),(1561,1946769572873640204342340),(1564,23376050819604),(1566,17555458440846),(1569,16385488820896),(1570,14252096446097),(1578,17074032578728),(1580,25146241683),(1581,30254907025),(1584,8989294794986146),(1585,30252809873),(1587,31729737903),(1588,46473772),(1589,15973171958408),(1590,11978433175173),(1591,523258980963656271145279112),(1592,19660086719505),(1596,8671741968487078),(1598,4583906338319982766),(1604,27836112529),(1611,17075377134292),(1612,16860475116164),(1614,3735817411837107844),(1615,16310720350852),(1616,16311526185131),(1618,34288008375),(1621,5921439236297348),(1625,6019629290723229201),(1627,23667754636),(1630,16311525660298),(1633,4006810749039628455),(1635,8987432639840314),(1639,19259864396310),(1642,16797136956052),(1644,16796599294612),(1651,14252096437905),(1656,18274600968),(1659,17143954770068),(1662,12391577135651401),(1666,4602273061315110050),(1667,6132957785692806),(1668,8989294401258658),(1675,4185192348241666089),(1676,8777913827689634),(1677,8601357543961),(1678,215833),(1684,66684537),(1694,17546996429457),(1704,16243342514221),(1707,1144955796130354849916940),(1710,8174891000975405),(1712,8597103466047533),(1729,34290890415),(1743,12254120585269),(1745,33323759632),(1746,27029230225),(1750,33344805934),(1753,65126595),(1758,27836097159),(1778,10492441101620746),(1780,3826243861313790020),(1786,30645766805),(1787,34274628767),(1791,16447354001037),(1794,19320914844680),(1796,16860475116173),(1811,15765803994308),(1814,8174891812573229),(1832,19251257945105),(1833,9857677008317457),(1834,13081841319574),(1835,38400704029),(1836,25543124622),(1837,12815647311419435),(1838,147225),(1840,8319223995400),(1841,16448965138058),(1842,16247378778820),(1843,59093197),(1845,15489718391438),(1847,30253355662),(1848,213845),(1849,181077),(1850,2183831177381321289),(1852,17140195103428),(1853,8847113526539938),(1854,2125489689979423114394),(1855,16040145817797),(1856,17271987721866),(1857,12186336434820),(1859,181017),(1860,14870436729489),(1861,16311526184591),(1862,19738341958678),(1863,2817983750087180),(1864,30255717024),(1868,8989157356036770),(1869,16386963628201),(1870,5174431337616544794),(1871,26486067365),(1872,17548612034221),(1873,566865534806481813436712090),(1874,28506688165),(1875,27432946341),(1876,17548607307414),(1877,19252876425753),(1879,26488164517),(1882,15828877659791),(1883,2356454091252603126946),(1884,65389261),(1885,15696548432516),(1886,1145755686969908156450),(1887,3873516390462478),(1888,8741766838717096),(1889,59095241),(1890,8989020060222626),(1893,6561365133662132268),(1895,6838640511356036),(1898,25146769038),(1899,12815166275082283),(1900,3843905110712587398),(1901,34291178679),(1903,217903),(1904,7085755747341444),(1905,10915271640109599),(1906,2995972839059976),(1907,6697147647987753),(1908,34291184318),(1910,33484295896),(1911,34291146399),(1912,9575588389200398),(1913,3418323273654798),(1914,4602449325162325154),(1916,5532744849849584644),(1918,6238580965450381),(1920,4263642637021718),(1924,23932512403),(1925,30256742033),(1926,13833995626641),(1927,4262744177783304),(1930,38394411545),(1931,15487029034649),(1933,59093152),(1934,8599510243904021),(1935,34290884255),(1936,8670227180917398),(1937,59091657),(1938,8742729321386152),(1939,2816883565009932),(1942,16247378778764),(1945,9893142582298644),(1946,3026854291336740506632),(1947,59087561),(1948,6732608645453995),(1949,24202299088921),(1951,26488166565),(1952,115413),(1953,13081841319566),(1954,28391902035473),(1955,11758256690334734),(1956,65389216),(1957,32943220404),(1959,6836922120737924),(1961,59095239),(1962,65389276),(1963,11757088458445326),(1964,7473132532173340),(1965,27836125838),(1966,4187377981426866377),(1967,15489718126728),(1968,13081841052814),(1969,61710022),(1970,4367592540750840994),(1971,17212682104501),(1973,4087720776577558),(1975,1206513730503195102030862),(1976,34290105531),(1977,34290103967),(1978,7189451021032068),(1979,66942639),(1981,59085472),(1985,2356471858051344581279),(1987,34291184366),(1989,3500961729889246852),(1990,3970640873626081412),(1991,11757019469455886),(1992,14595962014349),(1993,31998186697),(1994,15488912020104),(1996,7425597418674359364),(2000,16315023724741),(2008,15692245060237),(2009,4602343361617167522),(2014,8601357008409),(2015,4602484650471949474),(2016,27836112526),(2018,16103756617357),(2019,9857682921239062),(2020,31728165033),(2021,32002907849),(2022,2819769650127374),(2023,31192866991),(2025,3500820990655270020),(2028,34279889606),(2029,22967089928777),(2030,34290105519),(2031,2236207379969595496098),(2034,16103756617349),(2035,66962127),(2036,31856872077),(2037,3419216088935441),(2038,6133578140294794),(2041,159519),(2043,59087520),(2045,3356882552702967436),(2050,11759150178277902),(2051,14038137640073),(2053,21320097883158),(2054,12118026966666),(2057,7084176142574220),(2059,3826314219851389468),(2060,4601179248298640532),(2061,29712021162),(2065,14038138165892),(2068,4602378477791957157),(2069,16310720352421),(2070,12875151531693),(2071,16448965138603),(2072,12392635386509),(2073,5992634760845836),(2077,12527378382359),(2078,4259643996797228708),(2079,30251761297),(2081,60661450),(2082,27417975433),(2083,16860746704530),(2084,33204556433),(2085,8989227818249374),(2086,31856088719),(2087,27836108423),(2088,8775843361131652),(2089,8988949584899230),(2092,49903267),(2094,38400704014),(2095,19746545757718),(2096,6677218475537),(2097,29179614350),(2098,14592731589266),(2100,4439684908055109270),(2101,34143781448),(2102,1107140656280644398957722),(2103,19661701529105),(2104,27836898958),(2105,2032878054890896442522),(2108,16241463216777),(2109,15145852557964),(2110,8530729728574626),(2111,6697144396037649),(2112,8670293209736358),(2113,9575653082669580),(2114,38394409486),(2116,33473005704),(2117,17139791915668),(2118,12425591528131598),(2119,19664385883670),(2120,4602449325159180440),(2127,28394183736849),(2128,34290916539),(2129,2347246688996941182095),(2130,16866929109171),(2133,38401752590),(2136,6415949295079045),(2137,34290130107),(2140,10915477798539807),(2142,3875720115534353),(2143,17273598859435),(2145,16241461893165),(2146,16035841395332),(2148,16318107055770),(2151,5814777597415953),(2153,17548610459295),(2154,16105367754383),(2157,3898301529181986445),(2159,17556950864097),(2160,5985183859571448337),(2161,8989158037357730),(2162,16174089332370),(2163,11016497345166),(2165,879911930364108462367246),(2169,24202297252425),(2170,17142341012616),(2171,2301059710283233208500),(2175,8670640976530582),(2176,59060881),(2177,12871922950798),(2179,34290890399),(2181,7191376240384649),(2182,4494256074919088309),(2183,34290891963),(2190,11759150042456590),(2191,595841864647958121852769412),(2193,6239131256561290),(2194,15487029034641),(2195,17482160599628),(2196,1443936747363514897),(2197,8174478137776653),(2198,16868127889573),(2199,11704364718605),(2201,17066635897481),(2204,11565176787588)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25757,get4 s25757 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25757 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5d381d20029d564a48eee5d18ece29c833d1e2c34e7b98dde0e187f238a879a28e8b6e004861648a88fe1d4465f7a093ce1ff9fba1fd9dde28197162ae9cce0c09d864ca87750cfdfce733974e0cf9749142d60a761863a87597450dddfce733958e0cf95850dcc8fe0ce433f0749de102fc00a3a095ae1e28c120e1922a1f287a60028e821f080122c482b229082b602f86de1f8865e40995ba4849d8614297963faa24d02fc2b20ad800a3a0928649f9a52290899a1f0974236f8eca0c0833e35b87763b888263dd86f21ba88228938eb220b8a960dc83763fe865a02f9df1208d2822c69e6e83997964c797c91e2c65250142b37a080120ac878a8808e111e2de8200482b229e800a1e2836e3a09cce5f891b67f3817a5ee81ce25d9e4d1e2de82004878a0ac481f4bc8b591ede2024b247b388093611ebcb6e4d8478b002865249e403f00f81d6140c5023c3474f7ef87911cbc0121d3471f2e88c451c4d16260c46ef1909f911b8c58a13346bb0198711101c81e101466723c8cb10e7ce2e0e74633161a259188c0663d041632b08161186ce8a002401337c8011185cd0233d8d0e00b8ba9183cd0e0d390822b69051178cdd64eb45bf297871d12ac0ea12a459337b8a263789ec9140cfd605644b75639582561a25255944875c59cae55f40df3a0800b037801200290b1120c3067469cad10ccdde82540ff1ff80fd0cdc5a61648cd214e42031ff8d1280c82020c242f75a7956207495890b6c666784400b7a0800907dd8ce178a0e1002c0120028bb9023cb3a37ba0d1002c00a023415b2318159002c4320bd801207d82da0cd8afa4258e862879eee5af87225ce9cae3c382223b39016002935a2648b2684190ce05e8c7e5ea400b00484320bd81f642583363a18a1e1c8973a72b8f0a3de9eee5af836e0b68a6e267800a1a3875a0cc80de48a863e1cd9986580846e41e9b926d786e2371835e0a3865a3dc99e910cc01242f801210c8e865fc84323a183860bd80120378e2a1fc933e7b9834e0af879a2818d0e06e802e5f191d24d68eea0b68da277999b25ea44330bd801203797ce49592525fa8a6e0b687f24cf934e7bb834e3ba96b23398d0e36897be66ca17a5e842f70bd801228744072e18ba220842f70bd8b6e12d42f70bd848612082f636183f200483363a18afa42592724ff836e0bf9e2a3be8a523c29a3a0d087ca03a833a18f828606797aa3a789863d142f710180120bd8bb9101c01212084b636185aa38a87f210c83862a3834e0af9ee61bb8cf60968dde1d384061d442f70ff82f512dc0122ee44830049b5a1e98481121c3363a1801242593fe4d689923be44830049eee31244071e6848231a91110cdc0123cb42f71fc84326ee42030b782d27c540ff3038d19023c0121f087d25c1403b37485023678d8a03f4013037808e0049e8200e40ff37485de7df403b00e80fd046c5de57940ff7a0840604680fe7a091c60db87d2477972a5ab873a372907a57d411b29d8b522af8aba7a0811a1f491de48d842a5f8924a3668d8e50ba141046ca767768b522af8aba7a087d248d842a5f8924a8878dd23839dea31886f60cda12103fde821018a762d48aba2af9e8203f91c61f4922a48d972a81d851272b8dca82f879503fca762d48aba5799e82080404f2aa9d9e466403b1cf91dd004c0121c9803a01384b500ec7264934013004808e037803a49a924e2be87c21f491de47391ca4c196c672b82224058b265b6918637491f2028850275b403b0238012037873e00e8e4603f811a29a8d9e39f87d281d836e0e88f0a3de9a3a391922a4d08ed64fd97323729ca21ba978a19289c65e996360a999aa2ae862103fc2f6121403b1f4803a81d80fe36785be50197ee4d88a522be9fd62bda0d626389c65ec45bf3678a6a1f4a0760028dd216f80a218c85027768afa0cd909a43b9fd6488403b56b803a56545bf3678a6a0028dd202886321409dda0cd90b643a91e648782fe4ec9cad00ecd9e29a800a37486321409dda45f8335004c08e07d801200e450329a8d963188e0d00ec03a35f415b25b9ead004c7261cf81f6023803a29a80121408e7e0568e861ce9606183830672b8a523c282224da9a3a40582a60d0a11603a80fa5eca0d64bd8c6e3e297c9140c03a39f8f3d0bdc7d20bd401302383f207d800a00e8a6a26784860db8012204815a1ce99866e58c8a39c8dca5ad907a57e401302381f600e84860fc8d9e1a380de16a8636056830672b8f0a3de87a61f287d24d0922a5fb85126f39b9e37286ea3558d824168f6a3d985020048659121ce32568403b121803a013cb6e4c6403b12191f23438d1200e8742013836e4938afa1f087d248a96f25a191d63a796e5013c48649a403b12191f23408d0e3448d863748b3e29a899e0fca1223628d9650b803a011804e089832e28c917a21e44873618dd22cf8a6a2678d9e1c9873a38380a2776873e31883f20cd803a00a804e04c832e3488d0e45aa14220092d9) (ReplayFast.packedGroup 6 0x3f881667314a4304c80c7031907d285c08a64c41a314f81a1284cabe519445b11684562df9fc927dca6a29f9d49278c30e0f549cb29fa1ea3e292151f8c3f658f41f707d8db62899fb9034c7e203449c7396a16685f48a73e99565168c5a22294993510899252049bf2c69cc926ec9ba3a08e7254e49bb42a953526bd0ae3a08e7a4d8499311b94bd263ce8651049874e480f253d494b1049a3260589431ac8d6524cc032008813123fce7251148fb4ae88e339c92bd228d47a3a19481227d2ba3a192b1226ce824ae47b31ec88533a28e8254b482f2e48c261cea1ed14bc53e14b48230d583f9207c4126059c111f8cb4288f47d33098d2501bcd0e00b8d0233d9d8a01b88ed1f2cc162f88c791f0cd5e2b147b7502836e4a747b354a8e8654d47af36d8a0273347a74f9a0a11e6ca02281878b30e9f651bac15e1ba44870f784851ddd18e3a18e7e54f474f16790dd1cbca0238346f321f88511bac5f27f6418b1069cf632a4147051855606246d31758ca6197c56e7e2463b2fb8586600461b15a8aad16fd47253e81d6505459b4a6936603c9435144ca46392450b343a14112ddce244144870c3881d120d91207c8d1625983a32ad9ea50ddc36e4ab81d64a7436f07281ce51d42b3542882a53d42a70de9d390a4c1ca58b421b73d874d04ac51208640bf0748159002c00a48a401337083021ba400b18687a604a800a02f80123a0998e287412b1e9812908fc43618e84f904ac00a02f80120e88e823a29b665d7823e04a80be5cc83020028dc2497833200482b21d484361e2959e0db9cae1208b9e3c2864a0a9900a68e8f7a1b6981a1bc8d6a03a846a12184f908fc12a0cc872d04ac61a0028e7a08f812a0a4837614287d202f800a4d0922a5cc9d42370864a120437712d823e02f837512dc29208f84b61c880be2db8c31142c0be1c8924d12dc12a0db87d202f800a5ad95fa4c2973104ac7d204a80be567443f10f8339121cc3e31d8dfe29597890ddc736493430b18a91c104ac7ca186837608f833a0028e820e89a7a04a802e1ff80be002935249797c218a8d1223b830a33681ba34f8c6a31995fa22697890f4c53e587437718683750a4c0be0a443a773a8f127ed43770dd80be4d0437708f83a602f933e0dd43a70028e820e180be0e887f238a92323989ee61e681ba3398d0e2818a2637786166fb96b613f821a4d497c2030a17a17097a63d78ea688e978a30889b90e8c0be0ddc01228742b766c9d4d0acc63a1d4423f02f800a3a08e8a4fd410718f819e0a140df1cd83e902fc00a39e80de88080bd037c0de0ac955a04192d1037c0be08f810603792460f89fee81f908e04180de0ac9e827859e362ae8a063968ce600283760ad87a64b943774f893da4f79cea20a896e37e9bd102fc10602f92e908fcc12041c0de02f823e1ec9eee08fa20200280be037823e041836e1f093064bf87224c38dc241e87364b84107037810602f83a5041c7c2037823e0dd80be0418a3a1ed437778b872255d41074d895ae4a0970e04183d108fc0de02f800a0ac8a42266823e2cc836e55694064a58b6e7bb9fce81d93ca4ef93e20e88dc23c5907a27d93a6217886227293d908fc0de02f82b22669e8200283760e984867f3823e37d84b60cf95664e7957a563830275587762ca8ee22098f7616f86f2218846e5609b4a55244b77f3802e4a590ba4b2930e0c087761fc9ee62098eea2818a267339c4e4c8448703780be0ac936256b83e281f9fee28543a77bb936248995ad0ddc7ae2dba24a56b423f03780be0ac823e0cf939e3b295790cfc3e22a3423f4a58eca4c3417b33788560678599041d8b204140bf0ac80be556817a08f9eee0028e820e69fce1fd87a64b484865d38a7a3c381ce7338ece778974908fcc120028e8202f82b255694061f0970e1c8800a3a080be0ac955a5018a7a733a24e1f0970e4a2928205e974236f9cae12087ca3c2864a0ce8fb20dd862a144960622797967618eda44b8abe73e417b02f82b205e800a3a0823e556822a7f38fa60db83a63c38ece4b48a7a1e9833e4ce423f2db800a3a0823e0db839a08a87c27f3821e3e983a63c38ece1f2833a18e9afe0fa8a7a73387365bc9de25b9423f0db822a0049fce3e983a63c38ece1d48a7a733823e57c9de257a423f0db822a3e983a63c38ece3c28f7a002823e778969a85c972108fd6a285c972505ec0be0ac955a0028e820db839a08a9e825b0940663881ca29e8f0e7338ece893817a7789d1e08f97ca26280ea5e588666379cdd0ddc39a81697421cd86d102fc2b202f837612d9eee4d744b70028e824909eee1e9865d0ddc00a3a08b06142837655e8b6e4d743775599fce56381d21f88a7a73383765618ec605e89764ea88c63f084b621788fa7bd88260d788ad1f8c22a002939e0fa92927bd95811e2c7f223f8ee9142c6521e2800a3a087a648a91ae4c6933a4b4920a7f3974e07487e25c587fa6528b6a47f8cf62ae8cda11385091f8dfce)) (q (ReplayFast.packedGroup 6 0x2a4ca920ce4edb3b68339054c53e05450074758339215c8560ce4fff14f911d3fdc53e4434fef14f91290e3c53e0e3456314f85613fac53e413467f14f867d0e0c53e0e045ff14f85fd3e7c53e65e4f9314f8f9d3a9cea60ce4f8314f93453dfc53e7d84f7314fa1a532bc53e32b4b972e583393d9c53e64f4f5f14f9941063c18e0ce4e7714f8e75100c53e1004f5714f9bfd3d1c53e8174f4314f98552abc53e2ab4f3f14fa0513cbc53e8154f2b14fa0193c8c53e79c401714f80153c7c53e74f4f1314f9d01163c58e0ce4587161833910ec43a0ce446714f846515dc5760ce4583160833915ac56a0ce457315c833915bc56e0ce451f14783393bec53e516445f14f845d115c53e115464714f864514ac53e14a4cd3334833918ac62a0ce46271898339338c53e33841b314f81b114dc53e14d453314f8531336ccda0ce41970658339146c51a0ce4e1f87f8b510a9ce1e0a9419f06783390f1c3c60ce476b1da9d7d3bdd34a0154eeb1549c51337cca62ea402f00b8cdd086c02e08643c700b83c5081c02e081459f00b859d047c02e04741f700b81f529bc02e29b478b00b8789034c02e034494b00b8949207c02e207479b00b8799062c02e0624ed700b93c1164c02e16440ff00b80fd00ec02e00e404f00b804d11cc02e11c4ecb00b91bd3b1c02e6824ec300b91e13acc02e68c48ef00b88ed3a9c02e58945e300b85e13a7c02e64e4e9300b9e9d395c02e77a4e4f00b9d31392c02e8714e3300ba0f9386c02e839484300b8841385c02e7514e1300ba0d9211c02e2114dff00b98c1063c02e063431f00b831d37dc02e7674df300b981537bc02e76c4de300b8f21376c02e7624dcb00b9a11371c02e40c4dbf00b9cf92eac02e2ea405700b805536ccdb270a854271b4db315785526fe4bbb00b8bb9368c33a16898568614cbb3048cba365c00a5054d5f2f9a1490f3d93678e989d0f0de860f383c272a42e30b88b8b3a1863f002914905ec63e05e42f300291550b8caf62e282e23b782f12e2cd5e2e984122e2841e1a99e8236c4607106841265b8605364c02e1069fa5361e05611580961d3402f361802e7f38d91361d65e0028d864564d93002967d363c8826874d8b177960d360c80a6ee4d7f0c09f8d35ccd7275e4bb73c7800a2ed4d6300294d9357c00a4424cdf1069fbd2edc79e50c44ab12a9a2e2ed99e131acc6a69285666c44c6b157855a6964c3730d855e1569a8130dda6a1599b85045c25a43c81152ccdb761579bc501ec07a3ff4a831539c51243de7e2498d4e31a9f611ede18624391510adc6c20ad4597897a0650dbc7b60db81d2506444b12a80050a9cb320a98f85086dcf676780561e38676086433730da00d011c02211281960cd402b011802a104841a65b81a63378595294ce3e69049d36f39b9238e89911afca7244c448f12395d66618b7a3759e9638345e72d78ab682145a738e99d5167dd8a7b842973588295145c48e1228b9200d8681125e27241f8125113ca526189cba55442b71af82b6274443724785ca24843db2e58cde12585e610d8d4e43d883e76043c7169859e11385150b5e1e673991050b3c63e40b411f0479e1a2a0830e0f690621cd82d60b387220f18d5d35bd21a1694d5f0159dc248e43c72d0842e0f19985322c09606945e729a8d9e1794a8b2df844e3369609268e1a626843a725b83a5090c976090460325b8c89101c6022a242cb31482c9080c40608047bb15587b9215c63e2154d0f002953d335c00a52d4a9f0029425299ce865374a2f29981227448c7622f823d268e05e1588a2e27141f734489a22328a9e33581f5268cd0e2689fb10fbc9760fb4d571d094410e9c82a28f88620e94c8b20a8afe3224d3f8248751348c1d225d9c0a6064d1b04d9a210fbc3ee41aa0090ccc33216680f64dd4cff1cf83e9332dcfe7d08d4d296c0fa29644b328f84b1090c1ce7a28ec205f824132cc3022964cab7a48a7631b835e3e24a5b2968ef62254c832968c810cada1a0ca9c850ccc33203b8599322c86241b4c832bf82ba20a9e663924c7f39c92b9319ca5a03c898a79a4c4b18a8eda43e4c473a0942130fdcce30eca7626e4c330029535309c00a5454c130029421303c3027e64b9f30f8d3926ec00a26e4b032c08b9d273cb162734bcf00291212f1c00a4aa4bbb46f89252d6c00a2d693892e8d19a54144b32bf84b108edc7a6ac823a6814b9f2c291b52e1c23a6934b772d58a2a4314b5b0028e824e34b3b25989622808ab62d54b2751f953a33c9511152dc92707854a71944d32bc84d12c4ca1e6d988ed2c1cbee1638ce106bc58e06b467b022827915ecc9a15e8bee19e4afb00287752bdc00a44d4a5f2698e222978e5d2b1c4e209e4ac31388285297cb3e3948a5d050c1366558a7e0504aab03388a90dfc31a0df4a6f2f58a6d1bfc6fe0cb4a9f2568e5621c9f652a5c00a1ec478b762878929bdd8a29b472f1cb8c392a2c25203583be6834a6f6308e59297cae6) (ReplayFast.packedGroup 6 0x7c810a1ca8a020fa9e35042c5f634585d23e381f22568ab6042818a06d8d45062dfce2d4836608e89ad042c5d27e7408f3e385d208385f217d81f2345841a0428d4602383ea33685921798ea606286621d5418b19e8b761c6408f336859229e83161c6872202384ca3a99e422b29f9d042c5d23458d461748d162cd8cda7e79f967928c7a21ca0862ad8ace1d493322d7404f174815e345804e3518f9e128404f34585d204281f2082815e3e3852206a804e3388d161748d45042cbee042404f1068db62c68a4e2328a0e21c8bee248818a029804d06ac41a02581aa37d8b1a21188427528e190e8c9660e889611b5cdf61e5467b281a101185cc1633746130028c4517ec2224058f0e3f592f62769e8d145c71614545bb376a165127c49e557835a1d144c33598ea50a0cec6287423308c999508dc2360a044bf2e19b2512dcd2a29b408f02389aa435443f79d9d0e35f43db1be86f618443b72ca93110ebccd60028e8652f43232db94bd0c6c00a4e443137ed86023f38e3612d42db00e8e550b4ce8652a42b700287d90a0db2608b9ab507bcca614d41eb00294d5078cbe23e08f7e1d341db3ba9c7d066c00a54b87aa53541930028f2905bcca614c405305b805263488c2067827a83c8052634874a75781920f69d49064c05206798d21d2816e09e883e215405301486423c781920669dfa15f8a11066c05205b86423c7892618e82760f8800a3ca82be2be419301486423c786361048a0a28a83220c683262ee848a2fb8cce34d8d2e1e29cce2be405363180522be41170258679042cbe23504053014810a05b8d4e10084ea31c82820f88a95042c19a064816e1048b422fb891a0f5890a0428d0218588ee37289a61f08ae600d83b6462410b10483d63a481160428dfe352410b05b84121f0803604280e67c19189045c4c2352405305b827a0228e760148d120c48d4212f83d5014c16e09e8b42014811607689263c7812275241db3dc8f5d045ccae2678b1e24a8cce3d78e2a0e34053104816e09f827a39d808a1d38bee33383d63d98dda12f812204281160ed88d201581ea0768ada24181e237b805278441e31d38bee10481e107ac4121d38bee3338dda2ae8b1e078c46617e861635241db10480567c687c20ad8e521e641170429cb237181160eb88d105bc41205b8b1a0768bee07883be23b8af9078c1da05b891a07886422b041e305b81da2468cce2308bee2c68aba323828634b86d5076c16e2c781da078825209889261d38f1e7528aae74d41e3076816e2c781e22448f1e752864280941e307689260958d462ab85b9076c16e2c7874a75286ee07681e2104874a02980564139d5d05bc1ea05b81ee00983d610f98d2302874a0678ada2339d5e1d3a1aa44e82da0ef82d2041c856041443f05b81ee00983d63c7845e2498be20958d4d0f5cbee11788c107bc16e07681e210480563b283d60299062233874a24981ee10f9e161b5cafa3cf8e5910fcd027858af907bc4120788eca076805602989262fb83d6233808a07b81ea10f8d2e34982860ef88ed10fc4120788eca076805602989263b0874a05b8f2e2fb83d62339062022843e3ac8df2250443f07a9d6a2fb81ee078841210f8d3622c9e1621e878a287443f0a183e20ef8a1e3cf8e6905bc16e1908d4607681e2104891605b864243d816e1b5890e10f864207b81ea1048d2635388ee59183be041490f190890d1b5c1da0788ca232787c105bc64205b86d627d873a07a81da23083467f48f66248808a4188ade0a183be2b1c7921b846d72308bee19084122b19fd23d9808a1b54ac707681e2104891711090511b5c2860f883be2c4416f138816d119c6d65859e1105bc1e2104816e07681ea2308cce14c864224587c22b7890a1194917104816e07681ea2308cce14c86422af891a119c2860ef8792119805611086e1119c8c22fb802641384651f0cb4235683d710480563b2905d05bc6423338bee1048ada05b99ce0489b4a31d9d12245886a09e8dca07a98f905bd0622b68642230841205b8d2a39d8c5a42087c23a48192076827905bd062190841205b8e9206481da2b1416f2308bee4188466104816e37287c2423873a287416f4188ae22b68ad22ae86422d08b924168192076816e0f58fe23fd8d49418cada2ae8096417c0a6248505b1048466414d04e01542b71048dee0ad9e11413c6ca1ac9e111f0cec221e87c13cac7ce1e894dd368d8ce3ca453f14f8da11e0c53e1e04d8714f8d850cec53e818402f00b8339243c53e24347b714f87b540de0f60ce421b086833900ac02a0ce4047011833940cdff60ce4c0b30283390f6c3da0ce4d6f35b83390b3c2ce0ce502b14f9ee92a2ca8a0ce49a314f89a1312cc4a0ce4a2f28b8339116c53e116500b14f9091271c53e2714c8f14f8c8d04ac12a0ce409314f8091062c53e062423f08f8339041c1060ce430b0c2833905ec17a0ce447311c83393abceae0ce434714f834518bc62e0ce4f033c08339))) (q (q (ReplayFast.packedGroup 6 0xb38e724e38c1254882fe14494de3e187a259d8f0a63494aa68e8a8a1ce80465109d7643f9cf253c45133d682ce0348a762d48e4680d84521bd88110b3e20204e856e0b38e7200295064e3951608e948207585010b3c56e3918f5a8808a762d48abe2ae9e82002813a0b38e724e3951654894821e881d633c89f25378f0a3c39a3a76f851217094aa13f86ad0b3cc6e63482ce3528cd23498c2a44689c915bcf5a39c8c11147ce4626e4503140a1090bdc2f64cd92c607592f90f1cea618a83c5114caba45d444b2f68c250eed16e6774333309897e08e431708a800a0cc42a300294ed08ec00a53c413b04e8c3d06dc22a08e88a504edcce7fb8a7a06d813a0fa423b3e9860904edcce2819d727b9813a08ccc32084c7aa358413b7338a0604e8232084800a2c69d867f38e8253c8c26520897e074840e7e68ce60c0944a52f423300281b675c9b45084dcce29e9d722d641b72c69d867a0819e75c81b61f38c3106dcb1a7619e820678e822c69e167338a7a184800a28d8a067619fce4e394f230982fe064800a7bba1662db948233994be8478dc22a6419f1d29d4a2e5418b09c8135061ce3a294410b2ada0c5038ca0278d40db33f9e91023c08e0428451034c1b60a882320c780d20c580e201381b605782a208c82120369ec686a853263693a20679fce1068ab60618d3235b8be218583ba08e88121fb89d5034c316038804e06d815e0a8823208480da7b1a1aa14c98da42993a27f38b3610698d60828ab22ad8aba2af8b16821884e0629e9229d83ea35380d21cc856a37385e28518bfe37c86810eec00a7f388f90c5c04e038815e06d82a208c82120369ec614c86ea4e88572128831620e8ab60c7cb520ee8b5d0c5c00a7f38d2a13e955e55142a306780e2057804e2c688ca18b8346796423311298d20c783167a09cfe067804e038841a8808232096818a7aa8c6231485e22ad8abe1478c9a1289d1634a8ea62568a2a0a882ea148cdf20e742a302a8e9e19d82a1147deaa2ae8ab2318841a1788c5229d819e03881b60029fce2cd881a3518ca625586162528a320be84be1478c1253c938e5488c8252a451f0028e724e4952635e94ad12fc00a5428e72541444b038804e32b8fee280844a0989e35112c04e038815e0d18da10c7de820c7443737d8e110c7c04e038815e0c78aae0d18d390c7d8d20c784a2353431f6348436067804e06d80e2057841a40c851e1129e36634881a40c9fce2cd825a0f989ba7aa84723528ab22ae8abe3838d062558df228c85ea35780aa0c7a145112dfce30e44370c5819e038804e10d9d4e05785320d1a1862df82623b7884910dc316753819e634881a7a09f410c5c0e2079819e05781b6013841a3ad853286a83160969ef50c5d8d23ad8a727f398d67af8bde38c8c560c580a62068d2a7e54317086871e204419f01380e206d83162c688ca10d809a0679d0628680e205781b601388ca06182162c68b3674889fa3f89bb9067c2520678aae621436700291f90c5c0e201381b6057885a09482337f39e9226e41ab0028231038c04e0388cae2588ca62578a26280a0860029fce106836606a8d3226e8e0e37c87be52a41ab038800a01383665208cae73594f206d8c12258895e3d5831605b81663d18a0e1ef94aa11292ba83f81aa1df8ba1112c27e09e83e624c8e7a1ce8c310d9c0e239c83177f3800a083c7ce54f40e37f389ba08388660389e8275c8cca7a481b60139fce0c5800a0d98a9e4e4953e54982fe0ac8d7a71d85ee52b43670028e72304938e5489eb271d88121c994f252a8c8254143177a09d7200283e60c58c7e332800a39c950653c9eb22629c810c5ca9e521950a4af94f606ac1ca2629b25038c20e28081b67f398d20389e360fa89ba1cf86e1038c20e28a8a022898b36283804e3cc80e215c856e293856a634886606d800a7f383a234c9e8278d8b520fa8aba2af89ba1cc835e204878e06a8e7254292be53d9446262844908dc43a2064233184941d083c95e2ad820b7aa818906dd08e7f3818a7a483de08382320ef81b608d9e8275c800a39c950a549898653d82b2082423700288e108cc20e0629eaa2ad9e827a483de75c8a76423800a7f39cd62578a262388f960028e724e4950a549898653d82b2772898a08c94ad083c18a7aa8ab67a09e920f79d7229d908e00292ba4e39522541820e735895e53c9eb228980f259b898a3e594aa08cda221ce8135083dd725419e920f7938e42392ba7a083be06d94f27ac80f2082c98a0ca41b77aa8ab67a09d727c98c6e2199eba6358aae0dc814106ac00a54194427ac94f24ae898a03d8329042c232669404f345804e0e8408f08d84bd013c1f2174804e02381aa3268d160428bd67e741ab86187b6419809a26f410b1eb8ce235140df75c8d463528c9a2f58ce1023c04e174820e17c85f607c8f8e0239e920fa87421cf83ea0d79dce2ed408f3e3820e042808e17481f21b89fce0378d81062dfce26e410b023820e) (ReplayFast.packedGroup 6 0x2f4a21a01682e200e4077002928d01cc00a4ad406b2c29865018cc862f0807223c81465328ebe1ea909d003c00e13585820ce86b2025845e2df81922b58ad21e5878e173865d003c06226789aa01aa0ca003406b2fd9e95003c99e0039d4a135806201d8ad62b489a626a806a18484ca1a0856a01f40773cb8585018c4d61b286b21b3806a16180a6018800a01d40a72fb858611780222b58ad215e8f9e173878d01dcad6267800e7528ad213f8796267854e614982261a984226c807501acab22b5899e0039d4a2b48ace24b861215a80621e5806a02985fa390860a658875e53240a7267839265784a601dc75e534406b002899e0039d4a7ac94de1d79959003c00e0438bfa1b39e95003c99e0438e9a01a84e63c780a62fe80ca1ac807606389c2104800e04e8c6e0a0418f0438f1e2678e9a2b38ab240d406b0438a0e27e806a3c784e222e406b04380a62678e9a01a84e206383d6353418f2678e9a2b38a0e2ac89fa19b858224a407715d84a201d410f17d86ca17d86ce063810e654418f0f385f228389fa237858222d826a419410f0f3818e01885f221f9936126810e419449b6278e6e301904a2f2858e76b9945043c41226a8a0e27e88ae22a8e76043418f17c984d043c10e06343cf28389fa22b85f6126863a00283ce267861653487aa54846172b58bee0228ad213886b211784a21e5449b00284990e4d85e0e498a5126c5f2267849a46d952217e8e3a66245fb17e88f2390997d17ece4261a449b184887e129861617e85f2129887e1848616390849a541461765f986a01c86662f088f21ee83ce15a8061184c00a18584a6184856661a461726787ce5484613129856617ed82226c985117dc5f617e460b62b839261a45fb27e8a0e22b400f315800d17dca0e27e964622a45f32b38a0e2ac89fa247892222b88aa39d858d17bc00a4e045eb3248ce1156c6da1a982d10f0dc1a1569acd012ccae0e0804a3c483c106dc1b63e992c9179c88e2219ad1174dbaa1509b7d039ca0228280e5170c5c2154855e6fd45c371a854270945936768552679458b6b6854e71a456f8959bae69f854215f9b8114fc53e6aa856671b453f154854e6b7452370b855a6ba42930a495920749569147c78264b45133268bee33844cf2f58d4912cd9be15099b5050de8229d813a7378caa31b88663e2861e86d814213b8e9a04089690eac15e0d1431304e90650c1c8c625c81d617e83aa27789ee84642d300283060b494a10c1c00a0c192a212c85de131940e8809fce04e936e7a0949a52582fe5278afe2318a4652a8e8252995e67c38a7651a8ce6075a11e0c48f063c394927388fd631b80a22538d6a21789b620988a90c1c4b200282d252884ce12c800a7f3813a526949652a88c600284c650381ce12c85de3a089e6529948e3748b6e7b7830652244cf7f3813a526897652544b300294ae39f84b1131c00a0b494a205d94ae52a8e82529a20e13342d300282d112cc17652840577848055120cba614840476348045112cdd61cb42db29a82d90dbc22a0db43c781e85450b2c25244042ab10686150a5c7020a5424b2e0894901bc41a01b41c70b882c9070cdde297417f20a8fbe3f9965644141770a9822a391813a39c817629c9d867bd89ba7a08ab62ae8aea31b817e3098caa6359cd673c88667c99eba0fa81fa86d8e9a040814214f837105fce4626e8c6e12f8e72002897605f835e1cc874287a88b25108b663a684a905fc8c625d893639c800a548899a39189ba08a8b2e4e383ea29181c21c9873a52f94420c0920e55480ee5208ee23bb8f763b3a016092865605f8eae53741c308a83ea002938e54894aa0ba82ba1629b6a1fa83be1129af105dde8239c800a53c8e4604e84be39189ba39c800a5488a760a9898a39c822a002813a20a848205d8c267a485127aa83ea4e38ab603c832a0ef895e2898f961ce84c6688417728f882a0a9817635a91063fc822e3ed4177231893600282a645391464528a3e20a8afe29d898a776873a51080f6225870e12c8faa3eb81ba11281ce07181c205c817e05d8fca3f09ce230483c67ed88f644198721218d5233a8cee2ef82aa4e3448339c800a52a882a0a9898a39c800a59b938e451914e1208512545851e304848606e870e03d8d55147c8c628f882a2bf898a39c99667a281ce0908fde3ea8fbe3f98f1622488f64418d7227c451329d8e720a9800a04e9e927aa86522ad85122898f961d0944203d835e688451308a895a2578d16636884e721847e7204483391800a21789ee27a886230980d27aa86522ad8c12256920234594de80d8732204422f3fc8fc63f98fca20a8afe3f6822e05642a700282a631f42cf46d950e539a02e24f42a704e851e29d8f5a8808b527a082ce1208e7218d8aea0029506452938e304951654888c626682a6537851244b8c6e40b8d4a41d8c924388eb233885223838f8e3578451144c00a5418cca08e9eb225b9c810b3e2021478a763d69e82002813a)) (q (ReplayFast.packedGroup 6 0xf1833a0b481063a69b4a00287c67ac9bbd06dc7420b880da0ce82d20168d8a04686e2883819e2d2803a0c182ba40182d62cf848e38182860d2835e0d5955e06d435747c8d8a0368dd22cf95567578bf6007a1127a588ea28c42870b4805a0b88d8a04686e2883819e2d2803a0c182ba47c8cf634083562078daa0a143570b880da0ce82d20168d8a04686e2883819e2d2803a0c182ba4018b3e1239b3e12781b50aec3f60ae43071db96163578545067c2e20368dd201682d2393836e3838d8a00e82d606787421b8a20e0ce98d20fd821e02982ba1b196166bb86a26bd42d72db86e10aec21e0299b021a586926bb8bb26bd41b701687c61e795ea57e95b657c95de0c1a20e552419f0b487461ef8f31036c0da002805a54b810f1f182d1036ca7e29a8a020b480da5839fb238a810d036c0da88386e1036c5de036410f1f1879e0439755036c0da29a82d200287c654840db77495e629f8a8629a8a36280805a0b482ba1f187be06783fa08781b60369afe2db8f321d142bb7c38ce65798a7e2a18a360b482ba2db810f04387c61e782d65d242bb1f182ba0d597765a5977e0c195810d5caee0b593de0d597990aed7265c88a225c740db04387c61e780da0ae97565d78aee406974a7ec819e5d39316830898255f843e1fe9715144e14213cc0a2133cd0233d8df1132cafa2a381910aec7c61e797560ae80d910cc34e1fc859e6fb440300294e90f1cf261b842d70b586aa40643c30c385610ccd0460ad42f7002913d0bbce2210c40730bb82f601680710bdc00a13242ef00288990a0cb0e40041ef1338ce1068c74e25a8d463538aae39d8279059c13a1444147002889d024c64209a88de3c788b101fc07e419813a02487e210083c26fb8191024c07e419813a3fa815602481a2156809a07b81460db8a120598b320ff858a27841670fd8b31051c07e3d581461268d45051c07e3d58d4601f8f5613c8d3901fc332064896a126840213c91b20a0816604e896a0db85a210080d2051821e37e8c6a148807e32e42831fc89b9059c33225a85a20db816614a84020bd87f2287416725a836e168840205781660a08f460bd987a287428305985a20579daa0bd4167010896a0db85a214d816625a836e168852e0f184022878da62088c35059c5a225a836e05781660f1852620082820bba1cd14dc76e872852d0f1c96a126855a168836e10082820bd830e1cd872a3c8867e7b080162df83c6168414725a836e16880d20878145120c6724504403120840202f8d4d120c96a100c33a1ce849902fcc7210080be34c836e126826e58f8e022719e922be41ef1bd876e1a28b9a14d40bf3518c7210085460558c523188e0202f82aa07b84820ce41e316881e21d384122f8836e3148e4e1c986b20e188066a8438736f87860e188110d5c97a10f42ef0d583fd021c0860bb43630d88e0a1d545f73a4982917cc26a126459f329859d173c00a05d95264e49f7a2a7459b05d8d0d163c4d6126458b2ab8d45154c58a15985526a942ef29a87a5032d8d2353407788791ae4b6859a1638d027748c9e01d8df22d2407737492da7eea21e0bb80ca34c98d23cc805a0288e0e2a181360ff807667142ef10488ee0bb8b49166ddd238892da887858e46b85933408ea5163e21e064457736688ed157c55e6869c862229c8d157c55e685888e722455f2218d8d155ca826ac454367d855666644ef13b849908dc00a54741970658235132c2a64af44c70029501129c00a50e449b0db864503ecd4e1f28d4501dc31601d8bc600280fa166445302590290f5c592157854268043cf28787260b4412702281360498a722aa43c71068b110dbc36e18a81927bb89b90f0c312287439329f8e0e63c8df10ddc452064436f0db862a1f3800a016817654f436f002862a0649b061dd433b1ef82d10ccc3c2159855e6a342f70fd8c350a0c3fe30d418f32d8b9d05fde3609b9065051c2f631a40db1f180d9043c7c61e79745036c79e4f340cb0f180bf3298c9215140a71f181b501fc00a0dd405b002807e02986e20168dd21c992ba3d6a0a67aa40a70168a768838b6e02982d24ae8c12880a0762d4938e7a0a1222ba952235a9ed5029e14233d8d02374848245280a501fcdd229d807e38aa1423408cf61f182d21208b522af842a029cdf2378a1bd01fc05a3748a7601f8f5a2d48aba82587261b8407f1ea92a5016c13a7f3822a01f805a00280a61ea8b021f182d2036a20e78f94ce53494c6532946e25f88c602f8fca05f40a70028dd201f8a7604e805a3e5822a7f380a68839b060db821e7ac83326cd40a7002807e016813a7f394f230995067ac86e21cf87261ce938e52f831632c407f7618aba08a8b623748b3e7f380a27919f0e3408cf601f83ea2daa20e2ba800a02987aa4dc94b244594d268d8df20b440a70028d6a452938e52f952237c83027b584c501fcb627618ab204e86521cc873e4cc82d2217800a1f194be30495061938c25016c13a3748b16) (ReplayFast.packedGroup 6 0x1cd873e31e425b0828aba2af80d22b14207821808234a9f962f580da31e40430828ab6821808234a9f962f5804231e80da0208d3604e8d2a0e881ae0b286062ad802e1b2868500bc08234a895a289a0860e88bd60138c9a37c802d010c13a0208d2a0e881ae0b2820a2af8aba34d80d21e486e21e4868606482c500bcc9a86a80420e7802d067c08213d808234a83a204ea08a06b825a2ad895a21d9f9634d812e02282f5020c13a02098d608e9e827d0819e34b83a206b847e15741af78d8b5e28090c5067c082352835e0678ab606b824e827870611e41af0678abe2ae80820d5836a0d78d4a3418c9204e9e827f38bee0ca8b062ea8ce206b880e20186e24239ece0b9846601c820602341af7f3830636f8652423807202383be7a48481067c0820d5836a0d78d4a32498d604e9e827d09fce2d78b52280819e2e082820ca81ae0c7880e2048e2e27583061b38ade0e283620b4895e3a787be10e41af0a08b5e0d7808204e908e0ef807206b808d0a0c08204e98d67a09f423528b5228083560da819e2d7835e09380d27f3813a1a184062578ada2b782821c188050a0c30676a908e0a0436b1058412093419f3418c92067435f04e80826359e827d0855e08e419f3a98baa3ff8bee06743570db9f9d0d2cd064594343203855d0c1c7961e48672204424f55784fa071414319a86d5049c04e1724083049824e020813a33683120999e3606c8a023ae412704e81420d08cda7a09eba049830604d8f320bd412704e9e8204081420c184e204943430d0813a17a81420d2434305083420d2c4ee35243432f98bee0d0404332685320ea802201087110d0cd2e1a19aba6b08ffe37e912606341438809fce002814226e432b04e8ce212842f70348685093c2f6042c24e0999e360428b5d0bdc2f60c1c35e26542f77a0813a7aea2150bacf320e5416f0db98d2880864224c816d0accafa0f481910a8c23a03c813616942371268569067c19e08cc8b208e42132928af267e41430168a767a48b522ad82123ad9eb67e5814231b988a09689c9084c1760169e82549813a54293927a4823a0ac821242392be03c898a59b82d208c83be0ca423329d8b522ad9e8204e895e289873a3e58d19084c1760169e8229d8b522af8aba2ad8d0e7a480d20fa85ce64482d21ab87aa538418f2a5818e0a8800a7f382e9063c00a1ec800a0ba82360638ce6084800a51f8232075813a131a00a3f78f16842938a88092b683798623588b6e52e42377a082360638ce6084800a51f8232075839a24d813a13188c625d896e4ad823a8808a724e282fe291a10a3c28f0e68e8fd6667894e21788ae44c8c221d98efd063c212002947e08c81d604e84c67a088c608d8afe0bd823a218896e056882a28f8fce3f48fc23ec88f606388910bdc13a1318212002947e08c81d67618c322ae8e5a76d8dba3778de652ea0ba3c18f0a3f08f7a0bda09277181c50bdc8c6084800a51f8232075839a24d82f64ad821e25da1c23a98e3e6ce423324d8212002941e0c18ce62c9834e08c43072a5800a50783060d2813a1318212002947e05d953a30c9ef608b9e460f783e252e82364e292b60c09a3629181d20b4a00a0fb8fd23f79a3a3d89ca60d085c607180ea11a8c7608f434b04e84c6002897625b92b681f82390c1c03a0ba422f00e9d862ae8b69084c00a54d822e08442eb05d95390a8c00a544422f0029eee54e8176287420378d83a62818b5e3398f1900ec2ea08e800a00e8e8208094be25483064ae4203002803a3a0823a0ba822e4e39fce309813a541914a0a88dc20c0833e62d92ba03c8d22520879e08082d10cfc23a2188b2a541896e29595227ac899a16c8ffa37e9f3108bdfce309813a54183de121a2023b781ba4ae95221c380ea08b83690c1c7fa0029fce1fd944a0f28c265208ce6103938d0bac00a21480390b6c00a22842a30ba82da00e800a0a8823a54b833e4ae83220028a3a4e38da619293b63b88f7600442eb3a280390b6c00a0a894dd0b5c0f607142a33a0803b0a882d6016803a3a181990b5e20e0a8c00a1ec800a0a89fce54442a300e82a208e821200292b625f8a3a4e28b6e0af94ba06e8c0d0a8c3e20a88a8e35842a31ea803b002803a54d800a016952d00ec00a54d800a00e91ba52f403b0a1800a08e80a6452938e0a8803a0b6873a29a81c61ad99b213495050a8c00a4e383020298b4608e95222bb9fd6051860e3098c021ce81c508ec2d608e800a0a88e8253c42d70b5800a53d423b01682390b5c17608e42bb6de8df508ec4023a18239071c00a071898e12942871cf80a5071c00a51088fe510805a3a0943d06dc5060ad419f45c9c5a22383b9046ca923c08e0d041c2a61738d0d036c2d202980da05d87c634340db2be80a72d291f2362819e0368dd20b880a63838e5631c8d2a1bd8746071876e1518d863c040a70b482e200e82d62d2811a362819e01686e2883830606d87460ba83c66cf810608780a66c086966bb4107)))) (q (q (q (ReplayFast.packedGroup 6 0x188ab22d3902628c80c60a686fd01fcaba018deaa26e404f7a480420019ef678d816e282827e030815e085822675489b9010cca600185ca055865e0999cc67a48d4e26590f63498b6e00ac4f61d44007001802a010806201c804e634810a25a404f0188072001802a010807e013813a4028cae25a8fee09c80e101fc54609a85a1018c06208e822a010802a001813a01f80d2168407f29c886686d8335018c22a21f80d2010802a001813a15185a20c482e9010c0d27a0802a00185a204e80427c8809a21986bd010c0420189ebe08e802a00185a2151813a01f85c20f5906605f888e1908a763ce8db101fc0627af823a00a8006151836e168813a6348f3201c8b0e07180f601f9eaa2ada0861248e0634e84aa33e898a2f38df2043407f071823a0638f3a3108e3e68f40637af823a00a8006151804206180626348f320b58071018c02a00185a2151807e170825609b888e2218b3a34c8549010dfce166402b04e802a2c5806208e80aa01c809603280063a6804203980fa3cc81c68679fce12f40fb12684de02040e703280aa1358235032c04200180c902ac04200180aa19080cb034874d02ae20200a8ab66de908e0258062010a0862ae8ab210480062cd80aa1d38d4e35180fa09e90da2f882aa33e895629d85e20928a3286280260cb8e0627540ab00a8ab6025806208e804204e8b163a6800663480aa098896234c80d202040ab6348096018823a010813a00a8b163a6800606b827634c861a020409700a8ab602a895e21d809502ac0c2025c08a01880060238132880812d023c4ea1368d4d018c04204e802a2c58e9a2ad80062198a727ad9ebe7c988aa030808a34c84ea5919e361d3818208598b2364404304e802a2c58e9a2ad80427ada08a7af404300a8ab604e80960109f8207f81f20694043010806209482567a4800635384e603e4063010802a04e984e2ad895e280806205f98d1018c02a2ad89622578a2a2808cfa423a0862af8aba2ac84120019fce2cd8d4e2f88baa0c1880e07686e21048be20188ba9010c13a613809641981a6160814e010406309282c6306404300a8ab62578a2628a8a022588cfa8218aba2ac84120018d4e2f88baa0108c720928119010cbe22cd84e6306402b04e804200a8062025a045018c02a0189eaa001831e034874e3cc8b5e761865202a402b018802a00180c9018c04204e808e077806202581b1018c08e010802a0018062190825e0988f1e6358b5608e8a020209ec6005408f001802a010813a114858e0184083154853e220888e1509a29018cd422ab874d010c02a0018d4e0109eaa01898d23cc831e4c99daa1d4406300a808212684da12e804201884120ce84461108b520e88a020d280e633e8ffe0508ba9020c0827f380420db8062761823a003802a7aa80062cd908e190808e008818e0718c4214f8f4232b8961023c41211784562df838e1ab8ade0ae4083018800e04e8b36025815216040632b68081010c02a7f3813a010836e761823a75380621608312423826a0d04063064813a0109d86753802a7aa8006634856a3cc807208e81c603d818e3108b5229e813667f9a2668f99a20028061010c02a0018d4d00adeaa04e9d860108082236802a01c811613a84de322808d045cbe231e87ca307896500ac04202088d62b78ada2b3813a761802a2f89eaa1049fce2cd908e4678c7a19084ea045827a61381522ea82c60c186e1020dea625740437618be27aa8412001813a0108cfa34c87ca0588b5e02081e6094874e2ab82160658435020c0422d48a7a2d7813a34c8d0633e8be20018b3605884120fa81fa0ec8e160858c8a1d3404303480820109d867aa80061d384de2d78b5229e80ab062807208e9fce04e81c6867817636b408300188de35140430018d4600bc2622d7402b001836e6334007010808234a83a200b81f201c804e06b80060ef813a7e59e8234d8cb67f380aa1a182ca0498ab62ae8abe82183ea00a8ea60678796156880a381872a3ce419f1a1817208e83da202866a036818e0b4800a0d987c635d890254141270208d2a0e881ae00b81f200183be0c740ab0208d2a0e8802e07c81ae00183be0c7808234a8ab606b83a200183be00b81f20faa0867e58bd61398c7a1cf8205010c08234a83a200b81f201381ae00183be2f58d367f3813a3388c967b18a022d48abe4198686064833a1f786b2851402f7f389ba001808234a81ae0e883be7f388122039eaa2ad8aba2af842a010802e1ab4043314833a38189d63a9400700186e200182e2010820a067808234a8ab625688768218abe04e9f967a09f420e88bd6864a03633881260ca815e02a40070209fce0018c7226e40ab02a8219001c0822f5820a2ada08634a9f9631e8282096819e2568a2606b8aba04e83a234d9fce381800601c8252181802e181868615586b2130400708e831600142830828ab682c802e80d400706491ae3a98d66001898a12f425b082808234a8ab68219f962f5825a) (ReplayFast.packedGroup 6 0x2fba09a34b84120db842e1d4844a0e18806157401f10498d21908276022801e0098036017954d007d8d2104801e00c406763486423e4403300c85f6064405f28a8a0a3c78e7622a405713298d1011c00a51d40370c380270df8ef5006c00205c8f1e15385667199c9218ea09a09d4003000849a3c7801a09a826e22c823a00980362219bd500dc002126801a09b9bdd009c002126801a09a826e674401b000849a00699a209c9a7d006c01a6aa80021268f1e01c9a566b480266b7803611685d66b886ba6b540371ac80266b780023c79ad26b186ca1b39a666b98e4240e88e66b540270069aaa0db8579006c0023c784fe14f863a0174003160858615a9aaa6b78c8600d9d5e6b480026958026189801a668808a1189ad62de88e61099a9a01b829d006c56a1609aaa0009a5605280367579ad2205840a1619ade02c80660119ac61d79bca3d28f4e00685060a39a662ec9ae6390869a0ad40471608002695856a6aa80367579ad21619ade321864a01180566a6829e3d28f9a1889ad5011c0360b4402715a85826aa8002695814a1619ade00d9d5e6b48bc22058c86102804e0119a9a02585ae02e829e3d28e963e6807e668808e0198026027801a69982ae1aa869620d9ae66b180f682386de11d407f16080466a6809600d985a003808a2859ae61a686aa6b19a660a5835a899808612540031609ad6160803675780720119a9a1619ade6b48bc215a9aaa32188e6330903e4108f6a3e68622668808a03080a204b9bca21f800220c4073097805f6b588b266885e608e403716080726a6804600d9a560989a7d00dc58201c9a9a01186261a3856a6aa840a1619ade05280366b1875e6f28f4a3d38f6e14182b63909ae62ec9a660a3900e19686de2dc95e212299a202b805e006403716080726a6804618982e61a385866b7856a6aa8d1e6b98e426b2828a1c58b9230b848a6b880361dc868a3d3875a06d407315a85826aa809a15a85826aa85866b78c8601c807d025c0960b440a3160856a6aa85866b78c861d79ac63479ae63908bbe72d903e3da807d011c49a16080466b240576b1868e0159ae61aa9a661be9bea2e09aad015c68e34786fa8584047126858208d9aaa1619ade321841201385da0289ac61d7804602a9ae63d28bb23a39bca699813e06f869669582d2035a2460b98055028c5da12685160b980a102acf6e1028c860119ae62ec9a661a5828e403865a1b78b72578842e12299a269580ae017814a00640a3126858208d9aaa1619ade3479ae63908bbe6b2849a176828a1c58c2e10b9ae21d89a55025c58208d9aaa1619ade0258072026c75e1ac9ac5025c49a16082366aa85866b78c8601fc29e01f9a55023c49a160846264c8b826b982d21aa869a6ab9ac61bd9ac901ccf4e141868e01c82b501fdaca11f9a7d01bcc860228f523a8806e28584626b98bae765406f01b807339086ce6b9406f1a38f4e1418f523a88c8633182b62ef875e6b986c26b1404f01c8145011c69a2ef8e420cc8cbd00ac02a00e404331b80a23748a7e2a884f236683922e38ed500ac02a81f83ad00ac00a00a87fe1fca07e010804e01b8046445807d011d8d2011807e071841e105841a11b8f3501fd8d2002807e13c87b1011d8d22a280466d282c628b817a75d407f0028fa21ec406f81f82d9013c7f2002804e1e88a65013e07e3be404300a82d2029818e81f87f23a2879e07a402b002a07e0108af600a87b1010ce8a01d818d00ac0a615d80a1008c02228080ce78d827200a800601691da3528fa2143402b0088a022d48abe78d83e288080ce03a8006063804223a91da04887521d587e600a8e820028c263049e1e520402b00293721ea938d008c02200a85ca09a8d4500ac0220138029018c00a546402b7a49ef6265802a3518d3a19098d224c98aa14c402b2659ef604e8c9a00a834607b864224c402b32689967a4800615c827e35280c2057a1aa089a24a00a404f008841a2cd82720f983e20139eaa29d8fa20378ab22ae8d463528c9a11c8c5231c809a0318ea624c8a423818d6614e802619c832d013c022010c3e20f9827208a80ea1068d463528c9a2f5804216e84b623b853a24c869e4154043063800600282a606a951a4e49e1e521402304e80420138272008805a0639e8201881a234a81661479aba37e9ac1018c0227a0805a063804e0f883e609c804233980ea001813a05a841a2cd80622db8e2a146807e025823a002808e32d859233689a637781c201b8b4e35a8a320be80aa31385ee180937d02ac23a3b88ee63f29ce244182cd023cd4e25a808e1f240970f981221d4407f01f8d95018cd02329800604e816a106853a00c806223b8baa37688020708b4e1c2809901fc00a16f9cc24de406333683723b6954e25a40230138ca60018d2601f853a0088c162de83e604e9e8275d80622d388aa24c882e26e407f0018ca61f4804e0f8813a05a807e02588121de870a0268b4e27f409b2cd8e1d025c3e20f98b36)) (q (ReplayFast.packedGroup 6 0x1802e0168062218802659b8c660b48fba1c98eaa4ed8021006c0164084003017800e006804a01b805a7a081060b487260058066003801a01282a600c800601b805a018803601d81d67aa8abe7a0831a0098002204850200e8d4e352802a0078d2500dc016003804a01b805a0069e8204182d20a9800a00c831a0bf800601880260bc80721ce882a29681c500cc0120158a9d00ac01600a80360408031019c7aa004405301980da063401f864801d00dc02a00d40471bc80462fc8b162988ede06199aa0d48051002c00a5494077002948501cc0da0db8a7600e8d4e3528c923428df2383912601c8eb100cc03201040732fa803d017c00e7a4806d00dc036017401f003802e007805a01bc18e019ce82004405f00c803d015c05a3a0818d014c22a02d404f08a821d012c3e20134003000804d011c87e213404322e823900fc8aa08e403b31b823900dcc5e08e403321a823900aca7e08e40270029509008c00a530401f00294e1005c13a00340130028032004801654b805a001813a7bd818e309950608e8ede0809521006c3e60134013006804e0078011006c01a343802208a81760fd40230088011006c0120068c12008c3de003401b004801a007c3e6003401b0e683f600794de004863e001813a309801a541401f0c8800e007948200483de304863e001813a7bb8c26541801a537401f00485aa005952e0f983de016804e304818e61881ca3c28f7a001813a85c8c26087950607189760908f326c940172d1800d004c00e1668016009801230483ea008800271e801e200401304e95060018c26016818e004801652f8026520938e0c083e200e804e7619e4634880ee2ba952203a81c67808c767ca82d222f823d007c006004863e38a801e0f89bee00e84327b9834e0af812a29c8eda28980c2308401f04e95060018c26231801652f805a0638dc24e3830230483ea7a08022007401300994824e3801652f8302064859a0048f0a00183d2309a11e304401300594be4e3859a016818e370819238a83023de80121928da630483ea0088c12016818e001813a30995067a088c6007c01e0cf40270098192003863e166836e00a803a3b680fd00ac026166805a06380063098d120db813a00594be370938e0c0863e0bb9e82351833e44b8ea5009c026304802a3e39bee00ccd0e00bc176003402b0098c1200383d216640270e683f27bb8599005c00e16687f608b9482304839a0fa822a0fc938e18f802a537837a3e180263c38fd6001813a00082a63099506343803e075823a8028ce6005402b0e683f20fa822a0a98b6e343402708a863e001813a00082a63099506343896e2318b6e1fd823a537948276180160de8f860758aea339876a0ed40230e683ea0fc800208a800604e82a63099506343896e016823a1d49e827618a720489d1231d9b4a8248aba21b8d4a3a68e5e11e824d007d38e0bf801e37a8d3d007ce5a7b78d120759481006c8c61d6839a8808a7a013897607382428558f0e3f59f1e0568946217823a3399d861088aba48ba09639882ee4048de63a98c49005ddb63528e223898e31003ca9600780162be80a61c9801a00a83f2000873a0718dd20028022504802608e90fe68e901e00ba166392800e06681920c28e86084950500bc0a61ce872601d8cf63448d020b08df2274402700080a613c8fa1008c00a4e18e864e3401b006801f2e28af5006c00a00583fe0138afa029873a0068e860669386850851213382a1006cafa02987261ce801a005804e071952e4e394be30496223bc844e3b89506520822284f9eee07d8f865d3401b0299e3e0108039005c2862be400f859880239940030058afa005800e1908002634800a0db81920ce87ce54b863e2648e8a063a142142828601086e630983f208e897a6e64017003864207180020db98d208aa202001800a006805a06387ce3048c2652f938e52081d685c9fe6842400f634822a0038016006c00a0a9820d005c016634400f634800e005cb6e064400f1dd98d21f583cd000c0020f882b263440030db98d219080020038d2e34d8aa6005801a17c825607184b2174801e12b856d007daf66e29b7224e85b6011401b005800216598d1005c00e0db98d20ea85ca09d8022015400f00098d2003825630d400f634836e00389a200680020059daa30d98d219086d234e80be1d4401b15883820c98805005e2060f0400f000963e634400319098d23c78052000857e237984e024807a08e4003634833a634864210481c60db801e09780261ac800e063802e17f80160448752047823a62a8c4200680021599c962219a3d00bd8d20dd98d200b84c9003c6ce009801e0978066014800e63486423c7836e844823a00c8036078808100dcb4232b85fe3f8804900cd9ee3d68b21009d8d2007825e1908f1e34da09a22c823a00981c61cf8031009c6b2007825e63486423c78d3622c823a82681c6009872600cc18e310856d009c63209798d21908f1e34d88b200e823a) (ReplayFast.packedGroup 3 0x6e00b800e00180020168062006831a00281ba07384862a7400b005801e003805a00b801a0c6802600080060188976231815a004800a2738051004cfca20a8a3e01a8011007c016003805a00b801a0c68026000800601889760bc8072194873201382922049b29006c01600b800e01680260008006018897623182f229d801a00e80727a08076004800a0748a460078fde3f28ed201a824620980ea08c401f005800225d88c67c789462178ce6010803e0408d39006c00200b800e01680f2007800a00480da005800e0008d9e513980a1ce82de0068045007c016000800e))) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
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
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z751:=zu 14 1 [15,12,10] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  intro h16 h30 h32 h64 h78 h92 h96 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u94 := (R u30 (m.sepC 29 (by decide)) 30)
  have u31 := (R u64 (R u32 (R u30 (zu 31 0 [30,29,63] (by decide)) 30) 32) 64)
  have u24 := (R u64 (R u32 (R u30 (zu 31 0 [29,23,63] (by decide)) 30) 32) 64)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25757 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 42 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,59,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1619 u96 96),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2575,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u31 31),Z2575,Z2575⟩⟩,⟨⟨Z164,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z164,Z164⟩,⟨Z1063,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨Z1969,(zp false [18,53] [46] 0 1 (by decide)),Z1969,Z1969⟩,(R u120 (zu 54 1 [55,50,62] (by decide)) 120)⟩,⟨⟨Z343,(zp true [28,47] [32] 0 1 (by decide)),Z343,Z343⟩,⟨Z1191,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),Z1191,Z1191⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,20,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R u92 (zu 59 1 [58,51,27] (by decide)) 92)⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,25,59] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1390 92),(zp true [25,47,62] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 53 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z923,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u126 126),Z923,Z923⟩,⟨Z1769,(zp false [5,24] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨Z2648,(R (zp false [18,23,51] [] 0 0 (by decide)) u24 24),Z2648,Z2648⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u30 Z1100 30),(zp true [14,19,25] [] 0 0 (by decide)),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2018,(R (zp false [23,51] [46] 0 1 (by decide)) u24 24),Z2018,Z2018⟩,(R u120 (R (zl 55 1 [54,53,51,39,23] (by decide)) u104 104) 120)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u120 Z1246 120),(zp true [21,28,59] [] 0 0 (by decide)),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,53,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u30 (zu 61 0 [57,53,29] (by decide)) 30)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zp true [7,41,59] [] 0 0 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1459 92),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 62 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z962,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u126 126),Z962,Z962⟩,⟨Z1849,(zp false [6,20] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u24 24) u104 104),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z267,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z267,Z267⟩,⟨Z1133,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1133,Z1133⟩,⟨Z2058,(R (zp false [39,53] [40] 1 0 (by decide)) u104 104),Z2058,Z2058⟩,(zl 57 0 [56,59,61,41,25] (by decide))⟩,⟨⟨(R Z404 u104 104),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1304,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1304,Z1304⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u64 (R u32 (zu 63 0 [61,59,31] (by decide)) 32) 64)⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1510,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),Z1510,Z1510⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [7,62] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1019,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1890,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u24 24),Z1890,Z1890⟩,(R (zl 53 0 [52,55,49,37,21] (by decide)) u56 56)⟩,⟨⟨Z304,(zp true [25,28] [32] 0 1 (by decide)),Z304,Z304⟩,⟨(R (R Z1172 u24 24) u31 31),(zp true [19,25,38] [] 0 0 (by decide)),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2201,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u24 24),Z2201,Z2201⟩,bk43.2.2.2.1.2.1⟩,⟨⟨Z480,(zp true [7,14,41] [] 0 0 (by decide)),Z480,Z480⟩,⟨Z1342,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1342,Z1342⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,23,57] [] 0 0 (by decide)) u24 24),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨Z761,(zp true [11,25,47] [] 0 0 (by decide)),Z761,Z761⟩,⟨(R u32 (R u30 Z1531 30) 32),(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),(R u32 (R u30 Z1531 30) 32),(R u32 (R u30 Z1531 30) 32)⟩,⟨bk49.1.2.2.1.2.2,(R (R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u24 24) u104 104),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 37 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.conC 4 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1623 u96 96),(R (zp false [3,39] [40] 1 0 (by decide)) u104 104),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk49.2.1.1.1.1,(R (zp false [17,23,57] [] 0 0 (by decide)) u24 24),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z178,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z178,Z178⟩,⟨Z1070,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨Z1987,(R (zp false [20,30] [46] 0 1 (by decide)) u31 31),Z1987,Z1987⟩,(R u120 (zu 54 1 [55,62,22] (by decide)) 120)⟩,⟨⟨Z347,(zp true [35,37] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1196,(zp true [21,25,26] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,24,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk45.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,28,41] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1394 92),(zp true [26,28,47] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk45.2.2.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z929,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1780,(zp false [5,33] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨(R u120 Z2659 120),(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u31 31),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u30 Z1104 30),(zp true [14,21,59] [] 0 0 (by decide)),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2038,(R (zp false [23,57] [40] 1 0 (by decide)) u24 24),Z2038,Z2038⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z381,(zp true [47,59] [16] 1 0 (by decide)),Z381,Z381⟩,⟨Z1275,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1275,Z1275⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,6,30] [] 0 0 (by decide)) u31 31),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z602,(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),Z602,Z602⟩,⟨(R (R u92 Z1464 92) u96 96),(zp true [28,41,47] [] 0 0 (by decide)),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 62 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z985,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨Z1858,(zp false [6,57] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨bk113.2.2.1.2.1,(zp false [33,51,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z277,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),Z277,Z277⟩,⟨(R Z1142 u94 94),(zp true [14,38,62] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2067,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2067,Z2067⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [7,11,41] [] 0 0 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R u30 Z1312 30),(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 0 2 (by decide))⟩,⟨⟨(R u30 Z688 30),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1516 u94 94),(zp true [35,59,62] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u24 24),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [11,25] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u92 Z1024 92),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u104 104),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R u120 (zu 53 1 [52,55,21] (by decide)) 120)⟩,⟨⟨Z310,(zp true [25,62] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1177,(zp true [19,28,37] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z2205,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z495,(zp true [7,19,28] [] 0 0 (by decide)),Z495,Z495⟩,⟨(R u92 Z1349 92),(zp true [25,28,59] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk109.1.2.2.1.1,(zp false [5,33,51] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 7 5 (by decide))⟩,⟨⟨Z775,(zp true [11,35,41] [] 0 0 (by decide)),Z775,Z775⟩,⟨(R u32 (R u30 Z1535 30) 32),(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),(R u32 (R u30 Z1535 30) 32),(R u32 (R u30 Z1535 30) 32)⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u104 104),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 38 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 47 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z883,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),Z883,Z883⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,9] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.2.1.1,(R (zp false [17,39,51] [] 0 0 (by decide)) u104 104),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z186,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z186,Z186⟩,⟨Z1083,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u78 78) u126 126),Z1083,Z1083⟩,⟨(R Z1991 u104 104),(zp false [20,53] [40] 1 0 (by decide)),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z351,(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),Z351,Z351⟩,⟨Z1228,(zp true [21,25,59] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,33,39] [] 0 0 (by decide)) u104 104),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1442 92),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R (zp false [6,23,30] [] 0 0 (by decide)) u24 24) u31 31),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 57 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z933,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u78 78) u126 126),Z933,Z933⟩,⟨bk43.1.1.2.1.2.2,(zp false [5,53] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 Z2665 120),(R (zp false [20,30,53] [] 0 0 (by decide)) u31 31),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,22] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1114,(zp true [14,22,59] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨(R Z2046 u104 104),(zp false [24,57] [40] 1 0 (by decide)),(R Z2046 u104 104),(R Z2046 u104 104)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z387,(R (zp true [47,61] [32] 0 0 (by decide)) u126 126),Z387,Z387⟩,⟨Z1284,(zp true [21,41,47] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨bk107.2.1.2.1.2.2,(zp false [5,9,33] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R u92 Z610 92),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u30 Z1472 30),(zp true [28,47,62] [] 0 0 (by decide)),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R (R Z2486 u104 104) u128 128),(R (R (zp false [9,23,30] [] 0 0 (by decide)) u24 24) u31 31),(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [7,14] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z992,(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1879,(R (zp false [9,23] [46] 0 1 (by decide)) u24 24),Z1879,Z1879⟩,bk113.2.2.1.2.2.2⟩,⟨⟨(R Z294 u78 78),(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1146 u94 94),(zp true [14,47,62] [] 0 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,5,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨Z455,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z455,Z455⟩,⟨(R u30 Z1324 30),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,20,30] [] 0 0 (by decide)) u31 31),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R (R Z747 u16 16) u31 31),(zp true [11,19,41] [] 0 0 (by decide)),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u32 (R u30 Z1521 30) 32),(zp true [37,47,59] [] 0 0 (by decide)),(R u32 (R u30 Z1521 30) 32),(R u32 (R u30 Z1521 30) 32)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,37] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u92 Z1029 92),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1943,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),Z1943,Z1943⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z331,(zp true [26,41] [32] 0 1 (by decide)),Z331,Z331⟩,⟨Z1182,(zp true [19,28,62] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,17,39] [] 0 0 (by decide)) u104 104),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R Z506 u78 78),(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1381 u28 28) u31 31),(zp true [25,37,59] [] 0 0 (by decide)),(R (R Z1381 u28 28) u31 31),(R (R Z1381 u28 28) u31 31)⟩,⟨bk109.2.1.2.1.1,(zp false [5,51,54] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z812,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z812,Z812⟩,⟨Z1610,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1610,Z1610⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u104 104),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 39 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 48 4 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z908,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z908,Z908⟩,⟨Z1754,(zp false [5,18] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,20,23] [] 0 0 (by decide)) u24 24),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z191,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z191,Z191⟩,⟨Z1091,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1091,Z1091⟩,⟨(R Z1995 u104 104),(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u31 31),(R Z1995 u104 104),(R Z1995 u104 104)⟩,(R u120 (zu 55 1 [54,51,23] (by decide)) 120)⟩,⟨⟨Z357,(zp true [37,41] [32] 0 1 (by decide)),Z357,Z357⟩,⟨(R u120 Z1234 120),(zp true [21,26,59] [] 0 0 (by decide)),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u107 Z2241 107),(R (zp false [3,39,53] [] 0 0 (by decide)) u104 104),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk109.2.2.1.2.1⟩,⟨⟨Z565,(zp true [7,38,41] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u92 Z1449 92),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [6,30,54] [] 0 0 (by decide)) u31 31),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 8 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z954,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z954,Z954⟩,⟨bk107.1.1.2.2.2.2,(zp false [6,9] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2672 120),(R (R (zp false [23,24,30] [] 0 0 (by decide)) u24 24) u31 31),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z247,(zp true [14,35] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1125,(zp true [14,25,59] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z2051,(R (zp false [33,39] [40] 1 0 (by decide)) u104 104),Z2051,Z2051⟩,(zu 57 0 [56,41,25] (by decide))⟩,⟨⟨Z396,(R (zp true [59,61] [16] 1 0 (by decide)) u126 126),Z396,Z396⟩,⟨Z1293,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z1293,Z1293⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u64 (R u32 (zu 63 0 [62,61,31] (by decide)) 32) 64)⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1504,(zp true [35,37,41] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [7,37] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R (R Z1010 u24 24) u28 28),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R Z1886 u104 104),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨(R Z298 u78 78),(zp true [22,35] [32] 0 1 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1161,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1161,Z1161⟩,⟨Z2175,(R (zp false [3,9,39] [] 0 0 (by decide)) u104 104),Z2175,Z2175⟩,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z471,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z471,Z471⟩,⟨(R u92 Z1335 92),(zp true [22,47,59] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u31 31),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 5 0 (by decide))⟩,⟨⟨Z752,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z752,Z752⟩,⟨(R u30 Z1526 30),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z159,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z159,Z159⟩,⟨(R u92 Z1033 92),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u78 78) u126 126),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1962,(zp false [17,53] [46] 0 1 (by decide)),Z1962,Z1962⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z336,(zp true [26,62] [32] 0 1 (by decide)),Z336,Z336⟩,⟨Z1186,(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),Z1186,Z1186⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [3,20,23] [] 0 0 (by decide)) u24 24),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R Z510 u78 78),(zp true [7,22,28] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1385 u28 28) u31 31),(R (zp true [25,38,61] [] 0 0 (by decide)) u126 126),(R (R Z1385 u28 28) u31 31),(R (R Z1385 u28 28) u31 31)⟩,⟨bk45.2.2.1.1.1,(R (zp false [6,9,39] [] 0 0 (by decide)) u104 104),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 11 4 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u96 96),(zp true [11,47,59] [] 0 0 (by decide)),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1614,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z1614,Z1614⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,20,23] [] 0 0 (by decide)) u24 24),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 44 0 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1620 u96 96),(zp false [3,20] [40] 1 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u104 104),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z172,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z172,Z172⟩,⟨Z1064,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u78 78) u126 126),Z1064,Z1064⟩,⟨Z1975,(R (zp false [20,23] [40] 1 0 (by decide)) u24 24),Z1975,Z1975⟩,(R u120 (zu 54 1 [55,50,38] (by decide)) 120)⟩,⟨⟨Z344,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z344,Z344⟩,⟨Z1192,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1192,Z1192⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u31 31),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u92 (zu 59 1 [57,51,27] (by decide)) 92)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1391 92),(R (zp true [25,59,61] [] 0 0 (by decide)) u126 126),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u104 104),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 53 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z924,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z924,Z924⟩,⟨Z1774,(zp false [5,24] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨(R Z2650 u56 56),(R (zp false [18,23,54] [] 0 0 (by decide)) u24 24),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [13,61] [16] 0 0 (by decide)) u78 78) u126 126),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1101,(zp true [14,19,28] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z2020,(R (zp false [23,53] [40] 1 0 (by decide)) u24 24),Z2020,Z2020⟩,(R (R u120 (R (zl 55 1 [54,53,63,39,23] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (zp true [41,61] [16] 1 0 (by decide)) u126 126),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1248 u96 96),(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨bk43.2.1.2.1.1,(zp false [5,6,9] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R u92 Z1460 92) u96 96),(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨Z2435,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u24 24),Z2435,Z2435⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 6 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z967,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z967,Z967⟩,⟨Z1850,(R (zp false [6,23] [46] 0 1 (by decide)) u24 24),Z1850,Z1850⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [30,33,39] [] 0 0 (by decide)) u31 31) u104 104),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z268,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z268,Z268⟩,⟨Z1134,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1134,Z1134⟩,⟨Z2060,(zp false [51,53] [46] 0 1 (by decide)),Z2060,Z2060⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨(R Z405 u104 104),(R (zp true [61,62] [32] 0 0 (by decide)) u126 126),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1305,(R (zp true [22,25,61] [] 0 0 (by decide)) u126 126),Z1305,Z1305⟩,⟨bk107.2.2.1.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R u64 (R u32 (zu 63 0 [61,47,31] (by decide)) 32) 64)⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1513 u94 94),(zp true [35,47,59] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u92 Z1020 92),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨bk45.1.1.2.2.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zl 53 0 [52,49,61,37,21] (by decide))⟩,⟨⟨Z307,(zp true [25,41] [32] 0 1 (by decide)),Z307,Z307⟩,⟨(R (R Z1173 u24 24) u31 31),(R (zp true [19,25,61] [] 0 0 (by decide)) u126 126),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2202,(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u31 31),Z2202,Z2202⟩,bk43.2.2.1.2.2.2⟩,⟨⟨Z483,(zp true [7,14,59] [] 0 0 (by decide)),Z483,Z483⟩,⟨Z1343,(R (zp true [25,26,61] [] 0 0 (by decide)) u126 126),Z1343,Z1343⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,24,51] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 7 1 (by decide))⟩,⟨⟨Z772,(R (zp true [11,25,61] [] 0 0 (by decide)) u126 126),Z772,Z772⟩,⟨(R u32 (R u30 Z1532 30) 32),(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),(R u32 (R u30 Z1532 30) 32),(R u32 (R u30 Z1532 30) 32)⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u24 24),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 47 0 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [3,39] [46] 0 1 (by decide)) u104 104),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z179,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z179,Z179⟩,⟨Z1072,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u78 78) u126 126),Z1072,Z1072⟩,⟨Z1988,(zp false [20,33] [40] 1 0 (by decide)),Z1988,Z1988⟩,(R u120 (zu 54 1 [55,38,22] (by decide)) 120)⟩,⟨⟨Z348,(zp true [35,38] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1197,(zp true [21,25,28] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,30,33] [] 0 0 (by decide)) u31 31),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk45.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1397,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1397,Z1397⟩,⟨bk109.2.2.1.1.1,(R (zp false [6,18,23] [] 0 0 (by decide)) u24 24),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 9 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z930,Z930⟩,⟨Z1781,(zp false [5,33] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨(R u120 Z2660 120),(R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1105,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1105,Z1105⟩,⟨Z2041,(R (zp false [23,57] [46] 0 1 (by decide)) u24 24),Z2041,Z2041⟩,bk49.2.2.2.1.1⟩,⟨⟨Z382,(zp true [47,59] [32] 0 1 (by decide)),Z382,Z382⟩,⟨Z1276,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1276,Z1276⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,6,51] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R u92 Z603 92),(zp true [7,47,62] [] 0 0 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R u92 Z1465 92) u96 96),(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨(R Z2483 u104 104),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2483 u104 104),(R Z2483 u104 104)⟩,(zb 22 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [7,11] [32] 0 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z986,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1859,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z1859,Z1859⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [39,51,53] [] 0 0 (by decide)) u104 104),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z285,(zp true [19,62] [32] 0 1 (by decide)),Z285,Z285⟩,⟨(R Z1143 u94 94),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2072 u56 56),(R (zp false [3,5,23] [] 0 0 (by decide)) u24 24),(R Z2072 u56 56),(R Z2072 u56 56)⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u30 Z1313 30),(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨bk45.2.1.1.1.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z693 u16 16),(zp true [11,14,22] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1517 u94 94),(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u31 31),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u92 Z1026 92),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R u120 (zu 53 1 [55,49,37] (by decide)) 120)⟩,⟨⟨Z320,(zp true [26,28] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1178,(zp true [19,28,38] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z2206,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z499,(zp true [7,19,38] [] 0 0 (by decide)),Z499,Z499⟩,⟨Z1353,(R (zp true [25,28,61] [] 0 0 (by decide)) u126 126),Z1353,Z1353⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u104 104),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z776,(zp true [11,35,47] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R u30 Z1536 30),(zp true [41,47,62] [] 0 0 (by decide)),(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 10 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z904,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z904,Z904⟩,⟨Z1731,(zp false [5,9] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [17,39,53] [] 0 0 (by decide)) u104 104),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z188,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z188,Z188⟩,⟨Z1088,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1088,Z1088⟩,⟨(R Z1992 u104 104),(zp false [20,54] [40] 1 0 (by decide)),(R Z1992 u104 104),(R Z1992 u104 104)⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z352,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z352,Z352⟩,⟨Z1230,(R (zp true [21,25,61] [] 0 0 (by decide)) u126 126),Z1230,Z1230⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,37,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1443 92),(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u104 104),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 57 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z934,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z934,Z934⟩,⟨bk107.1.1.2.1.2.2,(zp false [5,54] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2666 120),(zp false [20,33,51] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [14,26] [16] 1 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u30 Z1115 30),(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2047 u104 104),(R (zp false [30,51] [46] 0 1 (by decide)) u31 31),(R Z2047 u104 104),(R Z2047 u104 104)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z390,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z390,Z390⟩,⟨Z1286,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1286,Z1286⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,9,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩,⟨⟨(R u92 Z611 92),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u30 Z1473 30),(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [7,26] [32] 0 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z993,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1883,(zp false [9,53] [40] 1 0 (by decide)),Z1883,Z1883⟩,bk113.2.2.1.2.2.1⟩,⟨⟨(R Z295 u78 78),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1147 u94 94),(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [3,6,23] [] 0 0 (by decide)) u24 24),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126)⟩,⟨⟨Z459,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨(R u30 Z1325 30),(zp true [22,38,62] [] 0 0 (by decide)),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,20,39] [] 0 0 (by decide)) u104 104),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.conC 10 (by decide))⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u32 (R u30 Z1522 30) 32),(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),(R u32 (R u30 Z1522 30) 32),(R u32 (R u30 Z1522 30) 32)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [11,41] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R u92 Z1030 92),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1955,(zp false [17,20] [40] 1 0 (by decide)),Z1955,Z1955⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z333,(zp true [26,47] [16] 1 0 (by decide)),Z333,Z333⟩,⟨Z1183,(zp true [19,35,41] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨bk43.1.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R Z507 u78 78),(zp true [7,21,22] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1382 u28 28) u31 31),(R (zp true [25,37,61] [] 0 0 (by decide)) u126 126),(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,⟨(R u109 Z2328 109),(zp false [5,51,57] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 11 1 (by decide))⟩,⟨⟨Z821,(zp true [11,41,47] [] 0 0 (by decide)),Z821,Z821⟩,⟨Z1611,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),Z1611,Z1611⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 51 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z920,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z920,Z920⟩,⟨Z1755,(zp false [5,20] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [18,23,24] [] 0 0 (by decide)) u24 24),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z192,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z192,Z192⟩,⟨Z1093,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u126 126),Z1093,Z1093⟩,⟨Z1996,(R (zp false [23,33] [40] 1 0 (by decide)) u24 24),Z1996,Z1996⟩,(R u120 (zu 55 1 [53,51,23] (by decide)) 120)⟩,⟨⟨Z360,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z360,Z360⟩,⟨(R u120 Z1237 120),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2242,(R (zp false [3,39,54] [] 0 0 (by decide)) u104 104),Z2242,Z2242⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [7,38,59] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1453 92),(zp true [26,47,62] [] 0 0 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [6,33,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z957,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u120 Z2673 120),(R (R (zp false [23,30,33] [] 0 0 (by decide)) u24 24) u31 31),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z260,(zp true [14,37] [32] 0 1 (by decide)),Z260,Z260⟩,⟨Z1127,(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),Z1127,Z1127⟩,⟨Z2053,(zp false [33,53] [40] 1 0 (by decide)),Z2053,Z2053⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R Z401 u104 104),(R (zp true [59,61] [32] 0 0 (by decide)) u126 126),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1299,(zp true [21,47,62] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u24 24),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1505,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1505,Z1505⟩,⟨(R u49 Z2505 49),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [7,47] [16] 1 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R Z1014 u24 24) u28 28),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1887,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1887,Z1887⟩,(m.sepC 53 (by decide))⟩,⟨⟨(R Z299 u78 78),(zp true [22,37] [32] 0 1 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1164,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1164,Z1164⟩,⟨Z2176,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z2176,Z2176⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126)⟩,⟨⟨Z472,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z472,Z472⟩,⟨(R u92 Z1336 92),(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u104 104),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨Z753,(zp true [11,21,62] [] 0 0 (by decide)),Z753,Z753⟩,⟨(R u30 Z1528 30),(zp true [38,41,59] [] 0 0 (by decide)),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [11,62] [32] 0 1 (by decide)),Z160,Z160⟩,⟨(R u92 Z1035 92),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1964,(zp false [18,20] [40] 1 0 (by decide)),Z1964,Z1964⟩,(R u120 (zu 54 1 [55,52,62] (by decide)) 120)⟩,⟨⟨Z340,(zp true [28,35] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1188,(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),Z1188,Z1188⟩,⟨(R u43 Z2225 43),(zp false [3,20,33] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u64 (zu 59 0 [58,57,63] (by decide)) 64)⟩,⟨⟨(R Z511 u78 78),(zp true [7,22,41] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1387 92),(R (zp true [25,41,61] [] 0 0 (by decide)) u126 126),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 11 5 (by decide))⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1616,(zp false [3,5] [40] 0 0 (by decide)),Z1616,Z1616⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [17,20,39] [] 0 0 (by decide)) u104 104),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 44 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1621 u96 96),(R (zp false [3,23] [46] 0 1 (by decide)) u24 24),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [17,23,51] [] 0 0 (by decide)) u24 24),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z173,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z173,Z173⟩,⟨Z1065,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1979,(R (zp false [20,23] [46] 0 1 (by decide)) u24 24),Z1979,Z1979⟩,(R u120 (zu 54 1 [55,50,22] (by decide)) 120)⟩,⟨⟨Z345,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),Z345,Z345⟩,⟨Z1194,(zp true [21,22,38] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u104 104),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u92 (zu 59 1 [57,43,27] (by decide)) 92)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,26,41] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1392 92),(zp true [25,59,62] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 53 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z926,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z926,Z926⟩,⟨Z1778,(R (zp false [5,30] [40] 1 0 (by decide)) u31 31),Z1778,Z1778⟩,⟨(R Z2651 u56 56),(R (zp false [18,23,57] [] 0 0 (by decide)) u24 24),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [13,61] [16] 1 0 (by decide)) u78 78) u126 126),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1102,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1102,Z1102⟩,⟨Z2021,(R (zp false [23,53] [46] 0 1 (by decide)) u24 24),Z2021,Z2021⟩,(R (R u120 (R (zl 55 1 [54,51,63,39,23] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1254,(zp true [21,35,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨(R u92 Z597 92),(zp true [7,41,62] [] 0 0 (by decide)),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R (R u92 Z1461 92) u96 96),(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R Z2457 u16 16),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 62 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z983,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨Z1853,(zp false [6,24] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [30,33,51] [] 0 0 (by decide)) u31 31),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z272,(zp true [14,62] [32] 0 1 (by decide)),Z272,Z272⟩,⟨Z1137,(zp true [14,38,59] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z2062,(zp false [53,57] [40] 1 0 (by decide)),Z2062,Z2062⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨Z406,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z406,Z406⟩,⟨Z1306,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z1306,Z1306⟩,⟨Z2294,(R (zp false [5,17,23] [] 0 0 (by decide)) u24 24),Z2294,Z2294⟩,(R u64 (R u32 (zu 63 0 [59,47,31] (by decide)) 32) 64)⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1514 u94 94),(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,14] [16] 1 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1021,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u31 31),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R (zl 53 0 [55,49,61,37,21] (by decide)) u56 56)⟩,⟨⟨Z308,(R (zp true [25,61] [16] 1 0 (by decide)) u126 126),Z308,Z308⟩,⟨Z1175,(zp true [19,25,62] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z2203,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z484,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z484,Z484⟩,⟨(R u92 Z1347 92),(zp true [25,28,37] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,30,51] [] 0 0 (by decide)) u31 31),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 7 2 (by decide))⟩,⟨⟨Z773,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z773,Z773⟩,⟨(R u32 (R u30 Z1533 30) 32),(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),(R u32 (R u30 Z1533 30) 32),(R u32 (R u30 Z1533 30) 32)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u24 24),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 47 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,30,53] [] 0 0 (by decide)) u31 31),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z182,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z182,Z182⟩,⟨Z1076,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1076,Z1076⟩,⟨Z1989,(R (zp false [20,39] [40] 1 0 (by decide)) u104 104),Z1989,Z1989⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z349,(zp true [35,41] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1198,(zp true [21,25,41] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [3,30,39] [] 0 0 (by decide)) u31 31) u104 104),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk45.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,35,37] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1412,(zp true [26,28,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [6,18,30] [] 0 0 (by decide)) u31 31),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 57 0 (by decide)),Z35,Z35⟩,⟨Z931,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z931,Z931⟩,⟨Z1782,(zp false [5,51] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨(R u120 Z2661 120),(R (zp false [20,23,51] [] 0 0 (by decide)) u24 24),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u30 Z1112 30),(zp true [14,21,62] [] 0 0 (by decide)),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2043 u104 104),(zp false [24,33] [40] 1 0 (by decide)),(R Z2043 u104 104),(R Z2043 u104 104)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z384,(R (zp true [47,61] [16] 0 0 (by decide)) u126 126),Z384,Z384⟩,⟨Z1279,(zp true [21,38,47] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩,⟨⟨(R u92 Z605 92),(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1466,(zp true [28,47,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R Z2484 u128 128),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z988,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1862,(zp false [9,20] [40] 1 0 (by decide)),Z1862,Z1862⟩,bk113.2.2.1.1.1⟩,⟨⟨Z286,(zp true [21,25] [16] 1 0 (by decide)),Z286,Z286⟩,⟨Z1144,(zp true [14,47,59] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,5,33] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u30 Z1314 30),(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨bk45.1.2.2.1.1,(zp false [5,18,51] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨Z724,(zp true [11,14,38] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1518,(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),Z1518,Z1518⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u104 104),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1027,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1027,Z1027⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R u120 (zu 53 1 [55,49,21] (by decide)) 120)⟩,⟨⟨Z328,(zp true [26,35] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1179,(zp true [19,28,47] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,17,20] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z501,(zp true [7,19,41] [] 0 0 (by decide)),Z501,Z501⟩,⟨(R Z1358 u94 94),(R (zp true [25,35,61] [] 0 0 (by decide)) u126 126),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u104 104),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨Z808,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z808,Z808⟩,⟨(R u30 Z1544 30),(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 38 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 48 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z905,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z905,Z905⟩,⟨Z1742,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1742,Z1742⟩,⟨bk113.2.1.1.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z189,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z189,Z189⟩,⟨Z1089,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1089,Z1089⟩,⟨(R Z1993 u104 104),(zp false [20,57] [40] 1 0 (by decide)),(R Z1993 u104 104),(R Z1993 u104 104)⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨Z353,(zp true [35,62] [32] 0 1 (by decide)),Z353,Z353⟩,⟨(R u120 Z1231 120),(zp true [21,25,62] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk109.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u92 Z1447 92),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [6,30,39] [] 0 0 (by decide)) u31 31) u104 104),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z936,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨bk107.1.1.2.2.1.2,(zp false [5,57] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2667 120),(R (zp false [20,39,53] [] 0 0 (by decide)) u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1122,(zp true [14,22,62] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z2048,(R (zp false [30,53] [46] 0 1 (by decide)) u31 31),Z2048,Z2048⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z391,(zp true [47,62] [32] 0 1 (by decide)),Z391,Z391⟩,⟨Z1287,(zp true [21,41,62] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z613,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z613,Z613⟩,⟨(R u30 Z1475 30),(zp true [28,59,62] [] 0 0 (by decide)),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨bk49.1.1.1.2.1,(R (R (zp false [9,30,39] [] 0 0 (by decide)) u31 31) u104 104),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [7,28] [32] 0 1 (by decide)),Z87,Z87⟩,⟨Z999,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u126 126),Z999,Z999⟩,⟨(R Z1884 u104 104),(zp false [9,53] [46] 0 1 (by decide)),(R Z1884 u104 104),(R Z1884 u104 104)⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z296,(zp true [22,26] [32] 0 1 (by decide)),Z296,Z296⟩,⟨Z1148,(zp true [14,59,62] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,6,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126)⟩,⟨⟨Z463,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z463,Z463⟩,⟨(R u30 Z1326 30),(zp true [22,41,59] [] 0 0 (by decide)),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2312 45),(zp false [5,20,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 11 (by decide))⟩,⟨⟨(R (R Z749 u16 16) u31 31),(zp true [11,21,25] [] 0 0 (by decide)),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u32 (R u30 Z1523 30) 32),(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),(R u32 (R u30 Z1523 30) 32),(R u32 (R u30 Z1523 30) 32)⟩,⟨(R u113 Z2521 113),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [11,47] [16] 1 0 (by decide)),Z141,Z141⟩,⟨Z1031,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z1956,(R (zp false [17,23] [46] 0 1 (by decide)) u24 24),Z1956,Z1956⟩,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨Z334,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z334,Z334⟩,⟨Z1184,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1184,Z1184⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,18,23] [] 0 0 (by decide)) u24 24),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z508 u78 78),(zp true [7,21,38] [] 0 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1383 u28 28) u31 31),(zp true [25,37,62] [] 0 0 (by decide)),(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,⟨Z2329,(zp false [5,53,57] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 11 2 (by decide))⟩,⟨⟨(R (R Z824 u78 78) u96 96),(zp true [11,41,59] [] 0 0 (by decide)),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1612,(zp true [47,59,62] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk113.1.2.2.2.1,(R (zp false [17,18,23] [] 0 0 (by decide)) u24 24),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 51 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z921,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z921,Z921⟩,⟨Z1756,(zp false [5,20] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨Z2626,(R (R (zp false [18,23,30] [] 0 0 (by decide)) u24 24) u31 31),Z2626,Z2626⟩⟩,⟨⟨Z193,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z193,Z193⟩,⟨Z1094,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨Z2006,(R (zp false [23,33] [46] 0 1 (by decide)) u24 24),Z2006,Z2006⟩,(R (R u120 (R (zl 55 1 [54,53,51,63,39] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨Z366,(zp true [37,62] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R u120 Z1240 120),(zp true [21,26,62] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,39,57] [] 0 0 (by decide)) u104 104),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u64 (R u30 (zu 61 0 [63,57,29] (by decide)) 30) 64)⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1454 92),(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [6,39,53] [] 0 0 (by decide)) u104 104),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z959,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1833,(zp false [6,17] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨Z2678,(R (R (R (zp false [23,30,39] [] 0 0 (by decide)) u24 24) u31 31) u104 104),Z2678,Z2678⟩⟩,⟨⟨Z262,(zp true [14,41] [32] 0 1 (by decide)),Z262,Z262⟩,⟨Z1128,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1128,Z1128⟩,⟨Z2054,(zp false [33,53] [46] 0 1 (by decide)),Z2054,Z2054⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨(R Z402 u104 104),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1301,(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),Z1301,Z1301⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u64 (R u32 (zu 63 0 [62,59,31] (by decide)) 32) 64)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1506,(zp true [35,37,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1016,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨(R Z1888 u104 104),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨Z300,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),Z300,Z300⟩,⟨Z1167,(zp true [19,25,28] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2177,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z475,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u78 78) u126 126),Z475,Z475⟩,⟨(R u92 Z1337 92),(zp true [22,47,62] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u24 24),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 5 4 (by decide))⟩,⟨⟨Z756,(zp true [11,22,38] [] 0 0 (by decide)),Z756,Z756⟩,⟨(R u30 Z1529 30),(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨bk49.1.2.1.2.1,(R (R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u24 24) u31 31),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 35 5 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z161,Z161⟩,⟨Z1038,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1038,Z1038⟩,⟨Z1965,(R (zp false [18,23] [46] 0 1 (by decide)) u24 24),Z1965,Z1965⟩,(R u120 (zu 54 1 [55,52,38] (by decide)) 120)⟩,⟨⟨Z341,(zp true [28,37] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1189,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1189,Z1189⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,20,39] [] 0 0 (by decide)) u104 104),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z512,(zp true [7,22,59] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u92 Z1388 92),(zp true [25,47,59] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 13 1 (by decide))⟩,⟨⟨(R Z828 u96 96),(zp true [11,47,62] [] 0 0 (by decide)),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1617,(zp false [3,5] [46] 0 1 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.1.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 44 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1622 u96 96),(R (zp false [3,30] [46] 0 1 (by decide)) u31 31),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u24 24),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z174,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z174,Z174⟩,⟨Z1067,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z1986,(zp false [20,24] [40] 1 0 (by decide)),Z1986,Z1986⟩,(R u120 (zu 54 1 [55,62,38] (by decide)) 120)⟩,⟨⟨Z346,(zp true [28,62] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1195,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1195,Z1195⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,23,51] [] 0 0 (by decide)) u24 24),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1393 92),(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk45.2.1.2.1.1,(R (zp false [6,17,30] [] 0 0 (by decide)) u31 31),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 53 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z927,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z927,Z927⟩,⟨Z1779,(R (zp false [5,30] [46] 0 1 (by decide)) u31 31),Z1779,Z1779⟩,⟨Z2652,(R (zp false [18,39,51] [] 0 0 (by decide)) u104 104),Z2652,Z2652⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [13,61] [32] 0 0 (by decide)) u78 78) u126 126),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u30 Z1103 30),(zp true [14,21,47] [] 0 0 (by decide)),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2022,(R (zp false [23,54] [46] 0 1 (by decide)) u24 24),Z2022,Z2022⟩,(R (R u120 (R (zl 55 1 [53,51,63,39,23] (by decide)) u104 104) 120) u128 128)⟩,⟨⟨Z380,(zp true [41,62] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1255,(zp true [21,35,47] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [5,6,23] [] 0 0 (by decide)) u24 24),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (zl 62 0 [60,58,54,46,30] (by decide)) u31 31)⟩,⟨⟨(R u92 Z599 92),(zp true [7,47,59] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R u92 Z1462 92) u96 96),(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨Z2474,(R (R (zp false [9,15,30] [] 0 0 (by decide)) u16 16) u31 31),Z2474,Z2474⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 62 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z984,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z984,Z984⟩,⟨Z1856,(R (zp false [6,30] [46] 0 1 (by decide)) u31 31),Z1856,Z1856⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [30,39,51] [] 0 0 (by decide)) u31 31) u104 104),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z276,(zp true [19,28] [32] 0 1 (by decide)),Z276,Z276⟩,⟨Z1140,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1140,Z1140⟩,⟨Z2064,(zp false [53,57] [46] 0 1 (by decide)),Z2064,Z2064⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1307,(zp true [22,28,38] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u31 31),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1515 u94 94),(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1022,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨bk109.1.1.2.2.1,(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R u120 (zu 53 1 [52,55,37] (by decide)) 120)⟩,⟨⟨Z309,(R (zp true [25,61] [32] 0 1 (by decide)) u126 126),Z309,Z309⟩,⟨Z1176,(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),Z1176,Z1176⟩,⟨Z2204,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u104 104),Z2204,Z2204⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z488,(zp true [7,19,25] [] 0 0 (by decide)),Z488,Z488⟩,⟨(R u92 Z1348 92),(zp true [25,28,47] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,30,53] [] 0 0 (by decide)) u31 31),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 7 3 (by decide))⟩,⟨⟨Z774,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z774,Z774⟩,⟨(R u32 (R u30 Z1534 30) 32),(zp true [41,47,59] [] 0 0 (by decide)),(R u32 (R u30 Z1534 30) 32),(R u32 (R u30 Z1534 30) 32)⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u24 24),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 47 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,6] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z185,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z185,Z185⟩,⟨Z1077,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨(R Z1990 u104 104),(zp false [20,51] [40] 1 0 (by decide)),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z350,(zp true [35,47] [16] 1 0 (by decide)),Z350,Z350⟩,⟨Z1199,(zp true [21,25,47] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,30,51] [] 0 0 (by decide)) u31 31),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,35,41] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u92 Z1441 92),(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk109.2.1.2.2.1,(R (zp false [6,20,30] [] 0 0 (by decide)) u31 31),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 57 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z932,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z932,Z932⟩,⟨Z1784,(zp false [5,53] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨Z2662,(R (zp false [20,23,53] [] 0 0 (by decide)) u24 24),Z2662,Z2662⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,19] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u30 Z1113 30),(zp true [14,22,28] [] 0 0 (by decide)),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2044 u104 104),(zp false [24,53] [40] 1 0 (by decide)),(R Z2044 u104 104),(R Z2044 u104 104)⟩,bk113.2.2.2.2.2.1⟩,⟨⟨Z385,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z385,Z385⟩,⟨Z1281,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1281,Z1281⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩,⟨⟨(R u92 Z608 92),(zp true [7,59,62] [] 0 0 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u30 Z1471 30),(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R (R Z2485 u104 104) u128 128),(R (zp false [9,18,23] [] 0 0 (by decide)) u24 24),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,(zb 22 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z989,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1863,(R (zp false [9,23] [40] 1 0 (by decide)) u24 24),Z1863,Z1863⟩,bk113.2.2.2.1.1⟩,⟨⟨Z289,(zp true [21,28] [32] 0 1 (by decide)),Z289,Z289⟩,⟨(R Z1145 u94 94),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,5,39] [] 0 0 (by decide)) u104 104),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1317,(zp true [22,38,59] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u24 24),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u32 (R u30 Z1520 30) 32),(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),(R u32 (R u30 Z1520 30) 32),(R u32 (R u30 Z1520 30) 32)⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u24 24),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1028,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u126 126),Z1028,Z1028⟩,⟨Z1939,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z1939,Z1939⟩,(R u120 (zu 53 1 [55,37,21] (by decide)) 120)⟩,⟨⟨Z330,(zp true [26,37] [32] 0 1 (by decide)),Z330,Z330⟩,⟨Z1180,(R (zp true [19,28,61] [] 0 0 (by decide)) u126 126),Z1180,Z1180⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u24 24),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,bk107.2.2.2.1.1⟩,⟨⟨Z505,(zp true [7,19,47] [] 0 0 (by decide)),Z505,Z505⟩,⟨Z1360,(zp true [25,35,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk109.1.2.1.1.2,(zp false [5,51,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 9 4 (by decide))⟩,⟨⟨Z810,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z810,Z810⟩,⟨Z1609,(zp true [41,59,62] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u104 104),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 48 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z906,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z906,Z906⟩,⟨Z1749,(zp false [5,17] [46] 0 1 (by decide)),Z1749,Z1749⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z190,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z190,Z190⟩,⟨Z1090,(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u126 126),Z1090,Z1090⟩,⟨Z1994,(R (zp false [23,24] [46] 0 1 (by decide)) u24 24),Z1994,Z1994⟩,(R u120 (zu 55 1 [54,53,23] (by decide)) 120)⟩,⟨⟨Z354,(zp true [37,38] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1233,(zp true [21,26,47] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,39,51] [] 0 0 (by decide)) u104 104),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z559,(zp true [7,37,62] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R u92 Z1448 92),(zp true [26,47,59] [] 0 0 (by decide)),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [6,30,53] [] 0 0 (by decide)) u31 31),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 59 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z941,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨bk107.1.1.2.2.1.1,(zp false [5,57] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R u120 Z2671 120),(zp false [20,51,53] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z244,(zp true [14,28] [32] 0 1 (by decide)),Z244,Z244⟩,⟨Z1124,(zp true [14,25,28] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z2050,(R (zp false [30,54] [46] 0 1 (by decide)) u31 31),Z2050,Z2050⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨Z393,(R (zp true [59,61] [16] 0 0 (by decide)) u126 126),Z393,Z393⟩,⟨Z1290,(zp true [21,47,59] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u64 (zu 63 0 [62,61,47] (by decide)) 64)⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1503,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1503,Z1503⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,33,39] [] 0 0 (by decide)) u104 104),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [7,35] [32] 0 1 (by decide)),Z88,Z88⟩,⟨Z1005,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨(R Z1885 u104 104),(zp false [9,57] [40] 1 0 (by decide)),(R Z1885 u104 104),(R Z1885 u104 104)⟩,bk113.2.1.2.2.2.1⟩,⟨⟨(R Z297 u78 78),(zp true [22,28] [32] 0 1 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1160,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1160,Z1160⟩,⟨Z2155,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2155,Z2155⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126)⟩,⟨⟨Z469,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z469,Z469⟩,⟨Z1327,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1327,Z1327⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨Z751,(zp true [11,21,47] [] 0 0 (by decide)),Z751,Z751⟩,⟨(R u30 Z1525 30),(zp true [37,59,62] [] 0 0 (by decide)),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2522,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),Z158,Z158⟩,⟨(R u92 Z1032 92),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1959,(R (zp false [17,30] [46] 0 1 (by decide)) u31 31),Z1959,Z1959⟩,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨Z335,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z335,Z335⟩,⟨Z1185,(zp true [19,37,62] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,18,39] [] 0 0 (by decide)) u104 104),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z509,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),Z509,Z509⟩,⟨(R Z1384 u28 28),(zp true [25,38,59] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 11 3 (by decide))⟩,⟨⟨(R Z825 u78 78),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1613,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z1613,Z1613⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [17,18,39] [] 0 0 (by decide)) u104 104),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 41 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 53 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z922,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z922,Z922⟩,⟨Z1768,(R (zp false [5,23] [46] 0 1 (by decide)) u24 24),Z1768,Z1768⟩,⟨Z2628,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u104 104),Z2628,Z2628⟩⟩,⟨⟨Z194,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z194,Z194⟩,⟨Z1095,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u78 78) u126 126),Z1095,Z1095⟩,⟨Z2017,(R (R (zp false [23,39] [46] 0 1 (by decide)) u24 24) u104 104),Z2017,Z2017⟩,(R (R u120 (zl 55 1 [54,53,51,63,23] (by decide)) 120) u128 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u120 Z1243 120),(zp true [21,28,47] [] 0 0 (by decide)),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u64 (R u30 (zu 61 0 [63,53,29] (by decide)) 30) 64)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zp true [7,41,47] [] 0 0 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1455 92),(zp true [26,59,62] [] 0 0 (by decide)),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 7 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z960,(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1837,(zp false [6,18] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨Z2681,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u31 31),Z2681,Z2681⟩⟩,⟨⟨Z263,(zp true [14,47] [16] 1 0 (by decide)),Z263,Z263⟩,⟨Z1131,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1131,Z1131⟩,⟨Z2056,(zp false [33,57] [40] 1 0 (by decide)),Z2056,Z2056⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩,⟨⟨(R Z403 u104 104),(R (zp true [61,62] [16] 0 0 (by decide)) u126 126),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1302,(zp true [21,59,62] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R u64 (R u32 (zu 63 0 [62,47,31] (by decide)) 32) 64)⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1507,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z1507,Z1507⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u104 104),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 26 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1018,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u126 126),Z1018,Z1018⟩,⟨(R Z1889 u104 104),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R Z1889 u104 104),(R Z1889 u104 104)⟩,(R (zl 53 0 [52,55,49,61,21] (by decide)) u56 56)⟩,⟨⟨Z303,(zp true [22,62] [32] 0 1 (by decide)),Z303,Z303⟩,⟨(R (R Z1170 u24 24) u31 31),(zp true [19,25,37] [] 0 0 (by decide)),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨Z2178,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z478,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z478,Z478⟩,⟨Z1341,(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),Z1341,Z1341⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u24 24),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 5 5 (by decide))⟩,⟨⟨Z758,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z758,Z758⟩,⟨(R u32 (R u30 Z1530 30) 32),(zp true [38,47,59] [] 0 0 (by decide)),(R u32 (R u30 Z1530 30) 32),(R u32 (R u30 Z1530 30) 32)⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u24 24),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨Z162,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z162,Z162⟩,⟨Z1042,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1967,(R (zp false [18,30] [46] 0 1 (by decide)) u31 31),Z1967,Z1967⟩,(R u120 (zu 54 1 [55,52,22] (by decide)) 120)⟩,⟨⟨Z342,(zp true [28,41] [32] 0 1 (by decide)),Z342,Z342⟩,⟨Z1190,(zp true [19,47,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,20,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1389 92),(R (zp true [25,47,61] [] 0 0 (by decide)) u126 126),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u24 24),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 13 2 (by decide))⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1618,(zp false [3,6] [46] 0 1 (by decide)),Z1618,Z1618⟩,⟨Z2574,(zp false [17,20,53] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 42 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
