import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s31553 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 204075) (lf 8389845516341284) (lf 3589)) (node (lf 7661178377) (lf 28505337940) (lf 7661178377) (lf 7661178377)) (node (lf 17331158585) (lf 13765133242398) (lf 17331158585) (lf 17331158585)) (node (lf 118501) (lf 14045649344584) (lf 118501) (lf 118501))) (node (node (lf 27017941639) (lf 217441) (lf 8389848200695864) (lf 27017941639)) (node (lf 8468057615) (lf 25002275856) (lf 8468057615) (lf 8468057615)) (node (lf 20748875) (lf 23398997036) (lf 20748875) (lf 20748875)) (node (lf 29153899) (lf 7329637663262728) (lf 29153899) (lf 29153899))) (node (node (lf 21242383) (lf 19358828048) (lf 21242383) (lf 21242383)) (node (lf 24878343831) (lf 8948395816800280) (lf 24878343831) (lf 24878343831)) (node (lf 54894285) (lf 34136980526) (lf 54894285) (lf 54894285)) (node (lf 16271074901) (lf 16377276024844) (lf 16271074901) (lf 16271074901))) (node (node (lf 29577262228) (lf 17480965225518) (lf 29577262228) (lf 29577262228)) (node (lf 16794286651) (lf 15413595389976) (lf 16794286651) (lf 16794286651)) (node (lf 23368217) (lf 30118821966) (lf 23368217) (lf 23368217)) (node (lf 9024756340341950) (lf 8316175283941390) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 83591) (lf 198973) (lf 6909078489036838) (lf 83591)) (node (lf 48583305) (lf 6765864145661968) (lf 48583305) (lf 48583305)) (node (lf 101059) (lf 15414401744926) (lf 101059) (lf 101059)) (node (lf 117349) (lf 8952251086848076) (lf 117349) (lf 117349))) (node (node (lf 11278859) (lf 203117) (lf 8177093236006972) (lf 11278859)) (node (lf 25681548967) (lf 7050087903559696) (lf 25681548967) (lf 25681548967)) (node (lf 14649952781) (lf 34136456236) (lf 14649952781) (lf 14649952781)) (node (lf 12814616116631596) (lf 9018899852973064) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 7400970914441363) (lf 14044985595928) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16257413687) (lf 7259958260816920) (lf 16257413687) (lf 16257413687)) (node (lf 54891153) (lf 14179598638126) (lf 54891153) (lf 54891153)) (node (lf 31780407) (lf 13081949796364) (lf 31780407) (lf 31780407))) (node (node (lf 17055257) (lf 58803808) (lf 17055257) (lf 17055257)) (node (lf 17062723131) (lf 23126890526) (lf 17062723131) (lf 17062723131)) (node (lf 128733) (lf 7894517940256822) (lf 128733) (lf 128733)) (node (lf 67501761) (lf 8319473818849294) (lf 67501761) (lf 67501761)))) (node (node (node (lf 18098693) (lf 209221) (lf 7331291494119466) (lf 18098693)) (node (lf 6556273527833738) (lf 10877036149776) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 20746823) (lf 24471694376) (lf 20746823) (lf 20746823)) (node (lf 62245573) (lf 29979867148) (lf 62245573) (lf 62245573))) (node (node (lf 6316368399) (lf 211321) (lf 9023992342046782) (lf 6316368399)) (node (lf 45437585) (lf 14038132103184) (lf 45437585) (lf 45437585)) (node (lf 106063) (lf 7190829151060012) (lf 106063) (lf 106063)) (node (lf 62772943) (lf 8316449356544008) (lf 62772943) (lf 62772943))) (node (node (lf 40185491) (lf 15419376713758) (lf 40185491) (lf 40185491)) (node (lf 13219017609368) (lf 7893826718952472) (lf 13219017609368) (lf 13219017609368)) (node (lf 32941386437) (lf 34139077686) (lf 32941386437) (lf 32941386437)) (node (lf 128635) (lf 16248963387404) (lf 128635) (lf 128635))) (node (node (lf 91811) (lf 13770116599866) (lf 91811) (lf 91811)) (node (lf 17062190623) (lf 7893277768440862) (lf 17062190623) (lf 17062190623)) (node (lf 24422989) (lf 15418158792762) (lf 24422989) (lf 24422989)) (node (lf 199949) (lf 9018628733160484) (lf 199949) (lf 199949)))) (node (node (node (lf 39657095) (lf 209233) (lf 7331017689952306) (lf 39657095)) (node (lf 45438629) (lf 6556132301101072) (lf 45438629) (lf 45438629)) (node (lf 5912387943877871624) (lf 13216719601704) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 60657319) (lf 13487288883208) (lf 60657319) (lf 60657319))) (node (node (lf 23529856651) (lf 213375) (lf 23529856651) (lf 23529856651)) (node (lf 32664022707) (lf 6555171302161432) (lf 32664022707) (lf 32664022707)) (node (lf 10892384841) (lf 8951422158153772) (lf 10892384841) (lf 10892384841)) (node (lf 122577) (lf 11289062546444) (lf 122577) (lf 122577))) (node (node (lf 14868143221908) (lf 26217609260) (lf 14868143221908) (lf 14868143221908)) (node (lf 33738816187) (lf 7472851201331224) (lf 33738816187) (lf 33738816187)) (node (lf 126675) (lf 50395200) (lf 126675) (lf 126675)) (node (lf 6849983639570135100) (lf 8385169639098382) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 5299825134215644166) (lf 14045636759587) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 34275686063) (lf 7049677465744414) (lf 34275686063) (lf 34275686063)) (node (lf 114335) (lf 14182013508672) (lf 114335) (lf 114335)) (node (lf 218399) (lf 7331290688813092) (lf 218399) (lf 218399))))) (node (node (node (node (lf 5639) (lf 216367) (lf 8601226628356132) (lf 5639)) (node (lf 14107824677) (lf 30115950688) (lf 14107824677) (lf 14107824677)) (node (lf 33849913) (lf 14040011151390) (lf 33849913) (lf 33849913)) (node (lf 117411) (lf 14595405162568) (lf 117411) (lf 117411))) (node (node (lf 27017945737) (lf 197987) (lf 9023991536740408) (lf 27017945737)) (node (lf 10633247847109646) (lf 27686640656) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 53843595) (lf 7259960945171500) (lf 53843595) (lf 53843595)) (node (lf 65920747) (lf 9018487536109576) (lf 65920747) (lf 65920747))) (node (node (lf 21242377) (lf 17476662393872) (lf 21242377) (lf 21242377)) (node (lf 24878337687) (lf 6556133374842904) (lf 24878337687) (lf 24878337687)) (node (lf 28105872017) (lf 7261198164197422) (lf 28105872017) (lf 28105872017)) (node (lf 13097123769017444) (lf 14315952294924) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 81439) (lf 51213370) (lf 81439) (lf 81439)) (node (lf 11126791401141292) (lf 17475181277208) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 56994457) (lf 30120394836) (lf 56994457) (lf 56994457)) (node (lf 131713) (lf 8316450161850382) (lf 131713) (lf 131713)))) (node (node (node (lf 99979) (lf 201023) (lf 8386822127777830) (lf 99979)) (node (lf 7931189803) (lf 7469551592681488) (lf 7931189803) (lf 7931189803)) (node (lf 11428729413) (lf 23129511976) (lf 11428729413) (lf 11428729413)) (node (lf 27576869) (lf 15420844195918) (lf 27576869) (lf 27576869))) (node (node (lf 53288587) (lf 201071) (lf 9021518172430396) (lf 53288587)) (node (lf 32123999887) (lf 13213498376208) (lf 32123999887) (lf 32123999887)) (node (lf 5984586550283110412) (lf 7260510700989484) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 16317982808236) (lf 6697693350490120) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 18977855382532) (lf 26212366360) (lf 18977855382532) (lf 18977855382532)) (node (lf 8739115545) (lf 25004373016) (lf 8739115545) (lf 8739115545)) (node (lf 58963) (lf 8952247060316206) (lf 58963) (lf 58963)) (node (lf 66973367) (lf 16243057784844) (lf 66973367) (lf 66973367))) (node (node (lf 25461279) (lf 83580) (lf 25461279) (lf 25461279)) (node (lf 8740691487) (lf 7048715393062942) (lf 8740691487) (lf 8740691487)) (node (lf 114331) (lf 14043232376886) (lf 114331) (lf 114331)) (node (lf 197891) (lf 9023985899595790) (lf 197891) (lf 197891)))) (node (node (node (lf 51712645) (lf 216393) (lf 9020141366966314) (lf 51712645)) (node (lf 8245948290253962) (lf 22586347536) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 52792967) (lf 30108860456) (lf 52792967) (lf 52792967)) (node (lf 60132005) (lf 14318369022008) (lf 60132005) (lf 60132005))) (node (node (lf 10611334663) (lf 219513) (lf 9023443391535172) (lf 10611334663)) (node (lf 88721) (lf 14175572106256) (lf 88721) (lf 88721)) (node (lf 6020121941324106766) (lf 8950597524426796) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62770863) (lf 7331424369671176) (lf 62770863) (lf 62770863))) (node (node (lf 41758355) (lf 17476666063902) (lf 41758355) (lf 41758355)) (node (lf 13219017609368) (lf 7894101596861464) (lf 13219017609368) (lf 13219017609368)) (node (lf 8600134121530516) (lf 27697650746) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66975475) (lf 16799258171404) (lf 66975475) (lf 66975475))) (node (node (lf 10280714513697314) (lf 26221277242) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 25954186911) (lf 24469072926) (lf 25954186911) (lf 25954186911)) (node (lf 59095757) (lf 7472856570040384) (lf 59095757) (lf 59095757)) (node (lf 197903) (lf 7330053738222628) (lf 197903) (lf 197903)))) (node (node (node (lf 52252295) (lf 217429) (lf 8175718309591096) (lf 52252295)) (node (lf 31859235499) (lf 7893138450438160) (lf 31859235499) (lf 31859235499)) (node (lf 28104297097) (lf 7261747114709032) (lf 28104297097) (lf 28104297097)) (node (lf 12674634408839208) (lf 5780013451320328) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 27829026447) (lf 221567) (lf 27829026447) (lf 27829026447)) (node (lf 16655125669538) (lf 7258858749180952) (lf 16655125669538) (lf 16655125669538)) (node (lf 10892382737) (lf 23118016556) (lf 10892382737) (lf 10892382737)) (node (lf 131817) (lf 12938336279564) (lf 131817) (lf 131817))) (node (node (lf 79387) (lf 13426113413166) (lf 79387) (lf 79387)) (node (lf 25684698779) (lf 8950594840072216) (lf 25684698779) (lf 25684698779)) (node (lf 102039) (lf 28506630216) (lf 102039) (lf 102039)) (node (lf 130687) (lf 8174200843947022) (lf 130687) (lf 130687))) (node (node (lf 24606232199) (lf 15420057501768) (lf 24606232199) (lf 24606232199)) (node (lf 34275683999) (lf 12803060560926) (lf 34275683999) (lf 34275683999)) (node (lf 9022690991124688) (lf 14594330372160) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 202021) (lf 8597928093448228) (lf 202021) (lf 202021))))) (node (node (node (node (lf 4650039322884967428) (lf 205107) (lf 6626366559638566) (lf 4650039322884967428)) (node (lf 24874667685) (lf 34134097016) (lf 24874667685) (lf 24874667685)) (node (lf 50691769) (lf 14177450105886) (lf 50691769) (lf 50691769)) (node (lf 118435) (lf 8952250549977160) (lf 118435) (lf 118435))) (node (node (lf 7047339141565572) (lf 209251) (lf 8386962519522364) (lf 7047339141565572)) (node (lf 45962895) (lf 37812240) (lf 45962895) (lf 45962895)) (node (lf 8247326714725514) (lf 25009615916) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 61707947) (lf 8314937528044552) (lf 61707947) (lf 61707947))) (node (node (lf 54862479) (lf 13423423281176) (lf 54862479) (lf 54862479)) (node (lf 33199842983) (lf 7470927055968280) (lf 33199842983) (lf 33199842983)) (node (lf 30253882057) (lf 13217525956654) (lf 30253882057) (lf 30253882057)) (node (lf 32946899156) (lf 15965762901004) (lf 32946899156) (lf 32946899156))) (node (node (lf 25677346447) (lf 52528712) (lf 25677346447) (lf 25677346447)) (node (lf 50690747) (lf 6766965536346142) (lf 50690747) (lf 50690747)) (node (lf 47691) (lf 58781792) (lf 47691) (lf 47691)) (node (lf 17347441249) (lf 9020275047824398) (lf 17347441249) (lf 17347441249)))) (node (node (node (lf 68101) (lf 213313) (lf 8177090283216934) (lf 68101)) (node (lf 5372024290913567754) (lf 8947295231422480) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 30789702341) (lf 23397948456) (lf 30789702341) (lf 30789702341)) (node (lf 30722629) (lf 17483234342996) (lf 30722629) (lf 30722629))) (node (node (lf 10346570253) (lf 218023) (lf 9023167439884348) (lf 10346570253)) (node (lf 50683565) (lf 7261743893483536) (lf 50683565) (lf 50683565)) (node (lf 31864494789) (lf 12530062748716) (lf 31864494789) (lf 31864494789)) (node (lf 17074802223) (lf 8316174478635016) (lf 17074802223) (lf 17074802223))) (node (node (lf 40184453) (lf 13423424854046) (lf 40184453) (lf 40184453)) (node (lf 10981929802813464) (lf 27688737816) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 108179) (lf 25012237366) (lf 108179) (lf 108179)) (node (lf 17345866345) (lf 15969252575244) (lf 17345866345) (lf 17345866345))) (node (node (lf 25461265) (lf 13425310200886) (lf 25461265) (lf 25461265)) (node (lf 8471211551) (lf 7893140329486366) (lf 8471211551) (lf 8471211551)) (node (lf 128715) (lf 7190831030108218) (lf 128715) (lf 128715)) (node (lf 205711) (lf 9023986704902164) (lf 205711) (lf 205711)))) (node (node (node (lf 13491068014725) (lf 218445) (lf 9020691122784298) (lf 13491068014725)) (node (lf 14641550885) (lf 7470651104317456) (lf 14641550885) (lf 14641550885)) (node (lf 14112034313) (lf 7893828866436136) (lf 14112034313) (lf 14112034313)) (node (lf 29150791) (lf 17617452580412) (lf 29150791) (lf 29150791))) (node (node (lf 4866635143709728262) (lf 211325) (lf 9023445002147920) (lf 4866635143709728262)) (node (lf 13217538592912) (lf 8952243033784336) (lf 13217538592912) (lf 13217538592912)) (node (lf 32132931215) (lf 14041890199596) (lf 32132931215) (lf 32132931215)) (node (lf 8953285932850350) (lf 8177086256685064) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 48049799) (lf 13216705708072) (lf 48049799) (lf 48049799)) (node (lf 8471737899) (lf 7190826466705432) (lf 8471737899) (lf 8471737899)) (node (lf 60999) (lf 48822330) (lf 60999) (lf 60999)) (node (lf 65918651) (lf 5851894829828110) (lf 65918651) (lf 65918651))) (node (node (lf 11842341913732) (lf 14044996081728) (lf 11842341913732) (lf 11842341913732)) (node (lf 34276212407) (lf 27421874206) (lf 34276212407) (lf 34276212407)) (node (lf 113357) (lf 8950600208781376) (lf 113357) (lf 113357)) (node (lf 198933) (lf 9018903611069476) (lf 198933) (lf 198933)))) (node (node (node (lf 5509489161) (lf 210267) (lf 9020143246014520) (lf 5509489161)) (node (lf 16243074880676) (lf 23391656976) (lf 16243074880676) (lf 16243074880676)) (node (lf 31327621769) (lf 14041353328680) (lf 31327621769) (lf 31327621769)) (node (lf 12674634408300584) (lf 6694807132445704) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 7259959083474570) (lf 42803216) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 93751) (lf 10878110940184) (lf 93751) (lf 93751)) (node (lf 13040392721) (lf 25010140206) (lf 13040392721) (lf 13040392721)) (node (lf 124531) (lf 16374323223564) (lf 124531) (lf 124531))) (node (node (lf 79507) (lf 14594747181102) (lf 79507) (lf 79507)) (node (lf 33737762475) (lf 7473263518194712) (lf 33737762475) (lf 33737762475)) (node (lf 25473621) (lf 34143796296) (lf 25473621) (lf 25473621)) (node (lf 6886012574026480702) (lf 7330050785432590) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 8104935923207842) (lf 14183643782220) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8950050334530718) (lf 7190827272011806) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 17622443339984) (lf 15418965147712) (lf 17622443339984) (lf 17622443339984)) (node (lf 197927) (lf 9020278000614436) (lf 197927) (lf 197927))))) (node (node (node (node (lf 83589) (lf 205113) (lf 8175441015762982) (lf 83589)) (node (lf 48583333) (lf 6062176698642448) (lf 48583333) (lf 48583333)) (node (lf 67470013) (lf 14589766969374) (lf 67470013) (lf 67470013)) (node (lf 124611) (lf 14183624121420) (lf 124611) (lf 124611))) (node (node (lf 7048439728771716) (lf 204137) (lf 8317006091683900) (lf 7048439728771716)) (node (lf 62742183) (lf 8949356815739920) (lf 62742183) (lf 62742183)) (node (lf 14649955853) (lf 28499290156) (lf 14649955853) (lf 14649955853)) (node (lf 16805841453) (lf 6907837511914504) (lf 16805841453) (lf 16805841453))) (node (node (lf 13380115) (lf 13424765463576) (lf 13380115) (lf 13380115)) (node (lf 8668436978551958) (lf 8948670694709272) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 30253882001) (lf 7262022797924398) (lf 30253882001) (lf 30253882001)) (node (lf 32946899156) (lf 12943973445644) (lf 32946899156) (lf 32946899156))) (node (node (lf 15281266963598) (lf 54101582) (lf 15281266963598) (lf 15281266963598)) (node (lf 97855) (lf 7892865451577374) (lf 97855) (lf 97855)) (node (lf 63051) (lf 66649208) (lf 63051) (lf 63051)) (node (lf 17346916929) (lf 8317824551395342) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 5511685) (lf 198981) (lf 6697697913892906) (lf 5511685)) (node (lf 31590275755) (lf 6766276462525456) (lf 31590275755) (lf 31590275755)) (node (lf 7473132551373956) (lf 7259960408300584) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64344805) (lf 34124396664) (lf 64344805) (lf 64344805))) (node (node (lf 9434640309819914) (lf 202101) (lf 9023579756747836) (lf 9434640309819914)) (node (lf 50683537) (lf 13763255242768) (lf 50683537) (lf 50683537)) (node (lf 16245767640260) (lf 7190416834196524) (lf 16245767640260) (lf 16245767640260)) (node (lf 12885122300288046) (lf 6697968228399112) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 14588969297028) (lf 13426109218846) (lf 14588969297028) (lf 14588969297028)) (node (lf 25952612009) (lf 39909400) (lf 25952612009) (lf 25952612009)) (node (lf 6128138514200037396) (lf 28501911606) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6777925770117435480) (lf 15970863194124) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 22051) (lf 15419383005238) (lf 22051) (lf 22051)) (node (lf 17062196767) (lf 23395327006) (lf 17062196767) (lf 17062196767)) (node (lf 113245) (lf 8950049647657018) (lf 113245) (lf 113245)) (node (lf 200969) (lf 8174203796737060) (lf 200969) (lf 200969)))) (node (node (node (lf 10231303) (lf 216399) (lf 8389846321647658) (lf 10231303)) (node (lf 8199096845) (lf 8948394743058448) (lf 8199096845) (lf 8199096845)) (node (lf 14114132489) (lf 7190828614189096) (lf 14114132489) (lf 14114132489)) (node (lf 61198023) (lf 11425696716808) (lf 61198023) (lf 61198023))) (node (node (lf 27821153927) (lf 219517) (lf 8601235755161704) (lf 27821153927)) (node (lf 10774259140674578) (lf 5921852599843864) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 8389164252632206) (lf 14179330202668) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 67493609) (lf 9021511193108488) (lf 67493609) (lf 67493609))) (node (node (lf 24870464137) (lf 14041878648867) (lf 24870464137) (lf 24870464137)) (node (lf 8471209515) (lf 13214572118040) (lf 8471209515) (lf 8471209515)) (node (lf 111303) (lf 27699223616) (lf 111303) (lf 111303)) (node (lf 17346910781) (lf 6696319766251534) (lf 17346910781) (lf 17346910781))) (node (node (lf 15691169481860) (lf 26222850112) (lf 15691169481860) (lf 15691169481860)) (node (lf 25684700847) (lf 41480222) (lf 25684700847) (lf 25684700847)) (node (lf 48671) (lf 14044575602752) (lf 48671) (lf 48671)) (node (lf 206107) (lf 8316178236731428) (lf 206107) (lf 206107)))) (node (node (node (lf 4757210232804084740) (lf 207763) (lf 9020693001832504) (lf 4757210232804084740)) (node (lf 14910510631) (lf 11976547785744) (lf 14910510631) (lf 14910510631)) (node (lf 8177644761352328) (lf 15415742873640) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61196969) (lf 6624850704607240) (lf 61196969) (lf 61196969))) (node (node (lf 4464141) (lf 13426105548816) (lf 4464141) (lf 4464141)) (node (lf 8470160935) (lf 6766964731039768) (lf 8470160935) (lf 8470160935)) (node (lf 11828556983734288) (lf 28499814446) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 64874163) (lf 12941289080844) (lf 64874163) (lf 64874163))) (node (node (lf 41760395) (lf 15419380908078) (lf 41760395) (lf 41760395)) (node (lf 8809175004828826) (lf 7895888303269912) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 25473609) (lf 53538892) (lf 25473609) (lf 25473609)) (node (lf 34291445439) (lf 6627325411094542) (lf 34291445439) (lf 34291445439))) (node (node (lf 86569) (lf 27431598156) (lf 86569) (lf 86569)) (node (lf 8740698681) (lf 13215377424414) (lf 8740698681) (lf 8740698681)) (node (lf 54887) (lf 17480549988416) (lf 54887) (lf 54887)) (node (lf 208167) (lf 8317827504185380) (lf 208167) (lf 208167)))))) (node (node (node (node (node (lf 5637) (lf 207147) (lf 8600951750447140) (lf 5637)) (node (lf 14107824679) (lf 28505339988) (lf 14107824679) (lf 14107824679)) (node (lf 17070649) (lf 13765134290974) (lf 17070649) (lf 17070649)) (node (lf 120549) (lf 7895482428857416) (lf 120549) (lf 120549))) (node (node (lf 20573393541) (lf 218465) (lf 9023166903013432) (lf 20573393541)) (node (lf 14914706983) (lf 25807585296) (lf 14914706983) (lf 14914706983)) (node (lf 28089931) (lf 6556273498151980) (lf 28089931) (lf 28089931)) (node (lf 28628523) (lf 8174062599686152) (lf 28628523) (lf 28628523))) (node (node (lf 4463113) (lf 19358844432) (lf 4463113) (lf 4463113)) (node (lf 33200369331) (lf 6133920906631192) (lf 33200369331) (lf 33200369331)) (node (lf 28105874065) (lf 7893829671742510) (lf 28105874065) (lf 28105874065)) (node (lf 16807945813) (lf 17614231324684) (lf 16807945813) (lf 16807945813))) (node (node (lf 57768090) (lf 47793718) (lf 57768090) (lf 57768090)) (node (lf 16793237037) (lf 15413596438552) (lf 16793237037) (lf 16793237037)) (node (lf 31765017) (lf 54063182) (lf 31765017) (lf 31765017)) (node (lf 9024756338244798) (lf 6909075267811342) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 99975) (lf 203069) (lf 7331290957248550) (lf 99975)) (node (lf 61174441) (lf 7047339124469776) (lf 61174441) (lf 61174441)) (node (lf 102083) (lf 8952244912832542) (lf 102083) (lf 102083)) (node (lf 28627557) (lf 17482160601164) (lf 28627557) (lf 28627557))) (node (node (lf 11279883) (lf 207213) (lf 8317830725410876) (lf 11279883)) (node (lf 23533014671) (lf 7190825392963600) (lf 23533014671) (lf 23533014671)) (node (lf 5984586550283113540) (lf 6556823253969964) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 6561611424266754092) (lf 6626912288924680) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 76309) (lf 14594741413912) (lf 76309) (lf 76309)) (node (lf 7664849433) (lf 7893276963134488) (lf 7664849433) (lf 7664849433)) (node (lf 59089553) (lf 7895891256059950) (lf 59089553) (lf 59089553)) (node (lf 33353271) (lf 13494268229644) (lf 33353271) (lf 33353271))) (node (node (lf 25443865) (lf 58820192) (lf 25443865) (lf 25443865)) (node (lf 8740695599) (lf 6415396690745374) (lf 8740695599) (lf 8740695599)) (node (lf 113307) (lf 8950049110786102) (lf 113307) (lf 113307)) (node (lf 34560918209) (lf 8389842563551246) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 18106885) (lf 211273) (lf 8175716430542890) (lf 18106885)) (node (lf 8245948290520738) (lf 10877037198352) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 27041351) (lf 25813876776) (lf 27041351) (lf 27041351)) (node (lf 62245541) (lf 31733897228) (lf 62245541) (lf 62245541))) (node (node (lf 10611335695) (lf 213369) (lf 8317831799152708) (lf 10611335695)) (node (lf 88745) (lf 14038133151760) (lf 88745) (lf 88745)) (node (lf 14919441935) (lf 7191378906877996) (lf 14919441935) (lf 14919441935)) (node (lf 62772911) (lf 8386818101245960) (lf 62772911) (lf 62772911))) (node (node (lf 41759383) (lf 26213937182) (lf 41759383) (lf 41759383)) (node (lf 25818393768) (lf 12527377345560) (lf 25818393768) (lf 25818393768)) (node (lf 32939281045) (lf 25818595386) (lf 32939281045) (lf 32939281045)) (node (lf 33356411) (lf 16386402865164) (lf 33356411) (lf 33356411))) (node (node (lf 84517) (lf 14044994508858) (lf 84517) (lf 84517)) (node (lf 5730834862954798110) (lf 11978426833950) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 32815701) (lf 8952248670928954) (lf 32815701) (lf 32815701)) (node (lf 203021) (lf 6485628801799204) (lf 203021) (lf 203021)))) (node (node (node (lf 43851399) (lf 211285) (lf 8175717504284722) (lf 43851399)) (node (lf 49633963) (lf 7048713514014736) (lf 49633963) (lf 49633963)) (node (lf 31325523653) (lf 13216720650280) (lf 31325523653) (lf 31325523653)) (node (lf 119401) (lf 14311925749768) (lf 119401) (lf 119401))) (node (node (lf 27824823947) (lf 215423) (lf 27824823947) (lf 27824823947)) (node (lf 32662972051) (lf 6766277536267288) (lf 32662972051) (lf 32662972051)) (node (lf 13040393805) (lf 15416279744556) (lf 13040393805) (lf 13040393805)) (node (lf 121577) (lf 11426502024204) (lf 121577) (lf 121577))) (node (node (lf 7612489329617032) (lf 45696558) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 25416263339) (lf 7895063669542936) (lf 25416263339) (lf 25416263339)) (node (lf 108183) (lf 34141699136) (lf 108183) (lf 108183)) (node (lf 6849983639568037948) (lf 8596275873204238) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 5299825683971458054) (lf 14045667956808) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34275686047) (lf 7190414955148318) (lf 34275686047) (lf 34275686047)) (node (lf 115297) (lf 14182014557248) (lf 115297) (lf 115297)) (node (lf 203041) (lf 8175715625236516) (lf 203041) (lf 203041))))) (node (node (node (node (lf 9735) (lf 197939) (lf 9023439096567844) (lf 9735)) (node (lf 14103628297) (lf 30115952736) (lf 14103628297) (lf 14103628297)) (node (lf 11267803901884472) (lf 14040012199966) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 120551) (lf 8951425916250184) (lf 120551) (lf 120551))) (node (node (lf 27022140041) (lf 200035) (lf 6909218880781372) (lf 27022140041)) (node (lf 10633247847107598) (lf 28491950096) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 61710027) (lf 7893279647489068) (lf 61710027) (lf 61710027)) (node (lf 62772939) (lf 6626087655197704) (lf 62772939) (lf 62772939))) (node (node (lf 9575649051678728) (lf 17480957361168) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 25683650215) (lf 7048714587756568) (lf 25683650215) (lf 25683650215)) (node (lf 59089615) (lf 7472304398303278) (lf 59089615) (lf 59089615)) (node (lf 13096848487663700) (lf 12667215434764) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 16530971) (lf 50415168) (lf 16530971) (lf 16530971)) (node (lf 11126791401141292) (lf 17475181279256) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 59093705) (lf 55636052) (lf 59093705) (lf 59093705)) (node (lf 17347443321) (lf 8386818906552334) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 83603) (lf 203071) (lf 8597928361883686) (lf 83603)) (node (lf 5370334616419582986) (lf 7891764060893200) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 5840188786643076100) (lf 6556135522326568) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30726757) (lf 27681419342) (lf 30726757) (lf 30726757))) (node (node (lf 44906123) (lf 203119) (lf 8319479992864828) (lf 44906123)) (node (lf 32128196263) (lf 13213499424784) (lf 32128196263) (lf 32128196263)) (node (lf 28105348805) (lf 7471616935095340) (lf 28105348805) (lf 28105348805)) (node (lf 122479) (lf 6908799584595976) (lf 122479) (lf 122479))) (node (node (lf 18977856170500) (lf 17476664491032) (lf 18977856170500) (lf 18977856170500)) (node (lf 16257413673) (lf 25809682456) (lf 16257413673) (lf 16257413673)) (node (lf 109267) (lf 23386452014) (lf 109267) (lf 109267)) (node (lf 64868023) (lf 16380497262604) (lf 64868023) (lf 64868023))) (node (node (lf 17052177) (lf 99964) (lf 17052177) (lf 17052177)) (node (lf 17062723119) (lf 7189452882466846) (lf 17062723119) (lf 17062723119)) (node (lf 108235) (lf 14043233425462) (lf 108235) (lf 108235)) (node (lf 199555) (lf 6626089265810452) (lf 199555) (lf 199555)))) (node (node (node (lf 43330181) (lf 211277) (lf 7331428933073962) (lf 43330181)) (node (lf 88621) (lf 6766963657297936) (lf 88621) (lf 88621)) (node (lf 60661447) (lf 44101672) (lf 60661447) (lf 60661447)) (node (lf 118375) (lf 16247776401468) (lf 118375) (lf 118375))) (node (node (lf 10615537167) (lf 221561) (lf 9023993147353156) (lf 10615537167)) (node (lf 98985) (lf 14587888969744) (lf 98985) (lf 98985)) (node (lf 6020685853485732878) (lf 7262022529488940) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 66969295) (lf 9020274242518024) (lf 66969295) (lf 66969295))) (node (node (lf 48049811) (lf 17480961031198) (lf 48049811) (lf 48049811)) (node (lf 25818386584) (lf 12802255254552) (lf 25818386584) (lf 25818386584)) (node (lf 8600133718083732) (lf 28502960186) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66975467) (lf 17623895037964) (lf 66975467) (lf 66975467))) (node (node (lf 5263725831013024772) (lf 26221279290) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 34276212411) (lf 25005945886) (lf 34276212411) (lf 34276212411)) (node (lf 115421) (lf 7895069038252096) (lf 115421) (lf 115421)) (node (lf 206095) (lf 8315216164049956) (lf 206095) (lf 206095)))) (node (node (node (lf 6977933276680327) (lf 218453) (lf 8316455798995000) (lf 6977933276680327)) (node (lf 49633957) (lf 11839108831248) (lf 49633957) (lf 49633957)) (node (lf 31329718981) (lf 7472853348814888) (lf 31329718981) (lf 31329718981)) (node (lf 12673603213496360) (lf 5991119685426184) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 6132957785691270) (lf 13420736819216) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 16654588003474) (lf 7469964983286808) (lf 16654588003474) (lf 16654588003474)) (node (lf 13040393745) (lf 17477865631788) (lf 13040393745) (lf 13040393745)) (node (lf 119505) (lf 14312731057164) (lf 119505) (lf 119505))) (node (node (lf 15482395) (lf 13770113454126) (lf 15482395) (lf 15482395)) (node (lf 25684694683) (lf 7895338547451928) (lf 25684694683) (lf 25684694683)) (node (lf 126615) (lf 30117249096) (lf 126615) (lf 126615)) (node (lf 17347436095) (lf 6485625849009166) (lf 17347436095) (lf 17347436095))) (node (node (lf 31052354215) (lf 26894725192) (lf 31052354215) (lf 31052354215)) (node (lf 34275679903) (lf 12803061609502) (lf 34275679903) (lf 34275679903)) (node (lf 15491736383696) (lf 14594331420736) (lf 15491736383696) (lf 15491736383696)) (node (lf 204069) (lf 9020140561659940) (lf 204069) (lf 204069))))) (node (node (node (node (lf 69253) (lf 220471) (lf 6696735304340518) (lf 69253)) (node (lf 48583335) (lf 34142485624) (lf 48583335) (lf 48583335)) (node (lf 67470015) (lf 14177451154462) (lf 67470015) (lf 67470015)) (node (lf 124651) (lf 26876112968) (lf 124651) (lf 124651))) (node (node (lf 7048438653193348) (lf 199017) (lf 9020281221839932) (lf 7048438653193348)) (node (lf 62742187) (lf 34129116176) (lf 62742187) (lf 62742187)) (node (lf 105037) (lf 25814925356) (lf 105037) (lf 105037)) (node (lf 121453) (lf 8385306272746504) (lf 121453) (lf 121453))) (node (node (lf 54862473) (lf 13423691717656) (lf 54862473) (lf 54862473)) (node (lf 6697699689188502) (lf 7893139524179992) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 54893257) (lf 8950048037044270) (lf 54893257) (lf 54893257)) (node (lf 64349412) (lf 16240641856524) (lf 64349412) (lf 64349412))) (node (node (lf 25677344399) (lf 53560908) (lf 25677344399) (lf 25677344399)) (node (lf 49641133) (lf 7048440515153950) (lf 49641133) (lf 49641133)) (node (lf 63069) (lf 58783840) (lf 63069) (lf 63069)) (node (lf 17347441217) (lf 7331837491841038) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 3412485) (lf 215361) (lf 9021515219640358) (lf 3412485)) (node (lf 5372024291182003210) (lf 5921851526102032) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 28641168005) (lf 6767379195386920) (lf 28641168005) (lf 28641168005)) (node (lf 30722597) (lf 30097338464) (lf 30722597) (lf 30722597))) (node (node (lf 9432437527680004) (lf 212339) (lf 8390123615475772) (lf 9432437527680004)) (node (lf 89773) (lf 7472850127589392) (lf 89773) (lf 89773)) (node (lf 31867640517) (lf 8949360573836332) (lf 31867640517) (lf 31867640517)) (node (lf 17074789935) (lf 8386543223336968) (lf 17074789935) (lf 17074789935))) (node (node (lf 55915157) (lf 13423693290526) (lf 55915157) (lf 55915157)) (node (lf 10985779033828392) (lf 28494047256) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 109141) (lf 25817546806) (lf 109141) (lf 109141)) (node (lf 17345866297) (lf 16244131530764) (lf 17345866297) (lf 17345866297))) (node (node (lf 19804102078480) (lf 13770115551286) (lf 19804102078480) (lf 19804102078480)) (node (lf 17062196791) (lf 11840987879454) (lf 17062196791) (lf 17062196791)) (node (lf 104091) (lf 7472306008916026) (lf 104091) (lf 104091)) (node (lf 207763) (lf 6626091413294116) (lf 207763) (lf 207763)))) (node (node (node (lf 69127) (lf 210255) (lf 8177090820087850) (lf 69127)) (node (lf 8199099917) (lf 7892863572529168) (lf 8199099917) (lf 8199099917)) (node (lf 14114132549) (lf 12529524829224) (lf 14114132549) (lf 14114132549)) (node (lf 29150759) (lf 17622165946428) (lf 29150759) (lf 29150759))) (node (node (lf 21378702987) (lf 212349) (lf 9023582441102416) (lf 21378702987)) (node (lf 15450531347) (lf 19359920144) (lf 15450531347) (lf 15450531347)) (node (lf 32132404879) (lf 14041891248172) (lf 32132404879) (lf 32132404879)) (node (lf 67493613) (lf 8317823746088968) (lf 67493613) (lf 67493613))) (node (node (lf 78361) (lf 45172268) (lf 78361) (lf 78361)) (node (lf 8202774059) (lf 7261195211407384) (lf 8202774059) (lf 8202774059)) (node (lf 6165082517612825622) (lf 34140126266) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17488499299514) (lf 5992632319232014) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 15691170269858) (lf 14594751899712) (lf 15691170269858) (lf 15691170269858)) (node (lf 25954180767) (lf 27690310686) (lf 25954180767) (lf 25954180767)) (node (lf 49759) (lf 7262025213843520) (lf 49759) (lf 49759)) (node (lf 199957) (lf 6626916047021092) (lf 199957) (lf 199957)))) (node (node (node (lf 9804456457) (lf 212315) (lf 9020280684969016) (lf 9804456457)) (node (lf 89647) (lf 6767375974161424) (lf 89647) (lf 89647)) (node (lf 8177645701663940) (lf 14041354377256) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61198025) (lf 7328125834763272) (lf 61198025) (lf 61198025))) (node (node (lf 7259959083474566) (lf 51191824) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8470687283) (lf 8947708622027800) (lf 8470687283) (lf 8470687283)) (node (lf 13040390673) (lf 25815449646) (lf 13040390673) (lf 13040390673)) (node (lf 30729779) (lf 11429454825484) (lf 30729779) (lf 30729779))) (node (node (lf 79499) (lf 15416541862947) (lf 79499) (lf 79499)) (node (lf 6697975103968410) (lf 7895475986406424) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 23374409) (lf 27702369356) (lf 23374409) (lf 23374409)) (node (lf 6886012573489609790) (lf 8174475721856014) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 8104385361822854) (lf 14595960645708) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8950050333482142) (lf 7261196016713758) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 52837) (lf 8952249476235328) (lf 52837) (lf 52837)) (node (lf 200999) (lf 7331840444631076) (lf 200999) (lf 200999))))) (node (node (node (node (lf 99973) (lf 210235) (lf 8316178505166886) (lf 99973)) (node (lf 44386953) (lf 6132545443344400) (lf 44386953) (lf 44386953)) (node (lf 67470009) (lf 14589768017950) (lf 67470009) (lf 67470009)) (node (lf 124579) (lf 14595940984908) (lf 124579) (lf 124579))) (node (node (lf 71179) (lf 207209) (lf 8387374836385852) (lf 71179)) (node (lf 50159247) (lf 7894100523119632) (lf 50159247) (lf 50159247)) (node (lf 14651005509) (lf 30109909036) (lf 14651005509) (lf 14651005509)) (node (lf 16805829165) (lf 7330049980126216) (lf 16805829165) (lf 16805829165))) (node (node (lf 7089683) (lf 13425302336536) (lf 7089683) (lf 7089683)) (node (lf 94777) (lf 23393754136) (lf 94777) (lf 94777)) (node (lf 54893201) (lf 7895341500241966) (lf 54893201) (lf 54893201)) (node (lf 64342228) (lf 16242520911884) (lf 64342228) (lf 64342228))) (node (node (lf 15281266961550) (lf 55658068) (lf 15281266961550) (lf 15281266961550)) (node (lf 8740697655) (lf 11566111019038) (lf 8740697655) (lf 8740697655)) (node (lf 38427) (lf 66649212) (lf 38427) (lf 38427)) (node (lf 17346904641) (lf 8388193296097294) (lf 17346904641) (lf 17346904641)))) (node (node (node (lf 9705989) (lf 200005) (lf 8316179042037802) (lf 9705989)) (node (lf 25144678027) (lf 7047751441333264) (lf 25144678027) (lf 25144678027)) (node (lf 8036082504795268) (lf 7893279110618152) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196997) (lf 14527762571272) (lf 61196997) (lf 61196997))) (node (node (lf 9434640309031940) (lf 205173) (lf 9023992073611324) (lf 9434640309031940)) (node (lf 98991) (lf 8950593766330384) (lf 98991) (lf 98991)) (node (lf 16247379040970) (lf 7260785578898476) (lf 16247379040970) (lf 16247379040970)) (node (lf 12886153764576302) (lf 6909074462504968) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 8139287) (lf 13770109259806) (lf 8139287) (lf 8139287)) (node (lf 25952611993) (lf 34131213336) (lf 25952611993) (lf 25952611993)) (node (lf 6128983214411523092) (lf 30112530486) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 6777925770117427256) (lf 16245742149644) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 84643) (lf 26220230710) (lf 84643) (lf 84643)) (node (lf 8470158879) (lf 6767377853209630) (lf 8470158879) (lf 8470158879)) (node (lf 25475669) (lf 7895343110854714) (lf 25475669) (lf 25475669)) (node (lf 201993) (lf 8314941286140964) (lf 201993) (lf 201993)))) (node (node (node (lf 37556871) (lf 198993) (lf 9023165023965226) (lf 37556871)) (node (lf 14645746213) (lf 6133919832889360) (lf 14645746213) (lf 14645746213)) (node (lf 5912387943877872708) (lf 7261197358891048) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61197991) (lf 12250333583368) (lf 61197991) (lf 61197991))) (node (node (lf 23529857679) (lf 221565) (lf 9023998516062316) (lf 23529857679)) (node (lf 10774259677545490) (lf 6062590089247768) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 8389164252630158) (lf 8951009841290284) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 122601) (lf 8389841758244872) (lf 122601) (lf 122601))) (node (node (lf 29173822101) (lf 14041901471788) (lf 29173822101) (lf 29173822101)) (node (lf 5660817894048289818) (lf 13214573166616) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126681) (lf 28504533056) (lf 126681) (lf 126681)) (node (lf 16807942717) (lf 7329638468569102) (lf 16807942717) (lf 16807942717))) (node (node (lf 7394316839) (lf 26222852160) (lf 7394316839) (lf 7394316839)) (node (lf 25684700831) (lf 41482270) (lf 25684700831) (lf 25684700831)) (node (lf 115423) (lf 8950875086690368) (lf 115423) (lf 115423)) (node (lf 213279) (lf 8597653215539236) (lf 213279) (lf 213279)))) (node (node (node (lf 4758336132710927364) (lf 211297) (lf 8177092699136056) (lf 4758336132710927364)) (node (lf 8468059663) (lf 11976548834320) (lf 8468059663) (lf 8468059663)) (node (lf 8177645701663880) (lf 15415743922216) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61182633) (lf 7328538151626760) (lf 61182633) (lf 61182633))) (node (node (lf 10876100109) (lf 13770105589776) (lf 10876100109) (lf 10876100109)) (node (lf 5588619561984085014) (lf 7470652178059288) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 11828556983210000) (lf 30110433326) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 65922739) (lf 14315683858444) (lf 65922739) (lf 65922739))) (node (node (lf 49102491) (lf 26218131502) (lf 49102491) (lf 49102491)) (node (lf 8809037429298330) (lf 14588961663000) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 31769177) (lf 53540940) (lf 31769177) (lf 31769177)) (node (lf 34291441343) (lf 6908800389902350) (lf 34291441343) (lf 34291441343))) (node (node (lf 7661178405) (lf 17482178690124) (lf 7661178405) (lf 7661178405)) (node (lf 17071677) (lf 13215378472990) (lf 17071677) (lf 17071677)) (node (lf 58983) (lf 7262026287585352) (lf 58983) (lf 58983)) (node (lf 197931) (lf 8388196248887332) (lf 197931) (lf 197931)))))) (node (node (node (node (node (lf 9733) (lf 208171) (lf 9023164218658852) (lf 9733)) (node (lf 14103629321) (lf 17483244043348) (lf 14103629321) (lf 14103629321)) (node (lf 17331157561) (lf 8950595645378590) (lf 17331157561) (lf 17331157561)) (node (lf 124645) (lf 8951013599386696) (lf 124645) (lf 124645))) (node (node (lf 27017941637) (lf 220075) (lf 8601229312710712) (lf 27017941637)) (node (lf 14910508559) (lf 26881331216) (lf 14910508559) (lf 14910508559)) (node (lf 54368971) (lf 6767379732257836) (lf 54368971) (lf 54368971)) (node (lf 29152811) (lf 8314800089090056) (lf 29152811) (lf 29152811))) (node (node (lf 10876099081) (lf 26210267152) (lf 10876099081) (lf 10876099081)) (node (lf 25684176551) (lf 23125317656) (lf 25684176551) (lf 25684176551)) (node (lf 30253883081) (lf 6768204634420270) (lf 30253883081) (lf 30253883081)) (node (lf 16808995413) (lf 12666678561804) (lf 16808995413) (lf 16808995413))) (node (node (lf 29577262228) (lf 51211318) (lf 29577262228) (lf 29577262228)) (node (lf 16794286637) (lf 8952244107526168) (lf 16794286637) (lf 16794286637)) (node (lf 59093717) (lf 54065230) (lf 59093717) (lf 59093717)) (node (lf 9024755801373886) (lf 7331287736023054) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 75403) (lf 205117) (lf 8175715893671974) (lf 75403)) (node (lf 61166217) (lf 7188076613873680) (lf 61166217) (lf 61166217)) (node (lf 104131) (lf 21238968350) (lf 104131) (lf 104131)) (node (lf 30724709) (lf 8951426721556558) (lf 30724709) (lf 30724709))) (node (node (lf 40705675) (lf 209261) (lf 8388199470112828) (lf 40705675)) (node (lf 32123999911) (lf 7261194137665552) (lf 32123999911) (lf 32123999911)) (node (lf 5984022775292528652) (lf 7049404466883628) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62245581) (lf 7330599735944200) (lf 62245581) (lf 62245581))) (node (node (lf 18969802318852) (lf 15419375140888) (lf 18969802318852) (lf 18969802318852)) (node (lf 16255315497) (lf 11977621527576) (lf 16255315497) (lf 16255315497)) (node (lf 7895689420968080) (lf 15416548180014) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 66973427) (lf 14318905096204) (lf 66973427) (lf 66973427))) (node (node (lf 17055249) (lf 83576) (lf 17055249) (lf 17055249)) (node (lf 8740695583) (lf 6556134180149278) (lf 8740695583) (lf 8740695583)) (node (lf 114379) (lf 7262023871666230) (lf 114379) (lf 114379)) (node (lf 67486401) (lf 8600948797657102) (lf 67486401) (lf 67486401)))) (node (node (node (lf 39129733) (lf 213321) (lf 8316453919946794) (lf 39129733)) (node (lf 8245123388097674) (lf 8947707548285968) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 54366919) (lf 27692932136) (lf 54366919) (lf 54366919)) (node (lf 64342725) (lf 15349719267364) (lf 64342725) (lf 64342725))) (node (node (lf 10615529999) (lf 214393) (lf 8599306777960516) (lf 10615529999)) (node (lf 50682513) (lf 7895474912664592) (lf 50682513) (lf 50682513)) (node (lf 14918915655) (lf 13767012290604) (lf 14918915655) (lf 14918915655)) (node (lf 66969319) (lf 8597924335351816) (lf 66969319) (lf 66969319))) (node (node (lf 40185479) (lf 21918971934) (lf 40185479) (lf 40185479)) (node (lf 25818393752) (lf 8949357889481752) (lf 25818393752) (lf 25818393752)) (node (lf 8600134121530564) (lf 26892341306) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32831035) (lf 17623358165004) (lf 32831035) (lf 32831035))) (node (node (lf 13566757381) (lf 14594750326842) (lf 13566757381) (lf 13566757381)) (node (lf 5733016363415923758) (lf 11978427882526) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 32815693) (lf 7191381591232576) (lf 32815693) (lf 32815693)) (node (lf 206093) (lf 6626366291203108) (lf 206093) (lf 206093)))) (node (node (node (lf 52240007) (lf 212309) (lf 6909080904955960) (lf 52240007)) (node (lf 62216875) (lf 7189451003418640) (lf 62216875) (lf 62216875)) (node (lf 29180138181) (lf 8950047231737896) (lf 29180138181) (lf 29180138181)) (node (lf 16267907625) (lf 16236078438408) (lf 16267907625) (lf 16267907625))) (node (node (lf 23529856647) (lf 217471) (lf 23529856647) (lf 23529856647)) (node (lf 32664020627) (lf 7047752515075096) (lf 32664020627) (lf 32664020627)) (node (lf 10892384785) (lf 15416280793132) (lf 10892384785) (lf 10892384785)) (node (lf 131821) (lf 11701380979724) (lf 131821) (lf 131821))) (node (node (lf 14868143221896) (lf 51207214) (lf 14868143221896) (lf 14868143221896)) (node (lf 33738290859) (lf 13764327936024) (lf 33738290859) (lf 33738290859)) (node (lf 126687) (lf 27432884296) (lf 126687) (lf 126687)) (node (lf 6849877879488034876) (lf 5992769758186510) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 5299825684776764422) (lf 14183106911304) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25683648159) (lf 7471889933956126) (lf 25683648159) (lf 25683648159)) (node (lf 33866321) (lf 8951012525644864) (lf 33866321) (lf 33866321)) (node (lf 198949) (lf 8316453114640420) (lf 198949) (lf 198949))))) (node (node (node (node (lf 9739) (lf 199987) (lf 9023988852385828) (lf 9739)) (node (lf 14107824649) (lf 17484863044704) (lf 14107824649) (lf 14107824649)) (node (lf 25954187961) (lf 8950870523287582) (lf 25954187961) (lf 25954187961)) (node (lf 124647) (lf 15420037840968) (lf 124647) (lf 124647))) (node (node (lf 27022144137) (lf 202083) (lf 8175856285416508) (lf 27022144137)) (node (lf 45962919) (lf 30102568976) (lf 45962919) (lf 45962919)) (node (lf 54367883) (lf 8948810818018348) (lf 54367883) (lf 54367883)) (node (lf 62772907) (lf 7329775102217224) (lf 62772907) (lf 62772907))) (node (node (lf 38084233) (lf 13421544225816) (lf 38084233) (lf 38084233)) (node (lf 25683650199) (lf 7189452077160472) (lf 25683650199) (lf 25683650199)) (node (lf 30253883025) (lf 7894516866514990) (lf 30253883025) (lf 30253883025)) (node (lf 13097123365570644) (lf 12942094390284) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 16530959) (lf 51216448) (lf 16530959) (lf 16530959)) (node (lf 21732013667372) (lf 6133646834028574) (lf 21732013667372) (lf 21732013667372)) (node (lf 59093657) (lf 55638100) (lf 59093657) (lf 59093657)) (node (lf 17347443297) (lf 8597925140658190) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 99987) (lf 209815) (lf 9020140830095398) (lf 99987)) (node (lf 5372024291182269986) (lf 10464719286288) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 5840189336935760900) (lf 6767241756432424) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28625477) (lf 17482429036622) (lf 28625477) (lf 28625477))) (node (node (lf 53302923) (lf 205711) (lf 8389848737566780) (lf 53302923)) (node (lf 32123997839) (lf 8950044010512400) (lf 32123997839) (lf 32123997839)) (node (lf 31863445189) (lf 7893829403307052) (lf 31863445189) (lf 31863445189)) (node (lf 17074804303) (lf 7331012052807688) (lf 17074804303) (lf 17074804303))) (node (node (lf 40184467) (lf 17480959458328) (lf 40184467) (lf 40184467)) (node (lf 16257413657) (lf 26883428376) (lf 16257413657) (lf 16257413657)) (node (lf 108227) (lf 17478134067246) (lf 108227) (lf 108227)) (node (lf 17487962426550) (lf 16792815695884) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 25440785) (lf 66668158) (lf 25440785) (lf 25440785)) (node (lf 17062723103) (lf 7259821627168798) (lf 17062723103) (lf 17062723103)) (node (lf 128723) (lf 15417621921846) (lf 128723) (lf 128723)) (node (lf 201607) (lf 8175713477752852) (lf 201607) (lf 201607)))) (node (node (node (lf 51718789) (lf 212301) (lf 9020278805920810) (lf 51718789)) (node (lf 8199099941) (lf 7048438636105744) (lf 8199099941) (lf 8199099941)) (node (lf 54365831) (lf 34135407656) (lf 54365831) (lf 54365831)) (node (lf 29151847) (lf 17617452574268) (lf 29151847) (lf 29151847))) (node (node (lf 4865508142411944966) (lf 199555) (lf 8319482677219408) (lf 4865508142411944966)) (node (lf 86673) (lf 15412521648144) (lf 86673) (lf 86673)) (node (lf 6020685853485730830) (lf 7473128763594796) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 66969263) (lf 7331836686534664) (lf 66969263) (lf 66969263))) (node (node (lf 41758343) (lf 44123688) (lf 41758343) (lf 41758343)) (node (lf 95803) (lf 8949632767390744) (lf 95803) (lf 95803)) (node (lf 45639) (lf 30113579066) (lf 45639) (lf 45639)) (node (lf 66975419) (lf 17624968783884) (lf 66975419) (lf 66975419))) (node (node (lf 10280713976038404) (lf 17480968371258) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 25954184879) (lf 25811255326) (lf 25954184879) (lf 25954184879)) (node (lf 58043085) (lf 13769696645184) (lf 58043085) (lf 58043085)) (node (lf 208143) (lf 8385584908751908) (lf 208143) (lf 208143)))) (node (node (node (lf 70153) (lf 210263) (lf 8386824543696952) (lf 70153)) (node (lf 62216869) (lf 11839109879824) (lf 62216869) (lf 62216869)) (node (lf 29178038921) (lf 7895065817026600) (lf 29178038921) (lf 29178038921)) (node (lf 6489412817325690920) (lf 6483700898339848) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 7258857692533894) (lf 13421542128656) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 16655124874386) (lf 7892177451498520) (lf 16655124874386) (lf 16655124874386)) (node (lf 13040392777) (lf 17477865633836) (lf 13040392777) (lf 13040392777)) (node (lf 131793) (lf 15962004790284) (lf 131793) (lf 131793))) (node (node (lf 9925982692320266) (lf 14044991363118) (lf 9925982692320266) (lf 9925982692320266)) (node (lf 33738815147) (lf 14039205845016) (lf 33738815147) (lf 33738815147)) (node (lf 8670640303869078) (lf 52490312) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6886012574028586078) (lf 6626363338413070) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 31052353159) (lf 26894727240) (lf 31052353159) (lf 31052353159)) (node (lf 6768549873409182) (lf 8949633572697118) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 17622443342040) (lf 8951424842508352) (lf 17622443342040) (lf 17622443342040)) (node (lf 207141) (lf 7331428127767588) (lf 207141) (lf 207141))))) (node (node (node (node (lf 71301) (lf 198969) (lf 6626916315456550) (lf 71301)) (node (lf 44387977) (lf 34142485628) (lf 44387977) (lf 44387977)) (node (lf 50690745) (lf 8951007962242078) (lf 50690745) (lf 50690745)) (node (lf 120515) (lf 17481623730248) (lf 120515) (lf 120515))) (node (node (lf 7048439726935172) (lf 201065) (lf 7331843665856572) (lf 7048439726935172)) (node (lf 50159271) (lf 7893825645210640) (lf 50159271) (lf 50159271)) (node (lf 14651005515) (lf 26888671276) (lf 14651005515) (lf 14651005515)) (node (lf 16805844557) (lf 6626362533106696) (lf 16805844557) (lf 16805844557))) (node (node (lf 27955371144) (lf 42807320) (lf 27955371144) (lf 27955371144)) (node (lf 8668436978558118) (lf 11840182573080) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 28105347729) (lf 7895066622332974) (lf 28105347729) (lf 28105347729)) (node (lf 64349396) (lf 16378081334284) (lf 64349396) (lf 64349396))) (node (node (lf 15277104901262) (lf 53577292) (lf 15277104901262) (lf 15277104901262)) (node (lf 50690733) (lf 7259546749259806) (lf 50690733) (lf 50690733)) (node (lf 47643) (lf 34150087776) (lf 47643) (lf 47643)) (node (lf 17347428929) (lf 8176262428264462) (lf 17347428929) (lf 17347428929)))) (node (node (node (lf 9703941) (lf 220481) (lf 8389845784776742) (lf 9703941)) (node (lf 25144679083) (lf 6062589015505936) (lf 25144679083) (lf 25144679083)) (node (lf 28642216581) (lf 7048854174194728) (lf 28642216581) (lf 28642216581)) (node (lf 26511909) (lf 17484844953696) (lf 26511909) (lf 26511909))) (node (node (lf 9434636550935556) (lf 199029) (lf 8601229849581628) (lf 9434636550935556)) (node (lf 50683561) (lf 7895062595801104) (lf 50683561) (lf 50683561)) (node (lf 8318658068976836) (lf 6768204365984812) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 12886153764588622) (lf 8597649457442824) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 28628560517) (lf 42810398) (lf 28628560517) (lf 28628560517)) (node (lf 10985778093510680) (lf 30104666136) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 15725791765) (lf 26891292726) (lf 15725791765) (lf 15725791765)) (node (lf 16271069753) (lf 16793889441804) (lf 16271069753) (lf 16271069753))) (node (node (lf 18979) (lf 14044993460278) (lf 18979) (lf 18979)) (node (lf 8471207455) (lf 11840988928030) (lf 8471207455) (lf 8471207455)) (node (lf 128667) (lf 7894518477127738) (lf 128667) (lf 128667)) (node (lf 209815) (lf 6696460157996068) (lf 209815) (lf 209815)))) (node (node (node (lf 3936775) (lf 213327) (lf 8388197054193706) (lf 3936775)) (node (lf 14645746219) (lf 11564230922256) (lf 14645746219) (lf 14645746219)) (node (lf 10890807817) (lf 7894103744345128) (lf 10890807817) (lf 10890807817)) (node (lf 62771943) (lf 17624968783955) (lf 62771943) (lf 62771943))) (node (node (lf 27821153931) (lf 213919) (lf 9023994757965904) (lf 27821153931)) (node (lf 10770410849977362) (lf 17474107535376) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 8389164252632262) (lf 8950872402335788) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 62773969) (lf 8388192490790920) (lf 62773969) (lf 62773969))) (node (node (lf 14955029) (lf 51206188) (lf 14955029) (lf 14955029)) (node (lf 8202774043) (lf 7472301445513240) (lf 8202774043) (lf 8202774043)) (node (lf 111315) (lf 26893914176) (lf 111315) (lf 111315)) (node (lf 17346914925) (lf 6485213532145678) (lf 17346914925) (lf 17346914925))) (node (node (lf 8033879178167428) (lf 15418975371328) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 34276212399) (lf 28495620126) (lf 34276212399) (lf 34276212399)) (node (lf 48719) (lf 7895343916161088) (lf 48719) (lf 48719)) (node (lf 205077) (lf 6627328363884580) (lf 205077) (lf 205077)))) (node (node (node (lf 9808650761) (lf 215387) (lf 8176268065409080) (lf 9808650761)) (node (lf 8468059687) (lf 7189588442373136) (lf 8468059687) (lf 8468059687)) (node (lf 7614145052117128) (lf 8950871865464872) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61197993) (lf 8172550771186696) (lf 61197993) (lf 61197993))) (node (node (lf 74257) (lf 13424763366416) (lf 74257) (lf 74257)) (node (lf 7664854567) (lf 22588444696) (lf 7664854567) (lf 7664854567)) (node (lf 11827525788405776) (lf 26889195566) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 6669628066400871474) (lf 11704333781004) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 95899) (lf 15416559452206) (lf 95899) (lf 95899)) (node (lf 8809175004832938) (lf 14176644799512) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 31765077) (lf 28507678796) (lf 31765077) (lf 31765077)) (node (lf 6885977045520137278) (lf 8315213211259918) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 8104935117636742) (lf 15420594372684) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8949980942916766) (lf 7472302250819614) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 54885) (lf 25802371136) (lf 54885) (lf 54885)) (node (lf 202023) (lf 9020690317477924) (lf 202023) (lf 202023))))) (node (node (node (node (lf 71303) (lf 212283) (lf 9019865952186406) (lf 71303)) (node (lf 61166245) (lf 20438855696) (lf 61166245) (lf 61166245)) (node (lf 17618139969720) (lf 8951420279105566) (lf 17618139969720) (lf 17618139969720)) (node (lf 100003) (lf 15420574711884) (lf 100003) (lf 100003))) (node (node (lf 3938827) (lf 209257) (lf 8598481070491708) (lf 3938827)) (node (lf 62750383) (lf 12801181512720) (lf 62750383) (lf 62750383)) (node (lf 10891856397) (lf 45150252) (lf 10891856397) (lf 10891856397)) (node (lf 12815647313021004) (lf 8174474916549640) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 47000211) (lf 13426107645976) (lf 47000211) (lf 47000211)) (node (lf 8739122729) (lf 6767377047903256) (lf 8739122729) (lf 8739122729)) (node (lf 59089609) (lf 14042159683630) (lf 59089609) (lf 59089609)) (node (lf 126583) (lf 16792278822924) (lf 126583) (lf 126583))) (node (node (lf 7824008685366414) (lf 55674452) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740697647) (lf 8948396622106654) (lf 8740697647) (lf 8740697647)) (node (lf 6237280849675981850) (lf 7894105623393334) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17345856065) (lf 8599299530203150) (lf 17345856065) (lf 17345856065)))) (node (node (node (lf 18094597) (lf 202053) (lf 9019866489057322) (lf 18094597)) (node (lf 31590276779) (lf 7188488930737168) (lf 31590276779) (lf 31590276779)) (node (lf 8036632260609156) (lf 11979769011240) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196965) (lf 15352396292104) (lf 61196965) (lf 61196965))) (node (node (lf 9434640309819908) (lf 207221) (lf 8598481338927166) (lf 9434640309819908)) (node (lf 89745) (lf 7262018771392528) (lf 89745) (lf 89745)) (node (lf 16247378252996) (lf 12804939609132) (lf 16247378252996) (lf 16247378252996)) (node (lf 12886153763527726) (lf 7331286930716680) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 14430743) (lf 14044987168798) (lf 14430743) (lf 14430743)) (node (lf 24878338713) (lf 6767926803721240) (lf 24878338713) (lf 24878338713)) (node (lf 32940337861) (lf 47771702) (lf 32940337861) (lf 32940337861)) (node (lf 6777925770114281528) (lf 16383181627404) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 85667) (lf 17480967322678) (lf 85667) (lf 85667)) (node (lf 17062194735) (lf 7048852832017438) (lf 17062194735) (lf 17062194735)) (node (lf 25475661) (lf 7895480549809210) (lf 25475661) (lf 25475661)) (node (lf 206089) (lf 8385310030842916) (lf 206089) (lf 206089)))) (node (node (node (lf 43848327) (lf 201041) (lf 8390121199556650) (lf 43848327)) (node (lf 14641547789) (lf 23123220496) (lf 14641547789) (lf 14641547789)) (node (lf 5911824443228325896) (lf 7472303592996904) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62770855) (lf 12662652016648) (lf 62770855) (lf 62770855))) (node (node (lf 27824824975) (lf 210303) (lf 9023998784497774) (lf 27824824975)) (node (lf 5516420955310408722) (lf 6132958833949720) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 8389164117101710) (lf 14591646017580) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 67493585) (lf 9023160460562440) (lf 67493585) (lf 67493585))) (node (node (lf 12664958429320) (lf 14594746656812) (lf 12664958429320) (lf 12664958429320)) (node (lf 25685227187) (lf 8950045084254232) (lf 25685227187) (lf 25685227187)) (node (lf 111255) (lf 30115151936) (lf 111255) (lf 111255)) (node (lf 6849983639570143324) (lf 8174063404992526) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 5298136284355380230) (lf 17480559688768) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 34275686071) (lf 34132786206) (lf 34275686071) (lf 34275686071)) (node (lf 114383) (lf 7473268886903872) (lf 114383) (lf 114383)) (node (lf 215327) (lf 9019865683750948) (lf 215327) (lf 215327)))) (node (node (node (lf 4758337232222555140) (lf 213345) (lf 8599305167347768) (lf 4758337232222555140)) (node (lf 14914706987) (lf 8948807059921936) (lf 14914706987) (lf 14914706987)) (node (lf 8177645701662856) (lf 8952246255009832) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16042568028328) (lf 6625950216243208) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 4464137) (lf 14044983498768) (lf 4464137) (lf 4464137)) (node (lf 25684176563) (lf 7892864646271000) (lf 25684176563) (lf 25684176563)) (node (lf 28105874121) (lf 45674542) (lf 28105874121) (lf 28105874121)) (node (lf 125557) (lf 15964957591564) (lf 125557) (lf 125557))) (node (node (lf 49362068) (lf 23396677678) (lf 49362068) (lf 49362068)) (node (lf 96829) (lf 14588962711576) (lf 96829) (lf 96829)) (node (lf 25473561) (lf 34144844876) (lf 25473561) (lf 25473561)) (node (lf 34290392767) (lf 7331012858114062) (lf 34290392767) (lf 34290392767))) (node (node (lf 5513169417) (lf 15420854419534) (lf 5513169417) (lf 5513169417)) (node (lf 17331158589) (lf 8950045889560606) (lf 17331158589) (lf 17331158589)) (node (lf 58987) (lf 7895344989902920) (lf 58987) (lf 58987)) (node (lf 199979) (lf 8599302482993188) (lf 199979) (lf 199979)))))) (node (node (node (node (node (lf 34309) (lf 210223) (lf 8390120394250276) (lf 34309)) (node (lf 7661177353) (lf 17483252431956) (lf 7661177353) (lf 7661177353)) (node (lf 33849917) (lf 7895339352758302) (lf 33849917) (lf 33849917)) (node (lf 117443) (lf 7895894745720904) (lf 117443) (lf 117443))) (node (node (lf 22722978441) (lf 221537) (lf 9023579219876920) (lf 22722978441)) (node (lf 14914706959) (lf 27418204176) (lf 14914706959) (lf 14914706959)) (node (lf 61709003) (lf 7189592200469548) (lf 61709003) (lf 61709003)) (node (lf 62248619) (lf 8385168833792008) (lf 62248619) (lf 62248619))) (node (node (lf 21242381) (lf 26210269200) (lf 21242381) (lf 21242381)) (node (lf 33201943223) (lf 6415395885439000) (lf 33201943223) (lf 33201943223)) (node (lf 54894281) (lf 7894104549651502) (lf 54894281) (lf 54894281)) (node (lf 16807938645) (lf 12941557517324) (lf 16807938645) (lf 16807938645))) (node (node (lf 57768084) (lf 48842298) (lf 57768084) (lf 57768084)) (node (lf 21723960603692) (lf 20433661976) (lf 21723960603692) (lf 21723960603692)) (node (lf 56994505) (lf 34145369166) (lf 56994505) (lf 56994505)) (node (lf 8989227831901374) (lf 8175712672446478) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 83595) (lf 197951) (lf 8316453383075878) (lf 83595)) (node (lf 8175441434724488) (lf 7258445358575632) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 100933) (lf 17475986583582) (lf 100933) (lf 100933)) (node (lf 27576901) (lf 15420843147342) (lf 27576901) (lf 27576901))) (node (node (lf 44899979) (lf 197999) (lf 8599305704218684) (lf 44899979)) (node (lf 25681548943) (lf 7894512839983120) (lf 25681548943) (lf 25681548943)) (node (lf 5984586550283113484) (lf 7190141956287532) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62233261) (lf 6627324605788168) (lf 62233261) (lf 62233261))) (node (node (lf 9716662359303172) (lf 26212364312) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 16255315481) (lf 24467500056) (lf 16255315481) (lf 16255315481)) (node (lf 43603) (lf 15416549228590) (lf 43603) (lf 43603)) (node (lf 66973415) (lf 15968178829324) (lf 66973415) (lf 66973415))) (node (node (lf 25443857) (lf 99960) (lf 25443857) (lf 25443857)) (node (lf 17062723127) (lf 6767240414255134) (lf 17062723127) (lf 17062723127)) (node (lf 128735) (lf 7895342573983798) (lf 128735) (lf 128735)) (node (lf 34560655552) (lf 8601223675566094) (lf 34560655552) (lf 34560655552)))) (node (node (node (lf 43324037) (lf 214345) (lf 8386822664648746) (lf 43324037)) (node (lf 8245948021818506) (lf 6133644954980368) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 60658375) (lf 28498241576) (lf 60658375) (lf 60658375)) (node (lf 64342693) (lf 16247770109988) (lf 64342693) (lf 64342693))) (node (node (lf 10611334667) (lf 215971) (lf 9021519246172228) (lf 10611334667)) (node (lf 98989) (lf 14175571057680) (lf 98989) (lf 98989)) (node (lf 6020685853485732934) (lf 13767013339180) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62770895) (lf 9020136803563528) (lf 62770895) (lf 62770895))) (node (node (lf 48050839) (lf 26213939230) (lf 48050839) (lf 48050839)) (node (lf 24878076056) (lf 7049676660438040) (lf 24878076056) (lf 24878076056)) (node (lf 7755433910044820) (lf 27429214266) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33355323) (lf 16386939738124) (lf 33355323) (lf 33355323))) (node (node (lf 10276865685341188) (lf 15419384053818) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 25954186935) (lf 8948808938970142) (lf 25954186935) (lf 25954186935)) (node (lf 59095765) (lf 7261750335934528) (lf 59095765) (lf 59095765)) (node (lf 208141) (lf 6696735035905060) (lf 208141) (lf 208141)))) (node (node (node (lf 43855495) (lf 214357) (lf 7331293373167672) (lf 43855495)) (node (lf 31855040165) (lf 7259819748120592) (lf 31855040165) (lf 31855040165)) (node (lf 31327621829) (lf 7191378370007080) (lf 31327621829) (lf 31327621829)) (node (lf 12674634408839240) (lf 17610473216008) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 27824823943) (lf 219519) (lf 27824823943) (lf 27824823943)) (node (lf 12806297306258) (lf 7188490004479000) (lf 12806297306258) (lf 12806297306258)) (node (lf 13040393801) (lf 8952246791880748) (lf 13040393801) (lf 13040393801)) (node (lf 121553) (lf 12663457324044) (lf 121553) (lf 121553))) (node (node (lf 14868143220872) (lf 13425308103726) (lf 14868143220872) (lf 14868143220872)) (node (lf 25684698795) (lf 13764328984600) (lf 25684698795) (lf 25684698795)) (node (lf 126663) (lf 27701320776) (lf 126663) (lf 126663)) (node (lf 6849983638762731580) (lf 6626088460504078) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 24607806119) (lf 14595423774792) (lf 24607806119) (lf 24607806119)) (node (lf 34275684015) (lf 7894102402167838) (lf 34275684015) (lf 34275684015)) (node (lf 6345578553394901072) (lf 7895893671979072) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 199973) (lf 8386821859342372) (lf 199973) (lf 199973))))) (node (node (node (node (lf 34323) (lf 202035) (lf 6485629070234662) (lf 34323)) (node (lf 44388005) (lf 51181688) (lf 44388005) (lf 44388005)) (node (lf 50691773) (lf 7895476791712798) (lf 50691773) (lf 50691773)) (node (lf 118467) (lf 15420038889544) (lf 118467) (lf 118467))) (node (node (lf 5921439234722948) (lf 207203) (lf 8316593774820412) (lf 5921439234722948)) (node (lf 50159275) (lf 37810192) (lf 50159275) (lf 50159275)) (node (lf 61707915) (lf 24472742956) (lf 61707915) (lf 61707915)) (node (lf 65918635) (lf 8174200038640648) (lf 65918635) (lf 65918635))) (node (node (lf 28089589385) (lf 11841667356696) (lf 28089589385) (lf 28089589385)) (node (lf 24608853655) (lf 7259820821862424) (lf 24608853655) (lf 24608853655)) (node (lf 54894225) (lf 13217524908078) (lf 54894225) (lf 54894225)) (node (lf 13097123769010260) (lf 14316489167884) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 5155429569463331854) (lf 52512328) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 21732014455340) (lf 22590017566) (lf 21732014455340) (lf 21732014455340)) (node (lf 56988313) (lf 34146942036) (lf 56988313) (lf 56988313)) (node (lf 17347443265) (lf 9020137608869902) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 6836920372497540) (lf 211265) (lf 8175853332626470) (lf 6836920372497540)) (node (lf 5372023466279846922) (lf 10464720334864) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 28642218693) (lf 7189454224644136) (lf 28642218693) (lf 28642218693)) (node (lf 28625445) (lf 15421648453716) (lf 28625445) (lf 28625445))) (node (node (lf 13904191757451) (lf 209263) (lf 8600954971672636) (lf 13904191757451)) (node (lf 32128196239) (lf 7191375148781584) (lf 32128196239) (lf 32128196239)) (node (lf 29717011141) (lf 12530061700140) (lf 29717011141) (lf 29717011141)) (node (lf 17074804271) (lf 8175436989231112) (lf 17074804271) (lf 17074804271))) (node (node (lf 55913107) (lf 11841668929566) (lf 55913107) (lf 55913107)) (node (lf 16255308313) (lf 27420301336) (lf 16255308313) (lf 16255308313)) (node (lf 124627) (lf 17478134069294) (lf 124627) (lf 124627)) (node (lf 17345867369) (lf 17617452562444) (lf 17345867369) (lf 17345867369))) (node (node (lf 25461273) (lf 66684542) (lf 25461273) (lf 25461273)) (node (lf 8471211567) (lf 7470927861274654) (lf 8471211567) (lf 8471211567)) (node (lf 108187) (lf 8952248134058038) (lf 108187) (lf 108187)) (node (lf 203659) (lf 9020138414176276) (lf 203659) (lf 203659)))) (node (node (node (lf 51726981) (lf 216397) (lf 8176266186360874) (lf 51726981)) (node (lf 6051088909) (lf 7259544870211600) (lf 6051088909) (lf 6051088909)) (node (lf 102985) (lf 6767928951204904) (lf 102985) (lf 102985)) (node (lf 27577895) (lf 17620555333692) (lf 27577895) (lf 27577895))) (node (node (lf 4866635141830415366) (lf 201607) (lf 8389851421921360) (lf 4866635141830415366)) (node (lf 98961) (lf 15412522696720) (lf 98961) (lf 98961)) (node (lf 6020685853350202382) (lf 7895341231806508) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62758575) (lf 8598474091169800) (lf 62758575) (lf 62758575))) (node (node (lf 48053911) (lf 44074536) (lf 48053911) (lf 48053911)) (node (lf 8471737907) (lf 7050088977301528) (lf 8471737907) (lf 8471737907)) (node (lf 61017) (lf 48820282) (lf 61017) (lf 61017)) (node (lf 65922747) (lf 7328538956933134) (lf 65922747) (lf 65922747))) (node (node (lf 10280714512909316) (lf 13770118172736) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 25954184863) (lf 26885001246) (lf 25954184863) (lf 25954184863)) (node (lf 113365) (lf 13769697693760) (lf 113365) (lf 113365)) (node (lf 211217) (lf 8596691142857764) (lf 211217) (lf 211217)))) (node (node (node (lf 9802355207) (lf 214359) (lf 8597930777802808) (lf 9802355207)) (node (lf 62225069) (lf 8948669620967440) (lf 62225069) (lf 62225069)) (node (lf 31325522569) (lf 7895340694935592) (lf 31325522569) (lf 31325522569)) (node (lf 12674634408824872) (lf 6624438387743752) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 7259957204161670) (lf 13423689620496) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8527424342803602) (lf 10878109891608) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 10891858449) (lf 24473267246) (lf 10891858449) (lf 10891858449)) (node (lf 17624191848656) (lf 16236883745804) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 81563) (lf 14182430317614) (lf 81563) (lf 81563)) (node (lf 25145726619) (lf 14039206893592) (lf 25145726619) (lf 25145726619)) (node (lf 111193) (lf 52492360) (lf 111193) (lf 111193)) (node (lf 6886012574028577854) (lf 6696732083115022) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 6415535501558918) (lf 17481641819208) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8950050334534830) (lf 7050089782607902) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 17622443342032) (lf 15418964099136) (lf 17622443342032) (lf 17622443342032)) (node (lf 208165) (lf 8386959298296868) (lf 208165) (lf 208165))))) (node (node (node (node (lf 75397) (lf 201017) (lf 6627328632320038) (lf 75397)) (node (lf 61166247) (lf 5569595485728784) (lf 61166247) (lf 61166247)) (node (lf 34544646841) (lf 7895889108576286) (lf 34544646841) (lf 34544646841)) (node (lf 120483) (lf 7895482965728332) (lf 120483) (lf 120483))) (node (node (lf 7048439728771718) (lf 202089) (lf 8176268602279996) (lf 7048439728771718)) (node (lf 45960847) (lf 12526303603728) (lf 45960847) (lf 45960847)) (node (lf 14649955909) (lf 27425544236) (lf 14649955909) (lf 14649955909)) (node (lf 16805841485) (lf 6696731277808648) (lf 16805841485) (lf 16805841485))) (node (node (lf 75283) (lf 51195928) (lf 75283) (lf 75283)) (node (lf 8668436978558102) (lf 11840183621656) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 59089613) (lf 8950597792862254) (lf 59089613) (lf 59089613)) (node (lf 32946899156) (lf 17615036634124) (lf 32946899156) (lf 32946899156))) (node (node (lf 15281266963606) (lf 54085198) (lf 15281266963606) (lf 15281266963606)) (node (lf 25819444396) (lf 7470652983365662) (lf 25819444396) (lf 25819444396)) (node (lf 42571) (lf 63608) (lf 42571) (lf 42571)) (node (lf 17346916961) (lf 8177087061991438) (lf 17346916961) (lf 17346916961)))) (node (node (node (lf 18092549) (lf 222127) (lf 6627329169190954) (lf 18092549)) (node (lf 25144153739) (lf 21244165136) (lf 25144153739) (lf 25144153739)) (node (lf 8036632798268098) (lf 7189591663598632) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62247653) (lf 17484844955744) (lf 62247653) (lf 62247653))) (node (node (lf 4830535838627795972) (lf 200053) (lf 9023442317793340) (lf 4830535838627795972)) (node (lf 89769) (lf 13763254194192) (lf 89769) (lf 89769)) (node (lf 15146256012484) (lf 7049679344792620) (lf 15146256012484) (lf 15146256012484)) (node (lf 12886153764588590) (lf 9019861925654536) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 55913093) (lf 51199006) (lf 55913093) (lf 55913093)) (node (lf 10985779033821208) (lf 39907352) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 6128983214411523140) (lf 27696602166) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17345860153) (lf 17618526308364) (lf 17345860153) (lf 17345860153))) (node (node (lf 20003) (lf 14594749278262) (lf 20003) (lf 20003)) (node (lf 17062196783) (lf 8948671500015646) (lf 17062196783) (lf 17062196783)) (node (lf 8811378329097370) (lf 13219135520826) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 198921) (lf 7329778860313636) (lf 198921) (lf 198921)))) (node (node (node (lf 10228231) (lf 215375) (lf 8319477576945706) (lf 10228231)) (node (lf 14641550861) (lf 11564231970832) (lf 14641550861) (lf 14641550861)) (node (lf 14112033289) (lf 7050091124785192) (lf 14112033289) (lf 14112033289)) (node (lf 64869095) (lf 11288257239048) (lf 64869095) (lf 64869095))) (node (node (lf 21378702983) (lf 215421) (lf 8390129521055848) (lf 21378702983)) (node (lf 10774259678340642) (lf 17474107537424) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 7825252091006094) (lf 14179329154092) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 122605) (lf 8599298724896776) (lf 122605) (lf 122605))) (node (node (lf 14955017) (lf 13426112888876) (lf 14955017) (lf 14955017)) (node (lf 16524801587) (lf 7894513913724952) (lf 16524801587) (lf 16524801587)) (node (lf 114393) (lf 27430787136) (lf 114393) (lf 114393)) (node (lf 17346914877) (lf 6625951021549582) (lf 17346914877) (lf 17346914877))) (node (node (lf 15690632610948) (lf 15419385626688) (lf 15690632610948) (lf 15690632610948)) (node (lf 34276212383) (lf 30106239006) (lf 34276212383) (lf 34276212383)) (node (lf 65119) (lf 14044574554176) (lf 65119) (lf 65119)) (node (lf 206101) (lf 8175440747327524) (lf 206101) (lf 206101)))) (node (node (node (lf 9808654857) (lf 218459) (lf 8598480533620792) (lf 9808654857)) (node (lf 6319525391) (lf 7893275889392656) (lf 6319525391) (lf 6319525391)) (node (lf 8177095005538440) (lf 7895478133890088) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61197001) (lf 8383657005292552) (lf 61197001) (lf 61197001))) (node (node (lf 2285640201) (lf 13425300239376) (lf 2285640201) (lf 2285640201)) (node (lf 8470687271) (lf 6415121007530008) (lf 8470687271) (lf 8470687271)) (node (lf 11828556983736336) (lf 27426068526) (lf 11828556983736336) (lf 11828556983736336)) (node (lf 64349875) (lf 12666410125324) (lf 64349875) (lf 64349875))) (node (node (lf 41760403) (lf 15416541873710) (lf 41760403) (lf 41760403)) (node (lf 8809175004832922) (lf 8951007156935704) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 23374361) (lf 30118297676) (lf 23374361) (lf 23374361)) (node (lf 34560925375) (lf 8385581955961870) (lf 34560925375) (lf 34560925375))) (node (node (lf 8104935922943110) (lf 27431596108) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 98881) (lf 7894514719031326) (lf 98881) (lf 98881)) (node (lf 58981) (lf 17480549986368) (lf 58981) (lf 58981)) (node (lf 204071) (lf 8177090014781476) (lf 204071) (lf 204071))))) (node (node (node (node (lf 75399) (lf 220475) (lf 6697972254930982) (lf 75399)) (node (lf 31317117577) (lf 6554757911556112) (lf 31317117577) (lf 31317117577)) (node (lf 35395) (lf 15414400696350) (lf 35395) (lf 35395)) (node (lf 8530729332999330) (lf 15420575760460) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 7084555) (lf 199021) (lf 9020693538703420) (lf 7084555)) (node (lf 62742159) (lf 8949631693648912) (lf 62742159) (lf 62742159)) (node (lf 14651005453) (lf 45152300) (lf 14651005453) (lf 14651005453)) (node (lf 12815647313020972) (lf 8385581150655496) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 47003283) (lf 13770107686936) (lf 47003283) (lf 47003283)) (node (lf 8739122713) (lf 7189589516114968) (lf 8739122713) (lf 8739122713)) (node (lf 30253879953) (lf 7895478939196462) (lf 30253879953) (lf 30253879953)) (node (lf 33354359) (lf 17616915689484) (lf 33354359) (lf 33354359))) (node (node (lf 8139281) (lf 58769443) (lf 8139281) (lf 8139281)) (node (lf 8740697631) (lf 6133921711937566) (lf 8740697631) (lf 8740697631)) (node (lf 113355) (lf 7261199237939254) (lf 113355) (lf 113355)) (node (lf 67501793) (lf 9021511998414862) (lf 67501793) (lf 67501793)))) (node (node (node (lf 9710085) (lf 206149) (lf 6697972791801898) (lf 9710085)) (node (lf 31590274699) (lf 7892176377756688) (lf 31590274699) (lf 31590274699)) (node (lf 8036632797480068) (lf 11979770059816) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64346853) (lf 29973563404) (lf 64346853) (lf 64346853))) (node (node (lf 73231) (lf 203659) (lf 9023167708319806) (lf 73231)) (node (lf 50682537) (lf 7895337473710096) (lf 50682537) (lf 50682537)) (node (lf 16247379040964) (lf 8949635451745324) (lf 16247379040964) (lf 16247379040964)) (node (lf 66969323) (lf 8175711867140104) (lf 66969323) (lf 66969323))) (node (node (lf 14433815) (lf 14594742986782) (lf 14433815) (lf 14433815)) (node (lf 25952604825) (lf 7049401782529048) (lf 25952604825) (lf 25952604825)) (node (lf 29181184661) (lf 47773750) (lf 29181184661) (lf 29181184661)) (node (lf 6777925769845846072) (lf 17620136927244) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 87715) (lf 13426116558906) (lf 87715) (lf 87715)) (node (lf 17062194719) (lf 7471065300229150) (lf 17062194719) (lf 17062194719)) (node (lf 32817757) (lf 8951424037201978) (lf 32817757) (lf 32817757)) (node (lf 198925) (lf 8596416264948772) (lf 198925) (lf 198925)))) (node (node (node (lf 52236935) (lf 203089) (lf 9023439901874218) (lf 52236935)) (node (lf 14645746189) (lf 6415394811697168) (lf 14645746189) (lf 14645746189)) (node (lf 5912387943877872648) (lf 7894516061208616) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64868007) (lf 12937530972168) (lf 64868007) (lf 64868007))) (node (node (lf 27829019279) (lf 211867) (lf 27829019279) (lf 27829019279)) (node (lf 25146779283) (lf 21246262296) (lf 25146779283) (lf 25146779283)) (node (lf 107089) (lf 14591647066156) (lf 107089) (lf 107089)) (node (lf 131823) (lf 9023985094289416) (lf 131823) (lf 131823))) (node (node (lf 14863981684872) (lf 26217607212) (lf 14863981684872) (lf 14863981684872)) (node (lf 25685227179) (lf 7261744967225368) (lf 25685227179) (lf 25685227179)) (node (lf 108231) (lf 50393152) (lf 108231) (lf 108231)) (node (lf 6849983639570143292) (lf 8314800894396430) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 5299825684777029154) (lf 17480969944128) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25684696735) (lf 7893827524258846) (lf 25684696735) (lf 25684696735)) (node (lf 130783) (lf 7895481355115584) (lf 130783) (lf 130783)) (node (lf 217375) (lf 6697971986495524) (lf 217375) (lf 217375)))) (node (node (node (lf 20573393543) (lf 215393) (lf 8319479455993912) (lf 20573393543)) (node (lf 14910510607) (lf 24465402896) (lf 14910510607) (lf 14910510607)) (node (lf 104011) (lf 22581145640) (lf 104011) (lf 104011)) (node (lf 120427) (lf 6907425195051016) (lf 120427) (lf 120427))) (node (node (lf 10876100105) (lf 15419373043728) (lf 10876100105) (lf 10876100105)) (node (lf 24878343847) (lf 11565304664088) (lf 24878343847) (lf 24878343847)) (node (lf 30253883085) (lf 45676590) (lf 30253883085) (lf 30253883085)) (node (lf 16808995443) (lf 16239836547084) (lf 16808995443) (lf 16808995443))) (node (node (lf 57750676) (lf 26218133550) (lf 57750676) (lf 57750676)) (node (lf 8740173357) (lf 8951419473799192) (lf 8740173357) (lf 8740173357)) (node (lf 31765065) (lf 28508203086) (lf 31765065) (lf 31765065)) (node (lf 9024756340350174) (lf 8175437794537486) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 14103629349) (lf 15421668114516) (lf 14103629349) (lf 14103629349)) (node (lf 17071673) (lf 7472852006637598) (lf 17071673) (lf 17071673)) (node (lf 6381115388755739682) (lf 14045648296008) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 203051) (lf 8319476771639332) (lf 203051) (lf 203051)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x278c9221d42572a092b645c9cf67318072872825544cca6629a9d9a3e9c8420278c9221e4f632a092b67568e6a312917273d837644a8f5a45b8e1e29aa215093dd1a45c9cf62a092b6756824e0fc843a7688c4a39a8c9e3e98a6629a9d9a210809e324887a2278cda44c8f6240ca2813e9dd1a2a083763e9a217766809e8854fa7093843a7688c9e2a092b67568e6a31283f20db917273d8082334912644a8f563d68fe23e988fa00582518a0e282756424f45c9cf62a092b6756847e7668c620208a6a8a59da239a8c9e101824e8abcfe23d59126334424f7568406327836e73d88fa0058cd244a8f5a3e9a1ca09362ab3d98fad8a5ca82666c37631e83a52a5dcc67669c76769897225084be6668b9e2a5516b4668ff5385c36e45c9cf62a092b6756823237985ea16c90163d5916a8a5847e7668c6229a8e1639a8e667688dd276c62972a092b675685ea0db8de645c9cf608c85b24058f5640a83f210e9da239aa283872866945cca820dd809645c9da632183b189acfe6467901945cdcc634980962a092b60dd83b231e8c923239d9a25c894276b9d5a7688e6a6bc4d470f9897f00e848925cc97e2cf89712a0c37612584da13584c27699d7a7319d3634181428a0a26a766884232483ae0fc841e10c843a15f9d1a7569da23278a8273da296351887a3e2a28d351cc462108a662a19dae3ad8e6a387916e45c8f5a3d7912a4508cda351889e24988758a3c8428a3887d8a5c37208b823a75286a617a84623ff917e40785a98a3c05e2e8891225d4f8b00f889209c8b1e23d4a837688c462108d067319d7a125824601ca28e8a59d4a3e2892621d887e2c38a8223d88928a9e2120c24f8b37b8142341837205d8f7e3e28f563d98ff64518462351869a1c085da38c9aae08f8b9a0c2629776b8eb673d80720508d061259c768a58d468a8c1768a7d1468a6d0f23e26297210892621d887e2c3a2932e78a918a3c07221081420dc86a608c84623fd8f563df8fa205d82522498a6621f625f8978ff58a2cf8641ed17e41e626b731807a1369da62508c5a20f84d675e84c274da2820508d060dc84960dda28a0eb8c0a3239dae3ad8d4644f91423d58f5e3fd907a118885a1a686a629a9d4a89a9cf58a2dcc601e84da769894213584c274d81421258376107843a7469da2327a28a897cf56897628b7699cc6316883e0508d060dc9d7a3fd91121188bfe1a686a63789d4a176a28708e823e0be62830508d060dc84960dd802e018809e0259d9a73d883e316894205d8f7e3e18f563d78ff641e8462216869a1a98a6a7529dae660cdee17652b710c837611f9d9a4ad83a6617c09673d9cc6018802e00a883e0dd8c063028c4231e8c863239da27699dae2508a6a216907241e8f563d78fe24448f866179d36643c14212b8175617c48a1398526148851a76a9ce67468d0232680b20db8bfe0f28de617885d675252b710c92b30dd83a111fc3760278c920ea447b64392b613c850a74d9ce611e814e120447b3469daa3439da63488d1e33f9c7671e847a643847e746850676486ce1b59d4a2db92b2660994d4acd2b217a83b6756985e10c9d023178d420e4999f450999745f8fd1660c78e1ed99825d583522e5999d11fcd1a348847a643999611f9daa3439da633f8c164ad80c60fb83e68a09d92107842e7409da23178c9a350913e16685963d581de660914e260875635a62831af860a1e39d7a7568806660599776a9c7a73989b214399967648d6606599aa1f1975589fcc5e01f839d89ecd22056848d89dcdee1b185d989cc6c675e626f37b85da00b83b189ac23a176626720a872d898cd0e354625f3df8175896cf5e4468bfd895dce676a814e3468489894c6ba17385d200b8c0a0ec624f2e38b0a2f541e70dc80b213b83c1078c1e200e81e557bc656190865a57b567b192865e59e624b75e9db22029d59891c0ae32783c1890c21251195420d094752abcaae2aa814a0548b6d88fd18a4639065424d162424623b2ed8b1628f8bd588dc1ae87e623300f802688bc2720bf622b2ed89fe24289ad87ec2de0ca48d72eea1f9231c8d62318ad9889c6ce1778c261244ea334784893a7cea23a78c3d879e1e60cea2230bc805d23ecc9e0f148ef23e8ab223b621f2108a86322887d886c376885cc920ec4d1713981828854d133458d122db621756e818a57462130b882e6017620f2c782c9882d0fa338d1aa4324cdf3388be633762070bc815d252c90225262032ef8ada3bc8b6d87fcbba222890a27e89ad87ec88a26d61f73a68f0587cc90a25a61ef3a68df617650bb34684910b3c48212282ea3478d222db42bb0b38aba0ae46eb22a885627d907646790b91b9c6ea2da86e587acd0634f61e70a482ee0ce61e30bd832d877d34e4d28c3d876cb061938e75875e1d6876983e0d29599876c3520d89481875d7f26f7834e55461d30b7832d873d66e6af863e69e61cb73d82aa75661c70dc84fa1a88459870c23a17561bf0da8395) (ReplayFast.packedGroup 6 0x768a28617f9d1a0939dae3ab871e45c90418a1c3828a185cd387c25220d9db220a9d7a89983828c985d21738dee08e9dae73d8e6238763270189d02314825220a9d7a2089d9289983820da85e217f9d1a32783fe8c98fca4668fe23fda3520f1a34202c9d360539ce58d4c062740836a3f88ff60efa342139850674d90ba76a4cb338b86962e78b1232c8a8d094e35217f9d1a17e9d92178a2660e08062740836a09485da6609dae319a35a8c4e3120e7635b3098062740836a3f2919a3f8a35a7688c9e0ff88fa0ef80b213984ea7399d3605384918d6cfca45cd19a4538c4336d8dc63749daa7699db23298d0214185c73b58d6d094e35217f9d1a17e9d921818602178a2660189d020da802e016822e08e85c673d807e8d69dae3108e3229982523ea915a3f5847a0e74c430189d020da8c063108c720e79da23f28c9e0ff919a3f891718d6c062740807e0da8c660e78fca3f48fd6466917e4568fe23e18faa0948a6629a9d9a8d58c0631d9da232783fe45cd1720ef84ea74d63570189d020da9c7671e887e21e89262319da20ff88fa0048176731635389983820189d020da85d21738dee08b823a76b9cf6319807e0e78fd64568faa09282a61a26267125a34e8999d798d3c06274084b2731634b1489daa7398ca68d1c0b20f2634313a86a211684562fc80120f251730e08062740836a45c8492012814e1779ce617880b20f151730189d020da84e614891713bbceee76a630b0189d023198dbe372a309224c8920174e1f3788062740836a319807e0e78fd645691763878e118cfc14205d630b76a9da63ada3098cecffe8cdd17e3f4839d8c9c062740836a8c963330e08c1630983ee00f85dd8cbddaa764a1c7342a1c58cac03a01283ee30685dd8c9e3120e563233228a8638b631f0189d020daa31b0e3a3170189d028c4c076731630f0da8c660e4630b3408d3d8c1cfd245fa303411870d8bfcfca0189d0201d836a0e7a2fb3178c528bddda68bccdc676842b731d86861a5860218182b632cc8c62b68cb233e424f31c824d11ec0627408c4231984798bbc0768bac36a314839d8b9c0d20fa62e337ba1c144bd17e44b62df0dc8fe23fd83c2004845d3d6cfe63d68ffa8b64f834678f818b6e2d211762d73ad99fd8b4c14273141e73ff8f5e07962cf3429da93d4e1ca19840233d480218b2dcc67698842766897225093298b1c24a1c382a61fb86898b0dda63ad87198afc4e60db85ee0ef83ba32980b276a8552739496720f8c6229a8859256c9662568b6d8aac6a21c3517b38682528aa91798adc9268ad43af0dd8c7a0eb62bb0dd83ad8adca6629a887e76662b30328ad98a5c84221f6283766897225099ed89dc0c60f962730f783e200e8c16124626f32d9da1897cc8e0e9c3760e96257897845d894ddae452c23a6604f6b3da9149885d19a3f8585f45a84614adc3760278c920eb51730f080b2739513324981753d7cf5e3fa505789c9d35351cd0611643db30f805e0f68d45405dcc67698842766897225092d9351cc3e0178e560a886312a0c04a11b85d911eddae093cdee3894063018841e09343b3107837614683a20ea8c023018d450e8c02600a83e63058489095c51a121424f2a0847e76683760e9985e0e8406345c9cf62a092b67568376746836e0939dae323806276485ee0959d7a0e983b20fc843a00a802e7689cc6327847a31283be3f98f5a3fe901a3eb9d36405a276752501708c85a93ebc1421198f573428d0676a8cdb36b9da5312c4ea3129d3511ec69a6609d4a1ac9d3615b8481095c062764824e76b8c8e2a08376095869a1a7a26e75242570dd8a827468062764825674d8c4a4ad9d5a1fc85ee0939dae0db9cc63eb847a149852276a9ce632980b20f28fe23fa8f563d79042415870e1e284be3b58cd93ebca820939dae3238f670dd802a0ec447b0dd8c8e1228d0e11e4c4b1398506140a255095ca824ad9d5a0189d921fc9d1a0db84ea1a89cc605084a61c3845645a9041018c24e76b8a820189da60959d7a3129d3612a8f660279cc63e8dd9a25c894264b4f670939dae3238a82385c3760ec4c4b0939dae018825675e8c8e7468a820dd851e11ec3b2769837600a809e1229cc67668972346894212f847a76a42577698c8e2a083760ec802a0279cc67668972250992e12b9d3614786be12040630939dae3239d1a0db917273d8a824ad9d5a0dd825675e881e0ec872e018869a1ae9d4a08c85ea16a90163d58fa22a5e1ca0924257095824e76b8c8e2a0837671d9c7a2a59d36343851e121848a1b586da0568b6e2e88d512a5c4a6731425745c8a824ada1ca0ae9609093dd1a45c9cf62a092b67568dfa3859d4a09385e217b9d923129d7a0959da210e847e7668a6a3718a953d8d16a3df42572a08e1675285e24ad9d5a17b9d923129d7a0958e1f3ad8eae336dda63729db1312c37689442572a092b67568e6a312917273d84063278f62336889e44c8e1e45e8f663eb825545bc842)) (q (ReplayFast.packedGroup 6 0x76c424f0189d020da8c5e01d80a2756839e3f4917e411869a1b39d921fc870d028dc7a09385ca18085fa17f85be7649d1a11e80a219da1e20948476158858a18184ea1409d3673986de11b81d600987f9181c0a211d858a15882524159c7a17285fa0938602878883676c86761fb847a75e85fe7469d9216f85e21a6860674d86de132846e7698eb21c590421fe919a009904e07587860c69ce51fec2721e2cb9e0c146077648062740836a1fe45c3466a2fe73144774159c7a17285fa0938602028a1e220d9db219d87ee11e9d7a17f9d1a76485e21a68382312847674d85c22168ffa46790521e1878a0c68ed6739853e76a45c3581973e0d199162e58bdd11dc38217285fe74685fa7648c4a4159c7a0938602028a1e220d9db218186e23c085c20c69ce614882b66468d1a11d45c35cf976e14984773b59da90adc14e8d6425341580a21fb847a75e824e1a68062740836a73d807e1c3904645f8fd289f839e3879da5028c47a17285fe74685fa764824e16f85c2181860217883820ad871a21f9d360189d7a1a69d020da84763f28fd2466917e3f890460289dae0948c4a64085268d24253132a2c1028c062740836a71d9c7a0949da20ff8c9e0ef83c631280a6132846e8b2805e0288c8a38944770189d0273d807e0da9c7671e847521fc0627409cf601f9d7a0da9c7671e849a29f919a3f284770e7a3623199da20949dad0adc47a75e85ca17f9d1a17e9d921788062740836a11d82b612584ca74d87fb7318a7e466a2fd0adc47611e9d7a09380627409c7671e87fa766887e74d849a71e9c76093847a11d87fa766887e74d85ca17f9d1a17e9d9275e85e20189d020da8a7e4668fca8c5a36276884460ad487f32086de1b88d0e2568d511fec47a75e85ca17f9d1a17e9d921788062740836a31a80861fe9d36126887e3f2919a29fcfe23fda34121fc0628d79d01216c062740849a0daa1c61159daa051853e73947fb0e085ca17f9d1a17e847611e824e1c69d92312990275e85261fe447711e9d7a17285fe74685fa764824e16f860618085e20e08062740836a76984b68d48fca3f4919a45f8fe23fd8f868d09cc674d885a3e88c4a0189d02731807675e9da612d85e2210809a21fa35609c8476053867a08a85a121fdd7a0189d0276984b62a1a37a76b485b0189d020e0824e172860217e85be17f9d1a11e9da68d48fca4668fe273180760da85e275e84b63fd9d928d09d363f690f241f8c5e1819c7671e846e4058502739887e299885a76688420268a7e8ac805d21fc062740836a17285e211e9d7a12da3523f2919a3fd85fe74685fa7648fe28d09d36093846e0e085be7318fd245f8f86450914e31089262509d9a210809a21f88720178c763e24c430189d0201d836a05d80128a083c60ff8c4276862830189d023178bf235050170189d020da85ca178847a75e9da612da3523f2919a3fd85fe74685fa7648fe28d09d36093846a11b838218085be73180763f690f241f8fd245f8f8618190168b5a3568a063772fc83c98d5c062740836a026805e029a3560f28c763279da18b5c06274080767698c5e75e8a662169d9a2a1a2d676b635311e9d7a0189d0212d8c5e617c36a8c4485b20f894221651738938e291b1c31a1e1447b17285fe17e824e1a6847a1b19d364159172731425331c825145cc0627409d9274684ea01d9171415c24e1c6e36e73145cb0938062740985e76985ca12d84a241545cb6179da60189d02172a37676b8c66093869a0da9cc601d871a75e86c620a9d3634181428d484611c6c0627409cc601d985e76985ca8dd9dae319824e1a6836a3ad87198deceb664f636b45a8fc9617c24e8da82ea61763770e08dee175636b172a3370e08df6175585f09383820189d0271d9c7a61789262569d9a7318c6a021a36a8dba3358dcd0f241f636f0189d0212784b241563370189d020da81768cd8f858dac136050813a74d9ce61328d0e8d6c522122585f093869a8d684ca74d9cc605080627408076125836a3718dae7689daa8d88d0a6178fc98d9e2163f247fb76a9d920189d0271e8dc6372857615b9da276ca1f60ff87fa3b598c98d8c0628ba9d018d7c36a0e7471b0e78fd245f90461c6635b17283821758c0a3098d51172c24e0189d02172a34e75e86c68b1dd368a1c49e7314e1f0189d02314a2f1172c23a73d824e172822e1a68e1e75ea35a769a2c68a19dad8b1c062740807e0da8c660e78fd23f5917e45690463eaa2c58d6c23a73d822e0e0a35a0a9868a1a38822109856a15f9d927468c4a640635b0189d020daa27e3f5915a3ea807e0924e1f0189d0208e9cf601f824e00f869a0e0847a1b186ba74d9d9238791718d4cffe45f8fd20e583f21a163270ff9d198a1cc7e38951730189d020da839e3f2919a3fd8d4611684567698d0a05184de76a9ce614f9901387c4e613a9d1a10983dd32ccd06050a2fe45a845d094c44632c424f89982521fb882220a88367649d7a76c8e1e) (ReplayFast.packedGroup 6 0x1379da63418c5e08f84960289d5a0da9c7671e857e1ae881e1709d1a0fd83963f28fd2466917e3fd8f8611784e6174824a766861b2508175092d13209245c30e0861632d842e14a83e115fc0161319d360289d5a0e09d921e1871274684f6170424f00584c674d823e0289d5a0e08ab62b58df20b1823a176a1c21ae86221e19d19005c4960189d020da9d7a0939d361329da67318c5e01d839e3f4917e450857e76a8d020059dae3ad8d3d174c28618687d9092cc7621088c621b88762c4809a0b1401737b8062740836a12580a27569d7a0939d361329da63179cc601d839e3f5915a3ea823e0a9838209285d21fc9d921b38015092cdee0189d020da84960939d361329da63179cc601d839e3f5915a3ea823e0a983821a680171b49cf6005824a08b85dd1b4c38245245d30939d360189d020da849675e84ca7698c5e73180768c1839d170c582739457f0939d361259d7a1329da673185c20189d020da80a27568c5e01d839e3f4917e411880a3ac871d158cd0a172424f1259d7a0289d5a0189d020939d1a0fda31e3f3919e40b823e0a9856213c9daa15f85c336f9db115fc80a19b8e6e1c545631259d5a0189d020fda31e3f2919a3fd836a3d5a2d9093c0a275680627409d7a12583820da858609384127688cb616085627399d9205184f6170424f08f82a6125a31e3f28fce466919e3fd902e093857e14a85328cb457f0e08062740836a2a583e200f80c63068cba1779ce676a869a0518d0a13f846511ecd0a13f83d7051845d093c0a275685e218586621fc9d9108fc4960e0824e74d86d27468a86031852e08f9d7a2a5857e11e83d60fb423f08f824e74da2d22a0447b08f86d27468a8614b824e74d80a27568616764871275e87f2679423f0e086d27468a86031852e11e824e74d84960289d5a08f9d7a8c78fd245f90460f583ee1859d921fca2a90f5c0c62a5847a028a31e3f5915a3ea8fca4668ff630683d632e9daa34285d20e08062740836a177869a8b484612a5c47a8c78fca4668ff60e083e60f78cba185a32d160c52e32d842e89d447b0289d5a0e0806274083f2104a26e0f9423f0939d3673181420189d0201d84de7698d0631786d27468a8614b80c612580a275683820da83963f28fce466919e3fd902e118869a2a59d921d784fa1ce9daa32e83ee89d861e160842e768823e660847a76b423f71e804a08f832e0754a970939d361379da634184960189d020da9cc60508ff6118869a45386d27468a8614b80c60e0861620783de0fb87de1608c1a3258cba3b485de76a804a35a89820774a871b49d1a0939d367398a8613d84fe7649daa32e85861584a870939d3605184960189d020da8a868c78fca4668ff63d5845d2a1c0a275680627408a8275e86d2746824e74d84960da83f21049da232d856276485c31a884561708ff52a0c24e74d84960189d020da84de7699cc63178d0601da33a11746d30939d3612580a2756806274083f61e186d2739887f02c84ee0da887e0f08be62fc83928da85fd21fc36a3f88fe6466919e3f28ffa0e48bea17f47870189d020fd84960da9d9213a85ee1c49d7a29f919a3f2a3191c4c4960189d020da84de7698cb273146d30289d5a0189d020fd84961b4824e74d871276a8dbe1e184de7698c5e0da9cc601d83963f3919e40b86ba76c80a2756806274083f620486051e1ddb212580a27568062740a24a180871736d9da11c4c0a2756806274083f6125836a34284f23298f5a0ef46d314d858e1b4871236f9da91c4c0a2756806274083f60939d36125836a34284f2172919a3f2871258e880675e83921378c5e76947130289d5a18f99e51b4ddb216385e20289d5a0189d020fd84960e088121b4a1ca1b7869a1ae9d7a1c4a2e276b47138c38eae3f5871245690491b7c23a0e085cd1b4dd5a204806274083f616195f1199c6d20c887d9181c0a275683821998662399a25287246030da8c5239b83921998fce467902d17fc14613b845d172c4f217245d308b823a16f45cb329a2dd16fc0627409cf601f8a95158c38214a86160f8447b39a8665094cb8e2a4424f12580a275683820189d020da84c61329d7a7699cc631780760e78fca4668fe2093846e0949cf611e8016174447b0189d020da8c5e01d839e3f5915a45d8fd245f8f860e08c0a3098c323788dee1249dae00a81363ad8e1a8ad8175005c3822a085e273184c675e80a27568062740836a12584ca7698c5e01d839e3f2919a3f8846e3f5915a3ea8fce467902e0e0849242e8cfe76a847a3ac9db20059d921fc8562104858b3749da1158c0a23d49d59005c5e273d806274080760289d5a0da861674683f632983c60058a9511ec062740836a31780760e78fd245f914234f44770e08616177a226306803a0fb446f0189d02146851e7469d920fda2bd094c23a12584c675e84ca7699cc60938062740836a31780760289d5a0e78fd645691763f4917e450838217699823789dae3ad8e12399a30a))) (q (q (ReplayFast.packedGroup 6 0x40780027528062740836a2fb8c5e769838a73d823216d869a1a9822e75e438b0189d023199dae31a9d9a093838a2fa84e60da809a88789267318142895424f093852a746424f0189d021479d360e39da6128824d0e3c38e75e851e74d84e60189d020da822e1a6853614e9ce676a81463428ca607984650e3c51e74d8062740849a093c51e74d8062740a31e21f8fca739919a157856276a422f137844d028c4d21cb401731f8d51000c0627409cc601d824e000836a005869a1b3a36e74d838e0508fca4668ff63d58461005c24e028857e75ea34e8c78fca3f3919a4678fe240b801674d85c276ca24a08b85e2181422f093838215f9d7a8d3a31e3f2919a3f8801674d85c276c8fd64568faa0289d5a0ee8e6676b8dee1b485de08b85bd0eec57e75ea34e093a31e3f2919a3f3919e3f8801674d85c276c902e02886de1154017093800200583820189d020da851e1208486012814e3098d1a17784767399daa1789d1a14280b20ee45c30008826093857e75ea34e8c78fd245f91423f2919a3fd8062740836a0f5a30a36f9dae76a86d234285ca11e9d1a739861619982f915fc002207861911bc51e3438485115dd5a872881219b444f207872d0f5c53a8b383d510bc3828ca43d70189d020da84e614d845e0519ce5093c0020289d5a0189d020fd841274685c27684003000871a0934257139851a2169d35093c002095824e1fb869a76480160289d5a0e080627409c7a1c882ea75e870e411917e3f4a31e0fd84127469da21878582739833a0c69741095c24e00082560fc87ee1a6a31e3f4872245fa30275e4257093801661480a275683820189d020fd84127469da232d85760f8424f76480160289d5a1ff992508fccba346897e0fb400376480160289d5a0e0806271e823e0fc8002113824e75e87f28d3a31e3f2919a3f8859665a92ae1a89d3611b8256120990a8cc803a00a814e1da861e879974d093c3d608f9d920009da2028801675683f20189d02093992276c880218099261d7856a64043d70189d020e0801608f80a27648002113857e769a2c63438255000c3f200580a275683820189d0210b9d1a17b8c4a00083d675e845676c88021814457005824d0f5c3820058c4a0289d5a17b8062740836a8d3a31e3f2919a3f88a7e0ef9d36329a2be76a8d1a121423f764823e0289d5a0189d021049da21748dc6769423f0189d0208f9d368a183d508fc0160289d5a0e0806274083d608f846e1218d0e73184ba769423f0e0801689e823e02880627408fe6467911657aa1ca08e86d21769dae3098de237d8df231984864a78062740836a71e851a14885267469daa26c8ca66228f0e2ff8d5a62643d7005985108fdd9208f9d7a8d385ce1159d3619a80160289d5a0e0806274083f61049d1a7688cb60f544570e0a34e0289d5a1fc80160189d020da86a261583f61049d1a768858273984f605184563fe919e414862217886c5188d856651864a65e45cf188838208f9d7a8d380a27569d921fc82a600583f215aa31e3f28fce466919e3f88ff640b866217385e217b9d3674686a2871990676a84f632e9ce603183ed188c23e75ea34e0289d5a76487f2005996a1a89d3618883f219ae31e3f28fce466919e3f8902e17346230289d5a1fc80160e0a34e65a86a274d8062740985a18883f61219d1a30583d5188c7f20189d02616996a0fd86a2746851a74d423f0289d5a0189d0208f9da618884128bc46230289d5a005824e76c861a0ae86d276b8e661659895186c0161cb424f20c872d000c36a40a9032466915a3f88fd60ef83ba2f980020e6423f7648062740836a317823e76885d209390324568fd615f8391174c0627408c5e00580a275683820da83f20fd9d1a32d8582739857e0f59d36341814613d845e3ff917e3f4a3110f5c51a120803a0f9424f08f9da215f80627408c5e0a99d920289d5a0e0836a0e48fca4668fe23fd85ce74d8d0609385e217b9d1a32d842e16083e273984e60f545cf0a99d9200580a2756838271e846e120848600e802a01280520538c2634685de7399daa178828e143866287999061cf973d15fc0620929d01093c7fe198423f0189d0208f824b12e9cc508fc0a27568062740841231782a60da83923f3919e40b82ba0289d5a0189d02104838208e86d21739dae1788e6a19a40170289d5a0189d020da849608f82a600584c61379d367699cc63178d0601d81420929da210483963f28fce466919e3fd902e11784620939d921d7873a198424f00584c674d9cc605084960189d020da84de7698d0601d8c5e0289d5a0929da210483963f2919a3fd84621a6845e1398fd245f914208f881e0939d9a87a85d20189d0201d8c5e0da80a275684120e58fce467912a40b82a615f9dae37b8c8a1b48e3229e82c515fc06274084123178e6a3aa866a3349db21788c9a3bb87dd093c0627408076317836a0289d5a10483963f4917e3e18619092c24e00584c674d9cc605080627408076) (ReplayFast.packedGroup 6 0x3b74e973a38bae1d98e463b7445b1169039202cbb62024e6b1928e4239e40132f087d20044e33356908529cca4e29c4bdb2ed8bd9006cbbe0064e1f1069d11386c2ba384c2be0a386851a9c88a1a94df344290d537bcbb62c68bd9378ddb674383fe7494d5b46f90a5351c0e203a961533fd4c603b9431172c37e17245f71de85f5336c7c62ef839532ccbc20e54cab2f0a1e117dc3b617d48d728388d5325d1ca319d1624044c4b39d862b18a91a5310cbe639d462b46a9185189c6262b58629306cf4220e4bfb099828e2c482c12fdca4e3828a75134cbc2134401b1ee80192fbc1128834beb2ed8f4a2024be733891852f4e2120bf4acb04180fe0174a9738f839d2a4d1aa40e4a8b293885229b4a873a185b516ecb9e16e4a83170918129fd1be4368aa529ece4a3938c3d297cbbe1a787ae2b58f0125fca568a448fb2ed8a3a2c58bd1231d06e41a487f472885b45890b1202ca462f748032f087c687847870b786051cfca5e2db471f88483051c6c1c2017471728789b51c4cb9228b8bd11b1cbc21b146df02d81251b4caca2b586c71e4a1e1094ca5609446bb2e48a322f546b346e91be41788151a9cd9626a46a32ef87ae3c08b6a0cb469f2ef87ae874466f3a58e9230f466b2ef8e9a1f18f0d199ca562a446632e88a06242896d188ca562a2461f442910504ccbbe1f58d9a3c2412f04b802604c461b3a287023b046072f0879e0a7832d180c2de0c145ef0a6a235179c2f20698329174d06e40945cf11690c9172cd0e12245c743d85c346f91b916fcbae391874e3b745bb099830116dcbae391877e3b745b3391874e0e745af098825a01745ab22288f5162d1aa469457f4338ec246391ad158d0ca157d1aa422453f46390cd134c7b60a7a1e10e7cbae3a18f1e0e78ede11dd1a6116d1aa47044570a182c1113ccaa3bf43d74428fc10efd10644291910eec28e394862d0e7cf1e0e6ce863b043970a1a1e10e3cbb689342570bc832d092c0860e5422f2c38b9e2a340a303e8fe24668f6d007ccc232f8ad9006ce9a004ce523c0400f0de8cc28b9400b30b8c1602e83e5000c22e76484e60009d4a0189d020da800e76b8c6637980121a686b274d852214685267399d1a76a80b217c8ca60f28fe23f9919a4678fca40685b2002839e0e683f68999d59004c002752800e76b8de60189d0231984e60da801a74d8012746853214b825676a9ce605184663ff917e3f4901e44685b6002801e0e78bfe1288c9a8bd40130069d360009d4a0039dae3798062740822e76484e60da85f216b90224568fee40080a2739853e76a8d0a3298011028c14602ca376119401b0009d4a0039dae3798062740822e76484e60da852214685267399d1a76a85f202c8ca616ba26a0f2400f0189d02006a2fa003401b2fc801a76a824a336401b0009d4a08b9d923428d0274d9da6006869a1a79d7a15d80a1006c4e60189d020da82567468bf20009d4a08b9d9217c8d0a74d852273980b20f28fe6467901a3f8919a3df8d027698c7e8c584ca2fe8cfe16e801a3549cc6249838b07c8169095c51a14ca2ce74d400f08b9d920009d4a003825617885f21799d1a756842615d8685095c25676a85327468c9e1c542572fd822e76484e60009d4a0189d020da8ca6746851a14b9d3673986b205184663ff917e40785ad003c22e76484e60009d4a0189d020da838a769824a76a800e448905a3fc900a0959d36148851a7399d1a02c85f20f2424b08b9d9213980027528062740836a149853214f9d367469ce609585f202c8ffe3d783c9003c38a769822e76484e60009d4a0189d020da800e4678fce3fe901a0959d36148851a7399d1a02c85f20f28fea45f91561719db2092869a1a79d7a20c84c61cb424b0189d020928002752822e764851a74685f20189d020da85aa002839d095c36a1ac84a2351400f08b9d9213991520ee800e162407f3068e25003d1521398062740836a71e8d6e3b4838e75e8256003808601f8bfe7669cf6378a3210e3c8323d3838e30291710e3e24e38d438b08b9d9213980027528062740836a3719da20e29d361ac838e746853214b9daa73981461198ffa467915208b9d921398dca0eecd6e3b59db10e3c22e76480027528dc6768838a74d86b21398062740836a17c83fe0ef8fe64678ffa3eb9cc50e2c22e76484e60009d4a0189d020da852214685267399d1a76a80b217c83fe37288fa76c8fea3b5917e4558d6d095c22e76480027528062740836a095849a74d85221469ce674680b217c83fe23ea3660e642570009d4a0189d0208b9d921a784e60da839e3f2919a3f88ff6116825674d9d1a14885f28d19ce5093cc2638940130f28012119422f1398062740836a09383f21479d360e2849a75e852a14d853a2079d1a7399daa0fd80b20518d0a3299d5a08b84663ff917e3fa838e0f2422f0189d021479d360e284a2769849a75e869a08b438b0e2917e3ff83d50e3c5e21a1438b0e28fd2018985e740438b)) (q (ReplayFast.packedGroup 6 0xc1446b11a86f18bdcba20c145d317491d18bccaea8b9ce0a2e19d258b8ce426a062df28b8bdd8b6c33e5ec502f2da902d8b5d0ca2a08e958b4d1861628ec21be8301219c88a28388f508bc86609b822d8a4e29223962cf3668f098b2cd9a3c14eaf3ab90f58b1c64e5d162c33828e758afc02a04862b707489b98acce8e1db8bad8aacd9e8a9ca0226c6293024a2958a3c84a2db62873c699d58a0c79689fcd9a429627b29b884e25b627736589a989ccab226a626f3658f0989ac6fa3b06267214a129895c66e3bf625338f8e75439d0e68dc8855871c02a871624f3a686ed892cba22db62474208fdd88fcf12887623b2c6a21d88dcc8221d62270bc81c60ca621f2e58bd9466c186438495329b919a254494b2e0894a4668a6d2f9cbe639c621b3a290d946dce462a991c540fd03e46d620b3a68f0d87ec88a26a61f70a282bd87ccb3225361ef04482b9879ca3625d61e32d98975876c882445518f2dd8ae2276885246361d321e8c8225d61cb07081ca0174e6b3328e69462cba246261c72e8a2a5870ca0287c410f04382b976bc28617985ee16b5dab3919171769cc928a55d9b0a190b10b2cad60b251032169101764c2860b25d5b2b389b9752c7d20cb5d3721691ca3b95d273108a75746c2aa39d5d0f3f88eb9615d8564725d03263887e3b65cf707390b1731cb960c15c7b2b5832d71dc29e42c598302682fd65ac092048591b02d8121645c7c6642ce9a3c0588b0248971617cb323b6585b2458d8226a585721689955d3ce8638f8ed916dc5b62a090c959ec08a04848c323085631588a6d344ce8e38f8f222eb49a734489a624852af244896d438c8822644d5f3578cd243891294a7c09221c51bf2e5a23946ece863ae51ab8828a6d469c87e263519f251919b42790d1464c99a21f8ee1463ca7233890fa2e9518b0b782fd45fc292017517738f91733a18bad459caba42c5163322887538dcbe629b4e2b24289a9302ce363028e29457cb962f5515b2dd8f2e3828ba68828a75454c2de453cb9e0bf514b29f90c51abc6ae436513b3a38bad44cce523c051233cb911f38290c9446c09e8865117240898d444cd2625d510b02280922a35107026a28d1bac83e1ba4f8b2df8f890b3c37e0b34fc32c78fc117dce4617d46a728386a51c5cbba1c5424b31a824941bc37e89c446f0df846d17fc36e17f423f0df823d3b7c65659e4bcf102a2450e8c37e0e843c30db83c10f2c36e0f2445f0dc845d118c37211844670dc8465215c83e21543930da8391264cbaa2644a772938a7529bca4e29b4ba72e98bcd2ebcbae3b7431f2ec831d3b8cbae3b84edb2eb8ed93bacbae3ba499f2ea899d266cbaa266498f2ea898d265cbaa265503f41b903d437d10a4374f7745f8f75438d19e438507746790753f3d19e3f3509f458909d2a9d18e2a950f3463918937ad1aa37a4fb346a8fb1426d1aa42650db46f90d940dd1be40d500f46f900d416d05a45750ef4169139430d05a430508341690810b6d0f20b64f9743c8f953ded0f23de4bff4668bfd008d19a00850eb466914d3e4d19a3e44deb4598de92ffd1122ff50e74478bfd438d1162ff4b3b43a8b39437d0ee2ce50db4388b393ecd0e62ce4aa74378aa50b6cfb20b643c7327836e0f150d71b38486309848201285d9433c2de0a1832d3b9cbae3b950cb390a1d9113cbbe11346bb2ed86b93bbcb1e3bb42572f0825508bca5608b4967020896511ec37211e42b70df82b542ec37a89d45ef2f085ed42ccbc287e4ea30df8ea1429cbbe87d50a30e0a1ed423c37e42e486f210886d21ec84221e424329882410eac3760ea43eb0de83e90fbc37a0fb44830df84812f7cbb62f74bd72ed8bd50f9c37a0f943e30de83e10f7c37a0f74a8f2958a8d248c84a2484873210887121dc84221d49af2ee89ad2f8cbb62f844930df8491121c37e121448f0df848d122c37e12249b32ee89b126acbba26a49b72ee89b526ecbba26e4f0f2ef8f0d3bfcbbe3bf4f072ef8f05422c06274045db0e085d9177c38217745d70e085d5421c38287043372f083350cacbc20ca432f2f0832d3c0cbbe3c04f0b2ef8f09288cb1628845830de858141fc37e89e43b313083b141acb9620250572e588f9414cb962ed8b1628e8bd5413c09225b504b09182fd0cecbc20ce503b1cc90332f0a1d140bcb420c0488f2238ad940acba20bf502700f8271408ce3222e501f2428975406c1b60bd87be0cccbc20cc50172a08e75400cbbe40050132df8e8638f8f89400c29e1f4a1d1113ce4e1134ffb2e7826e0bf4ff72a48fb5179cbc21794a232ed8a213fbd1b23fad10a4284fe337c91b11c4cbb61c4455f220894a22e855e4264fd70eda0593f4c1a606b805d288cb922888bd53f0ca4204482be2b488f53e2caf63cb8f893ebc64a3908e753eac62a3b04fa32e489fe25a43972ed83953e2cc4a3b04f6f4618e713d6e23e2054f5723188153d4d18e4234eef0a181120af4eb739e91823abd1be2eb91ba) (ReplayFast.packedGroup 6 0x3898621959cea62db65632b98afe50047b338287b1957c8422128979956ce3e901655710d83a981ae06a47f833e492606b0d1834e4755db776da06a0fea001954cb763ab654f290a545922c8422118b1e23c608b922a089952c3867e584b677f53e31b58b6d4f2d3e227189da4f253e34f889ce4f15d1f2c49d1d951c84221181122c788e9950ca1e94f62678998f3a3ca9425899d3b23c893bd79ac9c28995e6379a8e62798653f212884689d653b0d1924d743c34e47c491b4fd93de214940d06ac1aa24689ad3b3cae22e947b32e19d0e29d43cf0f387b218c45bf3c785bd3afcebe2c98ecd94bd5266b1834a5ee5913062946952dd4b6644818253354b7065818652d515b2bd915992cc14e346a4b1725c34e50c5c8b0d69469721c77e1dc9945364c34e5104d873648d8630f5c8363098ba38298c54bed2fa4bf8c3d71fd9ae35999d52f3dbee3599bc12d4c482121802a94b4b4f7229c8271f84b6721436f0db8bcd1bdcc1612246ef2d48b4e2ef8bc21bb86f61829c9594de41233465330df848e30a805d94bcc060ea652b18287e5949ccb60f85c8f31e9c8d725c5421f95c8f10f808e0ea5c8b72284ba12c9c953dec0fa3de8fd9722dc8a12f9c8d8d7e4f28d765235fa88525f7651f341845d946ccba0f8651703183dd684da1206194e5944cd02350650f3cd8f1e694650b3c59a49941da1a3c69a25940c08a04964ff02e83e593ec0ba0f764f732d83e55cacf1663c46af06281825ca46ab1aa86ad93ce39a05964db02ba4d993bccba0f964eb13d81461175c6f3ce8f3271b64e722c8cd5701c9e227289de70164e33268cd5937c0b2142a4db32983c1634d8da63489c6633508f053908d935c3c233590ee3fc64d332e90b9933c14e1518489932c07a215a28a05a64c701aa1bd930cd0e13282b592fcc5e92d999e35064bb3268c52905a4b701da1bd92cc55212264af1e9a3d592acb1a1ae64a73598ee1363c8822738991225cd8e22589a945dcf1645d49532b98951928caf22738ba5927caf280ccb7e2e95faf47291ce216861e2638a9a2e9426b2c4810609a82bd237c26645348770248c7623788757dcc4ce91b5d1f0998a8d741dd1e7eb9f721009d05747e0320fd840e747603375783fa80c648b9229fc21279e49922c4a61269df5822e08278784b27e45f977e5a08a78684a277c608b12ba4897e5de527f2849e8225dff77f84a612c9f9577fde261269dfd0e4c3fe0e4649b82d849a80264970ed9851924c0420118a79923de5e127a091922c4ba7e26487165868d920c7621d7977191fc52691d647b67d84526a66477346848591cc4364ac646f32183a591acb8e2c28bd932bccae39664675ec8f2e5ed64636cb8f1a6cc645f7968e62793645b3c18f0a393866d219ccf621964578e894e144ece3e44e64532de8ba5913d7b23909791912c0960278a8d911cb9e18864430d1966d90fcb9e8eb4fbf0e0837e1b9930d3eecfbe2168fba2ec81862208aa62cb899190ec2ea0c1471b0cd8b662b489b90bbc2ee45490320b7833209b829a1c664372d08b461bc64332908cf623d4a833c58e8639d8a823b6642f2b4829a26b891a01751a71de91a50c3cb9e09b830d469cd6622089024698ee93f4c2ee3f4478b88487893f4cfd2888c2ee0cd83320a6a22190aca7a3c242fb0be8b460c364273a28ec1908cd3664d61f33ae816287c641f0d694fd906ce9a1e58f423c06417335a41343b8fdd903c2de902cba20c064073a38ead900c33e54663ff0bd83318fecaba2b488f106cc89a06c89ad8fdd7a227197a538bcc2638b6393045a3910bbc2ee0a4832d891e24621563f30a486c58fbce7618a8ecd8fac2de0c063e733580fa8f8cf7a44d46d33a686d23c063df24089958f6cb623c1517f0a6917d8f5c1b60cc63bf2e4a3bd8f4caea2bf96c18f2cf468f263cf1e981b60cd63cb8f18bda1a8cab62ae86a18f1cb462d087ae71ea3c31eb8f018b7cb928b74a3f2c58a3e2f863bf28c8bdd8eec1d20cc63b72e58be98eccb960bf63af0ba87220c049532e0885225463ab599833e54563a7390a2f18e8c75e114a099297ca5e2d086018e7c35a548639b6658f858e5cd363b1639333d8a4223b638f3829b11409c026409638b3238e158e1d70a611833e568638300a804a09c56f32bd96f18dfc09a8a5637b3b98a8239e63773b985c71718ba55bccaea2c196f18dbcb7629d636754397a28d8c33e597635b3238e2d8d5d7660d196298d4c34e0d194398d3d5260d696758d2d51e0d6966d8d1ce463abceae2e9634354697ae0cf96698c5ce3e39095315c0d7028c5630b59ba30a5ec633b59ca30e5ed632f2148a718c0cfe20e65597565a3025be5c372e18b8a70d632b3a190162eb63230d197b58c7c61e2e943bf39d83be2e9631b38f8e426d757038c695de0d397018c6c35a0cf983d8c5d45a52083465664ea31bb8ea21b9631300a84898c3c33e548630b0cf951d8c1ca162f763030cf98358bfc2ea8bec722)))) (q (q (q (ReplayFast.packedGroup 6 0x2f466633078c32396a1ed959cc3230a884a959665b3d2a239908ce0a6c761833329ad5306c64a69d4bd36c9a1822f48c0a99ca65a34a8b8a8e3a6920918c1a18d867669d9b123909d272ba9d25306e38e8448c1a1659a761929891860db262f48c0a99ca65a34aa38e9a482469088676860873299864232e2883a1cc858e6caa42250f6183860857699e667399c9b259a5c1627a4667b99e9b5e1dd9a5124bcbb20b58e8a24b66732f4a65a99c669399682f99a1c0b607566733d0858e0be82466ca9b1264d8e8699c66632e29b2a6c491762baa661996c8322f48c0a6c9a38e1c8881e86085769964bd334aa61234a882a7478b1225f8c8a2e7a56e09982ba0b080920a28bd1389c22e96f8bd32e78e2630d8bd199dd5f603a945134acd2a9a1a675769c09e769668f21c809a0be66878eda68569fc64e69f668b025a2b9410c09641040cf0f783e2033801d9a1c3128ce66830cf94d999fc15a124667b1e0877e681667734a9b2599bcb6a0c162ff2e5a2fd3facaea2fd4d2b34a83123288b963d2a66e99e8bea8c1a6763fa83128e090260769f520c68822860667b99ba6760c48ca22e58f4a4148bea8c1a3824098fea7a6967a076a1127d49dbe07c82ae50e667799b8c0999ccd361ec424f301824d99bc312328a66b3d2a46995cc0b6047543f3a1943d8ead6fe21496d17d8cf461e891310a5c62618c82961765cab90da3ad5b8ce523c2543f95c917534ac2fa0c48ca23d2a46a4148b962faa3068eb8bde26f8fea1ca882a34a4feb382a3a934acc0a7528b8a72a9f6284482aa34a91a246c8fea37c96e2240a21a584894e50f621b2eca2195b8d6e22a296bd703caea2bf9c0d98cc28e69d4ca3328a6325eb664b24089c6359a5f37eb8ee5900c59e51b62833438485411c9c691450433218e1534bcf428a0492b2bd8b7a24a4ca39928ca12cee5f239d492b293915a2fd87b224a853e2ce4d2b594a6225824ca390096691c3ce8638f8b8a09d8b062ec8a4e3828bf68bc87b24318ce214f865e34b8d3634a85c229f918646b91763b68ca239c839a1e0870e411904244b90ea335888235c6667323a2b9998c5ce2fd6403167a401997e65e1dc8782683665f6e1876a694665b6a6876a67d66572e78b6d994ce0a254664f114a06d98ce63256f664b167a351991c9da2789445990c796429663f27689e2542663b114a09198cc59e98c66370aa857d98cc35a51b662f594966659d82d63a2877224b91c245d503f9888706114903d98ac76e3ab66233a2a62140fd03e1ad5d1b3829d1a2fd66271dc9139306c7a230666231c1a39546ece0a34d91b9253cd36058894d971ca0e971661f76b8eed986c1ba42c66173a18ead972c0ba049492f1628ce22e28aea3828a6e24ba5c946ac9da21491aa2e961f334d8ebd24bc92e3ae509b162909a2e28d3687c661309982f9983c2460be660b4318e3e170a2b1981cb1225f660311486b50f3cab62ae83cd97fc2667f8910a0af65fb0ba87260c145ab009802a075426f2c58a0a16a425f097826e01765f71c086fe64f65f318a8eb997bca163678bd62ac89b597ac33e5f765e76b08e0a6ad446b0ba872611a65e30b9830587bc8462968ad938dcaea38d617f49a83524d05fe37478b12458897d0a0cc063058cf9090c2820904e132c78112384a1ed765dd9685f84167f865df23d88ea31da295976db12975c36254565d32c782be0b0811a1a165cf973834a0d897ad973d51a0d4946d972ca4e2e08fb122dcafe2e28852382856315888b5971cd9e87e65c3170a47139fcee621fa3dd38dce3639f621b0b5a21909add1e25f826a45847b32ba87b14a2d28a4a3805d96fc28a04082bd25fc26625f65b31d0870296c65bb1ef8ca938bcc0638b50173828aea38f875a96c9176201901596dce5239285d596cce3e2e08e0a0e765af2e2885231065ab578834a51765a70cd83322ae8b462f565a32e28e0a214861a967cfe229b659b2ac8bd5965c29e1f29031964d4320d295b5963ca1a2f58ab22ae89ae961cb660ca632f2e0a32d92fe4be0d2835251564bf576836250b61e712ea4bd2a0ce3e2a049a72cf89a50e4cc520e446d31f186d137acba28794a532948de991ccf269614ecf2dd8ecd16fce8616f63d3023a471752cb068f452af2e892ad1a9c29e752436b2ef86a5092c36a092446f132846d08fc54a08f658b0a186c5961ce8e1d0a58338f8bad310ce0a3108a6d263c9ce220898d269c152269657f38f8c4a0e6657b2108c323038b9e95a60d72408d8d832e0ca3cd8f2e4ec60cb4ed8f3a5075e338359e32250a0c98f5c2de8f564af0b7a4ad877d33a382935585acc0e30c8c2a307a1dd84ec8422128ba228d896d15fcae22e18e0a3cb857e29d5e5b84ea16a2509e5995dc6fa0be624f1c882ea1e5a24d95cd1c21628eb9747cb9e7475f7b470858a0e64fa3210884a3e85e672108c323038b0a2e3a56976dc85234d9e65378ddb6378840a1059f7995bc84230c8c0e2c4a56b) (ReplayFast.packedGroup 6 0x2df8af69b6819209a8f726aba5e66ad91aa6aa8b1e0448e1209182624568a122719ab109acb7e2bda6da0648bb209a9aae6a1a5e66ad91aa0b58e8a6aa892a0918e1109acb7e9818b1237e9aae322826a6aa85b20a389da18d9a669bcce420ef66ef1c8a2f5173d1761738fe99bac192595504f2e88b66413a2119b9cb6637a66e32d983059b6c59e9b666df23f8de99b6c19259581920d19ab9444d15a1ec89be44466d338f8e869b466d73828b7e2bd857e3b0824646ca59e18789be92766d331083be24d8b39878e1e28bd659f2e882fa40a86fa2d9896e3b0884e96762c32baa2c19b3e3be40a8b663728de996bcafe96b4e6b2bf8e6994bcb1a99c61d3874896d902ca320e35a43690818653d63972e1861b382861987de29e3504a072428a0625d61db091a2f1389c0c607548072148e26201617f9ad8d9621aca162cf8b4226a8ace3bf4807270a1d9064e3960d283520d0a1f60c487ee8e5886a0d4834294b875a38f819247190f2902a5ce85f93466bb966a0b8a38e6c48aea2e18e76201839d902c3121fba39621a83520d0a52e0d2a40a2c6a672543a27b2e5a27994bdafa94b9b2a92a967599ccb9299c66cb0918feb2e18fe9902c192470858a338875a38fa3969b2a6329b38b863828fea0e7861a0d082461be96520baa4099b3c34259966cb0d0965d9b1c85e74755870d2958599cca2e2f5663328b838d89eca462f5486b8e5834a0d4834221aa1f76bd95226c9a4aa59c486b0d083528e5831287da5ce85f93466bb966a0b88fc26c48aea2e1886a69d8e42190a69e8bc9186091858a40a861a0ba9a9921ac35287d8312973a17e4d1a3966bb834259a82e26c48aea3f08ba228d886a3129a9987dc3420d2a3969a8950e50e8b923cf8ded21acb86293861a46891b28868df223fa2790b8c8de2c4826674782e60b8886a0178aca87d662f23fa21997ee23a1a24c4b3948c49977cb86186659b2e489fe9668e2996fc2ea8bd65a31cba56f35389758fbcb7e0efcaf60ef63ab3cfa2dd8e5c35203c620b2918f3e2f8617b190865a5935c0f0d291e116cdd1e7f8826602482b903cc0f216ca23a427cb1a2e58dda2f54e2799e8e25405c8523894e570d2952138ecf3e88e45b316c834a4054e272ba8b8229b4bd319e989125fcd963669a3d219c11a219488f395888d1eece521eea20921bcc8221b45b316c951908bcb1e099822e96f9d1e210a39516cc0f216c901625f8bd218d864298c8bed2f4c0f20448b1e2498c8a2f482460989b266c48a122e28fea8bc8a4e6c090c638e8e422409a768869a9a312c01a1ee8dbe8824bd303c8bd2384497f16c901603c892625f9c0e38986361908656624810e0989b266b58c0a6c48c4a69d88728e388521ee87fe85e4e276c99b128e3859a3894fc36c48e0a6c94e37390a3ed389cb826b598922148e35312db266b5a5a26a6497f2498b1225f8e2637e9b266b59a764278afe39086423129451284c88a284a5dd384ce1233d8fc18e5e21223750172f49ab916cc5b22f490166ae45b32f480f26ae8c8a16c56432e2870a8e554532e28619405db266c490166ca45b316c909f3dc9a9916cc9263898b1225f8dfa6c99b2a69d8b8a1c085b1389cb122e7828e97f4c8b7478b9e2c4826625fa56e3228e253dcc2ea2374e373328e35252c1822524c973258511252c18659040f32f480f299c49233d78f8503cc0f21c3967103ce5fa0d280f122dcd2224840f303c870e46f943903ce5fa0d280f1064c75a45d418f84a894279240f32e2a5fa1c3a6ca9b19d4a8ea9452511944e2148e0a2408882270894a29b88b643190d23328d5a424909e26488ba251818e064806634d81663dc80f18eae6a298ba27e8ea8d36588901658c66cb2e2a5fa1c38b969ada6c6752a6ca51494625118852382875a9b366cb7528b969ad8b8a1c3a5ee9b2a27e8ea8d36585960658896321d48852382a6cf45d85ce29b63ab2e2a3aa1d68e8645d943e4708e0a16296221c28ec58eadd4a2e296328ea96fe1c28e0a9678ebd9b2cb969ad870e98bcbb298b66c71c3a6aa50e66c32728991466c9de240919997ec70e595627f2e5a5f91f0c7c289f42532c282519accaa2445489321188911c3c3421c361f31c2a1f124bc64e699470f24b870e8a4c2ea731470f414870e9a8a6bd1c3c92e1a686fa9afa6aa8a49ac26ad9ac60aa870d8a4e5e62c19ac638f8e764618ce29ac9ac1282ca0a2228b168a4826d31bcc8231b88e59afc33e5414f733e08f7124bc34224b62cf39487ce8b365ef06fa5ed9aecf3e8b366b73cfa3053edce523bf4fb33ec8fb59accb8a95f9bda2a29ba124bdac20cf95069a8833e541a6a69aa9ab66a19ac624b8772470a5819abc2461ec66ab291838d9a9ce863a29b719a8cf3e41a669f390864239d66232e2a621028c36e02b80a19a6ce0a3b066931d68752694503f3a28b8a40f474b1d4874a681667b21690d199ccbd299c407f300807d99cdaba34ac34259a4bd334aa65a)) (q (ReplayFast.packedGroup 6 0x2f75da327f9da1034c0d20f967b72c6915d9ecc99643d67af0a79031040c28a040a20d9eae16e7f584a282466778e0902607746674428665439c29e0cb483f20f90e5559ce9a1cb41e707985fd528e67652880ee038956599de6765b064eb341a4e99e9c93622a88559e8cb1a2f849eb26189e9118cd061185c6f6cc9c6e6b1679f832a79b4eb94163cc94119e5e7969e69a4a3cc9a199e6cf363cb9a1d9e5da566938f3a68841933cc81919e4c03a00a81259e3c2b20be678b9e28f223cb95ad9e2d5a23c5959d7e5c03a00a811d77fdf9677f84be12a9de99e1c14611e819e3e590059e0cb6a0ce62573658a7a895677f2c78892017810223a677b1ca86019ddcf4a8c163bb1e9a3b99dcc61699e89912fdca322fda2f60be8b66026896d2fde40a2fd676f2c78ba216ba7152d1cf4a2f84a1b2868b45454c266454643f099a43d964e5920d5834251a676b973979a541834e6ae676759a943a0d8965592fd9260d5835e5344d9392f95c636496ad9d8dd8e22ba13d9d7c91626e675b250a1e53ecc2d63a2831e2408fb1124c14e124590b1f182f664290a62b5a4b20ce6757014804e00e87899d4caea2bd9b118b8ce3e8b863cf0a1869d06be3ce06b92ca4b1805d9d3d30a4c1a1ca67743af02383ad9d1e746433601f0ed9891782e02e80784a6782674b05384819d1c7ae9d087ae9c39b299d0cf223cb9b35954d9f26788e8e954673f41286159cedb2e3cda4621eb9abd0c7c2d609f87620c767372e8890a280a56d1cfcba21cf620724a8b9e2958bc20b785ee180a4ae40a825e1ca81a6244a2069be8b6d9ccc9e22799ac99cbc0aa01981ee03e64e73118c9e9395077313836e21590763f9672b347848d9c9cbc20b7a26d9c8c2620be499735685c2265671f3d1a4692fec6762fe671b2e5a2f99c5d0ce8fa881a11567130ed85158fec5c23568d668fe8ed99c3cf223c59b259c2c9aa26c889a07567070b783319c0c82e1a566ff1fba17a87366fb34784859bdce463ca8ead9bbc7ee3c982698bec2de8be499726689962a8985d963c01a39484923478efd2d1c1ba9638b3e2d189ae9bacad20ca66df19d8bed9b6cee621f899d31cce9a3bf407f31c807e33e47fb0ba87f99b5c06631189429acc8ae215667f91a8f4a0d5992598bcd562014d2334884898dbe6b23c68f366e8633300e8491635e62e3cd98d58cbe4861a249a72d989a58b2c7aa8b2585b2b8a36d1b3cae261646172b9a32d150cd2299f442f18585421b3842e8cc84913eec9d23ee51a739191a51e2c30e1e2642f0a4a42d230cae6230455f270855d1bac06e1ba5d5b7568f099b3cd4e25e66b36e78f2a70a58d76fa8f2a71c54a352880e663566673a18ec5992db0606599f998bdbee3c69be917dc64617d62cb3d0a2c9971cd56222659f1e0a4a58fec9c69ac42c704682c524bc92e59562ab196965d83ce0f222ba10589eccee89e42c72c7a3fa0b162a71e091758a3c46a649627b3398c3d89dca36968626f296a28d88adfa280584ae78161c32df8399768c90a26c585b2dd8a6d564c90a280897544accf62394e9f242a2a5352c90a9714bbb242a2a927ec196564489741d9129222c90a27ea1f91cfca0224288962ee888a616873e3528862870473f30f8e9e1cf5d1b39487a23c25bbb39487a289b5b7311485116cfc90a280a275682ca1e89d518f7689fee0fea0611adc6b64704be72f98a75444cb7a9924ff34408ba50b2cab60b24f731e09a191adca921ad4ebf320a2953add65619798852fdd1be2fd4e1388583c1322c64219696812fdca328bd8b668744baf6be918e6c74a8f4168ff1199ca8e45886652cec0f26374acb38f8eb528ac0964ac498b195865a57a45b71909a690c5c09699941bf06f8d9e1c5426b0649ac216d826a0c5a6e909ae4aa09a47b32c6a2791aec88227088b916dc1926ab826a2f180f10f3cc8231f86210c5c3160649ac10c5cb0609d81922ec826a2918aca2e486ba1ec8a2a2938b863828bae3a18e3e32291763b683161e08d569668b3a18d865e0aa8bf643190da29f83ce16d898a6cf43cf67983ce6214b3b3828b862938c422ce8e762138d26460896a23f90d92ebe3aa6b14a2b09a8a460e381926ad47b309a8aca8ea8b0609d81929a98e121ec8e3e3228bae1e0877215e9a091eccb86293a3aa064a6a66dca6ce0918bf628a87b1384c6ba2aca3aa291838e6f69b6638f82d61dc8bae47383d60c7817e88a9bba15e81966854acb06483462b24c8b2e18b0647091c633890f27464acb03c9aad09ac59e09a4a2b34990c69b7a21909ac19209a9ab924ac2ea9bb426b167a6da064826a2e8892a0ba8f724c5931a8bd902a9799ab61be8246096915a3fa857e26f853e3a191ae6b18ebe2ef8d2625c89762d5890e244890a16b8aca6ac828a08a89ce0329aaa2c7886229e8ad924ac26a2e88b7e9b681924c5931a6a182e23a2a5e66ad8a4e24a82463fa911298b90c524acb7e2bd82fa96786fa28aa6d66aa426b) (ReplayFast.packedGroup 6 0x6dc92a5090cb9e0998b129c5410b0a190b206e81ca412810a8f69341042d04a39d81ca98fa32a1348e760a190b2071828a07290ce1cc82de9cd93466a685ae3a384560af9b2218d85fa2f49152090a7520178aca042a1819cde32a41290ce39d828642c81ba071828a1cca73611586364548362545a85b548951ea15caf66a567379cd85ad8cad04a39d828642c81ba071828a072a63e8ca85ae4d1a7370d891e598fcf2a3c99b218cad04a0a190b206e81ca8caa7ea6c865ff0d895098cad04a1348e760a190b206e81ca8ca8e8e54083626a6632b39d8b1e2c48ab2134828642c81ba07481ca05f90ce1cca58247291ce319861e8ca951a54095165388ece26fa63e543a73638a988652e632b2c4904a13490ce1e78e7607283626c4a5fe8ca9aed97fc1ca1349a9a96c9b258cae7361cba40d621cd566dc504b13490ce1e78e760a190b206e81ca1cc9aba5419a863a39abe3c8a582473861e4128b122c79ab66aa89e63b3504b39d90ce1e781ca6ae828642c81c60a2931a4c585ae6af8f222bd84d26a18e8e1cc82de11582be18d867a17e8aca6218242332805e0429aa939de5fe39d9ac6400a32939dce762c7828642c81ba41281c60a290ce1a7935a16ba85320884558cae5fe39d828642c81ba41281c60a293168ca65ff39d828642c81ba41281c60a281ca1fba5fe4d09b2a16ba84f400a5d197fc7ee39d8b1e0a190b206e904a071828a43382de97f85ae11582be042805e09085fa974673f0d8952597fc28642c81ba8f6c3624784e770a190b206e904a07290ce39d935a4d091e21eb83624c5504b07290ce4d7934647987ae0d8931939dc28642c81c60a285ae412a3da4008cda43387ae0a190b2071828a16b8e764008cda43387ae0a190b206ea73e2dfa5fe5419aaa6999abea028af22798e428fb86361158ab22c49ab66cf91aa6ab65ff0a190b206ea5fe9fa673f1eba73e6b067eb0d8951d9cfc1ba9b0c362548667b54783626af65ff0a190b206e836254094fe1c08e8a39086423e28dfa981a7e539dc1ca43387326b59aba6a69a766c89b262bf87023908642205906643c8e7637ea6068e363db43387ae072985e6c89b263cc9ab9617e73a3cb9ac23ce9b2d412c1ca6ca9ae26cd904a3cb9b31412d0ce0a190b20729b2a06e95266cd8b7e0d89ac62bc82de20785ba9039b1e6be91aa9089b31072cb1a99c9052072904a2e58b1a0a1a5fe6c641cb414985d070c28642ca59607081ca8cac5ae9745d0342c8bc20118052998a596077585f9ed8a16412a7b62c6828642c817e6b79b0a99c8a462209af661795216a8ce8e6a8504b9ed89be2e5a23a2c6828642c817e433873299c8a1628e8f4a97f9d028ca904a18d845609185ce8f69af18cae7b626f8b962c6a6722858a3a88e8f4a0a1a5fe7408a4638e90b205f9b0e5499afa6b88882617c902617a67a9b05d036ad9b160e59ae9412e7b628ea23a3c490ce1cc904a6b68aea6a5504b2c682862e5a6729ed8a3a97f8a1626fa23a3c490b205f90ce1cc82de2b99a966bc904a8f65a973828e3e8ca585f2e582de9cf511729d901639d82466b586362c684550e5e7723cc8b8a6bf9ad222089022bf91166c78e8638f9d0235999f2617839e3ab870203c9b126a597aa1ef8395617c7321d690ce5ea51173cc892638e9b1291490f643e90fe356858a43c9116617a69e3559a961ee9a719dccb8a3829afe6b489022208f32064a7ea433828642c873205f8992356885a43d91ca92891768e38e3a90863db6c59b066b68882240a771617d4529779ae9263e4a235990f635685c2617898d756e3da75650e327490e1437ce8a2938e0a43791b2977684b21486b9a11cf2a1d59111a10e46a302a1119efcb7a271a7bda0fc826824677b2e8a779a0ecf1288e68372e882de76b82fda0cc2e208b9fe1a0bc76e3598e8e3ba46272e8a6e225e43830e0837a18966b3313a6b18abc2f63a687c61bc5f6f08181650e1c3867db840a46343870e1841646360678ab83c17cfe0661429f3d7f9c41622b9fe58dec7563598f2638fa379a0acb9a2178969a09e17282484f28164a972e18e0a2a568233d0a2cda07d5aa3c6959973dc11a883428b0a29cf5a06c61655b6817010804e07761db390a1d9a04cce23fa680f5e788525ea6577091a575a02cdfa981a5e5940c0ba94052c309a97994afd2be4b0819249868071f590cda00e7ea5ed67ff877934d9fed20a9fdc34a4a1628b8a281759fcc8ae93267ef0d297b18d7c4ba317a35d979e5e66af67eb38297a91f6c28e0a187d99f9d5165478e0a54867e3006a6fa91d8efd9f7e0e27f583f681667db10e9999428c7a239483ba4288f01230c8522304d83360a1f99f5c2b20228442086a5719f4cc5e12ea4b5615cd6606298563b667cf35685c24458aa23b667cb1e488399f1cf4a41567c33d2a2dd116c76e980845a8ac66033a2870698060e7207883220aa0e59efcd662409fae92940130048b6a1a9499f2a8899d9eec9be))) (q (q (ReplayFast.packedGroup 6 0x3919a6e0d8879e6ac4457433845616d87ae6174b373c68f366b145b7433845b9d0a739115c1c209982be091828642c817e433873292890f640d8d5a1708d8e2cd8b32115a58a1a787a61169b3692999fd116c7863bb8bae6a99a029dea6026504457115934e2bc81c209982be928828642c817e43d8d5a8358882273899a3638b3223f8456116825a09890ce1cc8aca16d4eef76aa4a66774acb139a596872a74e4d6a6f64c545b767e8d666cc445b042828642c82de336a806116a8164c98ba289da2f5116d34e0709dae99e4457070826627382460a190b205f90ce1cc84560e587ae1169ac24d4935676ba6c1116c1c20998246072915a6ad933a4cd9dae97643976c7915a6cd41c304281ca0a181c2962869e09083961169ae26ca9b0e6cc9aa66c79b362bc82be273a7469088e8a3b391aa43e9afa162a26a903445b04281c20e5828643387a61a7a58a1e181ca42c817e1cc8eee6c09b2267d9ad66a6911616d9b262b288828c68d669dea6da64d8b361164eef0a181c209090ce1e9869e962878604281ca42c817e1cc82be3bb8af24129b064cc932e6a4a7468b88e8e3ab89e66a8a836544504b1cc845667ea73a69e8e462634eef07082420af810a0e590ce1e9a58a1e199ea69a9a8a6b79ada3919ace3c690ce1cc8d6639da82e2c89fad39dd3224c789c62759acaa0d95090e5d0ce2c7a8510afcb7641241c304281ca0a190b205f90ce1cc82de0af9ab26ae9abe4c5931a0e58e3e3c884566aa8eee070950667982fe2758d662dc8b2297c44573c88af62738b223638d5a21690f64728ba62c9a5810e5c1ca0af9aba433985e0a190b205f82be0429ab20729aba6b190029749aaa0e58d5a43d89ce9279ac10e5e0d64629aad0afc10a072828642c817e43387320b78396a01a5961ef81b697482be9cf9b290afe63e115a7ea0afa5fe2738b22363885a472836291c95012c8caf638f8b322c88ead115db226b59a7638f8e750e5c10a072828642c817e43387320b7839698f845640a91026c09b2267d9ad66bb8e3e3598882240a6d9440d0ce1cc81ca042a63e0b788de453828642c817e2b891526c19af24409ad9454cb762b882de237810a0a190b205f8e3e4549ae66b389da621515345499ee67a9103271a0d6440a451454c98ea119ac9453daea6c59b126bf99f238f9111445c1ca4549b1116dca666c09b2267d9aee3f09ad63598805115c1ca0e5a63e43387322c78eee11582fa18d91521bea5da16d9b222a59b2516dc362a1643970a190ce0e585b6445a5d21f491526c751170b7914e6b445b7445839645c82de16d82fd45cc2866cca84e6b645b7433985e2e88b7645c9af66b89aca6b790022718e0a16da6f269a5af70a18eee97487d29cf517304282866c3a84e6b34397445810a0a190b205f90ce0b7889e2bc82fe2dc8ba22e783966a8985e2e990f643e8d5a1629af645ca0d662151736be8cda45c5af76c1a0d66bc5aa327389da6b9588746aa7726c251736a3a3966bd43972e78ba22279b166bf9aea6c689ce0e5511707282860b79b2a6c890029749a766b58e4239dc6420bf8afe2dc8ba22e79aee6c99b122148f323104bd30d89ab10afc362544428b3c69ac1042c1ca43387320a190b20b781d20a281c639d8ed204282be4d1934269d85ae3919b263a18aca45c91c2471858a43c8bd21f79aba4629aee59099361c985ba3ebdb229d4a38e9a74bd30a181ca39d82be42c81c60a293464d085ae433810a2b2873269d8e466c9917247190f2470858a33882426c48b866c8a7528e3a2c20e68fae18d86fa62482ba903811a4459aed2b2e70e6c845fb4d4935616b42bf39d82be3c8a73a43342bf0428e76433828642c91520af81ba07287329fa85fa190836253f45fb9b0a85697642bf0af810a39d828642c81ba071828a433873217e9a664c695066af9ab639185ae2bd8b769749aaa6b089e698545fb0af810a39d828642c81ba071828a43387322f485fa4d3951e69e9b1616b8e462b88b763ab89e62789ada2b29af117ec2be62185fa0a190b206e81c60a295164ce89e627885ae6b48aca6ba588739d90ce1cc8bd296091ce1878af63b38ba6412cb7e6c64bd39628e763a19aa117ecaf639d8e3e96282be042828642c81ba071828a07485fa54091e653f94e28ac85ae47091c643c95229f9a2c239c8fae18d94922f48ce21b34bd3331884e22982c654245fb0af828642c81c60a281d227989e217e92ca67aa76e67b4acb2c78bd117ec2be27989e24128e7638f810a8ac8aca4719a6a43c8b1e17e504b962828642c81c60a29a8a4c4a76e6a34bd32e8a7152b2c9e227989be0af8e760a190b205f90ce1cc8e9647191ca43c8c6617e8ab22c7a7329de8e2a621992917ece7638f810a3b4828642c81c60a28bc299885ae9c584562e886368b09af50afc10a39d828642c81ba074817e433873247892c64c183624c5a58a4c38e9647291ce319861e09093363b389e6278931e4c9888a9de8d56) (ReplayFast.packedGroup 6 0x19cc3223c48b268b38e521fb8f022d0880a16843230c88b3219c992619ea7ae3894b2739d8f1e3c999d119ecb3219c867a6498ec62c996293b1cf320d0962d2cce32ea0e8b3139dd9d63cc99d9389d7663cc9769363e5f66484b272cc8f1241a8b252cccb3267199ca3cc8cf92cccd8e2cc8cf9379c3465da4d8f3cd8cfb16599250c8c5960c84caf32b8cfa6738f166724cfb3cb8f226764caf671a2866744bef0d694d50c8cbee3c4a5fa649867a0c88f323c9962e649834267687d25da4c232e58bdd0c8d92658a83226758f1e67443231f483212fbd9262ebcb323cd8f326714b336728f3a6744b270d594d52c8c34258a43230d09765052c3220528acb9c281e12a6d65e34d967129cc53293b49073268cd6449a21613c836d067c906067499732989860678d72241d05a3e648936ae8f1e6ca48870ff8c9e02ca4d5218cc9e8194633023a55517ec09288d424f0938d5108cc896337408329a808208c8de645e45b70b7a3b1116dfe221c445714b8e25113d67a0bf425b0d581cb0429669070c44e33e411b19d8e5218c410b433828642c873205f81ca04281c2098825a06b93464d09b0287299f60469aba1e1a58a1a79a766a69b2a3918e8e3598eea4728c669c48596624428b22089d2266411b06b81ca04682176c98f326c8411b06b81ca07093464d09dae546828642c825a098a1ca67d82666c4810a6c090ce1cc82de0a29ad604689be2729aee2e885b621882166ca8d66115803a44183066c98d261be8b863a18ec611d8ee1115cb1e67d9b024d081de22480b604088f618d8cc66c8a7528de421707081ca06b82660918459046c1ae0729b26072810a06b9b0211588862a88a9a0a281c24d1934276b951a0a190b2096826287299f60999b124cf824605f8b860469b2a3598e8626598563e790c6240890629c8a763188e0620f807a01b8215046c1ca070826606b9b122a8828a6b58286091900269d811a8bc9b21046c63618ea20e0469891115c1ae07281c20a190b20999b120429b02091817e17e899a42a8ce21159b2517ec1ca06b828642c810a6c09346070825a098934287299f609982463599b2a116d00269d845a6c9428b06b81ca07093464d09dae546828642c825a098a1ca67d82660429b02091817e433873222089d20a29a9a6c98e8a0e59b2a4009a76116c45a4618fad116db1233884573fa9b210e5cd66464428b33684d26ca9a763598e4674d899906bc1c211583960a281ae6aa931e76ba5fd06bc28a06b8cda0e581c20998246116804201393164cd85fa4c387023a2857e4d2428b06b90020e5828a07082660918046014933a4c6934e4c285fa2b88e42190a2e5116c39607082660729dae116a5da6ad445b0709dae2eb82462b88b761168aca26f89c654385b62138a72338918606b90020709dae53f83962c8828a099951e9f9a69d2b2c1c2091828a3b390fa338985a76b845a099a7e5116c3960a28bae2758ece0d881c209190fa338a80a61641af0e581ae6b183622b2439706b8bae070826609182861a78aca27583966cc428b0a190ce0a2869e116494f240894d2c8c1c24c5931a76b95052b2c1c24d7935a76b95250a2d85e43341af2eb81c2099825a098810a0a190b205f90ce2b281ae07a89d62cc8b224c69ab687299e6359828a9ec8ecd2c8cb223c68f226cb4b2343387a696287862eb81ae27581c209987322c89b166a79a7a2b88b763a3a3452c8c9d63b48af68b88b2295489d635998563b98b267eb4b334c587a6a0541af2b284560a190ce06b91e24c5931e2088bed06bc45607081ae4c89dae54241af2b28ed22cc81ae2f4cf1a5484b332c781c20a18bc20449dae9228c324c6a1ee1e18cad06bcaca06b8bd22dd8ae22eb90ce1cc95061e1a58a53f95023918e8e4448eae26f8b3106bc1c209682620a190b206ba1ca76b94e106bc0524c681ae4794acb2eb84563ca8aca26f89c62758e762f48ae22dd8c222cccb3295191e5308ced2042828642c8c220de837630b91e22fb81b6044859a18d92c6368929a3598de2331a37a4d24b332f481c20968262091828642c817e43387328729dae538950e35985b62138a724318d5a1708ee23b9899f2cc899d2b2cf2a2eb8456070825a098828642c817e43383622f48ece43d89963598aca53892c64b2a61e67a4bd307082664ce933676b95152b2cf2a3b390f617087ee1cca5961efa74e2b28e964c44acb2dd8ae23b48aca8728e8e4c34baf070810a4cc932e76b95122f48eee0428bae6c381c20999afe2dd8ae243387321e1a58a69b9a923918e8e3638ead3bbc10a2eb9b0e07093324cb9dae54482666bf8b762b884566b3824626f89e26b985b62138a7243185c20d89ab21e1a58a69b9a923a58d8f3c69b092ebc10a07093324cb9dae5448bae43345b709682624aba77d115c1c204290ce11593324cb9dae54485b66c38baf1eb8bd116dc10a11581c24cc932e76b951227982666bf8b762bc90ce1cc8ed26c285b63a18eae)) (q (ReplayFast.packedGroup 6 0x44a51930d6923945ecae246a50c70d69251425e54a77f4e770a180520118e75251cb8a29388522b9a21a42590c62518eaa29b514b3a38e8a50a511330a8c323a98b969c950af359818a73b50230a78052011a5963eec1de42c4fb30d591fd3e6c3424a34f5309e91b63a54eeb0398da93b1cbb62e582ea89b4ea32f082f689b443f3828b7e3cb8af69b443af10f83ad39dd0ce42c87a60774e6726fa5464f24d3f3408c5e34f999e9314d7b77b9e161289e3535dda521ce9b852fccd762fc8d79397c4d68974e3714b90b9265cd022654e33130863137bcb969dd4d473518f4a88e8d463d2a46a16787a60b78b96887a7762ae90b299d82fd379cf9a0bf4dab220885224086ba38c8991351c10a1e98d4658d859e1e98cad351c7a667d4caf0d694e1309cc263c88f2e6974c276968f1a6954bdb3c59a952ecd2d627392dd2ebc2de8bd45d73a8848a30985d52d1c17e42c4b331de91112c9c1ae5824a8318f864258a48bf196993922ecf3e85f486b03c94d5201c28696e47132ba8e0a38d4323414992909fca162d142770c882763b18f1209f9056664427f09f83223b18f123c5905666343230c88ec63c48b9609f82768c18ee90c8c27e09d8ec63c4a23a1c4832258c8f1658b47133b18b963c4a7b90c8c27e09d832239d8d450c8c33e039888209f8afe1c490ae3d488be22e8e6e3988ec63c4a46a09f8afe09d832221499c23c599bd0c8cec63c4a2de09f82760c899aa2a099a51c4c88209f82763798f123b18b962f68aba42c817e264899a240832309f82763b18f128b799aa3c98d662eb427f09d8b263b18f12415998a2cc8ec63c4827e6498576640a7c2668827667589de32b8aba1b1997a3a38b961e1a30665791a666b427f3b18f125d9827e91a99b909fce76535834a39d94d63b18f12649a23a2e5a21e58a90569dd8bde2b7a7c266299ae26f99a20398882466885240842773b18f1209d906a09f42773b18f1209d992688e8321158c7d25b843230d58276649962a3cc962d09fc27664994d63cc94d909dc27e464827509fc27e3b18f12415906a5314277201827e3ec8ec68f28f1209d976a51aa3be2faa20a91a97562d08ab65d78efe382a62d09dc89e09f886a3b1a3ca0c88f1209d8b1a37ba46a88287122d095165328e668b2885207894b67bd42772018bb22208fb22bf827e3b18f1291aa7c239d94da50c951653282762938b8238285624058e5e452480709f8ec63c4906a533427f3ec886a3b1a3ca07a917a464929e2bf827e36699020788fba4ab81ea45e919209f8d9a3b1a3ca21a8f12415929e3ec8afe64081e23ee94b635583222749efa0cf8a2e36aa46a58888067c04fbb3558ec60c8975a56d8882274818a039899a7be90ae28b8daa3d497567c09dce25086b909fd17a464929e3ec8ec68f28f12746827e5da975a5d195b62ea8882390827a2bf8ec63c4a46a9f0975e5d58a4e3828a7e431901509fcf12746a6423ec917a464929e2bf8ec68f292ae061833e583961209f8e423ee831d4abc33e587529f3b1a3ca3c4917a41597520cf9615464cd964ab4e7719e8ec5399cf9a4a782b932be23e3b1486b3b18f12165985291a90569f08fb239b8e661928cae746886a6589956652994e464995132bc5966148fb21928ec68f28f123708d969e88bde39d8cad3eccec69f08f1241585766408596614859e8f29766535998a66880ea06089de3ec8dc2365a7a2078812e7394fb33b18f1291a99ba293a3ca5d98bb2674a7c270d99a29909d1a21a997a6578fb266b4caf3c48ec64158e6639b960e652995232ba3be2faa46a6538b7215899554abcec63c4886b21aa6b5464cb8a158517ba0e8ec532bccae45e480758b962a585961a5878eaa201518b912a38945ed7668b195b5158cae621489c2220856145cc5229d245f709e85f5454c81e753514f1de8766641462f04e9f6d176c5da18b51170d394b93b1cec664f510701ba6b1440c18a5d650ab214855d3e7d9363e79609412c5569464faf182a5193e7c3465d04f9b02688710bbc7a60bb4eef1eba2ca04c8b6a71e432364f83223b1d93a3cb9935389c3360cc8ad62daa3c119cca0e87e427f583827e56d43233c486720c8a23a1a34caf0cf94bd2ccd06a535467319c8b322ebd90215d99252ccc672649867658286726498b322eb8e262cc86726498f121e18ec632b8e521e88f0a365833e5334eeb66d8f1666c4ec73c4976a5d68f166ee976d389ce262ccc67a2cc4e772d09f61389cb3219c99262eb878638981966444e2726084e619d83223c481e239d8e261e89f622d09742614833e53088fa1da812e53180ee7384e773c4801a389ccae379d76e3c59769351d4de3c594d932bccae3c5a68132bc33e5374baf535833e1e197652ccc67264986763c48cae39487a23c08b6a2eb8b3133fcbee58a4baf64d8f1239487a23c08b6a1a986763cba3552ccd9ca58b86a637946732eb8f122c986721f4867a88ea591202cd4633f467b3c49069) (ReplayFast.packedGroup 6 0x4cc8c2a30784e63598da286e48e735987563b9443f19a8ba210f846b4ef93f61b4933285a8af641190fe43c90229a784d24de443f2e88b722d0866a1b4a16a2bd933238f843e4e893a64ed89c64118e8643d90fa3aba3fa16287324b491ba8a3443f85a8e3e2dc8b421b48af64cc843e50193e63a189c6411a8463ab90fa4b88732162846a59092b910fe16a1348bc299882860d7925248c9242190843d200cfba4f3466b0bd86d221088461f18e9a3a88b7220083322ae8ad605f991619a8d5636e8db223990a285a8af626693ca3fc52174858669266d3324f2a3de26688824f146d385a81223c48f3a1b4937e899923b64592172b588011b4e16a3cb81224e5a16a3c88f2e50a8f121b4514b4529271479c7562a551ab0d79235466d22695392d5452c35e4864a9f2de89027eba7ce3b690f62a78ba544ad2da21492d5447c0e6a12510f210884a28c8b9225b50a33a68bbe2128a5a0baa249048c12285a4f9b38293fd1a8c84230c8c0e3d0a3c61a8a569399ce3e2bd8e8e3c8a629048c1223998f9a4288f4a41a922e0cf91e5437c7aa9ae50a34d18f9a399834648b50235038e0a50a4fbb38293d93e6c1223e6859e4794f9b048a65a3e693453ecc6764284f9b0d38e653d5c35a4a04e6749b81221a6933229680520118bc20b787861aa8e66167857607790b29c18aba35187ae95ea5662e8914a3e68fb25068f2e3d54fb338f8f16a0b876e47191ce43c861e3ec93729ef93693ecd6f24ca9046492911e4ff4f9b452937650593f250a87663c8a7bd3d5d37a506925a4fd940e390864e2718e0a8fb4f5350593f29ef9429399c1220b78bc21a68a5a2e58b478f2a5651f6c35e3d446ab042926d048c7da048931a4cc86aa2d18e6640892ad3d4c3624754e679538af63ce835e0d4929e486904640090f697092592d1c6aa1f681224c68b4628e924a3d4a13a4fa83424a08bc20b7900239994193d4d31a2d1812228e8c8b3ec92492d1c6aa048931a414a54e47f834a40892811aac7da048931a1aa8c8a2c7905295391fe48e80520118bc20a190ce42c8b469984c8b28e93724928c8a390835647fa13a4faa79a5058b8a26491a64ff49932648619399d4161a68a5a3b4a5b29598b9e4ff4a3b46f8a391aac7da048931a4cc8e661aa835e48c4eeb2c3a4451aac7361908af63ce869a0168c321778baa210835e0d891d68e48a424a786922408b7a27190468309c9243d910e1aa8f55399c1224c680520118b1e95392ae0b78286433832a7408b471f581dd2cbce0a3db4a3b210803621180462c5912a28e91a9264c62a8b047db4c687da50481224c29412953885b0d892091f6d31a048885a49391be38e920a1f6a7f5216d31a04891be26447db2c68e650b4e0167a5849e82f41234c6933201480461f6923e4c782d22cb81da38e8f3e30c8c0e7998e2204891d6494924e491921a3cc8e0a0619f51048cc323039e663888eea00d804638e81223cf885a3cc8342476927e0398e0a76f4b2f3cf8052011a21e2ad8aba04c8fb9216c35648342d32e5869a30a8c320b48f127998ea69c9885a9fe8b9630c869a30a8ea69c98bc600d805a01480462cb93f203c92892cbcb9630c869a30a8ea69c9819249e929696c927d216cb9630c869a30a8ea69c99e6628b919a9ed92be21692524938192486485b1bf885a264c356482485b0d0928e4a5927649f42d38b78b962ed869a4cc8baa296885a2cb8f523ba8f32799a5660d0927e0b4927a2e08902437485b88e88822f191d6490924e49689d22408f2691c80f2472921a216a21e2648aba2d14f532cb8f993bad20a0cf92852cbcb022e59332408a21e2f7a46a2ae89be42c817e2cb93ee4828eea5004b2f2c088822ea92162648b2e24093f64da8f263d4521721691ca91c8356485531f9a88a462ed869a296931e2e5906a9eda5663c4838e0b7932249383424a1532309a927e4a3a5b24a5531f1a68bb62968b9641aa13a9598f124fb826a0b792794a7e13a49052771d08a9548fd3d61f6931a48f91f6291a6a284e838e4f793c64f6a5b24f3523f1f6931a07a834a0d5927648f8b1a38e8e670a19d011f6d31a4cca79e1f693d64f48af64a7927639993de91c91ce18790464f1a13a0d891f5399d3d621093da2df835e0d8900248f91f64d99d1e84e8e4219093ce3998e0a0ef529f0d3826a47d47db4d187da4cca79e2bc904643d8d5a835817e4c6929e46d9d9a4c2c35e493529f2bc904643d8d5a835817e43e858a2de929e42c9d9a2aea57a4b78e8a1c08ec2382835e49152df0d792514b2c35e496529f0d4926d1f6d3464c6929e1f6836247e47db4d1929e4b2805201181de4c6869a0d783624aba70647582de1f683294b2d31a4d1929e4b2835e0d892aea0191d54b2c69a30a8ba230c8ea69c992af0d48362476529f84e932948ec34a4a051b70d4928546ac11e23a519346491f119ec67a09a51a72c3a5793dbcec21628f6d466cba2210884a9b3512b21088462c58a3a))))) (q (q (q (ReplayFast.packedGroup 5 0x64920d09ee16a83281ae09a83527434123048931106be16a09e81220bd92362c181ae4e3926e0b78b969c98e82183937e196866a1a9939679993623cc938a390a2e62e18e0a8b082468b4466b04882f649b81ae444938d183d26e04881ae0bd938e2e582de2f08a5a2d142f70bd81ae4d142f709e926e79982f600d805a2e5a22d11acdca3738be110fcf323c9942909ed26e2f0828609e843e1838b1a11a460f10f926e09ea58a0a181ae2f0a16a4eb941a3c984d232c937299887321908ade2c493fe6a5941510fd26e336827b49b81ae048938e38e8b9630782862f08b1a87b8c323968bd60b782862f08b1a87b8052011832e0ca87ca18381de0879d9106bd26e06b859e39d86d285a81224cc843e1ef92364e0827a1e19362390835a47b866a92b92cd19ad3962df898e1a8939909ed33210f81221ef9382273888248d86d285a8af62ea938a2938ece43d866a390827a29f47bf1e4a3fe16780520118576077443f85a843e469a1dd1aac9d627191f910fd1a610fa16a4cc87221aa925249187be49089c6201e60e45647bf494a13a90391d609189d645646ab1e186d285a93321aa936e5018e421938b7e0ef89d6271951684e93e51aac43e85a87221e186d24cc8b762bd835a9838a76338918643e90ca41191ea84e936910fc6d285a81224cc923610f93962df91a64e282de1e19362390864e0ef9d26271824640a938519ac7864d8443f048a16a10f938a382939510fcdfa2108ee906bd26e04881ae4df86aa46a41af1b4a16a4cc866a06b843e4ef8e3e4ed8b7e95e8aba2c3939e263a5ba4b4446b134a66110fc1ae2109d1e10f87be8f587d910fc36206ba57a2c38aba19a8b9e2109d1e4b2a7263a086d285a8af64cc8e3e4b78b7e10f8bb240e8ead10fc98ea1191f684e93c506bc66a1b4a16a2bd8bc64cc8c2a30c8c1e303843e3a88f4e3a0846a38f8db206b94062dd8b724be87563ab8f52275a13a48341af85a8e3e3a88e8230c8c0e38886d22bd93322df81ae2018b724b848071d5a8463ab93e6275a13a54541af1b4a16a382899a0d8835e20181ae48948071efa3d620191d536ce16a11a8c323038e222f1866a3d386d24e993b6382899a4b487be8f590ce464446b19a935d10fc66a2e8846a85a933238f8db210f93b6a118b724bf443f1b4933285a8af636c904643d85c210f8aba40e917536ccc3285a8c0e3888bc619a8f4e2e886d24fc93a24f98e0a26692da2dcc7be8f590ce1f6499b) (ReplayFast.packedGroup 4 0x22dcb56269415b05688b529cc15a3484a5b94f8121293e54204845473e881210f6c54642e8c1693343830e083d928ecaea2f949cf2e291b9266caea310498f3c5943d262c04e871494f3c6a1c1045c11690c487f2628eb50a2ceda21f8289220c0f25ee48072e88b9e8a5424b31aa24609247fb02e8a71156c55a934416f05ba39a9f4416f01d893e07d816d1efc1b69d246d32f08b6e2b1832d123c37e00a8052053a2210ccc3a64ac8c0600a848d0bce74a12082f20cc46ab991945627796c51a9cc5e931460f1ca917218346a3272894d183c81e9c1443f52c94a63c694ad0bdc552423427b60b9842382983d076c1da3cb8f2250a41db5058f1650641af3e69415048c27a06b81221c8803601687fa0be41af167843e048a43e0bd872206b831285a93320148046076860e48391fe54586aa201460f30c8c0e90f8e22877860d19ac0f24fa460f06187227c6834e50593ea03c89ca3ac9f3a3739f4d10fc92a04842f78bf812109ec12206b831285a933230c8052303804609e82f64ed93ae3b19e663a68e224e993be3828f1619e80f207691f24e8818628ba7b67ce8a3a274939d0bdc27a06ba16a0bd819250542f704881ae85a8ec63a6843e09a834a)) (q (ReplayFast.packedGroup 3 0x276cc42198c5464bc8122212884626b81ba49988420d1919a19889da4b64c431518c41282ce0a405454704888462128a1626a8d5622e9302303838e4bd92fe4b88e3e3c58e862698aea3828b8647091c6338858a43c8a6e3ae8e723498cc61518a0a44a4c434bc91de2f9c35a0d392264998be335190cd2ecc3624b44bab13fa7852dcc0768d749cf01b9075266cf16273424b2e18999021c08609246a32e286a1020cc620204b6f3d08eed2d5c7ae389411b0a381192d1ce529f84b0f1c8a7c92b1cc5a9e94a7f2de9179262c05226245571558fad245c91636049a73c5974d) (ReplayFast.packedGroup 2 0x8594663690818227e4547048854619892f228791de2f98bb1198c5464bc8c4227692d219883624774c4330a8c323078c0e4be8a5a4c085464bc89da4b48f2a048884621289aa35592f6171cb7e17149db2969302048884621289aa35585464bc89da4bf8b7e3c692f6171caf617189a5))) (ReplayFast.packedGroup 1 0x7fb10a87f927acac622a907a42f89e9265c50a04e8995276de567f384ba)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(2,16172475043465),(3,26757124263),(4,34426678943),(5,16868142848172),(6,34426681015),(7,8142874722520726),(8,7009925527627107332),(24,14315832778760),(31,32944525480),(32,8536936703509),(33,2678969353654309),(40,969752721797568008708),(51,4006810749039628455),(52,15832234676391),(60,8812358572575),(64,27026076295),(66,81561),(67,12667106699409),(69,14870436729489),(70,8985303291088025),(72,105667),(75,13766483845257),(76,17626476142239),(82,2198916660053385486479),(86,27702433451),(91,1006808269162559576586),(99,3753903960814033468),(100,16808968735),(103,6614031797250167814),(106,14321486209675),(107,7895894081202784),(108,14321487258247),(111,27835063953),(112,4620675244511826088),(114,30106501144),(118,17484863046265),(120,14179607584911),(121,1913118077396995599),(133,30098636865),(139,28641150105),(140,22349963628584),(143,16448427742887),(144,28639051417),(146,2310249386641492024),(147,16868141275308),(148,32808217236),(149,25543126155),(150,15414528606737),(151,7507624615810182),(154,13213634720287),(155,15973171958408),(157,45154860),(158,7895889114087454),(159,30255718081),(160,31602348200),(162,605636479971938971951630),(165,4440069733091471014),(173,31452124815),(174,24736245896),(175,55624285),(177,4186426006747558548),(178,33200091784),(179,4006951485453719178),(180,4620001234596714541),(182,14253660459246602),(184,7508384828437137),(187,7507628783387807),(188,6697835918612127),(189,32126883471),(190,96404),(195,55933061),(197,32927468181),(199,19661703626254),(200,30244114476),(202,21381065870),(203,25543128214),(204,12804953034917),(205,25543126158),(206,13078081645710),(218,34279888073),(219,20217631100425),(224,586227236880787430946968708),(225,2143575159334315774473),(226,9434636416717828),(227,59091664),(228,20080191622693),(229,605636478632801317969422),(230,6849983777411741756),(231,1173624208233972661308),(232,6133923488812677),(233,30646816933),(234,15691170269828),(235,61164169),(236,44912293),(238,8985096327357593),(239,1182775522677467684920),(240,10351220965264902),(241,10351428197436934),(242,10351222040579590),(243,16317309628629),(245,219935),(246,11842745355919),(247,12530342776454),(248,15829952975015),(249,15828877659782),(250,15829951401606),(251,15829952974470),(267,25682597543),(271,4583550084989603856),(275,3970215149742133894),(277,11497396838026),(278,14045668520580),(279,10492233332577802),(280,10492441101620746),(281,10492234943714826),(282,62243544),(283,31859766443),(285,196477),(286,20493313791503),(287,26486067365),(288,12805221734026),(289,16105367754923),(290,16103756617354),(291,25546276491),(292,16105367754383),(308,49114783),(335,215893),(336,27295046827),(337,51207214),(341,16449639108775),(342,32122162831),(343,850138279326084241416),(344,17626474049183),(351,2256100635178203156),(352,61165199),(354,213885),(362,11978433175173),(363,6836921314907270),(364,14664681484441),(365,59063956),(366,28637738137),(367,26267918565943),(368,211839),(369,2310320030672798288),(370,16309915047562),(371,4477021452532756),(372,196407),(373,460281344407663923742450826),(374,2273315703342833151122),(375,16655125669522),(377,21380014731),(379,41755271),(381,10915890115400217),(382,16313948932745),(383,10492233063878159),(384,57768095),(385,25952075418),(387,13288275007135),(389,23376050819604),(390,3507191623387966636603),(391,220001),(392,16797136956100),(393,31729223868),(394,195449),(395,9432437393461764),(396,30646815369),(408,7259957199126031),(409,3970782161138690185),(410,4042416295539687455),(411,8989294401258658),(412,31998186697),(414,15487690142239),(423,34276195990),(424,11689812091492881),(425,10281332988987913),(426,4042272605250820632),(427,3716887931460264463),(428,13484419343480888),(429,6903811391202546714),(430,5911824375046506504),(433,25953123990),(435,23380216818244),(436,8811238468959898),(439,7048438654767748),(441,13081982624938),(442,1804823127164985353),(443,4023979211464467623),(445,15897598187146),(451,4060003876428070425),(452,605618014860386883366967),(453,16383070511758),(454,8388131031955086),(455,7753918713498756),(463,3736207126443148442),(466,4041640791935057439),(481,50687647),(482,14663336150150),(492,59060881),(494,34288006839),(495,6556135951508111),(496,34426681007),(502,13420736856641),(510,62738057),(512,7472856982415944),(513,30659676804),(514,3608941878595047945),(527,539329297475363698656260),(533,11406618723912196),(534,13419656823361),(536,2165429058339360262),(537,14871242822297),(538,1589018573931430297104),(539,16315023724741),(540,14595962014340),(541,31326309001),(542,15696547383940),(543,13216728019513),(544,4581225165234683981),(545,1895035234691074575),(546,31998188233),(547,4169151857939541654),(548,8952249477036640),(549,185157),(557,16453804856975),(558,66962127),(559,11828489115673),(560,1071787896534285455880),(561,222017),(565,31998186126),(567,55915673),(569,6886012573481468463),(571,15970888681608),(574,34418833609),(577,1025689331325168799241),(581,31595798217),(582,4583130353959238725),(584,151309),(586,53838523),(587,6767926818668601),(593,610339731838715503605279),(594,3717098623224259087),(595,13378805574976060),(596,2093475991198667276),(598,4511953607518947994),(601,22280833894933),(604,31730014916),(607,8988468927568942),(610,14112764532358),(611,2292234987869616190),(612,605618015212230605567544),(613,1025760718144763861510),(614,6849948455055694381),(615,11760048774094350),(617,26267918594670),(618,16383207118022),(619,14321487285390),(620,16383207117966),(621,16383207115918),(622,16383071587470),(627,1894190812849786377),(630,4295743298371876909),(634,525189488995583131390468),(641,16247378778769),(642,11971292707461705),(644,1996074709655453241476),(646,30253334161),(648,59087561),(650,23129574037),(654,1182775522678407211540),(655,34418823825),(659,66946705),(660,14680282805364274),(662,66953411),(663,17626462255263),(667,11970670340647492),(668,27291900075),(669,11970670340647444),(670,8989020060222626),(671,4511584128113225),(672,6062166098865708),(673,13449243309403679),(674,6128983214411520585),(675,188199),(676,213819),(677,2292234983697579068),(678,14039202945560),(679,1182883749393692925517),(681,7588219999861902358),(683,17209454042763),(690,2198916658883004014218),(707,17618139181215),(712,6062173482932255),(713,11841116067864),(715,310076433066993405409667644),(716,1182883607760434654767),(717,17480550775393),(718,2069716193338273583135),(721,9024747328854187),(723,16247776430125),(724,6556273527836837),(725,17626462240398),(731,34276204191),(732,7495393221130),(745,12393708111573072),(746,2002345645007969798),(747,53835935),(750,27836898958),(755,4582918412333514799),(756,9912952078864),(757,30256771280),(758,2292234984105475128),(759,34418833616),(760,25945780782),(762,30256759441),(763,6061623735506969),(764,25168269057070),(765,15491464001681),(766,28639063705),(767,7011619336587609122),(770,125652),(774,7893822558204457),(776,67224272),(777,17478134841902),(786,66942647),(793,217903),(795,8354461990884038),(796,17626476174523),(802,7894720084754497),(805,13483181986305038),(808,30115445912),(810,25550470806),(811,11976541756441),(822,34274623129),(823,24755145314344),(824,213845),(830,23129784364),(831,6062176718602796),(836,13449173777284155),(837,3716535675418321423),(842,15413589082655),(843,34276210351),(847,2237698376816675337),(849,25954172462),(850,27836912303),(854,211791),(855,157509066561419256674819788834),(861,2346778278894571127359),(862,4257883677039548940),(865,8531072653024930),(867,12804925192748),(868,7894514733752344),(874,813190783305485917192),(888,4295601049061874729),(889,7755157821557402),(890,31729226897),(891,59088577),(892,219989),(900,13693736313703942),(901,30646815364),(902,7613041099483272),(903,2364142396675182580260),(906,16383207119558),(907,64345812),(908,30646553225),(909,30914203279),(910,66962073),(917,19359891999),(919,32932974757),(921,2292092597885236783),(922,13238136257932841),(927,605636407630808374082574),(933,26268053304887),(935,31998188174),(943,16315023723140),(947,24206461151824),(951,6767926818665001),(952,13449243308645438),(953,13449243307596862),(954,32805065412),(959,17626477227246),(960,17626477227198),(961,17626477223102),(962,17626476174526),(963,17557085609150),(981,7894720860140049),(982,13273313110947896),(983,203559),(984,153357),(985,30646815371),(986,208749),(987,310076433066994231655051324),(988,2069500231590309035551),(989,203529),(990,5280754788997532676),(992,201485),(994,1155123526658519496760),(996,199439),(997,207631),(999,15416289734700),(1001,28506688165),(1002,6795940444041689148),(1004,9024748673381010),(1005,17626477223095),(1007,25550734906),(1008,15421648726624),(1011,201509),(1012,6838846670840452),(1013,2364575797764532493865),(1016,195413),(1018,23381431069204),(1019,195405),(1021,161567),(1022,55915653),(1024,66940575),(1027,211759),(1028,2292234987866716216),(1030,25144671889),(1031,16247379041997),(1032,8951425245180533),(1033,28494080647),(1034,53818516),(1035,65894548),(1036,49888918),(1037,211771),(1039,1182846133996286138906),(1040,31854774933),(1041,12393708110519885),(1042,16449638322343),(1043,3754221039612924550),(1044,115401),(1045,67224265),(1046,208751),(1050,67224209),(1051,6556823552086183),(1054,203589),(1055,27295045803),(1056,208709),(1057,32528492181),(1058,14311925762056),(1060,217929),(1061,16243074091053),(1062,3848456388406383237649),(1063,67486361),(1065,17626474052795),(1066,850138490570293909512),(1067,2197725383172376240648),(1068,41757838),(1072,208721),(1073,13420731613713),(1074,13238136269205017),(1075,49888921),(1077,13149490731179),(1078,7444245549811274778),(1079,17556543210159),(1080,11757019067589134),(1081,25549422234),(1082,199535),(1083,208745),(1084,215929),(1088,1903118678502233612815),(1089,22279223282185),(1090,15147331818117),(1091,30252828305),(1093,11839102801951),(1094,51730597),(1095,3026854291268021006865),(1096,6777820214174445081),(1099,203625),(1100,17626477198519),(1102,13449243308358715),(1106,6874167943152158),(1107,3356812040319299116),(1108,3483511790052077576),(1110,4406374609231892),(1111,59093200),(1112,16863704746628),(1113,56966798),(1114,199467),(1115,27432946341),(1116,25009673871),(1117,26267918594622),(1119,6836922120737924),(1122,8635318493599909),(1123,2143575159334322085929),(1124,6874167135748672),(1127,6146716136868451396),(1133,13421535871553),(1135,59085457),(1145,2292234983697578031),(1157,34288006815),(1166,34426680991),(1186,2851421384130754590),(1195,13421542163009),(1196,23129574020),(1197,51728549),(1200,6766276613567040),(1272,2309849960702910756523),(1300,6849983638754591291),(1320,3826100923738925065),(1369,17557205645996),(1377,7187524173726239),(1380,31733161677),(1381,7469964999063636),(1403,6415121025106489),(1424,6849983639559897645),(1464,17626474052791),(1472,15414409109624),(1482,4041145122525855784),(1570,16245767606917),(1588,2069753493726794387496),(1589,17480550772833),(1602,9024747865200287),(1603,9436912354597380),(1606,7047339143139972),(1626,7050432593597062),(1632,29579621509),(1637,203557),(1638,31317905573),(1666,17551302691985),(1668,1903479536090854473231),(1695,12523619512857),(1743,34279889606),(1793,7895482424924689),(1795,21915271711),(1819,17484862259838),(1821,48053902),(1822,33201667738),(1823,4582917037943971372),(1824,7472303601647656),(1825,3357093515296004127),(1826,3104045583056256025),(1827,31317904009),(1829,3103834476823723544),(1834,6803665795765396),(1841,59078810),(1853,13837355266710),(1857,4185825808144715817),(1862,17626474054327),(1863,55937177),(1874,14595412521561),(1878,9024754719489166),(1893,2365369278208000687145),(1894,41759374),(1896,16385488820878),(1897,28507736741),(1898,13449243309407287),(1899,6836922121267857),(1901,2180251026703606110732),(1922,3393192548852849190),(1932,4258307129145063480),(1942,4403830242407389756),(1944,4403689497001494540),(1945,59091651),(1946,1921998826287383482940),(1999,2364936086705936310319),(2012,31854514341),(2014,6904026972940187708),(2021,11565311006345),(2041,1921997983236976038409),(2055,7892857119333927),(2060,12393711870980176),(2074,15419375165471),(2082,7331291516149805),(2105,13288259746872),(2108,2365369490687534592009),(2126,53839505),(2142,12527377613369),(2159,10280714513697284),(2163,13218607067193),(2164,3970641080187719812),(2165,15418974085240),(2166,2688657583737434167),(2168,16247379040956),(2169,3842391033268749),(2170,12815647311419435),(2172,6849983638754591277),(2173,9472100768192556),(2175,27836912270),(2176,1206236493492571726492822),(2177,3844293036322930321),(2179,13837351070856),(2180,13353362459780),(2181,199463),(2183,67224280),(2185,27824827531),(2186,4620001234596682276),(2188,15146779488391),(2189,16313948932740),(2190,67224217),(2192,1848138741480274825225),(2195,34276210354),(2196,6777926182836940856),(2197,2365785162033944954018),(2198,7155734524663464994),(2200,16317171194027),(2204,16384415342282),(2206,8530729728574626),(2207,59078317),(2208,16311526185131),(2210,11440149518095364),(2212,59078843),(2214,207629),(2215,187149),(2216,12847524401648644),(2217,13449174320438815),(2218,7188073526886969),(2219,17548748608671),(2220,13449243307570735),(2221,8388132652801695),(2222,30645766788),(2223,7047339142091398),(2224,6777926045398510136),(2227,34426678959),(2229,2310319755110411801),(2230,21237871121),(2231,67224269),(2232,34139075191),(2234,20080191621636),(2235,20080191621645),(2236,2310249386641485844),(2237,53835930),(2238,29578589855),(2240,6147422235541944380),(2241,34418833615),(2242,21246320760),(2243,19359874585),(2244,16103756617349),(2245,8949356814462480),(2247,15102904762413136),(2248,21238956569),(2249,1921456566119264700936),(2251,48589976),(2252,16105367754375),(2253,33736451730),(2254,21246320764),(2255,9434640316897796),(2256,15414409109600),(2258,20438904929),(2259,17475185998945),(2260,20438893087),(2262,32946890917),(2264,14039194287633),(2265,14040019574860),(2266,153381),(2267,8950600209580616),(2268,207685),(2269,605636407631978352910398),(2271,15696548432533),(2272,28494080651),(2273,4583549398872554592),(2278,150285),(2279,19359908377),(2280,2364611967298905595437),(2281,2310249382204698132),(2282,66962125),(2283,29578589844),(2285,59081361),(2286,14250881662618),(2287,34418825873),(2289,17626469597855),(2290,34284602015),(2291,34276195993),(2292,45173385),(2296,185097),(2297,496791068624948602080260),(2298,29577264788),(2300,25953123987),(2301,7262020655424030),(2302,3811562971042307414575),(2303,25550470798),(2304,25945455632),(2305,605636407174237379394619),(2306,30254930577),(2308,185125),(2309,10316250283544616),(2310,34290107067),(2311,12526297574425),(2312,8951415983895157),(2313,6849983638758520891),(2314,2365785303046307806370),(2315,1922197201079376878724),(2317,15212555105962),(2318,57768123),(2319,28639065753),(2320,20432601631),(2323,24469106206),(2325,619868877208692882990193168),(2326,4620674419198098594),(2327,4403688947245676556),(2328,34125181025),(2329,21240267294),(2330,67224277),(2331,31854776485),(2332,26267917517371),(2333,16448965138603),(2334,7894104549644843),(2335,32126884011),(2336,11978411898423),(2337,25952611480),(2339,4618312379886754341),(2340,17556679805063),(2341,6063264265689127),(2342,2365368574519478876717),(2343,12393711870976073),(2345,6886012574018337839),(2346,30252806801),(2348,32123213455),(2349,10280714513697293),(2350,2003297547340237325),(2351,7894516610652185),(2352,62215823),(2353,10280714513697289),(2354,1804118820294498826),(2358,10351839440555529),(2359,20218434833935),(2360,12674015933009960),(2361,6489025786398395913),(2362,10492441772709391),(2363,16447352950406),(2364,10312046829900804),(2365,16035036089990),(2366,12530342776457),(2367,15828877659785),(2368,7048441743351945),(2369,2346778490001213915182),(2370,4041356228758388782),(2371,4583550495292162606),(2372,12814753958238252),(2373,12530342776463),(2374,16448428265639),(2375,10492439491008010),(2376,1958964517782580133918),(2377,16036111405223),(2378,4582425771145514654),(2379,59087513),(2380,3356741605425482884),(2381,10317281478887464),(2382,13420730565151),(2390,605636461217432907840571),(2391,31733160643),(2392,28505322057),(2395,15146256012461),(2396,5921439236297348),(2397,31253),(2398,56732355),(2399,605636534121101682309176),(2401,27287956622),(2402,25953123993),(2403,4620674413153048202),(2404,6062590115480108),(2405,48062111),(2406,32002907853),(2407,6886012574018330143),(2408,3970500136135654074),(2409,15489849441934),(2410,5569595510391320),(2411,1182847685960446284344),(2412,2292234983700726331),(2413,34290362002),(2415,53835963),(2417,27836912239),(2418,7048441742037636),(2419,30106263617),(2421,14587881891905),(2423,6849983638756688443),(2424,57768075),(2425,28504549952),(2426,3609645968695243281),(2427,15491464519313),(2432,5660923447027194394),(2433,64072345),(2434,12006684052715055),(2435,96277),(2436,55933081),(2437,605636534014242895994942),(2438,27824827537),(2440,13378874284209709),(2441,13449243308357151),(2444,59091661),(2445,1155123525211240034841),(2446,2364575938502021897773),(2447,30098652737),(2448,17626474054331),(2450,14179597565455),(2451,1737314577728799792685),(2452,1155105052590593053196),(2453,8811377389573274),(2454,59081369),(2455,4583551325958077983),(2457,6849983777409644604),(2458,59091649),(2459,65910972),(2460,59093197),(2463,7931144065528337),(2465,6132957785691273),(2466,30645766805),(2467,14595962014396),(2468,4583550490847247903),(2469,4403824734101592593),(2470,3507191623460580272700),(2471,6777925769841639991),(2472,66962065),(2473,8950049647425088),(2474,59091601),(2475,2688657583881115733),(2479,13213483679257),(2481,28642218649),(2482,23384653361749),(2485,11407241090701833),(2487,7085346250894481),(2488,57775804),(2489,31729202833),(2490,26751087758),(2491,9981401530911),(2493,600867545352616945155127),(2494,17273598859435),(2495,24467505721),(2496,17686321254552),(2497,49888910),(2498,2198916836731160961162),(2500,5444222898795205134),(2502,30249678495),(2503,34284612289),(2504,49361541),(2505,33612203679),(2506,17273598334602),(2507,9293627406424585),(2512,34125181537),(2514,12805221734031),(2517,55933067),(2518,3842390093744653),(2519,16386830994574),(2520,2364720687567690043964),(2521,15418972512280),(2522,30115183760),(2525,30256766657),(2528,17274131786894),(2530,8952243034583568),(2531,25281507977),(2532,13766481745545),(2533,15418978271790),(2535,30115987585),(2536,34418827417),(2538,2365441265849369393197),(2539,49901215),(2541,59089049),(2543,1182883748497923013679),(2544,59087553),(2545,59085505),(2548,20080727443981),(2549,24869412489),(2550,61167781),(2551,2364576433708547995689),(2553,28491966992),(2555,21237891601),(2556,970258182476773200905),(2559,55674485),(2560,14589767248414),(2561,34271477401),(2563,7472852004801054),(2564,28672830777876),(2566,3139554447039866873872),(2567,4583548433707888656),(2568,34276208303),(2569,2365477294646656792623),(2570,8318177032639689),(2572,7507624616862340),(2573,7226149641728657),(2575,3483512069511215146),(2576,9022685866682424)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31553,get4 s31553 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31553 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd595cd4d1d2f65164a3f28fa46a9a3a13e5b296da21496f54cfe16e21ba13d4ceca3e91aa68e84f9b9a6eb88526f44b2f38f8e862cb53376fa826a5fd533394897e14cbd6aa38296b1364ce866d98d926db532b3599ab10aed0ba4ac80960ae424f78e824e78d53271de9da94c8cfe2282531f7f39e56127a08d3aecd3625444df2e484de3ae531b4c6949603b95414c6c0e603898ad39fc76e1de9b391e9cd66272818a39f471b3828cca3db41d31e9a3ba07487190ebc3ae7635313302a1754c0d3021ce9b394a7e6924a798454c2c1222a3c1ba44c43c30f08a8e35b53031cd87466834b6b1149b3a0ed98a90cae51a0f8a516393832a2da8efd1bac9361ba4faf00a8fad438caea3828a75264ce422644f5b1908f5a9a74faf244a1d123fc8fe4384f5339086422644a9f2718a9d264cb862644eb3a0097b1362c7ee36e4d87311a5112a0c4a23ac49eb1fb8a8101bc06e27a416f04e816d171cf2e171461b2e186192f6caea2f64d77102a4e531fc8463614b4b01a8f511f2c9423eb433b1f28339262c03a2624917283891522dcb4a22d4c3f3628d7e365812230f49933cc89911c4cb861c449071028905267c99e35d461b3cc8619221cc52221424f31f824d052cb66052438703683854bfc8b27f952fb1fb82694bdd45e4bcc19250b52e319695bd396c9861428e594b7c6425e44d873038c3236151ef211884a47b52cf836a06e13f9ef1490c1222879179368d2ce490454b1528da106ccdc285441ab06a81b14b6da3a6d583b663952d742582754b4da366d383b663752cf18f86526284dab2b989c236a52332e492314b2c85284f52bf1d5875a5e152bb1d0875a5f448672c788654a7c7561d697811d3c7561d39a054a5c74e1d09b39361cd86212a2b60484f938509fc20ffa045267c7561d09a0d239c75635988e6267a4a5068cf92068528f5f088525f14adba0397a127fc9fe38a40d32b6801e03450e71f290e529de30229d527736588d549cd4f25208f3e22e81e256381967c752672149801496d23a36f9215494c0b63e8524f1f190a5492cf0a3c18ad69e05247614827626b52435a0863a57e523f8079a7548dc8b2462523328ba56d284cb1e0448a112ccce462cc52272789515017d40e502805d47cce8e3a29c6147bc9ba04851eb642a2ad477c35654551d7359828946ecb8e2fa51ab46a91ba7f184be77e51bb12d84ba79351ab7a09ffe12ca155469c63a5934fbb0ffa02d26bdd8e7f5841685841b306e8a1e44c8fba06c90b22b489ae2d98b3e0bf808a08a519b625919a469471736587153eec7160df837616781ba28685921668dae42c829e0a186824d091aa35e99260d7921d35ecfba81d8d7a1279fb11c5c1ba28789b21c58b669ba41b306e805e90ba58606c51ab21fa1cd36ec87e59b8dba6af51a763098be3c898c9466cf3a3c998f919fd8926258f22626410f19f810d462c0ae327a3e544cc84a44c517b211884a26a81212a2cb822a2513321189ae0484d873678122361512b44aa65e5e0876e61149af28789ad44ae65e5f351133a384521db86b68ac50bf12184823018f65188d18a1884eb30508eb29f450bb02392b1428c0e65c9508f7cfa1a541dd4925c7833e0d395ea88e989140ec6e68cd86f100fc03e44c50172d0a66d3fecc02305a4293bdcb623bd89b93fccfd20b78ff93ecce0a29f4fab1d3a6f53c3cb863a18f1e1968d9338f8e0a3eaa2c1268cd922688f0e0d6833e5fb4f0f3648356268416f12e816d2a0cf0e57b8fb1155c5562a0995d3eecd7a12b84ba7e14fb3194863a5a149a336489a20d7834251f49a3553834651c455315480b6268821e3e84faf316807a2154fa305381dd3c3cf0e57c95ee57f4f0f3c3989e19398c13c3c63e57b98a523dcdb637088f51d4c7521d5875a5de475368b87526024f033c38dbe3c04f9b55d9c0a06198093d4cc52105a1bd3becd0a13c845d028c40a13c80a13bbdc423c79c3d028c0660284edb16b82f93afc5ae0ae4e930c582f9394c33e58d464779f820676c45db2d88b4289c8bd50eee4820ee97910a5d6366188646677403f3a48e9a39482967468cba0f9803e0a885d90eec7621da99dd08ecebe745411b1e89d1a19d811a3ec83ba08e87fa0ae4ec70a3a6dd3afcebe81244ef13b84fe8144ebf1059f650cec29e06d83393aec9fe407454f153a7493ade1f605e45571968a82583442310885553ace36a9474eaf0248ebd3a8cc520ff8e833278cd536cc2b204b4c6336c8c626359bdd273c8ae2734e7764e8e0a64c4b270d783522c9974139cc89e33549eb07f89e9265c1f626549eb24d89e9396cca69378a8e35c4e2793188b29054dbb1949895295ca569954db371b8c623c88f166f84a8b2b98a89360dc263cd9c19348cba28744cb32b38efa26a4c433109e6e863893e8644c6398f9c6d310cc42868893a7a54c4324d894279f4be75698f1e56a4bb370f8f326ea4ac73f09b2127ec6da4f840fb019820a03e499702c8995) (ReplayFast.packedGroup 6 0x6cc60a28aa05a7f5849e0fe9851045d30a0be934276b40f728f810204580f61fb859a4d340f728f810204587ee1f781b207a83120a983663f18f760a182a61c58a4e07a859a088821a0ca9e5e0bea152763a05a0199dae02b92d203d89c24fe41b3766859a1fb8299045c1160a78786004a61a42c9a1a6f99b6a6ef8d6685c82f6824859242e4117045859e1f74117045859e166943d045c5ee42c8b562ae8ad26868b3a6d0811651298bd040ca3e06ca59606c810228f8576159839614da1261cd81cd0e5c56615b857676681ce0a6cda24ce41cf6ea954e649816279741b328f810206c87860b79ca667d81ce0a6899e849839655f9536568810a5158426824854211b849239f9e5e0bea16e3018a56250a37e84f44273a3a126114a4be16194a6194a0e2205860a417a05a17084f23b843970a6899e67d835604296d65a4970a3a383961098ebe1619172307439705f93be0e596e50a6d9f606c87866f99baa6da954e1db8e8e0a696ae14584466e5936203989de1619d8e854992645c84363739095145c17e6ef93be0e5c7a62a88395111d54e109ca0e1aa429b1db8e8e1e182de16e9bce6f78b8244e91c2162a69a6f841cf28f810271d81b31f7858e16581b29d2a516824a05a67d8b6a925995906cdf1e42ca7060a68d464ea9471040ca3e04087868b387d2158a126365940a07381b2109873a6dd89ca6de442768d89ca25f41cf6ea9bbe27281b1040ca3e0408132a018ad61a79aba15b934d040ca3e0738102292a1524ef9275040ca5e4c488f605f889e04093e24c085ae0d5953654a863e8388816417900e1118d561458586109451754aa5163f594a5111c51214584520ed844652945af5a485ae161a74a307e63a58945af5a0a5163f595f9040c89e0738a5e4c488f63b482de433828616e873216b81023708dae307a15285b957e24f9e5d040c1021619cf6109e74a109a825040e516a098fa21a18101307cdc21aad3be85445af68d92ee4b994ee6819a4668f89ca8548dc23738dd685ca16e8588c463408c9a35b915644ba25a3338e022ba8f59073ca5e4c488f636581c607385ae30793e21aa835654d9472161a4be9d2a6391aad6d61aaa152373970685b8d3658985863afc12e57e92727634c1f0b7828616ea68e84f92ca3b6a8260de832a0fb842a1098c1e3af4edb0df849230a8ed94b2da3668a885269145af50d92ea15193e20a185ad23dca5e7c79d9a42ca7064f88aba2b48ad60a688f63bd8a4a506a15249dd57e56289c255a4ef73658ef63bf48f77c79276506952a515863e8389472109844281688f64b2547354a94a6512c3de3f5541b0d5818a5b953135539b6a506943e161a74a4c4543f6d09a1a9458fd662f543736581ce0da8b621508efea098e4e0fb45af88981ce0da85ae2cfa3e9506df1e4eac1f279752cb142a1714a5e7628584e7f34784912cedbaa4ea93ae6e5878a9a392c91cdd2966e187366d747df1f7a1262678b3a39f9a19111c3f2111844210c84268589d8e7f5a05a314a4c69048ea1502d54e54d873a53b53e368694ee0d596454efc20e7974b3b6e19b5e1d79a5128fcb3a28f5397510969e03a95f1428d0a257280ea56c538757389de572419750d819651350a303890a14ded37a684818206595494ded4725f9818a5dd536304b931a763534f27a933b1a4a0e14ccc452589531342ea09144adc4203c9c6940fdb4e03c9b5928fd03e88e906a414a46a9a3a13e28f933a4cc4a3f91aa68e84fa23a28f934e0d5935d42eda1a114992540fd7ae4da9b212ced03e2ce8b9688e905641aa21e8c18b0a9a3a13e42e85760789f1e4e1833e54593e2214939542ed0568878b0a9a3a13e2e58bde41aa23a4de928e15da13e4d785964c48dd604ba126858a7621db97792ced03e15d97ae44aa1261fa859e223d36219d8bfa16385962238b3a625488f223a68e84f940e502488f0a39c9e7298b1e040888e88383e642ea7dd49cd45603a96c540fd03e4ef88ba88e906a8878ab643781e27c793860cf93e203c92714f8d4ea06595794e1d3ca34593854efcb9688e905641aa21e9c7a68e2ad8bde84f935e3708f0a4c4c596208812e83882ae763503f40f931216793614c4d03e576983e4c497be193a4868385313746a822365859e5e0981e07893e251f503f04693124ef82d65069c3a7199b5a1d8a1261ea9a4a40f858e671541b4c4940f03c9aed502dc3a717885270653e74f9959a03c957d4f9c18267d5313984827b09e93114f8c18a7c74a3f0d08a3d4ced3ce0cf93e24ce95514f8c0f209a9545499d81249998314a3d28e5f2534f4d3951621494754f3d6a203c96b128fc34a4f2826a28f53cb51680f251252cb4b29bcd4efdb7603c9b814e6c68a838539703c956d4e1d63e03c96494dfc49e797537b606983a21498094ddc7fa816536b03c826a4da53734da80f2875536b55f834a6ea53634d880f25c0536355f833e5b5535f57395d621495c94d6dbaa03c9bdd4d3d47a)) (q (ReplayFast.packedGroup 6 0x79781ce7f580660598f866658b4a371a16103ec08684f802a2279e5e85b80fa23688d202488760bd82da10d92b501cc1423419f5e35080728a842db858a16e8549e5e7f583968169c9e72982da7c7821a10a852e38da51695c828e00743970ff8ea2904a7d10b6c4ba01d8c4607d816e04f83fe4dda17103ee16e00a808684f9e5e0b680fa125911903ec08684f9e5e00a82da324809e2019d8e2279c9e72980fa85488ce8588c460e59f1e370a172116a092241a05a10792b5116c4c2148814e0b34397021a13e324809e797806600a889e18b8f863dda72e0fca2b903ec08684f9e5e00a82da324809e7638066227820a24f817a3e18f768ae83f210780fa02ba0590b6dfd612e889e0b6a152233a16226b8dc292ea1710b6dfd612e8c5e7638066082893e04f817a85c8f86665a1be36d89ad021c39602182da85b844732183d313686310b6c396021802a2279e5e0bd82da85488e285883d2109c4968f443d31f2a3724518d86370a1710b6c3d212584ae18c9c8e8248c0685882b67c7813a0b643d31f2a3724518c5a01ea512050813a85ca0927c783c7130a4b10e5de5e00a80860e5a16e7f581ce0f1849e824a4c23719f1e85882220b6c1f60b643c7797802a021839685b81ce7f58c6a227807a24e822101ec07a8a288550e5dfd601e889e0bd87ca12ea37242091463e3817a05d814204ea0927c783960efc20e854439723885528588d8685c408700a80860e58dce136884e9f688ed0e5c0867639e5e01e802a227a16e31689421f2a37242091363e3832a12584ae82483b28168396858840a3a0439731e843a0d9c3aa02582f90cac20605e40877639e5e00a889e7f58c6a021a16e07380bf02f8223373a15102fc20a24ea4c9021dfd6763807a25087ca12e808642089ae0fe8f8e816862e1609f1d029c21e049402b797802a0298dc637381ce858a15217ea13e0b681ea00a9e5e0298dce8548366371a1620738dae03d807a0b688a631381f627588567c79bf6420a4c202f8f8e8249fd61278175029c02a79780f62f1a16e088a1520898dd63708a4a858a17234080be7f584ba0caa13e024845a04b991a65a858616584420299926155a0e102fc436023812602f80b626e83932cfa6e10cade5e9d684120fca0e20a1e78e04b422385b89be0d9822207a85920869f1e04e82868588dde1fea05a0b6a13e45b9fd60ff816d0b6c8a60b6428736d8876723a17284f9fd601e8c5a12e813d088c36685b8222858820e55788a684f916e024845a7f5812e12e858653242230d98db621da17284f807a316820e04f849612e9c8e7f5413f05ea29e944402b7979c9e7299d8e04fa16e3718dce073a16285488b20828286164859a15e82da84f916e21ba2367f592462e7802a12782210b6c93a313a4c90a1dd8e373a1520828dc685888b236ba1727279ca6557893a0a1a13e2e7916e88d9fd626b802a92e949a125849e15b82230b3a09104fdd8e03d8bc60e4a1523758dc2858a17204f898229281ea164859a0889f1e04e823684f916e0ca423731189429fc413f340a1623268c4676380f67269ca20e5a13e45b9fd626b84ba1a9a1e634fa4ba3f28fda3f78b7a24ca49e2bc88a243a90ee43d90fe35a8d7233485c238f8e86399a2a62a990da08d813e0b643973408c9a311806625088ae9b593c241ca37220f90ea451913635a8d3a3358cce38f8b7e1068dfe0ef4393082893e0e4955e164859a66198ce12e84ae7f5a0920eca05a102a7da858439324f820a01988b222aa16284f8db645ba1727f58d0212e8c5e3ad41cf050813a073a0910d9c93e24ea16e17ea13d0cadfd612e92450bdc93e250a152234a13d0a8cdce30841b328a8309045e09212b9e5d03dc0f68a48115029c5e20fc80a60a883d2226a05a035844a10da1627f583c63f98fce0e4411704580f6134811603d82f62c3859606c42f704580f60bd9baa0ba9bde0ca90ce16e8cda1cc9bce6f98b826f88e8645d84769a6432b6f79b425ab864e4e642f7045810a0a6939906ce58a1a3411703d81b2045429b59a863e69d428724f893a4cf41175eb81164d692fa6c8427b28a82f9073e4c27c741b303d859e045c1161f0857606c81ce849935a1d69129073c566139869a14d853a147852a7c7a172824a05a0518d0a3298466402905a35c8186261957e534a152373a16e34d959d06cc11615d89a20ba85ba09e411707381161cc89a20ba85ba06c8c4a875936a5fb984660b8a9661041b307389a20ba85ba06c8586875936a60397625fb97be60b98421908d361c441b307381164dc81b1073c5965eb888e07397ae4f99f1e945a05a4b480f262583b640f41cf5e09a3603c9a4906cd7325e09c9e72987e65ef83b6816904a0338ab631c4117849811606c801a4a78f726f941b31d29359045d7825fb929e1d1801a5ef41031f58d9a49240f728f82de731810215e8a3e04080f6045829e42c9032164859a08687be7639e5e0bea09206ca0e20ab96464cc9691) (ReplayFast.packedGroup 6 0x19b814a3bf83062ad880623a4283375812605382821b883929c245fb45e874a0db812605da7961e983b61ef89d627985fa33b8ce6235866e3ed9b491efcbb270e47a778381f67b3474b063893e21d9e5677c9cbe7749e0e3408749194cdd61db9fc2811a7961aa849202d865275e44930df917a3e8814e075828233b8ce6245a2563184283318924e0a084911dbe52693d803a9638c61063c18e24f8936791474b0fe8e591cecfa207589aa2b486c513bc4ee814a02213f9ecd1cde14a82084fe13c9f0a160a04513bc73613b84f27c54737823850a7b6471f68c94ea2759a351c5e0821289fc11b8dc0617e89e62749c2d1aae14a1429f09117c45e2f98f323c995ad08dc13a07b82351a6e36e70746530fe8175190dc566f08f3671345fb6fe9bfe3cb9c0116ec94278345af2958879155cb4297845531258485152d11a189453b53e94f63c694ed145d6a25b58f365b7446745f90b105ac03a122412705a812508fcb4608f445f55695563c59551116c6e237d85dd0e2cd1a32e85490dbc38a0db417705d98be05d98c63cb98c10f0cca60f0444b2eb81e1108cac22d68efd0f4d2b618941c30708c610efc7ce5b843af8db9b950e2ceee3cd8f2a711436f6ec9bb63c69ba90bdd49e51380ee55841e772f9d822509d7503ee78aa0795a5020c0fa7629cf20209d45073cc26694a50a693417b3928efd05dc07663c8f3663f41734c695f105ac16a5698f3a567416b3cc8f36566412755595523cb954d045ceaa02040fb7608eaa76240bf9419a2101dcf323ce98f501ccd3656b402b2e882cd007c01e36b802a249a16e02fa1623119e5e01d80fa0fc8126763811625c8c9211f8e329a2849601ca091049c0fa0fc807600a801e85b80be8589e5e2498066102841a816a0e215683b21089f1e824a12612b990e3d8a4e903ec07600a801e85b80be8588c4624980fa76387fa10d808e8168c9e3708972324847e38c84968248d060798d427c7914208680b644b8e7204940fb85b80be8589e5e311806603ea05a045a15204fc20a48d4117370801d03ec01e85b80be8589e5e01d841e15683b27c7a09205181ee08d82f501dc0be858801e7f5807626b83fe4dd407700a801e85b9e5e01d84ba249a7d23f6a29a05e8dc20ef40bf36d801f00a892685c801e03e8446763817285880be816840a79781ce01981167c7a4c2a0989ce936a13e3f989623e0a1520828169045c06607b813d02fc172858801e03e844676384da107847e797a13e9d881ce31380bd03ec01e7f580fa0459f1e930a48d045dfd605ca162045a05a0ff801e85c802a249a4de3f98f8279781ce01d8389045dfd603ea48e045801e00a851a04dc5ca055a2f503edfd600a892605ca162314813682480fa81683fe79783d28e6a4b503ec01e05d9d8e85c8d0a045802a249842a61484128389e5e07383d23df916a11e845e7c784e613e80fa945417700a89262d2836e3f641377f581728588c52045801e85ca4c27c7813681683fe9378fe63f3a4b679741377f5a16200a892614685ca797813601d81763e199968ba436f8a6844905ccdc600741170078d4e00a401f0078116125a3d20db4117007849685ca16e0eb8116763a16e00a89260eca05a9f6a162311840a05c9e5e01984661169f1e07b813a04f4467019840a2e6895e3e9a152227820a462445b7279ca611643af007836f85b9fd60b6c4ba797417376382da84f401f85ca16e00a892605ca162361913e450916a41e83ae0db9d8e007a05a119a0923be8142797446710d8e321308c8e324a17684f896628a9f5d007c08e10d9c9e72983b202ea09211e9f1e0868e3614ba572049a4fa0a38b1e007436f0eba17200a892636191468a6914241e912e44fa2167279ca6441a13e119a05a1028d760dba4de85484e6a0985067c7895625784c284989fa9d2446700a89260eca092797814201981750ebc3ae85c444b79783d301da33d0ebc02a2498d8645099967f5a2ee797417385b81720eb9e5e85c802a24980660f4843a130999905ce16e85c802a2499fd6797807605c83d3824814205d8f7e45a847a9479f1e160a82505cc02a85ca16e05c9d8e797832a81683d27c78996375a1510f4c44a08680b61488fa2222812637598890cac44a32d851a93f41737f58c5e797832a05ca0590cac06a00a89260fea4c63f6a29a0ca41737f585827c7813a07b8b7104fe4de2488169001cc46361813e45180068a681710bdd2b684f40a702d80a50b6e7624418896938422301aa4f22d240fb182a12503dcfde43ba4e1021d11a23b402b021a13e03e8c8208883d2021a13e03e8c827979fd600a8496127a262824402b021a13e0888876858802a234a15203e8eae2e7809221080f63149e5e01d81ce0b68f86665a1be0ffa05a0de80ba1c742db05989e205d4223021a13e08880fa1369119088c0fa00a9e5e763889e0bd82da08282210bddfd6763849e36ba09285ca4c23719f1e85889ae3148c9a9cba3e233542db))) (q (q (ReplayFast.packedGroup 6 0xf9801a8cc42b3003801e19b852613d801e00381760ef8dc236d8f9219b85263188d96155859209d8b460be91aa05282b21a445570499252148c7a614181f6145df0e0ff9ead141ddf20ff9e4d0efc66e14983be13dc586166827691fa4b2147a79610ecc620498d9647a818a060937a1f486410efcdb608e8175052c14a1c743171c5a1450b2c50e13da08d089c2267f19cfa1069fa9089c226103841275f4227834841675341e7856a08613f9f0d067c1fa0808001052c4060ff9fa9035c1f20819cdd032d8ea6398f1663840730329e0d003c07200380cf165858e09e40a77959e1a13f9dd100bc3e20f78c0200983a9003c072007802e003841e161859a0298c621618a7210e8dde166841e10d83762ef82b60f2a79e2ad8ad62b38ef203389ba0358a4a23c809e769a21229540cf0f2843210d917249382ca26840a709da796049822605880977959e0e13c9e19003c02e01c801e067800e318408313a808216ea04d003c59213083760038dd631e917a916a7961cd80960efa525025c1269e584ee05282fa0c180960838226201818e794400f37784222ef859213081769e58126029874a07983be93e80ce00387ca29280e22c7851623283150efd0163ed43172ef80ce0038a4a2c7869278c8ede27a96b1079c5fa141a515029c12605d84ee0be80960c582264ad9e5a07980a69f58eea78c881297942271ef83626eb8f2e6ec41e702081e60819e0d067c27a01c410324e9e5100bc072007802e318408313a81e6102a1562509e4d00bc56615b802e14a819d00bc7c20ef856615b801e15e81760898102268a7da8f4847e4ac9d1e007802e025902e3bf8e4a177a35a020422714d819f3c18a2a40b411761e98763cb987d020c4ea020819e102a1568579f5a045a0c5067e04e8159f56045a02901cc01e067866e01c82261638396318447311c84167619cde1439d7111cdfce7ab850e7ef4397161858e164839611ca58e141c5563ed447341b83de0f8847231c8c0292443970e5850508ec76e08e450705da79604985067b381f278345071ce83fe856850a7c3439705d81260be83961db9e0e0819d150e5c14e9a180b6022a5724938ed9089c19e01c866e09d89da0898596167839614183da0fb851e07380fa143845a1e3848607c81fa0029cbd141c27627686c61418282073450719b814e45c82761b181ce141845a20887929a187de19f4397089859e165819e09d91aa19b807229c8dde2d1a6420ad83ca0fb917212187ae2b386c6147a75e0e599f61988f2e9929771089c226318451f7c49dd212e9ead116dfbe84784ba79043ef0f783e200e86f50a0c0ca1ce84ba116422709d8b4e06791aa19b807229c8dde1088b469e5822616683ca2ad8ace393828226e839629286c610a83ee23c802600e848a0b38c06201428319b82b629c854e0538282493a6850e5c0ca26e8a4a227873a0e5845b859850a7c443cb3bf8c729be42b7429a6fa3c1428304982762d391aa19b82b645c8d1e0ba924e2958e2e875a45e3988206762422719b8b4609d85a208981761f986c641b83e232f8c7101cc66e1398522147851a159856e15d857a09d91aa1b18c9e05d83fe7f29fce7ab9df27ef8d0202c8ed635b91563d783ca17885f27e982820db816201c42830a08f0601284591b1c6c681343eb0ef852a3fe83e91dbc76e1f9c3fe1029cf9198c6625e247df1c7876e101840a454469b8db869a3c79c211f4cf3a60747cf314841694d8b491f2dd2a76184fe73740bf02fa50e6938f2a697476f7f19d7e0fea04913ae12e75d840a810432b1db832a81484ea823476f81fa12213ca03d003c00e0f88e4e3bd474b1088bbe5b88f0a2ad80cd1c7e04a7d9841280b45fb9458562115432b14184fa80842831f0a72a3c1419f375819e164859a167857a19b8a720a0a166851832a7c48c629e58b46142a526813432b7f29e5209d8b4e19b858208682b645ca04e7608c0634782ea0be83fa2958bca8df98de24ea1310a0c66e067859209d857a167859a375876e17e86c60a0874a0db8b4605da7961ef92da0ed8f2e6d44283375859209d85fa15e866e29c8b4e16782b645c8c0634782ea0be8a562f2a37e06387bd067cdd619b837e0a084e6148851e146856615d82760caa1668519e527c4a11e81381f604e898602c8ed60678bf10cad17a17e874a0db9d5a916812633b86e10a0c66e37582821638a7203089b20ca9f12859a14679481f626195110cac58e29c8dd603089b209d859617e871e9499d1a0ca471f17e874a1c786c603284ba1cedfce1429ead1b1de0e12e9f650cac0fa07386c677480ca07f9e0e0ca9cbd1b1c4ba07d9ead032de561429dd1030ca7245c814e1ce80c203289aa1b181e119bc4e24b54283375917a0df828209d8a721688cf233d8cea3188126916866e3bf8cb21b8865385185fb7f084ba792428316182827948dd6851849308381250a0c37e375917a1db865217e849200980b60328c620a08cee339a45a) (ReplayFast.packedGroup 6 0x93091ee1328072343837e373856e29ca7960f289b20208ab62b38a7a31b80c902cc00e01d84ca1688dc602c8175025cba28eb4073003807601c84ce321809615b8f66172409700380767dc8071023c03a8af407300380723538076023857a04d408f003807601c8d4e023856e04d408f01d800e9308dce02581c219f407300380763438dce132a4c23548c8208f859615b836e02f8072023808108fc00e01da4c2373809608f408f24e808d08fcc6219f859e070cf9214880f902cc076003a4c207080b1033c78e1e68485025cdc6003409391b800d01dc0920038076136859a91b40930038dce033859615ba7960258091033c00e01d84da321836501dc07616680cd05ec20205e40cf01d800e165858615b8dce09da08a025e796124809501dc07616780cd08edfc6793849e82142377efa07e1279e41033c0ce01d800e37385761638276822823a61d8236523423b0258bca08394a508dc9e227989d661b986a222987105ec20e77440cf00380763718dce15d859e0338f92208832a2f294ee083817901dc07605d800e371823a033a7d60be407713b80769e540b31459ecd01dc4ee0038dc6373857a02c9ece7b69f167ab9f0a7c38ca63428c520ff823601d8ed2466407735b915601d912e334423762f823652540b315e800e3738dc613b81c208f82820a1a0528569fce02c8c5201d88610a1c4ee0a1a0467f0a08285080b23428c522188f260f04287261828663b8bba23598de27798d90a1c9863ca8f3a2798bf2455912e3d78cde937a0490a0d4a63cd94ad08fc4ee62f949608da0467f0a08285080b231488623c8a14a34283c108dc9e227598b23a798b5070c57a0038dce3718f92070898614880ce08e8bca56282fa2358db1070e05285683fe7f34087070808505acc02301816a0f942331078632300a4fd07ddb221939669073c8ae08c9105070c1c279281ee7c241c308281fe77441b352994aa3cb94ad063d55603a9b9d035c0d677481fa72f417b1419e0d055c3a64ac8c068c4414b0849cbd04fcba2281403f1e8803d045c7fa746a4f9024e04682084f2852402b1a180cd003c116003841e06c400f045800e2e89592007866e146802a167859616386020fb827629c8b462d389760248dd6289a50219b838a276814a14781ce03e850e1ab845a01ec60a089402b045801e19b851a0038ba205e813e370807a161827629c8b4e31884220f282b600a8ab62b58ace055a201024cba20c2898a2d782cd01ec00e2e89592045801e19b851a05e813e28d814a2898dc2168839646680be189895601e8092972407b089807a182842e94a906e0f783e21bb82de1b6802630085ad052c0c63e8413f146959225d8dde29c854232e838a161801a0f84117045814a130800e2e8813e29c809e25e414b045800e0528596163847e189414b045800e2e89592007813e0528dc228d818e9e541b30f4800d063c44a13b414b25c809f324809e8ae8586385413f0038ba2159856e11f897a2d981b1045c00e2e8801e19b813e167859615d858e09d8a721b189763708dd607091aa073811699083be120413f0038ba204f8a26878413f007800e19b813e05e8ba20638dc228d814a16182761b1a796070c28290e9171052c01e16883960529199063cba2878417b0df8ba29578dd636d897625c8b622438a72161818e89e817a318418f31d81c104fc01e19b800e15b857a149813e3778a2605d814b08e8286033413f2e88dd687840cb04980ca27989d21909c523cc9bbd032c0ca6e389d66e541031a683ad033c71e052a0d20fd9fc5032cd823ce8f32707408f84da0421429f05021dd7a72f81f673740831aaa04501ec4728569f0e143a119003c0ca03380ca007800e36d8dc201e87fa107855a4ad808285080628519e4a7c2823684a408323b810202084f684b88b275d408323b808501ec0ca007800e36d8dc201e83f210d8432161859a15b8276020a142018a1468119e4a83380ae31184ae39b886282083c691f843a7c24083166858610d8db63708081021c1020ac84f5020c086020407b032801e0038db6370850212584c2164807a023813e850a146820a0460638e92853418f3278d063118e623aaa1ea44f914245a912e17f8cce7c2889e1b7413f04f92b6040413f0db8d9604f8125040c18e040a13104fc7be2759ba63ce9c31040c18e0404083318812636586e101ed2b623b80824668d9604fa142018a1468209e4a84a8c4e22b818e050807904fc23e84ba132791a04275d8c46019813d020c08213a450309e80c908fc2b2634408323b808208f84f76e29bfa3cd9c0108fc2b208fa1410acc8a622a9d7d08fc062102a045032c01e003823e165858e15d866e346848a00ea4ee163827619ba4b21478d1a15d848a91f8db646a859e16586c60ef80ca1e581161408459032c58e09d859e1658dc210f80ca0ac816279243bf08e814a9e39f950acc0ca27898f65ca98f908fc01e003866e1498d1a0ac8cba318823e161a51a)) (q (ReplayFast.packedGroup 6 0x41480667a8852a969a7b6890406702a81fe261957255b89f206481a242d402b0018dda3748dca3cf8f4a3c486fa019802a3978a2a11f825223b80ba01d80ca02c98c663098ca62e98ae2bf80cf2e18b2d02cc18e03a9b926e880b26e640cb0329c8262b88b222ba189032c0ea10680c502ec47e23b8a2a39782522f186fa07a857a02980ca02e80ce7cb84fe142a0a60eca061033c47e39780ce7d09f4a7ca8c561ba40cf11f84fe142850e03383b22d486be81740cf82b806e82740cb10680c633280ee5ac8b1a38640c76e49ba26e69b9e02fcb863828aea95f40bb6879a266889a1602ccb8602bcaea2cb40a76309866632826a359972228698b500ac0723d28dbe3728dd23768006019992600a85a1024e19a7fb8386128851a82940837ae9f420fe84a27b4851a7b9402b00a8082029809277684ba7d040a786684ba79c409307f9505020deba7fb9dfa7ff898607f893e5529da2551402b1398c9a0299496024802a14680b2314808202b9f3212e9dd502bc8b20828cd6771912602b8e11020d496631808207b9e767848d3622198b2227a52e05c40b302c9eb60829dc102cc08207b9df5024c09212784a2777808279d40a7105840a02480a60209ea61469ea1029df921468385024c0920209dc212b9ebd024ddf612b9ff1020c1fe26188b2552826e550407b63198c263298ba72089a62e19f79019c06601ccdda08a401f00784a21279e8d019c0063768dd236f8f3e3d28f121be80663978a2a11f825223b807601c807901dd496554955655695165508e3e3a18ae62e18719019cf4a00185a26498dda3748dca36f8f3e3c4806601d807b0849f3501dcf123d28f3e36f8dca3748dda64985a206780675259552555955a37889a638f851a47190f2019a1ae800806b128a0b1019c41a1058cca8b0a00e550951634d88ee2179545008e0ba78a84ba7e6401f80384ae78040073768dd23728dbe3cf8f4a2f18496159859213184d600780060088072525806a82c84167e6402f0e39515008df467cd9de27b0820a1059495001c4962f1800600884fe61994e607f81ee77d841679c402300894e613c802d008c0227cb820a7764023342837232680767cc9dd67ad8c4601981421058a822d287ce4a898c6632a4ba13e8fca38f8e8645d80de45a80222ff91c211885a637f8a5101dc8b20829dc21058c5203d8b4900bcbb65259552539955a359954a09b89b65508ab22b48ace2af8cca0349ed1007c4d6131859215984963768dd23728dbe2f1801e01aa0b27e6841600b406b01d814601c806a7fda19e0889e7901ac0aa01e9e027a1806a10588b23de8b4901ec146019862e3e38f6a430807a86ba002317893e3418d4101ec8b208889f624fa00d01ddf467cd9de27b081420828221007cdda3748dca36f8bc6001801e02a847a3ff999601d81fe07b9e7677d9e7210586a501dc47a4018f9605184fe2ea819a260a7b60d08195007cdda3748dca36f8f3e2f1807601e80827709dda10588b252394b2359801d020c06605081663e18f8e6658f6a43080827d09eba317893e94440832d288b27af893e27d407b7759eb67cb814208840773748dca01d820a7709dda77784163118c9a38940773768206775400700a800601d898601e9dea788841622c801d01ec06618b8f8e43089f227b88b224fa0ad01ddf92829807678740077ba9ee67b89dca24f800501cc1fe07b9e7900be0ba7bb9e2a82a816e7e6402b00a9e1e07f9dc900ac1ee0829ee1007d49a235949d003c01e002c00e00a800a14b802e086842a1fea4fe93e8cc20208dce01c8562318407314b81e2115815226a402f00a800a14b8582003802e0208dae01ca51605d807a31840730038dce020859a01c812501ec07a1d24083002800e00a852e031859e36b8dce165858e38da5163008c163308d5238a81e2077829e1e7825500bc02a00384da107a46d002c02a003808204d802e02e842a1fe844693ea4f600285a213281769e58c6202f81e61d2841218292cd002c02e00a813610aa4fa002800e11180ba0208116373858e02980ce0e8809204740a702e842a93da4fa1fe85a209d931e82280a6208867618482360cd8ed62f2a385029c17a09d843e0328539021c676047402f0038dce021800e0208136029802a37180b203e874a06c81261639d1a208802e08940fb03e8dce02140a7020800e3738596029413700a837a14c91ee15d813602e842a0fa8c6104dc576020800e37380a70218125024c67620e4083166802a00380b21678592371857a09d809204da79605d80a605a8081029c23a02980be032849e1059eda1f282ca93e860a08d41371678c6102fc0be7f340cb07992ce10684121f282324c780bf7ab84fe7e240b336b800d01dc13a088407301c820e0524073792820675e402b0038dae01c800e01d8d0e1328082321802a9908576121408393091ee343837e29ea45a31c846d00ac082003807601c84ca371857a1668b4600a8175020c0b201d800e) (ReplayFast.packedGroup 6 0xcdda9ed806a3cf8f4a3c486fa000859a46f915e4cd838e09a8ade5c897fa5fa809203340032e58dda9ed800636f8002078838e2f585da2ac8aae26a81d62d9a23101dd7fa03c9bb501cd31a01c406f4f395c5000cdda01a8dbe3cf8f4a3c486fa15b806e0e390524c68076000833e5f789d227797e296697e501cc69621fa5e63029d6901bc56e376a7b601a8f3e3d28f121be96ba5ad95f238f8e860e3905202496aa4cb9d4a2e18f6d01ac00636f8dda3748dca3cf8f4a3c48bb69ed8b9601a806e41482de02a8bd614d8aaa01c859a1648a1a06982fe0b38a2a1a580a63628d7a61499026629c7e03b9d65029d62a3628d7901ce7b601c95aa0d5971101cc06e02a85361cc838e0b790522e5a7b61be807202985860bf8d8a8e090260918816077906296683563389582a069515029c6fa02a853601c80a62e58bd62b7838e16883f2031835618f853653c920648094d6545952e2e187b654e91720aa82ae1148a7674f9d3a3818e0e3588d5d031c5361be817e02987322058356418858a41785c23568e8653c94d62399642563a59a56040a70d595a501ce7b659b406f9ed806e02e859a16480725c48342613407301c83425ec40734af86fa592970e577962a01c8d8a20540733a1905e41885c2162a59e59096ea04f96d901bc57a02e406b2e58dda9ed80063728dbe3cf8f4a3c48bb61be80de01a82de02a838e2f587322aa806e166859206982fe0b3824628a86960298072031865a2058d7a418a81267040c758096321958d7901cd93e01c9715029c6fa0298a9645d91d22318816195865a57d40a764f967201cc65a35e406f2e58bd62aca7b6414838e75280aa05f86fa01b807202983565b496fe0318e0a2e191a246c8d5a37c8a0a29b9afa21389fe25a88fe5bb40c71cc96fe382861a3d6969a1ed9689029c73251895161968e0a2058f5a418953216287b6186953d01cd5ae0d5971501be7b6414838e75280aa1cc86fa01b80722a5835659940739ed838e02a87324149d4a01b835659c406f1be95162a5945e196881641990f29f9a25101ac0de376a7b60018dd23728dbe3cf806e166858607885aa09b806a964834a0d580d20e3a59a4e195ce4d7887234da18501bc0de376a7b60018dd23cf8f4a3c486fa03180a646f838e09a8072579980a195806e03ba70275740a72f181e2168826e1379afa03c973a0299489031e7b61be8e3e03191be457a6ee0e38ade01c865601b8e7a46588c6205875656e978a3c3977d031e7b6078826e01a80c60d280a742880a5037cdda9ed80063cf8f1214d856e15e80aa01a80d2037834a0d595e5037e7b61be80c60d283560e3905275295d65728b863328b2d034c35696a40ab2e590322ae8bd501ae7b61be838e02a4067521834251740073768dbe3cf8f4a3c48006166856e0198069032cb869a6406b9ed80b201a95525fc833e5ac406b02ca7b6541806a5ae833e5fe406b9ed80b25418e3e414806a4de80ca0cf97f65f7802a5f98e860a240cb5ad963a5a796a63a191d502ccb964598bd5019c00615b859a3768dbe3cf86fa9ed8b96019838e01a8bd62ae90b202e80aa08481fa0d5834a7cd95d256e8d6657940672e58dda9ed800615b859a36f8f3e1be838e01a8bd62ae90b202e80aa0d5834a57495ba42b95e5001cdda3748f3e3d280060198b969ed822a1be838e4148bd62ae90b202e80aa02c80c70d5834a56c40bb02e83560d295dd02ed45a0d0948102cc6fa029800202a82020d5834a73a8cca57240ab4bd95160d0948a3c39485029c65616887261a587e27579d52332875101ac06a26d40673d28dda08a8066525a7b657c8b962f58aba42c833e5c840673768f123d28f3e36f8dd2001822a1be90522e5a7b60e38bd601d8ab22ae89b642c806600080b202480a602a40b302c9ce9019d37a73b9cea024806502cc38e080807502ad5526e689de6eb40a73a7a6722c680926e689d26f0409333280c6197969d01ec0a601e407309a971a5cd973a479972d01bc26a33295ca60298063c397fd01ac9b22ac8b3e2f540672f39a1d00ad7e65fe8d665dd40073768dd23728dbe3cf8f4a001802a0198e5e08a80aa11f88ee28aa7b6024806e195869601a406f1bea7b602482525288b962f58ab22ae89b642c806e01c9f3a7a78a6a7c9409302480e203a96c9024d56e03b945901cccca3e6807203890a206196bd01cd2f63c3957101bc8b2890406b83da1027bfa0fe01ba0e9019c02a0018dda3748dca36f8f4a019807202a806a16840834f2942d01acb969ed90522f58ab226d880a024808207f82f62618de286ba0021468069019c02a376806608a80ab4148b969ed8bd62ae90b202a834a42840ab52b94aa0649465019c02a0018dda3748dbe3d2841601c85a202a88b20198de27b0852a07f905255c956e064a5a651d40ab3d2800601c85a23768dd20e1852a41484167f69eb696981fa0c694823329475019cf4a001807216884e6105840a00a8dda2f188b2)))) (q (q (q (ReplayFast.packedGroup 6 0x302983a039808e76f401703380a601d9b36382872a0059941033c07607a806e00080ce3c581165be8b96415a21e1caa7767048aba09d80e606c833e08a41170338f16045833e59c411701d8f16045820a578411702980761ca827605880028878aba4158b962ba81b2601a776039813660940cf02980760008bc61be8116887872a03c8aba033812646885c245d873240c97a9049cb8a3a1a6663b08d3639d40cf000a21e2ae81ea0339595045c0a62f180f20298b8201d80021be81163a180be38280263b091a246c85c237c91762828732415a21e2ae82aa40c95c9045c0028878aba5ed80cf1e19032088821d005c06e000816200540c72858c21029c06e01d81ea082a365005cd367a69e9638b801501dc00288e800291a80ce01b80766f480024159b9a5ac8aee0398b96051a3066f04077033965601d80ce000a46a01b80c60008b9623e8b060298f166f69ba228280e621490d242486ba8c19bc9029c06e03180022e588fa2c180a6039811607ca30604941176f580022e581368c19bc5031dafa3c59bb101dc00291a80ce045806e0008bc61be905603180766fc81426f640c703180ce045870e01b86fa6b0813e5e6411701b9aad033c0ce03ec35659b40cf031835659d800291a806e03e9671031c06e00080c691a81166eb872630890566fa992626f9b9a34d81620334117000a46a031806e1c98c22415992697989be04596a25ad96aa5a782330588eb9045c0022e580c691aa5e6302872664982ea01b9056379833e0459aae0588d365e684d224b868a093411707a9bb26f59b9e5fd80e6214808e76740cf97989526f440c707a835659b80c659c9676000a46a01b905638f80ce134965e9bf8115087c732839420b000a21e2ae81b30b7881e0cb40f75b396ca59f968e3d496c1031c0c65c48f325c540c73c98f1e5c340ab3828b868b0862a90940a76e79c2a3c99c2501bc0028b74067000a469009cf16438400303d80c61be800220c806600987b23c48bc601b96b202a87323cf8f129aa80a5049dbd66e79bc636a9bb103dd09e031802601988320008f122f180ee01b40c7009806620c80c692a9655031c02601988320008f121be8f3e28ba7b65ac96b65ae80c698c812608c96a9031c21e57140273cf802608291be01988323c48bc61be8a460e380c606c80f6079c0f26af40c70828a460e381e601988320008f121be80aa1cc9ac60319abd03dc07603d97f104ac26a6af40270828a3246fa40a000910e009808a0a990261668129082c0020a980ee019883208242331be80be15b887d087cb96288808d079c8320199ac1009d02a08f8b660098d21036c1e65c340b738e8091019c0663cf80b62c6905208ca6726be80da6cd9b1e6cc819204297da602932218640db0198f3e6cc800203680663cf80b641482329ed8a462858b1a99c9afa1c9821e06497ba04280b5087dc7270a9c6256b9c5a087993d03bcb9608d40b73cf806620c8f1202d80ee5ee826a0d0971103bc0b608e8f3e01980ee06480b908ec0663cf9b3502ce5ee1f8406708e806602c8a469ed97b20d0966d059c1665b6423f40a8b66413803234840b308e80b2000423b08e8066047423b042823a01980b908ecb960008237414808d08ce7b62c68b96000a606747910a2348a2e4584067427806508ad48660d98066059826087caea0588135019cf1220c806609a821e1be92e2291915e0e38ade3aca25246085c25ed80be45d875615e977d019c21e0338065089c5921cb421f04280b74148b96000808e02cca4608680b1023c2de0238046113408f0b7844e023802601080b611940ab9c1821e02a422369f9671081c2065ad4213595820b9af9799081c33e5fd41ef56f80f259741e757880f25b741df24ba1cd070e5e63029d6a0819e39008d6560cf9799007c01e008407701d9bed06cdbae09a97e1068ce8e1ad419f8b6966d066e4b28ff41970d097a1063d5be064966d05dc35659d4173532886a51a40e30d080e105bc35658d416b5978356543409302483420d29439059c34260441530b78e9a1f192161b488b69c141430509ba1052cdf228241476eb9b9a6f4813607c8da9050ce0a2828ce214f918646b90ca0329b46134a6a503dc26a4cd97de5fa97e23a180f504fc0c697987329eb9a66193a2d63649b622e09b6504ecfee1a841372e090a9049d63a1e080a5047e7ee5474117599a5ae59640fb597966696c965103dd32203240ef57980e30d59489037c8826be40cf064809351b807b0d595bd01cc3565744067034806501ac34252140072ba8e0a2e18a75000cf4a01a9abe01a80063768dca3cf8f4a3c48bb61bea7b62e580020b780aa0e38bd61cc85362aa80a601c859a16481a60bf99260b3869628a8d7a197807901cc6fa9ed838e02a8732029905201c85866b186fa1cc80a602486fa1cba5e630284d21a280c669f9b9e0399d69031d1763a191c216280ca6ad4093555809254540a75ae96b65aa80933a1917611d80c9) (ReplayFast.packedGroup 6 0x9d89d60f9877a08443e7006834e5d28be20f1c35a58443af0068b762b8991e39182761d9a4060eb89d652e43af52e801a0d3835a0eb975a042961d0ebc01a2dd8ae239182761d9a406278835a0d381420f183ae64a43c75d5810a58643af0068b762b88e4609d876690182020d6834e3a591ca319960a2228d56352886605c98529c4973d05ccbe221983c5050c59e00681420f9814205c83ea00641430eb81721fb801a2b88b7609d82de18183fe50c960e2798ba643f90f239a81410ffc01a0fcc35a52e43eb72595b50f9c34672243af167817233f801905cc59e05c83a3445801905cc1720428323167946905cd7420068b7609d8ae22798ba643d85c20b786069628be205c9946399995d05cc2764c9993d006c27664d993e0eb832264e83a23828b860fa82460068e3e28e8cca050401b64d993a0e8993e0fa82463fa90d242483e605c83ae64983220068b96996a7c29dd963266a911e66d43eb05299350f9d9360c88ae62bf8b0264c83b258a417364d83ae6498b962fa83e664d8b96000827618081710f9d9360eba7c264943af64d83ae0f983ea5358a469ed8b210fac34a0f9c3ae5d983a664d43af00683ae19683e60fa997e0d082ea64d83a20068b9664f800209d976e134830287699650fac3e60eb99360e8801a2e5993e0008342186976e46c82de37ca6ca0c043e70eb865a64d993e0e88f0e1fd8bd90ebc3ae64d83e32e5800290e43af64d993e0e88e0a00682760c883e22c6a6720eb9afa65f8a0a3f894510ebd9220eb993d0f8c01a64d993e58c96120ebc7421c083ad006d9363cf80190f4c002731401b64d8e3a58283d264d992638e993e000827691a88be39d8c0aa10a1761a2801a36343d364d8e3a09da3ca3d1993a5d0960a03c992e0cfa3be52e41a31dc81a244e43cb2dfa6150f1e71261443c33658f4d0ebd93e2a583a364c83a20eb43bf17b87890ebd9320eb838e0ef8a3252e43bf0eb8bc609d817246e826a5d043af000a6120eba67e56d83a32e383a10ebc3ae99a99250ecc00298443af064993d0e9cb960e8c00218040f72e580022fd40ef03b80f50e5e7aa0e5a01612a9fa10e5c49a12da0bd0e1c386463a326422438b7339e061059e890dcc36e77084be7af436f12d84b2777436744686210cde01a86d84ba7a6413f04fa2f50cbc5ce547432b0ba86f108fc23e6c9431b197864a59342570958eb10bdc34e5e442870a19b210bcc34e5ed42cf5e4864a5ec42cb3069b210adce0a26342b3802a1061039db90abcb7a2dd9ae90aac34e54742930d39b250a1d40e5eb42830a0835a0a0834651b42838d495bd09bc34e54842570d3a7e5094c34e5e5424f0d3971d08fdb223c59b2908ece3e3c5a2f108dc5f61de85d276a422b2e7a2f9088cf2e5ec421f192a2c1084cd668dd420b209a0e107bcbd254941df9d0a46106aca1e9868ad20a481a9074c5d640e419b1f18199070cd662a741b365d9972222996d066d216066a2ad065cb8223040d307a80d105ae17a24b41539bf81dd02fcf1602f40073c58005052c0020be414730e8c7d050ccfa614400b3c4800904fcd4e9b9413b36781d104dc2f281c413378b84ba7e841273598c96929411f3a18f1a98d80bd019c2d6019411b19380aa54540fb1f59c7a04c40cf1d882d606080ce980407746c89e68c7406f3d08119019c76a980401734d9e91004c33e047400300480169c78c0a000a21e2ada3ca1ca806e2f1a6a222e90de078806664f82766408e7605c9f520609101019c012000801622ea6a29c7a3ca1c8905601b8bc6019950e548951651b951e542950201d9511019c016004800230889be9c7905688e80fa058806659c8d36047d66e596a652599406703e801622e80128f280029c7905601b833e058806503ec0169a880128f2800288e806e8d940f71a281de35e40ef1a2a6fe35e40675ec97aa5e9979e2b68b062e080e61574013000806641a801102ee23a02e4013000801688e806e2f180121a280ee084a30a8d9a33a9bf8f3230280f23aca11103bc00288e806e00580122e588fa0b7815203b8de6047813603d80fa54740f71a2812603d41371a2950607781c1049e17a049967259396522649665049c12621491dd049cc0a755a0ee039a7e503dd50a6aa835603d411f05a9aad004e23a2f180120498212047813659c8f3207b413704d80f23cca30d04dc0925e641276ab8117065965d033cff60c7407701d80f1029c356572408f91d82b5005c00241a80165478016000808e41a95223c59525023c00291a905688e801601b86fa41aa7e654595265438b8254880be001839a0aa91b2052944501dc9022708945005c00291a800288e801601d81ea082a309005c00288e80a601d80021be80ce0059c622e587221ca8b8a9089b7e67091f234da3063b2813a712401700580ce0298076000808e3828b96415872a2f7827626f816234d89526b8408f0339b35005c0ce02981ea0008bc600596fe7188b9641580f29089c16)) (q (ReplayFast.packedGroup 6 0xa440533a3a606163801a1c18f1645d91c216280ca69c864a15a988d011c58e0069fba082849a81e403718d971e33182c65e7401700d804600588427479e660148c8a4eb4053005884274780361f680162109d1e00d8046464403708c804600d80160488842747a57a7998aba986830d011c05200d8016799804608c82ed014c0162109d1e48b8046005a57a2ae80162109d1e2f183460848122986926d011c01695e8aba2e78c2a30c822a1a78ea69c9403700d941e3c4805e00d8016048884221288460769416682920e74790c500dcf1204880362128c2a30c805a30e88460148c0e01180c63cb81ae9e781da163801a6829b3e30f91fe4fa8d52990816234d938e94c814506bde6600540c7031858e0068f1204880362128c2a30c805a30e88460148c0e011805e5048f1a5099a0a6cf8c3e48293ee354a6420588d3694c9392051de26114857615140c70059e669e7401704880162858c2200581222858dbe45e405f0318121005c12221280169e781ae08c805e4ed93b24e993a23828a7e4e7836a19c8f4e3558321017c05e15181ae048884606f81464ab405f005a79e06b805e090827606e9131017c24208c81ae048805e064927a0d88a8e47e405f06b82422bd822e005a79e048884a0cd917a490867226f8ba643d85c20e8805e0ea8e0a97543ab005a79e06b822e2bd917a26f8ba643f90f243e858a514a69e0ea8a7e4e287ba4db43ab4e087ba4d9405f06b80169e780360168052011805e4088a7e4f743a31d591750cdc24206b80160488d560f08d960648322382902249f85c64c292250c8c23206b80169e78c323038e220488842865832286a85c628389190c8c842005a79e30c8c0e388a19624e9e9909dc36248341bb0488036016805201181ba09a9289090c1ae216812244c81ba46d422f2dd8b7e50141af08c80169e793fe50481ae30c8c0e38893ea090827608b8122210a19624d885286a8a0e4f44277005a79e30c8c0e388a1b608bcf4e3768a59005c22e005827684e930a0bb427708c801647f827650481ae163801a30c8c0e3888c2a4fa8d529a54277505858e0068d3608c93e9005d35608b858e0068c323038e22048803630a884616780166cf8f4235485960eaa7fe0cd4017163801a30c8c0e388812200d884a30a801619c8a0e08c8d5209d93ee6ba8dbe1658e0a0ea8335005c232005858e0068c2a3038d520e8884250093ee0c892090e8c3a25458fb247e43a39588b7e2798ba643e858a0e89aea4fd8e0a456a57625343a3163801a9ff9099005c58e0068c323038e2230a91f64f5880208c8d524f181620054277210917a36f8c4108cc122210884a2808ba225b422f163801a30c8c0e3888122210884a21182320e8941e50181da3c88276682836a4fc920e4f68162214822e79843a3163801a04888422128c2a2118c0e3cb8f1a5009426682836a6cf920a4f593ee35483230589db508cc122212884650493fe50581ae0769a0a0da9b3e29691fe4f493ea26f82310c3c2ee0c3826a452430f94e92850bbd41219a928109dc1222119b3e50a42671e4a435090cdce36b917908bcdd6296421381a91da3d59219071c00a7974143203800901fc4e2425801b00694ba050859e649401b050992601f9942006834e0d697428f3960906cc30ea0c413b295a381043c2de8ee81220bb407f084807e0068142649813a64c81c6043834620781b1084c01a0fc810d071c13a64ca7562e782de17b83024c292a609741b35d092aa4a98ff101fc01a2f1807e3e741732bda559043d60a01fc142649813a64c801a090807e0d3974101fc142649813a64ca43e2fe817272194ba050992604e99320999d1e09d810e614847e4a982660439d1e210a6062c48b9e0b8822ea0c85b2199830e20b881a01f9d9505cc13a64c814264982425d041432c9801904ec01a04e9926050835e5824143042974204e99260d4801904ec14264a813a06c8ec60e8817106cc1720068346582417304e87865d0413b167813a43d85c2647827606c817204e90fe43c90f6170991e391827664f93265cf856a614821e5d9417364f8172962813a43d85c264782764c981c615d9605071d91e04e90fe43c801a4488bee00641b32a1993d04ec17224a801a09d81b20d6834605c87220ba8ae2167946a532a3f21e4a70641194ce04e81c607441b309d801a3b3817205081b2084a58a0c8814205c82760068ece06c83ae16794c50ebd91e1df817224a814205c82760068ece06c83ae16794c90ebc212050817209d801a3b381b22b890460eb859e53343af64781721c88a6621998520eb94d61928bda64f43af9c88a11084c14205c82760068ece06c859e50c41b30ba801a0d389e227581b296292224879616586873e58741b30ba975a4979752498873e5d54173167814200682766478e460eb996e530834e5d2821265d813a45383ca278997206ca1fe355817e3b991ca31981720f143cb0068ae209d83ca64f4213391801a2b88b76) (ReplayFast.packedGroup 6 0x2b88afa59941a70428e8e0d79636598a7be007965d057c7226b09a660428b761be815e541901a6799326470858a9998d360079aad057c35a595415b0d7810a1fb80021be964e16fa766470858a999801e2a640a30d79671026c10a0d7967501dc35e50e4037009815e0f48036056979a00097ae5ed86fa5ec818e01d8c4a5ee40772df8e3e0e787fe404402700097ae040809a5ee97b600d80025eb87225e58e8a01d8b7e1be8bfa19d828e16797aa51b8ae25ec80ca00991b2091861e0b0a0322c789e65e7409b00d806e02640775ed800208897ad00dc0025eb803656f80760d7979901dc09a00dc0025eba46600097ae1be81a616797b651b8b7e1c897960288036981a6c637e979e9098af201d403706997b600097ae167946e1c897963a28b7e5e486fa5ea8ae25ec8eb215f80ca09191b246b861e37c90f23b386ce9138f8a3db821e279884e00d41cf37ea60609541a700080329da81a60b880a1069d7aa5e6979206982ea5ed80a240a859a091971e18ea3a65ec41a70f4815f119979a00083ea97340a3028815d063cdfa9818eb1057c3ea00084669da40a3028872205740a35e883be5e6979200097ae1be97b23ce92de5ed83d202887120ba88de5ea415f5e580025eb97a22de97b65ec8af63cba62246c861e2e989e2900415b00081025eb4133193a0e5028c00204c8f2e0a080a24b041336b097b63ce826a3954103026808a03bc212028c35e063409b0008ca1022d6560d19799010c0320058b9e0b782fe01083260a78aba17b825e237801e06a8bc20fa836615e859e022815a24780ee0f383e5022ca5605786c210e401f0b785ee00c8bc228d8ba240a801e0e0825e06989120578a561b2a5a1013c0022249b25007c0320e582de40aa38228d892617b800207a857a16783ea166844a007804e1188dc636b83d249384d21a083de040808a02680a1040c0320e583d2134868249382de40a844a8e089260008bc207a837e09c83a21b08a62086895a028c1020a4813221fa10e78fa03a81e9d6e83c80a1040c8ee466810274183864bf88a67309cfe1279d3104cc2920ac81320739cce744849e75041338289e6e1279fe9013c01e0b7902a0fa859a112859e15e80322e88a360008dea013842a0df81320f487c6318401f0b7902a0fa859a112859e15e80322e88a3606a8dca36f8dea013842a0df801e0f482de40a844a00c83961f184d21a08d7a0a5829a0de932a6b1437b0d791a657a429b000829a6ae419b125819904ec49604e413f1258379006c13e006436712583650aec4960ae4467163801904dc49604d41d312581d1023c496023415712581550fbc4960fb427b1258279030c496030446312585c9116d232006445712590bd113c49615343db12583d90ccc4960cc444b1258a29111c4969f6443f125956510ec4969be442f125a74910ac49629c442389f8019106c4964104417125a281103c49691d440b125a4b1100c49691b43ff12590d50fec49641f43f712585a10fcc49612043eb16480190f9c49635443d3125872d0f2c00a82443c71e5823d09dc27659443c30b581a10efcd365ed43af163a64234b8d7e122438300c8381005c0163fc41b300581b10eac0160ef43a300584650e5c016a0d4383005a2050b8c0160b8425f005825d0dfc0163f442d3005a21104cc2d288a84a204c437b0be904215243772408a8a2148d3646742b72e182b50cdc4be7ec9f761009d090c8c4b60c89d620fd9d210c8c40e0fea0350c3c30e12d9cca1039e350c3dcae779840277b42ef0bb84123ee42ef7d984067ea422b194822a12d84be77d42b30ac82ee104841675b42ef3879fb9021c58e02180190b6c7220009a9a6ca87721d997ae1e19a750b1c0022b142937a2a00a127a0b508fc1de08f42830a0a34109dc70659c4263209881e163801a0028232090846ea0f4243090849a4df42437f584a6781423308b9fd678184be805422f08b82da85b422f12d84b27a5422b7fc84b279d42138c89671082c72218341d70009502594835a6a640571d79a75013d98225c404300585ee179825d00cc0324c58042013835249a404f010810a0d79229010d3420108e3a013922a0d083a649a404f00c9315010c0324c5934201083a600c926a4d28f2609a9c0d010c0324d083a64a493ba0d0925688e8f12508826a0d2921100cc04220c804200093424d481d60058c2e015804220a80320138c1230d881e0e09306163801a0df87224c3a3a215d92c5075cf2e4d240872098395010d352167858e006804e01091e215d92c6021930e3ef878e1e4930649a81d6060820a0ed85964a6420b0df83760de9eca7b3849a7a84087163801a15d92c60df837600c837a0108706114a0227e285964a683b60fd83fa4c1a06e0219d2904ed07e9be813a12041db1c1a06d06ec35e56f41af926a161051c00a84940df0379b31048c01600083d20be826288440c71679ac204297b61ec83526c9405f1c98019016c572548810a5ed8002))) (q (q (ReplayFast.packedGroup 6 0xd094863c3802d015c70a01a40278ea87ee00a845e010803628b95aa56b865a1c2805616d838e09195163828fea8bc853e8c591ae1348025015e3aa038803701583ea94ba7c200d802a517945a0e992f1015e52e03da3aa9f0803600a8a2e518945e516870a4d185b60e38246001951500dc02a94b80f6510402b0e9802a8b78a2e2e4901e369a59900aca2e00aa7b615b803500ac05600a8a2e9eda7c2081405728b802a9ed80d100ac0420328a2e9ed80368b78f4a07a81e28ea800200780a6017802a57997fa60a978e039865a062805900acf1201781ea0788e8638f802a1c280722749f0a0158dca039831610d806100ac1ea4de802a0a297e5017c89e07a81924de805d029c0ca02a819202a8a2e9ed905202940ab03381ea00780ca28ba7b600da2de3d281e2000937a03e97de33d80a903eca2e9ed8f4a8ea9052017c33e01740cf0328a2e9eda2de3d281ea8ea870a4de905297a805d032ca2e9ed819d02adeda7c38dbe3729f167c48d321289eae10d841e02a89067b340ab73784aa735407733d843602788ed017d6ba58e96a65a78f163a18e3e475405b016805e7b59cda12684367aa405f10c8442734849a735405b73784427bc4057345894a56e40379f086969f083a699c80f62c58b0a0248dba302812e979803675a404f25d83fa4254043000839211640374c69395009d51600da5de54f401f10a8b9228b8976118a6722c58b0a3eb401700580026c88016000801e5eb80266ae81926c9401f00080160099aba042966a007803f0d5951900dcb860e6401f0058026007804e009801e3c4923a089401f0fa801e42ca70600980020059aba042829e0a69a761cc86fa205905e17083d200080160099aba1f19b2616f9b29007c3ea00580020099aba010801e6bb810a1be81b667d803669d829a1d18816418858a6c982c687c403700580020099aba06d99f605f81aa6c084d24009a9a91e899e6ca8e8e049402720c800200d802616782821e1a32d009c02600580021c89a9a0b68016000857616599f600f8055009c722207803600984660058002167857691e8282082a09900dc832000801600d82da04297ae1c8859e5468026119805a15d99f691e8182826842e7c8405b000801600d9b2a0b6810a5eb87226a682d6167951a00984661be9b220a1913a06891ce91e83d61e69a760c7817e0618bba6c04037005800204297ae1c89a9a167951a1199b2601b8059009c016000802600d81ca0a9802600d8f121198016000823e1eb87220b787866a680fa69da32e67da47a07d875e04d402700080161199b2608f87226a6859e5468026016da76033857667d40270c4800201b8281005c0261c8802601d805a00d810a595821a00587c602a8291005c026016803601d810a595821a017803232a80162b59ab602a843e3c040ab009807601680360179ac21349ac62cd815d016c02601d80020c487229da9ac2014dabe3cb8269009c0aa009805a042859e07540270098052547834e0d68036042966d014c59e02a402702a859e014803604280268e79671009cf2e02a802601480361eb820a042878611980320a38102032810e3d0a455040c7ae119835a2db8f428e89635032ce421be811a50e405302a84661be83128d4826e2df8f2e3a2834e0738ec246890360198576538402702a80ca00980521678131014c0aa0328026014834e167951d014c11e01480aa032802607786fa9898102470859e2fe858a0d382562539521047c0aa032805b0888025014c0aa032802616781a602a859e03280260aa80aa11980ca009811e16781320b581de1bea2e2444805201699fd014c0aa0328026119811e1678132077a626470858a0b586fa8b891123a382722df8ec20d38dfa538805283941330d39525047c102032c0aa167810a8d2810a07580aa1e1a2e2042846607780321bea34e0328b2a2df82be444825d032c0aa11987860428af60a3816a0478e96470858a1d98e8e90180ca04c9439032c9be1be835a27589e659c966259680ca999890a5998d26a0a416b2de81690a3e41e593416b1d98e9690191c2278858a9889521047d50e0d6965d02ac0766a1828e00d807604296566af86fa6b080aa6b1811e6ad804208640ab01d9abe6b08f2e04296561be821a4009a6605a8e4202a82930109ab50a3c0766af828e3cb9ac10a3c0766af8312000826a9da42731d887726a0425f04399fd088c59e069c34e540407701d8221056c10a028407704280760d7966d01dc362088825e056810a01d835e59d81a60109665069c10a400964e39096520698f3a1be80aa59c425f056827200d835e042925a59d415b3ce825e017827200d810a13480a22df815901dc10a01d42733ce87ee064826a548425f0d7825e0428221097c1a63ce86fa59487421ac8d11069cf3a1fb865a08882de04281520a7836250e84d24009032986833a59496761cc81a5088c35200d421b0d78219087c5c23a3a3fa3a599e69659a65086c35a5414213) (ReplayFast.packedGroup 6 0x119800654680263d2950e2e2905637b950a91aa7e654489c20dd9515001c00254180162f180065498f4200a801e119801654087061da845205183ca115826100acf420ba8e9a1e5a24e90686f296d804a0eb4007007800254184663c6878200194fe0d18a8650e91c22a4858a019950290f95165478466173899a091809654340071e08f1a00095061198006540870611483c254740072f18312000950611980065438d360a080025418bfa54582b6547400700095060ba8bc60c480162e8830209182822fe832e54540031fb8006000801b2f1806a9da4003001800254687ee096a769000c006006802600083a654980de3c4a23a05d400700680366cc802a5ec80026c880069104037001803600f803a34a403f00a801a00f4037001802a1fb8f3a09a81b9001c0360ba802a00687ee00580321ec81b28bd804e31880720a1826a5ea97a2014979e0448b1e1668e1a09180065ed40533ac8a7d013c01600d82ea8bd87b200a801a1fb8c620a183525ec403700a804e1ec803601497b100dc02a006804e00c80161fb87b2318807206c80369bba4725ea91c2162861a03140735ee92fa6cc404f013801a59d802a0d097b9013c02a000804e00a80ed014c3526c8403f5ee80025eb403700a801a5e59aa600083526a6402b006801600c810a0b783aa2eb81aa00a803e08482ae0268f2a01c8e8600d9a8e6a489c62a78faa3598052698403700681aa00f809a01c8e863ca801600c83aa2eb82ae04282120b7874200d835e59889c69ef8faa007833a5934037042803501cc15a00f4053439801d00fc01a00f83a66ca403f00a80162eb80320ea80026a69b126bb9b2696c9b2100ac01a1fb83a6318810a134a32e1fb8152005801a00f8f4e056802a838403f04284d21fb8152406801600c83aa0069b2a6c89b121d38bda6c9401b00f925a01c801a020807500fc01a01c9b22020807a59a865a0059a9a6c9804e1c0803e2e78c0a3f08052837403f00680726c8808201e966a1969b26013801600c803e40083aa8fa9a768769b1100fc01a01c808201e803e59a40830068072085407b01c801a04280775eb9b221fb92fa9da40739a883a602d404f59a83425eb401b1fb801a013806b0428bc6086a765013c01a2f1a5cd006c016006810a028804e06683e9013c35e2f1801a042801600c83aa013806a08481aa5999652598904643e858a186966d014d0028cb404f006810a0058bae00dc35e597401b2f1801600c80520d4835e05097a256f8ba2006813e28d97b690e8036166804e1c2971e3718dca26b40532f1801600c83520d795be06c80525ea406b0058141018c052167805a017dac23cb9abd016c59e2999abe302a5e609a8a7e5e69aaa40081aa29081528cb9ab2271a0f9014c59e0169ac2167810a014405b0058352050810a5ed8a6624980163ac8c0a29f979e29083ea1c28392853836a8fd40530149799007c01e538805a58d859e679810a5dc805e0d499f5017c05a58d801e1ec94e1016c06a67d801e538805a8ed99e5016c06a67d83a60d0977100ec7ee19e401f0078466679807a0078466679810a05b401f00799f60d68061007c3a65dc8bc600799ee67e80f23c4a23a394401f00799e201c97720168039007c01e00ec02667d401f01799e61bf80162f1800a017801e07a83f600e8dca37383ca8548242279807667a403b005807e027842611189723768a264a599e9007c01610a803a2e8801e67d805e6798082678841611586fe25d800a3768231020c01e67d80720169771007c01e00ec01667b803a01c82ea5dc805a73199f501ec34a5dc403b05880166788416115803a67d805e27899e608a86fe37681c500ec3f20b9803a11584162d380320488b9604e830901cc10a58d807267da71a0d599e501cc10a58d806b017835e6794063017963604299e60d49771016c05a017c05e5dc810a58d859e32b405f0d3859e538405b0d499e5015cf2205c40433c580ad00dc10603f82d20c1402f030846500ac70a0fa40030008f2600b4003000906a0e9a23a0098bc600a80820d0946d00bc00241a83a602e402b0d2800288e83a601e40030f883a64278f12009803629191be0e380021d687424ae95c25f5928e5f28e3e1968249000c03600a8f1200080422f18f1200a80f2291838e46fa4724708ce200b980660d8616091814900bcbc63c4802a03c8a460e3a5b25ea400300d8a464578ab2009838e00091be9a3802a3b487ee00b97d2612980260c92661c0a11679a87e206f982100bc0264278f122f1802e0008ed200a909e00d8a4646f838e009a68e0158b961fb87020d096f65b29e6a21496ea02ca115015c3425a540432f180f25e54037427809100ac02600a80361ec83a6010958660540430009aea98380066bc40370e980265e8802600a9aea3c48bc61d681668aa8bda00bc342036402b00983a60ec8115001c5ce00187f208e40279f0802600a80f6541402703d802a547802600d802a0108a2e0e98056)) (ReplayFast.packedGroup 6 0x21198006165801609e4007000800a9f1800e3d28012119800607a801615d8596208801e008812e9e4a4fa2c6a7a209f846a375807e46a83f21e4907600681e20dc82ed008c0020028f4a00580220a8807d008c002001800a003857611981ea10a8022102814e11387922b28a16078402300580021198006003802215d801216583ee0ff8822035837200f81f207e988272c9cb617a9cb9008c0020028f4a0a8401b060818a5e9400f002800200580123d2859688e868e20e400b003800a005801a1b9802237d8329008c016003800a00686e6004908672a8001006c0021658036119800607a882200682ba0a0401b0008826208800e1e5859615d80120068022949823e00d800607a82b241d402300280160008822119800607a8036209859641d8022782801200980320b3401b003800215d8012165a4fa0f18019008c00215d801e1658036004800648f83b60bd401b000882620885960028036119800607a8016011808641d8dc606b84121019f81003c016006802a372800d006c0220008036004801a15d87e9008c002119801a1ea800a3d0803a001803600887060944023000846600687aa0028f4200e800600d82f1006c02a0008466005801a00a8016008802e3728145008c036004800215d802100bc02a0008596372800215d802a00280120008466001801e3738dae00b849a826a096010a0262f2923d010e4fa9459d2e07f9edd00bdf8e7f784fe13c9eb29459f6900ac00a0008466005807e1658279008c01e0ee97961dd9a61002c002119801600b8596008800a00a833215d8836023804900ac002119802e16585760558836008801608c802a08f4023000859600d8006008824e624402336b8dca0008466343802215d8551008c0029908006000846600b859610080220058dce371823e9e38646083838900bc00a000846615d8596055800607a801620e8dca36f8dda08a802e080820e0108179002c0021198576165815600780360048006209800a154842e103841610e87ea0988efe0dc8ace060818a9d797a5002c6d60008796209846615d859605580120fb842a0078036005a2f6013814e0028dce36b89b208f828600ca3f6423400b00d8002119800600582320028372060a4665eb404f0008826119857616581560058462012c23e08c40430db9dc1008c036008403f0c383220cd403700084660058bc204285760b7803600f80021658012042868e005800215d8036007846600180420d69a7691e9a9a07d81da6c94043004868e0008466005966e57a965209d831a993403b005a47a6a69b261c183c9009c2ca624401b10682f9004c0021e1800200ea65a00e801a000a7c6009804299a80063d2846607a8c228ce89be34d8011009c0268d88005010c002009846600181ea058a36500ec00607a828200e9b226c9801a000846601b8bfa08f9b2a6c482862e88576007a2a61e091c21738a9209180668eb9a9900ec0060d3801900cc34e001402300181ea0a0401b000801a5eba7c600697ae0008f4a5e7a46a008971e00180ea5ec8cca00697ae00997a227797aa3ac8195006c0020068676010401b01080021198576007801a00e878e5e584521e897ba1cc80062fe97aa5ec8b763448056472820227989e22758c665e797a25e9a5c6144401b00085760078022119801600c801a1e387a220995be5e597ba0ae97b21148f2281e9fba105822d00ec03a010c01a56f403b00080225c78466001801601b8bfa0ae883a5ee97aa0af8dd23768dca5ed97b20638c0a00ea0067fea0127f4840608084aa7df9ec60f69f9d00ec41201084b686c40330008022119801600695be01b8bfa0ae883a5ee97aa37297b65ec818e302a10a02f84b67ed40231658001006c35a0014003000801a6ab802600080326ae401b008803a00181ea00083a60069ab900ecf1200180025e6834e0794023001800200c9aba0e9a23a008403300181ea006400700c803a00080060179ab9001c0323c4906a001403300e80026b0804e00e800600080160129ac69a89aba00c9ab6018a5be6ab4033000803a001804a6b1a6a26ae801600c83aa014404b012801e00e80060008e860168a462878a366ae9ab20709aad016c03a0008e8601a9aba016804e012801e00e8006000801613481aa2eb9a666ac8b326ab406b01382ea00e800200580261088b966ab8d360e383026afa6ae6ad404f012801e00e80060009a860139aba29180266ab91be9a8838e6b09aaa6b19abe6ada60a282404f000803a6a1804e016d79a04a8005014c1b2022404f00e8006000801600c83aa2eb810a06a9ab60849aae6ac805a4119ac608790f5012c57a001403b167800500de3f200e4007001946e0e9803500fc13a0be40375468002541800651b857600780161e194fe0428036549943a54881ee08d8596524403b1e182de119a2fa1e4826612381d100dc2de3d0a3c60c14007548800254185760009506))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z639:=zl 12 0 [13,14,8,4,28] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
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
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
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
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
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
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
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
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3447:=zb 12 4 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3471:=zb 15 2 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  intro h16 h26 h70 h78 h88 h90 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31553 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 20 3 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z997,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z997,Z997⟩,⟨Z1632,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1632,Z1632⟩,⟨bk113.1.1.1.2.1,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z176,(zb 47 3 (by decide)),(zp false [27,51,54] [] 0 0 (by decide)),Z176⟩,⟨Z1165,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1165,Z1165⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [7,59] [16] 0 0 (by decide)) u124 124),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1389,(zp true [11,19,62] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨(R u120 Z2078 120),(R (R (zp true [22,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2949,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),Z2949,Z2949⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [22,62] [32] 0 1 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1523,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1523,Z1523⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3260,(zp false [6,27,53] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 29 0 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u88 Z1032 88),(zp true [7,11,31] [] 0 0 (by decide)),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2522,(zp true [37,47,62] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 53 2 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1185,(zp true [7,31,35] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1962,(R (R (zp true [21,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1962,Z1962⟩,⟨(R Z2757 u56 56),(zp false [3,20,63] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z455,(zp true [11,37] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1420,(zp true [11,22,38] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨(R u120 Z2094 120),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [25,47] [16] 1 0 (by decide)) u26 26) u90 90),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1576,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1576,Z1576⟩,⟨bk109.2.1.1.1.1,(zp true [26,31,47] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u120 Z3299 120),(zp false [6,51,53] [] 0 0 (by decide)),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 33 5 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1089,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),Z1089,Z1089⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [19,25,26] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z308,(zb 59 0 (by decide)),(zp false [30,57,63] [] 0 0 (by decide)),Z308⟩,⟨(R u88 Z1239 88),(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1996,(zp true [21,31,37] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2816 120),(zp false [3,29,53] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [14,47] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1460 u90 90),(zp true [11,26,47] [] 0 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2198,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u26 26) u90 90),Z2198,Z2198⟩,⟨Z3105,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [28,35] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1592,(zp true [14,22,47] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk45.2.1.2.2.1,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3373,(zp false [17,18,63] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 39 5 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R u88 Z1122 88),(zp true [7,21,28] [] 0 0 (by decide)),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1863,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1863,Z1863⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z340,(zb 62 1 (by decide)),Z340,Z340⟩,⟨Z1293,(zp true [11,14,28] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2050,(zp true [21,41,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1496,(zp true [11,35,41] [] 0 0 (by decide)),Z1496,Z1496⟩,⟨bk107.1.2.2.1.2.2,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3181,(zp false [6,17,54] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z959,(zp true [35,37] [16] 0 0 (by decide)),Z959,Z959⟩,⟨Z1613,(zp true [14,28,35] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3465,(zp false [17,29,39] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 22 3 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1004,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z1004,Z1004⟩,⟨(R u16 Z1644 16),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.1.1.1.2.1,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z185,(zb 48 0 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),Z185⟩,⟨(R Z1172 u24 24),(R (R (zp true [7,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨bk109.1.1.2.1.2,(zp true [21,22,38] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.2.1.1,(zp false [3,17,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z371 16),(zp true [7,62] [16] 1 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1394,(zp true [11,21,28] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2082,(zp true [22,31,38] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R Z2968 u26 26),(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z724,(R (R (zp true [25,28] [32] 0 1 (by decide)) u26 26) u90 90),Z724,Z724⟩,⟨(R Z1541 u26 26),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk107.2.1.2.1.1,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3264,(zp false [6,29,53] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 30 1 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1044,(zp true [7,11,41] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1742,(R (R (zp true [19,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1742,Z1742⟩,⟨bk49.1.2.1.2.1,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 54 1 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1190,(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),Z1190,Z1190⟩,⟨Z1969,(zp true [21,26,38] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R Z2785 u126 126),(zp false [3,27,30] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1430,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1430,Z1430⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [22,47,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z787 16),(R (R (R (zp true [25,61] [16] 1 0 (by decide)) u26 26) u90 90) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1580,(zp true [14,21,35] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk109.2.1.1.1.2,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3317,(zp false [6,57,63] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 35 3 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1094,(R (R (zp true [7,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1094,Z1094⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.2.1,(zp false [27,39] [40] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z318,(zb 59 4 (by decide)),(zp false [33,53,63] [] 0 0 (by decide)),Z318⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2018,(zp true [21,35,62] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u120 Z2820 120),(zp false [3,30,39] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,62] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1464 u124 124),(zp true [11,28,47] [] 0 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2204,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u26 26) u90 90),Z2204,Z2204⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z905 u26 26),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1601,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1601,Z1601⟩,⟨bk109.2.1.2.2.2.2,(zp true [31,35,41] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3382,(zp false [17,20,39] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 41 3 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1130,(zp true [7,21,47] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1876,(zp true [19,35,38] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2650 u56 56),(zp false [3,6,17] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z346,(zb 62 5 (by decide)),Z346,Z346⟩,⟨(R Z1302 u90 90),(zp true [11,14,38] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2056,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z2056,Z2056⟩,⟨(R u120 (R u88 Z2884 88) 120),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z618,(zp true [22,31] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1504,(zp true [11,35,62] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [25,35,41] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3211,(zp false [6,18,51] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z970,(zp true [35,47] [32] 0 1 (by decide)),Z970,Z970⟩,⟨Z1617,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1617,Z1617⟩,⟨Z2482,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z2482,Z2482⟩,⟨Z3491,(zp false [17,29,57] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 24 3 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1017,(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),Z1017,Z1017⟩,⟨(R u88 Z1656 88),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨bk113.1.1.2.1.1,(zp true [35,47,62] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z189,(zb 48 5 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z189⟩,⟨(R u88 Z1177 88),(R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1939,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1939,Z1939⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u88 Z389 88),(zp true [11,21] [32] 0 1 (by decide)),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1401,(zp true [11,21,41] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨Z2086,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z2086,Z2086⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z764,(R (R (zp true [25,35] [32] 0 1 (by decide)) u26 26) u90 90),Z764,Z764⟩,⟨(R u78 Z1548 78),(zp true [14,19,31] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk45.1.2.2.2.1,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3270,(zp false [6,30,63] [] 0 0 (by decide)),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z35,(zb 31 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),Z35⟩,⟨Z1067,(zp true [7,11,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1769,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1769,Z1769⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z263,(m.conC 9 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),Z263⟩,⟨(R u88 Z1229 88),(zp true [7,35,38] [] 0 0 (by decide)),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1981,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1981,Z1981⟩,⟨Z2805,(zp false [3,27,53] [] 0 0 (by decide)),Z2805,Z2805⟩⟩,⟨⟨(R u78 Z496 78),(zp true [14,21] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1434 u26 26),(R (R (zp true [11,25,38] [] 0 0 (by decide)) u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u90 90),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3063,(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),Z3063,Z3063⟩⟩,⟨⟨(R u16 Z797 16),(zp true [26,28] [32] 0 1 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1584,(zp true [14,21,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.1.2.1,(zp true [28,31,37] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3324,(zp false [9,57,63] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 37 4 (by decide)),(zp false [20,33,63] [] 0 0 (by decide)),(R Z87 u70 70)⟩,⟨Z1102,(zp true [7,19,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1847,(zp true [19,26,47] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk49.2.1.1.1.2.2,(zp false [29,63] [46] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z325,(zb 61 0 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),Z325⟩,⟨(R u88 Z1248 88),(zp true [7,47,62] [] 0 0 (by decide)),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2032,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z2032,Z2032⟩,⟨Z2839,(zp false [3,39,51] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [19,31] [32] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1468,(zp true [11,31,37] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.1.2.1.2.2.2,(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R Z930 u90 90),(zp true [31,37] [32] 0 1 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1605,(R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1605,Z1605⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp true [31,35,62] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3412,(zp false [17,20,63] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,(zb 44 0 (by decide)),(zp false [27,29,63] [] 0 0 (by decide)),Z158⟩,⟨(R Z1146 u70 70),(R (R (zp true [7,22,25] [] 0 0 (by decide)) u26 26) u90 90),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1882,(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨(R Z2654 u56 56),(zp false [3,6,30] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z350,(R (R (zp true [7,25] [16] 1 0 (by decide)) u26 26) u90 90),Z350,Z350⟩,⟨Z1360,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1360,Z1360⟩,⟨Z2064,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z2064,Z2064⟩,⟨Z2893,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [22,41] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1510,(zp true [11,38,41] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp true [25,35,62] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3235,(zp false [6,20,39] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨Z984,(zp true [37,38] [32] 0 1 (by decide)),Z984,Z984⟩,⟨Z1622,(zp true [14,31,37] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨(R Z2486 u80 80),(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3498,(zp false [17,30,63] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 27 3 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u88 Z1026 88),(zp true [7,11,21] [] 0 0 (by decide)),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u88 Z1666 88),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [37,38,59] [] 0 0 (by decide)) u124 124),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z193,(zb 51 3 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z193⟩,⟨(R u88 Z1181 88),(zp true [7,26,62] [] 0 0 (by decide)),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1953,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1953,Z1953⟩,⟨Z2752,(zp false [3,20,33] [] 0 0 (by decide)),Z2752,Z2752⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,26] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1411,(zp true [11,21,62] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2090,(zp true [22,37,38] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [25,38] [32] 0 1 (by decide)) u26 26) u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1572,(zp true [14,19,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.1.2.1.2.2.1,(R (R (R (zp true [25,59,62] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3277,(zp false [6,39,53] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 33 0 (by decide)),(zp false [20,27,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1077,(zp true [7,14,31] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1779,(zp true [19,22,38] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z271 u14 14),(zb 57 2 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨(R u88 Z1235 88),(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R Z1992 u70 70),(zp true [21,28,37] [] 0 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2810 u56 56),(zp false [3,29,30] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [14,31] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1444,(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1444,Z1444⟩,⟨Z2177,(R (R (zp true [25,26,41] [] 0 0 (by decide)) u26 26) u90 90),Z2177,Z2177⟩,⟨Z3073,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [26,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1588,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1588,Z1588⟩,⟨Z2329,(zp true [28,31,62] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3352,(zp false [17,18,51] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 38 3 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1112,(zp true [7,19,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1856,(zp true [19,31,37] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z333,(zb 61 4 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z333⟩,⟨(R Z1278 u26 26),(zp true [11,14,19] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2046,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z2046,Z2046⟩,⟨(R u120 Z2871 120),(zp false [3,39,63] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z605,(zp true [21,37] [16] 0 0 (by decide)),Z605,Z605⟩,⟨Z1477,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3173,(zp false [6,17,30] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨(R Z934 u90 90),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1609,(R (R (R (zp true [14,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1609,Z1609⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3447,(zp false [17,27,53] [] 0 0 (by decide)),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z162,(m.conC 4 (by decide)),(zp false [27,33,63] [] 0 0 (by decide)),Z162⟩,⟨Z1161,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z1161,Z1161⟩,⟨Z1887,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1887,Z1887⟩,⟨(R u120 Z2667 120),(zp false [3,9,29] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u16 Z355 16),(zp true [7,31] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1371,(zp true [11,19,31] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R Z2074 u56 56),(R (R (zp true [22,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [22,47] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1516,(zp true [11,41,47] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk43.2.1.2.2.2.1,(R (R (R (zp true [25,37,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3250,(zp false [6,27,29] [] 0 0 (by decide)),Z3250,Z3250⟩⟩,⟨⟨Z989,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z989,Z989⟩,⟨Z1626,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1626,Z1626⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3506,(zp false [17,39,53] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 20 4 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z998,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z998,Z998⟩,⟨(R u16 Z1637 16),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.2.2.1,(zp true [35,38,47] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z178,(zb 47 4 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),Z178⟩,⟨Z1166,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1166,Z1166⟩,⟨bk45.1.2.1.1.2.1,(zp true [21,22,28] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [7,59] [32] 0 0 (by decide)) u124 124),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1390,(zp true [11,21,22] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨Z2079,(zp true [22,26,47] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨Z2952,(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),Z2952,Z2952⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R (zp true [25,26] [16] 1 0 (by decide)) u26 26) u90 90),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1528,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1528,Z1528⟩,⟨bk43.2.2.1.1.1,(R (R (R (zp true [25,38,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3261,(zp false [6,29,33] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 29 2 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u88 Z1033 88),(zp true [7,11,35] [] 0 0 (by decide)),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.2.2,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 53 4 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1186,(zp true [7,31,37] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1964,(zp true [21,26,28] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2759,(zp false [3,24,29] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z459,(zp true [11,41] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1421,(zp true [11,22,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨(R u120 Z2095 120),(zp true [22,41,47] [] 0 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1577,(zp true [14,21,26] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.1.2.2.1.2,(zp true [26,31,62] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3300,(zp false [6,51,54] [] 0 0 (by decide)),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 35 0 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1090,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z1090,Z1090⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z309,(zb 59 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),Z309⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z2006,(zp true [21,35,37] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 Z2817 120),(zp false [3,29,54] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2201,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u26 26) u90 90),Z2201,Z2201⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z883,(zp true [28,37] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1593,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1593,Z1593⟩,⟨bk45.2.1.2.2.2.1,(zp true [28,47,62] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3375,(zp false [17,20,27] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 41 0 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u88 Z1123 88),(zp true [7,21,35] [] 0 0 (by decide)),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1866,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1866,Z1866⟩,⟨Z2628,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩⟩,⟨⟨Z341,(zb 62 2 (by decide)),Z341,Z341⟩,⟨Z1296,(zp true [11,14,31] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2051,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z2051,Z2051⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z615,(R (R (zp true [22,25] [16] 1 0 (by decide)) u26 26) u90 90),Z615,Z615⟩,⟨Z1497,(zp true [11,35,47] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk107.1.2.2.1.1,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3182,(zp false [6,17,57] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z960,(zp true [35,37] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1614,(zp true [14,28,37] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨Z2435,(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),Z2435,Z2435⟩,⟨Z3471,(zp false [17,29,51] [] 0 0 (by decide)),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 24 0 (by decide)),(zp false [17,53,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1005,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z1005,Z1005⟩,⟨(R Z1647 u24 24),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨bk113.1.1.2.1.2.2,(zp true [35,41,62] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z186,(zb 48 1 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),Z186⟩,⟨(R Z1173 u24 24),(R (R (zp true [7,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨bk109.1.1.2.2.2.2,(zp true [21,22,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z376 u24 24),(zp true [7,62] [32] 0 1 (by decide)),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1397,(zp true [11,21,35] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R u120 Z2083 120),(zp true [22,31,41] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R Z2970 u26 26),(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u16 Z727 16),(R (R (zp true [25,31] [16] 1 0 (by decide)) u26 26) u90 90),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R Z1543 u14 14),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨bk107.2.1.2.2.2.1,(R (R (R (zp true [25,41,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3265,(zp false [6,29,54] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 30 2 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1063,(zp true [7,11,47] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1754,(zp true [19,21,28] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.2.1,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 54 2 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1192,(R (zp true [7,31,61] [] 0 0 (by decide)) u126 126),Z1192,Z1192⟩,⟨Z1970,(zp true [21,26,41] [] 0 0 (by decide)),Z1970,Z1970⟩,⟨Z2787,(zp false [3,27,33] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [11,62] [16] 1 0 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1431,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1431,Z1431⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z794 16),(R (R (R (zp true [25,61] [32] 0 1 (by decide)) u26 26) u90 90) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1581,(zp true [14,21,37] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3318,(zp false [9,18,29] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 37 0 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1095,(zp true [7,19,31] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [19,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2575,(zp false [29,53] [46] 0 1 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z320,(zb 59 5 (by decide)),(zp false [33,57,63] [] 0 0 (by decide)),Z320⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2020,(zp true [21,37,38] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u120 Z2821 120),(zp false [3,30,63] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R Z1465 u90 90) u124 124),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2206,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u90 90),Z2206,Z2206⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z906,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),Z906,Z906⟩,⟨Z1602,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u90 90),Z1602,Z1602⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp true [31,35,47] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3388,(zp false [17,20,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z139,(zb 41 4 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),Z139⟩,⟨(R u88 Z1132 88),(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1877,(zp true [19,35,41] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R Z2651 u56 56),(zp false [3,6,20] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z347,(zp true [7,11] [32] 0 1 (by decide)),Z347,Z347⟩,⟨(R Z1304 u90 90),(zp true [11,14,41] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2058,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z2058,Z2058⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [22,35] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1506,(zp true [11,37,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3220,(zp false [6,20,27] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z971,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z971,Z971⟩,⟨Z1618,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1618,Z1618⟩,⟨(R Z2483 u80 80),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3493,(zp false [17,29,63] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 26 5 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u88 Z1020 88),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u88 Z1660 88),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨bk113.1.2.1.1.1,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z190,(zb 51 0 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),Z190⟩,⟨(R u88 Z1178 88),(R (R (zp true [7,25,62] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1943,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1943,Z1943⟩,⟨Z2734,(zp false [3,18,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u88 Z398 88),(zp true [11,22] [32] 0 1 (by decide)),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1407,(zp true [11,21,47] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u120 Z2087 120),(zp true [22,31,62] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z767,(R (R (zp true [25,37] [16] 1 0 (by decide)) u26 26) u90 90),Z767,Z767⟩,⟨(R u78 Z1553 78),(zp true [14,19,35] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk45.2.1.1.1.1,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3271,(zp false [6,33,39] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 31 2 (by decide)),(zp false [18,39,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1068,(zp true [7,14,19] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1772,(zp true [19,22,31] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z268 u14 14),(zb 56 1 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨(R u120 (R u88 Z1231 88) 120),(zp true [7,35,41] [] 0 0 (by decide)),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1986,(zp true [21,26,62] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2807,(zp false [3,27,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z498 78),(zp true [14,22] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1435 u26 26),(R (R (zp true [11,25,41] [] 0 0 (by decide)) u26 26) u90 90),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2155,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u26 26) u90 90),Z2155,Z2155⟩,⟨Z3065,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),Z3065,Z3065⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(zp true [26,35] [32] 0 1 (by decide)),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1585,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1585,Z1585⟩,⟨bk109.1.2.1.1.2,(zp true [28,31,41] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3326,(zp false [17,18,29] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,(zb 38 0 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),Z88⟩,⟨Z1103,(zp true [7,19,47] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1849,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1849,Z1849⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,63] [46] 0 1 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z328,(zb 61 1 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),Z328⟩,⟨Z1273,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1273,Z1273⟩,⟨Z2038,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z2038,Z2038⟩,⟨(R u120 Z2868 120),(zp false [3,39,53] [] 0 0 (by decide)),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z565,(R (R (zp true [21,25] [16] 1 0 (by decide)) u26 26) u90 90),Z565,Z565⟩,⟨Z1471,(zp true [11,31,38] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u43 Z2225 43),(R (R (zp true [25,28,62] [] 0 0 (by decide)) u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3153 u126 126),(zp false [6,17,20] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z931 u90 90),(zp true [31,41] [32] 0 1 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1606,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u90 90),Z1606,Z1606⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [31,37,38] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3413,(zp false [17,24,29] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z159,(zb 44 1 (by decide)),(zp false [27,30,63] [] 0 0 (by decide)),Z159⟩,⟨Z1148,(zp true [7,22,31] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1884,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),Z1884,Z1884⟩,⟨(R u120 Z2660 120),(zp false [3,6,39] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z351,(R (R (zp true [7,25] [32] 0 1 (by decide)) u26 26) u90 90),Z351,Z351⟩,⟨Z1361,(zp true [11,14,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2067,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z2067,Z2067⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [22,47] [16] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1513,(zp true [11,38,47] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp true [25,37,38] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3236,(zp false [6,20,51] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z985,(zp true [37,41] [32] 0 1 (by decide)),Z985,Z985⟩,⟨Z1623,(zp true [14,31,38] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk49.1.1.1.1.2.2,(zp true [31,47,62] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3500,(zp false [17,33,39] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 28 0 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u88 Z1027 88),(zp true [7,11,22] [] 0 0 (by decide)),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u88 Z1669 88),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨bk113.1.2.1.1.2.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z194,(zb 51 4 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z194⟩,⟨(R u88 Z1182 88),(zp true [7,28,47] [] 0 0 (by decide)),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1955,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1955,Z1955⟩,⟨Z2754,(zp false [3,20,39] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨bk1.2.2.2.1.2.2,(zp true [11,28] [32] 0 1 (by decide)),bk1.2.2.2.1.2.2,bk1.2.2.2.1.2.2⟩,⟨Z1413,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u26 26) u90 90),Z1413,Z1413⟩,⟨(R u120 Z2091 120),(zp true [22,37,47] [] 0 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [25,41] [16] 1 0 (by decide)) u26 26) u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1573,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1573,Z1573⟩,⟨bk45.1.2.1.2.1,(R (R (R (zp true [25,61,62] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3280,(zp false [6,39,54] [] 0 0 (by decide)),Z3280,Z3280⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 33 1 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1082,(zp true [7,14,35] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1780,(zp true [19,22,47] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zb 57 3 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨(R u120 (R u88 Z1236 88) 120),(zp true [7,35,62] [] 0 0 (by decide)),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R Z1993 u70 70),(zp true [21,28,38] [] 0 0 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2811 u56 56),(zp false [3,29,33] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,35] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1445,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1445,Z1445⟩,⟨Z2178,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u90 90),Z2178,Z2178⟩,⟨Z3075,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z3075,Z3075⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1589,(zp true [14,22,31] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk45.2.2.1.1.2.1,(zp true [28,37,47] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3353,(zp false [17,18,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 39 0 (by decide)),(zp false [20,51,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1113,(zp true [7,21,22] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1858,(zp true [19,31,38] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,5,24] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z334,(zb 61 5 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),Z334⟩,⟨(R Z1279 u26 26),(zp true [11,14,21] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2047,(zp true [21,38,62] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u120 (R u88 Z2873 88) 120),(zp false [3,51,54] [] 0 0 (by decide)),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z607,(zp true [21,37] [16] 1 0 (by decide)),Z607,Z607⟩,⟨Z1490,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1490,Z1490⟩,⟨bk107.2.1.1.1.1,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3176,(zp false [6,17,39] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z941,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z941,Z941⟩,⟨Z1610,(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp true [31,37,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3462,(zp false [17,27,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z163,(zb 47 0 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),Z163⟩,⟨Z1162,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z1162,Z1162⟩,⟨Z1888,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1888,Z1888⟩,⟨(R u120 Z2673 120),(zp false [3,9,39] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z357,(zp true [7,35] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1385,(zp true [11,19,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R Z2075 u56 56),(R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1517,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1517,Z1517⟩,⟨bk43.2.1.2.2.2.2,(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3252,(zp false [6,27,33] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z991,(zp true [37,62] [32] 0 1 (by decide)),Z991,Z991⟩,⟨(R u16 Z1628 16),(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.1.2.1.2.2,(zp true [35,37,38] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3517,(zp false [17,39,54] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 20 5 (by decide)),(zp false [17,51,63] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z999,(zp true [41,62] [16] 1 0 (by decide)),Z999,Z999⟩,⟨Z1638,(zp true [14,35,62] [] 0 0 (by decide)),Z1638,Z1638⟩,⟨bk113.1.1.1.2.2.2,(zp true [35,38,62] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z182,(m.conC 10 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),Z182⟩,⟨Z1167,(R (R (zp true [7,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1167,Z1167⟩,⟨bk109.1.1.2.1.1,(zp true [21,22,31] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.2.1.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z366,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),Z366,Z366⟩,⟨Z1391,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1391,Z1391⟩,⟨Z2080,(zp true [22,28,31] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2958,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),Z2958,Z2958⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (zp true [25,26] [32] 0 1 (by decide)) u26 26) u90 90),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1534,(zp true [11,47,62] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk107.2.1.2.1.2.2,(R (R (R (zp true [25,38,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3262,(zp false [6,29,39] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 29 3 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u88 Z1034 88),(zp true [7,11,37] [] 0 0 (by decide)),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.1,(zp true [38,41,62] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 53 5 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1187,(zp true [7,31,38] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1965,(zp true [21,26,35] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u120 Z2772 120),(zp false [3,24,39] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [11,47] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1422,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1422,Z1422⟩,⟨Z2097,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z2097,Z2097⟩,⟨bk107.2.2.2.1.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z785 16),(R (R (R (zp true [25,59] [16] 1 0 (by decide)) u26 26) u90 90) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1578,(zp true [14,21,28] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.2.1.1.2.1,(zp true [26,37,38] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u120 Z3310 120),(zp false [6,51,57] [] 0 0 (by decide)),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 35 1 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1091,(zp true [7,14,62] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [19,25,38] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.1,(zp false [17,29] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z310,(zb 59 2 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),Z310⟩,⟨(R u88 Z1241 88),(zp true [7,38,47] [] 0 0 (by decide)),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2008,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z2008,Z2008⟩,⟨(R u120 Z2818 120),(zp false [3,29,57] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R Z1462 u90 90) u124 124),(zp true [11,26,62] [] 0 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2202,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u90 90),Z2202,Z2202⟩,⟨bk45.2.2.2.1.1,(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z899,(zp true [28,41] [32] 0 1 (by decide)),Z899,Z899⟩,⟨Z1594,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1594,Z1594⟩,⟨bk45.2.1.2.1.2.1,(zp true [31,35,37] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3378,(zp false [17,20,29] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 41 1 (by decide)),(zp false [27,29,33] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u88 Z1125 88),(zp true [7,21,37] [] 0 0 (by decide)),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1874,(zp true [19,31,62] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2648,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),Z2648,Z2648⟩⟩,⟨⟨Z343,(zb 62 3 (by decide)),Z343,Z343⟩,⟨Z1299,(zp true [11,14,35] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨Z2053,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z2053,Z2053⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [22,25] [32] 0 1 (by decide)) u26 26) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1501,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1501,Z1501⟩,⟨bk107.2.1.1.2.1.1,(R (R (zp true [25,35,37] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3183,(zp false [6,18,20] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨Z962,(zp true [35,38] [32] 0 1 (by decide)),Z962,Z962⟩,⟨Z1615,(zp true [14,28,41] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨(R u16 Z2455 16),(zp true [31,38,62] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3488,(zp false [17,29,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 24 1 (by decide)),(zp false [17,57,63] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1009,(zp true [47,62] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1652,(zp true [14,37,62] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨bk113.1.1.2.2.1,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z187,(zb 48 2 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),Z187⟩,⟨(R u88 Z1175 88),(R (R (zp true [7,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,22,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u88 Z385 88),(zp true [11,14] [32] 0 1 (by decide)),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1398,(zp true [11,21,37] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨Z2084,(zp true [22,31,47] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R Z2971 u26 26),(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [25,31] [32] 0 1 (by decide)) u26 26) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [14,19,22] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk107.2.1.2.2.1.2,(R (R (R (zp true [25,41,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3267,(zp false [6,29,57] [] 0 0 (by decide)),Z3267,Z3267⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 5 (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1064,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z1064,Z1064⟩,⟨Z1756,(zp true [19,21,31] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.2.1.2.2,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 3 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1193,(zp true [7,31,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1975,(zp true [21,26,47] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2801,(zp false [3,27,39] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z486 78),(zp true [11,62] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1432,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1432,Z1432⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z3047 u124 124),(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z795 16),(R (R (zp true [25,62] [16] 1 0 (by decide)) u26 26) u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1582,(zp true [14,21,38] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.1.2.2.1.1,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3320,(zp false [9,29,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 1 (by decide)),(zp false [20,30,63] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1100,(zp true [7,19,35] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [29,63] [40] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z321,(m.conC 0 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z321⟩,⟨(R u120 (R u88 Z1246 88) 120),(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z2021,(zp true [21,37,41] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u120 Z2822 120),(zp false [3,33,39] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [19,25] [16] 1 0 (by decide)) u26 26) u90 90),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1466,(zp true [11,28,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u90 90),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z907 u26 26),(zp true [28,62] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1603,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u90 90),Z1603,Z1603⟩,⟨bk109.2.1.2.2.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3390,(zp false [17,20,54] [] 0 0 (by decide)),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z141,(zb 42 0 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),Z141⟩,⟨(R u88 Z1134 88),(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1878,(zp true [19,35,47] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨Z2652,(zp false [3,6,27] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z348,(zp true [7,14] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R Z1305 u90 90),(zp true [11,14,47] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2060,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z2060,Z2060⟩,⟨(R u120 (R u88 Z2886 88) 120),(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R Z639 u14 14),(zp true [22,37] [32] 0 1 (by decide)),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1507,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1507,Z1507⟩,⟨(R u107 Z2241 107),(R (R (R (zp true [25,35,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3232,(zp false [6,20,29] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z982,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z982,Z982⟩,⟨Z1619,(zp true [14,28,62] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨(R Z2484 u80 80),(zp true [31,41,62] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3495,(zp false [17,30,39] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 27 0 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u88 Z1021 88),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u88 Z1662 88),(zp true [14,38,62] [] 0 0 (by decide)),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z191,(zb 51 1 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z191⟩,⟨(R u88 Z1179 88),(zp true [7,26,47] [] 0 0 (by decide)),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1946,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1946,Z1946⟩,⟨Z2742,(zp false [3,20,29] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (R (zp true [11,25] [16] 1 0 (by decide)) u26 26) u90 90),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1408,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1408,Z1408⟩,⟨Z2088,(zp true [22,35,47] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [25,37] [32] 0 1 (by decide)) u26 26) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u78 Z1559 78),(zp true [14,19,38] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u90 90),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3274,(zp false [6,33,51] [] 0 0 (by decide)),Z3274,Z3274⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 31 5 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1070,(zp true [7,14,21] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1775,(zp true [19,22,35] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z269 u14 14),(zb 57 0 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨(R u88 Z1232 88),(zp true [7,35,47] [] 0 0 (by decide)),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1990,(zp true [21,28,31] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R Z2808 u56 56),(zp false [3,27,57] [] 0 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z500,(R (R (zp true [14,25] [16] 1 0 (by decide)) u26 26) u90 90),Z500,Z500⟩,⟨(R Z1437 u26 26),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u90 90),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2175,(R (R (zp true [25,26,35] [] 0 0 (by decide)) u26 26) u90 90),Z2175,Z2175⟩,⟨Z3067,(R (zp false [5,33,57] [] 0 0 (by decide)) u70 70),Z3067,Z3067⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [26,37] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1586,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1586,Z1586⟩,⟨bk109.2.1.2.1.1,(zp true [28,31,47] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3328,(zp false [17,18,30] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 1 (by decide)),(zp false [20,39,54] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1104,(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),Z1104,Z1104⟩,⟨Z1850,(zp true [19,28,47] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.2,(zp false [57,63] [40] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z330,(m.conC 7 (by decide)),(zp false [39,57,63] [] 0 0 (by decide)),Z330⟩,⟨(R Z1275 u26 26),(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2043,(zp true [21,37,62] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u120 Z2869 120),(zp false [3,39,54] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [21,25] [32] 0 1 (by decide)) u26 26) u90 90),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1472,(zp true [11,31,41] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3169,(zp false [6,17,27] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨Z932,(zp true [31,47] [16] 1 0 (by decide)),Z932,Z932⟩,⟨Z1607,(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u90 90),Z1607,Z1607⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [31,37,47] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3417,(zp false [17,27,29] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z160,(zb 44 2 (by decide)),(zp false [27,33,51] [] 0 0 (by decide)),Z160⟩,⟨Z1159,(zp true [7,22,37] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1885,(zp true [19,37,62] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u120 Z2661 120),(zp false [3,6,51] [] 0 0 (by decide)),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z353,(zp true [7,26] [32] 0 1 (by decide)),Z353,Z353⟩,⟨Z1362,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u26 26) u90 90),Z1362,Z1362⟩,⟨(R Z2072 u56 56),(R (R (zp true [22,25,35] [] 0 0 (by decide)) u26 26) u90 90),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2916,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [22,47] [16] 1 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1514,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1514,Z1514⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3237,(zp false [6,20,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z986,(zp true [37,47] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1624,(zp true [14,31,41] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨bk49.1.1.1.2.1,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3501,(zp false [17,33,63] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 28 1 (by decide)),(zp false [18,27,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u88 Z1028 88),(R (R (zp true [7,11,25] [] 0 0 (by decide)) u26 26) u90 90),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1674 u80 80),(zp true [14,41,62] [] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨bk113.1.1.1.1.1,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 51 5 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R u88 Z1183 88),(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1956,(R (R (R (zp true [21,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z1956,Z1956⟩,⟨(R Z2755 u56 56),(zp false [3,20,51] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1418,(zp true [11,22,31] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨(R u120 Z2092 120),(R (zp true [22,37,61] [] 0 0 (by decide)) u126 126),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2999,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2999,Z2999⟩⟩,⟨⟨Z776,(R (R (zp true [25,41] [32] 0 1 (by decide)) u26 26) u90 90),Z776,Z776⟩,⟨Z1574,(zp true [14,19,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u45 Z2312 45),(zp true [26,28,47] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3283,(zp false [6,39,57] [] 0 0 (by decide)),Z3283,Z3283⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 33 2 (by decide)),(zp false [20,27,63] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1083,(zp true [7,14,37] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨Z1781,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 57 4 (by decide)),(zp false [30,33,57] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨(R u120 (R u88 Z1237 88) 120),(zp true [7,37,38] [] 0 0 (by decide)),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨(R Z1994 u70 70),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2812 u56 56),(zp false [3,29,39] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [14,37] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1447,(zp true [11,26,31] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨Z2195,(R (R (R (zp true [25,26,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z2195,Z2195⟩,⟨Z3077,(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),Z3077,Z3077⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [26,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1590,(zp true [14,22,35] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk45.2.2.1.1.1,(zp true [28,38,47] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3357,(zp false [17,18,54] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 39 1 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1114,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u26 26) u90 90),Z1114,Z1114⟩,⟨Z1859,(zp true [19,31,41] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z335,(zb 62 0 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),Z335⟩,⟨Z1280,(zp true [11,14,22] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z2048,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z2048,Z2048⟩,⟨(R u120 Z2874 120),(zp false [3,51,63] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z612 u80 80),(zp true [21,41] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1493,(zp true [11,31,62] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3179,(zp false [6,17,51] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z957,(zp true [31,62] [16] 1 0 (by decide)),Z957,Z957⟩,⟨Z1611,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u90 90),Z1611,Z1611⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [31,38,41] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3463,(zp false [17,27,63] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z164,(zb 47 1 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),Z164⟩,⟨Z1163,(zp true [7,22,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1889,(zp true [19,47,62] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2678 u124 124),(zp false [3,17,29] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u16 Z358 16),(zp true [7,37] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1387,(zp true [11,19,47] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2076,(R (R (R (zp true [22,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),Z2076,Z2076⟩,⟨Z2946,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1519,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1519,Z1519⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp true [25,37,62] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3255,(zp false [6,27,39] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨Z992,(zp true [38,47] [16] 1 0 (by decide)),Z992,Z992⟩,⟨Z1629,(zp true [14,31,62] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk49.1.1.2.2.2.2,(zp true [35,37,47] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3519,(zp false [17,39,57] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 22 0 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z1003,(zp true [41,62] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨(R u16 Z1641 16),(zp true [14,37,47] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.1.1.1.2.2,(zp true [35,41,47] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z184,(zb 47 5 (by decide)),(zp false [27,54,63] [] 0 0 (by decide)),Z184⟩,⟨Z1168,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1168,Z1168⟩,⟨bk109.1.1.2.2.1,(zp true [21,22,37] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.1.1,(zp false [3,17,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u16 Z368 16),(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1393,(zp true [11,21,26] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨(R u120 Z2081 120),(zp true [22,28,47] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2963,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z2963,Z2963⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R (zp true [25,28] [16] 1 0 (by decide)) u26 26) u90 90),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [25,38,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3263,(zp false [6,29,51] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 30 0 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1039,(zp true [7,11,38] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1731,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1731,Z1731⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 54 0 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1188,(zp true [7,31,47] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1967,(zp true [21,26,37] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u120 Z2776 120),(zp false [3,27,29] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z483 u26 26),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1423,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1423,Z1423⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z786 16),(R (R (R (zp true [25,59] [32] 0 1 (by decide)) u26 26) u90 90) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1579,(zp true [14,21,31] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.2.1.1.2.2.2,(zp true [26,37,47] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R (R Z3313 u124 124) u126 126),(zp false [6,53,57] [] 0 0 (by decide)),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 35 2 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1093,(zp true [7,19,22] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z315,(m.conC 8 (by decide)),(zp false [33,39,63] [] 0 0 (by decide)),Z315⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2017,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z2017,Z2017⟩,⟨(R u120 Z2819 120),(zp false [3,29,63] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [11,28,35] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2203,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u26 26) u90 90),Z2203,Z2203⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z904 u26 26),(zp true [28,47] [32] 0 1 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1599,(zp true [14,22,62] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk109.2.2.1.1.1,(zp true [31,35,38] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3380,(zp false [17,20,30] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 41 2 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1128,(zp true [7,21,38] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1875,(zp true [19,35,37] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2649 u56 56),(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z344,(zb 62 4 (by decide)),Z344,Z344⟩,⟨(R Z1301 u90 90),(zp true [11,14,37] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2054,(zp true [21,47,62] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (zp false [5,6,27] [] 0 0 (by decide)) u70 70),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z617 u80 80),(zp true [22,28] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1503,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1503,Z1503⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [25,35,38] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3184,(zp false [6,18,29] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨Z967,(zp true [35,41] [32] 0 1 (by decide)),Z967,Z967⟩,⟨Z1616,(zp true [14,28,47] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨Z2456,(zp true [31,41,47] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3489,(zp false [17,29,54] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 24 2 (by decide)),(zp false [18,20,27] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨(R u88 Z1016 88),(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u88 Z1653 88),(zp true [14,38,47] [] 0 0 (by decide)),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z188,(zb 48 4 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z188⟩,⟨(R u88 Z1176 88),(R (R (R (zp true [7,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨bk109.1.2.1.1.1,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u26 26) u90 90),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z386,(zp true [11,21] [16] 1 0 (by decide)),Z386,Z386⟩,⟨Z1400,(zp true [11,21,38] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R u120 Z2085 120),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R Z2972 u26 26),(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z750,(R (R (zp true [25,35] [16] 1 0 (by decide)) u26 26) u90 90),Z750,Z750⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R (zp true [14,19,25] [] 0 0 (by decide)) u26 26) u90 90),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp true [25,41,62] [] 0 0 (by decide)) u26 26) u90 90),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3268,(zp false [6,29,63] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 31 0 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1065,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z1065,Z1065⟩,⟨Z1768,(zp true [19,21,37] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 54 5 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),(R Z244 u70 70)⟩,⟨Z1194,(zp true [7,35,37] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨Z1980,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1980,Z1980⟩,⟨Z2802,(zp false [3,27,51] [] 0 0 (by decide)),Z2802,Z2802⟩⟩,⟨⟨(R u78 Z492 78),(zp true [14,21] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1433,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1433,Z1433⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3057,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),Z3057,Z3057⟩⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [25,62] [32] 0 1 (by decide)) u26 26) u90 90),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1583,(zp true [14,21,41] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk109.1.2.1.2.2.1,(zp true [26,47,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3322,(zp false [9,29,63] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 37 3 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1101,(zp true [7,19,38] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1837,(zp true [19,26,31] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,63] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z323,(m.conC 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z323⟩,⟨(R u120 (R u88 Z1247 88) 120),(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z2022,(zp true [21,37,47] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u120 Z2823 120),(zp false [3,33,57] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [19,25] [32] 0 0 (by decide)) u26 26) u90 90),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1467,(zp true [11,31,35] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.1.1.1,(R (R (R (zp true [25,28,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [6,9,39] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R Z908 u26 26),(zp true [31,35] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1604,(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u90 90),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3392,(zp false [17,20,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z148,(zb 42 2 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),Z148⟩,⟨(R u88 Z1136 88),(zp true [7,21,62] [] 0 0 (by decide)),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1879,(zp true [19,37,47] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2653 u56 56),(zp false [3,6,29] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z349,(zp true [7,22] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1306,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1306,Z1306⟩,⟨Z2062,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z2062,Z2062⟩,⟨(R u120 Z2887 120),(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [22,38] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1509,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1509,Z1509⟩,⟨Z2242,(R (R (R (zp true [25,35,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z2242,Z2242⟩,⟨Z3234,(zp false [6,20,30] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z983,(zp true [35,62] [32] 0 1 (by decide)),Z983,Z983⟩,⟨Z1620,(zp true [14,31,35] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨(R Z2485 u80 80),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3496,(zp false [17,30,54] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 27 1 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u88 Z1022 88),(zp true [7,11,14] [] 0 0 (by decide)),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1664,(zp true [14,41,47] [] 0 0 (by decide)),Z1664,Z1664⟩,⟨bk113.1.1.2.2.2.1,(zp true [37,38,47] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z192,(zb 51 2 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z192⟩,⟨(R u88 Z1180 88),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1949,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u26 26) u90 90),Z1949,Z1949⟩,⟨Z2751,(zp false [3,20,30] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨Z406,(R (R (zp true [11,25] [32] 0 1 (by decide)) u26 26) u90 90),Z406,Z406⟩,⟨Z1409,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1409,Z1409⟩,⟨(R u120 Z2089 120),(zp true [22,35,62] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [25,38] [16] 1 0 (by decide)) u26 26) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(zp true [14,19,41] [] 0 0 (by decide)),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨bk45.1.2.2.1.1,(R (R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u26 26) u90 90) u124 124) u126 126),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3276,(zp false [6,39,51] [] 0 0 (by decide)),Z3276,Z3276⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 11 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1076,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z1076,Z1076⟩,⟨Z1778,(zp true [19,22,37] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.1.1,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z270,(zb 57 1 (by decide)),(zp false [29,53,63] [] 0 0 (by decide)),Z270⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R Z1991 u70 70),(zp true [21,28,35] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2809 u56 56),(zp false [3,27,63] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1439 u26 26),(R (R (R (zp true [11,25,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2176,(R (R (zp true [25,26,38] [] 0 0 (by decide)) u26 26) u90 90),Z2176,Z2176⟩,⟨Z3070,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),Z3070,Z3070⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [26,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1587,(zp true [14,21,62] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u109 Z2328 109),(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,(zp false [17,18,39] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 2 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1105,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Z1105,Z1105⟩,⟨Z1853,(zp true [19,31,35] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z331,(zb 61 2 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z331⟩,⟨(R Z1276 u26 26),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2044,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z2044,Z2044⟩,⟨(R u120 (R u88 Z2870 88) 120),(zp false [3,39,57] [] 0 0 (by decide)),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [21,31] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1473,(zp true [11,31,47] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u26 26) u90 90),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3171,(zp false [6,17,29] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨(R Z933 u90 90),(zp true [31,47] [32] 0 1 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1608,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u90 90),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3418,(zp false [17,27,51] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z161,(zb 44 4 (by decide)),(zp false [27,33,57] [] 0 0 (by decide)),Z161⟩,⟨Z1160,(zp true [7,22,47] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1886,(zp true [19,38,47] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u120 Z2666 120),(zp false [3,6,54] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z354,(zp true [7,28] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1365,(zp true [11,19,26] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R Z2073 u56 56),(R (R (zp true [22,25,37] [] 0 0 (by decide)) u26 26) u90 90),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [22,47] [32] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1515,(zp true [11,38,62] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk43.2.1.2.1.1,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3246,(zp false [6,20,54] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨Z988,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z988,Z988⟩,⟨Z1625,(zp true [14,31,47] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.1.1.2.2.1,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3503,(zp false [17,39,51] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 28 5 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1031,(zp true [7,11,28] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u113 Z2521 113),(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 53 0 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),bk1.2.2.1.1.2.1⟩,⟨(R u88 Z1184 88),(zp true [7,28,62] [] 0 0 (by decide)),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1959,(R (R (R (zp true [21,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z1959,Z1959⟩,⟨(R Z2756 u56 56),(zp false [3,20,54] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1419,(zp true [11,22,37] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨Z2093,(zp true [22,38,47] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [25,47] [16] 0 0 (by decide)) u26 26) u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1575,(zp true [14,21,22] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.1.2.2.2.1,(zp true [26,31,38] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u120 Z3298 120),(zp false [6,39,63] [] 0 0 (by decide)),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 33 4 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1088,(zp true [7,14,47] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨Z1782,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z300,(m.conC 2 (by decide)),(zp false [30,51,63] [] 0 0 (by decide)),Z300⟩,⟨(R u88 Z1238 88),(zp true [7,37,47] [] 0 0 (by decide)),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z1995 u70 70),(zp true [21,28,62] [] 0 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2815 120),(zp false [3,29,51] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1456,(zp true [11,26,35] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨Z2196,(R (R (R (zp true [25,26,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z2196,Z2196⟩,⟨Z3078,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),Z3078,Z3078⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [28,31] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1591,(zp true [14,22,41] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk45.2.2.1.1.2.2,(zp true [28,41,62] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3372,(zp false [17,18,57] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 39 2 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1115,(zp true [7,21,26] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1862,(zp true [19,31,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z336,(m.conC 6 (by decide)),Z336,Z336⟩,⟨Z1292,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u90 90),Z1292,Z1292⟩,⟨Z2049,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨(R u120 (R u88 Z2875 88) 120),(zp false [3,57,63] [] 0 0 (by decide)),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1494,(zp true [11,35,38] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk107.1.2.2.1.2.1,(R (R (R (zp true [25,31,59] [] 0 0 (by decide)) u26 26) u90 90) u124 124),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3180,(zp false [6,17,53] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨Z958,(zp true [31,62] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1612,(zp true [14,26,47] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [31,38,47] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3464,(zp false [17,29,30] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z172,(zb 47 2 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),Z172⟩,⟨Z1164,(R (R (zp true [7,25,26] [] 0 0 (by decide)) u26 26) u90 90),Z1164,Z1164⟩,⟨Z1890,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1890,Z1890⟩,⟨Z2681,(zp false [3,17,33] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z360,(zp true [7,47] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1388,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1388,Z1388⟩,⟨Z2077,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u26 26) u90 90) u126 126),Z2077,Z2077⟩,⟨Z2947,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z2947,Z2947⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1521,(zp true [11,41,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [25,38,41] [] 0 0 (by decide)) u26 26) u90 90),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3258,(zp false [6,27,51] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨Z993,(zp true [41,47] [32] 0 1 (by decide)),Z993,Z993⟩,⟨(R u16 Z1631 16),(zp true [14,35,41] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2505 49),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3521,(zp false [17,51,53] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
