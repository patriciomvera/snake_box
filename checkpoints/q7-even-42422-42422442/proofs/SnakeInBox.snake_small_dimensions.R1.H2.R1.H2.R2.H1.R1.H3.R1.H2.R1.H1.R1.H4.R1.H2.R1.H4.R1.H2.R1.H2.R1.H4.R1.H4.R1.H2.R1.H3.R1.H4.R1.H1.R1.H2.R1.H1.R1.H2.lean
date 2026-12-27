import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s31939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 10994736881380184383498) (lf 7379454321087469649950) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 128107668971721) (lf 8560036922513145774088) (lf 128107668971721) (lf 128107668971721)) (lf 1049465172316979368)) (node (node (lf 900812294652502148) (lf 3244397) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040452267) (lf 8855355982071061905448) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434569) (lf 6936804515414115024916) (lf 62127843434569) (lf 62127843434569)) (lf 62129856946225)) (node (node (lf 10268893331) (lf 95668786282536) (lf 10268893331) (lf 10268893331)) (node (lf 3825655849) (lf 123158993305676) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 8781695105466144456742) (lf 5973385289) (lf 5973385289)) (lf 17114783987)) (node (node (lf 10846928735012546469894) (lf 113263120072776) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4362575929) (lf 950362886608748582) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 9445795916415010439224) (lf 876645) (lf 876645)) (lf 70927023611969))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 123155906297886) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893197963) (lf 7674692286165279014920) (lf 13893197963) (lf 13893197963)) (lf 15772246187)) (node (node (lf 1679499) (lf 3424633) (lf 1679499) (lf 1679499)) (node (lf 62126769446953) (lf 7600878308063751618604) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178579145) (lf 6936741473815424745508) (lf 132505178579145) (lf 132505178579145)) (lf 111225898279995991998988336)) (node (node (lf 84122774184073) (lf 105564659515436) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487963) (lf 8265060179407863906358) (lf 33539064487963) (lf 33539064487963)) (node (lf 761931) (lf 9445561721537805353002) (lf 761931) (lf 761931)) (lf 13872528069060857757752)) (node (node (lf 22542605918217) (lf 139654083887216) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695665) (lf 1153044111562899498) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 9445777904215524180028) (lf 7315693605) (lf 7315693605)) (lf 141303352131776))) (node (node (node (lf 2617319431) (lf 3342673) (lf 2617319431) (lf 2617319431)) (node (lf 12685025453) (lf 8855355976573503766558) (lf 12685025453) (lf 12685025453)) (node (lf 130306155323589) (lf 6494001589552452780046) (lf 130306155323589) (lf 130306155323589)) (lf 1067481769849749676)) (node (node (lf 113811198828687) (lf 3441023) (lf 113811198828687) (lf 113811198828687)) (node (lf 864788446912544936) (lf 7600923345159537033262) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 102762974726248130400632900) (lf 6936804524210208047140) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419347121)) (node (node (lf 1532059) (lf 131953073193006) (lf 1532059) (lf 1532059)) (node (lf 12953559227) (lf 9371954901322555981888) (lf 12953559227) (lf 12953559227)) (node (lf 2056347) (lf 6936777509209513541680) (lf 2056347) (lf 2056347)) (lf 8255348845)) (node (node (lf 57727649128457) (lf 7379472332187444281368) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026937276964839556) (lf 1044957721713770556) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7449944167) (lf 9445831973799331790956) (lf 7449944167) (lf 7449944167)) (lf 3178773))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 105564391079976) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967755) (lf 7231970431693979353102) (lf 131405666967755) (lf 131405666967755)) (lf 140203907735783)) (node (node (lf 1243006692703223812) (lf 123155503644696) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 30239992635415) (lf 123157785346106) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777875) (lf 9445831934216913190948) (lf 1777875) (lf 1777875)) (lf 16443662515)) (node (node (lf 6510092319) (lf 123157516910646) (lf 6510092319) (lf 6510092319)) (node (lf 17114292407) (lf 950362884998135822) (lf 17114292407) (lf 17114292407)) (node (lf 778319) (lf 9445795912016963928112) (lf 778319) (lf 778319)) (lf 141304358985967)) (node (node (lf 128105521160357) (lf 8264979098121896673304) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 1153055659186454644) (lf 57729259970569) (lf 57729259970569)) (lf 7047274569) (lf 3227943)))) (node (node (node (node (lf 1161938600137375748) (lf 3359035) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 102816082649227) (lf 6715389548831227346974) (lf 102816082649227) (lf 102816082649227)) (node (lf 7969930299079227113608) (lf 6789167505832317108232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449976939)) (node (node (lf 2885902347) (lf 3211631) (lf 2885902347) (lf 2885902347)) (node (lf 131403384938639) (lf 8855446054063609479208) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 8707709960891962720276) (lf 62128917192781) (lf 62128917192781)) (lf 70926084202577)) (node (node (lf 10671546515) (lf 105564391079976) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 139651802185806) (lf 3825541145) (lf 3825541145)) (node (lf 794713) (lf 6936768498711723900970) (lf 794713) (lf 794713)) (lf 16577781943)) (node (node (lf 10847144912193109417990) (lf 139651399532616) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 70922862534705) (lf 1004399485335765034) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925349) (lf 8707746011679214305340) (lf 1925349) (lf 1925349)) (lf 8657969217))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 59927477755949) (lf 7822239229252087496734) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928820162629) (lf 9002857859474782650376) (lf 59928820162629) (lf 59928820162629)) (lf 7584194605)) (node (node (lf 112161729888388) (lf 3539321) (lf 112161729888388) (lf 112161729888388)) (node (lf 11216124835161333678124) (lf 8855355984270085161004) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1080978823360118984) (lf 8781415881189735350308) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 141303419363565)) (node (node (lf 119309428007061) (lf 116559775957036) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685107371) (lf 9371900852629469298742) (lf 12685107371) (lf 12685107371)) (node (lf 104576584825608356753915930) (lf 8707709972986590625834) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13872528067960540692536)) (node (node (lf 57727649128487) (lf 7526983234382605828120) (lf 57727649128487) (lf 57727649128487)) (node (lf 11953940561512800755716) (lf 950367285326413872) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906709733) (lf 9003083068043453907004) (lf 15906709733) (lf 15906709733)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 3473749) (lf 4765048839) (lf 4765048839)) (node (lf 15906349229) (lf 9371873817837565493278) (lf 15906349229) (lf 15906349229)) (node (lf 14832738501) (lf 6936741461720796839950) (lf 14832738501) (lf 14832738501)) (lf 62129856929839)) (node (node (lf 927837191354310794) (lf 86871619387416) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1080969475564863656) (lf 9371810776238875213870) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134704738771141) (lf 7674692301558441803812) (lf 134704738771141) (lf 134704738771141)) (lf 132506789224625)) (node (node (lf 1269909) (lf 1572928) (lf 1269909) (lf 1269909)) (node (lf 12953542839) (lf 9371954905720602493000) (lf 12953542839) (lf 12953542839)) (node (lf 6510321741) (lf 9445561724836340236336) (lf 6510321741) (lf 6510321741)) (lf 7852630077)) (node (node (lf 92919941079177) (lf 7084333434206809341976) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893181639) (lf 1062972120223285308) (lf 13893181639) (lf 13893181639)) (lf 7449927719) (lf 3424537))) (node (node (node (lf 9740205152083657170950) (lf 3514795) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318524510351) (lf 123156577386536) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 9002857862773317533710) (lf 113813078204559) (lf 113813078204559)) (lf 132507191861423)) (node (node (lf 10268876947) (lf 94568603549726) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957927) (lf 112163071557696) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777815) (lf 8781442903887011250214) (lf 1777815) (lf 1777815)) (lf 958549)) (node (node (lf 1315106069726691365) (lf 112162668904506) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 12282355871) (lf 950352990869733412) (lf 12282355871) (lf 12282355871)) (node (lf 1827023) (lf 7231970454783723536440) (lf 1827023) (lf 1827023)) (lf 17114816759)) (node (node (lf 128104984289417) (lf 7600959361861928157208) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 6936642379230459625480) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7047028777) (lf 3195179)))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1138823) (lf 1138823)) (node (lf 1053937981860438154) (lf 7822203200455068467230) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8560262142083443753096) (lf 8560081958509419560968) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040960235)) (node (node (lf 1400971) (lf 3375473) (lf 1400971) (lf 1400971)) (node (lf 35737416622125) (lf 7527055302971760164908) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473473078755400) (lf 9445795896623801139220) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 62129722695761)) (node (node (lf 12282159239) (lf 116559507521576) (lf 12282159239) (lf 12282159239)) (node (lf 101717107875993) (lf 131956428636256) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272277) (lf 8781442906086034505770) (lf 15101272277) (lf 15101272277)) (lf 8658018361)) (node (node (lf 819750800968704134) (lf 139651667968076) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12953559225) (lf 1004406082405629994) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 8560226102284798001212) (lf 1990891) (lf 1990891)) (lf 8657838145))) (node (node (node (lf 1351813) (lf 3391821) (lf 1351813) (lf 1351813)) (node (lf 11879686315) (lf 7822257243650597011486) (lf 11879686315) (lf 11879686315)) (node (lf 12249124504285802504266) (lf 9003056017858387312648) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 132507057873101)) (node (node (lf 9961593105863866925062) (lf 3391869) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030849709) (lf 109962840309806) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 6936768495413189017636) (lf 1728595) (lf 1728595)) (lf 132507192074449)) (node (node (lf 972878684850667668) (lf 1425454) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12550758555) (lf 7822338323837052616762) (lf 12550758555) (lf 12550758555)) (node (lf 1827019) (lf 8707800044979138199594) (lf 1827019) (lf 1827019)) (lf 8523833459)) (node (node (lf 31339370061861) (lf 6715371531134182948888) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377215173) (lf 1062972119417978928) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443613413) (lf 9445831951809099235396) (lf 16443613413) (lf 16443613413)) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349391) (lf 9372026940224896368670) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 7231916388498450808846) (lf 1695823) (lf 1695823)) (lf 61029808201775)) (node (node (lf 1543675923) (lf 1245208) (lf 1543675923) (lf 1543675923)) (node (lf 133053390700723) (lf 102266795671606) (lf 133053390700723) (lf 133053390700723)) (node (lf 8117540287063797563540) (lf 9002857874867945439268) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8892402629997261095088)) (node (node (lf 120958896783508) (lf 1736788) (lf 120958896783508) (lf 120958896783508)) (node (lf 12953510063) (lf 9372026969911710318676) (lf 12953510063) (lf 12953510063)) (node (lf 761933) (lf 8707709976285125509168) (lf 761933) (lf 761933)) (lf 14020102023849020457020)) (node (node (lf 128104984289447) (lf 109961363914776) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 1153037515701092412) (lf 1646665) (lf 1646665)) (lf 16577798375) (lf 3178789))) (node (node (node (lf 110512261111943) (lf 3342691) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403519221927) (lf 8264979106917989695528) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297806) (lf 8781713106670514438158) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8855513644349823500462)) (node (node (lf 117108257235077) (lf 105563719991326) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 131954281152576) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827015) (lf 7231970444888118886438) (lf 1827015) (lf 1827015)) (lf 134706416615636)) (node (node (lf 125905692598437) (lf 139650460008506) (lf 125905692598437) (lf 125905692598437)) (node (lf 864793395251757214) (lf 950362886474530852) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 8657838161) (lf 8781496956978144444472) (lf 8657838161) (lf 8657838161)) (lf 2105473)) (node (node (lf 8560081976655523119240) (lf 7822347312344609701912) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035271) (lf 6493992579054663139336) (lf 128107132035271) (lf 128107132035271)) (lf 128108608430249) (lf 3391789)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 109961766567966) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 8707691939896383438856) (lf 13893214411) (lf 13893214411)) (lf 16846282987)) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 116559775957036) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085573321) (lf 8560036937906308562980) (lf 123709085573321) (lf 123709085573321)) (lf 70926084153393)) (node (node (lf 3825410069) (lf 95669054717996) (lf 3825410069) (lf 3825410069)) (node (lf 101717040758936) (lf 8264979114614571089974) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101272217) (lf 6936804527508742930474) (lf 15101272217) (lf 15101272217)) (lf 7852597305)) (node (node (lf 1035927981531652230) (lf 131955623329876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 17248559289) (lf 1062965521945559082) (lf 17248559289) (lf 17248559289)) (node (lf 7852597349) (lf 9445669817824467091516) (lf 7852597349) (lf 7852597349)) (lf 141303419248833))) (node (node (node (lf 13221798021) (lf 3440975) (lf 13221798021) (lf 13221798021)) (node (lf 12684992683) (lf 7600923336363444011038) (lf 12684992683) (lf 12684992683)) (node (lf 14027432139) (lf 6493920524759159963662) (lf 14027432139) (lf 14027432139)) (lf 1080994218402152652)) (node (node (lf 113810124955787) (lf 3506557) (lf 113810124955787) (lf 113810124955787)) (node (lf 106114751766697) (lf 7084369475098456277038) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728659) (lf 8781442902787499622436) (lf 1728659) (lf 1728659)) (lf 141303419347177)) (node (node (lf 3959676955) (lf 109962840309806) (lf 3959676955) (lf 3959676955)) (node (lf 4362575931) (lf 8855337980866691924032) (lf 4362575931) (lf 4362575931)) (node (lf 2056403) (lf 9445777894319919530026) (lf 2056403) (lf 2056403)) (lf 17114816699)) (node (node (lf 57728185999397) (lf 7822176175558769311768) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276964864197) (lf 1044951124375568440) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443547813) (lf 9445795942803289505896) (lf 16443547813) (lf 16443547813)) (lf 3326217))) (node (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 8264925063722461151272) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 9002803819577788989454) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 110620845065368920025317422)) (node (node (lf 7748434236364146507923) (lf 109961363914776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 729159) (lf 8707908128071660404772) (lf 729159) (lf 729159)) (lf 1990771)) (node (node (lf 10671546511) (lf 102266795671606) (lf 10671546511) (lf 10671546511)) (node (lf 17114341551) (lf 950362884595482632) (lf 17114341551) (lf 17114341551)) (node (lf 14832804045) (lf 8707908134668730171440) (lf 14832804045) (lf 14832804045)) (lf 115457138711704186634747998)) (node (node (lf 101716705222821) (lf 123155503644696) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729259986953) (lf 1062977069569114216) (lf 57729259986953) (lf 57729259986953)) (lf 16577781927) (lf 3309861))) (node (node (node (lf 756688309476966532) (lf 3309929) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11745452199) (lf 7527172394363048755240) (lf 11745452199) (lf 11745452199)) (node (lf 44535523156041) (lf 8560081965106489327636) (lf 44535523156041) (lf 44535523156041)) (lf 1974385)) (node (node (lf 2080579607) (lf 123155906297886) (lf 2080579607) (lf 2080579607)) (node (lf 1515577) (lf 123158724870216) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 8781496947082539794470) (lf 2023575) (lf 2023575)) (lf 1040503)) (node (node (lf 125355601207428) (lf 123158187999296) (lf 125355601207428) (lf 125355601207428)) (node (lf 1144019870683611294) (lf 1062972118612672548) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 1153045214564942040) (lf 8707908139066776682552) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 8658083905)) (node (node (lf 32438747504683) (lf 9372026936926361485336) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 8707601867903835865096) (lf 128107132035269) (lf 128107132035269)) (lf 132506789159081) (lf 3244337))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 90117) (lf 90117)) (node (lf 10994736881380318601226) (lf 7600815249972386922526) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 119311039013001) (lf 8707610875103090622472) (lf 119311039013001) (lf 119311039013001)) (lf 1080992019110232232)) (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 8855364989270316662824) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192783) (lf 8707691946493453205524) (lf 62128917192783) (lf 62128917192783)) (lf 70926084202601)) (node (node (lf 10671562903) (lf 1376296) (lf 10671562903) (lf 10671562903)) (node (lf 3825655833) (lf 139651667968076) (lf 3825655833) (lf 3825655833)) (node (lf 729173) (lf 8781713119864653971494) (lf 729173) (lf 729173)) (lf 16577880247)) (node (node (lf 10847144912193109426215) (lf 116561655005256) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 70922862567481) (lf 1004406082137194534) (lf 70922862567481) (lf 70922862567481)) (node (lf 876647) (lf 9003083065844430651448) (lf 876647) (lf 876647)) (lf 1056881))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723179) (lf 131951999451166) (lf 59927477723179) (lf 59927477723179)) (node (lf 1053955576194228362) (lf 8560136001704948105224) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 9224444023324234301610)) (node (node (lf 1417349) (lf 3449251) (lf 1417349) (lf 1417349)) (node (lf 11215908654132681343016) (lf 8855256905078282829868) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 132506252353741) (lf 7674611236765148987428) (lf 132506252353741) (lf 132506252353741)) (lf 111225898279995991730552880)) (node (node (lf 101715094462613) (lf 109962706092076) (lf 101715094462613) (lf 101715094462613)) (node (lf 32439015923739) (lf 9371864823832450269238) (lf 32439015923739) (lf 32439015923739)) (node (lf 1007709) (lf 7231970447087142141994) (lf 1007709) (lf 1007709)) (lf 13872528069060857626680)) (node (node (lf 57727112241189) (lf 6346391613663047041048) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620096901296) (lf 950360688256548912) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564549) (lf 8781713131959281877052) (lf 7852564549) (lf 7852564549)) (lf 3187075))) (node (node (node (lf 4764803079) (lf 3375445) (lf 4764803079) (lf 4764803079)) (node (lf 15906250925) (lf 9371864810638310735902) (lf 15906250925) (lf 15906250925)) (node (lf 14027432133) (lf 6936723447322287325198) (lf 14027432133) (lf 14027432133)) (lf 1080994217999302828)) (node (node (lf 783713206178758790) (lf 3473791) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080961229026328744) (lf 7822284274044454305838) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 102762089264516544363790356) (lf 8560118002699601379364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507057660081)) (node (node (lf 10671579283) (lf 139649654702126) (lf 10671579283) (lf 10671579283)) (node (lf 12685107373) (lf 9372026958916594040896) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956932425629850) (lf 6936804530807277813808) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8658002029)) (node (node (lf 57728185999369) (lf 7600833261072361553944) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 1062952873400885308) (lf 5302198343) (lf 5302198343)) (node (lf 7986815079) (lf 9445831974898843418734) (lf 7986815079) (lf 7986815079)) (lf 3277077))) (node (node (node (lf 9740061028098481635332) (lf 3408225) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328842871013457934) (lf 109962437656616) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 114912858300559) (lf 8560136005003482988558) (lf 114912858300559) (lf 114912858300559)) (lf 132507192058063)) (node (node (lf 10182981044251920580612) (lf 131951596797976) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512781245968695318) (lf 131953878499386) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1827033) (lf 6494019617145101828134) (lf 1827033) (lf 1827033)) (lf 9224480056519836713138)) (node (node (lf 6510092313) (lf 131953610063926) (lf 6510092313) (lf 6510092313)) (node (lf 12550791327) (lf 1062965520066510862) (lf 12550791327) (lf 12550791327)) (node (lf 1040479) (lf 9003083061446384140336) (lf 1040479) (lf 1040479)) (lf 17249067259)) (node (node (lf 128104447385737) (lf 7379562404179991855128) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 6493893499862860808200) (lf 57729796874249) (lf 57729796874249)) (lf 7047258185) (lf 3309863)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 8855211861385427648542) (lf 129205167055019) (lf 129205167055019)) (node (lf 8560226109437932765320) (lf 6936741458422261956616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315742763)) (node (node (lf 5033517067) (lf 3244399) (lf 5033517067) (lf 5033517067)) (node (lf 16040452239) (lf 9372026945722454507560) (lf 16040452239) (lf 16040452239)) (node (lf 62128917192777) (lf 8781496937186935144468) (lf 62128917192777) (lf 62128917192777)) (lf 70926084202545)) (node (node (lf 12282159251) (lf 109962437656616) (lf 12282159251) (lf 12282159251)) (node (lf 11511056563710617518104) (lf 123159530176596) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6510288921) (lf 7674638261661448142890) (lf 6510288921) (lf 6510288921)) (lf 1144050111280365750)) (node (node (lf 100617059377319) (lf 113263388508236) (lf 100617059377319) (lf 100617059377319)) (node (lf 8657575993) (lf 950357389318963242) (lf 8657575993) (lf 8657575993)) (node (lf 1990885) (lf 8781532987974186729532) (lf 1990885) (lf 1990885)) (lf 8657838145))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723173) (lf 8855256897381701435422) (lf 59927477723173) (lf 59927477723173)) (node (lf 59929625468997) (lf 9445579717244617195528) (lf 59929625468997) (lf 59929625468997)) (lf 62129722466349)) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678120) (lf 8855392013067104190508) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1080987069898670284) (lf 9002776810074652622884) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507192107217)) (node (node (lf 119309428007049) (lf 123156845821996) (lf 119309428007049) (lf 119309428007049)) (node (lf 138001394393259) (lf 9371954895824997842998) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810643) (lf 8781496949281563050026) (lf 1810643) (lf 1810643)) (lf 2056315)) (node (node (lf 31338833174537) (lf 7822131139562495524888) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953940565910847266820) (lf 1004410480854859824) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16443580645) (lf 9445804925813288452156) (lf 16443580645) (lf 16443580645)) (lf 3326211))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 8265096195010743402526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480325) (lf 6567833601843698991118) (lf 15906480325) (lf 15906480325)) (lf 69826572574799)) (node (node (lf 927837191354310790) (lf 92369177608216) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 63225878470707) (lf 8265060175009817395246) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311307415701) (lf 8560136017098110894116) (lf 119311307415701) (lf 119311307415701)) (lf 141303419117745)) (node (node (lf 1548443) (lf 1638472) (lf 1548443) (lf 1548443)) (node (lf 12953542831) (lf 8855446073854818779212) (lf 12953542831) (lf 12953542831)) (node (lf 794717) (lf 7231970450385677025328) (lf 794717) (lf 794717)) (lf 14020102023849557459036)) (node (node (lf 128104447402149) (lf 100065759117336) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503794375) (lf 1071972722408276028) (lf 15503794375) (lf 15503794375)) (lf 7986798631) (lf 3522841))) (node (node (node (lf 9740205152083657170948) (lf 3162467) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403519221931) (lf 131952670539816) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532717199) (lf 9445579720543152078862) (lf 131405532717199) (lf 131405532717199)) (lf 140203773255855)) (node (node (lf 14295408787) (lf 1294366) (lf 14295408787) (lf 14295408787)) (node (lf 12416639143) (lf 113262583201856) (lf 12416639143) (lf 12416639143)) (node (lf 1728711) (lf 6936804525309719674918) (lf 1728711) (lf 1728711)) (lf 134706416615636)) (node (node (lf 10773348923201055662084) (lf 113262180548666) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 17114259631) (lf 1004396186398179364) (lf 17114259631) (lf 17114259631)) (node (lf 2089183) (lf 7674692312553558081592) (lf 2089183) (lf 2089183)) (lf 17114816751)) (node (node (lf 128105521160329) (lf 7822320290746845429784) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485861384) (lf 8707529810309797806088) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 108807456308923179341512744) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 1053944578930204810) (lf 100066161770526) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 5302231115) (lf 8707655911099364409352) (lf 5302231115) (lf 5302231115)) (lf 16846266603)) (node (node (lf 1663115) (lf 3408241) (lf 1663115) (lf 1663115)) (node (lf 62125695688749) (lf 7822203208151649861676) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858317001) (lf 9445831925420820168724) (lf 114912858317001) (lf 114912858317001)) (lf 62129722695729)) (node (node (lf 1253401) (lf 123156577386536) (lf 1253401) (lf 1253401)) (node (lf 106115288604825) (lf 139653010145376) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564368585) (lf 9002803834970951778346) (lf 14564368585) (lf 14564368585)) (lf 7986815033)) (node (node (lf 1035927981531660455) (lf 123159127523406) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12953559217) (lf 950367284923760682) (lf 12953559217) (lf 12953559217)) (node (lf 133056612319460) (lf 8707800054874742849596) (lf 133056612319460) (lf 133056612319460)) (lf 141304358904033))) (node (node (node (lf 1613957) (lf 3457357) (lf 1613957) (lf 1613957)) (node (lf 130304007577771) (lf 9371783745845017919518) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124504285601153092) (lf 9003074032256896827400) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 132507057873069)) (node (node (lf 9961593105864873598986) (lf 3416479) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751783081) (lf 116559910174766) (lf 106114751783081) (lf 106114751783081)) (node (lf 696403) (lf 7674638258362913259556) (lf 696403) (lf 696403)) (lf 132507192074417)) (node (node (lf 7969822186296669536392) (lf 100067235512366) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16845856939) (lf 8265096210403906191418) (lf 16845856939) (lf 16845856939)) (node (lf 2056415) (lf 9445669807928862441514) (lf 2056415) (lf 2056415)) (lf 8523833403)) (node (node (lf 26940786647049) (lf 7084306412609045069848) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 1098994319367241776) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 9445795929609149972560) (lf 15906676933) (lf 15906676933)) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060971) (lf 7084333443002902364200) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028331806735) (lf 8560081961807954444302) (lf 61028331806735) (lf 61028331806735)) (lf 69826438094895)) (node (node (lf 3422724115) (lf 100065759117336) (lf 3422724115) (lf 3422724115)) (node (lf 133053122240658) (lf 112162400469046) (lf 133053122240658) (lf 133053122240658)) (node (lf 9003002018649834406036) (lf 9445579732637779984420) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445818464107209818288)) (node (node (lf 1302559) (lf 1835104) (lf 1302559) (lf 1302559)) (node (lf 12953510047) (lf 9372026976508780085344) (lf 12953510047) (lf 12953510047)) (node (lf 15101305045) (lf 8781496952580097933360) (lf 15101305045) (lf 15101305045)) (lf 14020074998952721350716)) (node (node (lf 101716168335497) (lf 112160387203096) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 1153024867290570812) (lf 57729259987013) (lf 57729259987013)) (lf 15638257863) (lf 3195173))) (node (node (node (lf 92919001325701) (lf 3178857) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879702671) (lf 7600923341861002149928) (lf 11879702671) (lf 11879702671)) (node (lf 8781650092566125265038) (lf 9445831922122285285390) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372026984762365821102)) (node (node (lf 14295408773) (lf 109961766567966) (lf 14295408773) (lf 14295408773)) (node (lf 12282388647) (lf 139650862661696) (lf 12282388647) (lf 12282388647)) (node (lf 1826967) (lf 7674692302657953431590) (lf 1826967) (lf 1826967)) (lf 134706416615636)) (node (node (lf 94569275629700) (lf 109964048269376) (lf 94569275629700) (lf 94569275629700)) (node (lf 1144019870952112302) (lf 1004406082002976804) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 106390194929471084095537232) (lf 9002857885863061717048) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 1056895)) (node (node (lf 8560118005452542083208) (lf 8265096191712208519192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614601) (lf 6789140484234552836104) (lf 114912455614601) (lf 114912455614601)) (lf 132506789388489) (lf 3457327)))) (node (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 33538393350187) (lf 112160789856286) (lf 33538393350187) (lf 33538393350187)) (node (lf 15772262603) (lf 8781478916191355863048) (lf 15772262603) (lf 15772262603)) (lf 16040943819)) (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 35737416605737) (lf 123156845821996) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595529) (lf 8781397866791225835556) (lf 132505178595529) (lf 132505178595529)) (lf 62129454063665)) (node (node (lf 31337759285257) (lf 1409068) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495894168) (lf 8855274924974350483510) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564270233) (lf 8560118005998136262698) (lf 14564270233) (lf 14564270233)) (lf 8657903673)) (node (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (node (lf 17248559281) (lf 1071972721200316458) (lf 17248559281) (lf 17248559281)) (node (lf 7047258181) (lf 8707908141265799938108) (lf 7047258181) (lf 7047258181)) (lf 141304291786976))) (node (node (node (lf 1105927) (lf 3457359) (lf 1105927) (lf 1105927)) (node (lf 15906218155) (lf 7822284265248361283614) (lf 15906218155) (lf 15906218155)) (node (lf 13758980293) (lf 6936642382528994508814) (lf 13758980293) (lf 13758980293)) (lf 1080994218402152620)) (node (node (lf 113811198697611) (lf 3359103) (lf 113811198697611) (lf 113811198697611)) (node (lf 132503030833321) (lf 7084387489496965791790) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 9002803831672416895012) (lf 1744981) (lf 1744981)) (lf 132507057856721)) (node (node (lf 1302683) (lf 112161863598126) (lf 1302683) (lf 1302683)) (node (lf 4094124077) (lf 8855355995265201438784) (lf 4094124077) (lf 4094124077)) (node (lf 1728667) (lf 9003074050948594499626) (lf 1728667) (lf 1728667)) (lf 16846315707)) (node (node (lf 57727112224777) (lf 8264898033328603856920) (lf 57727112224777) (lf 57727112224777)) (node (lf 954875284611965060) (lf 950367286131720252) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15369543845) (lf 9003083092232709718120) (lf 15369543845) (lf 15369543845)) (lf 3162383))) (node (node (node (lf 13356032135) (lf 3440987) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 8855220874082240544808) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 6936804512115580141582) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 110621361574202983892762670)) (node (node (lf 1220629) (lf 112160387203096) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 131953610063926) (lf 31339772796967) (lf 31339772796967)) (node (lf 974937) (lf 8781695104366632828964) (lf 974937) (lf 974937)) (lf 7852679219)) (node (node (lf 999886538786652302) (lf 109963377180726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341535) (lf 1004406080123928584) (lf 17114341535) (lf 17114341535)) (node (lf 1810645) (lf 9003056039848619868208) (lf 1810645) (lf 1810645)) (lf 14093889002893577470046)) (node (node (lf 97318121808009) (lf 131951596797976) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 1153051261139943532) (lf 57729796874309) (lf 57729796874309)) (lf 15503777959) (lf 3326245))) (node (node (node (lf 900803497552822404) (lf 3342697) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 96218744414351) (lf 7822320299542938452008) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 8707655917696434176020) (lf 53331750412365) (lf 53331750412365)) (lf 62129856946281)) (node (node (lf 1677910023) (lf 131951999451166) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558569) (lf 131954818023496) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798002143725928598) (lf 9002857875967457067046) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 974903)) (node (node (lf 125355869642884) (lf 131954281152576) (lf 125355869642884) (lf 125355869642884)) (node (lf 1144016572148727966) (lf 1153037514090479652) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 1153045214564942032) (lf 9003056044246666379320) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 8658083953)) (node (node (lf 10994520702001000833034) (lf 6420223629252828135454) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912455598217) (lf 8781388844198808289288) (lf 114912455598217) (lf 114912455598217)) (lf 1080992019110461640) (lf 3326257))))) (node (node (node (node (node (lf 90119) (lf 3522871) (lf 90119) (lf 90119)) (node (lf 102816082665643) (lf 8264898036627138740254) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035209) (lf 8781397851398063046664) (lf 128107132035209) (lf 128107132035209)) (lf 1080992018976014504)) (node (node (lf 2885804043) (lf 3342701) (lf 2885804043) (lf 2885804043)) (node (lf 11745419407) (lf 9371873823335123632168) (lf 11745419407) (lf 11745419407)) (node (lf 53331750395977) (lf 7231970434992514236436) (lf 53331750395977) (lf 53331750395977)) (lf 62129856913489)) (node (node (lf 10268893319) (lf 100066832859176) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 116562057658446) (lf 4362543145) (lf 4362543145)) (node (lf 5973385241) (lf 9445831935316424818726) (lf 5973385241) (lf 5973385241)) (lf 17114783975)) (node (node (lf 10847144907794660253702) (lf 123158724870216) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4362575921) (lf 1062965521677123622) (lf 4362575921) (lf 4362575921)) (node (lf 1594336947366314084) (lf 9445831945212029468728) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 1056865))) (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350181) (lf 139648580960286) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 8707709954294892953608) (lf 1679437) (lf 1679437)) (lf 1941613)) (node (node (lf 1679493) (lf 3473785) (lf 1679493) (lf 1679493)) (node (lf 91882494649641645491191848) (lf 8855274919476792344620) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 132506252353737) (lf 8560054952304818077732) (lf 132506252353737) (lf 132506252353737)) (lf 111225898279994892218925104)) (node (node (lf 101715094462601) (lf 112161729380396) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104750433446215706) (lf 8265096208204882935862) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1007691) (lf 7674692304856976687146) (lf 1007691) (lf 1007691)) (lf 13872483031964266987576)) (node (node (lf 31339370061863) (lf 86871619387416) (lf 31339370061863) (lf 31339370061863)) (node (lf 1613893) (lf 950362887279837232) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 9003074060844199149628) (lf 7852564517) (lf 7852564517)) (lf 3195139))) (node (node (node (lf 2617368583) (lf 3391829) (lf 2617368583) (lf 2617368583)) (node (lf 12684992677) (lf 8265069173412979130398) (lf 12684992677) (lf 12684992677)) (node (lf 14832771277) (lf 8707610878401625505806) (lf 14832771277) (lf 14832771277)) (lf 1957999)) (node (node (lf 927828394254614662) (lf 3506559) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1080969475564880044) (lf 8265006131814288850990) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726248130400632852) (lf 8707691955289546227748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419314385)) (node (node (lf 10671579275) (lf 1490998) (lf 10671579275) (lf 10671579275)) (node (lf 12953559213) (lf 8265060189303468556360) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 8707691961886615994416) (lf 1810525) (lf 1810525)) (lf 8658001981)) (node (node (lf 97318121824421) (lf 7822194189957278826520) (lf 97318121824421) (lf 97318121824421)) (node (lf 6912811079) (lf 1062965523153518652) (lf 6912811079) (lf 6912811079)) (lf 7047274567) (lf 3293461))) (node (node (node (lf 9740205152082650513412) (lf 3440993) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318524510375) (lf 113260972589096) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858267791) (lf 8707709957593427836942) (lf 114912858267791) (lf 114912858267791)) (lf 140203907735759)) (node (node (lf 1243039678052057092) (lf 139648178307096) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11437512781245968597014) (lf 139650460008506) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1777863) (lf 6936741474914936373286) (lf 1777863) (lf 1777863)) (lf 2007157)) (node (node (lf 1351717) (lf 139650191573046) (lf 1351717) (lf 1351717)) (node (lf 17114292399) (lf 950352989795991572) (lf 17114292399) (lf 17114292399)) (node (lf 778271) (lf 9445831940813982957616) (lf 778271) (lf 778271)) (lf 17249067255)) (node (node (lf 101716705222793) (lf 7527136356769936703512) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877828) (lf 6789041405042750504968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7584161865) (lf 3326247)))) (node (node (node (node (lf 1138821) (lf 3244349) (lf 1138821) (lf 1138821)) (node (lf 837765199746654346) (lf 7084333437505344225310) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8560262138234951729288) (lf 8707628889501600137224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449960491)) (node (node (lf 1171595) (lf 3285391) (lf 1171595) (lf 1171595)) (node (lf 8781442908838841073806) (lf 95669054717996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226540220488) (lf 9445579723841686962196) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 62129856716849)) (node (node (lf 10671546503) (lf 112161460944936) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719529) (lf 131955623329876) (lf 106115288719529) (lf 106115288719529)) (node (lf 729161) (lf 8560081977201117233194) (lf 729161) (lf 729161)) (lf 7986913385)) (node (node (lf 96218610196615) (lf 123158993305676) (lf 96218610196615) (lf 96218610196615)) (node (lf 8657575985) (lf 950360687853895722) (lf 8657575985) (lf 8657575985)) (node (lf 1925351) (lf 9002893916859104002108) (lf 1925351) (lf 1925351)) (lf 8657969249))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865974057410602) (lf 7379535385880762466334) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 100344827939109294114947140) (lf 8707908112678497615880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315497005)) (node (node (lf 43433863667727) (lf 3219847) (lf 43433863667727) (lf 43433863667727)) (node (lf 11216124835161333661736) (lf 8855446056262632734764) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1080987069898670280) (lf 9445498667844487168036) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192107185)) (node (node (lf 828746454143238280) (lf 131952938975276) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550824107) (lf 7600923351756606799930) (lf 12550824107) (lf 12550824107)) (node (lf 1810635) (lf 9002857878166480322602) (lf 1810635) (lf 1810635)) (lf 1040507)) (node (node (lf 57728185999399) (lf 6420223625954293252120) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940565911115702276) (lf 1044951123838697520) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15638241477) (lf 9445831947411052724284) (lf 15638241477) (lf 15638241477)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 9371900839435329765406) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 6789194530728616263694) (lf 15906611405) (lf 15906611405)) (lf 69826572574767)) (node (node (lf 7600842271574514024582) (lf 94568200896536) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1378164162030886930) (lf 8855446057362144362542) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 134704470204565) (lf 8707709969688055742500) (lf 134704470204565) (lf 134704470204565)) (lf 9445818464107210014928)) (node (node (lf 1548437) (lf 1671244) (lf 1548437) (lf 1548437)) (node (lf 12953542815) (lf 9371954907919625748556) (lf 12953542815) (lf 12953542815)) (node (lf 6241820749) (lf 7674692308155511570480) (lf 6241820749) (lf 6241820749)) (lf 14020102023849557459004)) (node (node (lf 101716705222823) (lf 102264782405656) (lf 101716705222823) (lf 101716705222823)) (node (lf 13490512007) (lf 1098994320172548156) (lf 13490512007) (lf 13490512007)) (lf 6912794663) (lf 3359007))) (node (node (node (lf 92919001325703) (lf 3195235) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879702695) (lf 139649252048936) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 8707908115977032499214) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372026984762366017742)) (node (node (lf 10268876933) (lf 100066161770526) (lf 10268876933) (lf 10268876933)) (node (lf 16577405111) (lf 116561118134336) (lf 16577405111) (lf 16577405111)) (node (lf 2023635) (lf 8560118003799113007142) (lf 2023635) (lf 2023635)) (lf 16443654372)) (node (node (lf 1315106069458231300) (lf 123157785346106) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 17114259615) (lf 950356289404665892) (lf 17114259615) (lf 17114259615)) (node (lf 1826975) (lf 8560136028093227171896) (lf 1826975) (lf 1826975)) (lf 17114783983)) (node (node (lf 6789194545579406164104) (lf 9371846792941266337816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614661) (lf 6125057697579801018376) (lf 114912455614661) (lf 114912455614661)) (lf 132506789404873) (lf 3309867)))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422538) (lf 102265185058846) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 5167996939) (lf 6936804508817045258248) (lf 5167996939) (lf 5167996939)) (lf 15906726091)) (node (node (lf 10403045515) (lf 3441009) (lf 10403045515) (lf 10403045515)) (node (lf 35737416622121) (lf 109962706092076) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085573325) (lf 6789149506826970382372) (lf 123709085573325) (lf 123709085573325)) (lf 70926084186161)) (node (node (lf 31337759301653) (lf 131952670539816) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565532897448) (lf 139654083887216) (lf 105565532897448) (lf 105565532897448)) (node (lf 14564368537) (lf 9445525692740786323498) (lf 14564368537) (lf 14564368537)) (lf 8658002025)) (node (node (lf 1035923583082487942) (lf 131955220676686) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 17248559293) (lf 950373881993625642) (lf 17248559293) (lf 17248559293)) (node (lf 1876069) (lf 8781587031169715273788) (lf 1876069) (lf 1876069)) (lf 141304358904001))) (node (node (node (lf 11074183301) (lf 3490125) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 7379562407478526738462) (lf 11611234469) (lf 11611234469)) (node (lf 12249124504285802504260) (lf 9445795890026731372552) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 132507057823949)) (node (node (lf 9961593105864873598982) (lf 3441021) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 132503030849705) (lf 123156980039726) (lf 132503030849705) (lf 132503030849705)) (node (lf 1745107) (lf 8560081973902582349860) (lf 1745107) (lf 1745107)) (lf 141303419363505)) (node (node (lf 972878684850667656) (lf 102266258800686) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9224218816401005428890) (lf 8855392020763685584954) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826971) (lf 8707908131370195288106) (lf 1826971) (lf 1826971)) (lf 17114816755)) (node (node (lf 57727649128485) (lf 7379454317788934766616) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 1153037514895786032) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 8781713156148537688168) (lf 15906676901) (lf 15906676901)) (lf 3227913))) (node (node (node (lf 11208351879) (lf 3490135) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 7527055300772736909352) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 8707655914397899292686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 110621361578709332567834702)) (node (node (lf 12013707411) (lf 102264782405656) (lf 12013707411) (lf 12013707411)) (node (lf 133053390676114) (lf 113261912113206) (lf 133053390676114) (lf 133053390676114)) (node (lf 9003002017000365523092) (lf 8707800041680603316260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445818464106941382832)) (node (node (lf 10551960965571011592206) (lf 1966192) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341559) (lf 116009886015530) (lf 17114341559) (lf 17114341559)) (node (lf 15101305037) (lf 9002857881465015205936) (lf 15101305037) (lf 15101305037)) (lf 14020102020550485573692)) (node (node (lf 128105521160359) (lf 113259898847256) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 1153044112770859068) (lf 40136939708425) (lf 40136939708425)) (lf 15638257831) (lf 3227941))) (node (node (node (lf 110511187370117) (lf 3211625) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040468655) (lf 8265006128515753967656) (lf 16040468655) (lf 16040468655)) (node (lf 8781650092016033906830) (lf 6936714443421567451156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9372026984762097385646)) (node (node (lf 954846693886673028) (lf 112160789856286) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16577388711) (lf 113263120072776) (lf 16577388711) (lf 16577388711)) (node (lf 2023623) (lf 8560136018197622521894) (lf 2023623) (lf 2023623)) (lf 16443539668)) (node (node (lf 125355869667493) (lf 112163071557696) (lf 125355869667493) (lf 125355869667493)) (node (lf 1144019870952112286) (lf 1044951123033391140) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 9445746397716005191888) (lf 9445579743632896262200) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 8658083953)) (node (node (lf 8560118009301034123400) (lf 8855392002071987912728) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 6936714436824497684488) (lf 128106595147913) (lf 128106595147913)) (lf 132506789388457) (lf 3178801)))) (node (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 113260301500446) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 9445561702846107680776) (lf 13758980235) (lf 13758980235)) (lf 16040943787)) (node (node (lf 13624500363) (lf 3375481) (lf 13624500363) (lf 13624500363)) (node (lf 62125695672361) (lf 131952938975276) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353743) (lf 6494019616045590200356) (lf 132506252353743) (lf 132506252353743)) (lf 70926083956785)) (node (node (lf 3825410057) (lf 100067101294636) (lf 3825410057) (lf 3825410057)) (node (lf 105565532782744) (lf 7600923349557583544374) (lf 105565532782744) (lf 105565532782744)) (node (lf 1008925627771322520) (lf 8707691958588081111082) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 8657772601)) (node (node (lf 26940786663461) (lf 131956428636256) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557171377) (lf 1098994318964588586) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258149) (lf 8781695117560772362300) (lf 7047258149) (lf 7047258149)) (lf 141304291786944))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 11879686309) (lf 8855337962174994251806) (lf 11879686309) (lf 11879686309)) (node (lf 15906480331) (lf 6493992582353198022670) (lf 15906480331) (lf 15906480331)) (lf 8855504637150434525356)) (node (node (lf 96217938911367) (lf 3383707) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607917) (lf 7379562416274619760686) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972254741) (lf 9445525689442251440164) (lf 48933972254741) (lf 48933972254741)) (lf 132507057856689)) (node (node (lf 1269907) (lf 113261375242286) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 9371873836529263165504) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 9445795908718429044778) (lf 2056395) (lf 2056395)) (lf 16846250171)) (node (node (lf 31339370061833) (lf 94568200896536) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026932878649892996) (lf 1004410481660166204) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041038983332) (lf 9445831971600308535400) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244303))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 9371729708147047514152) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644899552838074382) (lf 7231952417295469838350) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140203907735787)) (node (node (lf 46730922074131) (lf 113259898847256) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772698647) (lf 139650191573046) (lf 31339772698647) (lf 31339772698647)) (node (lf 974919) (lf 9003074047650059616292) (lf 974919) (lf 974919)) (lf 16577896691)) (node (node (lf 4362330137) (lf 112162400469046) (lf 4362330137) (lf 4362330137)) (node (lf 12550856879) (lf 950352989393338382) (lf 12550856879) (lf 12550856879)) (node (lf 1810637) (lf 9445777897618454413360) (lf 1810637) (lf 1810637)) (lf 14093889002893577404510)) (node (node (lf 128104984289445) (lf 139648178307096) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 1153051261945249900) (lf 44535120437257) (lf 44535120437257)) (lf 9076870068535266164902) (lf 3162407))) (node (node (node (lf 900812293645844612) (lf 3178861) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384971431) (lf 9371846801737359360040) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434573) (lf 8781442893991406600212) (lf 62127843434573) (lf 62127843434573)) (lf 70926084202605)) (node (node (lf 3691192343) (lf 139648580960286) (lf 3691192343) (lf 3691192343)) (node (lf 4362543159) (lf 139651399532616) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 9445579733737291612198) (lf 1777753) (lf 1777753)) (lf 7986896951)) (node (node (lf 1368103) (lf 139650862661696) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 1153044111160246308) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 9445777902016500924472) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 8658083937)) (node (node (lf 10994736881380318609451) (lf 92369580261406) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 128107668906181) (lf 6789149491433807593480) (lf 128107668906181) (lf 128107668906181)) (lf 1080992019110461608) (lf 3162419))))) (node (node (node (node (node (lf 155655) (lf 3277113) (lf 155655) (lf 155655)) (node (lf 102815948431499) (lf 8855193846986918133790) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906121) (lf 6494019600652427411464) (lf 128107668906121) (lf 128107668906121)) (lf 1925227)) (node (node (lf 5033287691) (lf 3162479) (lf 5033287691) (lf 5033287691)) (node (lf 16040452263) (lf 8265096200508301541416) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 7674692292762348781588) (lf 62127843418185) (lf 62127843418185)) (lf 62129856913457)) (node (node (lf 12282175639) (lf 102265856147496) (lf 12282175639) (lf 12282175639)) (node (lf 4362543129) (lf 123159127523406) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 6789194546121779052586) (lf 6510288969) (lf 6510288969)) (lf 17114783927)) (node (node (lf 10847144912192706764806) (lf 131954818023496) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4362543153) (lf 950356289807319082) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 7674728343549600366652) (lf 1892581) (lf 1892581)) (lf 1056833))) (node (node (node (lf 1122437) (lf 3408201) (lf 1122437) (lf 1122437)) (node (lf 59926672416805) (lf 7379517371482252951582) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551710789) (lf 8781496930589865377800) (lf 59928551710789) (lf 59928551710789)) (lf 7584194637)) (node (node (lf 1679533) (lf 3506553) (lf 1679533) (lf 1679533)) (node (lf 11216124826914795126824) (lf 8265060173910305767468) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1008921229322191048) (lf 8707628904894762926116) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 132507192107241)) (node (node (lf 101715094446217) (lf 113261241024556) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107379) (lf 8855392018564662329398) (lf 12685107379) (lf 12685107379)) (node (lf 614427) (lf 8560136020396645777450) (lf 614427) (lf 614427)) (lf 13872528069060052320312)) (node (node (lf 26940786663433) (lf 7379409281792660979736) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 1004406082808283184) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 9445795918614033694780) (lf 6778560549) (lf 6778560549)) (lf 3252619))) (node (node (node (lf 2617434119) (lf 3424597) (lf 2617434119) (lf 2617434119)) (node (lf 15906218149) (lf 8855364983772758523934) (lf 15906218149) (lf 15906218149)) (node (lf 15906513101) (lf 6494019603950962294798) (lf 15906513101) (lf 15906513101)) (lf 62129856929871)) (node (node (lf 927837190347636870) (lf 3539327) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1080969475564880040) (lf 8855301942174068244526) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 102762974708232082422267924) (lf 7231970443788607258660) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 141303419314353)) (node (node (lf 12550660251) (lf 1523770) (lf 12550660251) (lf 12550660251)) (node (lf 105565801365676) (lf 8855355999663247949896) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321749) (lf 9002839867066505691184) (lf 6510321749) (lf 6510321749)) (lf 8657936445)) (node (node (lf 101716168335525) (lf 8855211858086892765208) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899528711) (lf 1062952873400983612) (lf 4899528711) (lf 4899528711)) (lf 7047274535) (lf 3375385))) (node (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879702699) (lf 116559507521576) (lf 11879702699) (lf 11879702699)) (node (lf 131405666967695) (lf 8781496933888400261134) (lf 131405666967695) (lf 131405666967695)) (lf 140203907735727)) (node (node (lf 1243039678253408260) (lf 92369580261406) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12416639155) (lf 109964048269376) (lf 12416639155) (lf 12416639155)) (node (lf 2023641) (lf 6936768496512700645414) (lf 2023641) (lf 2023641)) (lf 958579)) (node (node (lf 1315075283132653572) (lf 109963645616186) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 17114292383) (lf 950356288330924052) (lf 17114292383) (lf 17114292383)) (node (lf 1843423) (lf 9445579740334361378866) (lf 1843423) (lf 1843423)) (lf 17249067247)) (node (node (lf 128105521225897) (lf 8855301930079440338968) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135164195684672269221896) (lf 6936615357632695353352) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7584161833) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 1053944579064430763) (lf 7379481342685233922078) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8560262142083443769480) (lf 6936768480020026228744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7181262891)) (node (node (lf 1269899) (lf 3342703) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 7379481350381815316524) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078771784) (lf 9003074038853966594068) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 70926084186217)) (node (node (lf 12282224791) (lf 113260972589096) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719513) (lf 139652204838996) (lf 106115288719513) (lf 106115288719513)) (node (lf 729113) (lf 8707655929791062081578) (lf 729113) (lf 729113)) (lf 8658018409)) (node (node (lf 100616656707719) (lf 131955086458956) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806492703664571351088) (lf 950362886877184042) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1990887) (lf 9445615774628938547260) (lf 1990887) (lf 1990887)) (lf 8657969217))) (node (node (node (lf 1220741) (lf 3375437) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 7527109338470707314718) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249052440094493458500) (lf 8781695088973470040072) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 110016382146554406048989228)) (node (node (lf 9961448981879698046982) (lf 3375485) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318524526761) (lf 9372026947921477763116) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080987069898653896) (lf 6789194542823244169252) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 141303419363561)) (node (node (lf 972861642219094152) (lf 139649520484396) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16845856947) (lf 9371846811632964010042) (lf 16845856947) (lf 16845856947)) (node (lf 2056413) (lf 9445579735936314867754) (lf 2056413) (lf 2056413)) (lf 1007675)) (node (node (lf 57727112241161) (lf 92369177608216) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 1062965522348212272) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 9003056050843736145988) (lf 15638241445) (lf 15638241445)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 9371954882630858309662) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132676) (lf 6936768483318561112078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856700463)) (node (node (lf 1204243) (lf 95667712540696) (lf 1204243) (lf 1204243)) (node (lf 102266796662930) (lf 9371954891426951331886) (lf 102266796662930) (lf 102266796662930)) (node (lf 9003002018649834406084) (lf 8781496945983028166692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445818464107210014896)) (node (node (lf 1810581) (lf 1687630) (lf 1810581) (lf 1810581)) (node (lf 17114341563) (lf 9371954912317672259668) (lf 17114341563) (lf 17114341563)) (node (lf 761941) (lf 8560136023695180660784) (lf 761941) (lf 761941)) (lf 14020102023849557327932)) (node (node (lf 97318121824393) (lf 105563317338136) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893165191) (lf 1153024867290472508) (lf 13893165191) (lf 13893165191)) (lf 16040927463) (lf 3440927))) (node (node (node (lf 110511187370119) (lf 3228003) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524477583) (lf 8264961092519480180776) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 9003056021156922195982) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9372026984762366017710)) (node (node (lf 14295441557) (lf 102265185058846) (lf 14295441557) (lf 14295441557)) (node (lf 101717107859607) (lf 123158187999296) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728663) (lf 8707691956389057855526) (lf 1728663) (lf 1728663)) (lf 16443654356)) (node (node (lf 1315106069726666756) (lf 131953878499386) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 17114194079) (lf 1004399484933111844) (lf 17114194079) (lf 17114194079)) (node (lf 1843297) (lf 8707709980683172020280) (lf 1843297) (lf 1843297)) (lf 9445881521099734106334)) (node (node (lf 8560118009301034123428) (lf 8855355973274968883224) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147973) (lf 6272631650169745866760) (lf 128106595147973) (lf 128106595147973)) (lf 132506789404841) (lf 3326251)))) (node (node (node (node (lf 80273610948740) (lf 3522881) (lf 80273610948740) (lf 80273610948740)) (node (lf 1417261) (lf 105563719991326) (lf 1417261) (lf 1417261)) (node (lf 12175328513094859710474) (lf 8560117987306438590472) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 15906726059)) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688745) (lf 112161729380396) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595533) (lf 6936723459416915230756) (lf 132505178595533) (lf 132505178595533)) (lf 62129722499121)) (node (node (lf 1677893641) (lf 139649252048936) (lf 1677893641) (lf 1677893641)) (node (lf 105565532897432) (lf 7527109351664846848054) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101272265) (lf 6936777505910978658346) (lf 15101272265) (lf 15101272265)) (lf 8658001977)) (node (node (lf 1035927981128999046) (lf 139651802185806) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12953526449) (lf 1044951123436044330) (lf 12953526449) (lf 12953526449)) (node (lf 7315726437) (lf 9002947960054632546364) (lf 7315726437) (lf 7315726437)) (lf 141304358772929))) (node (node (node (lf 13221666949) (lf 3359055) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 7527136360068471586846) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 9445831918823750402056) (lf 114912724082885) (lf 114912724082885)) (lf 132507057823917)) (node (node (lf 96217938911371) (lf 3473789) (lf 96217938911371) (lf 96217938911371)) (node (lf 132504104607919) (lf 131953073193006) (lf 132504104607919) (lf 132504104607919)) (node (lf 1990867) (lf 8707655926492527198244) (lf 1990867) (lf 1990867)) (lf 132507191877809)) (node (node (lf 972878684850651272) (lf 105564793733166) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548349) (lf 9372026955618059157562) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 9003056036550084984874) (lf 1728715) (lf 1728715)) (lf 17114816747)) (node (node (lf 31338833158153) (lf 7600815246673852039192) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 1153044111965552688) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 9003074085033454960744) (lf 16443547845) (lf 16443547845)) (lf 3293449))) (node (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 7600842277067709333544) (lf 61026184060967) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 8781442890692871716878) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 110621361578709332567834670)) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620322962) (lf 116560447045686) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 778329) (lf 9445669804630327558180) (lf 778329) (lf 778329)) (lf 9445818463007429755056)) (node (node (lf 10671579279) (lf 2080894) (lf 10671579279) (lf 10671579279)) (node (lf 12953444511) (lf 950352988990685192) (lf 12953444511) (lf 12953444511)) (node (lf 1843421) (lf 9445579739234849751088) (lf 1843421) (lf 1843421)) (lf 2089087)) (node (node (lf 128104447402121) (lf 116558433779736) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874311) (lf 1153029265336983620) (lf 57729796874311) (lf 57729796874311)) (lf 16040911015) (lf 3260709))) (node (node (node (lf 110512261243017) (lf 3228009) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221903) (lf 8855301938875533361192) (lf 131403519221903) (lf 131403519221903)) (node (lf 1712209) (lf 6936768486617095995412) (lf 1712209) (lf 1712209)) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 113260301500446) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 116561655005256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 8707709970787567370278) (lf 1630359) (lf 1630359)) (lf 2023543)) (node (node (lf 1026915284316102788) (lf 113262583201856) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1144019870952046750) (lf 1062965521542905892) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 1013431976714764496) (lf 9002893914660080746552) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 8658083937)) (node (node (lf 8560118009301034107016) (lf 9371900836136794882072) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119311039013061) (lf 8560027915313891016712) (lf 119311039013061) (lf 119311039013061)) (lf 128108474212521) (lf 3211569)))) (node (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898341) (lf 116558836432926) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 7231970428395444469768) (lf 15772278987) (lf 15772278987)) (lf 16846250155)) (node (node (lf 1417355) (lf 3408249) (lf 1417355) (lf 1417355)) (node (lf 62126769446957) (lf 139649520484396) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556937) (lf 6789167521225479897124) (lf 123709085556937) (lf 123709085556937)) (lf 111225898279995991999184976)) (node (node (lf 84628054252196339615170568) (lf 102266124582956) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 9371846809433940754486) (lf 1531963) (lf 1531963)) (node (lf 778333) (lf 9002839863767970807850) (lf 778333) (lf 778333)) (lf 13872528069060857757784)) (node (node (lf 31338833174565) (lf 139653010145376) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197728441) (lf 1153037514493132842) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 9003056046445689634876) (lf 7315693637) (lf 7315693637)) (lf 141304291655872))) (node (node (node (lf 1543577607) (lf 3293521) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577765) (lf 9371846796239801221150) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301381) (lf 6936714440123032567822) (lf 121510062301381) (lf 121510062301381)) (lf 1080994218401956012)) (node (node (lf 113810124955783) (lf 3408255) (lf 113810124955783) (lf 113810124955783)) (node (lf 132504104607913) (lf 7527136368864564609070) (lf 132504104607913) (lf 132504104607913)) (node (lf 64327135043605) (lf 6936777502612443775012) (lf 64327135043605) (lf 64327135043605)) (lf 141303419347153)) (node (node (lf 1269899) (lf 123156980039726) (lf 1269899) (lf 1269899)) (node (lf 1423172670715281452) (lf 8855446067257749012544) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1663131) (lf 9445831937515448074282) (lf 1663131) (lf 1663131)) (lf 1144052310303654074)) (node (node (lf 57728186064937) (lf 6862963498122637312024) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026937276696404100) (lf 1044951124644003900) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892455) (lf 9003083094431732973676) (lf 1892455) (lf 1892455)) (lf 3293455))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 102265856147496) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300615) (lf 9445561706144642564110) (lf 114912858300615) (lf 114912858300615)) (lf 132507192090831)) (node (node (lf 46730922074117) (lf 116558433779736) (lf 46730922074117) (lf 46730922074117)) (node (lf 65424767508519) (lf 116560715481146) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038938879508502) (lf 9445795905419894161444) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846332147)) (node (node (lf 6509813785) (lf 113261912113206) (lf 6509813785) (lf 6509813785)) (node (lf 12550856863) (lf 950356287928270862) (lf 12550856863) (lf 12550856863)) (node (lf 794719) (lf 9003074054247129382960) (lf 794719) (lf 794719)) (lf 14093889002893308969054)) (node (node (lf 101716168319113) (lf 8264961083723387158552) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 1153055653616320595) (lf 57730333745221) (lf 57730333745221)) (lf 1908841) (lf 3211559))) (node (node (node (lf 900812294652502150) (lf 3195245) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11745452175) (lf 8265060171711282511912) (lf 11745452175) (lf 11745452175)) (node (lf 53331750412361) (lf 9002803822876323872788) (lf 53331750412361) (lf 53331750412361)) (lf 62129856946257)) (node (node (lf 3691241495) (lf 94569274638376) (lf 3691241495) (lf 3691241495)) (node (lf 31339772715033) (lf 116561923440716) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288981) (lf 8707908129171172032550) (lf 6510288981) (lf 6510288981)) (lf 8523800631)) (node (node (lf 30239724216359) (lf 112163608428616) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738222010417) (lf 950352991003951142) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 9003074058645175894072) (lf 843877) (lf 843877)) (lf 8658083905)) (node (node (lf 10994736874783114616842) (lf 7084306415907579953182) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 128106595131529) (lf 6936723444023752441864) (lf 128106595131529) (lf 128106595131529)) (lf 8855486620552901755048) (lf 3359031))))))
set_option maxRecDepth 524288 in
private def p31939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cee23380c8908b1314422884b116621a444f88bf11721c7c3ac867b0e953ce66ed889e9e6f1be47734e11896a384279ac8b310153cce25983a709813cc63968f009e5f009c05447ff917a1ffa786c557027615b408185191bd615e41ca83991e1a0542781c55b1e053cb6782889c909f22f442784de9e571c0438285929c1f12d470748198ace129428b8574902f206440b4f29866e036c0a84f27918620ee44c883a9e4b14342f287269e47141c24585729e4312dc2a14f1f8baa17fa78ecdc9002d3c6e2aa84a30ae93aae25a8eaa9003228c40047c991461f2278cc66508d91cd639b87350b251b8e25b87350dc53c5e12f8d5289a712d426944cf875e133a78ac5a90c753c4e25a84ce90cf21a44334081879a13ea03fc07f00160202788c72f06721d3a787c65d0cc2164a786c135011a012c77e4f0b8aae0542402c81910093c2677788449e0f185c1084f05917a22ea781c0ef02a13c062b186ff0eb53bfe37f8ee69dfb03b407480169df70f242074ef9916622c2423c8470e9e228c45a4ef787d63bd642288279166209a779c8a3108d3b9e2b1872d0ef23b9c3ad8ef191623bbe45988be9ddb040c0984eeb8b9e1dba774c86710d2229a773c7791dcb1cb43a746438ace190a771c02502d53b86289855b09a13b7e2ac83af09a13b760488e0184fa380276dc0650fbb1f7445587b09db3176c2ec84fa9daf18743374e818bb63a0276ac58d1da7013c0ca4ed18b5217f2767c5ab0bf93b3610b863a9d97163c3764ec98b221bb2763c2d906293a1630b80911d09394672887d29d77175475d4ec58136150a761c617041d3b062c585fc9d7f18741074ebd8b2218ea75dc05503313ae635e85a90baa07442fe4eb78122083275ac7670f393ace306825f010a07fa753c26f0baa074472947e9808a096c3f481850afe160c0b48ea71d5d1fa63ee87df115622b43e887e902d216047574eb181aa0b3a757c08504b607fa756c6b507360b1a755c55309a53a9604b8ea49d5302440544ea79c2e1f42410c85f10413a9613482109d4716a431c4ea19c921f4274fc43d089a150a74ec5b10dd93a6e2d586ec9d33025c10a4e97872e09cc1634e958462084a749c3cd002d3a4625f83aa8fab1fac44d87d502dd3a3e44d87d502d13a362c685910332004c16b4e8b802200540cc858f05ad3a2630e832d04293a1e2d28168951b0a2c5464e858476084a741c51309f53a0602d8196899b00dc2664e7f811a030a73ec7f910ef226c43b4dcf8bae01546e74e7b830a00140ff4e7989be1c8c42788bd113939de3f587a70f9939d62c8866e9ce709ec02a82110b1a0662738c5af1c4539be2e786af1cb139b63ee88ab0fea0a8a3d2c7a5001138f630e8097050638f2735c0350b7208d40bd4e6986fa0c5a0acc1590185399e30f85429ccb226c4404e63842e388a730c44b07811ff62d184bf07591f2e45587fc8f5f1ebc3e54e5f8b5e05e272ec5b502f1396e02d84fa9cb31d9c3374e579ca221fa72ac031048a05ca729c0550329394645687f69c9f025c33a4e4d8322064c008858d0429392e2dc8174910b024410947ad8f5a2212724c8ab0fb9391e11a8e289c8b085c7144e43807216ec0bc4e418b7200c40bc4e3f8b9e17f23f0c6d90de11e9e3d387e090e316143d688709c7b08d41084e3b8c1607f271cc6391c6f184c30a85428fcf1f7445587f48f471f9c3d18e358fea0a9a719c5b90dc205ec00782d29c6322b43f44e2b838a38aa709c1c504ca38bc0bb85870b12384a717c00b001a0654716c58d042138ae11e8e29806205ca713c5b91c4538962dc823d1c4700c40bd4e2183ba386270fc2730589387601c85bb0779386e01c85bb077d1f1630b82128f531ea43e24e198b5e05d270bc8ab0fcd38562da817a9c27065400882109c23144c707c55b09a5383644d881e9c1700e42dd81769c132204703c89b0fa938162d0802102dd380e30b864090df1e9c43785849c0318741084dff8c5e37de3f388ab10f9190e2a985110aed0926124863f8c7e162432147cd808a096c0c240cb917a1f32064c0c90022032a6dfcdbf1bee121c23c89949b7f37dc4c3847d130126c618282fd060e26c26ddcdbf1b7537f63c18dfb8ee61e1c5a14df9827a050416a4dbf9b7e36dc33e8dbc9b7736fc6dd4df79316263c240897e9b8701042e381849b7f36fc347867b1b8536fe6df86831b8137d627184e1027e37ce04e8542947b16ac37548139142228c40946058c0a28042f38a3c9be32294415c899105537be50c85e5144518162f485e5140d180e30285870c0537b636582c69bd704ec0ad4dd58ad237525d5c61d0ce12ea65d58ba909f50c8e30f821086430c8c1908d189bd30cd439dc73d0e76164a208c5c7030d102e20884e50815133626685b70781379e2dd817a8c33186c30c85429bcb107c2a1861908e9378e28d81329bc304f409f80169bbf146c09a4ddd90c6376e4598844885f104c2174dd98ad613ec3b485429baf15a41e48419092611ba6eac3c908e5374e2b3849f0aaa15d233ac61d042919ce33a858d0ce50dde3838376826f083410881410c3e18842a1412d826e13a40964dd18b82183432c4dcf851206626e6c5ab0bf5372e28783030e45147e342867f1b35135e25984d70a3e13126e4c08f0126150a6e3c589006a05ea6e2c0d505a5) (ReplayFast.packedGroup 6 0x15b42b5837aa0571be4815504981b60be44ab89510df240ba81dc5e515ed40e61a79039061a0be481d5047874e130a822cf631dc940ee06d903b2087153c4a8503b92a2140c82186f92075410e281902b207541065858a1f02be275a81fc72d1ede1d6a81ec7231dd33ba42b94b2b8df21bec595503b8dd23f1281cc34f204d10be1d3842ea06f021412881faa06b12742bd503384763c1a818c39f1ea9201640288c6a05f140c374854f1f8940b601780f4a0571bec56e5029894615ea813c77312ad3dd62a08f74a04b0e440a850239b9640867968eeea03f38c43fb501d80ee0c440838dde87670ecc0798ee0a0371eb431748bb91762182504c303141140663748722a02f17540cc5015801a01ea809c097002d39ce04b8e72a0231b0c2ba500f81220842806c04f1ed9402e1e98724a0130cdc3a750078e6a1dba802c6110b25400e1388670a0030c242f387289fff05bc7fec8230fb53fee28c8ff69ff316cc1de4145828a02e40ad4ff78aae3d527fac4c11f1610d2217c54d085e3e2c2604ff3906a23127f8c72f101d229e41688a69fdf137c4604ecb8b563b2c6e64fed8dbe1bb27f5c10500f93fa61e4846c9fcf01b4082812e9fcb04e4209880e9fc7139c27c812e9fc300cc1dd4fdf80663f762db83be91670f0c4594fdb816e02f400b4fd98aba37840a84fd78b760f027eac1031bd53f4e29581509fa313e409a4fcf820604d27e6c1051ef53f2e02781ee9f930e943728f129f8f12d42a184d1006610ec7d34fa18b0e3e8277bc3a70a9a3bdc2614fc59e8a13127e1c03307793f067b1874a9f7f115479387589f7b02fc6f54fbb811a02a27cdc49b1f353ee628b85769f6f10c4292874a9f6b00b403d4fb3809601ea7d8c7830e5a3eb637c8fac9f13050439c8f888103014c0404faf8c9a1d727d6c64b0eb13eae2278033077d3ea629287589f4f3724054489b8a22226a7d2c41f0cbe11b242fc6090b2e17ac317885f10e93e8e7808f2d1b953e862c786ea87d70fac7cfcef509813e7601380a9002201ea235c61908d6108a7abc3031ead3e6e1e4846e9f33028400b4f978786115a7cac02d07753e4e2d8863a9f23106c2a1410b8222042a7c7c72d0e9537766ee84c09f1b10b47c5c83310913e263b784610a85209e1f2882708593e1e08480169f0b1be47c1c72d0eb53e060ad814706e53dfe2db83bc8deb106423646ef8dea162c3774f7d8aae15da7aec16b1ca20ab27a6c59d02d53d2e2a387850dd215cc6ee84c49e93042406c4f19909e210a756cddb0985379e399875a9bcb16b41de48bd917a1c7a6e1c7850dd2372a45ec4dd07c922ce2098454915b00dc1de43b98b5a0ee2455c029005a1342451c1111143014427d489b8aa615d2085c10b002d22662a58f5c911f1dec7a5488d8dfe3d22422c77b1089221e2b48de490ff00c46f3487b89363c6214dc29b1e9921b62d38ee290d709d47564869835e370a263c4b3098d115e2b08456898b12cc26244c1896613022b9c55f0ae51d6e2b1875a82ab15940aa475d8ac61d723acc5630eb111762b0845c88b7158422d44558ac2115222cc56108b121564348854905b21a441647b591361ed242bc8ad10ad1e9645687a4903b22b440e47d3915a1f4a42fc8ad10fd20ce44c883289bf228c26f485391462282428c8b310a120c645988308fe322cc3f8480f917a214a404c8bd1011105e407841690bb203c447485b901e21ea420c80f1081208e4078822907f217c41f47bf90be1efa3dbc85f0f6d201e44688068f8722343e145859156161242cc8ab110d1eee45587ba8b0b21ac2c2485790da1612294c85b0a51215642e852890a7215c294485190b214a226fc85309bd20b642a84de8f57214426f4417905a105a004c7ab00113c8e2af8f22899f144c2ac84ce8ebf158c3af4dcb8df6372a775c56b1dd53b8625a8ee08ffb008c3fe4deb8ada37aa06cc4b901b115ee2b3857a8aef159c2bb45758ace15d226ac4b509a9134625a84d088df15a4237457d8ace15f2238c56908e111b62b4846c88e715a423944758ad211d23b7c56b0edd056e2b6815a893f145c24f46e38e021b8a709c22f1c25374e28b8dd29ef7005c77e8101025d3de62ab85798ace145c2bc4f778aae159c28b84a50aed3dd629781509ee70f2c27d4f71802603d27b7cf2d0e453db601380789ed716ac375858f0bf93da607e82e49dd71c147754f6789f204c27b2c569079213ea732c3f509f5127e2b3849e903f399440f483590d220d27b1c84b11713c6e2b38f1a904f209c418449f8aaa127c2bb4f5d8a121e147ae4f6186021bec3914f5f91621d3a7aecf430e9d3d6e44f871e9027204c1c74829914620a27acc727113a22ee45e856311761d6a777c7331e01202e777880a9eaf1bec39344c38966130a7aac5670af13d4e1e183e8912b1a9445088a311293d46096812f020e0c5278cc3c91e313d3e27b812e909721a44254c058ace14642bc4bfb985e2fec0d18c04906f22f441b4f4d854224b27a5c5630df21934351875f1dbf3c1444844cf896a133a674c4b51dbd225e44c889699c7338c620825f19d13d260bf82e48fe722643f94f438e4622c67a188b09e8f3be44084f459e721c8a422c54f10893d0e459889e908b1cb437c84b30a061ba44224f4181de3cfe083851502613cf625986e90989)) (q (ReplayFast.packedGroup 6 0x1d6284bc5190261425630886389f0b1dcc7c2509387fe16b401683bea123141c23f8572a11f141c676c54b0ae5136646188c51076219c22a84d90ae5330e0488214993300b42d683ff0779305e1358210980303bc2684bf79802330c64c81ab17ed300660b819f036e300260bcc17034233b2845c3d10bf5421e53585e514c540e681c8d27199608646a75039a072086c1128ca4a07332d410f8d0ca04b18748074ff58cca129c36b4ee98a1212247744f87834606a46584f238d4e3b42774c78d207925b64b688d502be23ba44ec00906311f2604383188f8f32ac66e821d19751c9e1358ebe8a173ba439344cb80e601b400b43d983b605ca1dbc5b502e90ebe2a985111ea9047e2e8870a821b238c24488da810f3fd404390792071021e18689451f0e23ac043908b10c1021e83c895307b2142c004811f075e252c83c89530a9600241da83b7027615b42ad907912a612d417c85731e4611dc23f8955129e0afc20c8543010e04346f583990896420a086c4f702120434843846e810f1bec2ef85ef0e4e1cec39a889d010e251a08fd07912a6142c08f87c91299047e07e87c700120f64265813b0ab641e44a9850b05f225344a585490ae611dc23d8489129e25541e485f9081e017c08f80db20491f1e84587c6899704ec2ad84cb2049423637c8de687b33e1c004830d0ab60f6478986e5128a23ac6e5889d21173c141ad834d12ae3bbc4a34bd78a9215ca2afc549091215ca1ecc30d00123e1c4a285130ab641e44a9850b0abe0be4475894b02760d6c1a68391073205444ab894701b63bbc1ec88c08f931524242857287b31bec07e88530f923d5c08f83e107b22f5c26f5089817e421e05c8016a10b129c841c6d708ce1b3a840c6fb142541fe2ad8f12a0fb18a454bc627152d3e1e83c8f8712a541ee2ad9040a0f300242a9851107323d527d8c5511f613f2629284549f631cb431385110aa63d543b8864308ee104c7d888bf10623be42168fc90e953fce209864b08623fcc3ac50778dda16dc2685075895a33a425550738842005a674c51319d1413e289840e9fcb00bc01984d09b87037c2d481f081bf00c482740098012037c4a94ce1811a031a06fc78501bd105e24d86650da9037e4a8854701be3fd418684171fea057c2858fe50ae612244a688eb072240a206fc9511fea0c3406f841790ca214c6e1894481bf1ba47fa815f0a16151c18682f901be13046ed889f1b961c8c50986f906b62b7206fc6e90dde3f9406f83991925037e3748ff50a16151c2b986ef0336037c08b8399082e30dc2cd83db03a6077c6828ce10b8e05b4835c5eb2093216c3ed5029827615740a84ff5862623427c3c31320a93d2627484f7081939e62c886f0953f3ff41d44a1d89ce10324eac1431e91269639188b10ea9229e09d8150905b17ac032880f8f6e21e2401c46709551ffe0868f868f4b18fc6e047258a0614344f544179b7a045c0f58c3687ab0ae431f43c7914e1c9a1e2c7730f062682172c55520510b8e58a85e515f9037639786270ea1032e28b84a50af900267f282f920921bec4a8850320ea00243b88797010e227480c40879e0a3bbc4ab400986263f948248951061a066c00486ef0722155c2bc84251fc2155c2bd84770af2140c4a583a70dd236346d887471fe9002683a85030df60be437780090ee21e5c3cc854f0dd21cbc391889d113e3c1477c8eef0e962c545818629014e2a7a004d06b0aae0be44d286e901fe15942ab857b0a0612cc37d82f9010e00244e99029092a276c4ea8783078639e2043c5791295002609c80ff0aca155c28184b30df6410417c83d501be0374065889d10861c942f085e30a9e1cbc26083d30f56137c4168f3510a21f3c401815505c60b940228087059600243d28a1d10e1032e09c80ff0aca12cc2ab82f901961ffc427815505ca0f0c1e283c7101212cc820854f0e5e203c04380090f4a105c50ec7df0c0e183c0c28325049a095419b8151027e08541cb8d12934b15e42bd850309661bec4d28a1914361ba407e9029092a37bc50e90730ac20f0c45350758aae41044a35071827a108c2a1506b8aae04ec8125049861a2512820c141068205427fac54d074e3fd27f2cfe520d60c348208a13061a0c4c820896102be272a820c31320d6036c82086fb05f240bc81cc78512a5215642a88b89fcb41243cb83130aae41ac81c80db061a0be47aa84fd0af241d481a902912a223ac2a786e9098a210c259856520e227344ea89d30e5e3f9283ac9510a9e1ba42628ddb113e41cc6f7907113a217944ed50738e521c943c186fb15b541c62b280f91296251437d83d4a0df1bec817506d8c5a1d42835c35b2093409c82450698a1e275a833c6e9161541963b987851625418e10c8227044a34a2830c21f044235427b8c00b1ee1417e01a900b8b7205ea454c5e512951ebe006801501e9135e284905e87ab12cc1ea8843109a376c42787af113e047c1ec8724898f00dc1e043d58966135c26383d5023e1f1c3d7884f1152402a1eac3d507c2213c44e8724a0bf140c28789f2a0bb10041f884faa0b7174c2e884faa0af415c23750598a8e131282bc28b08d93e2e2a684311f16131282ac15f11a1414e10c886ca0a3087c1128d14917722ec2b9504f8b6a091c0bd504da09a1e343be8b14a09b2c443bd8b12a097) (ReplayFast.packedGroup 6 0x1e641d78f770aae40d4820857b08ee27a41a28391139927a63748950939b1bbc392855117be324c6c28119139a22bc45c8835109627a420989f1230226fa4f8c565226d27a64f88f3313d1469e209847b0ca613643af51a5a2ae1c8a4e6c9cd230626f28d1c5b902f146867848f3ca33f0c245344d159a5e34541128caca33b0f3c23a519b8ab6150a8ccc3d919a5465e8c68952a0ef156c707d0771c1d4656296853f02a1464e0fb80271f973f2c0fb5191809e01ea8c7c4851295463682a88ea908f0464423518b939a275c4ee81390e5e46261f288bf1f09461e3748ad6a3071cbc8c14fcb9f9601ea7facff50d9d46167c2872d1de2460a8a6d14d1a69460e19d906c9b67366469982231b653e3e374862d1f1d46063168430a2ff03bc60085151e0600cc8a591351bc145f60e79175809e01f21f2cef91bb6154428186e9098245d41f24ddd890a0e9c6ee8572a2d345a447d46ed8b721bb28bdc8af1e0a3e128bcc66b08452b8e19b8341068a2b8c2a8872f0ea218b454e51778dd22c328bac4270e9545ce11a8e22a2e312144c3516f8dca44c628a9130a2db07e4192516b93b60c0c56d5169933a057c471516781de452c8b2c8ab025d458e45884da902b0a64327838f0d46225c40a5161860e2742558cab31dee2ac28afc5e50bce242a8aec00b001a030a8adc2a1053e23fa8acc0eb01e6005a8abc8b10e9517be2f785f50e69455681681509a1f32dc8308d0ea2a734ec6d2821f19b945463748aeca29f0cec06e514d9a3a1c6469d5071802a12e4838514b980214547bf91309f9b13a47e647c78f8e452c11382191a75452e6af82211a2545262c4858d0c01036608080d8a28f138427781309ecf139c7b3514589da12dc16a82f69e9f13947a75143a2860e041c38d56a28735241c28d74a283103c20485ad078144fe2ad8515226544f6025913b804e01f289cc51b025e04c403b83149f3f254c4c9c16111d5214628d8c0101de0fec0974721891211f44c943e589661534428406b9f3e0f92034c069000201aa26dc72109b61ca277bc4870bca3bda794c6fb05fa1ba4794513782723fc2680c5031a0121562b2895912be258c890872f0272104c42a5135820a01bc0975133980244c42db8fe5077908261048205015144c60778e0e9cf3162473c4f6f8dd2140c37c91311f0a0e047b751318df215343748ee69e53140c4d28f29205d44be28b84990aed44b6313862d14153d162a883a71e8937c6272857689a7134c3aa86e5074a1ca46f883e4a2573e144b250478a9a411a4dac5e70bca26d2894c8c902c22382869c1b521a542960d490a481bb154406e50018a1e4002235c52d08d53bde2808ef6821304240ad506184324182893c77f21193f062a38fc0a01b073c8064f238b9e3c8a60bc61d182d0f6601583d88e4b143c392487b8ad621ea2b1c56310891d562888754a12f0c3c08390968eb71be43ad507388e611c41e790729d0712d47414f458dd23d14260445588fe0f0c22a446b813211aa7a1c6f91e863b92892c14702b5448e209909aa2430ce406e484789fe153c3748785108e13127f9c8bf1df21d2a64dc47d1fe530062ad8c008aa714442a98f12985f1e0c6e04bfb985e2fec0d781bb193534063748f5699b7076c0bb4c2f985e34040d08cda9dd31524774511f8526223a88ecf491bbd446e1988542a2330d4418c51179986092a886c2bd074540863839020a14f352c63082511a45300628a8c00a043041c27d4e9581223a527e0c4ff0ae53d5e2a78fc109891d562a984d08e9b1d3429187548d4318a43504f4b924e02b448c4b918a123d2a5c4c0970c3a429a5b7c50f20423d5a5b5cb6f17122e441128b6a9713086c8864b6f974e2dbc10f8b88a0670244819834b1d0944260058bb1802202a25bcd10916f208941158bb096f32dbc1148b789cc300cc2d98e60976f2df45ea8225176d2e865d0821f17a944562ea81c50b5e05dc005819497bb2f745ea822b16f9444e0489032a223188c2c950a3808a428a887c04f00f1443610c8b72a21700c400b510997922e9c1138b72a20f0754368510585d6440e2ea8192859b1b6c16651018b5e078c0158176a1eb075c87a50ff8f6e1f6287ec1e90d920b2287dc45313291ae635c8ed0a1f317540cb50f7809e012c1464a3b813e005a51aca3b074e28d287ac5d5009e065a879c60b03fd37de6fb8eb2a1e3175c0c950ef80aa0642876c6090c5d43ae2298dd0a1d32dcc5d3819d1705439e014807ca1cb013c0c850e38baa065252bc64d0c96295a541ca5b0ca62a0a870cea12199033613d80cca1bf010486450dd8bae065286dc7f7054d43660208186a1af0f8c2f550bb8ad215b404690baa1ab18340ff50d38b3a1a1c2e0906b02d1434634390cf8b8217aa866c04504c24322865c11d00c543262e48184a18f021485450c580ca430e3da87f8a183061485fc5eb217b216c3f250bb8096031285cc8e7216f244c0af88caa03f407c15150b58bae394a066c5690ada025c02a80cc982330446178681185942ce04b827b042142c600e816aa15f016c02a846ea15b382431750ab87f63872854c60d04a60a9c80fd01f03fd429602290a4a14f0a0c10850a58b8e428e12a82a70fce0612850c57f0b0618ba84fc06510461ee284ec6530eb9426e1e1847f08ad426637c87598ef6))) (q (q (ReplayFast.packedGroup 6 0xd040a084351062224c2198e4309ae1a9430a8cd91b36089419f880d1c0e3a1c0ce81b319fe30b41fd91908c2b18542d985430e7a18e2219c6270aa21b942a983a50c8611dc21a8831112620bc782842510660ebc3cb855b0cf2021c4f084330e321a7c3528645051e25b46088f85023a27724f0c8330c7e42dc123896d03ed063621280f30c861b942a98833075e1e5c2ad87af0c4e063472189e109ae336448189ed073235e24f6c3af03620e6c6ac44d78bce457c89784d693c310942b3855b096a19e458d44d794da3ec4532418d884a03cc32186e50aa620cc1d7879701d61ebc313867902a6021c0c684d70e320e6c4b68c2d13370474468496d906642ac1fd8fca90670fe46f244d78f5e156c219c3af0f2e255c37c8fb11f0a253c460912f10a63c944a543d5873e1ebc3138551164e0f54419843309ae0d3c17c80db0aca25b437c872d108a41a48d2496d9336140c79e8ddb122e239444f90008f4b0cd41a48dc489af1bbc41985570f5e19e426b87970af2180c8af8dbc89af154406d87af0c4e323c3d244338dde1ebc31380db0aa2135c6e08d7f0f2e25b4647855701b60d2421944d7884a15443d786790c4e1bbc0a6883301b618fc64989e10f2e25b40a0823b0692323c26b49e18aae19e42bc8d850c0601fc6de8c37023a26d2419c7af0c4e036c2a886ef106637043cb89e112d910ce2a8843293c300246bf8349191e2b724b6c6270aa2323c4f04833884a15443d786790c4e00240a6863f19260ae41d18797191e27cc0a083490476135a219c96d0a063cf468088491bb61494419889f086610c41d384771f7227b226bc0db1b8a0cd439584d693e715443138c8f01b6278631387a49377140c79e496d93ee0c0c59447a592e21cbc26bcd0113350f562a8839f01b61ebc59383d50c4e26ec39784d70f4a0be41a7896c89af135c59989e114e23cf479c9000937734043a589f3150e22d4429900092db25b41a48c8f165640bc5a7499f8e5e34023d2cb3707aa0e7c3d786270f4a467c6bf47a5966e0f541cf87af0c4e19e42a88425133e0d544dd8d850ece0e6c6c18d470d0e35ec2d489990d710f56593839f0f5e189c33c80db0aa210940048b3707aa1e6c3d2863f1afe0d541a78b188f4b19e43cd800909ae0ae41aa834f0ece2c646a38d830d0e136c44f8ddb1df23cf43a5872f16650f5600487a507460f546e04b37964e1bba58ccb19166e1cbc6808b24966f2c64181872f1a0227ca4cfcc8f133d2c9e1cf8b2712a52cd6231854293db2c7c6e589ec964f0ebc3cb87af0c4e40c258dc5b30c2a18e43098ae38292150a30ac5b30c2a18e20c6c63f0b660ae404f83bd07f20fec0c6801695bb27741818adc955f150c30c917895570ae41d149f58b5217ec4ccc58d0c711ebe4fa8bdf0f5e0be406d889d06aa26623d7cbdf13ea2c6c0a991970aae1e647bb90350f5e027c15e89e9001201fc0a98c371aca00247b8889d018a0bac1a88c731a0a069c12a89008f5f054c8cb85570f323d542708bdf13ea40d458d856713d20e446d681530f5e3dc444e80c518e60e5c1a88d65026e3d2c10d8d3e93eb054c8cb89f5068a2554551c799221927d65ef8b1b02a6465c06d8425164e18fc557879706aa0d3c5518ae30dd22aac4fa862d06063602571c4250c7e36146e083030c5a271a557cbdf164e45dc5ef802f01ea054c8cb80db16362f7c59391b515c600bc06a8aae954b154455286e915562cd48c28b5095c7109431f855106822b8c8bb88b9154a212c3cb8f3d1b8218b45554b279636054c8cb85570f3240d42bd814d07460adc36186c918be2c9c38c8da10e9236e2593c153019237047648c7296372f7c3774aa395461cbc58d499993421be48178998955f109455281411d520cd41a4872b1f4644da552c5510aca2cdc593862d154a04e45574b27966e34046478b5095472c9c81d8aa2a26f27d44e3903b8c5a340262fc1530192360462f8ec98c5a3d2a74ec5891d912f7e0a99197075e1e644aa49cd99263a721cfd13717be46ac8db839f00120be42ab904106320d544e64c91809601e24e6c9e90c4e15442b2918b0a1e255c37c872d23490e7e1cf8627139a109481d8797074642dc648503b93d240c62a88ff392ae323e3968ff2873f189c2ab9041139a10941a2863f191e0024818839f0a2e370430186e9207636e2647c627191e1e5c648cd811922370408c86e913ad323e64786e9161e2a6456f917b229d323e3138565191e462a557caaf23122aaa8dbc9cd12a9323e64781191afd46d6281850f13e946ce66c81b7185946c66bc8cc5037630625f5c119023a2faa8d7c119191146b60d88d58831b07d40c7818d06f5467e8cf89d88f4b0d1483387a4a35744dc37751a984623aa28c0c5b700660f0289bcbdf0a223aac3aa864308ee0ebc3cb907b226d3e8e4b18fa313412cde397872d166d44de1d286e5139a15444aa8627086a20cc45b874b0e5e1cb45724b1993c20c0c58c4ff39fe63e1285bc2430c7d29be271854292db054c4b690b70e5e179c8b1874a937729bc4ef830113753cce2d885b309a9324e2c585910c7129be181830914dd320e641811718312f7e0a99196939b054c8cb8f770f320ebc2ab857b08ee410481a86ef13d2324c5ef89cd001201fc61b811711a127364f483a3057a27325efc153232e) (ReplayFast.packedGroup 6 0x4074897836108f91ca615085e70e5111f6483847d121d397663689531ff61e4c4aa48498a9a0e9c2f288489be70d0c0a84de58a061534260489581b2005a394c8950e51372e1888a688e131c247b94db5846a3aa26c1c54301263f32424c50d109135ee7a3838e99ff1bec4d24ce38aa20cf48364c938aa23c42636c0bb18d92ee628b84990ae922f670e8bb90779212626088491bb620ac44f88bc98e7179c26d4c5f8c42108a23ec47d0c4e104c2a88c5f1e2131b658a88d098bf22e441a8430985b350c1188d1897b31444755474d9df21d325dcc5b304952eb64188ef91f6d2dd62ab85111fca2032536ca6d0aa52d8e0f3831c962b05744a44aa58f2640d2543c7070edd29f63c9881894f71b942a94a6d874a10b2447c21919a5221e6f98136908b0bf481747e98df60bf4391472b8b5217ea385c551230517c63db8064873f1ba43a7433f8a86024c21142e390420eaa09fc67509ae04fc2a1418d9076212205dc18d12a63fec1cc8ffb07360b8c2ab80bb208203b406d8341084a45fc7fd87990f2e14642bb856506960cfc1cf809f12aa17c40378efc8be3017c23b888f10890e7e06d8565084a02a400890e712aa44bc20288450bce317a19fc0bb084a0d048bf82e30aae410407680db110e14647fd87990f2e04d4277810514da159c2b284250c7e2554422907d0e562b5c180839e85c7109405d834122fe155c82080db110e3fec3cc879707360b8c1a5805f00ee01b477e809f12aa0cfc77b894a85c7146409a8105068245fc2ab904101da15dc7fd87990f2e159c0a9834b05c62a1c7a485f70be206640f68a7b02f50b8e1a58135020a13dc2779041028212a421085430e7a0b8c73f847485c719bc73785d703e902ee44385570a3215dc7fd87990f2e159c21280bb05c6036c07480ef01da1fa4552812100de0fcc202870b216e29f451d8565084a05cc422907d0bce2dd45ec8b848e1715942128b15108a179c51d817320fa2d8c3858b859db2065a552c2e301da146409a81051ef6027c7fd87990ace155c28c879705c604d4077810514fa13bc07680db1b0529f60778a7c94f7027c7e647e985c603bc07680db01763fec3cc8797084a180c3f48aa512aa2e1403e804f216e08f42b28a7b108a189c5ba4b858aca3fec3cb82e301de036c05d8799110e1fa4076851912aa29ec2b381210c06109442290e700a2013c2a886270e1639747f98d790602461a385cb6316ea1c2c27d4b7599b235e40cf8cfe8e17324c4cc870a96c72ee45d681b116e926662c38998954b180c212863f02e62a941cd856514f61094422907d19b246b46bc47e99ff61e5c3cc80bb05c603bc07680db0a3204d40828a6d0c061594212863f02e62a9453d884520fa46cc8d842e38a323fec098812d020a0b8c03a8c2c85c702ec28c8131020a44ec09640bb910e155c28c85771ff61e643cb8567084a31b46718d7b00ee01b42548a6d0736109456e80db00ee2a9431f812100da03b40cd837d02a60dec77e84211bc202ec75482e303ae078c639854320fa2f145d78b8516ee2e645b182250fd10b8e0a9837b154a15946da8aa5084a18fc2b2907d05c62f626dac24d084a02a40418ea90c7e066c7d3873f02f607bc143907d05c6356469a8db52072183480f4d7b98da03b406d842515ba155c28c8ffb0f321e5c2b3813509de04146bd8aa51b072544395c42520fa3e9c3958d009af7027c7bd4ce3829a31b2210c4211df931ce29c8c72990707b475d81f698db3fec28c812d1fce01cc616c39515633784785488786923fec1cd8c2d1ff61e5c3cc9097029a0c3c1a88886911f179c377860315620a5c4478d5b16331ba45874b15961a2c542a88b18910f03b407480db1e82041c28c81350aae15dc2b38565084a0524443912f00de101453e88450bce29b462fc153019218fc754817320fa40e47a58c6c910f017c06d8565084a180c873913d09520044028804f228a228c4438709042a19bc4aa8a7b108a2ac414b8ce318a6096c6864c2d8a323fec2ab87970f32425c07680e901b6041c18781351e82159c80e806d07360d446168a6d00be1594212863f01523aa40468c5f03ae41f41718ab11a6a35641288c6c98bf451462f8dc918e7416c39f85fa98bf45140f78dc90e7e05ea616cffb0f3214641878f410f2e425c083813500da29f606d8aa514db027c77e484594ce21145364a7b8bca179c53d884514f90b8e2f282e3108a2bda608c5e915f1131e2c384c697d70c0456c4bdf8a063f125a8c00b01512cde0468b1a96673cb47b043e58aca04e439783e4964f08f41ec4b1b8096030a58ccf850a06468256ec0ef18020c4c0968077005a452a555c00915552a1e1fd83f903ee29c601c8fd694cb1aac3b7452989be14a244ec351113927de2c4858d0bf927ce01a817893db1014301473f8b12162c39f49e18ab613547088f331f8525b682f8e1d0aa524a60c8819300b23b62449cda51abe089466e480d8a223aac7bf87548f5f0fec45583bc8d4b35fc6a386931af518e62db8fc289af027410a4435879a3a0a219c22519bd0f565f58c82831b0f540c689e8873f36046b78ea91a3a0e6c6a2821b12510cfe57b8a99161e2acc2f28487223d06361ea86e5073e1ebc31386790aa20df421284b50ab603cc4a98567075e190c2a9879708ee0e94419818d063e)) (q (ReplayFast.packedGroup 6 0x3403c411f85da07ac8fb831505da17440f583591d82047c202858b0c013b0617685d107320d643698ec1023d47e634090eca3ef0bb40f58397062947d633f90ec990b47d40108025190947d663a8023198d47ce17890f4a3e3049c0a851ef8256101c03f51ed8802180a8f5c5a5004205b287fc01f21fe01928f4c0851d6602c43df87eca3cf16740b651e5833e05b28f1c7e50fde39ea8f0c6651e56401a8efc5ad0c01477628d8e93002e01bc20451db8f3240d28ecc04b19c13fae0988feb0259475e8988c010b6e03bc2ad8515025a1ebc32148a38ad61c1c45151d5820e03bc28a855b02763bb40ad82e706d204bc078804b028541ee077907aa3a70b9c16751d181a603827cfcf9f129144a689488d6a39f30ac1f08d8ea39b00943e9881d10da18ac1d4441f883e11d2150c941054224da8e5c013002a031a8e4c69b07c6261a758cb5316861df459f4b538efe1e3c3c88b5281af0b3c75880d7025d471e4cc8ed0a187430c03450ffa1fe21b2285c5090a15471672181790b5e10328e1c5030a122c2a8e0c02b1cbd46fe04b820ca2cb1e141ad87731625421e8af90870bd22bea078c51501e245920aac13901fe05528dec5970b8e0f8c34885eaa377166c43491b9875246de40e87dea36b169c8d9c7d302d9050e0468079002e2c6c0a180d8a35b187c1094459906e3c1422c51ab8f2e0eba8d3c30f1e81469645383911dd9468609d8fbb02b5467e2368471079e030a8cec04504aa06128c8c4bf15fd1f2630f820e8de712d425b86f288b71f2418b445988b6116426e8fa8a3170d8438382150c3e1dba793c75f1e4e11728c4c7390edd460e1759182a30b0f841d44237846e38528c1c285038e0642094c129062d44d63108210a2431e24890446b8a7e11aa82cc4ff20b1425e27f9096a08f14048234e8d8a3644d2084c1430211135e31084d69d170bcc13c832d1d163a3410a4fc78ab63f1a7c4c5691f110fae28083eaa2431544890517f83a20b1a26ad00b09aa05ea8bdc72d0ea145e625c84b705a5456e17f888ca29f10648ce514594a602b45394f4980ee3d2289bc30713a531ce2f98c72a26700c46da4f498a363d24099511f8dca44c48a84c738bda164a182c30518e53b266d28d2d043a3552532c6bf14c90ed68988c01076a3fb476450e7914601f26f1c06f1bc542ae20c8470a12f151c2604f6f8e5e18a47b74ec98aba12d47644d819aea36041118d20a0db111c21e846ca0d3427c1d4503d903a21d281dc6e90e3d40c633584938832124c7f44f218b261cec790426383f2098a192c325117d3c7627781051e39407e2a491a69fa303bc09646e38dc63c3a414c4e71fa10f9e41c882907cd0c9679a8324a033273c1848a60a00300742d0816c93bf0bf418389de9fe721743f24fd790ae436a7e5c0bb14fd3d6637c8f589f8b00d40b94fb9860a0c1c4d74fb7834e437a4dbd1591c2126b64d680ad136d3ec601a91a287cf0f0c23c83e69f4716cc2d88f129f171cac2d48f738b1a18ea7b8c8c110a61c7a784cf851e1222927b7c33b0ea13d4e36387a09e8f012c00b4f458a06406223ec6e908f93cfe2868f44905714644154f3d803a05b279cc4431fc13cce3748f1089ab0ed426a474d8e9a218a796c555094615da14dc29b22b62452794c5a702dd3bd606d902e93770154061418d874e06342694907954a1994459c49d0a5a14bc23684f50edd134e23c88b281ef054c7cf837d120e03dc4ab84d30a322534415c555105522962a789ba89a71be407b890706fa22942698ef50a9e1ba4773815d067a029c4de4ef582ba275a452c15d13a520ae60283c70aed134e32183af078f128c3ce40f781ee054c7cf40f782ba241c2b2894d11a2127c2aa8519180a252c2bb87930a1a11dc24a8955129e17941e184d312a212cc41580f7020e251437d82fd078d20ae374854f0786143441584db05f204c409a80db00be26ec77a83e89057153c286889f114a376c41589bb1ea6036c02f812e89a714642bb84770a1a03bc26982f905fa3cfc4a24f258a9e3c4277bcef7168e17a45404ef78bce179453c4df18aaa12546f886f49d93150c21d8c009d570a644aa4e6f892a15da72ec5190aed360e42e87da9a03142481e4c6d83ce180a45bc79305c91a8614f86a0912f225c45b490782c202ea23ec48710910ec617e8307139502ee4a9855718da146421280bb226611f205dc0bb18da254c28c85570aee159c03b847d096a0ecc60080ef1d5621441d88fe71fda37846c140bb920e31b405d8425062a340423e8de59802452c077802d0259340605d8907062a31b44a985190aae15dc23e8c0101de0fec096499f86ca0b1a483c42512a6155c6368519020e241c8b3847c920f31b44a985190aae15dc083885108fb254405d847d129106360c68de488fb11f47b789568e530e9c6f2447d81762524374847d0e52215617e89448e53254c63685190aae15dc23b8e5d1092252c72e862708fa254c6368ffb0f26153428184b30aae44bc39488550df6269419c89468e53189c2a681411e52251223ec6e912a631b408385030a32155c2bb84771cba189c23e82f90262036c68085251f1511f663689530a32155c2bb84771cba212431381070a061ca423e836112160c44098896701b6267a23ecc6d12a614642ab857708ee140c72e86270e52) (ReplayFast.packedGroup 6 0xd1c1b38329064e0d9468980d90186035c12f891922161f1a11cc56b1766155c7fd87631b923df428c87930492357c0a68c7f00de3f9c0cd8217047209146898cbb004216840b587d11c2e3acc06b846316bd117e2b580a7087248242a141238a323fec3cb806f0dde155c188884517663df478580ed01d2048c2b587670eca1d8c27d8dc90a8610e422f842318be16242c68591002e0b4c02d80571bd20a347e3484582760bea3d7c8f10e1302ec4ba46a58132031a19fca132102211450f42fb92920b8e07b88ea82431ebc30240e38ad61d846e48a490a8501be0378ffb0f2e14642ab856b1ea203b40718315026a1d8c62340e38a323fec3cb806f1ea203a407680e302e604848e2809f1d2504867fd87970a3201bc7a880ed01c605cc07786ef01d21e4c7be809f002e029c25483cf067e2282071cffb01c6146403787971ea203bc3c986ef0c0627a48438d5a81c714647fd879700de3d4407786ef01da1e4c2ab8f7d093e0cfc38381070ad62284384905d07da0f347bd809f1b9218fc2de873480df3fec3cb87930a323df44f6812101b6038c1e883f307f6127c77086ef00de3c2c72a824905f6041c38388a117522ecc5b68baf22ee464431582e285f71bbc06d9139062a040c4518a13143e27f45118a1705f61ba435248a381ee2522037c0e300ea01bc6f048a18ad640823e0c10511411ebe05d8ef681c7009c03e812101b614647f58ffb0f2e038c18a86ef11460cfe4f48bb282433fec3cb8519067e038c3778121004e454403e810500a21f040938ba282430cfc7fd85190ad62ecc63f80ed02421d9427d805100f90cfe7be83fb18020cfc377814913d231fa19fc5191efa0fec60086ef0932127c1f98ffb0f2627b43cb85570ad61ebc5b38c791e1631fc124917718f619ec63e87610c320cfa3d7c6ef0242049c3d79151174705342b5876509f62e8c1c08ba48f5f15ac5d987ae96bf33841b780c4812b025409d80c48f832d9c2b58feb00fa049402887af8eca13ea370c5871ee50cae73c8f9281af3fec06b876718ad052e2ab8c4681c7155c7be8519180222ac1fd84432295035e195824d1ff61e5c28c85571efa035c62c86ef0976300407790770b6e1b8462580e308861eba071cc3901a6044c5f18f51025a006c0cd80e30f821f0c72487d721be31040ea81c718a6479c61e40d786563fec3cb87930a321b94898917702960dac5f186e52262447c6288c4d0226035c0768b5e81af035c097414b8a320cac37291311ff61e5c88f8c51189a049c1b583151fce01cc6f0814b1e15314617e836b230d2d7e322824d062a066c5af8c41051a437c3ef87d318a230f40f0823718a619ec62a4c518b4a3cf25afc19b03aa071c6298c3d0bca00748f387d90f6e01a206bc24d0226041c8c382fd189a048c092831518720d945f180d70336006c62591d10f821f0c72487d721be47ac62081c718790cae5af8ffb0f2e1e4c28c85571efa15ac195814102961ce42a18c4f1e06054437780ed01d23c7462c843901262d7c88f8381189a3e0427d845f1d2612a2195cb5f1ff61e5c28c85571efa15ac19581070e0e37ac62886ef18b2447c07b90e78dd2287a628c10710a23d0407780f10622439c097432b9ff61e5c7e3414b866e3fec3cb8f7d0aae14640a5832b18a20d1a7e3caaf1bd60dc2628c14d16be15ac0518765155e37ac098812f09f60dc418888a307e601f2557c10702060dc2124c4470491052e5af8a51029605342b5809f014e08e40518aaf051a1d8c3b2836b188e3b64098812f03a6480a623c1011e392abe2b58761155d29461b283469493186423084228657313c1a187390aae15ac0a08b5f0a863fec3c98f7d0a320cac623814d087209247e38c391f4e31543778033006231646288c3d097e088454c442181d203b403b806d002e108420e84a8948f291c524864f14a1291e329864d148d48a636582c4966b055c59a4ebf86c21f2475f876ea44f489c28f8d910cf6364a913cd951b3a1a446d15061a44e418c8308d08a44f32c4666821d194148966ba8cd3033e33f2911c0bb15954886910871b0e2e367a910cdad0e32368290fc1b70356325a6e2c0d51b8a0d2416a43eb874e0faa90cc1272431487600e90d924373a840b5432b82820cac443521980520794648521784ae196290ac103224939be2aa8e6ea4271e64065516d8f320b92405cd491016379a84ed1cb22a93526397833b22d90e461ca8393072235227d7c72d1f5d1366329841309b2427226ec4dd08b93e467c88592a423016c0ca520f83ae01f27bec5191ef9377e082806f1bbd48366d38cd3044234ba905c6350b251d663968758a4131ce41a35207854a1fe43d390cca22308441a582129cef39dc757498384f617547294911896e14dc29c911091bf237c488806113053ac62d683be9c0b10a41ee83a885c7168401082e31c09123633f845309192d4e27482ef24051e365a98eb10f1a1dec5a042018c160802902c4071cc9480e740819700b213ea171c7d9097e0b8a900c6bd1da147fe704816e823f09cc13a811ea3bf0ffc8ef51fd8f0a1e1c56250e1a1c205b28fdc45312793e0617684f90eca0e641bccf8106f147de1cb82c68ba317240ce90a281ef1e1c07b400d8022003403e411f85da07ac18a91f3023e07ac2e88ed10d7a40cc1464ec18022)))) (q (q (q (ReplayFast.packedGroup 6 0x54419b82fa88ab1dfc2a2855d031a253c498894b0df211520c6c4bb160e2ad4580906715f2194c0c6471f80ea0ed6081829d1bd5035e06b8075020637ac4a5829d9d1a338206bc0d706da255a06bc9fd00ea040c6f5894f19c2251423f804b0f221bec17e812f0a2a25442a380b993d2340203ac457020637ac09d80c101ae02e450a875700ea0ed456c8efd0dfe1cb43b98f83117e230477c88530e3e0dcc577829d1602338c54d83431e06470c83387e88e3f040c22b8a15076a37ac05c80d71dfa01d43b98ad90dfe3e0c4608853117e3be46ed82631616153c8e190671e8a3b947b082f9066e29a4096902900ee1c8c58043b5942a1df403a8a1501e21c7c42a8a26853b040c6f580b901ae04ec2b6855d08320a74052889481e3040c09d856d0ab603bc8988c0101e2098c89c83b51efd1c7e4a487f30e3e25423f9ca150fe61d6c46288670a1233b23f9c34d0fe6285238fc509142a1be41a68075020637ac05c80d7128e25146f38efd117e230442989e91e8a1c7c7b082f91206287c6ed9096943f177c1d283db1e92252a131c55b01de14548d24075943e28543bf826306be28540818deb0172035c22b813b14522b8477e87331dda04bc17c831105ce372c8ea80d92386005c7ac8075182128a61318a15020637ac05c80d71dfa3bb417c831123aa289e4a885091425098e50f8a150efe0d7c50a82630fe71ccc4a34263942a146c28a84e5143e0d7c0818deb0182115c055875b118623143f9886712a6251c4a889311f8211dc8c7894d014e1bd448d86450522098a511c0a7068e40a250fc353129128661b3834d15e528564ab835b06ce0db44fe8949128e251419c872f0df60bf444cc073113127f622b8952816f040c6f58369016e02f477e913888af3df423b85571ff6146408189fd1e5a1274252879922ce115c50c8a1505f23bb406d8f08943301bc4ab445795da115c57f4a159ff61dc42818a138dd21be481f41438096009c0a149fd9e1a228a391c4c50e521c8c06d8af905f21464776445788ae1e1c2a88b0515ee0f0c209850d13fa2c3c39686f91f7e194c5598ee711760ce405d8adf06c6287a4fec787084a01bc5858bd710c6219477c885313fa1fa456f836115ad115e2a886e9160a2bdc20983c30f0e03dc87381031bd602ac22b88371076218446190911f0a419c0378b1893fb324c7928afe88ab42443298861106e3c147d48454933f210c41b84d2885f1434374842e8c37186c2114975875e1bbc6c248a39ff601bc3ce44d98a9211ec26c48519f9a04d2424c7711ff5211623386728f8f13ec1fa81348c0b166c8c244f18b92183412e8e7a88bf392470b87cd0b063aba19fc4f109ca13dc275905b03d20fd42ff43299a4e33d412d8c62860b36ac697825d19f90bee2a786e91e6d0a761af832f22f2150a124c05504f6064206bc1051f7901ce372913113d101be06b813d00e601bc7fd87970f26146405380a502920b247f38f9881af14647fd8f7d0aae1e4c3cb806f00e6035c124830505f61dc41b780ef01b60dac19f40d7853a0544277845e80e70c1406b807306ce286a039c6050ad601cc1944605860a035c12482fd143610861b68ad28653035c124806f051e3fec3b8832906722bfc374854f1af63c42194c30501ae01bc7fd87970ee23df428c8a2f16620dbc1b68ded162e108437d8ef4860b03dc12440d78ad601cc7fd87710ade02ec212824900de3df43cb87930a32155c18284990dde035c6f6860306de439c30287c701da0eec19447c7a1ce10947a88f95065336bc11cca19074e287a06bc771065248a411c80d7155e04bc0f281308843040c77681e5025d08e623b877101b6211411c87c70841211607480ed020e0c4409a806d14751f1e16c833e8653109423b836f055e0dac210912d05fa0ca406d833e86530abc31f866b06de0ca43e381e504e63d3c23a853f14a205423e3cdef1af10c167fd8f7d0f261e5c1248771108a0c1442486fb05fa11dc3e3895090931bec17e82d9084a12a43b891772272036c586854d17bd0c161828ffb0f2621241b68ada90930c147fd87930ee215bc05d8a22860b25442818ffb0f261e5c1248845084a3df425487710c4e1ba4182836706da44e406d8f570e5e2b42182c6e91ff61e4c3cb806f049210947be84a90ee215bc05d8a13203a267c4fe8a15060a22c489048459ff61dc42b780bb0206041c50981031efa3fec3b8856f017611dc5118a1f0df60bf43e3c54d0c4e3d143748bad113d10865148a2714561ba442443298c06079c0f4812c853b04bc09881e505390bee0539228853b029c164406f80de09267fd8797129108e62b5813b0206056c05c8763166a02fc25c8efd002e009c097406f80de08e414c824905370dbc49842499ff61e5c17d423980de3fec3c9823906de3aac55b42399ff61e4c0a5c0f711f5048e14d892112120a744bd40e38dd22c1206bc1411be501be2b5807313d201ba039c5571efa146460080ef22623f9483b84430c721b7c0a5885080df3fec3cb88450a321bbc06b8ffb0aae01cc5d9806f0f263df42b58f0b01da1d8c2a18c47084204d2039c06f1ff61e5c28c856b029a04b47f3813100e604040a58017013e482206bc5191ff6155c3cb86ef176601bc3c98f7d0ad62114091814d04923f9c22f80e31ac61d8c6e485430472) (ReplayFast.packedGroup 6 0x13c4fe4c3986e6270c1bd4c1b80663984225904f1ff10a2614490b4982316840b54c0984a2021487948e188f62652086c10d11c12fa62d090b097cb2f94681825918892f9612b825518e12f8e3b9891697bf0a0c7274bb382320c2a5d6c7f705491f9e15287e703052ea63c48fae974705fc682475f8ca61d7a5b3c6f90a121ccc3be88ba96bf34ac688822519512d466928d0b044a328a458c8b11e652d06289907e96331ba458c48b191623d12450c51b11412cc66978d57043a369a595c75520be154a58cc74f1df23d6a4f8c289018d141627f8ddc87cf154425983a70a0227c44178843085a1d0c26040e9874e141407484d3022e0f9a58bc7331f592c4e2ae844e86eb05041ba44d18a2a1342586c1e323812c2e30b90b296131e1c3c28b40960315542ba4aaf84de394a554c3e300d116662cc83e10eb92a9611784549547077c8d14aa188860e9254dc23f1c4128ae3c1847c9427155c8ed4a0989d23fda4e3c08d16a233824e2c3451545270e1ab893093831dcc50948718b9221c24dfcbf5034e325a4d1c9a3190204745f449a38232045c60a492b83da405c0fb491d918620ec2694919878612043258fc92131241e05d8aa8919b150c21c8fa691671e4c48348498a321e647fb47cf84ee0b1238ecddf19c11c4625286428acb3ddc45141558a061ba467f40cb9d4242c2035c551193500de5578a2b00d61c4401b406b96022a6c3b880cb124500de1ad88e907a22c040aa8a9b06b624ac3b8806b0a320ebc78d8951124a00dc1ac83a701923d2c62e406b924e15941e1850d16022a6c3b883af22da23344a8892501f212cc2a686e900d61ca43878f188e232c0433288b2806f00dc7ca812c82ab246450489c710921c74388877106aa0d3c54d835b0196268c2b288b3123a270c07f8303015a27044df815507861f3c26f84b3075e2712459ca9b0ee222cc55249c395420c0c4e14b058aa201aa4e3c783138d2c0e2aa8c04938f21244e34a0994122c024e3c9c706060d544b14b018f0624b248cc359123121264248a9a94132a6c3b88ffb0cce2a6c1ad866501921dc450484bb06aa268c7a585570af61bbc358871b0e2e31ba504ca9b141246ac4e24a0986060d5448e49a39412268a035c501074e11e41e1806a95ff09a48df4afd924a12144914af7880a12ba570c54f15c12bbe1a88ed281fb03f48ad4aed9c1221b2575c4bb0ddd181600f860495cf19743114ae59836302412f8be495c314042624adfa43e2ffa56dcce7189e096c6844ad9897212d429d915495af0a1c8784ab385d643c2534c02901e900de01b83ba92571e144958771156629a4568cffb06312ade09d91a1156b00bc0a84ab38f0e24841aa8aaf8ee624ba54dc785125529a60438a2a94a3155c2bd4a2b8f0e2482514c3af0011289e2d486a70c750c9e19382d09447467c064478b958e1e2c5664a1f94a61e2c52c4a198c5a274a419c443106528562d68fc293fb09c486e499f8236006c033489589f60bc45c247f38b8e1fca42ac5c10bd621cc724825d10d11fce2f590bd0f991e4642c86588f031b2c3d0462b835e18aa3bfce490f72436418180668c57171c1f0801f0b3e46ec434862b217d1d760118e90824b013409280788e470794013804f201a04940958b8505d2225238fc1a30b8e0114860452784e20652292c3fb0a470e9403d452183a23c7a166c0d30599137641187b900cd130e01983bd1c220f0222ccffb095d115e8da887488ab00ac66d43b5805a3fe21d2d14b07750a7613789ba84c7169c1d5818d9ffa21b2078c02700f503a64cf904681af1ffc27d40b79dd6180203ac45712a6035c4a580b701de254405b807501b613fc2a3826308ee11ec4a680f1074a130c6ed889f01d20db405b8945031a25243c280ef13d21fa2131c0b701b61e147e088631bb6416407789e881d303a44ab418d81d20d6c4ab40e981ae252c3bb829d01d206342a384ff00ea25241a9834d128a251c37f8733203e22ec23b83b481d302dc07480ed0206098c6f5429d80ea035c3c0829d08ee11ec4a5818d09fe151c1dac18d016e03a407680db020637ac0558fdb1262253432980f1074a130c42188371e0a1d743af852509b90a763c08075016e03a407681031bd602ac0c68fc110c2116432982639fb624c20c6c0b701de254203ac075129d03c607480ed0142477206bc075129e11fc05b80ef01b62e444a840b780ea115c05b834d06b6098c06b80f115fa2c4c5848ae5161e141c2a5847f22ca2c643978fc11bba218c5818ef9201240a2078c075016e035c081835706b60d341a984571bd602ac14e8b07156a2be457080f1031a1dcc1e18b2b0ca6029c7938a9b0a4e202a14ec10300ea37ac055829d08aa253a14ec0b700ea252c06bc357076902de03a8457020637ac05580d715d62bbc290845515ce02dc14e44558efa142423f8455213620dc41d8861118615cc291875a8a43115c06b8aef0f0a040c6f580ab01ae01d4575845715de2864579836d22722b9c290883710c211fc8474521a246288c57440d780ea115c0818deb0156035c1b7836906c644e44ab877f12a6253c4a5847f08aa426c41d88c3224e251a22ac5090df2149429088ba81af01d40818deb01ae3384025812f0a2a2542078c457161614540788eed0622475206bc71f01ae01d422b813b08aa)) (q (ReplayFast.packedGroup 6 0x3afc32481cf14e619ec5cc8ebf09d614dc236839b0c9f090c9144649873637b2323c77d1d7e192450689ff16ae06dc3238a8514ba19443278a8b14e61b1c5cb464793fe2d5c0db877d0c92283475f824116fe0e6c3238b970d8e440c1b689fb1406193c503464793fe2d5c0db801d0efa19245068ebf120a2e3c2ce85c114e6479c3e887db10b60e0432349ff8efa19245068ebf120a2e3c1208b7f009e3b4c87285d5172e06e451c836d07360e044ff4a39950a29743278a8b0d962e542298ce116b9283675f824116fe2e7c5068ed30baa2912506c6450a7213b43b78b57036e245a324c24116fe07445cb864913cf1c6c5cf464984822dfc0e88b970336073c5ab801d23ce1f6c42d87d10b8216743be8ebf120a2e3c53983810736191e2e084b70972279c3248ac1141a191c2c2836d06ce2ae416b8a471575192625b84b90c92193c51c858506da0d9c58e82d7165a291e1658b8a93cf17045648b3d0c9e2d0c2f586cb07c62e524e4c11d06151df63be86451d7e24145c7824116fe0be429b84eb09de13841c18b9f148e11b43658ded0702073c5ab8135023a272432689e6948f1df41c18b9f1d7e24145c7824116fe291c5cb81b90b82295c541864b1dea073c1c08a529deb06e4539c59d096a29ca541cebf120a2e3c1c08ac094af291c5cb85c1037216741208b7f096a194c3268a57039e29ce5ab801d23ce1f6c42d85eb0e320f441f08b9d1fbe2e4a52bc1b9121d291e75f824116fe17540e886c71da62d5c0db8a5715050e0e75f8905171e09045bf8383148e29142ea81d11da62d5c0db8a530ca629ca523c64504822dfc29b84eb148d1df6322824116fe14dc275839b173e1df4523ca4708e91df61cd8b9f04822dfc29d84ef0efa056c523cea7148b1c6c5cb477d89c214ac1cd8f55173e1d5c75f8905171e1df43298a47148a0af42b88037172a1b0c727477d89c214ac1cd8f55173e1df449f4ebf84823a461368b7e9d13101489d4de796ae00745c381b105f205940fb8e891732400411387d91bce1edc01d80629d1309045bf85d5003a12d473085a91726169c0b687d90f6e01a41e883dd0bf61aec5ca4de783620be40b281670fae1f4c40387f706160a8c16c824d125528ee1e883e107c62e4c79c8b94937b00f40324905829a2d9408c814d05f2451c1208b7f120a2d5c0a68b65096a275c4de81cf135e06e45cb9093172612fc1c98b9c937b09045bf890516ae013c25c8b87036226bc0eb8bb31bce2e641138027147626f2482c14d16ca0be425a84ef09c2017c0db811b0266275c4828b9d23d612fc3ec8b930f6e2ecc25a80331d620f440344bb3973a28f638c8b96920b13840a682f909de017c0998b65023606dc4d7802104822dfc0b28de7173240043ec87b7120a2d7401e8062920b017c25c84eb09c20154046801700662e4c4828ea7172e10341f089d0920b12dc25a8a3d03ed0e4e2d586f2848312d475f824105b62e2c25b82d91d1109067488ef50fa239240cf817d05f205945d98b8f1e323c7478d8b57008243640c085c917360e4c5ae825504810e4e4828241970e0e4c12086b30589241614781ed1e4e3cec23386b10ce60db44824f2796ae2e4c27584e1172a10241ee890a9e373c6c5c38f27030201147884f2784aa3c4278ec24d030606042e4804517360a2c5ae4f1b872609040f482c1049a09d40c185c917353c665cb85c7082243640228b571e2339ec5ae4bb39d221f5c403819f096a12e41c08bb306162d94089902c9cb3184472c4bb387022eca77ac7db10b61f643db819f096a00cc7888b951dea2e5c8498eb116ae0f4400e8041023a019a788c033096a20cc2218b9723023bde38c8b9c9deb12d47308b990066171c34885eb07a21c647ee8b9c9ddb0084775c14d16c93a460cf84b51d223b9e2ca85a50de62e7275fc5a70b422e4c755ce6117313a468f28169004a00845c98b651cc2393c0a68b8e9d1312e41694e7b804e12e472dc08d1e8d393e115821f173129be2708a6e9c230684704483d885220f2704c5c9219a38167f986589be705740314de9a19a1f8c3df80b09897170400e81bb07c6312a6f3c5b10de537762c385890cdd372e25a919a9a0b34146de81af186d2c263b98b089b5f25fc24489849af713d43b6846c88d315a427584690a85358e1d3894a9a231e1c578c78315e1342e8bb878f22a1340e2e4921c86ef183412e81fc86e30ddc1b84d0190da30446c44cff8666446a61ec1cf187920f663d83dd1c1a20f42464ced87b62a7a671c6e90e51336e35e90b6952f2a5c49649f1811a119c02a89f099531adc4014b5389f22d4a64dc25f23d1323e12c91fa9903007c8dd4c7f8b4e47322acc7730ab12a7e0128a9e95cf1cdc5734263804a098a63ec7071d7d31ee2cf8e048a0b15242824c538b4e314a604c21d18112ace1438ab2944f1844513432785ce0c9a3aec1eb23dd168e2d1875c98f307548824c718dba3a6a637c2811d1111ae29b846a954700ac55143b7847a3882123c247076d317e04e8c5e98bb027489a4c5984f6394c2c690b2827f187409f45598aa23e3a26ac55909a91a863c486a098af1dcc6474c559f724062629c02507593146825819900b2396a577c5d503ae2bbc87a4c4d81762892625d06b02cd311608d8066988315742ad83c0953f169c54f886c987b) (ReplayFast.packedGroup 6 0x740d9839d0fa239241208b8d0b622e6a166c275042e1ae20cbc1b3003a0e743ec87b7137a2d743ed885b0b3a43445cd89f10d8105965ab801d02ca0b345c381b3073a1f643ed87b710b60c2c0cb8b970b3a1abc4de84df16ba07c44f890d11735137e5ab82cd170e06cc48582cd170e2d5c0d98197172e0c2c25a84eb09c212942068e6117321a4c5354197970e137c00e81b3073a1f4472486b5173611745bf8241171a07542ea87d90f6e26f45ae805505d6065a35ac1b3003a0e743ec87b7137a2d741208b8d0d6a1b065bf804100c91ae62128443153e2e4a35ac1d50511137e5c3830b04822e341e884df007a01045ae8b7f091e07541448b9a89bf0f4426f45b188ba2dfc1428c7889bf2e1c185801d03660e743ec87b700c6123c5cd85cf0d621cac13a81650496045c77544918d6209045c681d50c05123e00e81b3073a1f4c3fb87d11c9209d410b8241171a11745bf81d50baa123c5cc8681054e093412c8e5316b9123e2d486bb0bfd117612b8fb6861700740d9839d0fb6216c3ec883f0f6e15bc5aa84b1096a14ac2708b950aea03ec5cb830b07a20f745c980331d610c2e1208b8d003a06cc1ce87d30fee1f643db8275042e26f40328b5d00822dfc0ea85d50512394c35c8b9b049a2e6433f82a681f706cc00e859d0d360f8c4de85eb091e019403484910b8217142e1850f082603ec26f883908b90b365ab8241171a0c2c2d882cd0336079c0e68b9716fe010400e839d0fb21edc35780648b6314ac27083a11ea90c2e00e86790b622e642d086c1172e06ec1ce87db10b60c2c35a86cb17362e542e090d6861716c45cc84b5173e1d0c18546c18a56138436386c90ae90b365ab82c7059a19c600e853b09de0e743e887d91c921edc1938b5d02b600f44738df312110e7613a82171dce05aa193c24d04ee09bc5cd90df16fd0b360d08e9084eb19c40cd832704ea0e74166852b09c21b6c164467184822e34360801d00422d5c3388b648d8309d41ce82cd04822e343608b970efa0b2416281e5039a09345ab8b7f10d21f7c3e991e68efb0c9c13a82cd0a56138436dc6cb0aed1b060f386c705911abe25a8a3a8ce312d42d2c4b90707049c5344327859a0e7413a83270d821e82193cb9907061d245c78241171a0b341ce82751ea62e5c2d284b70f421e7c33c86b50eae2e6c30485c1064e2e2c36d858510ae1f44444839d070616941668657049a0b040cd8eed02d909d61ce8b9f0ce22c241c182cd073a14e4276876f04ea2e7c16286ad0e862e62338c52b09c23d52324c3e119010e761c182cd04822e341d0839d173e1d145c745b18a561384360901087072e7425a86ee859b12d4166830b8dde2e72166cb8704822e34324822717320b340da819d03662e5c1858b7e859b0e0c25a8e61172609045c682cd001212d4533814d097e2d92166c5b10b4a0e0c1208b8d096e05b43e887cb029a0d1c5b2831f059a0c9c5c54649896a191e3748a9887070e0c5cb81b5171e089425a8241171a23fc004838512410e0e5c78225006e2e7c1208b8d096e12d41c18b7f033a23fc0f5800916ae00743238b9b04ae3edc3ef87d302d63a1c2ca86f11739191e3578eb487072e3c1128241171a075447f81b306172d5c17590f4848305941208b7f120a2e3c1c18b8706fe08940d886470baa19243eb87d3100e1fdc151824d06162d7412c8b9b0c9e092c49088ff15de2d5c08e8de68c9f12dc2d49004861717545c78b8706fe3aec72982d903ae0c2c08e8b568c930e0c5c381b1120a2e3c112816702d216c42d08b988c8f0e0c5c381b1120a2e3c112837f172e16740b487d30fee191c5cc86930559191e1c18b87036224145c78225172e16740b487d30fee0dfc1208b7f055a0a8c33c86870d3209345cd8b9f0bae39622d8c4b5004a39845c9438384822dfc25b83831736175c2d8864f06fa09045bf8383173630f45ab81b7003a3afc4828b8f1c9e059c3eb88070c92074432391028c9309045bf8383173630f43248b970ce22e4c77b84b509c2460401984431df63f72338c24116fe0e0c5cd8c3d16ae00740db8905171e393c0b387d910422e641f08c7b172a27c45ae803d21fd193e4828b8f070209045bf83831736175c25b864f0b6318442c985a90b622eca327cebf09d624145c78e4f04822dfc1c18b9b187a2d5c0db864f0d6a45fc5cb801d02ce1f6c3d687d910422e6425a84e10e922e743388a73214210948c08b93081a0f8459c4671896a1a443138b950c0a2e4c22191808c9309045bf83831736175c75f89050c92193c328c6ad0c2219c2327cb9f171e1d1c5cc464987062e6c75f86b50ece19ca323c2d913910e0e75f853709d6191432381530706192432786511bda11b406446518c9e192432386451d7e24145c7824116fe14dc2758b5d08ea1df45cb85d51da62d5c0db86508efb13ac29b864508ea2d7432786490c8e3afc4828b8f037219461c091448c9f19241c18ebf04822dfc0cd81cf03a22e5c2e08a730d0a19ec5ca864f173119261cd83838c8e191475f824116fe0be429b84eb09de13845cf8651070619240e88ea715de2d7423a8b57026a06dc08e89ac8ca32e7c522824116fe07445064649948a2e7a323c64504822dfc29b84eb0c8e11d47538b9713ce09045bf84eb0a6e191432384751d4e2e5c2e081b908da))) (q (q (ReplayFast.packedGroup 6 0x7040038b6901ce00d45c68031048a1abc72a80df029a05ec805887f038e2e645b28595173a2e4c5bf86930b32171c08dd03d0bd500d65ab800716d213bc27082f9006a2d94099811b04822e5c13a86af13a109060038b690b5e039c018824502f5065e22e8257034e39b2073cb8f0a7614e425b84b901ce0cd416982d905e60b9c1a48b7f01ca2e1c5c6837f034a001c5b480df173208a40cb8b0d1cf62e5c5ae86930b8e09543f34197800e2da401880e5170e2e341bf84b509722d5c07d80f516ca046c4e740fb89de138409a40e7896e12e416a80e717162e3c0038b6909da13bc018819716ae0b345c682f701f6072c72f40fb800e2da401880fb04810b360038b6901be2e6401882d901ca2e1c19382eb172e2dfc0e086930b2e1abc02085c7217e1042073c4b709720b545c5819716ae001c5b48031171e03945c382cd171a0c9c5cb81c101f6039a193c1e11cbd0b360cb8b57000e2da401880e5170e06f41668e5f01cd0b365c78197000e2da407d81cb16fe0b6c4a240fb96ae03945c3800716d2037c5cc8229172e1abc13a8a9502e21bcc07d4275896a13ac270840d081e110c538419781ca2e1c5c7800716d2037c5cc822900622c3473d8b9716ba1a4c0cb8b8d06fe06fc12081c916fe171c12a82db0fcd09060038b6923462eca0cbcb99171e001c5b48aa301f71d245ce4035896a12e427784e1006a04d407a40e7972e017c0038b6909d613847218b93081a0f8453140e5800e2da411e800716d2039c72580e516ae001c5b480e720be2d9400d819b038a07640ee8b7f171a2e5c02085c701f62e4c1f08c450f6239240c382d905b638cc5c540fb800e21fc5b440e7800e2da45ce80e701f607640ee8a3d171903ee0038fc516d1039e0038b6901ce2e340ec80fb1c322e5a07dcb65000e2da40738b8d03b2382c5c984bf01ca13bc270812f09d6138407285df081a2d5c5c983e1096a045c4f540e781ca2d940038b6909de138417c813301ce077451e40e781ca2d5c08d800716d212d47058b93097e26e40d581c316fe2e5c136911481cb001c5b483d9000e08f45b44007896a12e41208b8d01f6001c1c18b64800f065c5cb859d01f609045c684b9004203945ae8007170e06d4013839d0fa21f6c724885b02de2dfc0e9804f002e00341e890d115662e6a003c00704822e3407d81e501ca2d740108197172e09d415e80e716fe068c022839d0fa61f7c763841081cf09d41588241171a03ec0f282eb21c9001e0038b9d01f609045c682cd16fe09b402781e5096e12d40738194859b09045c680fb03ca03945ae8021032e2e5c0d185c7008a0e743e88e49030a09348fb416f8b8e4672073c5870de1039673d80fa800f09d410b8021032e2e5c2ce816f0fb6216c3e88e4901f609045c68007172603945bf82cd03ca039a166c197172e171c0d180fb0fa239245c3919d1e21039e0cb8b970b8e068c0738b5d219a46745cd8b8710d61c545cf40e781f600b40cb8b97096a012c03e83d107f6034c5ca86911d55039625c80fb005a013c00b809f04e9034e2ce81a30b8e17aa003c275042e00840cb8b970b3a05bc3ec88210fae1f0c3e88e4901f609045c684b7097212fc2d183d101ce066c0e98b7f01ca001c069841117160b64169419781f609d410b8241171a12d40f59093172600942d3819716ca0e4c5ce84bf02de1f6441087a90b460f44073c07f0226039a0cbc0fb096a09042d28b8c82cb14ec7e940fb8a6e13ac29584e116ae065c1668b9501f616a42d68b99089e2e4c204842907ba25fa07dc19716ae05940d08b7f0baa03ec5c38241171a079c2fe86bd0d6624420b2c2cd172a2d5c1938b5d007a13ac29b846f01f62e1c1208b8d032e079c0b2801d073a243c48987d908fe17c2193cb57032e03ec5c38ea716fe06841df801d073a1f4472483270fb61eb43ec8821059a2e541208b8d03ce09d410b85390a6e12dc25a82c70d7a1acc5cc8b9b0c46168463d91f518e62e4c21283b8877f03ec5c38241072e2e32166c0fb170e09045c6839716ae065c07d8b870d9209045c681e7058e19c45ab81a116fe03ec5c38241171a065c0f3826d058d065e5cb8b57003a06ec1ce87d90f6e03ec5c38241171a065c5cd82cd00ca00f40208b5d16fe07342eb8aae859b1abc5ab419784822e345ab801d01f62e1c2ce81bb073a1f643db87db10b61f4472486af0b82065c5ca80650bd600f4020868316ba2dfc5cf8327039a0e846f6419787c6019401e804116ba2dfc0e68aaf051216fc5cd86850bd503ee5ab801d04ea085c1208b8d03660e743e887db0fa6392442d87f7032e2e5407d8b9b0d1a11741538b7f049a31e45cb859d07c6434207dcb57032e2e5400e81b3073a1f4c3fb87db10b61f6441f87b704ea085c5aa84b1059a2e5c34d83e301f60c2e156816300d10b362e7864f16ae065c5ca801d03660e743ec882104ea12d427584e1173231ec5c985ad00660efc0539140832f2d5c00e81b3073a1f4c3fb87d90f6e1f44724819707a21abc5cb82cd06162d7401e8063091e12445bf448f822609d410b8241171a09540c082a305b239a2185cb57032e1abc5cb82cd0d620f440b2846709590b365ab81970d5e2e5c1e8848f1735065e5ab81b3003a0e743ec87b7137a2d740b28197172e0b3418584df8d62200a185cb9716ae) (ReplayFast.packedGroup 6 0x7346d08c2b19a633f42ce90b12092034a090c4bf1b1d03a609080e9135525de4788937015a25da4d8c9b1063635d2500c0bb169926ae47c8f77075e3f846c782390e131c2451a4239875e3f846c78ffb146208e247bc31d1ae922765a783a7169103a647b812111f2155c7fd8ff7206a144407489a7056e22741d140e99ef23fdc2888fe11b1e13f42ab90351ff626ac516873301d20adc6ab83a305f228a403f8f591856473c0e08a0081d303a46c748f7824223e447b88b306b2269e0648c6b017624ec056898a91ef22cc7fd8f7923563f846c7835901d3269c0648c6b01d228446ab40e992a223cc47b88f5141e09640744a11857e0e5c03f8d75023a30aa507ca0f074e284247cc9a911f128c60ae8a4c945b28b45184239847223d24f2c0bb13c9293605d88da94870c5c6ba49ab948629341d38a3e873b093c12882530739048609089ab1ff628824d5c1211ff626a20a5c4f119f904860a589ab024223e24d5c14b024226a605d898c934f26a44d583a7134d11f6374916282971abc1d78b6516d23de447a814b12a211f44794b6982ba2a625b2c6af16af0ebc3848f791fc22d5a5aecdbf095236625abca351b1d27d62a8917a8cdb1624336412196aa369c31f83af15563de44fa81211b412d561d78f79152e2aac5aa807f0c06355c6158da103821e8254bca97131e18b448d4a978c522a5a5aac7a9075e2aac7bc8b5380fe180c11e8a0296a3092c88b8b4b89ae399a556cd7519a648940db8c3d18552a9e59e8aad0c4e2a9a220c5530882190a58cc58b1d7928de37c872d163128d651a8a369687106c8884b3d8c5218b45a549ef8c5218b44f74b3b9ec6338a59cc6290c5a2cea446c90900c225ca400c8c11002223244bc799075d1d4644b8750966b1bbc6d6439d9b560e746354b2d83961b42590c60d0082172412e8b1d830a3fcc32b49358e32353a48cd05d0bf51a8e24085e50d450a663c386e90a061bec17e8813116224d414c896e91231bec458481385fa204c3f446a38c961a8c44888371e0a2462550c033154122c62a788b09623172490b4a498342487229bc5371491193e2cb864e907b007c41e4ab98a9e2ae2559c68515652b662958ad89383140c4e044ef89de2d4a354c1af2379145600e851484831aa41204aef803e31ea419c055230514c6019883288d714c42354acb84ee3cea564c09f0c7d1f1e28d87c691631e1c45841558a9e055222bc02108ad21560d7885489e713cc62345698ad22cd255dc255240d29262968a4895731e1c799471f8b3a1c7a559c25f21d510be23c842e8c4717043114a9981ee232254ac45304c2382248ec87f16551d7e4aa86271299194e329891d0ebd2a2e2098a8a85ef35c468c825f18b5063e1d78950822304440c782f6951711e47cb4a8984fa19da39dc73b1f212a16661848e94ff2b2c590817f14fd250e71b863a925f24bc1488942950700440cc4a2f84f207b2516ca2d074e28ba1bfc55506fd29ce27d8ed9242117fe2d685fe898b41142624a6b989e3c5c6844a69887211142a14a67947a092a531c1b71961297614c8932828b051405f801694af0674664406b8df2189c396877500d51b6e39786da94a745241094a479ade089c6604a458c62482a352c07f183913ae62f8cfe82071464081446980ae13ac2a184690d4906360c68c52947b00c472f4a3b834633aa501cc2b19a606ec6d049ff96a2280c10f89fe9407280c6644a39803a20b602085c710592836607821f180d281e6958259189115fe2bf85810cb1280e5a8821b196527fe69282191a99223e68a89ff111e355a4ffd051043632f24fdd06113f627fc10d8229194d27fe65b8223193927ee83090630456343a4f5c1e11c31279e048911093a3169c87049cf939e330468c82191a85273e4e78d07044a327a4e7c21f043632ba4e4c25519c926e60158e14935b00ac0e481729223416c3004905a35a150a456c1bd198921ae0e58e1890bf00ac0b94857810e07da41fc7a911fd20e676c8ed2900f3de425447dd8ee62a2a3e5c58f1ce91ea615c89028f432454313890c8efb2454244890c8eb31e143c18a88820b04146f147538a7a1dac23a46f38f3a15ea378c52f0edd1b6e6a48629101222bc3a944cb8626132c0964103820604ba34fc7591dbe1a7a360c54f0e5a1de418386f90dd23d7c7a246b99a3e348438a8d1a8d6b154c4568bd88d5f44a4357816302ba23e2357c97902be23c2338c2830096119c2f8464f8cf643b2311c67b10bd17c604b80c68b63119c25445a580c61f7486f45158b3a06ec0b5415980663102029c05302b112c60e582888923087412887a31811123e1259061006d11be2e38e76889f30a46158743184910463c1840f8f0a2c421c1c38317fd10367d186cf0b5a16ac7894409801e01f21dfced918a10e0e1c18cf487731454707439d9b9e33f21c9c25b04be33e21c1c1bb192d0dfe24a84191f550bce2d091ff0c5d0b5613f91be85a709ec8df40e584ae0392166c259054d09d65b881b5177d05be0d4816e848b071c55942418c223e4a0c1c2eb050a43ba073c1c91da503962e48182806b094c86a4007800e2da401a8b0d000e2da401a802b01ce09148058b9d172e39540ef8719171900d60038b6901ce00d45c680e503c23952099c821110621e485085ea81cb2e5c0728b8716ae)) (q (ReplayFast.packedGroup 6 0xfbc67e8d75228217542778e8305e217f44948b8505622ec2293c4770b4230ac00e8be90fb21f6c3db885b1242161c2d685b71b4236b41f186910d5217ac38c806519fa17046ba803b1b5626ac2934921806630ac7e183c107a2144c032803b007a01046358cfd1d4e09bc77d8ce08b07334c2d08c2b003a3ffc5774581a15236ac47b82a70ff21fd443b8e1703fe16042c185ea91ef09441278c6b19fa072414448df842e21fa446c5b5047e11523d1c21707b118f635588028c2b32a461e8c6b19fa068c22f87d110d9173610b8e148a430f6c1d443778056012c84181e300f908e611c848922e10c7e10b863e8473263c245897e840b36646d386d708520812105c5b31f8508261f183dd1b42081650a8d8e840318f430b888e83fb31ac7538cfc83f730ac6698a03034216a42908cfc82970f440f481cf07f6368467e8d990d22034a060c5cd1ff6155c060814b041619e440c807f185608040fd81fd1aae08e447f8205048e223c0a08557156a082211cc1b3037a07046698d7513d63682102cda71aae093418f88ff145a1e8a0fec1fd0d8629420fec1fb1ff6155c40c807f1856369c0fe820504da33f2102c1a1035e334c1db8da083fb30ac47f81fd1a5e08846698e191c1636848e7862d14f107f647f824d0cf20994134826b19fa31ac6d58609219a38243ef84530fa636643648da10c56363c705900119a507ee1268ffb0aae206403f8c2b063e0ac41028d571a5e08e40fd81b3048e334a0fdc2170cf238d47248e17206e07ec0fe8c6b000a160c30681851b560a2467e42399a5e355c10b8ffb0aae206403f8c2b0cf20c7c6d38e3b1c2e1fd41bb82a6840317347fd814b0aae0304105881900fe30ac10082391aae185447f87a12226091c44747a197a22f543848b3084733fec2ab881900fe0b047fb91db075e15ec7f084e90d922adc6d089a7239e23ca100c5cd1ff6052c2ab80c10416206403f8c2b0402355c11c86158366069c0e08cd319fa36842ea85f58b5e180211cc0c10b9a052c1058ffb0aae206403f8c2b075e40d446f890d121610bc487420184860af47fd8557103201fc100823d18563fec66981b711ed0806118823d1b4e34bc15e82171ff6155c40c807f18560c7c6698be90fa2385c100808518d615ec81a888d01920d7c4d8420b841618fc6d382390592048c6ab42399ff62d52105c20b04723de42fa8d571ff601fc61586150366069c0e08cd319fa36842da8f1e8c2b17d47fd807f0aae05045e88bd51c6e3a8c30a8da1239e242a2facd57040a17d211cc20b040a093418f82431a5e085c7fd8da71c761fac7038f79042e01fc615823d19a62fa43018a0284173fec10582c31aae18fc0918b551b4d082e7fd85570282082c6ab82391ef201fc6158bd117aa38dc75186151b42473c0e0890a847308e41058d570beb3fec6d38f7900fe30ac3d083778382299c6d042958f420df414a82a0847308ec1058d571ff6369c7bc8239046a334a11cc07f185606cc3d0420b9ff60b1c7bc8b530f51052e2e68557018205045e88bd506ee052c15a8a290472283c490820b1662223c71b89de84170ad46ab8a29124228b46d38557041620647fd8f9d0c82082401985f51b42473c4b94a2d844e334c018820893bf16d432047a39b4e355c6978b310f4638ea474c08d18d5052e11c855717a22f540a58709812204da0a5c23913be052c3848b3101be223a384c8e90176249211cc5571032052c11c83af15561c224efc14b057e08e45ab43778b9a03041bb834b13bd279667e86091c110dde2e6837713ca28a651483a293cb03042e689df82963fec50788f1162a27921bbc0c10b9a052c2ab89df141e0ddc50780c10b9a277c0a58709875e3f843848d8e941f030411c85cc8533076c0ee829893bf0ae431f8a971b4d0dde5dc80c912ee31aa11cc14b1ef208e20a5c19b1ff6155c0a08ff714a20d9c27485110a2e0d7c0a88fe1069a44941b1808d005e3ecc054814b093a472c07a414b842e30ac6c7831f17a22f542548845017e118c6d58cff1a5e28b46ab823d0296334c2d3886d0fa21f6c70b885b06ee33f48bf81991b4216fc8e785ea8b9b23e4060835f018223e41a685cd00ea277c52145cd869a25e2024c5cd00920612145c16f19f903a6507899c8183030433c80e90276254c7fb8a510aae3fec7bb84e90a2212740a88deb011a00bc7d980a91856085c84e824d051609cc1428dab1aae33f422e81a71367392471a488d98560af436482bb047a223450189b29423085c05445b18cca1d4c3b74569842e0b2214cd1cf1b4103060748bd10276254c7fb8a510aae3fec27485110a2e05440ad8fe1005e02346c78fb316ba16c40548c2b018215a46d58217053224dc6978a1106e60b645168d57058e08f4121814b0336334c6d385a11a0633f48bf8da1239e2bea516c253127625441d3893894230d4c4e18aab21de0c1249bc61f1d310a6609d855702a200bc7fb84e902b6023452880a9042e145c2d88dab17a22d742b480bf018211447fd8fb3185614443ab835b06da1cdc74c8d2f0c1a0a646ab82c7047a090c0a5819b19a6369c5908be919fa1f440cc88590b7e195214cc39d12a224cc14c89368297085c163823d0486066c6698da717d219ec3e88da11c92385c8bf814a941f26342438dae9357066c0f381e503b2) (q (ReplayFast.packedGroup 6 0x355c6d384af094e11441bb8c6b00ee30246d086cf0fd6198c33487a701ce0a2a03bc67903c6440474486b1046a013c6d5830513c901c66ab803f17a22f546698071033606c40da819d1aea368467e804f21ea47cc1779205227501c66d38d5719a6089c01f80c106160f440688d990d2e04546c78c990dae24b46d38cd31aae089c18583d11b3204546c78c990dae15bc3be8077021a01c46d0869704960a0c63590a50b0633f46ea85d704fa066430e8ed706c2445a141cd57044e366408a8d8f1932368434b84b11b560a0c5ef8b37069a058c4bd44b1844e434a08ac429153d03461e882270b422f3c5e9847707f610146c78da1004a21b413186930fae1f6c27f8fc10f86216c43088650bd6214c2e185c5109e2e447a2811501a20382185cda71aae334c113830b1b320fc436b823887e316842ef8c991b1e21b421487db153e06343d6847f0a0e151c8fa8239131636ac3328a3713210c2e6d38d5719a6089c013856f095e129c22883f109621b3c635866906163aa47ce8d2f074a30041288d8f15262a3c1d38a90861715bc25784a71b4e009c6ab8cd308a20fc4367865f08c2198c33484b10cf22f445ea824b222e0c2c6c783bb0ab633fa185cc6b1b42369c6ab8cd3044e1684012886d0fa239240b78cfd1da6074c18543f18cf2089c64c86b11b1e36ac43686090fa221645888cfd009e483a01fc03f00620fc411e84df0b5b066c0b944df9856369c1db8da1047a00c48d480a91a5e02343058c6b09be38ac67e825b0c56144e43f8d8e89bf23fc0e2846f88de33f21f8c03f006230ac0608d5707e2066c0e08e5f1b410fc601883f1042e3aa45984427842e39c21f8cd571856369c2b783f11b421a4c26f8d990dae109c2058a710a263bec2c1c8e1131d137e6d38da10b2e355c34984df07a2152463590a5092233f46978091046a38046d590d11cfa0b322a4cda71b42165c6ab86930062023405482351a5e182c2778cfd13e236ac36790d10b82094c255887308a21e42277c24f0b8e17ac42d91e289bf355c6d384ef0963421425743f19aae30ac6d385af07e2366434b8427096231ac24891731a5d12c60468da71aae366434b8031015208d469789551b32355c36985f90962243467e847b049e243c3348900884f38741048d8f07fb10a44bf43f19aae00c4615856f0a62363c00f83fd07a20fc463589bd0f62385c604842687e315bc61583fd08020fc41e885311b1e007c01884df1b56149c67e81cb2389149e0208edb08b90ff61fe84ef98d600c425786790922109e6da8d2e87fb16bc01884af094e137c33c84511b5618240218cfd039605e2021c45d1fe62c4201fcc2b1b4e0304669801d0b4200fc6ab81b3044e2fa43ec87db0f6e216c02183d1137a31ac1fe8da10d2643440698dab19fa27c436b895487fb007411381b317d21f643db83d10b420ff46cc869700d2058c7ae43fd803a089c0d98be90fb21edc1e889bd18d602343e88e170ade2f3c5e984770a62363c54f82630a92109c27f8fc110c2219442984df1b560ff4697803504a602247f88e3a87fb177c00e822703662fa43ec87b707a226f463587d11c922f445ea845d19fa175402a827b1306030c75d85f70bf2043c48c86f72075010e6158da719a6030401f8d57044e06cc5f487d30fee1f6c42d87d90f6e168400e856f00860ff46d0869309de473c4de90d101a631ac6d589f119f913be6d38cd31aae089c0d98be90fa2385c01984ef1a5e092c6048fbb18d513be01983bb0ab602445e88bd5095e129c36784610cd233fc33a448d823a01a21fec0c119a6355c0d98da7044e2fa43ec87b70fa61fdc021856f07fa34bc25786790d6236ac12982a687fb355c11381b317d21f4c3fb87d11c92168400e80c10ade12bc33c86b11b56117467e82cd18d6260c0ea830ba2863d72021cd571b4e366434b8209061500fe6698c2b1b4e00fc1108d2f0086280c0d081b719fa35d41328c788087369c669803f044234bc0488217182e36ac2d08c2b0ade010c1e883fd1b3246a40178033191a363c2468da108ae07f2246d1a90066363c1e88091182e36ac36483f1095611442468c5d1d6e0b1423a834d22b91236304824d04d209946358cfd1c22433463f87de87fb0f441108d2f0122085c60b8dab003a11dc1fe8c6b007a01943dc88410c5a12321fec091182e3a9413486211fd2271a021cda70b4215bc0218d99235212bc0178033191a363c22b83fc87df1f4c80040438122305c0218d8f006646a2021c2091b56369c33f847708522bbc53c8b4710461b343dc91a9008600bc646403f99a61684615801d0ade0fbc6cc84ef17d200fc3e887d90fb614c401988590f6e216c6d091a91a5e149c1e881fd1b5632a44de8c6a8a4f182c6cc856f1efe12bc2538dad0cf21adc2288dab0a961d042e081fd0caa141c38688ba89df334c6158bd117aa066c50181a1036e1b2467e8d75095612bc2ea91ed09de0f2427d82f104da24a20fec67b219d010e0e881e719fa35d4020899e807f363c6cc856f1856168443687db10b60ff425783d104c63f0443084ff179e2f4c0fe8da121fe00fc01e804318d6213c65485c31b5619ec2f541fda1fe00f402081fc87fb19e436486b71b4236ac1f090ce87df334c6158bd117aa11dc2c18d8f0066149c0cd8a03034206dc50a85ad07fa) (ReplayFast.packedGroup 6 0x363c2cf8c2b007e10947388da1038204ce8e78605207a07f2045cda71aae022c6cc869700e224b436b8e710181022e6d380c11856355c01f84250886363c2cf80711ce2368434981c1239e04cc30240898b3e1f443ec8e491c2e20840c090f31c760eb416f82dd0112022c2a7872f0a5107fe0e58a3c818330ac01f80c11aae334c0d9801d084a111c2258d991b1e169c1ee8a9f0752085c44788230f7226f40328c6b00822c2c67e40c1807e10946ab8da719a616841138c2b003a06cc60887db0f5a47e46d587d30fee03046cc86970c5e0a9c305824d1a5e029c81240c1807e10946ab8da719a616841138c2b003a06cc60887db0f5a47e46d587d11c2e01c40608c6b181234bc086c281204903066698d57044e2e244f88d2f19fa093c5464071814e00fe060803f03fe090c03880270152024c046810d04161ab485b420b9b3231ac6d5847108a6253a086c1ff00e2009c08641ff81be07fa102cd571a5e223c86341ff80e207fc6cc8027040a3aa4054888f011a024c57e892508f612244938f9b1259081603881ff1b32334c6ab8027042e08ec04f8d2f040a368434d81b50b3a0a0c13183d10416363c73085b318820bbc1458cfc85df06d4127816a8517013c6f0915902a105ae2ce85c701a621cc43a8e490fa60614000816a8417355c012820b049e0e747ae8cfd05d6450a131c59d036a1a6c11c83b51b1e00941ed8263153e11ec4c08f5d05f619944c442839b4216746ab81b51b3236ac36a823907a2434443988751c2e1f4c01a800302d5081611d8d2f042e32646c782051b561a9c141819b1e450a0e11c83d11932363c54f877d0912075c105824f19f908160138bd117aa1a34129820507ea101c105819b036206746ba8cfd23e6049427d420ba0a608263e990da840b009c100819b033a01f40278cfc8403414c3e88e491c2e13c47598cfd18d6075c89e41ff99a6355c013856f03fe3aa469782051b561aac31f41ff8ade08046d081b508ee189410b823b1a5e08146d586ab100612bc63583d107f609440428d8f20a6098c54f87d10a8e3f0470b886303fe20c43078430840b08046d0859d036a08141e883fb21a2363c43a87d320a5081612982011b421a1c0da84a7076a11446c78dd11b06414a100c6bb15ed01c606f80708297114c704410d84861b0c56480a880e3334c0a58da10b3a280c0868d99185601c41218bd117aa080420580330b6631047d386130c8108061f1856f047236bc3568dab0b8217ac43c87b700d2242c15f816312e5052e66d8070821b01c436190b680e3037c0384077803e166c4de880f21a101c66158bd117aa01c403b810d081600cc73085b31836156c1e583c9079a378471b85930c82027c74989b70dbe41c2086cda11aae30ac6cc8cd3003a1a6c0d9859d07c620b467e8239121625fc36a81f708f626043349113127234bc175839c80ef355c66985a900ee04342d4814b212a36640a585a917a22f546d5868d0b063fa4296853f1c71052e1e881b3003a19e435385f91b5623fc11d8d2f04a642a41538005218901de2d48d571b32334c11c8a1504121a9c6c78dab00ee043610b8e03111d01de2d381b3216243fc49187d1000a08ec70b80351a5d01c66158d5719a606cc00e856f00e236842ce807707a205b42ce81b3003a1f643ed87b710b626f48688c6b0c7a36aa03bccd30b3a30ac6ab81b3003a12bc3558dab0416363c8e790d110e621d443c8e490fa61edc43689bd042e223c6358b0b08ba33f2038ccd31aae16a435d8071042e0802038c5311b1e169c2b786bb095e0f4423b81b3003a18948588263153e1f443ec85471f82392470b87b710c626f44188c6b086218f420a8dab006a11746978cfd04f6444a01fc0c1007e01c45938027235234bc6d3856f17a22f546698221021a01dc6cc814b1b421a440dc81a31aea33f461e900d009e1b340938de10e46027c54e414b8ade334c03b8d990336009c8d48d2f044216843058bd11932363c012842902960f4420383a91042220c8fa862f1b56120c556898b024a3d946388dad168227a20a5cc991b1e10a401391a91a5e182c11c913d0cf21acc635862f1bee36aa03bc19b004e2f445ea80771b4206e40d18d7519fa0494806804f025601f45c283f305e213ea086cda7004e46a469782210b4215bc0868d99040a3684348828307a2052c3be86cd187a33f414580d2829704346cc8027235234bc11083d1022a363c2d0814b051721d43e98168850736846cc8da7004e46a4697860b15fa08e415d86cd227a30f42378c6a840b32646c7811507a20fc2086c027235234bc11085a10c1601dc6d0810d07a20fec6c7861510da36ac090c7db10b607f2086c0771b42009c8d48d2f095e1adc6d585c1021a44f403e8c6b009e39dc67e410d804e46a469781cf057633f40548e7711d101de3648af680e300fc01380c11aae01c403b819b161a36840d481bf19fa35d40278aa31b5a01e4898812714e23234090895080470ea40118c8c81a3049403e83f30806225203bcda71aae15bc03b8d990d2e009c6da8d2f1662182c06883d1021a368436b859709de1df40e48cfc821b36646d38c9903c6363c214890c81a315bc03b8d9904721b5c10281e3121901de6ab80271b4e36d46978b3100ee0f4420285491b4231ac34980850b0101de0138db51a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x244045407184d201c2086cda7008e334c1108d2f0122168461582171b56008c01f842517a22f54132810d1b42280c0458133985604cc6c7410d808e085c6d382211a5e02440118265042216342c48dab007e2f445ea8ea703a231ac2fe86c91b3220f46c7808b889204da023cdab1b4e1824011803f084a011c6d085c10cf6193c43e88811c2e2164706808b021a30ac0a582011a5e0c14759865918d61144025827319c108060ed8aa5045e16e42dd8dad1b1e1ff47e28c8c829700ac0ed8bd117aa384c0278d2f1d6631ac557826f192201f487281070a363b62086c08b1b5600fc212864f1102383443b887d1c92008c5e88bd50c0a363c0868cfd035e1aa443490cd1b3209341828c6b086e10fc1178cff237d043601181c5047a382a045cdab007e109432788811c0e21f470b8e490046334c28a8c2b011634bc7598c6b019633f40d184f0819709bc0e7804b19c2124c89e408b807e109432788811c0e334c28a8c2b10ee21f4724867b011633f40d180d31822433443683d1004231ac6c78091191a012c77e8fb48117334c28a8c2b0046073c1328ed5011308c48074047808e0edc01140479b4e36ac011803f008e30ac0f48cd30b42182421280891a5e022c6358eb30fde1eb48fa862f1b3219e44f6408b8b42012c89e8e8907a20ffc6cc8d8f23ea009440f83a88113334c2d08609084a2f445ea82310122157409b824d04d209946358cfd0b9202246cc867f23ea114c3c8887c811307a436489ec808f334c2d08dab0046011c697808919fa0c1402081a10b92032c0c24089803a16847538c6b0faa3aca023c5a1004600fc2128bd117aa08c40238cfd034242c43e887db1c921eb486f90cd23ea09346358d9900e331748df844519fd011e011823103a2099447f9103036e052a011c0711b3204346d080470112008c045803f1aae1a6c212844b048e363c0cd81c90b360f6c67e82e10b8e34bc2f588f7031b21cc43a8e49103a061400083a8821b098c023c08900e236640118d57007e334c0238da10d36043410b888f1dba2e24225911319fa31ac6c7824d07b61c7a086ccd31aae011c6d081b500e23664011803f084a0432023ccd3004602240238217144d011e01f808b004602246ab804719fa067435385cf084a112c6c78a9f07a21caa023c5cf03ae011a044c023011600fc044821713722f445ea888f089a10f467f8e84811301c46cc8d571b561a34011808b007e02241318da1031a34bc306844b048e363c0cd81c907b6166c2778cfc831b0224011808b005608da044c0711b32008c6ab803f084a334c0448da1036a04362258ced1b1d022666980711b32355c6d5868d011231ac08685d119f904360388d991aae334c0448c6b1b561a3404585d521ea075c769810d040a06c40a5c2eb1ae90436011835d1d0902266ab8dab0046022c01f8425011233f40ce844b021a363c6978a9f07a20802086c27f22250226011808b007e2f445ea81d721ea17542d48027011a44f408583f5080e17f427d86310e0631ca038c20b004501260eb89828047008c6cc8da7051636842cb8d570d260124045803f084a02240a58cfd0352171c086828300e231ac71e8d2e8297369c6ab81c90512175c6358ed304fa34bc598818c81130a2c0118d991aae369c6d086930092022c01f8dab0c12022410b8b31135a33f40d48257029631ac2ae827f0f4102266d3802305161b5c6ab8da10d260222011c28b0092022c01f8da71b42109422284430872008c143810d842e043459842878b2e355c3498425050e33f40d485c700e234bc170c23502190a1e0e485d7008f0a1c76940239b1e369c6d08d570d2600ac5e78bd31b561b3c304802319fa011c10b8b310f420b840ef817285c302446d58d5719fa095c6d081a917a22f546ba827f18d6382467f922108a2084c7358e79165641d2023c2570352170430485970d26188c32783df07a621f472488590b0a03940c286570dfa1cc40238fef0eb5008e0158da71aae013c0e4807d00f20f4401182df842e05ca011c5970c46193c0df88811aea3834093802285170124131cb0d01150606025807c80e3182c127901b23c50126669807100921b5c6d38d571b321a5c113808880e3369c6ab80491b321a5c01f8cd3044e1684212818119fa06741318dab050631ac0388d2f0c16093c317887d1102385c70390f300063042038c07117110a0e34b825521460a9c72b90a084c7067411385a123ea095c43e88811c92381c8648001182106066d38d570092366434b8cd3044e1684045803f084a17540eb8ed303020a2413e8c6b1a5e06363058dff181106066d38d570092366434b8cd3044e1b4c044c03f014e24b2024cda71aae334c113808b007e10942218d8f009236840da818d09761ba459a404999a600946d38d57044e16845e78bd30bbe030467e819d18222a7c0c687d10fb614047248e170f5a47e46d581811a5e092c12788ff21e601240f58005011235d20c0c47700be2f3c5e980910ce231ac12a8045233a01240c085cb07d2209442782e118de359a060c04f03ae3a22045c08b01be0302105c447007d022e6d380c11856355c04582171662098c6cc820b204a3b741268cfd1ce2368443490bd0d51082e6d5887f0415098e615803f084a110c6c7820b1b56409476e824d19fa19247388da08417) (ReplayFast.packedGroup 6 0x91c658830b189d091e182827d198e333c61f8cc1003e091a13ec03705e20bba11fc09100aa08fa131c299192d08fe169827b1ce60d7c0614071807e008c10b8071047e098c01185d504fa35443a18ecf1aa909f61828914847f123c4c1827d19ce1a5467b4071842e00fc038823f04c7339c67b8cf90d020b2211fc53103aa08fc6588ccd199e1a04131423f8baa14c40118237189e0a2c2d5803d0a62352c84590fe846f0c1400e823f0b4e08dc0a5c14b18b501c601f8023091e02440388cb1199a333c64b868103aa09ec02a8ebb1982030c1c4835312f501c610b803f004600740388ce719ee33e434085a1067f0e347ae40718046123c048827b00aa3aec061918b06a601c2182c6950d16368a038cdfd004500fe011848f00e200dc1828cb1199a333c64b803f18b230fc12c82790c5a295201fc531198e007c6678cb10cf2123c01f81d5187e3304123c03d048d0c160118071006e19e42478299067e3164177839d1aa209e41828c791a850e760118037091e316417782f106ef09e463c433f804600dc33c848f03aa00fc17782f1061735446a18305807a007408e806307de1eca178c03d003a00dc1138d6f1b46091e1c48259048e0aaa177cc4f044e319214ccce7044e33da01fcea9012209ec73989c7007e4572038c6790046085c038827d05320b22170cc61189e319c63285a723f10b266738c9719ee33e46218be91ca20b3214cc023091e09e414c42ad90da362214cc023091e440c048918b17c6008a145cd51050f1d0c6aa428398ca1d0c634427d842e123c4c1827c80e3085c33c802300e209f66738277992e33dc138cbe904d71f4c3fb820b871a0ab2038c2170cf214c401181d500e2082c131ccb1198e333c6608c3f003e0b3401e82478ff21ed4865420b842e19e4105823f803a36246b48d4b0b42052a105c21710da1f643db85a7003a19e4105803d00c608dc08e8d42846f21b43e987f70b4e00741668f5d071235c2105c01d042e316c627814b87123d72099c4a723c22c22038c023091e011e048827b00aa3aec67080c3007f462c24e83531611008e011804700e204cc446823f0b6a30ac7108da1007e066c0d7817719fa002c4fe403f804601c4099803f111a30ac212844b076e091c6c78da1038a076414c801f0c0a33f46ba881b104601042e3877e8267011c0118071007e334c099819b029630ac61e8cfd03463c8c6d041fb804e04920a5ccd30c221ab402f81a1140607ec67e85cf1d4e375c801413380e2011c011803f026630ac11b8d2f187a33f46698243041631ac5138da10b8e052c8db87cc8417090c30886ad04ee2cdc3e7835b1bba18ea099ccd300e200fc1058cfd02663664020801d084a112c6c785a707ba41a211bc071008e008c13591128417334c00e804700e2008c01f82710bae194420c8133215e06540e88da1029620843ec91e68267082c038c047004600fc6d380711b4204cc6698031047a16b40998cd3047a08dc1ec8c2a846f04cc669823d084a08dc67e826304fa3662131c0cb1a5e10942218d8f0c92096c1318c6a84fb1aa443a881d0c0a144a131c2770d6e2b2c422835b058908de02f82710bae07140ca8e0b0076363c8e78605003e427a099c0cb1a5e182c2128221026630ac61e8cfd034630f467e85c7019634bc110860b0b2e39dc6358277009633842338d990d2218bc74788808267165c21285150fb21f6c41087ad0c0a18bc6c7869108863662038c047004601c467e85cf0d66369c1db8cd3019634bc3058221046e066c55681a1185609f46358eaf0fd604cc1318d8e82670094099427d8d663a5a11bc3b719a6032c69782210b42173c359823718d6117c3e88be910da30ac6c781e904c70ffc2ff4237876e334c359827704fa35d411b8c2b03d2098a11bc01d21621f643db823684fb079c131c83f058d08de02090ca819709ac30e808880e3011c01186b3007e09c40e880a70585011e011803f1b56011c038888d1856032c6d0823719fa06bc2e08c2b084a111c2258d991b1e473c342859b0237046c30242378046011c0388205838a091a065c023008e2a6c038c0471b5600fc66980711b42032c67e84470896052c6cc8d8f10421a141ed887901a5052e2ce8425088e112c6cc8d8f004a1482065cdab00e236842e08cd30b3a011c011803f084a052c6978447089636646c78685004a0f6c1d4881b1042216443c8ab30bd631ac0658a0282970814023407199a601c40238dab004600fc21286bd0b523ae467e814b060a111c2258d991b1e08dc615833f03d21bd410082c3244a09cc6358453121d08de2d38025034201041ee91b9219108160118265222508061cb82c88297008c02386bd00e2185c78a41339c0e3ca2038c0470486008a023c023007e369c023821700e204cc6978221233104ce2ae821701222f445ea8267026d022e01290e080e3011c10b8dab1b4e008c01f8425185601c40458d2f00620edc6d085970cf6052c2d6813282970edc6d08e0b088607146cc8cfd021b0f8c42a408b9856369c3048023007e10947098cfd021a36842cb867b035e04cc5e88bd501150436710802280e330ac669810d00e233f2045c4430116366454a8c6a80e336ac0d08da7008e0884697801d0b42085c03890e118d501c6011803f17aa2f44045826918ba01c4589408b84d2)) (q (ReplayFast.packedGroup 6 0xdc5bc80910aba04dc11f8c97152a09fc61f423f860a1b4c247823f05e10b86038802300321b4c18280a7006e089c6c98bc5091e2de4048855d026e09de13f820b85de42ac87d407180e2008c00c84451aa610946588d510c1219f4138820b189e168400e827721c2339a13bc023003211140388276852b09e467f8eb684ef10946588d511aa6182433e8271042e2e945d382768417085c5d28ba7091e024410542718b4242b45f4407180460c1400c844500e200dc1e4827105c2333461f860904b20a5464b85c908ba0e763f28e4910ba1fd432b877905550a56222802316e20a5401b42e1804600dc11382ef04b20b8467b83ad08b90b862228023006e089c5e2829596f209de247809104f204da138c03716f2123c048827116e2082a138c03716f2123c0488227178a082e13f813680e3008c00c8425088610e42228071042e0c141384071842e0c14247809104162dcc5b88ccd198e18242cf862f10fa1eb472487fb08ba0b3464b8071187d082e10b8305091e024400e8d010fa21f6c3e98e490f5a1fdc22e82cd05c200fc5e28bc919ee01c6185827b19fe055c5a8403f8b4247e200cc023007e01c424780191962354c6a885a1003a353c754802f006631dc6a583e103fa21d43e9881d23d60eac5758d54803300dc367848f01220c141e4820b199a332c2cb8019187e096403b8cc700660e3459c82ab0ff2444443b858903fa0f441de4019999a332c2cb8ea9003200bc0198c75198e0f84868887310ea392440e845d0b320eac1318cd1097639e4859420b806e123c113820b1b3501de1f08076841716741138ea9005e00cc6448d8907c2115c8684071807e008c10b8295060a09dc0388da31b2a367466785a117d20f8c00e87d90fb61f4c7ae882d0f6e216c3fb838919f201942f582a71ae200ec2df824d05d60662038c023060a085c0388ccd199633242cb83e321a2216c3fd820a80e3008c182821700e2364c6cd833f87c6167428a904921a10c2e13d89ba84ef008c01f8217052a0c14367805f04ee05f40f88914852b32c46a88d531a9e16845f487430fb6355442d81fd07a20f8431c8d4a84ef085c01f8023060a09dc1858da31b3a333c2cb829486170c141858ccd18ca366c1668e510a290c2e18286090616332c61f85c104b20b343fa88590ee6195a185c3050b422fa43ed87d310b61fdc1668c63050607f41e883e10c72318213bc023060a085c13b82719b4609c46674295803a0cfa13bc023060a085c01f827700e2366c2ce85150fb6216c868871507a20f846d286391b1109de011803f0d9e123c0488c9704f601542f880c308c62dcc182848f02760e344bd834d126e2454123cdcb155501c6038802282970a540c8835314ed00fe011848f012200fc369814b048e00dc5bc82771a9a35445d28d530cfe182454a8c4f04fe04dc2ab8571154d09de011803f0296091c01b8041060a0f2422e87e30f6e0e7411386090616332454a845104ee30fa1cecd93199a007403282c987a20f7450a8d8884ef008c1ce848e848f010410b82471a9a32c46a8801d17d21f6441087b715de352c50a83d100c9091e0208305046e368c6ca8ccf003a2fa43ec88210f6e2bbc0328d8b07a2285211bc45d04ae26ca0a5c023007e1b4c247814b1a9a32c46a88d5319ce091c10b823f189e08dc41e8d4a848f00746a6809117d21f643a188210f6e355457785ab1a9600cc50a83c107a2226c12389bd189d091e13d8ebb231641320a5c023007e123c0a5803704c608fc18286d3091e08dc1da8246846f00cc754414b80460c1401f86d3042e09dc16482371b46333c1da814a846f085c011803f060a1b4c11b83b583aa245211bc023060a00fc369848f05e208dc0a58a151b2631946ea90fa85e330fc14cc25904f225020a5c305003a08dc2d08be9142a1f641e887b7137a052a13bc023007e1b4c2478217060a09dc021c09104f6015475d80c323160d4c528878c807f008c01f8043196235446a9801d0b420bc414c90e1189d0a665d28ba7091e024413f8ea91d6e04dc8ae83670aae0d345844095819e0382021c095007e14c40118299060a010c1da43c99b46089c6674043860a14c414c8915091e024433c804308a20e7613f89c6812b00fc0208023091e0244178803716f20e746588d51174a354c00e867d0c12025462790cd04c238443f184510f6e317c031811718ee05240a78cff120902561ce8d511aa6182433e8ba5006e2de424780911d52025413f8eb7026e45741a683670aae1e3204acea9005e002c6a985f9012a114424e83c9049a3adc8ae834d06ce2c221e4c5c91c0a437a1cec305073a0ed60be83b518ca2f946d183ad21990ed601b8227199e117412b83ad9c921fd41c682aa873b123c0488ea9001600bc0218451012a17e42008ff70955010e01b848f0616368c021860704fe0842185c227199e18240214095894e025478542f18a62085c14c8cb11aa2354c00e8d010b4218243ed88710db23a6c1454299842e0bc434a821705320bc66d18ccd08ba00747508d008533085c0388ccf0c12172422e82570fca392442e87f504fb195c3bc82a480e3085c138403f804600fc038803704fa0a646a88d530cfa18b4540429980460c1413e802300e200dc131803f15020e743168ccc84fb008c038803704c614c424781d5047e) (ReplayFast.packedGroup 6 0x368c6ca8c67122a263c2148d8b193236748528cf903a61c6c6b8400180460064038804304e20c14135800119ee31942e490a2800310543048299007e32641f8827d1822000415387f90fea1e9c42c90c90cb2114c621403f8c1200fc0728cf1152a318214cc41519e6172413e886d1822361c0108c99073909ae13886d3060a123c135829918c909ae2d0826b02d10bbe77e807884e31b4c182848f01220eac02582ef1b4636541e68cf907a6362c64c8d9d074a0f440b5824d1636031c7f4827109ad0e9601383a487a710a44c743cd922a074c6b880cf8746033a177c48f0da60c1417782f185e2095c6798a510ae226721cecd91190e133438a8d9685e309fc4a040e590da10a40728cf285df1b4c24780910616009c13d804b002e378485d80371d1627540a783cc82df074c1d140cf871225ea021c07100460c1400c8c21184a309c0218be704b2114c15387f90fea381c3dd8c110002000c05840438032008c18280711842309461380cf17fe00dc369848f0086308c08a8c1f01220c2c02a80a3002e24540fb827b00aa3a2c17589d503324564263411587b60452021c6d30085033e2d085c904ae09f40b44071804601c4178802300e20c1400c848f0122033c10b8b7902de2dc46668bf5076a0bbc1ce80c10d9e332c1f4871b19810e7661f824d0c12325c2e4839d21990bbe247809116f2085c5b880e082df2de410b8443091e02441138bc51b1200942d383b502de09e412ac2ef21c2098a0b7c48f01222de410b8227178a038613f83b481a7169c01283a9207a034a067c02305c201c201fc03f10fa22047248e0710da30446788001019b095c864407180460c1400c848f00e2368c66783c9184e168401380cd18ce033c3678d9d01c233e40b785c70fbe1f4c20040e1809e14946c5886d0fb61f4c42d87f701c209340a583d10bd616fc38d819905d635c2070c2a5071209e46b881d314b5033e29880c11b1633e4436825504110336011801900e2309c2478027079200dc5e58ccf1b460c140668cf9019e0f2c1e8840507f636746c583df01a5033e00c8071184e012c011848f0122009c1e48ccf0d9e14c42028d8b1f66009443681130fae1f0c00b8efd019e038464540cd808e0332038c0230032123c03883bd806e3aa40138bf5044e3092038c023060a006410b8071199a2fd430483bd187e0f4c3678ccb0e3633041f48c970f0e2aea1e9c2590182101464b8e09157611441c484a719823fec0f5807e877b01c4666801917ea2dc45b98023060a123c1e980cd077a325a1e9c01900e22fd40258ccd0c12008c0518217060a123c3678047080a3a2464b8fb303d6172412b8ffb1982129c1c48451054a196442e87fa80e3085c01183050032123c03883d30d9e0f641f8842b18ca428c67b442b882a0fc413e8400882b095c12c8c42880321b4200841507f63f841d784ae882b31848518cf088032ffc61190a517cd0fc62e085c919e90f66247821707a60f646128d9b0e3635bc1f4c1d312290f6604882790b42085c1ec886d182200844a0825917ce318461d804f07f645647f043d98c121f443ed885910b60f6412c8c630b8243441e887730952114432a43d98fa61fdc52d827d054a17041c48c2303a635b21e9c53107a60f641f48c651b120fbe8668ea110d90fa612b85c90a6209f443690a318c10f666788c4310da09643e987f7071a0a921e9c5310182307c5f3886d04b21f4c3fb82a5071208fe13c8c79182901c601183050032123c1d580711792309411f83d319ee0ef612b827f0096024458d80c708c60ef44e185570f150f4e0258bc9042e123c048827b061603040638d9b08c616741de8557029e12bc64483d107f6008486890491a0108fe00c8c250096085c0118305091e1b3c02385311d1233dc6c481eb04ae21b46b787d307122eb2038c023091e006411f827f091e0c141d580cd0b42028c10b80710ab6155c0a784af07a20f641e9825714b62aac3c543d399ea0f4c86883dfa09221b21ecc531080a32145ff8d0101cb172412b827c80e3123c18283ab019a028c048807101ca0f4c12b8a5b03e22c6c85d804b018e118c1de43d399e22ffc1fd83a5874a3eca072c609091e0eac10b809110da1f443ed87d31c9221643d687f7007e10ac3a180e517062ffc58d813b079b09c45a840718c12028c10b853100e221b43e887db0fa6392442c87ad0fee00fc215874301ca2ffc20283cb8096052e22c807a819b0244066827b061601540638463077a14bc2ad855702962aac3c6918b0ede17640cc43bd827633fc5a843ab9cf62d62138c367069a37f211fc023060a006424786cf008e09c413f823e84fb18243e887d310b21fdc13e42718a62182410b85450ab6053c6428d010fa21f4c72488590fee1d0c07286ef19f508fe29880a3042e123c048807110da08fc3ed87ad007d01c60388c1e847f182410b886d08561f443e98e4910b21fdc3a1823f01cb172412b80e5054a3bfc32b423f8146123c0488bff00e32c6c202804b02763ecc77e8150808f011c36740198046006403886d3047e10946588d511aa6353433f860904e2085c5d28ba7091e02441d583ad076b157409b43ad84fe123a1d5cd511aa6353433f820a847f0064011823f05e30f24170c0a7006d08fe03882e1199233343048b710046123c00c8305014e))) (q (q (ReplayFast.packedGroup 6 0x5aa131c6cf03be0c1420783af22ee1bbc6cf871b1ae507f601f8b0d000104566b88d6f19d6316c6b586091529011e3c28b3e807f011c0008023007e04540fe8c2303522ffa0fec1c1034e33d208ac0230002011c0fe803f806236d41828115051a036401f8a5b1cbe1b3a01fc0311b6a045406c828d060a00fc367894082d71e14566403f806236d408a80d9051a0c140f080e5071200fc0188db50da614c42fc8305022a0784072838901b20a34131849d14522b040b58abf157a027c2178b2b1585098e1d191fc84ab1e143b98ace822b00c46da8305011a02a410b826b0d9e095408a891484ab0c143c38254822b0454514826b0d9e0c14207411580620234054826b0d9e098c10b8db5060a04541388f79075e387413a42718d9e1e34182827101de29c413a411580620234054817104d61b3c13182171b6a04545388c41098613247fb878d04e20ee413bcfed0e021dba08ac6cf060a04543aa82758dde45dc6cf8cfb1b4a363469685970c160f8427741158f1a1d5c1388c010dde45dc08a4271862e0db4357426b84c600c41934263811a0e8c0b542559816309c5ff824f054a1fe43fa87a70493385c278423f8f0a1dcc8338b4d113a36320b5c0310152085c4a48305071230546b8823719d5045667d8da9164234b2023c047000200c46da8023060a05ac06c81150d9e1e1c4bd894106b20f1208ac00100620454023420b8f0a25e20fec031022905ae0188833022a052e0a58c23037a35b20a5c1c1037e305208ac19b1cbd011e0008023060a011c08a86cf1229045651e80478396071c02340e598b635bc2488d1881b3281c129825118cd01c66938d9b0922318a023c6cf060a0e8c021c38d12f50006011848f0002066c0218cb100e2011c06c8ce71f0e353c0728d4d0da635446a9867d174a2e9c04880a7076a09dc01b40e5974a2e9c05381fc808f010c0728d4d004601c402382171aa2354c33e86091962000406c8ce71f0e353c64c8d4b004a10a417940d9804601c4013848f0122010c5d28ba7196200040cd804f022a01e403e80171bc2353c28d8efd01b204040dc8b8505d2350a072c071008632c4000819b01ca339c7c3819f1a9e350c744804b029503960218071174a2e9c6588001033604540688d4f0372350a038c043181e008c021848f196200040d08ce70376353c0db83771a85010e000819b00460c14021821716f201c4072816b04c63e1c0ce81a5199633045b8848f0eba07f43698b01081d07f6048855d0872101467f8a5282d7008c000804300e203940cd848f009e009c048807902433bf47ec40e580be085c1de848e81c3089c6cd4043804600dc0538023060a00040cd807101c233340218c971f0e06946658cc11932331c090814b01c9048664c8cc7199a012c74480e58da60f4c6644043804601c40708ccf199a18245b88b73060a00040cd848f022a332c2e081bf198203446648043187e0964229865910b21fd41c682a88087024413d824906163b5402140e180460c14000819b091e06d40d8819d01c2048467a8ceb19ee326467880e502973a24202805100fe3fec09384a7232a11d2090c023091e000418280e1036206d4013819b009e04543678d9d18c609d45e08d6d01a23644229807d1baa2652068c04f004e034208ac0230002066c24785d504f23b4a070c19d036206d40cd913d01c233d467b8c99080a33c4072c6d307a633ca070c04904920bac6b640cf819e2fd40e08cca819f06d40d98c2280e3000400c8023033601c40678ccd17ea070466585d50e863b3c66840cf8046000400c848f036a06cc0d8823f184501c601180010032123c367807117ea06f41bb8cc080e3008c36780010032123c0d981b1047d010e1af8214803326fc0d9819d17fd0006011848f012200640008ba71aa22e946a98c0f0c1219f40218217008e01c46a680cf189e2a5413182790769033e10b8047174a2e9c067848e80e3085c0238d511aa632c42d08ba5174e123c0488443087211141da8d4b004a0eb414a8254808f009c754848e808700040118019181e00dc02186d31a9a029c6a88d530cfa18246588047189e2a5467380711a9e32640eb8d4b08522a02038cd511aa6168408a8d4b00e221d438a81fd1aaa0f4431c40719aa21f4c608828b0042133463b40478cfa16841e98d4b19320e946a783d103fa1d0c43a8d550fa61334608802118ed010e01180190002303c0138d511aa619f43048cb1008e010c62780710d9e353c070804f19ce0984704816b08a20f4425440e18b4214940a58d4b07a2048443640718a6203046a583ef19cd011e2d08425088618bc5768d4a808700640008c0f0096008c0138d511aa632c42d085251a9621b43ed885b0516010c1e583d1080a07f46a74043800200646078023004e123c6588d510b42354c30486cf008e10142d58ce71f6621c48a587e08003008c247830500e21b4c0008043079203945b88cc901c242ac87d8c3e81cb010c1e48023091e01c43698001060a089c5e28d93041603865bc8217019f0244070404380460b84000c0230032123c0008217077900fe1d18ac6800301c43698023060a00642478001199a2fd40138ccf0c12332401f8c3f08a62a544c78995192e10a46ea804f0a46331a01fc2f1122a074c0678cc08003008c03886d3060a006402182710002) (ReplayFast.packedGroup 6 0x28a40b940e78356039c1ac804281cf010c0539025091e103c07385af0746078471f41ab814e029401b9065053e06ac514820b14a205dc24a85870cd90a7e6e986731bba125444d837e849f34941278cf2819f033c0268001053e008a179c217041d0a7e14f82f3048a039c2078557006215ac18a8f791fee09d452884e109ca13a43b5835515ae12a423384610a8601746f04315848a0c72179c48f0c3a0c541c48271091e0bcc0734389869e0d645424315853e103c34a869d01ce33346c989ed184a06cc3ac429f862a28a414f831d81ce09c218ac29f01ce103a14fc5cf053e16bc0f085fb1ef20c2e1d180478f06011a14fc48f053e010c179c28105c3155c247861d0b9e2eac542876d14a23d542708f88853f0d6413bc48f0c3a0d3c542417981223c8410940cf809a000401180cf02f2082c12280e71bf60ee482642458b5e38fa105c281091d05e60bc8037209a28a40d5cdfb053e0b620bcc0cf0502092c0b89065145237ec07385cf027f3de42fd40cf8ce637743e580cf006205e483286ed0aae2ee451486b51bf61a546858da4819f123c76b85cf20ca039c6fd8a2904ea033c3ee40e78d2a1a646cd40d78ada035a072c7ff1bd501360008023009a039c3328667014e00dc81289fb041645b409f86d70356072c1ad80c901c904fe10580a7006e199c81289fb07120e8c052856b0aba1dac4668149027e0b82105c2e50085039e026802301ce45b4832413f89aa0022073c2e51611013613b800101ce013489986650cce0e8c1ad824501920e9449840718cce0d54038834f0ab619d400a86ef059e1b8a072c3a505490136011800104ee039c02680430aae29f418586d71ff6155c53e807f061619e40119133075e0c542ab86650cce0c72038c6650cc2199c2b58f0f0e6a12dc275813e809b19943338031226601c40e491d9074a47f42ab8ffb10320ebc03d804d0dde0bca038d13304161b5c0cd86650cce19e418280710e3603940e383a523fa155c40c83af12a224f449d842f12710c1633286610cce15ac2358f3b2396271c4f8813b06ce05c40fa87351b96474c37786e284171ac4528838d0415039e1ce830504ee000401180e7075a0ee67fd911907450eb68328022875738342d140e7947a1b5c1d69133075609d412a83a50bae039a1d5c03120ca159c2ab8ff7093a138427284e90746091402e8de102a218641d589f2875b119c79d8353074600c4670804b00ae2b441a984a7238a146c18c43a5874a31241278c428757161c33b439d80460e7418243a584a227221ceca2920c90e2e5f3825118150e265e2821d000d0c7679d91cb0276455218ac31d0296039438d80708617173c2fa430580460e3416c42f39bd60e340fe42d98ee625f213bc0010046123c30e809104ee0b648328667204a0d3c88b42d98c3a159c2ab8ff709c2476c30d8281222233fc88b42778086155c40c8ffb04ee01fc0c380cf0f0e298213bc0430aae123c048861d04ee199c3329025222e186c39c814114de3d5213bc04305b6010c13b855710323fec24781870dae127417981f1004e01ec7ce8013042e0c2c24e82f30122186c0c3819b1ff6155c2b38679062e0b64182854302820ebc33a824d071a45446cf8cfb0b8e1f9a185cbbf0e2a2f32182c5571ff615041d7915485e718742eb8a8884ef155c40c8ffb2326061e3588a5080871e1c105403f8056443a000c043007e008c00081871a9e09dc15042f18e2a355416dcff70a221bba150c7151c82355213bcd4f1aa20a845148d530cfa09dc6fd42a1a09a09de38a8d550b7209dc37640478f0e011a0c3c0430542061c7bc8602830f00fc00081cb19ce078c60782a11452066c2ab80431aa2354c30480230cfa061c3ab8dfa830f01045d28ba7030e2c841268d09046a1c22150c03f008600040118d53147a07841d18d431aa219f41c580468087010c00086cf147a02de0f083a280871b3c369803f1aa2354c30480230cfa000402184a3092e02dc0d5c0a71c3102de2ae85af1aa62e940cd81e30396303c6738b0900821d5c2f7818716421dbc12682611a12139c27c84f51e56313c31080c902763762021c0010d9e00fc011804303c202dc7fd831c816f16bc0f089f300462c2405b85af03c217b439a8a87062902de7ba80b680871b3c2d786d31aa2350c02184a51ff60b6c300807f0baa303c67381ab05410b6e3678d510336078c0e58c0f0543354c673867d006236d468487731641010e6a180430d9e16bc3698b09054218042ea8ce7161a303c0d582d18f0e1e1453a42a18b5e17b41fc87350ede1c0438b8d551f623b8437540438d9e1b4c6a885f91aa6182433e8b090eae17bc3b78a870e02010c25341878b922c72021cd530396339c0f18c0f03362c8468485c90082350c228865511161e9c0c382db1a820cb4168403f8046000401f82a100860b8601880a702e5010e02183051452103a021c30500850aa627685390edd0a963c2893e816f02dc58442a1807e000436785af014e388a14cc1c707450a5627284e705171774803427d812e0c2a138c78712f509ae09283a284c7243c46e8061130107f68a8897718d100fe0fe803f0002008c367830504c600c46da827104d609d67fd8f7900fd09ae826835b04d509c61388ffb081d09c603c8c9121ee03641508a5a84d741341ac8b3701b2)) (q (ReplayFast.packedGroup 6 0x62415f86b3048a00dc0658207072e0512122c571122508fe2cb859d1999081e11f8d9a840704fc08583290322096c2ce8c0b07c628e20c9cbf5184a088460541919942325c12d8c3e828b05141434189848a364a0bcc17919962fd40e18cc082f305e40db81b9184505e66b681bb182905de6ce8d2704be318a0a2c1ad03463302061c1930322161c0058176802b0054000823d0062030c15f8172822b1e1452c40c3802a00c4000823d015202348d48001047a008c06182c1038a061c8fe40c3800208f401882b502e5020e025802905dd02060bc838280b306440c980111c5901363b791890f9100560118001018619e408a8059049a0ac415a82b7006e4424026875706d60d94139810b04da04fc0408045004e02a403e801501060f44103823f0b2e171c38f8ccf1942182432b888b11121e9c4378e3103121b6410182cb05ae32fa040c2d10102051409fc13f19ed08fe66582211a4d081e6cd8ccd0e3e33da0bcc081028b068c0d78bf480b30454011800100b20a7c884814502f241920f9c1511ece1bc20bcc2bf06aa06440c382a48217042c632414581861b34884808d138e39fc054849b027600bc019835b02a2156c377823e821730fc1108c488103332c61181a119e9016604f80a300020aec15e81150046030c3668b0923fa02040c38145094e042c154856b00020a3c0118193032224a42c3858f0e0a016421a851b0dd60c6c62a8283185a097c6b8410b855215ac1b68707021629cc28d86ae828b0aa42b58145150e1c1c085875309ca29ca0a2ce8103261c142d8408180020af40118b09055247f415d82d1013e028c06186cd051e014c0f9813317f602040a2849b07da0fdc67080c902760db40bc852d084605442c484cd078244c418d8c55050e097461641799bb2053c7468319134623420a2c4a707762a842ad86af028a04ec07581508103008c00080c30d9a0aec09982bd161215ac040852d0a7a14fc23184690ede28742534133a27a126c8ec408180020af40118b09022a2b9c06186cd0576027c0f98179010239fc06483710d5e015c24d8c010bba04cc37785bc8103000401180c30d9a0aec04f82bd161207cc1688bfb07e204548fe8ae700a60aa42b5821702760db4103814f0a861da413b849b19c2020428d829506361654143825d02fe32845248c0a850f33d464b81b919d509de09d8b09094e119405f8dd922b23bf428e420780462c2409d81510a5e156c3b786ef0b7a3caa0f9d0ef06da0a720bcc2a902820d9c8c480531636032427384f508c63764357814f1fc5045600082310046045415b8eb702e2008a08ac267018646a4013802f0462442404482c11d6e16345848c7d231206647f1831703e5030e3648679022a368c6c98ccd018634a43068179057e0af415b910921c633dc12e820718ca2a540cf83971add081e15e9109056e270c73f41799a5218343648d9317922f1433c8179049a0ac415a9109040e33dc1398c6508a62a54708819f184a35bc013807d07ea101c0fd811f09f5081e15a90f906d62c220bcc1790582074410341798d92364c10b82bb02f2081e67b825d23f905e675385d51da63194612803d08a6326a061c115199a1b246c98da30cf2024411891a92212009c6128043057e0adc71780891d6e33dc30380c303422a5463241158d9205e408a8043057e0af415b8037221209148328a8706b6440c73f818703fb15c449f41158462045415b813582e23ada061c34d018504568d4802702f2099c11886c90cf2022475b82c118ba05040cd81d103ce2c242b58a870ede0d9c6e584e709f235ec06481351cf204541d881fc82f31b2410385f90be617b40bc418784ee33e4672825f188505e60bc873516120af415b80372212061c12a8195050e04fa0bcc5410a7a14cc297861f046205e2103ca150a7a1b2483285ef0e721cdc74a8043057a0adc1aa8037030e440c122824708e204fc214820714fe11fc4c5427784ee0e4c12e8c66850f09dc12e8221199d09de69582611891091e66382211a45091669282211991061e884853d0a5e338404680c308da13dc55b413f992e0884672404d856e2c22000c18700e201340118001048a09dc2e7813f091e187404882e10cd6091c05383650425091e2ab88071a9a15d428b8dbe848b01c40c3804d0002008c122824704ef0bc46a742478b9e04fe2d7813e848b123c12282471a9d091638a8d55075e3e8412242478b9e09161408ed6830f01c40c3804d1a9e0bc401141878002061c03840b78f0e0b62038c04d0046000403880b704ee091412342778086082e04383a2816f123c14080b68357068460740b7808609dc82640718046000405b802300020134038829f0356082c123c2a11a9d082e000802300e20a7c51e81ab835605c61a7906480e300040118071016f199c8324071809a0004011829f016e1b5c03882471aa2029c713828680e302dc36b82471aa2353c2cb9065033619e47fa83d100e234240b88c4f0fe60a6467341718cca082a038c65d00e205c41a7820e816f41941a780b70355091e5d3848f035602448128141014e14dc1998246853f010c011420ba3b20c12103c785168906ae247861d1509039e10387fe819f033c0ce81a91995033e64b81b519e901360008023009a033c0d580e706b23442073c0e7014e0294812848f1a22) (ReplayFast.packedGroup 6 0x176c6e7906d1331016e1a98c82808700341428018801b0064000819100b6013c00681cf187a223487290e300860b0411982d123fa05140bb81b905d60bda021c05b0032064400681cf21ca3b54000888d015a413412a8be3057a045402781cf21c630f40a28177032a06e417b400d80b6064400c80431da643942eb85db018647f458480d90552462c76088a10019030e00c805b0322010c76985d721ca00041aa80ce8087030c02140c583a60c2a061c05b02de006202dc0010322016c06280191d72032c832811b00860af41aa8397018605e2062c00103220314067805b0032010c08582a4819f033c12a410b84060362062c05b0322006406290f08197090c16140c5a0ca0d54021405b80b6031409a801900b607340e881910216413402382b906aa0d3c06581770e360bda09ac05b00021ab4208405b83220004889805b01b20a9202dc1910002444c00c85d708221a9c3558043054a07f409a83a3061a066402d8c1b0816429c1f08785130904d609a8d4e8323010c1ac9064830f160c4ce4145999e30fc12f8ca0826b318c1288d26819f444c06c4019a0ca006420886650cce06448ec80010d561a9c67080571836102c0a280c90d5a0144067911306b6287c09a81868323419400c84110cce0004356911304d9051635386ad0289061e1278d4c81cf0de40738372828b037c0f8409382760dd200cc001028a000400c809301223c1c1b287c482e715748204011802240520a2c23b003104561a48351041d02a60488f2e81272c2400090330031014606f80008033000406f805120ca0454000809306b2006421e8447021604fc046824480330454832809306b20144154856b00320004085813f07460d6c0048b37139a370c4f0855b029238e2049c04700a304548328001003201443188635088e05cc36a4051822a41940218359000200640a2818703de002418982770daa009c154856b012618cc31b805107e63cac1454051894e01ec0288f2b0b61024e01380a922123e746f080930a4a156c2018b410a8610347f64187828a045402181910031051608a906500860d64000801903e2370c136808d028a18cc0b9cf2b02e50516054802f004e07b46e180090c823a744f04115828a04540008243058a08040c3808d216e10f4223824586b6288a0c3c145022a061c0854201822a41320a2c0190566011c08ac019018b0afc02140198236051400c8027019e0914021800104d60314067801921d23b444f682010ba6045473d8b61174a2f2c2398c8e818b43dc74480c484033b44301840720b5051612280010486051478a858d2401051610081448243028409042458086091400c80cf00021aec062906504e609de1ad8b3684e7000402182450032033c35d80c504db04fc15240c5804e0a341ab90f7011a44f464880c507ea415c296853f23e20e8a122c00100861af413941159a9a295c67940cf819e339c7c38d4e8033045400c8ce6847f1b7437640cb81960132110d0f101b1080e1a783551c99036606c8a6a8297052c6a78d430386303a0cac04f032a3db20fec38b181d06ae0e58405005645d20cac30f21c906460f583a282e717bc3b7416b8eba049482d413f874a2b6a09ac91312162f8c23f8665121d046e3c28912822b00640d58cb082171e0c0b540d3895a453c25740cb8bb22a0c10640ad86aa4392041c6830d1e368a040cd191ade0884660400180021e0c01140018002103c011407180e22b7c675407180e2068490f8cc080e32fd40cf8c1480b30bac0bc401580aa17c2000c059000200542508071053e0adc15f802301021b3406990f08103008c02c8071053e0adc15f811480b30004038829f057e029c0528173000201c414f82b70046029c09a8001002a1284038829f056e0afc01180a7006e02840c48059040e020404180cb015a04fa065c015000201c401180a7006e0a7c15b84a103fa0622041cb1b010640a2056c19103460912040c0230002029c01b813f00b2081c2e3823f002a12840c483d100e20a7c15b80a10cf2102c1368081087617ac4398e4910d2080c056887b06b60322056c02300e20a7c15f8be280b3000400a80710d66124c2508023014e00dc0c4829f056e41940fe835b0192061a00ac071053e0afc00080a5014e05cc0008071053e0afc06582b7014e046c00a8eb70692016200ac0a70142008c01b80a5057e45d415b826d040e005435b85d721e20a240c4819506a6042c1f182771272260405688f284ef10648574015840e0afc3668443002a0f84485839702f1046e0118071053e0afc06582b7022b440c069c35520c9032e038829f057e000405280a702e601c414f82b7057e008c00080a7006e028406986b30d6e032c1038189027e045489e8571048a068c0c8893e822b020413683e31215034e1d68071053e0adc15f80230002029c01b80a10cf20d3c1aa8eb702361b2422180d3227a061c08a8273872e051208dc0a7006e062409f8571122624fc0bf896081a71094136811b04e60ed45c18b73177a034c5e0427397022dc45dd8bbf01a70f84069411b884a02041368207027e005411f85c707c2046a0a2c287028a35b40cf8cca84db2d6c5ac83b50325091e02a8ce0802b091c6c440018002005414f825b857e0af471440158046000400a829f056e0af415f910921ba0af401b86b70196)))) (q (q (q (ReplayFast.packedGroup 6 0x3c2a081c1af1059032e3ba869e800300046ab405b8ee20002028c5d70da9010e3968777108e010a01bc1391a91004602d8051002215bc065834523560d6c37781030c7e046401b8647022a41f46e0411981960d1402881030c7e016c8d586ef00220d0408c862d026a37043c1862d1fee155c2b38359128225bc08581f91a7504d68d589e88233032c1a28051020618fc02d91ab0dde0d6c1a08011066e27a408c91ab20860d644c78969127604e436d4119948205e4617410b89c204dc3e48df48207032c008805b116646ac1ad83411ef201442b7894d12a223ac4a589470206253a065c0cb02aa04d40088ffb00a215bc688810b017604620aac05100b600447bc8fe11ff60db40aa413580223fec028805b026a155c40c8fe102ab25344a4831712960ec40aa83a712a1055637789e91aed04d67fd856f06da042c4a481190f0e02ea08cc0d9142d042e57480dd81ba274a081c059017503de3c180ba815b0db44ad409988260f0c23c884f105e10b202dd02700220ebc7bc8ffb00a20cdc4f4895112ae25342a6804301863b9408c88b9015a236202cc41308f20f9a028c0110aaa30140088dd300a245b40088345075e27a437789550f06252c48d85e50c5236f47c58dc080a325240288a9900a21e1c0088dd311b20cdc5288ff70132128c28888d511c6254439785e505f6016447282fd06da234a028c7870206014402d80111ba60b94008818f060e0cdc07b810b1bde1cbc02c405b80220d84065805a8207004452884a302061e24138410380223fdc288805106da016e37789e90269014602d8011075e0cdc028405b8022294425181551fee144427e849508ee0cdc3c38099014e25442a78103060e016a04cc0111fee14441af809913d20c5c4ba415580223fdc2888951066e1b044d04135862e0ec46c240f18ee61e0c4fc40cb875e004609a80cb00de004406c405380de0362008c0530aae032c037800b0a2e15dc1fd849f06da00443b88337076223443af894d128a055428785510df6254453d89a48197060c008c0f1072a1e4c00885190aca05bc796899101962c3c07b8075146628fc59d8ab8819703c43c980f7144a014c0088f7d093a0d8c8ec9214802300443c980f1019500463c9801083070e543ce41798c5218b45204177820e0c44098416f9efa14642ab839500a644c460088ab07f60f1c7bf40f185c601d43ab8011872a014c0058f770f39002e07880110016012c072414d929a052e05d88ea828b14647e7405380a604d61ca894880b311f402c41338e660c92094c6fb1ed1042e07b88ee8207040c08588bf1df23dbc48d410b8e5a2ea47808b1712be0da449e41038e5a25ac48f864b0c521d4435040dd82ba286a029c12906fa014c451879d0aae1dc419b80d902760db406e849f02060ec44a5894f0bca120440a829a81bb0df402988a311a20df402988a3066e04a409980d90f3a0db41d885570ee2042c28b912f0aee11dc4a789470ebe25344a284130a1e154406e86fb02aa22e44d28951106a1b94536410b8252042c4a6894b14562542099c37d00a61e741b3837d00a6228c06c412980a6255208dc15d11f904564838a0a8207106424a8e6f1be21bcc3b08a6e81b323ac0ae88d0815b212c671405380a61e644a4405385c6014c0a6810280b725440568971125e22c41b4902a80a7014c3c9895680a70b8c7bb80530f3219e43b8833700b6128c24e86bf0d8a0362085c14d16e9036619b80d906860d7c1d8831711a21b044a8891d03ee253448d89030c5a46c206cc72d0df20cdc1a3821711a2143c1838947224e3d6445f88c3118e25344a5894f0bc217a42f18ef91076205c3298c9313ea134c1c786e70c123f5a02dc64300b5033e6268990819703dc47e40c59df201644a840c38a061ba42a784c480a7014c36587930f321dc43218af3066e25443968f851de2016204cc35f0761014e36587930ee2014c7be8f770c861c941478337013202b64728951060e1ba41c788131022259477c835f157225c204cc643066e016e17d895080a71b2c3c98f7d066e190c02940598a9e0e7a029ca9900a325440ae86c111f9011e52688c88087153c37485031e85008e321895080331edc865400d804600060008019001a010c1378047039e30f476990e50bb6014c16386c300a20db4584405184de032414e809908d9011e00c800d008609bc753805100a6011c877805905a1011e0008043008e014c006801904de015415d8b091cfe0db40cc85870bb61b0c356826f048e41b47d28640808f011c029c00d0002010c00c826f00a61ab436182bf057a2abc87785870b1a176c32086f506a60322029c019001a010c137805321de0d54826405380320034021826f00aa000415c904d0dc20d540cc40518032010c102800080870064006805500a20a2402d804321c6014c02381330da9016e00c800d00a2015402190e321de016c175814b05a1016e00c800d00a2014e0c183a280a300640068055008601440eb81d307460314013808d23b22c2420b8665002e3ecc09e8efd03e501460218019001a01540008051015a016c0468e7f19c215b458483670cca0aa41b68ebb033224ac36a85d914ca014c0ab83bf0a5e04a40a8405b80a2010c00c800d00aa39fc043805a815b011c00c800d00aa010c6708e7f00a2000402d830d0332) (ReplayFast.packedGroup 6 0xc8c2a1406f948e350a035c23901d1016602c806b00de0d544e283c500d601bc2b7835304ed01be05c834500de053205cc0a700d60d4c47c80b9014e01ac02c835300de0d2405f8f410a96033c0af88f511e623f406588ee819f236446d88e511aa032e2428b66817f152c28489510dd207dc39686f91f0a074c62b88bb117e376c26083db07f902e6053806b06a623e40358353231a01ac0378059020e469c28d813101b62544784895680df0d54035c059017227141a28557013e01bc05f80a702760544051806b01b60d6c4b180cf0196158c4a840cb963e2c8c5158b2880d7016405c89c50aae01bc05f80a712c644bc1ad896515a601ac56a40bf80b202e44e2806f12c61e0c05c806f0ade029c0fe406f80de02e41ad8059138a0f1405c806f017e0d142ab813b02a2036c05180a7013e01644e286fb060640bc0658951019f190c07581910951032e2ab835b014e01644e2912f12ae25344a7806b12a902fe05c806f0df60d5c0538059138a033c05f8f0d11c6233c46d88d90c9a189c2f284870195033e2ab912f017e033c47188db00d62372067c71d1fa902fe1ad8f0d11c901be02c80b9138a15bc11980a700de08ec1108059138a15bc1a291ab06b21e5c7bc80bf019e080c107817f12fe03dc4c340cf817e0bfc555860300b203fc6be915f130d01be053823300b202e44e2856f23ae3fec037904312a21dc4067872d1e6222fc77c894d13d21d2c31388fb07ca25ba11dc273008d08ce02c80b9138a0d3c0538221878a0952100cf0912a107de4c88505131105fe0cd82ff00c205fc03f8bfd1c9a2b5c8778ae481ff016405f8aab05fe018435240bf80b21ea41d140b981fe156c1a280b9014e04ec04f815101460d6c4e1814d017e254a0a6c059029902fe4ab894d0e5a456407284d9017e253a0a6c771221a413205cc953044202e446840ff817201640a680ff057a1ea43cd904d0dde07dc4f48d8481ff053405c834500b20e8c3b880ff069a27a44ab8945128e408c46840ff868a053402c83a30ee2029c07f88f883ef0c2418089ca829b07dc3d482bd12a6029c0a641f7868a01641d1834f06b61dc43ca80a70402254a05cc0b903ee08ec1198059068a0ae411d83a30ee201d44ab88eb128e3e1445f80a704e108ee0538adc8467254c1ad8059068a07dc15c83a30f2a1dc405c80a7040325542848951129a23ac4a3855f07ca218a0fbc95300b20d14053823b03ee1ea415e814d93d205344a241f781720d1402c83a30ee208041ac8357014e23e411d83a30ee227a40fb890284030d1402c80b9014e08ec100807506f5080637783a30ee20d6c3ca820104662fac12790671a8d08ee1218de484030e8c3ca89e9120608040a6c95506021bec774894c81730d14053907b01722aac1a7877112a603fe4a889e9029a13fc4ab872d1f0a22fc4628ddb1df2219c84b874b0ae610a44a640b9869a41ec05380ff057a0d3c826823b017103fe02c834507461dc41a7834b069a41ec05380ff0477410c4f4895112ae13fc3968f85117e23044628ddb1df2214c43390970e963f04214890d1ec2257207fc24517d6091c07f823a842b2d2c10a426b8dd2315a107c78311f5080e3c1894083e71f1c30141d38df21ba47b88f8483234224072414d8a8e254205cd04d11f101660438191010e240c101819b01720d1405381d3029a07cc18c83550ee623f43b890651322155c8ed9213075e265c4c4805912a105360e9814c83e721244a941d38f0a074c187918c83a7066c17c8319041e07cc8b781d2841f15ac3ca8359041e44fc377895113d23f846d88d631299083e28d820f04873c0c07783b304d5083e0cd86ef13d22f844948945174624c2101c203128d02e605c807506a6116a0c8c35300ea0c6205cc24301720c3410782830ee21e0c1d791770aae1dc42bd84771ef20ebc4a88915014e0642141c2430ade09de053814c84e71e0c4ed420f841e02e2121c273082208845108221048509ce05c830f13b202e418788c901720c3c82a427192a20f944a640b9810e02e418c4191931e261c2f48061032102e61a280b92262300478180ef0b6e029c0518fc304d73a346f040b981720be44a9806f03a725444e0895681730c4c1018945128e0e5c37d87850a960be405c82f9073225543c2854b03a6120c2448951120627a44a5894f129a09ac0f99031052e24c2136c8d911ba2c1446d426b83361ba42f38d651ed63572128c7471865093e127893e8407080c1a4825084ab15bc0a64251810e0c641cc8ffa848f293c4e08a4a81ff280407f8246849f0a5c4ce424793822c92122cbe30465090e05389a88477095491142038406254a119cfcb140908860af88ea84070d34475815f0406083e18788d08407080c043831920f60be44e0895084070d3c4ab420192c60804377893313d225741018627238e357a102c6f90e5a1dcc37491571e8903f607e88051e6103fe07f88011e61080e2f382971ab5080614b893283fb23b405d895c83f7004c20441f7928e07ce4ab89451dde142459941d389161794285413f844204fa0cad2211ae9042e271810a832315341f5410d8d0a04320c1c41d168503460e980d082df00b42924129860604a2061c773018501de0e0807682ab1dec351401584f6005209ac26f048d00fe0e4803e823307940fd41158022)) (q (ReplayFast.packedGroup 6 0x14e1be80530ade056c7cf405392a6014c023c04712ad014e08789530f2602ac029412f8432037c10e411b82a200bc15840f78ee603da08ac01f0685039e2a7820481cb060c02c40dd804a3ca2065c55b0195030e17080588133158404c40bd835213ba04fc1eb02d5024e4a888db074e2362023c7790126155c40c80ab1ff6008c2b786f9008e0c1c0ae88f511e63cfc0c740938ade1dc404980ad0295024e04f80bd1eee14644a8875706fa159c78480db022a14ec049810702ee04bc098802700fa0bb43e040bd8046027c4a891371381027e3888023013e44fc06e40ad815a027c05587930ee2010c4a48f7712a205fc06d86e9114a140c6ed8ef3113e22d43f48f251e122cbc1af8b1e815b02b404f80ab0f261dc402189490a0205fc06d89e915c2210c6ed8ef31e0a227c45a8f251e121fa44b8835f225502b64a8809f81561e4c021817f005e155c7bb80230022159c2888643093a1afc365809f142245640728057017a02b415e81d3047e154a056c4b509d6039a04fc011013e024415c81d281570ebc4a8855702fe3014021894901b63ddc05588d9060e1e1c784906f015a2622055c023008625240558557180a236c183817f01b61e1c784906f08422642055c5571eaa13a46f580ab02fe40d406d9047108620dc545894e8087155c011801100b21e6450482e4804745b44a480430186029c251833d0d82008a021c8b706fa02dc05380c309460c1c19e811b02fe190c06d89510dd222948178ef3205622d41af8042823722dc08d80c3814e45b445b882b116e45b411c84a311ca0cf454c817f0c86036c0618950847322dc41588d6844328345f8421d800e087410d8223175d08765d2821d178901462ea8050810302041108c9f04563472110c21f04463312021c95100863c944b841fb83f62db45bb822916e107ee0fd822504562eba0fdcbc5044e2e920fac44f03ea094461b41f58e8a1d2461a41c39baa07ec83941afa2b220320d6cbf7044206b411c81af038632520d6c23917ee2fcc0d68bec825307d4175812917e10bae113822917e907d66098bf9044a3092094c22b181d03ce0bd85cd068d03b60f482c6802f023402a801681af03b477e87c110a10316175828c8087153c772400b8022254c005834101ad002e4a380d70016010c1ad88ea8087002c06b8059066e41542a587850e5e01cc3a788af101200dc1ac89308017251c06b800b12ae1e1484688bf1df20cdc399854b0e9e1b94062400b86c2251c3c289570a96035c02c835300ea2514079894d1dde22fc77c873308b60cdc468804302521d3c5b7830312a205f437285df0722133c14781a9001607d448140f39dde22fc77c870a81af0d940a9836280af03cc25a915901ca015c06b436591d6056e03a836511a1043e0b188d100ea264a073c13b0ada135c6e5893702b6043c073436582c625221b1c0111f3d0d860089196868f16bc368434580b62f421a1c59b07c2040a138c44714a1085e10b82708657085c4424255842e095205cc2170171016602c891a8653085c7dd410b842e042a192c2171c3d0c8e10b86e0863b085c884404d842e0132054c2170151039e073891a8307085c0c1431b842e2c6218bc21707690c5610b891c8623085c4a1430f94ce246a186c21710bd0c2e10b8e268613085c4354305842e26b2180c2171d6d0bfe10b8afe85ab085c16a42d3842e0b4a120c2170481048e10b812285f7085c7e242f7842e271a178c21711990bbe10b845485cb085c55b42e3842e0caa170c21722210b6610b922885af085c8d642d1842e1f22165c217237d0b1610b8c5c8587085c80542c1842e3e4a15ec8bd12350aee10b88868573085c4b642b5842e3b0a158c2171d510abe10b91008553085c87e42a5842e3862150c2170e4d0a7e10b907c853b085c7ce429b842e39ca14cc2171d490a5e10b83228517085c6e3417b842e05ea11ac235123508f611e891a8147028c48d422f845e246a118c23112350a2610b82c2841b085c1064287842e0b12141c2bb1235084e10b82128423085c1084137842e04da13bc2af1235045e013802f184a045c644427380b634ba090c0a5024108660038273043608645b84273974a087c5b64271805e052474f8fa684d735bc38c8d9a829b053413582231d9224d46a1426b9a26341c38c8d0c84933924124425581220ed4884424f8b12080a125c05b1b4d04e60a78ae281df04e407741299f0a2014094424788261ca41d3862d1f1909162a7826a84870cec52f423b843645320a6cd59029a351211cc22b047230640cf8c02847306dc0d08cee846708cc66c821f1a6908ce11582231949088611081b91475088664b81ad1981083e02c863e81c3083c66580e11a9d083e107822504563562107ccd9045232d2101c05913cd07f602c8e2883ef334466e8229197502fe02c80bf123506460e980590322246a0bac23d038a05d20c3c1870e4207dc241898c83ef1c844c540a7814e246a0e9c24b13f6246a0c8c39b019d027e04f891a82ff155c00888a6818b1ccc898805912360cec3b98f85018a22fa0a6c7191abd04ce0998385070e35ba099cd510702351207fc22b197903de374902281df04cc84640e9845208746938d2d0e323462067d20d019e337c1118cac819f087c1158d3c819703bc45340bf9d6e27ea05cc09718ba) (ReplayFast.packedGroup 6 0x3de42d785b900b2004407780fd81fa03d411186b91a6e1c5c69c413f869e01641ac82f280bb09c4039404d815600441d1813f0aaa013402e8175076e0a547aa405d8ed6017207ac0f51b0235fc38a8d7881eb03d46e087191b7103d638d87171b6d017609f804d00b20bbc07a855506b615ac1ac8f550af60a2456581c500ba00c46f082f0809b04fc2aa8b03009a016400883550af6111c04080cf0f0645aa09fc02f027e3fda026c34f00b20a841ac804c827f138402c856b02ea0edc01882951422155c3b58dc88217139c7fb40018016000205bc0fb0eae02da082c77b0156255207dc75720ca02ac1e240f5847a1e8c08280fb006212d425c80f500160592082c23d03b214ac72a853b05f60542075cb7b16fa150a047c17b00b101d65bd8225176901ce02c800f063d0186148829312f5004e007839b00b2002c0c38013063e111c4ff844b0582184c1918189048208645b5821700e60b8c3aa8ce91b9a40e4030916880e7016418f844b0312134417140618d361a140854013827e004c02c81870736002c007818904322dac039806101d61504047813d1bc2052427984cb020a3d9c0f99087207101861cd800b027e004c03a8059030e003c10c8b6b0b5240e4039805903120c7c21e818f042e150c0968de100da0184843418f8ec61e6a09fc075232d042e5af810b1aa503ae0c4831080eb004c02c81870736002c007832301d640e403a872a81d703ac02c839b03120c7c2238e5d0bbe01d48c9410b843e32e2075c0590736273c1cd8059063e111c4ff8955027e40e434d8f7d00ea26d403f811d0441004e02c81870736002c007820f002611044aa8075001203ac0c74013830e003c1078087073601640058187088e0294050844b001e042c81c81950242004c8ee9086832b45a42f390b8831f457c81c4189889a0c7a0c3c39b02f3002c0e9415f82f227bc0af8b3c819312ac064418387c2181400f84dc82ef0c7455841738b12398a0b5c477030e3754035415b8efa244a0a5c14b0902122c583414b95f2120c57a407580ea016209fc05902170c8c76840f985ae150a02ec4e509d2017207bd19700e646a2064c18703120324111822b19450326698821f19a902665f7822317f101866ef8120805f02ac02c801100c200dc04c83a1063e255404082b10aae00bc0649041056603da04cc06101560164008810b0aae3fdc7bc8a510132139425480f90101042e1cb8037806e3fdc272801114a23de42ab80ab00b212a407c831f03a503e602c80c904060a0413f841e806f02ac02c80110f2e0c7c4aa81d3056200cc01787550732016418f81d3056200bc05480730c520f5401b40618156016400882f900c2155c1d1831f0f2e074c054811b056204a40a4803300e604743aa803680c30e6c03040f780e6009c18f8265065627dc0d68243053e045c4d740c98602050408d40938602024a030c06101330164055831e80c302ac02c801100c20acc7bc860304ce024e04c871b019d0186030809281770b1467f80f680c30164008855700c23fda049c0ab00b20044067871b0e2e3de47fd83af0132024c7659153044608ac655409380b20a747f08193023a02ec0498d88817727bc02c40ab8156016204cc233040d018608d83310215010e021825b0745010e00880590046225c90980090296284c424879904ea294423b80430e4a254404c80bb0c4a1b0c35d80610d563fdc27382f901ce26241a7835906aa01344b380c912720cec09f406192a21c942f480610dd230c2030c95100c2098c46d809308260f0c2a688268177016401187992426225c004814b0086284c424872514a211dc4a8809904ea004405d85e90dd207d4030826c8177016401187992426052c0218a131092225c00482750e4a294423b8951013202ec00882f90dd2039c6d2898906760d3c4b340bb817618b44bf40bb802218b446d806103e90266259856f1196242c487890d11ce0e9c2a680f9017618b41e18413104e1c3c04c414b912e1bba084c31500b103f60ca92211ada1c546b940f7858a0b44762820c81df003c454895481d70c8c3954075893e0c7a039c027005e04b2029c059056a02fa01bc9dd143209144eb400f806e23ac0568073006e23ac00580531292003c02c810900ea0d6c1a68947065240a4075895112ae0d4c4a280f711a101ce0298949006e23ac1ab8059069a0c044a980531292016401b88eb06ae24c4005834d128e07e41a982cf128a01d41ad89570dfe23443c2880b01fa0cec4818d17010e0c0c190403780a6252401b815301de254c0a587710f2a255c8cb807306a22512039c72d0a96016479888bf00e63be43a7833b0696251a0a5c053129200dc0778953056e0164005834b0746251c17c808706a20d64397833b063240ac44c40ef856e002c3cc884907460d4422d403780a6252402c803712a602ae0118799129a15447bc8a1312960ebc4f4894f08f2091c4a8403780a625242b7803712ae1e541a7893100b2002c4a3833b03f20c0413940379262014c4a480590eee02ac4a2815f1e62234445f8f351df200dc4a3907b12a20164784855901b605cc4a640ab8eee014c4a480590156251c19d81f901dd02ae2b7815300a6252402c80ab129a18b48cb80531292469c12289508157014c4a481410ade054c005855d02a2036c8cb91a70401))) (q (q (ReplayFast.packedGroup 6 0x3acc3f7885d1566366c0f487eb0f4e381c3228083004e333416380b10d12369c064917d07fe03746c440c9801631945e28bc919ee43340cf8d6f02321d740c1811f1cc902c60058c6508a608c46948eb30fde217412f860d0c8a020c32c85c919ee029c806817502d5022e0058645015e3094041828f18ca33345e18bc7027e061c045819b039e07a46b78d93244e33dc6cd8a9504c2181c306871f1a5208b4286871307ae022419587f10f56003c16e835d12c5020e005839b0272369c0f482bf1b36020c4aa408b801602bc6128c65199a0aa409f8d9b0336073c2ce8cf701620c740b7808a8163002c0cd8c6519ee3334221808b81163622057c05f001604b4612800b199a0074632803d0c8a04ec057813d027e02c4133828705b21b1c07040b18016066c666801d18ca00f469480c9084a02c422884531b261b2c22184ad1b120f442d390688163002c12f80850336333400e803d016103260058c651a52097c042819b199a007401e80c90163040c0588cf70f7a074470391e71b350326005845108a603243658d92827b002c11880a71a52326c22884531b261b2c25540af80161dc401e856f02ea234409e813f0462029c694808504be3acc3f687bf015e054c0ae87ae827b05d4468813d0016066c00e8645023a35bc0f381cd1b36038467b859d05b2486c866413d8016066c00e803d0c8a09340078277023a35bc0f381cd1b36038467b88690fc61edc03283d107c2362400884431a5212a40428451020504ee0058c650c8a092c0ba88d1001e04f409d813e827b002c125803d0462029c6948c9b08a2114c4038d928277002c6d3824b14a23de41d7811d1e7235bc6c481e7039a366c67b8083022904e6005839b04ea092a096c00b025904be09f812d873604a6004824a81af0ffc849818301ad0446011824a820b002c3b8857d00b5040e02282611bd103f68668cf681f30a9411a40f192c60f8c17e830321860aaa072c00b0591038e0d3804104ae1692070c00b1b46066c6c98d9b244e0f8c2e0859d020617ac67b8879039a1edc2468d6e81bf002c0e081b31b360a9466640d78016226c12540d59b36045446f8d88818708dc67b40bb84f202ea05ac013013b002c1d1409b80162dec10f8bd08133002c66b8d99043e34ca047c00b01fa03d438d82230d7102062e3818d0bd501760058bdc805f009c72d4011888600cc158400980260ebc00480590022398c021805d005e0a3c4f4818e805f01640048e63005e004c5288495008601747bc8177075e01344ab8105129618a40aa80e31b81017600982da8087004c02e4009802601640408315011e0bec004804d0086255400885b90b6a16bc2c4858707460acc33789e91b75023e04080990062023a04cc04d0022020402c83150b1615545818f5509ce00c406a817f208239147ec820b00120444159837a808700440218081810201cc2c3858b013a004c2aa805902ca15ea040c01301320ebc2ab8011180a2b6437785bd001e020204cc3af0aae15e479c857a8103004c1d78579180a013402c80110ace180c00483a3013607a40c8808101320474078409d948a01ca029ccff01f100de5bc81fb062d004e005839b002600dc013805901be024409d81fb01522de418b835701ca157402982030c3e150c09c8de1001e02747468188813b01fc24f919681371624061809b013a016405d8cff0a860d6439f40b38166001405a4053810e014a036c06d024101be01582c280a7037c01b805300560164127817a80a7002c1cd803701be004c02c8b7903f601bc02980ba80df0e6c06f800b04f207bc1ab80130406188430f858d0b1200dc048805903f62de402981390a8604f405484cb025e465a029c55d015100de01b800b00b2004c1cd813b03f62de406f805300b2215c04381ed06960d242ea82550331014e01b839b0276037c02c8301010e28ba01bc0df00160e6c09d803706ae0d3402940378732037c0058013073604ec02c820300de1e644aa89f701c200dc24f915e80df002c1cd80130276037c04882030c3e188406b8059025242e40378173045608a44cd8cae81af01640fd8b79025a20a40a7814914de035a0b9c173036622b20b9cd45036e32da097c799025d053602c82d506920a6a09dc05901be05cc10140df80160e6c09d801300b2074c01882c301bd04ee1cd800b0026074c0188059010e0b7a097c49f0bf5037e21380de81d335446cd86871b45037e0a680df01d208ec13540df9d9208a410d8d3a802740cc1cd80590016004c2b6812f06b6003c09d4013a066037c009413b80e6113402c813b069a3a7c39f831082a3015473f414b829605da06acdf902a203548aa418f912607dc11582271aa90626843860301c101be03781bd14c5061e0f2813e809b1e5c02641838d8e31b20bbc00f12a905d600788a282cb111c18f413f801e15a2085c00b02a101e687b8078821300c4194409983260264115821f181903be6828c371b62060c6de40bf844634fc38c8d3881270d145bd822b17b5023e02c801102ed013604783970099023e049808f00ba00441a78359017d023e018808e812701341cb804d00b2024c084803100120b7a049c58900ba004410181d2809b042c02680110b1204fc02e835901de02ac02c80cf01020d3c04987170b56454c314895481df013402e8589027e) (ReplayFast.packedGroup 6 0x2c00e81d304fe0042011c00b002200740e9827f00163334008801900523624012808d03a635445e28bc905960a5c12a8e7f028e0d7c534829b065202a467b811701c63092010c09702ae33fc10a401d801600740108c2500320044666802300b202bc11887d11a52092467b80551d4e04d40a88d9b004e07341418d6f0e36369c0168781001635bc02c8c250932051408e916113c500b6005808d07a20f846c4844300660eec0d784ae804f002c1638ded004d008e005812d050e0b641258023093a0bda00ec00b199a0084612801d00320044126826f19ee437c3ef87d3015e0304014c44300660ca2010c02102ed009e24e824a8043002c008804b003200846cd81e91d11008633c80110c8a020c192800b199a16740088645010605a43e88021058e073c67b824900ed0086005826f04d233dc1248d288033002c0088ccd0c8a364c00c8c25009600a40228049010648640f28027030e32246cd9227004216742e08f4d0fb6216c2f583d107b601f40168d888093002c0458d92808b002c66680451aa2074c0da819d1b36012467b40458016066c6669219004e366c0d18cf704de43bc1748142804f002c6669219191200840418187178a2f243ae80d71b12169c013913d013e0f440828da70d8e3b3c6d28fff0b4500a60058011199a35bc01481b10372067c01ecd511b363a9c67b40298016004400c8c251ade012c66680291912008401e804500be47ac0b68da50b4e36241ff9093005a3ed42649013020204c202fc00b003230940088ccd191200843eb87c3235e00bc0058095191101160058645008900f60058ccd005232240108019184a191401e8045a44e05da01ec00b0c8a074c041805f03d21f4409f803c8053002c0088019184a012c6668645005201146cd80710fa2019c0e9808303d201f409f83ff0559019e0058019184a00446c9864500cd022e6a8868d02ed01c600580451b36006461280111b26191402f806784fe05dc007868d1aa2020c076405f8016385c72480110c8a34a40e980831d4e07a467b813f09e101160058d930d0a05da01ec00b02ce333200cc00b0022333402f801d007a3544022808b1d4e019c67b8d6f00e2059c0058041199a007400c87d88117002c6c986451b36489c2ce8c4a80cf002c022803d1aa200446668ea719ee019c03bc2311a51019e0d08059003a01dc0898b62808b002c6c9803d1aa201140458bc9002209a45e282ff0c8a025c1628a23028e02e414c85891d4e33dc0208ccd0342007412a8159018e36247f485a707ba02c46b7811d00ce46cc3d940b18016079c0c18129027d022e0058ccd00223a9c67b81a1003a34a403b811d1ade079c097407784ba437c3f187b70082018a022c00b007a35446668d93002219146cd92270b3a17040dd83e30bd621e43db812d027e0114694810d19ee07346b7811d155101160968269001e0a1a01ec00b00be364c0088ccd0c8a0a3c34681b303a600f40228d9b0da224548e481f104f600541628fe8808b002c01e8011051e074c0228cf704fa0b4c1af829a808b002c01e8011051e02340e98ccd0366364c00e8bc51792149c1ee80e51b12112413f8136807b002c14781d3199a06cc6c9868d008a366c0618059051e00f2022c1b3067d00f605889488023002c6668c65011635440e98259008a309400e81b30022364c229868d007a0b343fc87f51c0e21642bf90b0807b002c6a88d930d1a31940488bc5179200f408e8d6f00ee33dc2938a9507c60f743038d9b1b12084c0728449087633fa03bc00b1aa2364c3468c6508a6191403b8471215614b429f811a80ef2654883890e807b002c6c98453007a096432280e300c633dc3d887bb0166054c13c8c8f058a467a008c00b18ca022c6a88045184a33340d9801d007a074c03b811300c61ecc3e980af002203066c485a702d901de0058c65011635440228c25199a06cc00e81d311a203040088d890b4e04746b7807721c233da03bc00b011635446328045184a074c0088d8900ee366c66681b303aa032400789148193002c33c868b0246004c6d340c1801635440d9803d04b2191405787d10fa639243fb80cd059a0a8c67b80e90163002c1bb8132815f002c28a886d1b3614c46c44045801e011203dc0d11add014e0058120808b002c013808b1aa2319432280451b26114c34689951baa11cc855806b079e3df403d40458016009c0458c651aa20964666864500a6066c02281d7009e03a405780a702de3624104886c815f002c0e98091142209e401b40458016014c0cd808b03a635446328ccd0c8a33dc02280cd0b921f7c3e980af0022362401289d0815f002c6a8886d1b1214c407490a280a7002c013808b1aa2319466680af19ee01140ce80cd0fbe1f4c029886d1b120fec550807e80a7002c666808b1aa233dc0ce8c65008a03343ef881d03a602443228bc5179228440918011084a157421c8d89004a169c02983a91bc20f4400480d2815f002c0458d51199a19140608d9b01d206d448a408b801631946668645178a2f240578c25004e020c04582311a523acc3f58e070f4e02c46c980c901c2037467b80c122fa03446cd83fb1ade16746c481b91dc50386005819b039e03f206ec00b219a068c4f68d9a8193002c3658283049612940ba807e8163003c00580af184a022c1188d2918ca)) (q (ReplayFast.packedGroup 6 0xa240028023057600a2003c0a10aba003402c834f000e163400e82bf069607bc108801900a100762c6805906464134015802505660842003c00d0aba0d3c050814100b2005c00e904d004a0acc044802b087a001a012c05903de001401180bb0051007615f80b4802f1574006814100b2005c82682bf069618c401b8178802f106c2c88589000e185c02e80330e75001e00380170a8500460fe80130022021c04e401180120164008801d0516080a00ec00d069a465c00981dd03b60afc0ec800d069a01647128039209a007421281c5022641ec02988df007627a4077401d801a0164039801d20f629c488e84af00d6009200ec15f006900460098059001a38940a0801103b20774018810b0aba01cc158801c807301341a7800c8017002c0364037801600da01ac00b01e900ce0058092805f002c08d402d80160642015c00b019d00a6005888e804f002c3d24025801636ca011c00b176d00860058cd2803f002c19a4003844e000a006c013001601644a3833b00190076005808f01ea02fc6c0401b845203fa003c09b000d0066005844703a5005e0058535174203aa008c00b0019001600580750689000e00580050006004400b87930f0e369a00bc003000a011c008c003000a02ac4a440038022002c00280031b46005c6d383c5009a2bc200bc767002b004c3ce40118016000c6d1837d0f0e3ad46d340058016092c009800b0006368c12587670f3d000e00a8003002200140e2801a800b002c00a80031aa2007c002825904a60184632814d1a510016005801f0032364c6a8868d002a005c0088645003a001200fc01500060064008864506121b4200ec00b0032364c3468015002e004448a81c9038e072c0c58c251ade03c46cd4015801600646c98cf7002a35443468003002219144aa803101e5005600180150037007409f40158016000c0088015184a00646c981dd0a3e0352002c901165a2502001c00b0032364c00b8011047a08d46a88d290d1a000c8638c648007002c008823d1aa208d469482530032364c3468031002e19140018c25000a1b4400d81c919ee092471a401b9922029c7be815a800b2c3400840038016004411e8d51046a34a412980191b261a3400b90a9054e000c00287f90fea1ed4124806519ee0f8c0ff8d9a8033002c0118021184a00646a88477002e0044013805b00520094484891302c2058c47388d11faa032c419895119ee13fc2a38fc101c6218c00d801f1d5900960058017003200840118029184a00946a84029801604cc4a44027801600846128023004e35bc08e817511a1009e00580190046005c0088645004e2424018817511a2057447380ad064e03a448a40278016008461280191aa2005c012c0110c8a07840e38d9b01d233dc12b845d022a39246c487f5007216ec0bd82a68047002c00c80170026092c6d383a3009a02dc83c89168043002c00880190c8a00840f180e902ed0086005802519ee008c02580191aa2008469482530c1a004401580170c8a060474483d107f6366c0748d890b36020405e8425021100960058011004600bc0158bc51792072401f91750a36040414288388047002c00c80211a5200440158d51002e3194042802319ee07248ba81ab07a20fec6cd8d890b3643444398e17060a00d2011c00b18ca354469482530c1a005c008864502fa17241468e7712020abc0ef8d9b1ade1c641858da48043004411a800b00220abc6cd802103be35bc01187191b49008e037801080430c340084019825a004400c8267045e44cc005828705b2044200cc00b1a52002c0088019025e08f200ec00b002e0e6c1258da701f6013448b40198016004400a8c25002e07640ee81c51ade0fc467b811d008209740c287e30f6e234403180691fa2007c1e88e1b1b11005600881db0029005e00b819b003a004200bc00b033600446a88017184a070406f8d9b046a0c3a00bc00b002200c46a8801718ca066c3228019007e01fc67b81a91b3603e420280791b26070c64740198022066c723800b003235bc095819b002200c40928d51002e19145e28bc91a5200846cd81a919ee013c41c80c51709008600580191ade049c644812b0336004401881252346369400b8c65178a2f242d782a5013e3acc8ef89110fd636241e883aa8033002c00880311aa2066c5e28bc9037e06f40d28d9b184a33dc01f90f522ea146c08383f505ea13ea00bc00b0022005c612800b033600646a8801d847a04b409f40198016066c0e08a3d1b35005e0058011033600546a88019002e366a00cc00b037e06a46b7883319ed005e51e8010802b04e409f823c8023002c66680110032005400b8c250096002c0cd8bc517923a246cd81a3037201ec67b4017801606ec0d981a100790056005801d03a600640088bc51792008c012802719ee00540518016802b005423181511d1600840a789d4804f002c0128023002200a46128027166d00a6005801d1aa20064666845d1d4202ba013c00b003a008c01280111aa2009c09982570b92074c00c8ccd178a2f24025802f23b211442318021088a05bc0a78d8913aa21b419682e70fa23a6461c88590c0e1d5c32d40278016354412b80590022074c00c8477178a2f240cb8c2500962cdc8ec8463004211140b78abf0aae156c0a78d8900b62b145618c89097e12f43a68bd6804b) (q (ReplayFast.packedGroup 4 0x3c00189550f06005418384db0af222a2002c9510002234400788fb000a0c1c00388fd0d82039c19e8627014e23d2003c003000e000406c4007800223440018307001e0db41b3800912a2001c4b1889112dd001e0bf800300022344183836d06ce0dbc06d8009000e2542004c17f0aae159c25a8511075e1d8c3b28dc900ad001e3c788a520de213452e8959102e0ce41c74001800205d2002c00111e1000e4a480018026003c0008009001a0d3c8264001801e00148198003000e002418980050022016400082670511001e004800d069a465a002c00500860014039855d00b2003c18d800d028241040138739209a0014039855d00b200340a0800f063641040038026800b0044005400380060044002800b8012003402c817100550016004800d016a0d34002855d01ed00160088009001a02d413380890b1a02441998039028201640178005002e003c4fb40038086003403990330282000c00f800f0015000e039844d001a410405a80591b8a0cbc2c7831b000a0afc90040018002006400180208033006c21940018002006c6b0400b801a1ce48268007801a1cf439c853d01420294008805906960d34199802d0052111c7668397051202646ee919f232e052c28d800b10a10016006855d0282004402c8013069e001c1a5800f209a) (ReplayFast.packedGroup 1 0x6000408780028003254c007800111a205740038015075e2544374800502fe036c4528ddb113e001c00088d10aae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31939 : (runProg 6 (evenMask 217) (s31939,get4 s31939 0) p31939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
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
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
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
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h70 h72 h78 h90 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3997 u8 8) u26 26) u72 72) u90 90)
  have u81 := (R (R (R (R Z3998 u8 8) u26 26) u72 72) u90 90)
  have u33 := (R (R (R (R Z3999 u8 8) u26 26) u72 72) u90 90)
  have u97 := (R (R (R (R Z4000 u8 8) u26 26) u72 72) u90 90)
  have u60 := (R (R (R (R (R Z4835 u8 8) u26 26) u72 72) u90 90) u124 124)
  have u62 := (R (R (R (R (R Z4836 u8 8) u26 26) u72 72) u90 90) u126 126)
  have good : Claims4 f s31939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1067 u17 17),Z5199,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1880,Z6801,Z1880,Z1880⟩,(R Z2678 u124 124)⟩,⟨⟨(R Z193 u72 72),Z3813,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u95 Z1189 95),Z5393,(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2055,Z7248,Z2055,Z2055⟩,Z2844⟩,⟨⟨(R u107 Z542 107),(R (R Z4785 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1422 60),(R (R Z5627 u26 26) u90 90),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u43 Z2244 43),Z7558,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z957 u17 17),(R (R Z4869 u8 8) u72 72),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u16 Z1637 16),Z6366,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2491 49),Z7765,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,(R (R Z5242 u26 26) u90 90),Z1102,Z1102⟩,⟨(R u109 Z1931 109),Z6850,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2726 113)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3860,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1219,Z5447,Z1219,Z1219⟩,⟨Z2087,Z7414,Z2087,Z2087⟩,Z2864⟩,⟨⟨Z593,(R (R Z4803 u8 8) u72 72),Z593,Z593⟩,⟨Z1472,Z5682,Z1472,Z1472⟩,⟨(R u45 Z2299 45),Z7596,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u60 Z3074 60)⟩,⟨⟨Z992,(R (R Z4900 u8 8) u72 72),Z992,Z992⟩,⟨Z1669,Z6448,Z1669,Z1669⟩,⟨(R u49 Z2529 49),Z7790,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u70 Z1135 70),Z5288,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1981,Z7083,Z1981,Z1981⟩,(R Z2785 u126 126)⟩,⟨⟨Z346,Z3883,Z346,Z346⟩,⟨(R Z1248 u72 72),Z5544,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2176,Z7444,Z2176,Z2176⟩,Z2881⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4822 u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1548 78),Z5782,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2327 109),Z7634,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u62 Z3163 62)⟩,⟨⟨Z1008,Z4957,Z1008,Z1008⟩,⟨(R Z1782 u97 97),Z6584,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u49 Z2576 49),Z7851,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3412⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨Z1167,(R (R Z5342 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2025,Z7138,Z2025,Z2025⟩,Z2818⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4746 u8 8) u72 72),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1374,(R (R Z5603 u26 26) u90 90),Z1374,Z1374⟩,⟨(R u107 Z2226 107),Z7488,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z787 16),(R (R Z4844 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u95 Z1611 95),Z6134,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7684,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3239⟩,⟨⟨Z1030,Z5007,Z1030,Z1030⟩,⟨Z1853,Z6710,Z1853,Z1853⟩,(R u60 Z2636 60),Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3589,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1082,Z5210,Z1082,Z1082⟩,⟨Z1885,Z6808,Z1885,Z1885⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z211 1),Z3820,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1193,Z5408,Z1193,Z1193⟩,⟨Z2063,Z7261,Z2063,Z2063⟩,Z2848⟩,⟨⟨(R u107 Z551 107),(R (R Z4789 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1433 60),(R (R Z5637 u26 26) u90 90),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7569,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z962 u17 17),(R (R Z4875 u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1643,Z6404,Z1643,Z1643⟩,⟨(R u113 Z2507 113),Z7778,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u62 Z3279 62)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1110,Z5252,Z1110,Z1110⟩,⟨Z1955,Z6854,Z1955,Z1955⟩,(R u62 Z2749 62)⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3864,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1225 u8 8),Z5484,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2098 u72 72),Z7420,(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2868⟩,⟨⟨Z607,(R (R Z4807 u8 8) u72 72),Z607,Z607⟩,⟨(R u95 Z1494 95),Z5697,(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u45 Z2312 45),Z7601,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u60 Z3078 60)⟩,⟨⟨Z996,Z4929,Z996,Z996⟩,⟨(R Z1754 u33 33),Z6466,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u113 Z2549 113),Z7794,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u70 Z1141 70),Z5297,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u70 Z1987 70),Z7098,(R u70 Z1987 70),(R u70 Z1987 70)⟩,Z2791⟩,⟨⟨(R Z350 u72 72),(R (R Z4734 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1253 u72 72),Z5550,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2195,Z7455,Z2195,Z2195⟩,Z2885⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R (R Z4828 u8 8) u26 26) u72 72) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u95 Z1599 95),Z5810,(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u45 Z2331 45),Z7651,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u62 Z3176 62)⟩,⟨⟨Z1018,Z4969,Z1018,Z1018⟩,⟨(R u107 Z1815 107),Z6588,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2588 49),Z3434⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3763,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1177,(R (R Z5347 u26 26) u90 90),Z1177,Z1177⟩,⟨Z2035,Z7143,Z2035,Z2035⟩,Z2823⟩,⟨⟨(R u78 Z486 78),(R (R Z4769 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1388,(R (R Z5609 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u107 Z2230 107),Z7509,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R (R Z905 u17 17) u26 26),(R (R Z4851 u8 8) u72 72),(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨(R u95 Z1615 95),Z6298,(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7734,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u95 Z3250 95)⟩,⟨⟨Z1034,Z5022,Z1034,Z1034⟩,⟨Z1862,Z6755,Z1862,Z1862⟩,(R u60 Z2648 60),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1091 u81 81),Z5229,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1889,Z6824,Z1889,Z1889⟩,(R u113 Z2708 113)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3826,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1203,Z5423,Z1203,Z1203⟩,⟨(R Z2075 u8 8),Z7289,(R Z2075 u8 8),(R Z2075 u8 8)⟩,Z2852⟩,⟨⟨(R u107 Z558 107),(R (R Z4793 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1447,(R (R Z5643 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u107 Z2269 107),Z7575,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u60 Z3059 60)⟩,⟨⟨(R Z983 u81 81),(R (R Z4882 u8 8) u72 72),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u95 Z1652 95),Z6416,(R u95 Z1652 95),(R u95 Z1652 95)⟩,⟨(R u113 Z2515 113),Z7782,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u60 Z3283 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3672,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1124 70),Z5262,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z1967 u6 6),Z6876,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2763⟩,⟨⟨(R Z323 u8 8),Z3874,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1231,(R (R Z5512 u26 26) u90 90),Z1231,Z1231⟩,⟨Z2102,Z7425,Z2102,Z2102⟩,Z2872⟩,⟨⟨(R Z614 u80 80),(R (R (R (R Z4813 u8 8) u26 26) u72 72) u90 90),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u95 Z1506 95),Z5726,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2319 109),Z7619,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z1000,Z4940,Z1000,Z1000⟩,⟨Z1771,Z6480,Z1771,Z1771⟩,⟨(R u113 Z2553 113),Z7832,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1151,Z5309,Z1151,Z1151⟩,⟨Z1996,Z7111,Z1996,Z1996⟩,Z2806⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z4738 u8 8) u26 26) u72 72) u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5587 u26 26) u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2203,Z7459,Z2203,Z2203⟩,Z2889⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R (R Z4832 u8 8) u26 26) u72 72) u90 90),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u95 Z1603 95),Z5859,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7656,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u62 Z3182 62)⟩,⟨⟨Z1022,(R (R Z4982 u26 26) u90 90),Z1022,Z1022⟩,⟨Z1837,Z6598,Z1837,Z1837⟩,(R u113 Z2603 113),Z3488⟩⟩,⟨⟨⟨Z177,Z3774,Z177,Z177⟩,⟨Z1181,Z5368,Z1181,Z1181⟩,⟨Z2046,Z7167,Z2046,Z2046⟩,Z2836⟩,⟨⟨Z500,(R (R Z4774 u8 8) u72 72),Z500,Z500⟩,⟨Z1395,(R (R Z5613 u26 26) u90 90),Z1395,Z1395⟩,⟨(R u107 Z2235 107),Z7532,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z922,(R (R Z4858 u8 8) u72 72),Z922,Z922⟩,⟨(R u95 Z1619 95),Z6314,(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨(R u16 Z2455 16),Z7738,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3264⟩,⟨⟨Z1038,Z5036,Z1038,Z1038⟩,⟨Z1869,Z6781,Z1869,Z1869⟩,Z2664,Z3528⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z1096,(R (R Z5238 u26 26) u90 90),Z1096,Z1096⟩,⟨(R u109 Z1918 109),Z6844,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1210,(R (R Z5437 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2080,Z7406,Z2080,Z2080⟩,Z2858⟩,⟨⟨(R u16 Z577 16),(R (R Z4799 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5658,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),Z7588,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z988 u81 81),(R (R Z4890 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u95 Z1658 95),Z6434,(R u95 Z1658 95),(R u95 Z1658 95)⟩,⟨(R u49 Z2524 49),Z7786,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3683,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u70 Z1129 70),Z5270,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u70 Z1973 70),Z7041,(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R Z2781 u126 126)⟩,⟨⟨Z341,Z3878,Z341,Z341⟩,⟨Z1238,Z5522,Z1238,Z1238⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7431,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2877⟩,⟨⟨(R u45 Z634 45),(R (R Z4817 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u62 Z1523 62),Z5757,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u109 Z2323 109),Z7626,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1004,Z4946,Z1004,Z1004⟩,⟨(R Z1778 u97 97),Z6550,(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u113 Z2557 113),Z7845,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,Z5335,Z1158,Z1158⟩,⟨Z2020,Z7116,Z2020,Z2020⟩,Z2810⟩,⟨⟨Z455,(R (R Z4742 u8 8) u72 72),Z455,Z455⟩,⟨Z1360,(R (R Z5593 u26 26) u90 90),Z1360,Z1360⟩,⟨(R u43 Z2212 43),Z7479,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2893⟩,⟨⟨(R u95 Z767 95),(R (R Z4838 u8 8) u72 72),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u95 Z1607 95),Z5994,(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R u109 Z2360 109),Z7678,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3232⟩,⟨⟨Z1026,(R (R Z4986 u26 26) u90 90),Z1026,Z1026⟩,⟨Z1847,Z6674,Z1847,Z1847⟩,(R u113 Z2616 113),Z3495⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3799,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u95 Z1185 95),Z5382,(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2050,Z7233,Z2050,Z2050⟩,Z2840⟩,⟨⟨(R u43 Z519 43),(R (R Z4779 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1413,(R (R Z5620 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u107 Z2240 107),Z7536,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z4863 u8 8) u72 72),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u95 Z1623 95),Z6336,(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨(R Z2484 u80 80),Z7759,(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u62 Z3268 62)⟩,⟨⟨Z1044,Z5053,Z1044,Z1044⟩,⟨Z1875,Z6789,Z1875,Z1875⟩,Z2673,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1068 u17 17),Z5201,(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨Z1881,Z6802,Z1881,Z1881⟩,(R Z2679 u124 124)⟩,⟨⟨Z194,Z3816,Z194,Z194⟩,⟨Z1190,Z5399,Z1190,Z1190⟩,⟨Z2057,Z7253,Z2057,Z2057⟩,Z2845⟩,⟨⟨(R u107 Z545 107),(R (R (R (R Z4786 u8 8) u26 26) u72 72) u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1423 60),(R (R Z5631 u26 26) u90 90),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7561,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z958 u17 17),(R (R Z4870 u8 8) u72 72),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1638,Z6368,Z1638,Z1638⟩,⟨(R u49 Z2495 49),Z7766,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u62 (R u60 Z3275 60) 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1104,(R (R Z5243 u26 26) u90 90),Z1104,Z1104⟩,⟨(R Z1939 u97 97),Z6851,(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2731⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3861,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R Z1222 u8 8),Z5450,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2089,Z7417,Z2089,Z2089⟩,Z2865⟩,⟨⟨Z594,(R (R Z4804 u8 8) u72 72),Z594,Z594⟩,⟨Z1483,Z5686,Z1483,Z1483⟩,⟨(R u45 Z2300 45),Z7598,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u60 Z3075 60)⟩,⟨⟨Z993,Z4922,Z993,Z993⟩,⟨(R Z1677 u80 80),Z6454,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u49 Z2530 49),Z7791,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u70 Z1137 70),Z5291,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1982 70),Z7086,(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R Z2786 u126 126)⟩,⟨⟨(R Z347 u72 72),Z3884,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1250 u72 72),Z5545,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2177,Z7448,Z2177,Z2177⟩,Z2882⟩,⟨⟨(R u109 Z657 109),(R (R Z4825 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u78 Z1553 78),Z5785,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2328 109),Z7643,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u62 Z3169 62)⟩,⟨⟨Z1009,Z4959,Z1009,Z1009⟩,⟨(R u43 Z1789 43),Z6585,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2577 49),Z7852,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3417⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3759,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1172 u31 31),(R (R Z5343 u26 26) u90 90),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2026,Z7140,Z2026,Z2026⟩,Z2819⟩,⟨⟨(R Z481 u14 14),(R (R Z4747 u8 8) u72 72),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1383 u31 31),(R (R Z5604 u26 26) u90 90),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2227 107),Z7489,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2942⟩,⟨⟨(R u16 Z796 16),(R (R Z4845 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u95 Z1612 95),Z6154,(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7685,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u95 Z3241 95)⟩,⟨⟨Z1031,Z5012,Z1031,Z1031⟩,⟨Z1856,Z6736,Z1856,Z1856⟩,(R u60 Z2642 60),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1083,Z5218,Z1083,Z1083⟩,⟨Z1886,Z6809,Z1886,Z1886⟩,(R u49 Z2688 49)⟩,⟨⟨(R u1 Z213 1),Z3821,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u95 Z1194 95),Z5414,(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2066,Z7262,Z2066,Z2066⟩,Z2849⟩,⟨⟨(R u107 Z554 107),(R (R Z4790 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1434 u26 26),(R (R Z5638 u26 26) u90 90),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2249 43),Z7572,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3047 u124 124)⟩,⟨⟨Z967,(R (R Z4876 u8 8) u72 72),Z967,Z967⟩,⟨(R u16 Z1644 16),Z6406,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2508 113),Z7779,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u62 Z3280 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,Z5254,Z1113,Z1113⟩,⟨Z1960,Z6855,Z1960,Z1960⟩,Z2750⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R Z1226 u8 8),Z5495,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2099 u72 72),Z7421,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z2869⟩,⟨⟨Z611,(R (R Z4808 u8 8) u72 72),Z611,Z611⟩,⟨Z1501,Z5701,Z1501,Z1501⟩,⟨(R u109 Z2314 109),Z7602,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3105⟩,⟨⟨Z997,Z4931,Z997,Z997⟩,⟨(R Z1755 u33 33),Z6468,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u113 Z2550 113),Z7795,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1143,Z5298,Z1143,Z1143⟩,⟨(R u70 Z1988 70),Z7107,(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2795⟩,⟨⟨(R Z351 u72 72),(R (R Z4735 u8 8) u72 72),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1267,Z5561,Z1267,Z1267⟩,⟨Z2196,Z7456,Z2196,Z2196⟩,Z2886⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R (R (R Z4829 u8 8) u26 26) u72 72) u90 90),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u95 Z1600 95),Z5828,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7653,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u62 Z3179 62)⟩,⟨⟨Z1019,(R (R Z4979 u26 26) u90 90),Z1019,Z1019⟩,⟨(R u107 Z1818 107),Z6590,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2590 49),Z3439⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3765,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1178,(R (R Z5348 u26 26) u90 90),Z1178,Z1178⟩,⟨Z2038,Z7144,Z2038,Z2038⟩,Z2833⟩,⟨⟨(R u78 Z492 78),(R (R (R (R Z4771 u8 8) u26 26) u72 72) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u95 Z1391 95),(R (R Z5610 u26 26) u90 90),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨(R u107 Z2232 107),Z7522,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R Z906 u17 17),(R (R Z4852 u8 8) u72 72),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u95 Z1616 95),Z6300,(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7735,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u95 Z3252 95)⟩,⟨⟨Z1035,Z5023,Z1035,Z1035⟩,⟨Z1863,Z6760,Z1863,Z1863⟩,Z2651,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1093 u81 81),(R (R Z5235 u26 26) u90 90),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u45 Z1892 45),Z6825,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3827,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1205,Z5425,Z1205,Z1205⟩,⟨Z2076,Z7292,Z2076,Z2076⟩,Z2853⟩,⟨⟨Z565,(R (R Z4794 u8 8) u72 72),Z565,Z565⟩,⟨Z1456,(R (R Z5646 u26 26) u90 90),Z1456,Z1456⟩,⟨(R u107 Z2270 107),Z7576,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z984 u81 81),(R (R Z4884 u8 8) u72 72),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u95 Z1653 95),Z6422,(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7783,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3298⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3675,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1125,Z5267,Z1125,Z1125⟩,⟨(R Z1968 u6 6),Z6879,(R Z1968 u6 6),(R Z1968 u6 6)⟩,Z2764⟩,⟨⟨(R Z324 u8 8),Z3875,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1232,(R (R Z5515 u26 26) u90 90),Z1232,Z1232⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7428,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2873⟩,⟨⟨Z615,(R (R Z4814 u8 8) u72 72),Z615,Z615⟩,⟨(R u95 Z1507 95),Z5738,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2320 109),Z7622,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z1001,Z4942,Z1001,Z1001⟩,⟨Z1772,Z6486,Z1772,Z1772⟩,⟨(R u113 Z2554 113),Z7839,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1152,Z5330,Z1152,Z1152⟩,⟨Z2006,Z7113,Z2006,Z2006⟩,Z2807⟩,⟨⟨(R u1 Z414 1),(R (R Z4739 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5590 u26 26) u90 90),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2204,Z7460,Z2204,Z2204⟩,Z2890⟩,⟨⟨Z724,(R (R (R (R Z4833 u8 8) u26 26) u72 72) u90 90),Z724,Z724⟩,⟨(R u95 Z1604 95),Z5865,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u109 Z2356 109),Z7657,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u62 Z3183 62)⟩,⟨⟨Z1023,(R (R Z4983 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1840,Z6599,Z1840,Z1840⟩,(R u113 Z2604 113),Z3489⟩⟩,⟨⟨⟨Z181,Z3793,Z181,Z181⟩,⟨(R u95 Z1182 95),Z5375,(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2047,Z7172,Z2047,Z2047⟩,Z2837⟩,⟨⟨(R u78 Z503 78),(R (R Z4775 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u95 Z1397 95),(R (R Z5616 u26 26) u90 90),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2237 107),Z7533,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z4859 u8 8) u72 72),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u95 Z1620 95),Z6316,(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨Z2456,Z7739,Z2456,Z2456⟩,(R u62 (R u60 Z3265 60) 62)⟩,⟨⟨Z1039,Z5042,Z1039,Z1039⟩,⟨Z1870,Z6783,Z1870,Z1870⟩,Z2666,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1097,(R (R Z5239 u26 26) u90 90),Z1097,Z1097⟩,⟨(R u109 Z1924 109),Z6845,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1212,(R (R Z5438 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2081,Z7408,Z2081,Z2081⟩,Z2859⟩,⟨⟨Z579,(R (R (R (R Z4800 u8 8) u26 26) u72 72) u90 90),Z579,Z579⟩,⟨(R Z1464 u124 124),Z5659,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2277 107),Z7592,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u60 Z3070 60)⟩,⟨⟨Z989,(R (R Z4893 u8 8) u72 72),Z989,Z989⟩,⟨(R u95 Z1660 95),Z6438,(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨(R u49 Z2525 49),Z7787,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨Z88,Z3684,Z88,Z88⟩,⟨(R u70 Z1131 70),Z5271,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1976 70),Z7044,(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R Z2782 u126 126)⟩,⟨⟨Z342,Z3880,Z342,Z342⟩,⟨Z1240,Z5532,Z1240,Z1240⟩,⟨Z2155,Z7432,Z2155,Z2155⟩,Z2878⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4818 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u62 Z1528 62),Z5764,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u109 Z2324 109),Z7628,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1005,Z4947,Z1005,Z1005⟩,⟨(R Z1779 u97 97),Z6574,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u113 Z2558 113),Z7846,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z5336,Z1160,Z1160⟩,⟨Z2021,Z7128,Z2021,Z2021⟩,Z2813⟩,⟨⟨Z459,(R (R Z4743 u8 8) u72 72),Z459,Z459⟩,⟨Z1362,(R (R Z5594 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u43 Z2213 43),Z7480,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z772 u80 80),(R (R Z4840 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1608 95),Z5996,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7680,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3234 u31 31)⟩,⟨⟨Z1027,(R (R Z4987 u26 26) u90 90),Z1027,Z1027⟩,⟨Z1849,Z6698,Z1849,Z1849⟩,(R u113 Z2617 113),Z3496⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3800,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1186,Z5384,Z1186,Z1186⟩,⟨Z2051,Z7234,Z2051,Z2051⟩,Z2841⟩,⟨⟨(R u43 Z521 43),(R (R Z4780 u8 8) u72 72),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1418,(R (R Z5621 u26 26) u90 90),Z1418,Z1418⟩,⟨(R u107 Z2241 107),Z7537,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z4864 u8 8) u72 72),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u95 Z1624 95),Z6346,(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R Z2485 u80 80),Z7761,(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u60 Z3269 60)⟩,⟨⟨(R Z1063 u17 17),Z5194,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1876,Z6790,Z1876,Z1876⟩,(R Z2675 u124 124),Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1070,Z5203,Z1070,Z1070⟩,⟨Z1882,Z6803,Z1882,Z1882⟩,(R Z2680 u124 124)⟩,⟨⟨(R u1 Z206 1),Z3817,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u95 Z1191 95),Z5402,(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2060,Z7258,Z2060,Z2060⟩,Z2846⟩,⟨⟨(R u107 Z547 107),(R (R Z4787 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 Z1431 60),(R (R Z5632 u26 26) u90 90),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2246 43),Z7566,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z959 u17 17),(R (R Z4871 u8 8) u72 72),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u16 Z1639 16),Z6386,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7768,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R u62 (R u60 Z3276 60) 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,(R (R Z5246 u26 26) u90 90),Z1106,Z1106⟩,⟨Z1943,Z6852,Z1943,Z1943⟩,Z2734⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3862,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1223,Z5460,Z1223,Z1223⟩,⟨Z2092,Z7418,Z2092,Z2092⟩,Z2866⟩,⟨⟨Z599,(R (R Z4805 u8 8) u72 72),Z599,Z599⟩,⟨(R Z1490 u31 31),Z5693,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 Z2309 45),Z7599,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u60 Z3076 60)⟩,⟨⟨Z994,(R (R Z4924 u26 26) u90 90),Z994,Z994⟩,⟨Z1731,Z6458,Z1731,Z1731⟩,⟨(R u49 Z2531 49),Z7792,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u70 Z1138 70),Z5293,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u70 Z1984 70),Z7091,(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2787⟩,⟨⟨(R Z348 u72 72),Z3885,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1251 u72 72),Z5546,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2178,Z7449,Z2178,Z2178⟩,Z2883⟩,⟨⟨(R u109 Z659 109),(R (R (R (R Z4826 u8 8) u26 26) u72 72) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u78 Z1559 78),Z5791,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2329,Z7648,Z2329,Z2329⟩,(R u62 Z3171 62)⟩,⟨⟨Z1016,Z4960,Z1016,Z1016⟩,⟨(R u43 Z1792 43),Z6586,(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2578 49),Z3418⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3760,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1175,(R (R Z5345 u26 26) u90 90),Z1175,Z1175⟩,⟨Z2029,Z7141,Z2029,Z2029⟩,Z2821⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4750 u8 8) u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1385 u31 31),(R (R Z5607 u26 26) u90 90),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2228 107),Z7492,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2946⟩,⟨⟨Z883,(R (R Z4848 u8 8) u72 72),Z883,Z883⟩,⟨(R u95 Z1613 95),Z6182,(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7687,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u95 Z3244 95)⟩,⟨⟨Z1032,Z5013,Z1032,Z1032⟩,⟨Z1858,Z6738,Z1858,Z1858⟩,(R u60 Z2645 60),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3601,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1089 u81 81),Z5225,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1887,Z6814,Z1887,Z1887⟩,(R u49 Z2694 49)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3823,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1197,(R (R Z5418 u26 26) u90 90),Z1197,Z1197⟩,⟨(R Z2072 u8 8),Z7264,(R Z2072 u8 8),(R Z2072 u8 8)⟩,Z2850⟩,⟨⟨(R u107 Z556 107),(R (R Z4791 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1444,(R (R Z5639 u26 26) u90 90),Z1444,Z1444⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7573,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u60 Z3054 60)⟩,⟨⟨Z968,(R (R Z4878 u8 8) u72 72),Z968,Z968⟩,⟨(R u16 Z1645 16),Z6410,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2511 113),Z7780,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u60 Z3281 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1119 u6 6),Z5259,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1964,Z6874,Z1964,Z1964⟩,(R u62 Z2754 62)⟩,⟨⟨Z320,Z3868,Z320,Z320⟩,⟨(R Z1227 u8 8),Z5499,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2100 u72 72),Z7422,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2870⟩,⟨⟨(R Z612 u80 80),(R (R Z4809 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u95 Z1503 95),Z5710,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u109 Z2315 109),Z7603,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z998,Z4938,Z998,Z998⟩,⟨(R Z1756 u33 33),Z6474,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u113 Z2551 113),Z7796,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z5302,Z1148,Z1148⟩,⟨(R u70 Z1989 70),Z7108,(R u70 Z1989 70),(R u70 Z1989 70)⟩,Z2796⟩,⟨⟨Z352,(R (R Z4736 u8 8) u72 72),Z352,Z352⟩,⟨(R (R Z1279 u17 17) u26 26),Z5577,(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2201,Z7457,Z2201,Z2201⟩,Z2887⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R (R (R Z4830 u8 8) u26 26) u72 72) u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u95 Z1601 95),Z5831,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u45 Z2334 45),Z7654,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u62 Z3180 62)⟩,⟨⟨Z1020,(R (R Z4980 u26 26) u90 90),Z1020,Z1020⟩,⟨(R u107 Z1819 107),Z6594,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2591 49),Z3460⟩⟩,⟨⟨⟨Z175,Z3767,Z175,Z175⟩,⟨(R u95 Z1179 95),(R (R Z5351 u26 26) u90 90),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z2043,Z7163,Z2043,Z2043⟩,Z2834⟩,⟨⟨(R u78 Z496 78),(R (R Z4772 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u95 Z1393 95),(R (R Z5611 u26 26) u90 90),(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨(R u107 Z2233 107),Z7526,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R Z4854 u8 8) u72 72),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨(R u95 Z1617 95),Z6302,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7736,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u95 Z3255 95)⟩,⟨⟨Z1036,Z5028,Z1036,Z1036⟩,⟨Z1864,Z6779,Z1864,Z1864⟩,Z2660,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1094 u81 81),(R (R Z5236 u26 26) u90 90),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u45 Z1899 45),Z6839,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z231 65),Z3828,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1206,(R (R Z5434 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2077,Z7401,Z2077,Z2077⟩,Z2855⟩,⟨⟨Z568,(R (R Z4795 u8 8) u72 72),Z568,Z568⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5649 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2272 107),Z7577,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u60 Z3063 60)⟩,⟨⟨(R Z985 u81 81),(R (R Z4885 u8 8) u72 72),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u95 Z1655 95),Z6426,(R u95 Z1655 95),(R u95 Z1655 95)⟩,⟨Z2522,Z7784,Z2522,Z2522⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u70 Z1127 70),Z5268,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1969 u6 6),Z6880,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2772⟩,⟨⟨(R Z325 u8 8),Z3876,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1234,(R (R Z5516 u26 26) u90 90),Z1234,Z1234⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7429,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2875⟩,⟨⟨(R Z616 u80 80),(R (R Z4815 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1517,Z5739,Z1517,Z1517⟩,⟨(R u109 Z2321 109),Z7623,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1002,Z4943,Z1002,Z1002⟩,⟨Z1774,Z6490,Z1774,Z1774⟩,⟨(R u113 Z2555 113),Z7843,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,Z5332,Z1154,Z1154⟩,⟨Z2017,Z7114,Z2017,Z2017⟩,Z2808⟩,⟨⟨(R u65 Z440 65),(R (R Z4740 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z5591 u26 26) u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2206,Z7475,Z2206,Z2206⟩,Z2891⟩,⟨⟨(R Z750 u31 31),(R (R (R (R Z4834 u8 8) u26 26) u72 72) u90 90),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u95 Z1605 95),Z5903,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u109 Z2357 109),Z7658,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u62 Z3184 62)⟩,⟨⟨Z1024,(R (R Z4984 u26 26) u90 90),Z1024,Z1024⟩,⟨Z1841,Z6600,Z1841,Z1841⟩,(R u113 Z2605 113),Z3491⟩⟩,⟨⟨⟨Z182,Z3794,Z182,Z182⟩,⟨(R u95 Z1183 95),Z5377,(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z2048,Z7193,Z2048,Z2048⟩,Z2838⟩,⟨⟨(R Z509 u90 90),(R (R Z4776 u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u95 Z1404 95),(R (R Z5618 u26 26) u90 90),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u107 Z2238 107),Z7534,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z4860 u8 8) u72 72),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u95 Z1621 95),Z6330,(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨Z2482,Z7740,Z2482,Z2482⟩,(R u62 Z3266 62)⟩,⟨⟨Z1040,Z5043,Z1040,Z1040⟩,⟨Z1873,Z6784,Z1873,Z1873⟩,Z2667,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1099,(R (R Z5240 u26 26) u90 90),Z1099,Z1099⟩,⟨(R u109 Z1925 109),Z6847,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z239 65),Z3858,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1214,(R (R Z5439 u26 26) u90 90),Z1214,Z1214⟩,⟨Z2083,Z7411,Z2083,Z2083⟩,Z2860⟩,⟨⟨(R u16 Z582 16),(R (R Z4801 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5665,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R Z2294 u124 124),Z7593,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u60 Z3071 60)⟩,⟨⟨Z990,(R (R Z4894 u8 8) u72 72),Z990,Z990⟩,⟨Z1662,Z6442,Z1662,Z1662⟩,⟨(R u49 Z2526 49),Z7788,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u70 Z1133 70),Z5281,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u70 Z1979 70),Z7070,(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2783⟩,⟨⟨Z343,Z3881,Z343,Z343⟩,⟨Z1242,Z5542,Z1242,Z1242⟩,⟨Z2170,Z7433,Z2170,Z2170⟩,Z2879⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4819 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u62 Z1534 62),Z5773,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u109 Z2325 109),Z7629,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1006,(R (R Z4953 u26 26) u90 90),Z1006,Z1006⟩,⟨(R Z1780 u97 97),Z6576,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨Z2574,Z7848,Z2574,Z2574⟩,Z3385⟩⟩,⟨⟨⟨Z139,Z3739,Z139,Z139⟩,⟨Z1161,Z5339,Z1161,Z1161⟩,⟨Z2022,Z7130,Z2022,Z2022⟩,Z2815⟩,⟨⟨Z463,(R (R Z4744 u8 8) u72 72),Z463,Z463⟩,⟨Z1368,(R (R Z5597 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u43 Z2222 43),Z7484,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z783 16),(R (R Z4841 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u95 Z1609 95),Z6118,(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7681,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3235 u31 31)⟩,⟨⟨Z1028,(R (R Z4990 u26 26) u90 90),Z1028,Z1028⟩,⟨Z1850,Z6700,Z1850,Z1850⟩,Z2626,Z3498⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3810,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1187,Z5389,Z1187,Z1187⟩,⟨Z2052,Z7235,Z2052,Z2052⟩,Z2842⟩,⟨⟨(R u43 Z522 43),(R (R Z4783 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u60 Z1420 60),(R (R Z5624 u26 26) u90 90),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,Z7538,Z2242,Z2242⟩,(R u43 Z3015 43)⟩,⟨⟨Z936,(R (R Z4867 u8 8) u72 72),Z936,Z936⟩,⟨Z1625,Z6348,Z1625,Z1625⟩,⟨(R Z2486 u80 80),Z7762,(R Z2486 u80 80),(R Z2486 u80 80)⟩,(R u60 Z3270 60)⟩,⟨⟨(R Z1064 u17 17),(R (R Z5195 u26 26) u90 90),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1877,Z6796,Z1877,Z1877⟩,(R Z2676 u124 124),Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1076,Z5204,Z1076,Z1076⟩,⟨Z1883,Z6806,Z1883,Z1883⟩,Z2681⟩,⟨⟨(R u1 Z207 1),Z3818,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u95 Z1192 95),Z5403,(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2061,Z7259,Z2061,Z2061⟩,Z2847⟩,⟨⟨(R u107 Z548 107),(R (R Z4788 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u60 Z1432 60),(R (R Z5633 u26 26) u90 90),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2247 43),Z7568,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z960 u17 17),(R (R Z4872 u8 8) u72 72),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u16 Z1642 16),Z6402,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2506 113),Z7776,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u62 (R u60 Z3277 60) 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3653,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1108,Z5249,Z1108,Z1108⟩,⟨Z1949,Z6853,Z1949,Z1949⟩,(R u62 Z2748 62)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3863,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1224 u8 8),Z5483,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2097 u72 72),Z7419,(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2867⟩,⟨⟨Z605,(R (R Z4806 u8 8) u72 72),Z605,Z605⟩,⟨(R u95 Z1493 95),Z5694,(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u45 Z2310 45),Z7600,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u60 Z3077 60)⟩,⟨⟨Z995,Z4928,Z995,Z995⟩,⟨Z1742,Z6460,Z1742,Z1742⟩,⟨(R u49 Z2532 49),Z7793,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u70 Z1140 70),Z5294,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u70 Z1985 70),Z7095,(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2790⟩,⟨⟨(R Z349 u72 72),Z3886,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1252 u72 72),Z5547,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2179,Z7454,Z2179,Z2179⟩,Z2884⟩,⟨⟨(R u109 Z660 109),(R (R (R (R Z4827 u8 8) u26 26) u72 72) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5792,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2330 45),Z7650,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u62 Z3173 62)⟩,⟨⟨Z1017,Z4962,Z1017,Z1017⟩,⟨(R u43 Z1793 43),Z6587,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u49 Z2579 49),Z3432⟩⟩,⟨⟨⟨Z165,Z3762,Z165,Z165⟩,⟨(R u95 Z1176 95),(R (R Z5346 u26 26) u90 90),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z2032,Z7142,Z2032,Z2032⟩,Z2822⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4768 u8 8) u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u95 Z1387 95),(R (R Z5608 u26 26) u90 90),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨(R u107 Z2229 107),Z7503,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨(R (R Z904 u17 17) u26 26),(R (R Z4850 u8 8) u72 72),(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨(R u95 Z1614 95),Z6186,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7704,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u95 Z3246 95)⟩,⟨⟨Z1033,Z5017,Z1033,Z1033⟩,⟨Z1859,Z6739,Z1859,Z1859⟩,(R u60 Z2646 60),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1090 u81 81),Z5226,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1888,Z6820,Z1888,Z1888⟩,(R u49 Z2700 49)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3825,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1201,Z5422,Z1201,Z1201⟩,⟨(R Z2074 u8 8),Z7288,(R Z2074 u8 8),(R Z2074 u8 8)⟩,Z2851⟩,⟨⟨(R u107 Z557 107),(R (R Z4792 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1445,(R (R Z5642 u26 26) u90 90),Z1445,Z1445⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7574,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u60 Z3057 60)⟩,⟨⟨Z970,(R (R Z4879 u8 8) u72 72),Z970,Z970⟩,⟨(R Z1647 u31 31),Z6414,(R Z1647 u31 31),(R Z1647 u31 31)⟩,⟨(R u113 Z2512 113),Z7781,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u60 Z3282 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3671,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1122,Z5260,Z1122,Z1122⟩,⟨(R Z1965 u6 6),Z6875,(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2757⟩,⟨⟨(R Z321 u8 8),Z3873,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1228,Z5505,Z1228,Z1228⟩,⟨(R Z2101 u72 72),Z7424,(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z2871⟩,⟨⟨(R Z613 u80 80),(R (R Z4812 u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u95 Z1505 95),Z5724,(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u109 Z2316 109),Z7604,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z999,(R (R Z4939 u26 26) u90 90),Z999,Z999⟩,⟨Z1768,Z6478,Z1768,Z1768⟩,⟨(R u113 Z2552 113),Z7825,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1149,Z5306,Z1149,Z1149⟩,⟨Z1990,Z7109,Z1990,Z1990⟩,Z2797⟩,⟨⟨Z406,(R (R Z4737 u8 8) u72 72),Z406,Z406⟩,⟨(R (R Z1301 u81 81) u90 90),Z5580,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2202,Z7458,Z2202,Z2202⟩,Z2888⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R (R Z4831 u8 8) u26 26) u72 72) u90 90),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u95 Z1602 95),Z5856,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7655,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,(R u62 Z3181 62)⟩,⟨⟨Z1021,(R (R Z4981 u26 26) u90 90),Z1021,Z1021⟩,⟨(R u107 Z1828 107),Z6597,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2602 113),Z3463⟩⟩,⟨⟨⟨Z176,Z3769,Z176,Z176⟩,⟨Z1180,Z5358,Z1180,Z1180⟩,⟨Z2044,Z7165,Z2044,Z2044⟩,Z2835⟩,⟨⟨(R u78 Z498 78),(R (R Z4773 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1394,(R (R Z5612 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u107 Z2234 107),Z7527,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R Z4855 u8 8) u72 72),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R u95 Z1618 95),Z6304,(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨Z2435,Z7737,Z2435,Z2435⟩,Z3258⟩,⟨⟨Z1037,Z5032,Z1037,Z1037⟩,⟨Z1866,Z6780,Z1866,Z1866⟩,Z2661,Z3525⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3619,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1095,(R (R Z5237 u26 26) u90 90),Z1095,Z1095⟩,⟨(R Z1913 u33 33),Z6843,(R Z1913 u33 33),(R Z1913 u33 33)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1208,(R (R Z5435 u26 26) u90 90),Z1208,Z1208⟩,⟨Z2078,Z7402,Z2078,Z2078⟩,Z2856⟩,⟨⟨(R u16 Z576 16),(R (R Z4798 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5655,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2273 107),Z7579,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u60 Z3065 60)⟩,⟨⟨(R Z986 u81 81),(R (R Z4888 u8 8) u72 72),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u95 Z1656 95),Z6430,(R u95 Z1656 95),(R u95 Z1656 95)⟩,⟨(R u49 Z2523 49),Z7785,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z5269,Z1128,Z1128⟩,⟨Z1970,Z6883,Z1970,Z1970⟩,Z2773⟩,⟨⟨Z340,Z3877,Z340,Z340⟩,⟨Z1236,(R (R Z5517 u26 26) u90 90),Z1236,Z1236⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7430,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2876⟩,⟨⟨(R Z617 u80 80),(R (R Z4816 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1519,Z5749,Z1519,Z1519⟩,⟨(R u109 Z2322 109),Z7625,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1003,Z4945,Z1003,Z1003⟩,⟨Z1775,Z6492,Z1775,Z1775⟩,⟨(R u113 Z2556 113),Z7844,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,Z5333,Z1155,Z1155⟩,⟨Z2018,Z7115,Z2018,Z2018⟩,Z2809⟩,⟨⟨(R u65 Z446 65),(R (R Z4741 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1306 u81 81),(R (R Z5592 u26 26) u90 90),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u43 Z2211 43),Z7478,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2892⟩,⟨⟨(R u95 Z764 95),(R (R (R (R Z4837 u8 8) u26 26) u72 72) u90 90),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1606 95),Z5978,(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7659,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3211⟩,⟨⟨Z1025,(R (R Z4985 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1843,Z6649,Z1843,Z1843⟩,(R u113 Z2614 113),Z3493⟩⟩,⟨⟨⟨Z187,Z3795,Z187,Z187⟩,⟨Z1184,Z5378,Z1184,Z1184⟩,⟨Z2049,Z7229,Z2049,Z2049⟩,Z2839⟩,⟨⟨Z512,(R (R Z4777 u8 8) u72 72),Z512,Z512⟩,⟨Z1410,(R (R Z5619 u26 26) u90 90),Z1410,Z1410⟩,⟨(R u107 Z2239 107),Z7535,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2999⟩,⟨⟨(R Z932 u81 81),(R (R Z4861 u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u95 Z1622 95),Z6334,(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨(R Z2483 u80 80),Z7752,(R Z2483 u80 80),(R Z2483 u80 80)⟩,(R u62 Z3267 62)⟩,⟨⟨Z1041,Z5046,Z1041,Z1041⟩,⟨Z1874,Z6788,Z1874,Z1874⟩,Z2670,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1100,(R (R Z5241 u26 26) u90 90),Z1100,Z1100⟩,⟨(R u109 Z1930 109),Z6849,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2725 113)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3859,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1216,(R (R Z5442 u26 26) u90 90),Z1216,Z1216⟩,⟨Z2086,Z7413,Z2086,Z2086⟩,Z2861⟩,⟨⟨Z589,(R (R Z4802 u8 8) u72 72),Z589,Z589⟩,⟨Z1466,Z5679,Z1466,Z1466⟩,⟨(R u45 Z2297 45),Z7595,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u60 Z3073 60)⟩,⟨⟨Z991,(R (R Z4897 u8 8) u72 72),Z991,Z991⟩,⟨Z1664,Z6446,Z1664,Z1664⟩,⟨(R u49 Z2528 49),Z7789,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1134,Z5284,Z1134,Z1134⟩,⟨Z1980,Z7073,Z1980,Z1980⟩,(R Z2784 u126 126)⟩,⟨⟨Z344,Z3882,Z344,Z344⟩,⟨Z1245,Z5543,Z1245,Z1245⟩,⟨Z2175,Z7435,Z2175,Z2175⟩,Z2880⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4821 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5779,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2326 109),Z7632,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3153 u126 126)⟩,⟨⟨Z1007,Z4955,Z1007,Z1007⟩,⟨(R Z1781 u97 97),Z6582,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨Z2575,Z7849,Z2575,Z2575⟩,Z3388⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨Z1164,(R (R Z5341 u26 26) u90 90),Z1164,Z1164⟩,⟨Z2023,Z7136,Z2023,Z2023⟩,Z2816⟩,⟨⟨Z474,(R (R Z4745 u8 8) u72 72),Z474,Z474⟩,⟨Z1369,(R (R Z5602 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u43 Z2225 43),Z7485,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u16 Z784 16),(R (R Z4842 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u95 Z1610 95),Z6122,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7683,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3236 u31 31)⟩,⟨⟨Z1029,Z4997,Z1029,Z1029⟩,⟨Z1851,Z6709,Z1851,Z1851⟩,Z2628,Z3500⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3811,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u95 Z1188 95),Z5392,(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2054,Z7236,Z2054,Z2054⟩,Z2843⟩,⟨⟨(R u43 Z531 43),(R (R Z4784 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1421,(R (R Z5626 u26 26) u90 90),Z1421,Z1421⟩,⟨(R u43 Z2243 43),Z7557,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3018 43)⟩,⟨⟨Z941,(R (R Z4868 u8 8) u72 72),Z941,Z941⟩,⟨Z1636,Z6350,Z1636,Z1636⟩,⟨(R u49 Z2490 49),Z7764,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u60 Z3271 60)⟩,⟨⟨(R Z1065 u17 17),Z5198,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1879,Z6797,Z1879,Z1879⟩,Z2677,Z3572⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31939 ok31939)
