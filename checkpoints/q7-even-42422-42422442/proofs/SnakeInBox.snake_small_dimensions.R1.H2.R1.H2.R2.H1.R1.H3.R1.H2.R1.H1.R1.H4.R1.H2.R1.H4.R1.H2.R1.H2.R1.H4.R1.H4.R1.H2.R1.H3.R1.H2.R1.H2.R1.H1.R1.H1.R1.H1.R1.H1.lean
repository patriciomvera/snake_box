import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29940 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (node (lf 3959660571) (lf 783705503086903312) (lf 3959660571) (lf 3959660571)) (node (lf 34638576115755) (lf 810742499248603180) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 5239505895649074839560) (lf 761883) (lf 761883))) (node (node (lf 40134926082057) (lf 3227955) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360903) (lf 83571205537816) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 1116991671687970868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 81373390077966) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365067) (lf 3375457) (lf 87420906365067) (lf 87420906365067)) (node (lf 1433647) (lf 900815587817930780) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 954873077803057216) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 1062942981286101034) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013756563) (lf 1008913529518686238) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 8264979101420431556638) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229187940496) (lf 1004399483054063624) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1117027414004367540) (lf 130853695766576) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551960982613777399822) (lf 783705508321542160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227823600260169882) (lf 11543740460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 6125057697579801018376) (lf 2056395) (lf 2056395))) (node (node (lf 2885804043) (lf 3522875) (lf 2885804043) (lf 2885804043)) (node (lf 57727112224777) (lf 9150422813661565763608) (lf 57727112224777) (lf 57727112224777)) (node (lf 4899528711) (lf 102266795671606) (lf 4899528711) (lf 4899528711)) (node (lf 7852630117) (lf 114358739402766) (lf 7852630117) (lf 7852630117))) (node (node (lf 7600842271574514024582) (lf 3309933) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026049810447) (lf 109955995140124) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707854109071898083468) (lf 123153624596544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590572) (lf 1098992669026058320) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117110136283269) (lf 98966985769012) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929043885775664726162) (lf 116558836432926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 950349691261059092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372063017957968363702) (lf 130855037943876) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 10000375941) (lf 10000375941)) (node (lf 123705863954585) (lf 79173159223312) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823216705567) (lf 9150422825756193669166) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832804045) (lf 130851011411976) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217674763) (lf 3424585) (lf 42334217674763) (lf 42334217674763)) (node (lf 6862972516324592599178) (lf 123155503644696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128106595147973) (lf 8265096208204882935862) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 90169885884436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79724190736521) (lf 3375485) (lf 79724190736521) (lf 79724190736521)) (node (lf 96218744414351) (lf 14227767324) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 116561923440716) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485231) (lf 127554355527716) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893319) (lf 123158389325888) (lf 10268893319) (lf 10268893319)) (node (lf 12148056213) (lf 1008906378532012072) (lf 12148056213) (lf 12148056213)) (node (lf 1728711) (lf 1004399484933111844) (lf 1728711) (lf 1728711)) (lf 17114816699))) (node (node (node (lf 10134610055) (lf 3211559) (lf 10134610055) (lf 10134610055)) (node (lf 88253503491431971867082756) (lf 837753097467166744) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019321196298414) (lf 9371954891426951331886) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1013431976714764448) (lf 8707601870102859120652) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 112711552835717) (lf 3391829) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 10603446300) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 900822188377571386) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 11007164452) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97317584773257) (lf 13087473688) (lf 97317584773257) (lf 97317584773257)) (node (lf 35737416622125) (lf 95668115193886) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395921) (lf 1008922873085821012) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 134151559610406) (lf 2007157) (lf 2007157))) (node (node (lf 88520954929289) (lf 123158389555296) (lf 88520954929289) (lf 88520954929289)) (node (lf 16577454263) (lf 113258019799080) (lf 16577454263) (lf 16577454263)) (node (lf 8120901705) (lf 12751364158) (lf 8120901705) (lf 8120901705)) (lf 1148555359906676926)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 12550660251) (lf 6862900443329807499280) (lf 12550660251) (lf 12550660251)) (node (lf 11585104751532957843482) (lf 7822257251347178405932) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 614427) (lf 720654014831771656) (lf 614427) (lf 614427))) (node (node (lf 110511187370119) (lf 3375413) (lf 110511187370119) (lf 110511187370119)) (node (lf 1035927981531652258) (lf 94568200896536) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377215173) (lf 113261777895476) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 855771899660582926) (lf 1892515) (lf 1892515))) (node (node (lf 113809185431687) (lf 3490145) (lf 113809185431687) (lf 113809185431687)) (node (lf 61026184060971) (lf 11677319196) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323589) (lf 1144026463994478656) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 12751994942) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 13087522846) (lf 46731190542357) (lf 46731190542357)) (node (lf 32439284441139) (lf 9371783745845017919518) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728707) (lf 14966390792) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 129754318340146) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483101701) (lf 3522833) (lf 2483101701) (lf 2483101701)) (node (lf 105014166282395) (lf 6863008529720864587792) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356244511) (lf 98967723868206) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810525) (lf 6494001586253917896712) (lf 1810525) (lf 1810525))) (node (node (lf 11476770955) (lf 3440961) (lf 11476770955) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 954846689523925016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503843527) (lf 900819985864589366) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 134149948997646) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898509) (lf 3342703) (lf 44531361898509) (lf 44531361898509)) (node (lf 61027123585039) (lf 524316) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028331806735) (lf 136347764326464) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307497500845) (lf 91270471270436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087049461892) (lf 100066497396790) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 29140480991253) (lf 9150593953745941037086) (lf 29140480991253) (lf 29140480991253)) (node (lf 974937) (lf 116009886548010) (lf 974937) (lf 974937)) (node (lf 16712130805) (lf 129757942218856) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 13221666949) (lf 13221666949)) (node (lf 123156108132504) (lf 927820696397660176) (lf 123156108132504) (lf 123156108132504)) (node (lf 69823216607263) (lf 927837185984954414) (lf 69823216607263) (lf 69823216607263)) (node (lf 1040479) (lf 78074720927756) (lf 1040479) (lf 1040479))) (node (node (lf 42334217707533) (lf 3391821) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633913991695749628042) (lf 10201563160) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107132035269) (lf 9150593966940080570422) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 96766955749396) (lf 7449927719) (lf 7449927719))) (node (node (lf 88520417992841) (lf 3539325) (lf 88520417992841) (lf 88520417992841)) (node (lf 131403384971407) (lf 16643981340) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 13691224140) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712696983758) (lf 6494019617145101828134) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546503) (lf 139648916504640) (lf 10671546503) (lf 10671546503)) (node (lf 1098977826827436180) (lf 12482723880) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023647) (lf 1044957720103157796) (lf 2023647) (lf 2023647)) (lf 68727732084845))) (node (node (node (lf 13356032135) (lf 3326247) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499013) (lf 6420178589958019465240) (lf 99517413499013) (lf 99517413499013)) (node (lf 9371806279240076607646) (lf 1116988373421981742) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 876645) (lf 8707628891700623392780) (lf 876645) (lf 876645))) (node (node (lf 918828891447050372) (lf 3539285) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739125925) (lf 109955994943516) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 8265096210403906191418) (lf 13758980235) (lf 13758980235)) (node (lf 13282196222757233557544) (lf 1062939682751217700) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 6493974569610265067656) (lf 112161125400604) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35737416622097) (lf 8264952079822667284510) (lf 35737416622097) (lf 35737416622097)) (node (lf 123709085573325) (lf 1117009264142909524) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727329169461) (lf 104465013653546) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10805780629) (lf 1597564) (lf 10805780629) (lf 10805780629)) (node (lf 135802505322663) (lf 123153624596520) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 14966980688) (lf 14564368585) (lf 14564368585)) (lf 8523849825)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 1279038238836817932) (lf 837748699420753936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 138001528610987) (lf 109962706092076) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810643) (lf 81372987424776) (lf 1810643) (lf 1810643))) (node (node (lf 7379382255801213173892) (lf 3522869) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 8264952076524132401176) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 1008905280899776564) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 6494001589552452780046) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911371) (lf 3309923) (lf 96217938911371) (lf 96217938911371)) (node (lf 34637904994319) (lf 1008906378532012060) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960629957) (lf 1117005965339246656) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 15839002732) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840614172431630340) (lf 95662008287272) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92487031319405306755432466) (lf 10603724830) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 1004399483456716814) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 114361960628286) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 4630618117) (lf 4630618117)) (node (lf 105014032031887) (lf 9371765723749927010320) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823350956087) (lf 100067235512366) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 96766150443016) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624270987) (lf 3178821) (lf 13624270987) (lf 13624270987)) (node (lf 90068884532267569981440010) (lf 109961363914776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 1008906378532094006) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 765699907515662356) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175837705) (lf 3277173) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403519221931) (lf 954873077803057180) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929465358) (lf 116561655005256) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833036972) (lf 8707628904894762926116) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1677910023) (lf 13087719478) (lf 1677910023) (lf 1677910023)) (node (lf 1387137825643986964) (lf 139648580960286) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 778263) (lf 1310815) (lf 778263) (lf 778263)) (node (lf 16712016089) (lf 134156257230956) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 1006706695) (lf 1006706695)) (node (lf 319523) (lf 1008885489690476560) (lf 319523) (lf 319523)) (node (lf 105015911243935) (lf 95665833639982) (lf 105015911243935) (lf 105015911243935)) (node (lf 2089183) (lf 747685508469276684) (lf 2089183) (lf 2089183))) (node (node (lf 81000834017446539126980612) (lf 3359055) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416811) (lf 86864103194652) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668971721) (lf 139650191573046) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 107762072190996) (lf 15638257831) (lf 15638257831))) (node (node (lf 114909770817679) (lf 10939924496) (lf 114909770817679) (lf 114909770817679)) (node (lf 131404458745999) (lf 86865713889310) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 1144026463994871884) (lf 1712209) (lf 1712209)) (node (lf 1144045712428351662) (lf 8560081975002093977638) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1253401) (lf 13825761358) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578662) (lf 116553870213160) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002143725928598) (lf 1004407181648838694) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523800687))) (node (node (node (lf 40133315338247) (lf 3309867) (lf 40133315338247) (lf 40133315338247)) (node (lf 1026915284114751620) (lf 8264852997332330070040) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 837768491032854580) (lf 614467) (lf 614467)) (node (lf 942187) (lf 104463000387596) (lf 942187) (lf 942187))) (node (node (lf 43431850270727) (lf 3539287) (lf 43431850270727) (lf 43431850270727)) (node (lf 130304007577741) (lf 327708) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 9150593969139103825978) (lf 59928551710789) (lf 59928551710789)) (node (lf 136355080093924) (lf 882796797167697958) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7674638256168252833928) (lf 1597468) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416572945) (lf 6863008537417445982238) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573265) (lf 1144037459111149664) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905641320661) (lf 129753781469226) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 119307817394313) (lf 139648916504700) (lf 119307817394313) (lf 119307817394313)) (node (lf 16711606425) (lf 17046683688) (lf 16711606425) (lf 16711606425)) (node (lf 16711950553) (lf 15839518828) (lf 16711950553) (lf 16711950553)) (lf 8523620417)))) (node (node (node (node (lf 1335435) (lf 3293453) (lf 1335435) (lf 1335435)) (node (lf 1279072873654419468) (lf 94567664025616) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1126004372998078634) (lf 116559775957036) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2056415) (lf 10738532360) (lf 2056415) (lf 2056415))) (node (node (lf 900803498022609028) (lf 3359035) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 57727649128487) (lf 100065759117336) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 1144013269855338548) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 96766553096206) (lf 7315726437) (lf 7315726437))) (node (node (lf 7600770206283894702214) (lf 3342697) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 25841409253391) (lf 954865381221548060) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 1117009263874179136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1098982773421408318) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 837765192699297838) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816619585683) (lf 109961766567966) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726246480931749908) (lf 1004407180038225934) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783987) (lf 134153170223166) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9463472261) (lf 3522841) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140627843104910) (lf 918813493921579024) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638576148527) (lf 7527109347266800336942) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241755165) (lf 107761266884616) (lf 6241755165) (lf 6241755165))) (node (node (lf 1155085) (lf 3293509) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 927825094444171288) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485877828) (lf 112162400469046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 936836693356052500) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389073414974177288) (lf 3424633) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015240155279) (lf 13690830876) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967751) (lf 13422788680) (lf 131405666967751) (lf 131405666967751)) (node (lf 13503584176538450182190) (lf 97867541135396) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3691241495) (lf 109962102112320) (lf 3691241495) (lf 3691241495)) (node (lf 12148170901) (lf 95661806960680) (lf 12148170901) (lf 12148170901)) (node (lf 1777875) (lf 129756533358700) (lf 1777875) (lf 1777875)) (lf 8389615675))) (node (node (node (lf 9597689991) (lf 3260709) (lf 9597689991) (lf 9597689991)) (node (lf 1368227) (lf 1116971880747565072) (lf 1368227) (lf 1368227)) (node (lf 140200551833775) (lf 954858786836348974) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709890896033) (lf 1062937482385784844) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 112711552835723) (lf 3490127) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055082509) (lf 918821190502694940) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 12482773050) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 130851816718356) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697043081) (lf 837759151089598488) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959783715651726) (lf 774706005648179230) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412361) (lf 13825441870) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 114360350015526) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056275853262856) (lf 116561319788628) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12282388647) (lf 8322023464) (lf 12282388647) (lf 12282388647)) (node (lf 8120901717) (lf 1004407182319927344) (lf 8120901717) (lf 8120901717)) (lf 140204578824383))) (node (node (node (lf 40133315338245) (lf 3211569) (lf 40133315338245) (lf 40133315338245)) (node (lf 30239724216359) (lf 83567179005976) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 927840484519837748) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 129751768203276) (lf 1892581) (lf 1892581))) (node (node (lf 43432789794823) (lf 3473755) (lf 43432789794823) (lf 43432789794823)) (node (lf 8707655931444491223180) (lf 837764092583575580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 139650460008506) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355080077512) (lf 1098969579281874982) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10134659219) (lf 837759151492251678) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132547092496) (lf 819742001921966110) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085524113) (lf 1144050653250683000) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905641074869) (lf 107763951239216) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269787) (lf 83572547584016) (lf 1269787) (lf 1269787)) (node (lf 136351657132184) (lf 7379508371979579588652) (lf 136351657132184) (lf 136351657132184)) (node (lf 16711884953) (lf 950373883335802942) (lf 16711884953) (lf 16711884953)) (lf 8120967233))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260675) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959676955) (lf 79169132396560) (lf 3959676955) (lf 3959676955)) (node (lf 11584834533905444192282) (lf 100067101294636) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 680011) (lf 720652915320127496) (lf 680011) (lf 680011))) (node (node (lf 79790579942186610048679940) (lf 3277107) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 6420241640352802766872) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 98964368523316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 738678309348737038) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387275) (lf 3408225) (lf 96216999387275) (lf 96216999387275)) (node (lf 26941189349415) (lf 918829986595848220) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 13422362688) (lf 114912724082829) (lf 114912724082829)) (node (lf 7181262891) (lf 1098971778305130538) (lf 7181262891) (lf 7181262891))) (node (node (lf 7748434236364146507923) (lf 10603487262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879694480) (lf 102265185058846) (lf 11879694480) (lf 11879694480)) (node (lf 1728595) (lf 9127485448) (lf 1728595) (lf 1728595)) (node (lf 1103514964915290292) (lf 134152230699056) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1089541) (lf 3408145) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777367054) (lf 98965710602256) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 139649520484396) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 6493992579054663139336) (lf 1663131) (lf 1663131))) (node (node (lf 5033517067) (lf 3350935) (lf 5033517067) (lf 5033517067)) (node (lf 57727649128457) (lf 837753101896597528) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 9150422830154240180278) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 127552879132686) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (node (lf 34637770711055) (lf 112155286831132) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 16643981376) (lf 1695823) (lf 1695823)) (node (lf 13429720636300764741676) (lf 1071986464424575084) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 810731505810817156) (lf 954870335466537012) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8929061900174174208146) (lf 9150539910550412492830) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002017000365523092) (lf 14161182740) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 134153572876356) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954577) (lf 109960827043856) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638307647519) (lf 837765196524503086) (lf 34638307647519) (lf 34638307647519)) (node (lf 123160135106764) (lf 134149546344456) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 15944059559941) (lf 3457353) (lf 15944059559941) (lf 15944059559941)) (node (lf 8633913991695816810658) (lf 9150593950447406153752) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 128107132035271) (lf 116560447045686) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 91269397528596) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992845) (lf 3391869) (lf 88520417992845) (lf 88520417992845)) (node (lf 131403384971431) (lf 1117009263874179100) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717199) (lf 123158993305676) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 129753378816036) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282175639) (lf 1335360) (lf 12282175639) (lf 12282175639)) (node (lf 16443154597) (lf 12214255656) (lf 16443154597) (lf 16443154597)) (node (lf 2023635) (lf 14161313828) (lf 2023635) (lf 2023635)) (lf 16846315707))) (node (node (node (lf 11208351879) (lf 3227943) (lf 11208351879) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 83567178907672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019321196298398) (lf 136351119769646) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1013431976714698912) (lf 91268860657676) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 774698310208405636) (lf 3424597) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292621) (lf 1116979577059786780) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 112162668904506) (lf 5302231115) (lf 5302231115)) (node (lf 13282196222757368004680) (lf 855774099891798052) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 114909770817673) (lf 89620801110044) (lf 114909770817673) (lf 114909770817673)) (node (lf 26941189365777) (lf 783713204902936606) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750363153) (lf 136353669906516) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867093) (lf 96768432144426) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10805780631) (lf 16644333688) (lf 10805780631) (lf 10805780631)) (node (lf 12282290327) (lf 14227767336) (lf 12282290327) (lf 12282290327)) (node (lf 5973286937) (lf 14161526846) (lf 5973286937) (lf 5973286937)) (lf 1148553160883421374)))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 1335429) (lf 1335429)) (node (lf 12550627475) (lf 711647910256951312) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 102266124582956) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007643) (lf 6493893499862860808200) (lf 1007643) (lf 1007643))) (node (node (lf 84122371432581) (lf 3391797) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035923583015338118) (lf 6862972505321892069400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111478853765) (lf 116560312827956) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1062937482520002574) (lf 1990891) (lf 1990891))) (node (node (lf 96217938927759) (lf 3514795) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994343) (lf 95665833492508) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 954876376337989696) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 13154648132) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801155093) (lf 89620801880094) (lf 46732801155093) (lf 46732801155093)) (node (lf 63225878470707) (lf 900806791725056030) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990867) (lf 1044957718224109576) (lf 1990867) (lf 1990867)) (node (lf 7986896951) (lf 130853829984306) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 4630585349) (lf 4630585349)) (node (lf 88521357582479) (lf 819734301314039824) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823350956091) (lf 810743598760230958) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 91268592222216) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624254603) (lf 3473729) (lf 13624254603) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 10201071640) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893165191) (lf 918834384642506806) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 8781505941087655018510) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854089) (lf 3482023) (lf 26939175854089) (lf 26939175854089)) (node (lf 91277957943850287122137102) (lf 8322023452) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556239) (lf 1144050653250650176) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307833233612) (lf 8560036937906308562980) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 954862087250813060) (lf 12214255651) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987412517) (lf 1008893186271871006) (lf 64324987412517) (lf 64324987412517)) (node (lf 729111) (lf 122606956314666) (lf 729111) (lf 729111)) (node (lf 16712130793) (lf 130857453863016) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 13221798021) (lf 13221798021)) (node (lf 123156108132496) (lf 116557896908816) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015911309487) (lf 1008901980485582894) (lf 105015911309487) (lf 105015911309487)) (node (lf 778271) (lf 7674485122781442850828) (lf 778271) (lf 778271))) (node (node (lf 42333143932933) (lf 3440973) (lf 42333143932933) (lf 42333143932933)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1008906380411404342) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 7231916391796985692180) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316511015049) (lf 3359103) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015105872015) (lf 1015836) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 139651667968076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712696983726) (lf 93469628776486) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12282224791) (lf 13423108168) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 1116994970222805032) (lf 1499191) (lf 1499191)) (node (lf 2023623) (lf 1004399485067329574) (lf 2023623) (lf 2023623)) (lf 8389566573))) (node (node (node (lf 7305658333200028598407) (lf 3162411) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 6862900447727854010392) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592305) (lf 1144009971320455214) (lf 4362592305) (lf 4362592305)) (node (lf 942181) (lf 96766418878476) (lf 942181) (lf 942181))) (node (node (lf 918828891648401540) (lf 3359063) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739125901) (lf 113254932480028) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893197963) (lf 116560715481146) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 1098968479770247204) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7674566190327676371080) (lf 116559171977244) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737416605737) (lf 98966650126366) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858316945) (lf 136354475212896) (lf 114912858316945) (lf 114912858316945)) (node (lf 112434676557187077582389300) (lf 107763548586026) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10268876937) (lf 17046683683) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 1144037459110920232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 15570985064) (lf 16711885013) (lf 16711885013)) (lf 8523849793)))) (node (node (node (node (lf 1335431) (lf 3457287) (lf 1335431) (lf 1335431)) (node (lf 10478164980977407000588) (lf 9664004112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 102816351084699) (lf 7822338316140471222316) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810635) (lf 738678308946083848) (lf 1810635) (lf 1810635))) (node (node (lf 900799099506311300) (lf 3359031) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 22542605918217) (lf 98966247473176) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 136351522422836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990819) (lf 91268994875406) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911367) (lf 3342691) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123601455) (lf 12214255644) (lf 61027123601455) (lf 61027123601455)) (node (lf 130305886822541) (lf 1144027563506122816) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 15973220462) (lf 16846250155) (lf 16846250155))) (node (node (lf 83418980840616371454885892) (lf 107214866432040) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816619602099) (lf 1116979577060065310) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400632900) (lf 9530138638) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114800375) (lf 127556100358206) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 2483200005) (lf 2483200005)) (node (lf 105014031999119) (lf 102264245534736) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356146207) (lf 9150404811357684154414) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369941) (lf 8560081958509419560968) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476885643) (lf 3195205) (lf 11476885643) (lf 11476885643)) (node (lf 102816082665643) (lf 112160387203096) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120437257) (lf 12214337590) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 10738630676) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361882121) (lf 3309941) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015240155303) (lf 13422362652) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929432590) (lf 123158724870216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307430383788) (lf 96768029491236) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3691192343) (lf 102265520652346) (lf 3691192343) (lf 3691192343)) (node (lf 1387172460461703188) (lf 1116979577328959518) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 581655) (lf 116011228725310) (lf 581655) (lf 581655)) (lf 1121531563521933528))) (node (node (node (lf 2617319431) (lf 3178789) (lf 2617319431) (lf 2617319431)) (node (lf 352291) (lf 136349106503696) (lf 352291) (lf 352291)) (node (lf 140200551866543) (lf 1144009971319963694) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826975) (lf 765699906978791436) (lf 1826975) (lf 1826975))) (node (node (lf 81000834017453136196747268) (lf 3408207) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 783713199668314140) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 1116992771468492854) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 114359142055956) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844559503) (lf 734173610880778264) (lf 114910844559503) (lf 114910844559503)) (node (lf 7010555477762724118670) (lf 10603528222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523156041) (lf 116562057658446) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372022478413690945710) (lf 97867675353126) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261021641035644936) (lf 13826023502) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503578646) (lf 123151745286184) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 14161362986) (lf 1777753) (lf 1777753)) (lf 8523735103))) (node (node (node (lf 40133852209159) (lf 3326251) (lf 40133852209159) (lf 40133852209159)) (node (lf 1026919682161262724) (lf 86871619387416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 8264979113515059462196) (lf 1614019) (lf 1614019)) (node (lf 876611) (lf 107761535320076) (lf 876611) (lf 876611))) (node (node (lf 25840603766799) (lf 3359067) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739076749) (lf 8321826844) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 1008908579434659898) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 1044926383753330726) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 10939760668) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681343016) (lf 819741997895434270) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085556937) (lf 16644014200) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641320629) (lf 130853293113386) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14563942553) (lf 139651063988348) (lf 14563942553) (lf 14563942553)) (node (lf 16711590041) (lf 136347764326440) (lf 16711590041) (lf 16711590041)) (node (lf 15101272217) (lf 15973638254) (lf 15101272217) (lf 15101272217)) (lf 8389599329)))) (node (node (node (node (lf 1597579) (lf 3326221) (lf 1597579) (lf 1597579)) (node (lf 1302559) (lf 783705504295010320) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 954857687324721196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728715) (lf 1044923083607834632) (lf 1728715) (lf 1728715))) (node (node (lf 1138699) (lf 3391803) (lf 1138699) (lf 1138699)) (node (lf 57727112241161) (lf 7822257240352062128152) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 837769590544482358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 7674638246268285353998) (lf 7852597349) (lf 7852597349))) (node (node (lf 7600842263877932630150) (lf 3178861) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61026049810471) (lf 1008908577555300380) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 116556554731584) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478797) (lf 1062957274937262148) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516071190661) (lf 95668450885678) (lf 99516071190661) (lf 99516071190661)) (node (lf 133603213631667) (lf 900806795214782494) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406084) (lf 1071979316391034894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 114362363281476) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140627843072142) (lf 927820693310537744) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 34638576148511) (lf 7822257252446690033710) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369885) (lf 114358336749576) (lf 8389369885) (lf 8389369885))) (node (node (lf 15944059559947) (lf 3342661) (lf 15944059559947) (lf 15944059559947)) (node (lf 129204227498123) (lf 116558433779736) (lf 129204227498123) (lf 129204227498123)) (node (lf 99135164195684672269221896) (lf 918834387863830582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 1062937482922655764) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090457605750796) (lf 3449251) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131404458762415) (lf 112158508154908) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858267791) (lf 139651399532616) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584176538449985582) (lf 104464611000356) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3691175943) (lf 112161125400640) (lf 3691175943) (lf 3691175943)) (node (lf 16443154611) (lf 11677319208) (lf 16443154611) (lf 16443154611)) (node (lf 1777863) (lf 129757338665068) (lf 1777863) (lf 1777863)) (lf 8523833403))) (node (node (node (lf 10134560903) (lf 3309861) (lf 10134560903) (lf 10134560903)) (node (lf 1400995) (lf 1143993478646038544) (lf 1400995) (lf 1400995)) (node (lf 140200551833759) (lf 123156980039726) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709622460577) (lf 6272631652368769122316) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 95117487743109) (lf 3539279) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416805) (lf 927828389891653660) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 1144016568389730362) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 134150351650836) (lf 15503777959) (lf 15503777959))) (node (node (lf 97317584773261) (lf 878304192119652376) (lf 97317584773261) (lf 97317584773261)) (node (lf 8781505959783715618958) (lf 6715398556030482104350) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523123217) (lf 139651802185806) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 127554489745446) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261056275853246472) (lf 1144030866671910996) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12282388631) (lf 139646432968744) (lf 12282388631) (lf 12282388631)) (node (lf 5973385241) (lf 1044957720908464176) (lf 5973385241) (lf 5973385241)) (lf 140204310388927))) (node (node (node (lf 22541666230281) (lf 3326257) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724199943) (lf 954846689523728408) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 954862082686713908) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 130851279847436) (lf 1925349) (lf 1925349))) (node (node (lf 43433863667727) (lf 3490139) (lf 43433863667727) (lf 43433863667727)) (node (lf 1062946280693907596) (lf 954857684640038940) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114947140) (lf 1116994970491748410) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 11409817642) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 878304192522305566) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526737) (lf 9371765731446508404766) (lf 97318524526737) (lf 97318524526737)) (node (lf 941365585509941392) (lf 950336496316022792) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 134705544077493) (lf 114361021104176) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 2080612379) (lf 684626316519211024) (lf 2080612379) (lf 2080612379)) (node (lf 16644489368) (lf 7527082324569524437036) (lf 16644489368) (lf 16644489368)) (node (lf 761939) (lf 1044951124778221630) (lf 761939) (lf 761939)) (lf 3162371))))) (node (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 10671579283) (lf 9663905808) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532957909034) (lf 819749698503360556) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 679963) (lf 6493884492663606050824) (lf 679963) (lf 679963))) (node (node (lf 79791760605864921497911300) (lf 3309875) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427527) (lf 6641602569237720039448) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747322053) (lf 109963242962996) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 792721504877281294) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365063) (lf 3440993) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637904994347) (lf 954858784151683100) (lf 34637904994347) (lf 34637904994347)) (node (lf 130305886871749) (lf 13690830912) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 11812470832) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 10940039198) (lf 1220629) (lf 1220629)) (node (lf 11879678096) (lf 9150422816960100646942) (lf 11879678096) (lf 11879678096)) (node (lf 696403) (lf 14161084424) (lf 696403) (lf 696403)) (node (lf 1117027413064843444) (lf 104465550524466) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 872488965) (lf 3440913) (lf 872488965) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 9150395787665754980368) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244535) (lf 6862999539014284247086) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056347) (lf 90169080578056) (lf 2056347) (lf 2056347))) (node (node (lf 9597722763) (lf 3375425) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 900803493190172696) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 837769594571014198) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 129751902421006) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 3162479) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123585063) (lf 113254932676636) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028331806795) (lf 1015872) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788191944442740780) (lf 1099008062188847212) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 954862087250813074) (lf 13087703092) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8929061901273685835922) (lf 954849990743326750) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729171) (lf 116009483894820) (lf 729171) (lf 729171)) (node (lf 8121131113) (lf 127557308317776) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 13221601413) (lf 13221601413)) (node (lf 123705863905425) (lf 112159850332176) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216672815) (lf 9371783754641110941742) (lf 69823216672815) (lf 69823216672815)) (node (lf 794719) (lf 720654015100207116) (lf 794719) (lf 794719))) (node (node (lf 24740957921293) (lf 3539273) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 1008889887736987672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 954863184882860086) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 7231871355800711905300) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015053) (lf 3416479) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015105904783) (lf 15033171996) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 1008918475039309900) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452463) (lf 130852890460196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 1597504) (lf 10671546515) (lf 10671546515)) (node (lf 16443154581) (lf 100063880069160) (lf 16443154581) (lf 16443154581)) (node (lf 1728663) (lf 14966620196) (lf 1728663) (lf 1728663)) (lf 16846250171))) (node (node (node (lf 13355835527) (lf 3260711) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 1008889885857382424) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019321196232862) (lf 11677958190) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1013431976446263456) (lf 6494019602851450667020) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 918813498284261508) (lf 3473749) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304007577771) (lf 86869740339228) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893214411) (lf 918836586887086138) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757368004648) (lf 882795697656070180) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 114910844559497) (lf 107212987154460) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416622121) (lf 6862999530218191224862) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396576851988690042896) (lf 14228095060) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 68727597867061) (lf 8707655929791062081578) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10268893321) (lf 16644595832) (lf 10268893321) (lf 10268893321)) (node (lf 16577388711) (lf 116556554731560) (lf 16577388711) (lf 16577388711)) (node (lf 8120901657) (lf 14161576004) (lf 8120901657) (lf 8120901657)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 12550627467) (lf 86871082516496) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276699) (lf 9371783753541599313964) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608356753915930) (lf 78074452492296) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187435657) (lf 3424565) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 95667712540696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907571875973) (lf 123157382692916) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 1098966279539032078) (lf 1925315) (lf 1925315))) (node (node (lf 113810124972175) (lf 3539297) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941189316623) (lf 1144009971319816220) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960662733) (lf 1008919572671742016) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846282987) (lf 13959954512) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801187861) (lf 107212987924510) (lf 46732801187861) (lf 46732801187861)) (node (lf 92484965266054652776169490) (lf 927828389891932190) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728659) (lf 116009215295500) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 134152364916786) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 1409392645) (lf 1409392645)) (node (lf 105014166282391) (lf 100065222246416) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356211759) (lf 6863008546213539004462) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 8560036922513145774088) (lf 6510321741) (lf 6510321741))) (node (node (lf 10403045515) (lf 3506497) (lf 10403045515) (lf 10403045515)) (node (lf 90068884478223274941366282) (lf 83571205734424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 927841584031465526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 738678309751390228) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898505) (lf 3178869) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524510375) (lf 139646432968732) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465414) (lf 112163608428616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307833233580) (lf 6494019616045590200356) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (node (lf 64324987412501) (lf 136350046027806) (lf 64324987412501) (lf 64324987412501)) (node (lf 680007) (lf 1310803) (lf 680007) (lf 680007)) (node (lf 16712114409) (lf 134155988795496) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 7231862348606289805445) (lf 3473695) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123156108083344) (lf 9150539902853831098384) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015911309471) (lf 11677466670) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 81373255860236) (lf 1843423) (lf 1843423))) (node (node (lf 42334217805837) (lf 3457357) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131685) (lf 1116976278794076184) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 136351656640566) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 97866467393556) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059465) (lf 3383707) (lf 114908697059465) (lf 114908697059465)) (node (lf 131404458746023) (lf 17046683676) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125265038) (lf 1117004866096398412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1076488969238724782) (lf 96768163708966) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12282159239) (lf 13691543628) (lf 12282159239) (lf 12282159239)) (node (lf 34638307680295) (lf 102262903357480) (lf 34638307680295) (lf 34638307680295)) (node (lf 1630359) (lf 14161330214) (lf 1630359) (lf 1630359)) (lf 14020088513050675347548))) (node (node (node (lf 1122313) (lf 3244331) (lf 1122313) (lf 1122313)) (node (lf 810742502000967812) (lf 711652308303462424) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 175926223028272) (lf 100067638165556) (lf 175926223028272) (lf 175926223028272)) (node (lf 876647) (lf 7674638245168773726220) (lf 876647) (lf 876647))) (node (node (lf 1171471) (lf 3424599) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 116553870016540) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 9150539925943575281722) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835899593) (lf 792724804620124198) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7674638247921714299016) (lf 116561319460892) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 26941055115281) (lf 9150395795362336374814) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085573321) (lf 15033401440) (lf 123709085573321) (lf 123709085573321)) (node (lf 112434528969722038816768052) (lf 114360618450986) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14563877013) (lf 17046683715) (lf 14563877013) (lf 14563877013)) (node (lf 12282405017) (lf 16643981352) (lf 12282405017) (lf 12282405017)) (node (lf 14564368537) (lf 15571083368) (lf 14564368537) (lf 14564368537)) (lf 8523817057)))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 1597575) (lf 1597575)) (node (lf 1279072873654468628) (lf 1116971880478474256) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138001260109995) (lf 112161729380396) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056413) (lf 747685508200841224) (lf 2056413) (lf 2056413))) (node (node (lf 900803497552822404) (lf 3408183) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57727112241189) (lf 7822239225953552613400) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 12080611380) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 7010510423617259749390) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113811198828687) (lf 3211625) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026184060943) (lf 100063880069148) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629901) (lf 1008922871206674496) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 16375873652) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516071190675) (lf 123156241842216) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816485367955) (lf 86869740617758) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762089264516544363790356) (lf 14161133582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130791) (lf 129755123646526) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 4630683653) (lf 4630683653)) (node (lf 8191075032088930599054) (lf 837748703850086416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956079) (lf 819750798014988334) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241820701) (lf 97865662087176) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624500363) (lf 3227973) (lf 13624500363) (lf 13624500363)) (node (lf 96218878664843) (lf 918817895189413912) (lf 96218878664843) (lf 96218878664843)) (node (lf 57729259970569) (lf 1144014369366474806) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 855771900063236116) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398541) (lf 3342709) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524477583) (lf 1144024264971190300) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 1008916276016054344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 8560081973902582349860) (lf 1957999) (lf 1957999))) (node (node (lf 2080563219) (lf 12483584058) (lf 2080563219) (lf 2080563219)) (node (lf 1387172460461588500) (lf 1144001175227432990) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 974871) (lf 122608298491966) (lf 974871) (lf 974871)) (lf 2056315))) (node (node (node (lf 2617368583) (lf 3195173) (lf 2617368583) (lf 2617368583)) (node (lf 417827) (lf 9664692240) (lf 417827) (lf 417827)) (node (lf 140200551866527) (lf 927837189072076846) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 792721504743063564) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743115) (lf 3440975) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964965) (lf 837756396002066460) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 1144014369366966326) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 127553281785876) (lf 16040911047) (lf 16040911047))) (node (node (lf 88520417976457) (lf 878288798956634136) (lf 88520417976457) (lf 88520417976457)) (node (lf 8781505959783715651750) (lf 86869740421150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 123159127523406) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679219) (lf 104464745218086) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573011789929414664) (lf 14228414548) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503480342) (lf 524328) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288981) (lf 14161412144) (lf 6510288981) (lf 6510288981)) (lf 115457101795695841518534718))) (node (node (node (lf 40134925950983) (lf 3457327) (lf 40134925950983) (lf 40134925950983)) (node (lf 8412526040113556504708) (lf 9150296712871999160344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 102266661453876) (lf 1630403) (lf 1630403)) (node (lf 942147) (lf 114358605185036) (lf 942147) (lf 942147))) (node (node (lf 43432789811215) (lf 3391835) (lf 43432789811215) (lf 43432789811215)) (node (lf 792728653582860428) (lf 783720896249823260) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 136351925076026) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425608) (lf 1062940782262845478) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1543675923) (lf 13087244316) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 100066161770526) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912724066449) (lf 139654620758136) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641205973) (lf 97868346441776) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14563877001) (lf 684626310076760080) (lf 14563877001) (lf 14563877001)) (node (lf 12215287960) (lf 139646433460264) (lf 12215287960) (lf 12215287960)) (node (lf 16711885001) (lf 16376291444) (lf 16711885001) (lf 16711885001)) (lf 8389599297)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 10551960965571011592206) (lf 95667175669776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004372998013082) (lf 123156845821996) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2056403) (lf 1062937482117349384) (lf 2056403) (lf 2056403))) (node (node (lf 1006739467) (lf 3440955) (lf 1006739467) (lf 1006739467)) (node (lf 26940786647049) (lf 8264979098121896673304) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 7527109351664846848054) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 97866064740366) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600842271574581174410) (lf 3195245) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 34637770743823) (lf 12482723868) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132620) (lf 15033172032) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792429645) (lf 1071964474192019524) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117108257235077) (lf 954858784151855150) (lf 117108257235077) (lf 117108257235077)) (node (lf 6863008549520194945170) (lf 112160789856286) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8117540287063797563540) (lf 116009215361044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783927) (lf 127556503011396) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 9664200720) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705591) (lf 8264979110216524578862) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 127552476479496) (lf 15101305045) (lf 15101305045))) (node (node (lf 24740957888523) (lf 3375433) (lf 24740957888523) (lf 24740957888523)) (node (lf 102816082649227) (lf 9150539907251877609496) (lf 102816082649227) (lf 102816082649227)) (node (lf 99135754527527676485877768) (lf 113261912113206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 1071944682177413140) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389090457605750792) (lf 3187075) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 131403519221903) (lf 954876376337989660) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 1117002667073142856) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584176538181550126) (lf 107763145932836) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10268893331) (lf 116561319460928) (lf 10268893331) (lf 10268893331)) (node (lf 99517816152213) (lf 95665833492520) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023641) (lf 134154579869812) (lf 2023641) (lf 2023641)) (lf 17114816755))) (node (node (node (lf 11208302727) (lf 3326245) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 711652306021744664) (lf 1466531) (lf 1466531)) (node (lf 140200551768223) (lf 9150593962542034059310) (lf 140200551768223) (lf 140200551768223)) (node (lf 1013431976714764496) (lf 6493992581253686394892) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112709673787525) (lf 3244369) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416781) (lf 954849988058529820) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262138234951729288) (lf 8265042167208377647162) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 747687708834709540) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114909770817677) (lf 89620398735384) (lf 114909770817677) (lf 114909770817677)) (node (lf 8781505959233624260750) (lf 6862972508620426952734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412305) (lf 123159530176596) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 129753513033766) (lf 16846315699) (lf 16846315699))) (node (node (lf 84122774184073) (lf 15033720928) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292327) (lf 13690830888) (lf 12819292327) (lf 12819292327)) (node (lf 6510288969) (lf 1071979318672736304) (lf 6510288969) (lf 6510288969)) (lf 1148555360443678942))) (node (node (node (lf 40133852274697) (lf 3162419) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811120685952419553314) (lf 1008889885857480728) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 42336097181701) (lf 1008905279020466228) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990885) (lf 134149814779916) (lf 1990885) (lf 1990885))) (node (node (lf 81604190059559036492267526) (lf 3539291) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1062944631225090188) (lf 11543085084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 1144016568390221882) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 882798996190953514) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 89620801388574) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 837756396404949022) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322190992) (lf 1004392885984198664) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1117027414004498644) (lf 127555160834096) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1946378259) (lf 711647907975233552) (lf 1946378259) (lf 1946378259)) (node (lf 16644472984) (lf 7822230229749414133804) (lf 16644472984) (lf 16644472984)) (node (lf 761931) (lf 1071979319612260414) (lf 761931) (lf 761931)) (lf 3195139))))) (node (node (node (node (node (lf 1138821) (lf 3293443) (lf 1138821) (lf 1138821)) (node (lf 10671579275) (lf 1143993478645252112) (lf 10671579275) (lf 10671579275)) (node (lf 11585104751532957909018) (lf 7379535393577343860780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007691) (lf 76974940848136) (lf 1007691) (lf 1007691))) (node (node (lf 84122371432583) (lf 3326259) (lf 84122371432583) (lf 84122371432583)) (node (lf 819750800901554310) (lf 6862963498122637312024) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907840344261) (lf 112162266251316) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 10738581518) (lf 1892547) (lf 1892547))) (node (node (lf 96216999387271) (lf 3473761) (lf 96216999387271) (lf 96216999387271)) (node (lf 26941189349391) (lf 1008901980485435420) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871693) (lf 112158508154944) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 11946688562) (lf 16846266603) (lf 16846266603))) (node (node (lf 29139004497941) (lf 10603749406) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 837756400431480862) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 9127583752) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 127555295051826) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 1409359877) (lf 1409359877)) (node (lf 88521357615247) (lf 810727106085814288) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356244527) (lf 8264952088618760306734) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956932425629850) (lf 8560027915313891016712) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10403029131) (lf 3408193) (lf 10403029131) (lf 10403029131)) (node (lf 32438747504683) (lf 927825091357048856) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512007) (lf 9371783759039157452854) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 130851414065166) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854093) (lf 3285391) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026049777679) (lf 116553870213148) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523139599) (lf 17046683712) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307900154029) (lf 6494001601647080685604) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230218758660702340) (lf 107214464319540) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 123155906297886) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 122606553661476) (lf 729159) (lf 729159)) (node (lf 13872496543863466164312) (lf 129756331606096) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 88521290481808) (lf 113259361976336) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216672799) (lf 900815587818078254) (lf 69823216672799) (lf 69823216672799)) (node (lf 778319) (lf 6493893502061884063756) (lf 778319) (lf 778319))) (node (node (lf 42333143965709) (lf 3375437) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633913990596238000266) (lf 136349643374616) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 123157516910646) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 93468420816916) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059469) (lf 3441021) (lf 114908697059469) (lf 114908697059469)) (node (lf 131404458746027) (lf 1117015860944044060) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092566125297862) (lf 136353133035596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 134151425392676) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12282159251) (lf 10939760704) (lf 12282159251) (lf 12282159251)) (node (lf 134702322458773) (lf 1008908577555300392) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827015) (lf 1044951123033391140) (lf 1827015) (lf 1827015)) (lf 8389615725))) (node (node (node (lf 11208417415) (lf 3309863) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414894044026257412) (lf 10200776728) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1144019320927797406) (lf 139649654702126) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 843877) (lf 93467883945996) (lf 843877) (lf 843877))) (node (node (lf 918828891648401546) (lf 3490133) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 95119232770189) (lf 4295295004) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 113262180548666) (lf 15772262603) (lf 15772262603)) (node (lf 13282196222757367775272) (lf 1044925284241702948) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 114910844690577) (lf 10939269148) (lf 114910844690577) (lf 114910844690577)) (node (lf 26941189333009) (lf 810734798640676894) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912858317001) (lf 139652204838996) (lf 114912858317001) (lf 114912858317001)) (node (lf 66528305913909) (lf 97867943788586) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88520954912905) (lf 1335420) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642742935) (lf 15033172008) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272277) (lf 14161674320) (lf 15101272277) (lf 15101272277)) (lf 8523849849)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 15944730714125) (lf 711647914283483152) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 11543248940) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827037) (lf 720657313366704136) (lf 1827037) (lf 1827037))) (node (node (lf 684626317392527492) (lf 3506485) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 783709906368053272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 9150593965840568942644) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 90169483231246) (lf 1925283) (lf 1925283))) (node (node (lf 113811198713999) (lf 3228003) (lf 113811198713999) (lf 113811198713999)) (node (lf 61026184060967) (lf 12080021532) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 13825065024) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 15570567272) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980732527781374738436) (lf 1144021518340046878) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 92487031301390908245950482) (lf 1008893184392560670) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1744981) (lf 14161117196) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 107764890763326) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 2483134469) (lf 3293461) (lf 2483134469) (lf 2483134469)) (node (lf 105014166282383) (lf 819734305340571664) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356211743) (lf 8264961095818015064110) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321693) (lf 93467615510536) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476787339) (lf 3547567) (lf 11476787339) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 1143997876692058136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 954863182198341686) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 747685509006147604) (lf 16443580645) (lf 16443580645))) (node (node (lf 44533509398543) (lf 3228021) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015240155307) (lf 927851479636181020) (lf 105015240155307) (lf 105015240155307)) (node (lf 100948774286038799349235726) (lf 918844283468480584) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1067481769849749676) (lf 93469494558756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 2080579607) (lf 12214362166) (lf 2080579607) (lf 2080579607)) (node (lf 64324987297813) (lf 10604216350) (lf 64324987297813) (lf 64324987297813)) (node (lf 679959) (lf 1728672) (lf 679959) (lf 679959)) (node (lf 16712114393) (lf 130857722298476) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1105927) (lf 3490079) (lf 1105927) (lf 1105927)) (node (lf 303139) (lf 123154966773776) (lf 303139) (lf 303139)) (node (lf 140200551866551) (lf 1116988373153087534) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 738678309214519308) (lf 1827023) (lf 1827023))) (node (node (lf 80999653353768227677749252) (lf 3490125) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 1143997876692549656) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 12214829110) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 104463537258516) (lf 15638257863) (lf 15638257863))) (node (node (lf 97317584773263) (lf 89619861864464) (lf 97317584773263) (lf 97317584773263)) (node (lf 131403384938639) (lf 136347764326428) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 9372062994310682837068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696787118) (lf 7010555472807673069606) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 6715326495144419672198) (lf 112163273277516) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437260579116744491030) (lf 1144016568389681192) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2023575) (lf 14966636582) (lf 2023575) (lf 2023575)) (lf 2089087))) (node (node (node (lf 13745036271623) (lf 3260715) (lf 13745036271623) (lf 13745036271623)) (node (lf 1026919682631049378) (lf 7822131139562495524888) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 565315) (lf 9150404814656219037748) (lf 565315) (lf 565315)) (node (lf 942183) (lf 8707655913298387664908) (lf 942183) (lf 942183))) (node (node (lf 17043571204103) (lf 3473751) (lf 17043571204103) (lf 17043571204103)) (node (lf 130304007577765) (lf 123151745089564) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 123157785346106) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 11141382182) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7674638256168252850316) (lf 1335324) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 35737416605713) (lf 810734802667208734) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858284177) (lf 139653010145376) (lf 114912858284177) (lf 114912858284177)) (node (lf 112434676543674628493180980) (lf 127554758180906) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10805780617) (lf 17047249022) (lf 10805780617) (lf 10805780617)) (node (lf 16711606453) (lf 1015848) (lf 16711606453) (lf 16711606453)) (node (lf 15101272265) (lf 15839420524) (lf 15101272265) (lf 15101272265)) (lf 8523817025)))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 1204363) (lf 1204363)) (node (lf 1279072873654468620) (lf 79173159026704) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 855786745484361882) (lf 113261241024556) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810587) (lf 792721504474628104) (lf 1810587) (lf 1810587))) (node (node (lf 900803498022609030) (lf 3424567) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26940786663433) (lf 8264961083723387158552) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412634141899923931268) (lf 139650057355316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 93468018163726) (lf 1876069) (lf 1876069))) (node (node (lf 6420178585566483398790) (lf 3309929) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637770743847) (lf 927843783054671900) (lf 34637770743847) (lf 34637770743847)) (node (lf 8707854109071898132676) (lf 14227767360) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 1062953976402378814) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235091) (lf 123158389325864) (lf 117108257235091) (lf 117108257235091)) (node (lf 133603213615283) (lf 1144001175226941470) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632852) (lf 14966439950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 130854635290686) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630814725) (lf 3473689) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140627843104918) (lf 9371783738148436525072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956063) (lf 9371765740242601426990) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369933) (lf 104462731952136) (lf 8389369933) (lf 8389369933))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 113259898847256) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874249) (lf 109963377180726) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 882793497827508244) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398537) (lf 3252619) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403519221927) (lf 927853678659469340) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967755) (lf 136352864600136) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 8707655926492527198244) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 2080563207) (lf 13087752250) (lf 2080563207) (lf 2080563207)) (node (lf 12148170917) (lf 11543085096) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038938879508502) (lf 116011631378500) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523849851))) (node (node (node (lf 79187223900077411688054791) (lf 3227941) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1351843) (lf 139647641436176) (lf 1351843) (lf 1351843)) (node (lf 105015642808479) (lf 116559910174766) (lf 105015642808479) (lf 105015642808479)) (node (lf 12986944728738600517712) (lf 10738565132) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787531) (lf 3457359) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403964941) (lf 900806791724777500) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 927843783054721082) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 129752305074196) (lf 16040911015) (lf 16040911015))) (node (node (lf 97316510998665) (lf 783709902542848024) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781442908838841073806) (lf 94568603549726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523155985) (lf 136353267253326) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 107763280150566) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056275853262868) (lf 14228676692) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12819292339) (lf 136347495432232) (lf 12819292339) (lf 12819292339)) (node (lf 5973385289) (lf 14966718512) (lf 5973385289) (lf 5973385289)) (lf 140204578889919))) (node (node (node (lf 13745036271621) (lf 3178801) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368103) (lf 711652312329994264) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 9371783757939645825076) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 127552744914956) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43433863553039) (lf 3440987) (lf 43433863553039) (lf 43433863553039)) (node (lf 1062946280693907620) (lf 810742494416699420) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928820162573) (lf 12483264570) (lf 59928820162573) (lf 59928820162573)) (node (lf 136355080093896) (lf 1071947981517602854) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3422724115) (lf 139648916504604) (lf 3422724115) (lf 3422724115)) (node (lf 11215908654132681342992) (lf 9150404802561591132190) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085556881) (lf 17046683772) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905641205941) (lf 104465416306736) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7969714099905612644488) (lf 684626312492679184) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16644489396) (lf 95669054717996) (lf 16644489396) (lf 16644489396)) (node (lf 14564270233) (lf 950367286265937982) (lf 14564270233) (lf 14564270233)) (lf 8389402689)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777399830) (lf 9150368766067990708240) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126002723126591642) (lf 136350985551916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728667) (lf 1098966279136378888) (lf 1728667) (lf 1728667))) (node (node (lf 2885787659) (lf 3506491) (lf 2885787659) (lf 2885787659)) (node (lf 57727649128485) (lf 102264782405656) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302198343) (lf 7822257256844736544822) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 104463134605326) (lf 7047258149) (lf 7047258149))) (node (node (lf 7600842271574581174406) (lf 3244397) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 61027123585067) (lf 1116994970222805020) (lf 61027123585067) (lf 61027123585067)) (node (lf 8707854107422429315212) (lf 1117015860944044096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 1098986071956291652) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136316053) (lf 13087653934) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929061901273753084066) (lf 113260301500446) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9003002018649834406036) (lf 122606285127700) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577781943) (lf 129755526299716) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 13221568645) (lf 13221568645)) (node (lf 88521357598865) (lf 1116971880478670864) (lf 88521357598865) (lf 88521357598865)) (node (lf 34638576082975) (lf 102266258800686) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305037) (lf 129751499767816) (lf 15101305037) (lf 15101305037))) (node (node (lf 42333143932939) (lf 3408201) (lf 42333143932939) (lf 42333143932939)) (node (lf 129205167055019) (lf 954846692208443416) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614661) (lf 927841587118587958) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 1098966279941685268) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605734408) (lf 3219847) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015105904807) (lf 13825064988) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532717255) (lf 1144024264971616328) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 114360215797796) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671562903) (lf 123156241842240) (lf 10671562903) (lf 10671562903)) (node (lf 134702322573477) (lf 12080021544) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777815) (lf 134155385176180) (lf 1777815) (lf 1777815)) (lf 17114816747))) (node (node (node (lf 13355786375) (lf 3162407) (lf 13355786375) (lf 13355786375)) (node (lf 1351717) (lf 83565568294936) (lf 1351717) (lf 1351717)) (node (lf 860289795624386718) (lf 1008901982364893230) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8302034753247350751392) (lf 90169349013516) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 112711552868493) (lf 3375445) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 1008893184392282140) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 109963645616186) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 765702107344224292) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559501) (lf 10939990040) (lf 114910844559501) (lf 114910844559501)) (node (lf 1450033) (lf 783713200876404766) (lf 1450033) (lf 1450033)) (node (lf 44535388905489) (lf 9150593983432754987092) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 130853024677926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893333) (lf 15033983072) (lf 10268893333) (lf 10268893333)) (node (lf 12819292311) (lf 112158508154920) (lf 12819292311) (lf 12819292311)) (node (lf 6510288921) (lf 14161428530) (lf 6510288921) (lf 6510288921)) (lf 1148555360443547838))) (node (node (node (lf 40134926016521) (lf 3195187) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 10200875032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 12080119860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 720657313769357326) (lf 1876163) (lf 1876163))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1062946280693858444) (lf 94566321848348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947084) (lf 927851479636181056) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960523) (lf 936842191719497770) (lf 7449960523) (lf 7449960523))) (node (node (lf 12013723795) (lf 954870333990141982) (lf 12013723795) (lf 12013723795)) (node (lf 11879694508) (lf 7822257243650597011486) (lf 11879694508) (lf 11879694508)) (node (lf 1008921229322158224) (lf 950356287525617672) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1117027414004498612) (lf 129754184122416) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1946378251) (lf 79167521783824) (lf 1946378251) (lf 1946378251)) (node (lf 1531963) (lf 98967589650476) (lf 1531963) (lf 1531963)) (node (lf 1007709) (lf 1098994320306765886) (lf 1007709) (lf 1007709)) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p29940 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x193487f50ab8a7a0472307c6170c1e42aa883c08b010e0082882c4072207225444dc945113544062c2847b0b25224e4a68892a1ff17cc33050fd8e8243ea475c94d11d616da87dc7990f361a5246bc92b11ad43e60c48763212143de03e81d8a1eb06240eb50f38f123f02878c38908313f1632984551f89167e0cf859ea13b1f0c225841b083a0e6c84e50ef830e0852876c07d03a943ae359826e8bbb17742b18656a09f161c8274851915e2142874c63f0aee197a873c84b07a6225e49d8896a1cb241441ac93b1069438e3b49090a1c31e543c88694a15b16dc418894d11d524be49b892e908f42b442350df8bbe191410190c1043d43763df87bd0d29436e2c587bd0ebd43661908f80a1af19443e084550fc943560868548a1a7161c320859ea1a3161c2cf459b890a166a843c8ad210e0882867c6ad0e5943362c3859a9213242c48450cb82fa0e72864c2010429431e10a90c5907a20ca861c1fb035e420410f50c19f9e075a04cc1af2129025e04b8005013142fe36590bd8d5a1bca85dc7410e8a1a5285cc07d097542de3b987770d2942d60c4908d8b0a4232859c6af0f0542c61c4884f0832242c44f50af87123e12856c94d120142ae0e58236840f081c0808234a123176c2c29090a153423c2cb50a7921622b2852c5850bb606bc0c581d7106220cc4a68945108e238410f86010b2d428e0de81c10041428638582c4929725344a5509f824a084a84ec2bf0d29426e22681cb1f8941be227906ea133080c3dc864b03720e2421d840711362514424821ea12f128c26f4943928a250a84ac64b0852080c10f509391c2251445f48e39276238a848c59703ae423e4708945106542362cb88e3127620fc10a508b8d961f72844c5870eea1c3434a50879216213a41ec94510794216423894d1149420e0fd8fc72103085483fc847129a20ea83ec1bf1f8941ee24f84baa0f3177c32b4263806e098a83bc641090a167283ac4eb1fb1246e0548343123541ce36d86d90ba141c6388874aa0df1f04826c79d0fbd40f612c86db207924d612c893507ca174436d904c926b096414483f70f2a24d2836c68f0d060174145506b90fa214a834c6ad0de1199e33386690e71419e35884c10de941963d885d0a0c70b2c39642ab849e100416a82aaa0c31f4c39c505f828a038a075c6af0de1039e073800701d541762fa85d0a0b71ab482cc6d10de1415e35d877ea0ab1c0419080a10559414e19a86d120391036206823108bd41463648738a09f18f42cf504d80d20a2a825c46f09f2120a824c86b10a522e647f88b8a08f07a412350458d5a1caa42fc85f10a5141e28385150c4d410e19c8382894f129c010504188de164424040cf813a049c067503f8bd2174281ec069051924d636d85d0901b203449a503b8e0a1cb281cc20d041600823fdc7fb00050dce1898372a06f082c20d47fd8ffa000a81ac6b90e59144e1198116893711cc289849a8a2311bc35385910905141628885050c4d21f649e887ca0670764408c811107140c6310851ca05f1dbc0c9902d901224ca815c881126e21b2814c4730935409e03485d0a04b1b2c37950238d961bc2810c46f09061dbc498c8b7124e24c280fc4ef01c91cce37e8253013e13e4399501d80c60a2a80dc2870512003c34182c88e671ccc1565019802206a2491c80d1245217e49e885e90c7095c02586bf04e520064008862922719dc4068912a02f1c2c396501588ea01942a286d509590aae37e82aa8e131c1c38486268a43095c196901504e219e433d8520a02b0014003828b0d060b12441c177071920164028882a02711cc02586bf092d20be239804b0d7e1262404c809105d21ae49e886aa0231c2c397487f90c224fc43f400184aa0004027838f07960a32290c28b001e0b1228dc5210c26146a40cc8ff1031205e40b88b5926e22d2807c25700961afc138500d923e215e49b8856a0171a940198266a0131c5405a82c6921f20044878676a00f02bc48dc71105891cce391886b127a246a398c7310cf61cca802c25300aa0c6413f5003904240064a68846823f16dc425893b11d9047608e800f023d29665d68a5301ea355a526c7e70fea349a512ca25149a1da452c4fff80a61b1c13f4ffd97de2fb43b18be29ff71abc3be4ff9815e1c2c16448c39256230a37cc64d0bde15e432f46f78df219e437b4ff786d22a327fac64d0b0e179c2e84e2785320a447134ff38c9a17c43304ff18c9a15a427285489fb7193c7ed4fef81520b8c07144cd86863fb2260c4cd098217427f6c7110e993fae38982c49fd30d5c1a984590f8b1c343a447c38f8a1f0c34a470d8e1e1c3431346e9928a2382373c6e90cce1b9a7f3c207016d3f9631a859504263f8e471893b107d3f8641e89451205236627184fc901f203c46c4fdf8bde19342b68fd90c2619727eec64f094613942b385489fb7128c2a64fd989463f5e326856d0a913f563e087e09fa719342b9863f0cb93f46328879d0f821f941a4841c8ebb1f043ae83a28ea31c44164474f8ea21a0c3a74fcf908e253441844198402101a20bc4190c4a105a7e6c1c5040a08f27e5c34f051d3f2635786ee9f8f192c0fd8fbc9f8b082411b4fc3884a3f061c483d29f7f0e241d94fbd885e3eee0dc821e9f73029c05586269f6f05f41d04fb5849e098a7d9c04101c9) (q (ReplayFast.packedGroup 6 0x138c29651238c5e465288ed0cd21a2068424b50ef8092125a872c4e50a91430e8479152a16b11ec8a988e9102243d2852c5010c4d423631f865ca11306cc87a5061906a43d2825c4a309b1408631e8660a03700ec01f859ca01707347ffc05f0ba13f9624790cc838f071c0104fcb89f614b446888c69c4f1dc48444a198c8e43924a6c6352119251632590c2927f18d485a493d8d4e4082000c259000124ee2c28fe492731e3488e49378c964292495c63b21dd24a636290608e670b5c399492786d628622eec6450bb924961b5912284c71aac131491d84b6406a48cc6a32095244614b8e2691070954441490b85363ffa47fc24f201508863258220915f09647e5438f84aa0e3a1c8c25507210e3612a838c84ff094413f427d84a209f2156c25305590aa612982a8855f094c15742b184a60ac223fc46f08fd12062378480890711bc2414267849e099a297c6470a5d165e2c285968b2716142c945998b0a1662112c64b04490876325821c8447192c11147d58c921f5229ac6470a6914ce32385328a5b191c29645318c8e14c2132c24f04c909861278260914322bc4504891915e2242478c90b11e1210e48588428fff24dc3ff47fd927e1ff2459c93f1165215649f885491fb24fc48e40579256015a466c92b1199209e4958826901724ec40548fb927624e2446c93b111923b64a288ec91932514464488b928a222a477c94d11dd22664a688989147228c49448f99146246245dc8a31175207647f881c902b23fc40a482d924e20b23fdc93d0ff523de49e89248cef244433b460d91fa183247ac8f90c1923ce47b860c91e323ec30648ef91e61832476c8f50c1916de47785b6902723c42db480b91da16da02bc81300ad000e40580029007200c00147ff8ffe000a8cbc1b9043f192c10f51958bbe195e32286568b3717a4320859aa32706fc11b4fbd8c963ef2845c651211543a632690e8a19709748654511806a144282ac25320a9407612c901c9237096c48d4ff984b63fe2266c6d709993fae12d8fea9fab19447ea475d84ba1d723a8c25b0ea109d612b827484e7095c139449388e6124a24cc47309311d7e2c5875e830716340c1426f84ae09ba138c25704e109b612b826c851b0964146428f84b20a3a160c25b0581198e32686628cc31934330465f8c9a197a32ec64d0cb90a2e12c828a85130964144428784b20a1a2d1c5870b4516762c3859c8b43161c2d044ed88ee13b224ac4730929125e23984968a93193c2a446658c9a1992256c47509590b2612d82c88587096c16142c784b60b1a162c25b0589152e327854a8a8f193c2a3454d8c9e15322a7c64f0a9d1f9632887e48fbb19443ee47e18ca21f821d1c25d07450e9612e83a4874309741d0439d84ba0e721cfc25d073d3ede12e8fb68477194c11d42358ca608d211bc653046d08e632982388fbf19443ef47e38ca21f8a8bec5ef22f944562269114a1b71e6486d505384b2414a804c25b2011148617085209fa717bc7e94fcd8ca63f328c8c1cb08ae08f6329823ca31f12942e850e5843a182429750798bbe19140ec90e520f14636272851ca1bf06bc86f518b8072023a8c4c163012d461e22d860ea30b06cc1ea508b8f36422a8c1c64f094617428c0c89b1091081e3298206a2ff131c2e8517d8c9a18fc2b9865ea2f718ec8645137893e44da470c8e1128a20cc0e951778ed245da467c90b119d45e635986f2820304040828020a2ef18ec8465175837e3f128b9d0c703a545c631f85690a2d45be120909aa0fb1934120907ca2db15dc123516b8c9606bc10f51698c6a062486451679512062460c50eb84ae43aa8b2c2791e99458e0c281d2918324ec46045958b0a06248648fe30b29429e0408e36909f213c853846ca2c34534236508786ca191c8434839907212ec45788c4908b22bc422515f8c6a06240e990c521914576452846ca10f03ec8434881926e22028add113030e456641f883503a5455e3dd843d21e145561f88460a1ab194c251856f21a94136329845b2099037606e8020a2a716142ca5151818e085a8a7c635031242428a6c83d114d421e843846ca297127c25e514991a22082888c6392221451e12286f8a11b06348465145831a08528a1c84b112e0f52403c00311fe201a8a0c1af03ad44fe03d81d8a27b061410a4fbb8c96111c7dd506f8ca241ba89dc64b08863eea89cc83d104544de0e984bd118620da473c90b11cd20a64578828a26b074c899c835104923464a688d094330dc450c50a18072038a0edc25b2141074e0ed85ab03a542a62c286350bb642a40ed511d888a447287fc64d048243fa2ffc60b0bfe0852898c8351151241e2ae862f0c8a138c8958821104e253449588d1120e14bc2d38656a25f16ac2d483d4a25b16142ec818d0ece18d42cb459b8b0e166a895c0c70aae04ea83bc58720ed44a637085e100fe127c2ad84bca24f0d94216846ca24b19443c987de9fa31e747e890d6a2470d945fb5121821609327a7c2791e9d43d62ed90f4a23f3d7427b8e62a23b09e41ea4875925621d22cfc5870b3d446e0928216a23318ec0c390ef200f43140eb4fd18f82113c1049115083a3f4480351178342066401051158ca6072c104823ca22708048775111818e084a887c4e50c4d44361ec83c8a137194c84d510b8c7617943b190b4a213) (ReplayFast.packedGroup 6 0x4c562fa85f901294c4e057834105894c460148fb4a61f01a40318548a61b00bc7da530b86920b12984c09f06060ab2874c5f3048a43a2983c49f0ab214ba982c11522294b2601c814125914c0e382872a83bb016c0ee92faa603133c358803f09314bfe2cb8fe322214bf635686b50f651e9e3c486e10f4d022e2f6808b033a07da793ce6b1e660b7c7bf4ef385860b2405482fe892f00fc35884cf092d38a6173804301d1388e005801901c534b62588d2c9c43388c14f829905463882711ce2305420a547144e239e4e388a773c71124a9386e70d8ef305263b9a97dc03b01294be679f82d31ce94b9697c92e51cce0b5472f52e585ae4b9297cce791e860b4c7b852f7852a0a6479952f58026005487d52f3807a4bc635c8270a5df048c1bc52ed86860a22975c0c7027d4ba62b4865ca5cf1af4137512d8ece44b2972c2df1e5d4b8e021826ca4c7498c42452e19f72473296fcfe1042d44b6896818d11d222441da52dd8e220b0a793c29b1e4d4b6e10b9139a27204ea647cc8f19e20e2466452d98366401e2ef9006a5af005c0d452d59f724ab407152d3803a007c87d48af8d7209ba10cc6d7115d0846108860104314b4636687a0a59f14c42fe8656a59b1f843f1879b21b94b2e02292c9814a0392963c0a901c94b16023804b0b394b0e343868d0e994b0633d874ca57f213446b884b0c9603d424f880b0c07180c2975203a406212295ec5e503ad3ede2f3863d25721d647db92baa56f433495b90d0a5771dfc35d859ca5734344866817d256f01240d152b58c2a185c20e52b3800a0392958d073051d13ae2758020a55f188c11e50778bd241da956c041008a1672955d0fb0fc5040e081810700414aa6052811aa54f437487ec7df21fa1f82952c8f910b94a8e35d8694a543082411c529f920a448a084c4ab0212152294ecf071d660ea477051a3840a468a94dc2030f7243ca92ec0c324b94a6640a8916a00f061c317900722254a5e01c80e4a52b138c298509183164242949c2b3082d4a2e31087e0a35b07248d651058c7e4a2a637ccd30ed231ba860c1890bb607ec86050f3871210ec88290f2a523042c11d44df8bde15e426f528f8bde15e4332528d83f645aa945c5770cc54a262f2807d237943ce0dc90f2a1c7062c871528789da189a942c0fb24b3496411250f3887643ca848c633212143060dc90c1232d4a0e3df87e4911f165c44783b2a50318543ef527f8b7e198293cd279250249fc7b15281859a0b64733527f85a639aa93ccf3324f23cba93ec2cd05b63dc293dc2d51efd49e61678e5e84eb011c35e8274834f001c00b81a6a4ef06bc860916aa4eb06e40d98a74a4e718c42cb527189a2130c2e8526f8d9e1b342e85267a4ce3c52234c6530ca211a2936c1b303ad49ae23d9152a4d31d9c51350e38c66438a933cf0707563b820edc2eb03b5455e159841c91cf0ae434a488f91ce223a881c91310b90f4e0d98389087a1e348ab910307a53916100863b042d38267228e0902623a12814d02909b149960c381d6a4c720f410b52619086227a0d5c07b03a506960d580090349438e0d990e2a13f06bc0fd85db031218d48fa859711be23a48008845213e087292fc8ef10754936926883aa4bb031c05d847f1176000a92dc04301c540d63859034a4b3475429952578c26197292ac0a9058940a601f9028a4a711dc313525180fe04f2927c62b0cad49368009206a4971b2c86e52498b9e08f2923c281004149161019243887e0882920c04304e948fe35a923d8e0a1a52902c0f5240a14c291dc0f5043948e645d885ca46f1d0c39f8694a46b1adc24b48db8fba1f7c39a842311b614ca7ddc1fb1f7548ce0fd821ea46312b42e8522f8f7223ba46dc8db10a20882916c769031a3b6a915c83b20022344905d20b043948a68008220a44f1a143bf52258d76124a911c7c10fc948862518546a43f07ec10a521d86923fb290dc5bd0b9e07da90cc0450929485e311851ca42b127c2965213847a48460888113004122be03188ae908f211c32b520f8f261f72906c6bf2051482e2d9852ea41311e426e52078876080c8cb52058c120872810c5e72041480e41e8212a40301f40e951ff8b96153a8fec0c723a147ee22d8236a3f3011424b51f7906a28628f9c49f01ea47cc50c51f5a336165a8f9c8c1097947c62f78660a3df18cc0c587690b2d47b623c81850b3907662f187610b4611e40ec84baa3d7188428f51e98bd21dd424490cca3cf02e428f51e58f3a116c3f251e3919a21028f0c0590121477e22a91d8a3bb02448edc011034547663e087dea3af1f7c3ee84230e6a088c29891d591ae21328e9c18b2121474631c883d1192084c8e7c60909f9473602080e2a397139c34a51c9841208f28e3c03b0121471600b81a2a3871a143be5093a126164a50cc84b11aa28620ecc5b303b147062d984ba8a871c342a184eca37f128c2a451bd836607628ddc49f0a5d46e601f8494a36f1ad439651b589ce189a0e3c1cd038d46ce2f8865ca36306bc0fd821ca35f41fc10e51ad838a00828d5c235041211828d4c6bb092d1e1627285468f031e1433e8780a34f17c433251a58c1214ba8d1c1c5030542d631c8189216946864038676a33f17bc32e519d8d62125a8cdd08f03a9466631e85e70cb920ae3fd882aa32b012c35f82748a5b))) (q (q (ReplayFast.packedGroup 6 0x4fbe15992b4a7db07ec4a653eb885231d29f4c42f1941326e2238c9aa31f138c9eb479f8f3e463a9f3c37117cd4f963ce844f24454f8e35b8492a7c3138c24f855301f614ba9efc62b176d4f1e2f793c6a7bb1c5427653db8aae23629ecc36902753e6e7cd84f91ce94f5e2ab852ea777170c3ee504f8bce413a9b9d3bb26e632529eac5ef094615b426d53d384d60bda253c475094d4f46410813aa173157c85c53cf8bce4ab49d350298ada128c2f79029212d4f3635b86ad09b14f2e3ce84590fc94f26801813a8b5b192c2d6536b8f3a1f722d6c4e301ea155c9b5821d0b5a23b442441098ae204229e3c56d0cb94f16271896ca787316c1b28be68adf15bc7ed48f591ae23d29e0c4e311a223bc2d6852ca77f010c9c352278cf2489a9dec67f0d221dfa9ddd3730ece35929dcd07305194e5633c9394a76f016408b520d80964832479c80b11e544ce899813ca76b0f049d9c04704e54ec626a86f6a75f0d147fc53ad814a045a9d5c17d07454ea6143828900ce41ca9d3c5e7209e46a49a353a5838e17429d1c0b505914e8638582c6a73f095c12d82f4a33b13248ce539d85020faa9cdc17d08354e6635c8272a72f1c2c39553958d061caa518c0f50a5d28a65188441088e28a29c9c059011d4e4633d868b0ef94cfe35e82ed267d4e3e3ce87e2a013194480480a90c4e1efc163538d8eb24de29c5c3530e99475e27191d6a45f192c9175389856e10729c3c6bd04e54e16087854aa07f193c251903ea7070acc1aa5381887e45aa923c89908110d6e1ad924706b14dfe38f80c909fd4df64d689b100414dee10e80ed0a9d4de635e877ea6ef152c2a784a30b014dd603e81d8a6e71d8c3b28c8aa6e303cc1104bdba03607da5c4c42f0852329a5bdcbdb16f62e229b7c005000e045a84bc5ef0ada425a9b6c92706de2eda9b5c4e301ea08749b4d1d50a5d346e3cf84a91fe931ee68d87650ec631ea68dcc830ece346a9b3cf951ee210047c4536588ea16242e840db81aa036c0104f91872a06f40c14f8f9f2a3e3c2798f9096f710a45bd509380b200e4049496d8b0a18c4476496b92d625b401044b98bc218dc23d8763212612e2917c203245d4d8e22892a0a4ff08e411d861724fd46fe2b791bea6c31e743cc83a0a6bf072c22b823aa6bb15c432f85bb0b7e15243118234a4d718c49354b7b884a10ac5bd50918ed24242879c20321e5454631c9150a4cb06cc932513f8bca44fa6e0c2591b814d6e0b28384887b10c421e5309859e4c2293dc2cd24f546f62f291bca43f18bc90f4fa38ca23e8a9acc6cb20d14bb636b92eca5d318fc9744e29815238a29abc03d04d947ee0e591faa3df176c8f74263849e098a48cc03112314d1e2f3934684eb0f1c13a53519fea466429d93078daa1d3287cc63b21f113ae2a6854b095613aa81fc587207d14fe7fa86d50a7e1d3297cd0010c961ee484a82030b5e23ba2a1c6270162150a7e5c4e31f954b7e1048234a2e3138c9834fa38b1211d42fc87930ba13cae7d18fb109f239f2716c47308ee45c2710c5e70c7a4332488c4730d2219fc2f6859d219a067c3bf462b9c4218ac4888f2b053a38b27a8d2f91ed91ea62c484750f5e1ea42e8440f881e189a79acef305ed38ce3ce93508c5738847198f3505263d422eac62b25be17529aac5eb0b394d4e2fc858908ea1e5c9a8c1c30ba13f868918fe122254d3e0e785d0a69b063431a9082a69745848b44707a6061cac38387dca69320f44a185ff0f994d1e31e859ca68b0acc13582f4880b114c8ec4403880a182c201493f8bb624fa985c0af0e224c2a24dc0450d6e126a5ecc7e91a512f5e5eb8bd10ec62f62518ca37087628c20edc0a903b51d7e3af86948e2f1c5c34a490b84a2242a835d06b0721360602e808e9afb35f46c05343a54a1b92978c04325e14d06359933f808609c299ec3dd26531b4414449978eaa0e424cac997132a441a8b5c20322d53776359803d04e11cbe37986830e5d372699486510c9a37746c5cd770fe235b26c4cd89053a37126becd7d1b160a746e44d7d853e35f299dc6d70519376e26a80929b831a1c14280209b0337046c082a11bb54ce6368828ca66f017402c8356a48f0ad49234d918402442a5cbcd91172d326e2208c9aa62f4c5c13347338d461cca99ac6d100ba0a32999c6fd055935f61518d7ca65b1cdc6ac53238dae0a226fec063050d3776328864d1bba4ca43fb8d6e9bbb1fac9944c49989203d450d4dd98df61c8a630c7f70fd63182629cc4b0fd2314a6e7cdc51bae0a446e74d9b80ba0a2a6ccc05d050d217e368828a87a3049c1bc408383a2020a189c85f26590c461888d9906260f426cccd991bb10c466cd8dfd062237726e8c6a90eaa1daa5edc437086210ac5b8443d888e10f45be4bd397b22f6c3f48bd29b97014c9914d918876336a1e8c30106520c946c883d11b9536661808315061e36641e88dd0a6631b5c1454d718fde1fe43fa8d70a637193c32980a526354cbe38082aca637050498d532d80aa0c9c991532b80ba0082994c6510c9a4c9e6938d250fd23472992c6cb0c9e19443828748a6471b2413f53218c9e19443a7531f8e4e1a5298ec0af0ea1493e1f982488bab175492748f991f221a298dc05902314c6636b901ca62f412415643d18c9e194c057806302410f3e1e885b5079d) (ReplayFast.packedGroup 6 0xcc12748038f561b34378424f9d960a4476240c180720c041f081930f561b340ab80c107f60fdc0e881eb074e1d6c16582ed049e1bdc37887a1095e133c34b86af0f9e114c1e483a5002e05cc80f8802905b00d4a564803900620b401980371da120b676080351e79200e41682671e8e3b044018f3c905b214c42d88f7117211fc7d08f6b1eae1c0482848038b2252b23adc1570709093e3ab875b0791064e1f293348183055c01c8fee817b07d426b809680070ebc2c8824f0d4e11bc42c8267017a000c40188bb105a14440668192817b02f406088b7032521662c8846f10a6216442d87fb105a22e40c980bf0a2106460bb8190a98f1ec426886f6871f1d541c754c58d520ebc0198264a987028482a80ff103a21c2a60c00f000e0a2c15a8270a97f072ca3794bd8c4a08f2a5dc437128952e6121928e8deb1ac437a519f8af2467aa5bc245221143de2f190f6a96b17dc25380210112136a47ac2010f7223d29e8c0f5240a4f42a59c8e124d552c60c588e123dd5116468900103f651128f1c639209e38840c2847923c608427f2c5711fc952be0e0823f020a08d2816c1770b221d540c8902d0edd52b60c888b7916e120a49ec5910eaa24f2a54c5f50be21602961ca1d06e231326bcc011002e046a6b8c34f04321b5c08e92c30e9e1d34826867b21b92f665ec8d791ad51fb66b88d270fda34725eccbd91a3d432ea548be6873b0e74865817f03ed52ae9ca9068a9532fb43f98beea94f40f414686d109b9529631c863b1a8935f69d482890da235f2a51c0af05911be612186f8a943115410491d91faa173c985823ca93f4e6417d826ca93b00f4a4dc6b304e53bde39b8ef6a93302bc16054978b1a161c0d44bdb8bda06745ed53b3a5ca0bf45db490b878e4eca459c69d121611fc4598860a92b07bc047546982623862924c00702353c9e79394688a87150c924459f8bda167aa49c3ed048d5246319947ca57717b432092bb21a50cae13c832aa91f1e0c9aa877ea91b0f0c9c3548b80aa0c3413f4f27a9163c9c16c8e78a9170b7c16d8e6aa8d33d0ca348f26a4173bac75685911dc945268399230a2571e341ea47138e260b0a415c1871289063e415818ea0972344800920a8acf159c825453189c6155c07b8531229244aa0bdc17b0345521e2c39486a913460c81f94878b161e0a8d5c241037e46aca42546f8f3a1f929aed06f0f3a0b2438987dc9fcb04349ae82430c26185c2a485cd0469088e2ae946f1fca24041115485837e090411d54838f821f72a40c7ad0d5e489c37a547f88161d4238ac715058951f60c48944a8f7080c2148220a6f706b42e6937aa8f30fc44d452cf8f3a1d1c22c87e28c031bb437590dc8447088c11085ab0c0148164689001240949461b892509fcb213496788d70b4e14ca6bcc7f71af12e263ba85eb1fc92dee5c48b7aa6bb090c9ae47a78bc21e9a935c5d724d5424e0a09092a7471c549d152ff8c6a4bfa96ac58725a94d2631d9348a57f156c95f54778366446285ac5db216947d62ed91f4a843508428c51ffa3fe1f8a03cc079097551d61df87590f0551ce3b48cec986710bc2198c32a8e31f04907546f8aba51726bccd290fe235e2911c453244551b635e8782a8d70bec9cc82f4a8d30b7472f54678d6a1e0a74dc2db176d392e72581311d35519665e80fb1861516607d9458a8c7349c695c7e91a492f665ec8d2aa8c315ac0b6545f8bd6434aa2ec8d1200203d48d2c223044216cc8d2545b86d228b29ecc0f327b151662198222a8af13a405b545586d230fa929c58924a5514e087856b28a313942a548b7905a22daa27c36f180551362ae8cbca8970dbc1b88bb6a21f193c887449189221672524c0fb1491481607a92050b6614ca921c2032485512627285672441511e22990fc8c03180432b544589c6482e07a920aa59f213480088d712024b3a921c0f32485510e1bd8c0e832b06f40ca81f6a88306242cb543f801600740d1543da1a2168c2f49012a8770b5477d417d82fa50e602381a8985b10bc6165437830a43228d4c59d235243427c8c1951f2150661bd9418a86b44f4868543384ba09641f553cb867a4f2a5c4c4371711112e1c9844aa86318e44a2542f83f6061c93b4dcb852e372a9cec1cd273950b68009094a857097412d8416a7f315d49fc54298e8e4882a13c79d089e488c1f584cd0841509624f85530975508e2298fd4a287018c146513b8d6e1ad486644438372110c89d82792285508635b872ca83f0d7c0b850e58ad64392370c6e117a95076341872ca3034604204541b80b20082a0cc2b305e9505e063847b12753e461058f90a82b31941b48a54a82717f410b54118c72033410b540f97de0dac6104c5598aa03d451053c9a79208829f7c45327dd50361b4813ca8171e7422c87de985b10cc61648f191e2227aa04c4e50ad614729b6c92726da284aa03c71f1805501622992928cd70e443358266a807031410b5401866e0dfa225c44b25254ffe95680e4a7fb0d9457852158aa648529fdd0bb27953fde7fb89f8a3c7138c8f184fca7f3037c0b8465f8be6197a247c48f1c414fde219842f186948a691488a4a73b1e749ce53f58a72174282bc59d20ae4342915c0f509c648ac10b5209893a48229f9c62b15e14fc60fd81af0bca4462407c80f11594fb62ec876727d9)) (q (ReplayFast.packedGroup 6 0x90488486110c2a185c2e8920f202a08d2450c241047521ae317908290bb07cc0f185d090a34ea41f189349027127c2f28813102243da406c7890885200e24f92848fdb1ee420c460da36a1a520bac56928a103e6034828a817f10a4271863903f6192c477860d11da20ec42888a111a6085c864947b212a102490a802d017e05d407c9055100e21c23b7c5f10f261eca3b5c84f232d1c5e31e901b274d1a5e06c80e1004119a60e585c9846e448411e4565a8de1e7498c83ea89871e4c3f143ab8cd219c48358266871b0d04368901c855716242c5861b0c3a1c5a137c4f3096611fa11dc5f30cc9064e356906281d31a2c39640278b224104498876c8007064c782826f0006367c6ce8ead1d5e1b4482988591cfe009c75d86ad20b61ec437985d10c86460c261806907ba3ae4332828b066e3af43f1809b8a521fb2013d0531cfe36746cf86d110b21a9404d83dd01d20a2c02e80691c1e174401487b1004e419c75c8eb7096604b4279847f116a23740198ebd0de219ec3a5874d0a9218843ef40e981360f7475a86a51b3a367c368885906020cb419b8eb11d7a0b54155886d10e624bc49180e90f461eb475f875507561daa074cd9d1b3e009c8338eb91d6e13cc6ec409ba0a639fc6ce8d9f0da2216499a82892672190c7078301065a0cdc02787b11d623af401382d51d7204b429494c28007064c782826f1dde08ec001838d0da203aa019c5290ac9000e11d838d20a61b440bb825510ba000c6de8eeb1d1a36fc42c906700661a9478f846f004e3c8427980e91c3e0144259847f116222e443e87fb10b6026c05088ff1e060b2c19682c105120ffc158c3cb110503a6368933500ba0f741458301065a200a013d2710ded000e42e823b071a414c36881770d42000c144828b267a0f2c1f18005001e01741c7888510fa22e442982b1004e23fc16582c50cf61bc2013cda71b4a384c833802724163b94241891909de393c17180e885631d5442e81771df617247418ee3063a0ac2001c6a10eaa0e3482986d102ee0c04199832d05621a5c6d58da910b2419c77e859100060f2c1c78885110e21f445c880d10a614443b7871f11fd000e6d48dab0da221648338efd006605dc99c8005001e013c0018e530f9624f427784f31dfe057c07248598b7e0f8c32146978b921bf416a885310d60aac15680a11d110ac67418ee31dbe1bf4158438d8da21e8c3d687b110ba21641808333065a200c34b83cb207a4ce4033838c900721747758f191e06172482482aa8d2f05dc3aa892d071d0e3642e81770d2e22dc3aa892d071a10043e588031dbd24b63508887101a1dae3e5876a916f36f46df85d090b31ec43d686d105120a2c99e83e307de01a442c485d87520eb477548598d2e21742e8865110b236fa42ec61d1b7a1f7c42cc7cb1932320c21a8c2a8d2f36d46d985d084771b441c3929d10ba0a24145933d07c601a411d8db51b663c5c2e887b120b508ee99e869702ee416442c88570475216642c82e506fd08ee829933d0da20a241f1823b070e105c45b83ef16ca30942198c70916f1a5c82c485d870e4a74199832d066e105c788905b0f5a0f243f1885718ee3c243e98f1290af215c784438d87220e343aa83cb1b7a36fc321485788023bea335c86d10ae22043354697a0a61b440bb86970d621abc3568f1b1e4a3ba474583af0eaa21741808333065a0cdc78b8f011e461c04158c0a108020ac4815839090bb0ebc2c8803502ee0a2414583cb00ba0e3c70e888510fa22e440488530902064404094c490b3414c7458dbb1b721b443d687b11e4a190c1e583ef07c60f741c789351e2e2014180832d066e21bc7808f230e02028420082b090073c0c6d58da91ba2190c49683cb10fa0e3a3f6cd0f1aaa1fc46ad47d79842303c3fb8c1c8f431fb45ec426f9dde1e843d8826f1b923bbc6d786d10c8509be35983ef04e6218c137800500860b841778eef0da20a2c18087339e163c4477d87331cad1e8635990588c8740f414680670ba1064e2de85cf0f56190c1f2819303ee0fea321ceaf1dda190c70a80270d9a1eac8348ef50b9616f437b86f1095e1a5c35986b10d5e3b7477884db1df20ebc2c884811172216c47f82cb05be394437ac15f0709190e3d586cd0c863bc48348ef51d5e16f437886af0b423be43e585911ac919fe806826681830ce419d80c08c87133c37a43138626190c62e87f51895190e3fb87f3189d0c4e6348c5f0ff23142132c31304c9172616a88fe87c3003c003809281831eac366906901810e9678282911ddd093e0c08ec11e8e0eb479c418183023b341d58eda83030ebc1d48f8c82e7003c003808e81830f843d583fb0f561bdc26784d503de07ac06083e10f561b341fb817325a219f437841738b96153428d86cd0b92170c2de879908a61f5c33286f10cf61acc35783c90b420e940c08643002e4a1a060c3e10f5616f41fd81eb03de22dc06084d50cca432a060c3e10f5622dc26783fb018222dc26a819306ae02a412d803907c21eac36688030cf619f433f87a1296a0fdc2298173074e0b1c16580390182064c1ab88b710061abc3598697011a07bc0e884af01520394277885910ba00dc127485d84ce216c42e88b9124611fc78d8dd91e39216642c8ec11dca482ca56485990b23b9245bc7ab0ded216601a8eac849f) (ReplayFast.packedGroup 6 0x3334108883b107e210447188cd24d632dc7ec8cbd0c8e155c27184ff0f9223bc1008ca10a5a3ac63c991de8a5b18fc65c8613162601c454c8189018e084441f88e324d632dc7ec8cbd0aae14b466849ab836a330c6598a2d135633342f8865d0aa22c4c0388a99031239fc6688eb1196e01f48af81d32966328441b8cb9104e15a465e8c2b035a47242288c3101ee5032758c5f10cba15445898071153206247e9856d197232f406384e31d5e3284108852d80e22a64589883b107e234441a90f5035a16cc8e4852d08a21cdc6184eaf8c9218d42c2820122d21eec92f4e7f80e22a64589879323be32848af8bc380f62f0a4d5ccc30ec6333a0dac9ab198628b46638407036a32845898071153218bc2ef8657120a20d412692df035a43d20dacb1300e22a640c4862f0bbe195c0da89029b4f32dc0ecc07d22c607624d5c9ab196528c60d685bf162601c454c90cd21a211e40c281d523fa01f44d7ccb90b3632da4d5ccc7145a101c5898071153218bc2ef8657120a20d44608903107a09344d58ca1041208e422a8eb093571d845898071153208048649151030a32e42cd864126ea32da038c07119a217f465946ffa00248ca303c7eb19a1101e2038563196d08ee122823a8bfb1fac667447d81e606da224c7790b3d101e2b0944d1fba32e20dbc449044106d673f8b1281df06148884071996601c475f8cc6817f49bc37940798c221742038cb1300f228b403881bf04823f146508ccf047644242a886170c7e08dc11a8cb908ba03b40638db32272391203ccb1300e206fc1208fc51942080466787b9047615448748cb91fca32f42718647048206fca5b9021251e185c6618cb7046a25b424f80ed11a614ba038cb13135e26ac5ba8ebd198e32cc7578ca100e228b48748245197218e466787b90fea33348d38ff320424a3c2a885710c2a330c65b8cbd241e161424f80bf08f61cd438f8fca80e32dd47578ca11d7a331c2f98b1300e2154432e86130c7e333c65c80c70aae157c7608cbd196e50a46184071962632cc7578b751b4e3af466385f303f601c403c8c31211a32e431c80c7042e3ad441d8cbd20021d1c11080ed24ae152a05dc0ed0e8e05d203ccb1303f63b2c0638ede80e3048c5898cb31d5e2dd46d38ebd198e07ec038830101e63b2c22f80c7197215a408e8e9e80e32c4c6598eaf19422dd46d38ebd198e07ec3e789af135601e406180c5018e02ec65c85730ad232dc65e849f01ea5174a3d883b1092213444d88d70a6628c437f86070bfa102420390c9055a05dc43688730ffe228c03881b720a2015a03cccb31d5e32845ba8da71d7a331c7628ccf162607ec4d789ab0c761ee4722883b107e400444c945d25f223041109095081232f4051870301de16ac2d981b5055a15a42b6886d197232dc3ff847d00f13b160918b1319662dd475e8cc70be607ec1658ccf0c763b1407a8cbd25d232e40738731280e39e2771d161042d3abe7578cce9d973adc80193d89d5f3b2c5ba8cb31d7a331c2f98eae9d8b2c4c601944f018a4b6a75ac1fb018e155c9154eaf962618ec51687c103f63abc65e92e91972031c10b883b20023adc75a8ec518613abe5168eaf0aa2155c76fc65d0c7e32e2757ceaf145a03d43e08b1303f61e4c907840511b61cd46188db3093e14c465b8edd9fa632e2765c7c116262dd46598ebd198e07ec1228ccf0fea33343c9840504764a3c2a88571196e32f4a32849f11b53b163a387e09d83490c83f8e449d7f1fdc6674ebd999e3aee3fb8cb29d731dc43ba90ba9d6f10cc9b84eb5962607ec2118453044203cc6184eb18fe23342757c7f5199913b638784ec9d5b042c9b14e8d8d621eca745c6790d961e0c3d944f189e21f32744c6351b4e51f2741d061107d39fe41e8e53a2f6333a485c6bd121539463c992811fe5393e10487c108aa10722e6c5c70b7617342e0926f098e1bca719cf6f1eb60c6475148f984fe23e43724e1f8c82121428b4e1d88ba04543f286210c4a153c2e6823c9c2f40840f4904e86570d9c1954e15a4f20bd46074e139a461fcc6924e0f8afa166c2bf40a7814e0392651c42f0852328a6e8d47319f536fe12e825b084136ee0df82349b731e240dc843b0bc203d41018225a57e08926dacc6306d2294a6d9d45b186136ae4f487f513c936a65b58b8307122dd2616d36d181e2f541b68a3c96db2dc45b640b18162046a5b8cb7117661da45d14b718eca1d9c5d24b5d9caa049470b4b5b985a2d745b8842716b52d76212842d16b9369e21493e89b4b194471941c183823ffa616c429185934a614681e520e5346616b8f2c990319e4a0e4c71a72246da512ca2518e2292a63dcc7b1a5234643b48c809b3f131402f84ac9aab096412d835699074dcc6b98c930ed2358a63bc5d10e1a4c1a638c76324d1313e2f1926c9857127c32385e30b0a062431a91f503aa1d84418883711d6230c3c3914b0dbe1eca2fdc1b324ca061c418883311d620f430285fb04293096837871325ba1f7260ec46b1e111b36366926f098212642f586f697b31bcc378879720b92d965b2927d24f63d8a5b2cf331e860b44797493da0fe24b249ac02120724e22498c49f0ab603d492c4087810e02340f29230925f07ec8bb892d0b5650b441d492d8c6a4512491c545023923fe11f9174916f17e43c981bf0ca6)))) (q (q (q (ReplayFast.packedGroup 6 0x1e3422382248a67127c2ad8532917f1874907475791a6235437488970c0f44bc2cb443b89c64dfa0dac45120f905e6217843b19b103be0c4915280e3333c0bc8ccf117e32cc66781b519861d5c30a863f197224343038b1300e22a640c480ef241e4a3c8d38735196e15c49358cbd1277237c4689214921b2c4c0388a99036a330c0c48ccf0c7603bc1218cb316ea524474494bb0846240c66849058846240e3c991d88eaf333c3ab88bf999a1fd4659475781de467c65b81b5198601c454c8b130be2198432e82430aee2dd465c81af216906d666780ef00e22a6458981b50c7a467c8cc9021196e15dc12185e319662dd43f587f5035e07ec6688ccd0f2616d488c8c6c8b6b18f42f387791c423a3488e4567835e13960fd9118880f061410941799d76331a077c9ad136228b42da855101de466466384070ac61584a2689ab196e32e427284a3289212142f490770c82387c2b384db0a321ad438286cb20360164052869526fa445c3ab8179291103be66181b5199e01c454c85db01de2c4c31a81890b2e238c4a388e9108a16d42a88a2d0bfe08443e680b9018e1c6465c863f1fa6147465b84e50ab632f22fec635288116d65898071153228b42fe8cb9018e16d46368187042220fc41a8bc303a516d65188ccd145a2c4c2fe8cb9018e06d407780711532240c2da8cc30bb649cc4748845042116d60da8a31199a17c45168b130bfa32e406388bf01de18f43bc90cd0b6a4b2c73e49038be201c454c8b13030a0624661863d0ef24342470d159042117f665988e10bfa3332470c1b51fa632dc4708cc30bce4ba465e849f145a01c454c807d0c7e22fc6598b13107231b40c381d3106620f466787eb22f633447588ca09073178c3bc8213219a061423c883891c328b40388a99036a3f4c65b807d0bc603bc589863503122384a2048bf836a03bc516807115322c4c5ba8247213e40846614829a51647fa3e4c1890bb64bfa27fc0c70c7a179c8a8883f106a07540c28717279e381a241c7fb1162120a109c77928bd06d675e8cc68273003c07240ef962601c454c8a2d02722dd40d781fb01de084c0da8cc70c5e448c4808903200220f488d821c836b28b40388a99042601f465b806d01de04e45ba87611dba2c4c0fd80711532031c27f8cc30312176c49d81b508f220ec9ea9445197913fe58980c70c7207ec0388a99035e38848278479030a47f4888884910821f2410e88cd197a03b427e84e11fb1084e0778b1302722dd40fd8071153206bc3b08a2d0426330c27f8cb90c72031c4148e21209e11e40c291fd2222212445f883310821f2410e81d5119a32f407685e309fa3afc65b84e11fad20a658984ff197218e4077813916ea01c454c81af20f2331a27fca2d02722dd40778213198601c454c81af0ec22c4c2cd8cb70bc613fc0ea8185209e30c466388c1253d13fe516813916ea03bc1098cc30ec2166c58981fb00e22a640d78831106a4004482923b043a448c65e80ed198e3fc42b4904f0956471c71d4213962607ec0388a99035e18d40c485db03aa20c44198835200220f43748905247606d48889153224632f405c8cb908f2331c272863f0ad21462077cb1302722dd40fd8071153206bc3b08a2d01de084c66181890bb607544188833200220f410e81290369084e51687610aa226ac8cc8cc681df2c4c0fd8071153206bc03e8133025a32dc10e8849107a06d466189ab0b36331c65c80ef209d06d631a8189042504e66598139198628b46678763199a39fc3034139836a03b43b08b1300e22a6451684ff198e04e408a89ab224624144868cb3118220d44148db3186204ec0638cb89357158c2b089ae827301c454c8cc70ec22c4c5168cbd289a383c8918905106a369c0c281391972166c4d5413980e22a645899123121a20a448188c91202234406384e30a5a4f5c8b8813908f2127465b806d0bd2136a6d3c07115322c4ca269123120a20d44608903119224044688cbd0ec230c465c852d22e211e465b85e90b4130c63b080711532166c3208da689ff1d84710904f030a11e431e85e7036a03b45898a2d09fe084442087c9104e32f408a8cb31b6604ec2a8865c89ff1d848278185162601c454c8a2d018e32e42cd8cb700fa45643b08b13209e0614667863b042a18246598a2d0ec2413c58980c71972166c65b8185036a28b40388a9900fa03b40e98831106e234441384ff022a32f42ad91ba89ff28b46188ec5281906d63b081b50b6a13fa41cc83903a528c665985fd8fea333a2daca2d0b6a3284710904f030a11e431e85e70bfa20fc3e48835197a01c454c865d0ada26ae9008cb68bfb2c4c82781851ca516d682781851c4211e431e8b1300e22a6451689ad136208242fe82110bfe031c65c859b135632dc65e85e300fa156c24f84bb117a22fc462894b102228c40ea91c90b6a108c22a845119a230c439b87d48bfb08246598e2108f218f42c38653145a26b44d88841119a1f2465e89ab197217f4762c551233117f658980c70c7213f427086270f8217f46684ebf80e22a6424e84a3196e178c85c49ab8c7a161c2478175221e3fc436a87c28f932104466883f118201c454c8b130a5a32e42cd8cb70bc601f42ad907a8a5b18e406393da89ff06d45898071153228b466185850c6a06244d586130c7e333c65c8763018e) (ReplayFast.packedGroup 6 0xe72480c8d512e118b60e8898d0c5a165c4ba88d513b118b604c9001120210a40d789d313c2177c2aa89cf12ea23543178af713b220ac0c28213134d15562aa862ca03f1fac4c687eb03a240642cb89751c3e276280cc7eb0fe227822cbc473001a007c9a385971c4140360fd900ba18e4502802c7971fe1400e1b4846c9fff194c1049252922318f4488419f8bda067a7f8c64d0be24d927f7c7971fd3194c0e593648e7b175c8bb46198c3a18642e8473b8e7619b439e4fe18c5e3f827ebc42919f1369e19a901c925324a445188728d371a6c25a8da69f871af4a3a4fc1845e0d149db4fbd8ad2198a7d0c5d7233649aa701c1271c053daea4687b2960b029495992a896032c04581847b16093cb60d4800524913c9646684fc9e47218c9334f219c4a0a5c7944f1f91ae485278ed00b2036023a78dc38708313c6622d81cb0b921894a054f0383663f020cfc19f0b413bf60cf821290170cf41c0422581ea0892302d2bf1016181491d4e8383164502729c5e321d9387e21b8edc9a5b116c9c74c1f81ea156c24f81af23ee43da60cc6371d69302e2b8823a980718e406381fb24c63ef25acc0f716b12ffe117811c97f3409c8a44b5783f624fa57fc00b287e4e9a57dd1991c421ac470f4af783f6487c83f821e850318cc1404939836624e2544c8931f852a1601d91dc924f3a0c8b447d78b3a165e3bc81a2873b005400f81cf26c90a062eb859683bf15d428e41a78f26130c92587de810f1f5c60f8afb034e249c14085f10f261f3c607808707e60e740ef4087810e303c60f8afb034e249c14083f5151240845424a89848a0e12043cc1f15f61e4c0d38c0f124e0a042f88651176e021c0ef83f3150a161c8108e1710ba07bc3d6903d0cad2a1660f8afb0f26069c2028aff17fe2bf46058b57125e30620efcc0f183e2bec0d3892705021f3c1238e512042077a043cc0f183e2bec0d38927050217c43c987cf010e0fcc1cec39d2332197430a81df0fbd0e7660f83f315f6069c49382810f2615e42bb85b515fa2a246018b57121a30620efcd2d1ca63062043cc1f15f61e4c0d38405124e0a042f88651176e0fd4a5b82450476184430a863d1ca24a3c2b8920f1dfa1d141a8808702d20e7432b93410f5a2a140ef824f17fd2a162e881f7095a010480c42818be21e4c32883f108b2130c3ef8e510e8e185430e82470cba467c2bb816302ce054454283e305012a1622c87930fbe189430e861509861d043a2874707e20fbc2f884050ca22edc32b8fe90f5a1bcc16386b30d62003c00380171c4212b40d1875d0ba2093c0d68a8517f22bda493cc1f0be22bec3c981a70ca22edc22e8c0f09861f7c72887470e8a185430e86250486197449383851e060fbc0e593652866174411e8d9f202a35c430086569e07307c57d8793034e10146018c0b084a3dda0d3cc1f034e1f5c7818afa9e2f11b48428fc69e072edc5fb8c0f06ca17c445f837f22ca300a780c83d22a1248e7a68e9906323d8a32bc7b325ce18aa0d3cc1f07e22a2460f8c0f15f641bc3eb8bf7034e109c605437da02a08f20d3cbb717ee303c1b28793184a0fc41f7865106fa3c041ef83dd06fe2fdc2f88f4d1ec6375418c831b0ba23a647c08545202a0194491919f024218f40d38ec922ce195a780c37f1eed0df622d8f771ca2090c1be4eff9c4e1eca45fc651264622fc9d44efd869a4c8a24ac04909293be60d990f69deb01ec8af4afb95f6303a32bc65715ed3bc631d882a9dd7227444b83ce97fb07ec8bb4bfb80f645ca5fccbf917fa42d45fd4ee9a45211b2772c62f22b53b7e1db83ea9dbb18d4a3e4ecb8c723ad275fc1871d9d39c621290ae9843031c7384c1d983a3c1260dd0c524d9301684490c522d130060fd92769027191c4094b5980fa44cc87b4aff96b2306c6008c05269a2bfa57dcc210fd6308a407c80f08d9195e0c5818715f518b631686569d7b0da439b85309d77178c24f85fa9d1315c41234e7f8c7220aa729ca891806243457e4d2d96ae11746114c1f9842303c3fa8c1e8dcf014425a808525321b9a433c4f51a5903f618c8055200a03f440e88669c3f13243794e0f989a316c6d9c7f718c93336285919c9267086c07e49178d6247e2404c3372661009e013943b05963b848078f0a8f4b17441f293b88edb094c05080510ff51b8e2c886a302ee40b438f94ac8cdf0b2c1bf426d87ba37f20c8c3dd2645009e38c943b1dc232840218efb05a23c1435182cb04da4d0499f83a71e1e3c546668eb3006a0edc7838755032212bc3d2802683231e943aa80350b221a8c337876d096a24cc70c880902ae06440e880968cdf00d43518da7004e22e433789170dc5333616580431999369e01a904099a30b2c8074ccf808e33361e0826c998f016c0f2808e9987003c071499782ee265a65ec0a520bd32866508e56997350ec7884cb79df60b4c7704ca19e220b5c77d4c6d859e3bea618c2cb01cd2f0e2c8803516eb05dc3aa83ad205d0dbe07a81fb018a0dbc09d88211046412c41e941285030a048a44b138fea35424d5c24313552a66121909a946344c42364a2d8bde15b492b92209363234c42491a48d571aac240923904c524ee49d926a935f47ec312904c935b47ec31291e49357042c9af490d885e430246ac635031210a44a244478852213c90342258372)) (q (ReplayFast.packedGroup 6 0xedc21044a187ba0d2c6fe446185f6021a000c00104be1086152835f01720eae17a914487231b5c1a6828e860b162c2c4923e81fb08bc30885b9210a092a02bc22f04910006167809f01fa370c02b8701228221b44388819059e027c152825306be02e41d385870786368c6fa802d02ee00046f2920d201e13bc17d80d10a1204d46f340018eaa220423786a7100e243c361800080af015c2008de3032237ca157c70122821b1443988a30e710aa630e93ba81fb03f46e1427d8532371a07ec05708020ffc167809f074e0f0c6d18dcd1bea05dc18180fd07960fbc1c7880510ca21bc9999141261237bc6f9866d26b209f414c8dea81fb37341818de3059e027c152835f01fa1cd48a0886d10e2200440e8dcb1b0a36bc01e81ef22460d5c6ca845f024e015449940fd8606378c12b82a506be02e42c585891be6451413582fb0e0a431c34a8deb0d860a6407e90bb177503f604f846108c60d4410d8d95024e03f20ddc26b010d015e167809f00ae06ec6e183c31b4637346fa8303132e40ac15441bb859e027c1d3802f037605dc6d1405780ae0b3c04f83a71b4600b40bb8dc303770eac33582ae80af368c167809f04a600b40bb8057110a201443782af055219cc1808305100e013c14383dd1bc5015e0bb802d070e0b3c04f82a504a602e41d389970722220c33a86710f160abc43687ff009e452407682a50796013c99d81bb04b20b3c30f861d0b1216342e19339050e0d2c3f2842100ae040c90884a11b0a160c5e78a3706e2336a250c131094228422c1c43d20b237fa250c131054628245148dfa80af013c13b85830b0e16e40258269007a529c5db8c09181a301c32480750bae128402b85b6a293096430f861b0b12163405b802104d2021a8a2c2cf010d4506184932ea26700f4a4a513189de4832897c3dd2671448e0a49392a243011ca358ccea23b161c2c69438a22f12bc41751118d8e522a880c30d06e9372e1878dcaa18f1b2c8634c138b2213e4609426585260992459c4b5116543b60b3865ca167162c2c390b2a1972c3c0c48c8aa18f162c2c486ad2479430617a80869e631c143a64e8d807216242c680a5283539a609684f31d1939867bf8e6b05ae3d8a72dce5b05b20b741678f309cb7396c73082cd1cd1396e16882db1cb5353e809890b219934266a78d08a17319e433d874aa15f175c88050ab9aea427e3f58d72a13707ec9e445418c9e17042a086269a9f2c4c6a74b4f829e410a5a1cb4f0ed22d0a649cc9318fe1fd464a5085a156197283dc45f26d61192208c63f2605103e208840e9d1b09bc25988b511ba00ca62aca4f06d2316a524cc5501e62922249c493244a3a32240c4b5090121662e78858a0f31f04a2348b3805622ca6b8c2591ae141ae2f2926c887718dc21d4fc1815e3f025e1c6a717851aae01b86aa81df176c07747178bce1c5a612c79d184909be351826ea0cf0584a4a422381ea088a81ac2e9206906461a68190932f0eb44cb50618e0a433a2fec5db0bf9417e1a3947ea0bb18bca52505b88b24e7282cc03d2919414617693409c5b0bcc97840b5816a4f7238ac0b50e292e263208b88981f38b4222436386d20d8c6074d5586824074341931286b735541ad504b88de4972824c5e524ed41063e09426a05f191c9e0502d8bbe4502813c63d279d326e21b8c9aa03f41fc8a8446988d20a3c0339026908f18bc4234fb583f6500a74acf271c3b0bfc043437388d60dca404c05d101136ae1a7931893e71a947da44918c8212424f0c2d9010d10ee2ab843a93a70d2498e49b780e209e45f7499f9dde3c141878f1293273f142e790d693031d1c70e497f88ba1d1c08a8828894f46b401084a700d5088607d84330441111622289e11389067e3b08763033e292a475c5f3048d1d4e2e791de8d1b1e240d988ea878f43341e3859c8c5b3c9c5db420fa42a234c464863909c6191c23d893b12da083c27e4445a03e26244e2862d136e25fc222906f13dd1116006801f003600549be862d136e11144f28f49130111164cf80150d0e0a3c00d901f024210bc31689d301f6111422f8e9504f2264a222c9d301f611143f589ef13ca1a343438daa888b279480f868d0d0e36ac00d80150242274c34686870ea6119c22289f2a03f27144f2862d136e25fc75889ee9fe318fc1218ff2836f03ec0db4f498f2610126ddc85d049136ae3e0874d241d111639b84451d552bde2a888c789c6231a4edc23f037e276a4f0c7f513d117de2fb8da493b71174948462d8c5a36ac4e249d9821636ea297c55309c6127c90a852f064e0c541908f4884eb4d1c13a8e2093af116ca5f49cf88b641340e594bc934f1de42cd49a5a5ca021a423c8472465263e2a988c691bf165c4de45ad835e16b2316c9c513d218b44b0896b0c9a4d4c038898f131242641f989a4918f18dc2c2847b0bae48bc46388df09f61f2c2c949a386e211b24c7c62d12c224044c0c9ef12ff1fac4f44975907a4322480c1bf1f4518b6316890112d7277c3fb89e8920307442cb890113ae249c4b849018be23fbc0d980708c5b074480f862d0fee24044c789810f263fc40d689650b2e249c4bf49018c5a1fdc48089de8faf11cc006801f0bd619043eb90cc9203407c2f8864d0132212441e820303a2003400f801b002a165c480896b13b624ac3c989a307de) (ReplayFast.packedGroup 6 0x19fc35b87bf08b618940e5823d29461e7430e865107d60a9c373c8510be20ff2153cf69158a33cc1268187054e050c0a78ecf010e448417a46b788b6072c3ce861d0ca2090411f8a5106d21adc1f581f310a11ade3e08cf30f6a0e1c20c889b114e11b2350c40308b618940e5823d0f3a19b45a587c10f6a0ac4350824119e629445f4837108da3ddc452833511323c6c1f546a18c4a100c22d81cb047a2d2c3e087bd0d324eac767818715911a663ce83eb069f0d3c9c7467f8806116c0e5879d0cda2d2c3e087bd0c3a194462f8241151e061c76793ab034a0fac2f38850880719b45a587c10f7a1ed41cf867f08461f6422e80710d32100c6218c5f21e2090444e8a8f106a225c34dd2650b523c0a201c40319e609041218aa3146a06cc0c3836908da229c454883d106a084487b80c719c23f4c67246998f822d2c336867f0fb2117403887bd073e1a6411f869b080633da34dcc4325b22a3a34ccb4b0c5e19543e0866d0cfe108c3ec845d00e208bc3de839f0f6a093434c8c43144208041c490f11d3a227c0f78843223638d234cc7c10d3228d4201c38908063e2a34cc7c10f6a0da423688a5113243c467b467f8ce61f043de839f0cef39c403846758bd61e4c31286150ca21b5477f46738f8233da336c62523f619b433a8673046d19d631291fb0f7e1f043ec845d188619c67898671046a19ce0df83f48ce3528c77d831b1bfa3bba336c7c10f7a18948fd839f1e0e0e24038466b864e0c6c74e94a31ecd100e21283891f0a08bc74e8315064211b4201846791322292210c3091dd10ffe0e5823c87a338c414d8f7c875f1ef479992f7075e3df47c194810c021abc3bf4379867a4e3a1bac2a11e510dce7aa827d20ce38dc149829b1e76526c7c942b18396042c11e427d9eaa3ddc1488299052e3cec7c9949d1c6d0986228921281fb1a9433f8722810b1ee410088f10811015611781510495013e216843118cd000604280fd06be02e470e804f0c3a170c3ee83a700aa021421080fd04fa098442a887910a621f40008dd306e611ac6d18df31bc636bc15883751b290ac61a28ff9045e0ffc20584670562377a1b9c3a700aa021421080fd04fa098442a8879009e00046e983d11be636541b983791bc6048c0988d851f8236ba2c4cd271a4a1f9c6914375824e0c541ba45838fde427a1c7c7eb169909f60428dc281fb160c042c58904fa015402780011ba602145db82e90b0e37bc6f98deb0df61b1434c86e5122a23f407e872322623792042c5c10b860b2c1c7900f1b4637ac35c80851bca00b413886dd007a35546c28d9502621b9a2c4c055078637d43d185871ff90e3e16e8dee84fb09f402a80b90c22186c067851f1bde379427c8bdc84fb0004128d0351ba501560008dd304fa094415a80550522370a128c0550522370c02a829904a2013c05c8da31bde37cc6f583b707861bec36480cf1bbe37d46f287550d42164423786771172246213ec2dd1bde0b2c02a82970002374c185827d0d5a405a185d2f31b09015602a8dcc856b0ba404340fd8df613e4391405580aa03f436881219b860a7c6f540fd80aa03f4146805d0242370a07ec055221a0fbc07e4121853a361207ec58b0b0e370c14f8ffb1bd501566d180011ba6096c05c861b0b0e184402a80850242366c07e82b52982403c35e851f1bde37d46f282dd182504866c283c30002374c02a80851b460a8c01680b91bde37d46f583b7071a033c6ef8d951bca09540bb809d00a211bc2c887fb1162246207ec5890b1a00f499540cf8c36161c308920d105e132428e408584b6162c2c4870b0d721a5202ac6d100aa0a8c6f540559b0a19e40008dd3007a09c41748def0002374c01e85890b1a096c02e8021015e36543688deb0002374c33c803d04e216242c6825b00ba008415b82b5123a0b2c3618da3009e1a641e5802d074e161c1db83c307da37cc6ef8df50df60c5412a81770eaa0e3c44288871032244c067899912ae457c4ce404f9b46015421080011ba6096c1af80b9074e19ac057930b13a60d2416583ff05fe431c6d58dcd1b8637ac13e826110a6216c42a887d102a21e4185846b1bc619b420586791bbe220c1e58daf0b1616241178467246e03f40908123029205440278d851bce12dc042430b84b60d7c98580b905fe431c6e6827d1b5e0d243388de306162ee2338d30b05960d2497780fc84fb0a4413e466d8002374c12d835f2616015405c82ff218e0d2405787110b1616242e085b90d2a0c1439486b71fda0f2429e905f279a37e46fd88671bed19ae02a84210cd619b46e182cb074e0a44130885510f2365409391008cdb19ac02a80011ba60d7c05c825b1b9a0bfc36b8343060a0f241ec82888cd701544f08dc280ab00046e9871104b619ac1db83c30cda0d1c0c88ddf1bea368c6f58dcd04aa05dc01682990d8e19c46ca809d061a0154a45886113221ff2338c02d04b61c443358deb0b12161c2c680af2616274c13483ff0042265c0278059110a361445c881502621a6c04291171bc919b61e183b70002374c12d87110cd60e9c30f861d0836274c3388ddf1bea368c6f58de31b2a19b46e646718e22096c2c585890dae0d0c34a826b25b919b60bb83cd0532444443f838e8cd7162c2c486cb0b6f1acc34a458385b2370a210c02f005a3682000c0011bbe))) (q (q (ReplayFast.packedGroup 6 0x174c56a8b7f0c7606343b48da9111d0ebe2df84230bda17ac2f383af170a1fcc5c043af8b920c4a153c42f00e107d68cf824683db0a9c1d781ed0492091c33985f10c2a19742bb919f16961f043738cf703ea2b220f6c1ed0f82215422c86e71e1210a467b4855875e0fd2429c429085e32921d7c6730f82214c1d786e7085210bc1f88ca490a71ef43e0866c875f19cc5a582a70f821ed41d783f1178a2d544298bcc875f19cc2fc879303da1ef43df861d0c2a19441f8804703d2078c0f7885d26ca40f420183af1eb638ac15087b30b6e3ca21d7cb4b0ce6185442a829b05320a547188e111c4a0ebc0c6886303f61dac9aa8cc490ab1e4c3de86151c7a0a4c3d98f410b6f218c35e948e88071eb4937824f04ae16da023c7930c3a3c243ec8f1310aa3c141998eef10c23c3c3d6840324ce011ca4d48618dbe0a6c14a87b31c3241647704855860219443e7836b10aa3bbc1a5833f0c863a1c77d86d101420abc7874855852e0a641488e191e1e527477046e7854e2eba339c2a70dce19cc5d7481d9e0e3c1419688568ce710a433946e783da0a9c5a587c10f6a2ebc40e8cfb0dce11646698853a1623f1a373c7c1103a33ec5a582a7175e1ef430a8f090dce214c1cf8e7119a5214e3de861503d20de4767818d1ad11b9e5668249048e061c3738c00903b2d2c15381ed175e07ec2ce8ac927da1fe43de87c10f6a185440e8cf31ac243cc2f69057199611640f48f08903b4fb46b2884f0be61ef430a881c909f1854884481d83d2415a373c5e3233e34f22cec18720911066190840883db2d2c3e081ed06be167440e841918862a8c219884f2519106640e83f50f3a2d2c2ce81fb03da0d7c15387b50c3a19442148ee908da229480088990132425420c8409151e06b41c386e70fb20f7440c481d969616740fd81ed06be0a9c3e087b50c3a194440e83f10bf2117c5ad93a91eaa3ba43b5846d194a30d44528319248d20765a5859d03f607b41af87c10c2a20746218cfb08661fe47748cf301e652dc51a481d87ee070c3ce8b4b0b3a07ec0f6835f054e1ef43da861d0c2a19442148ee908da22944538899107a1064204892d070e1b9c3ec83dd103231a462c87f906f217b43308c5e90330c641908f5e8dcf0fac1a78f088b3b07b41af82a716961f043de8615170e2d8c21383af0b3a1b9c1f88bb30ff244245d546e7970e0e7c5bc845f1ce116763e08b870c2a0ff453b8ff3030e2eac236862f12ea229a1d7cb4b054e1f045c3820106be1ef43da861508da22944538899107a43c44968b79174a0de4124824702ce46621bcc1f303d20fc482b41ed854e2d2c3e087bd0c3a19441bc81ed0b3a07cc0f781e910321b9c4c5898d16c62d54213836504fa3b247a687fb1eea117c1d783ad07e24de47c146e7903208043de87c10c2a10a4373881d07e20e7c22f8e71178920765f993ed20ae2f92373c7bd0f82185413e87d908be0fc43738c6927da415c62c46e786ca3ba43738f4c90331f046218bcd170e10cc1b281fb04fa3ba47a687d90dcf0c9c7c0459d83da0a9c5a587c10c2a092412383fd0be219748cf85710aee058c5f7859d18862a8c6728b87086639fa2cec2010b3a29dc5478ab90852421a2cec1f516c62e6c1b280811c6107d60c384291056300431c85e31a5d07b6328861d0f822d2c15383790c2a07b41fe8ff31e0a3bbc0fa8bcd16aa2a045f48429030e437a0fac365052e317c6218ee5151d07b60f687bd0f8218547828eef03ea07ac70c8297179a2d545de8429133e1f6478441f59d6606340fa859d21a2218c35d929d0efe19b61f8839e83eb2f941b28c5883db07d42f681ed1e0a38647598eef031a0a5c5f2437990a20d3c1bc85f90bda07b41fb878107b2100e7838eb3075a3c521bcc34f07ea0f7460e434f90a207cc3738248854f1f043de87bf0c4a19b4201879d0396116c11e82a70caa0d3ca518379049a050c0a787ff293e201600483a310030fac6d5938e8fff0bd433fd279010d0de6201845b0c4a072c11e834f0cda08fc3ce861d0ca207cc42e885107d61d746bc8545271d0d3e201845b0c4a072c11e83790f8219b420182a70caa072c22d86250b9219fc3de93ab12fe111411e82b101da1e74a198b4b069e07bc1f887ff0ff63b2450b8be1031a241c5f292bb17bd1ffe5f7837114a91d5617b8b65010d19fe312845b03961a6411e42a78806116c31281cb047a19b45a582a70cfe1d543fec45b03961a623aac625169619b420182a70cfe25fc222845b039608f4158879d28660f643aa85c914a207bc5f4837106f21fee3ae80090f821ef49d58ec91c623d3414d83af29363df23aac75d001218944bf84450806116c0e5823d02220ac43ce94330cda1f043de861504820ff42f886190cba4e3c80a857313a642ec19e80e525fa51aca4f86b79e4e021a350d4210e6119fe22d81cb0f7a1f0462f824104862a3c0c3867f275650541c18ec88cff1e7430e86510d410a9e153840308b618940e5823d0f3a19b45a587c10f7a1efc30e86510602109ca518cf304822a8c0c3867f0d431b9c1f5467fa7563b1c18b83d91d850a9e201845b0c4a072c11e879d286619b45a587c10f7a1efc30a86a10cfe1adc153875d2756007c7678187031a2b1455f82430bce3fd42ce90d11af212a495142a78f822d2c33684030d42) (ReplayFast.packedGroup 6 0x3c243ec845d0fee19c461e437586ea3d6a158c1f303da0ac41adc7c10f7a18948fd839f0c2a3fcc3df87f71e123c1c3ec845d071219c461742b183da18547f9881c83e707b43e087bd0c4a18540f9835b056247ec3fd8805275650fc42a8ff3001a215c2b3881d8fee2e9a2b3c6151fe6108c3e084330852159c3fb8a9c8acf18ec0c281fb042a20fc41a86151fe61f042b3902d0bc630f466e881d23d24ed4933485790ae10a4432c7f71635215e3fb8ade90ab0d6c1fe48058ff618940f982b123f60d6c0f687c110ae3acc402818710aa219453a87f314e1219621487f51541215621187c10c2a17ac00690d110aa10cc2148a8b12b2207242ac4230f8229ac4a98427103a29a2402c62503e60ac48fd87fb10ae108c0f687c10c2a201456a842715a62b7c42a87f321a217ac57148578f7a18547f9869890ab18948fd896312ca1ef430a881d20ae2b8c2f387f315bd207675c938e900b1f042148b1c8ff718940f982b123f60d6c0f687c10c2a069440287fb0f023fcc75987f7031a062c5324805903a1ff4537842915351ff60c38eb28ff71da476d818d031629842148a5c8d771fdc3fa8d6a8d33179c82b46778f02320c76d87f5169206346b145c9a71e072c312823d0f3a1ef43df87c12756069434c935085630d6c0f984230c2a17242c781a507fa0ac43398249048e1ff40c5818d14cd0ac60f9879d06b60ff421186150eba00440bf82b10492091c2f88619271e19748cf85390daa12b2158c5c90eba05fc00f8009002e09743e081f30f3a0d6c2c783fd084618947e686770cd20ac42f88619271e0cf44e990150c023f4c3b780e51f8651ac33f467783da17243198769070e1aec3ae817f0012005c1ad81f308461f043df82c90ff6053c0a186768ff7201412646bb8316176c44745c986b607cc21187c10f7a1efc31285c910aa09743ae93ab002e002400f817f0d763f343fd8669049a0b240a78143293e51ac93c8af9084e2bd23fdc35b10aa1d74004842303e6172412e87c10f7a4eac00f817f0d763f348918243100a25fc1fe842303e61d7400f87c10f7a4eac12e938f1ae242ec19e86e714962bb41b887fa8d771e7421187bd0f7e1f04124881d209e4d1c7fa86bb0d2a1b549c748558b9207cc21187c10ce62c742148ae0903b2c642148adc8dcf1dd48274675a0b61e7430a83eb07fa0a0c2f88619271e19748cf8539095919ce31281cb0cea08f22e4c35b0ce6086c21984290492091c37384230f7a1efc3e08615103a061c4ac895b15362a2c2f385c9209d1ff62f8865d02ce1eba339c6730ffa1b9c1ad82470492207630a87af02ce46cc1fe46e786b6091c12481f30f3a108c3e087bf0c4a185432881a5287e179c1fe86e70b2e4e3c32e919f0eea242c7138eb902ce05740b1857729021b5c383862b10033cd431647fd86b607cc21187c10f7a18940e5823d1002090c40287fd27564e3c19e87ae900b1e7430a86750eba35e41fe85f10c324e3c29c865c9003108c31281f3039608f41ad87c10f7a09340a7867527561ebe2358ec88ceb1e74400467386b607cc3ce84230f821ef43df8625030a061c33981cb047a19d4334824d2946053c0a188050cef527ca359279150e109c5414675884607cc1ad83fd0c4a072c11e879d28661ef43df86150be23fbc30c938f0cba40546d585390daa1804262874d0d2a1dbc33a833d0d7a18ac53d467388461ef43df87c10c2a254c535824914de255421385e7209e29a42e4d0570eea3ae4955435b83e607b43de861506b607a42e486730cee0ebc3c08edb0f5e20743fa8ba2903b09043fb87f51abd1ebe3fb818d0f5e1fd457147af84821fd45a3467787e207ca339c3f10ed21d943de81e90c2a0ebc5b882410fee357a2e4c7c10f7a07cc1ad81e903da185421483f1075e17243b28dd08b9310a43e087bd06b607a40f68615075e1e0476d85c9031a1fd458f45c98f821fd4676435b83e607b43e087bd0c2a0d6c1f887f51796172478a87810efe4de435783af1dc23c3c0f582a11c3117263b08dd10bda0ebc86693ab1e450d6e31281f323f61f043de861508520d6c9d583f1075e1e045b88f14875f17b482b435b885218940f991fb03861e7421187bd0c3a185432883eb07e2070c7838857075e3c543c093bd0efe4de435786b50bda415c5ed81971dc23c3c7888851065a20741a0834306b60a7c74d43af8ec22dc493385ed10c64332153c1871d9a100476341f38f821ef41cf81f3084619da006c01f001a11cc0d1935483e70a9c21187bd0f8218540f983af0b9219cc7f984c30dce1dd43d7824116b625ec4bc90ba8f5f185421181f3075e172433986e700e210b43e08597136a108c26187c11d7230fa373d0d1219a1dbc23986b11c2e50fc0d346738b920a9c3e081ed0c4a19cc3fa8b848ce7108c1fc8237837e090411b45c983da1f0437343af854e0ebc3e08b82875f01c421186250c2a172411b81bf075e3fcc1fc43af83da1f041d786728b9307b43e085c90dcf1fdc67746738fee33a22e4c7c1048233ac1d7c1ed0f82438c54f41f380e210b415387c10f7a0e7c21181ed0c4a16fc1d78673046e1b9c1e681f307f21ebc2f88f8d0b921da461d46e78b7e18942118673046e08f42de842308d61f8c10c8f4d03e60fe40a785f1049919ce31287c103da0a9c038842d075e)) (q (ReplayFast.packedGroup 6 0x2aaa336c4e311e243c2333c3cb07e916960238c7e83af0f6c0f686570402454442088cd107e20d441d80c70c2a17c43c982b10cba154431d87bd0f6a191c29691e309c611e4a4788ef030a16940eb45d3831a061c554453b800e47121bcc2a501720b4ca218e1483e7011c0f981ed06f2384c68f43798fe634720f9c3db03da195c023861503e617cc87f94b722121974649853b0ae608043de86151722340c84c873d00e20de468b453b8c7618746828b91147a426475a80c700e2343c7608da5189a1d1c22c853b105107ce64983db03da195c10080470c2a07cc32e85d30ae215b433645d38c2a174c7e9919f008e341468786671479174e30a804703da0f6c32b820103e6197433087b50ba615dc336caab030e18ec8b986699a0601f451e45d38af6090c55582010c7624ac41d883f106a34142e98d1127e22e322e9c647030e080427188ef0b5e4af469141f38ba6179c8bb8aa9034a061c0f946678c8e048c1ed81ed0cae080431d87b50aae4544271883b205e23bc39a8dad048e34b41fc4657808e1f0466c45c9830e01f447044698bd60ac615887750f6510860f4824e88331f0402387bf0c4a0924126845b039619cc334823d0eba050ca51814f0012527c70a43db808e2ca21ecc18b164d0ac635886af219909fe1008639205e20ec88941f38f0231ec76d41ed9a4a011e0238c95008e18540f981ed0fee43fc64641ed808e2dac02381ed03e62c3c3fb80711f8e21244268827191a20f40fd86150be652dc32e85511446454464392e91fa6322464280f524a22efa13ec1251c5507ce1fa81ed83da011c64941ed83da1f0402381f327d62daa0f9c1ed0846130c3e0804707e21e743de87bf0c4a187430a8651039608f4a1989d303e617c432e90050ba214ec36a90150d2a367c3008dab25fa1dbc3a686bd067a18ac5b282f7176d07ce21186690fee31cc2138c2683db07b40f987f707e2011c13e8c8d0f3a072ca1984c3008e1ef43df85f10b92401430c8ecf0daa1a5437390cb152509f60238615048e09242f8865d233e2efc0b18c85214e2a4a0f9c1ed0f82011c3da861508b611641f88247049217c432e85710aee05446148b6b161e31d45498c89190e192c8b5863b03f603ec27188491b2623b20f6c7c1008e18943da861523f63fcc78487d908b20fc478987f7152231cc5b48c27035e080c84a8849113610241908420808f07b40f98047056209fc13e83f486e741cc234427d86e607b40f98047056209fc30a834f0b7e0f7c0e583e30492091c32e816704fa29fc5788ef116a50d3e3c987c10f7a1efc312861d0c2a19441a7845b08b20f7412482470be2401432e919f0c32058c0b3815d0ae215dc1ec83db0832068c20187b30b6e18aa20cc005000e12b4164926f272a0bec32b43db87b6001400384ad059249bc9ca82fb0f664b9c9d943db834646a420184930f6616dca4792fd10010f6600880170012060c25682c9034a353c937939528d64b949ef434f8c3a19441f58673069e092433a824686e71f040f681f3008e0ac413f87bd073e1d749d583d707b60f64008801700123b3c1b987f7083229f40c38aee8833130c3c986150be2197430c85390daa12b47e9857901ca2f745098c2115e109fe20c81e90f821ef43ec83f1073e159c3c987a30f7e187430a86510f9e07bc42e87ad207a16dc33687f70ce23ca47128f451e821b2414d80530cee090422f830104fe23e443488a30ccd19de5e08389178d19c61d48ed91d863b5470886c50536014c34f88f906020c9c22f822f1d0119b67c58e351f0e3d4c362829b00a63ce434f88f9060219aa2b3c5f90f261ef43df861d0ca21ecc0f18fa3080510663de87c103d23b3c20c8f99075a19b47c244198f261ef43e0861d0ca20fc40f1885d0f520e7c2618f850daa0ea479d82570d7a4372158c047056207a40f684190563159c0f687f7056207cc3de86150ce23b3c3fd86771f321a643c047fb968e061c56146718ace07b40f982b107f219c42e486ba8cef1efc30a87610ed21f2c7ca8677233238842f3913b0a124adc96987068cef06945a18ebf157910663de8615083119c63388bac8acf07b415881f30ace19c41fc845b175919c65a48ef1158d159e0f680470f7a18540f48419875e19da1add17b24c21fb2158c7f503d9011e0f687f503da07cc02382b106b618948fd861507f244243fb8b4686b71f043de862523f60e7c3df87b50c2a1fdc3fa83f923261f6422e910918ba33c46648c8f21e23e2c3358eea856307b43fa81ed03e6011c158835b0fee2ea44278a75204206943fe435b8fee18ec3de87b50c2a1fd40fd8ef11e121f64789835b125e42642b38ac31abe33241d78459030a317410a883b2002226420c92448acf213c8108abc86b71f04678884f15410ac602381ed0fea2d22023c1f303da011c15886151fe60d6c3da8f090fb23c4c3fb8adf2132080c588845907e22c1c53293811092400444d88a508120c24236435b8f822192158c6151fe607cc0f6856703e60d6c0f6404783e607b4023821b056219c2023c1ed03e61fdc30a8ff30ff60ac44978ef12132011c1f88ac0808f3c2430a8ff30f7a1f041cf845f19822a5c2f6804717811fee78487f70c2a3fcc3de87c117023bc454e83f10bf20e7c22f8047178d19c630a8ff30acf18948fd87bf0f82) (ReplayFast.packedGroup 6 0x2ebc100917707de2daa4d4cb83180a01c2441c4591105267e4cb81890bb63d248378b6100e249b441a88a9224e2d4a4cec7f7175d26663fb8cf6932f07ec31a85db0312402a4c8c7472445263622e898ba1fe185c11b468d818e3b8a301c0f70c8e1794944855b093e20c446886030d1925ee83f8fc692f34a242128a308c1f09042f9845b0c1e47ec4d69485228e187c80a8da492eb03dc29949658402085a0fac1f523e1258e1218eac92b710142de908c92b33f4c698465b9a2e358c3fa8d6486fb26bc22d81cb0f3a15cc32d904d1a5a18941be8618918b40cc4624957a58e0bda09cc005027125562b6866492a715ec32e49338f26246697e8706922b4934722491384025042487c83503551c4e07a849f0ab6236a2d2c713241d0b062d282c124f1241e11f89ae9203001c16448f987e60032478c08d0de519c6006920e86c30d8433848e18a9e111246fc6950e524f4a2b2c3930f82159246cd06f0f4103760d784332465035e06b80dc919f0acc727489f818a084244ecd650fee345a3a9c7531f89221e3e08542910b116c441c3ef0ddd150e104865308aa477c2a18fd4910309048c390fe90ff463c90488d88a830f1c2a0487d85fe21f417a462d90d218b417f887da2764e5a316c7310c5921c605a840e87d30f9c1f48bf8878f404c1e3486f87ca0f8c5fc4541a58a353c9c3943c83ef17cc12081bf03ed04fe03e9135027d02c603285c10c4e1504058486d8742093a434d27905ea2eda2e9c04329350f662e983d914c5219e5e9886717ea1fc45f448678fd61fdc5f548658c2e107a430cf471f060b6473e48579ee60c5474b42cd9dc23bec1668f048a8f11d423b85470889207640e808690ab0e5481b484f81520b1a423c631215d210e32393c4903b398440e8843059e39e2421cf71103b0b741688e66861b0c347a542df9cb60b7a335c0b304690b7e335881d05be346240ece5d05aa3992402c00725ad20061019181240d1ff635e92408ff70d7c09b812b1c951fce5788a7f17922fbc6c88be28fb719e48e147a98a7605ec943475f8566021a3aec7450f36488a39ec1af0bbe211a38ac74f217240a237fc4dd0af519de33b8bee8ddf1e4c00687de8d0719e434192aa8d8b18843ec854e8d83407c7dd467797ce1fdc5ea46759af23cb2339c639210519c61b58bba8cd7396c79b8f6505a639ba333c0c71086233c8e791508caf109c1b491608b6f328c5bb842517090b0e1b88a52841b0b1438a82c3041a189a2d2d3a927bd150e2e185428acf3884877904e8ab306344968fe324d514ae351803108fd144e177900e897f0b4c6e1449984b6417c3af42318bd61742030c6cb0e0a1d2c3ed87d9264a1ac41188061015a141498142318d6213042e886ef0bd612649f1936f04621412254c5d100c3018428944198d661bc2201cc4d18ca1fd463144018bea136a1edcdb318990ec6222874d254e1d221cfc77b21a10dd62b89384869f388424784890af50ac63de87bf21764aaa141cf110f963c5210cce430f9638fa0f9c5e7256d07b641d85ab0dfd075e00291da808f061c5fd400d83e6003402381d707e232ca0ebc1d70b4a07cc00685f90f261f0432b87bd0f7e187432883cb07120e7c0f681bf04321f6422e8f8b06e63d4c3358e0e8433187432885f9037e24043e087bd07960e7c1c487a30f7e189430a919309863e1411e843904323d4c0f481ef0ace100c71a825f1f0e014c14d8f390d8e1a7c47c41ed83da195c2d2804721322e4212fc90b0b6d075e2d281f3001a07b432b80470c2a43fc5c883f1213201c20bfc3751c55007e1508ee0801b00342d240119dde2184787400d808e2aac008866703e61e4c1ed81ed0cae08040238615030e24ac006883f11c647bc23481a5195e1064759400d808e0f6c32b81ed0cce00440c3801f0c2a08040f9800d0f2605fc6588419040224ac41d90010f7a1efc34a81870c761f0431286210f6a36b46d88eb323f623bc9d58b8f1de206bc10e93810846312c85d82831e260fac295937b1a1905fe0f683db0cae0804495883f11c647bc41a80470cce00440c3801f0f7a1efc30a81f3001a1a5430e86511fc2345c2f5817f03ae061c75990071dca40b49da81ad00da2d44770926f20e60a8470d41d78c4a47ec038417f83e617ac32b83db008e004433387930c3a19441249007035a174436a84a5095234b46568559195100364e0800d0bbe45dc4de401f84ba096c4d4943f1d8e3acc76684010492116c7674011808e07cc0f6867107b6195c10086151fe624ac41f88e323de237c00f8187111a00442f886670f2618ec30e865122e605fc1a785d11352437436a84a5098632a4211807d1de228ac1218b7282ff011c0f981ed0ce20f6c32b82010c2a3fcc495883f11c647bc46f801f107640042f8865d0cce06b488c85e302fe437412f8ca91fa6467c2b68cab145632b40eb8cae84bf3fcc0e583df048e130c8cf874517164e04623417f937226a48cf81cb048d007e0f683db0cae07cc3388187040218547f9892b107e223400888e323de17c433387930c76011c30e86510cf20ac497e81a5195e3b5c8b9834f0f9621645e883b505263b0a008c6150be219743c9861d0ca209741c3875d06b6004400f817f0846174426186d50a720ecc1d890dd095a1d8412f92fd0dda12fc3604671808e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x301467a48d98c7e15a48c648698312176c1ff822f0ea6090c434807114a6318c9368369085a28c2434c93b13a20d2472745658396159488a43ff924e0ffc11788d9158e2844253c8d519e90ffe1ff89271a5a129c1268383067a4d7a253c92714520ffc0a789ae87ff249c69681cb08b61e741ff84a7139e36ac76f44a793f2249a1ffc9271456249c69684a707fe28a44e98dab135e05240a1862b10d128ae12689ae9453273c493c22f094e249a077c63521ea423c07744a7a0de28a2162c2c5000e09c21ffc22f07fe28ac69689271326129c0a7824c945728ac1ff822f14c2249c22d81cb0dee0e0c51b810d255e4352530c753049a053c49d43ff845e298451583ff049a08bc9ac90230d6629ec1fd81cb0cd61d5253eceb31e16164478a4a7b849a1d4a4ebc7050ea90ffe11786f713ae043486a86231452116c1ff49d7845e275c0858a3714c334b41fd4a378d964b0481149d7845e28dc4eb83fa894f129c86b4a378d9608bc811867b0e9a28ae78c8a29845e0fea511ce9921b23d8a4e8c4551fa9249e0388ac70366249a4e6c7e30fc2173ca5e49279456249c678493ba3be129e22a85cf239104060808fe7094d21d601c83e101c919ae3a889d30cd516a617b85d305f50cae17b93bf05f508be11785a9136a24ec1f989cd13a21e4c00687dd0e6a1bbc2118fc7269a2134614887501e60cac5df49d183f61e4c00687dd11061d1c038934d19123b2c3898c871fa632124e6c79307e600343ee87350dde108c49d858f0cea17e45b5818d139a2d841b4846d114a229c468883d0422031c5ce92e91fa62e7c4ba8b98939b1bbc2118f4911062e0c6d4835b175d272e39a868d0e8e27444e689311fa6272a49dc58f0cea1e4c1f9800d0fba1cd44da8a2321d20914605928f12763f1c9a6884d190e322478f8c8492772dac5ce8b9f1732063449d499fa4e22fe20f6c1fb03d92536779875483db24b40f6894c916f1a14514468d8e8e111485d46758bf21e4c32881bf116e09044c688a121fe52e42b686110c2e174411a84c507e619d40fb45a9845e16a451b868d133d288e506934d1445267e530899e94eb43749074a6187e629945348eb114c129c61b88a6f86d22eea530c3db0fee26641b48a61192929a61f9890694cb1fdc52a48ff884a23fa51bc5a9045e293c1f98c8d146e316c5328ba703f624f475b4a65946e315462d83f3191a3ac46778a618402109c5044a3787e632344838ba714674d344da49f9801a41324f0c42722c1241e22e86ee8b5308bc2d4868d120e267e508899f136b0fc4038499f8fee4d3464a49078bf208fc4ed8651120e36bc9d48eef133b0f6c3fb89b691ff10b461f45a9845e1a34646818d11fe33bc31a8d6d125e1da45d389070b5201c247fc8ff174e0fcc6468961a69a222683780708b530e247df888f111216ac2d48a8892bf185c11a480fa1924534893468d87e608ba1bad08b0c3a49ba117c375133a267c4fc895f1fee2a34117824714e63fcc8d381fb01e610cc31f85512792031c559422f933e257c7fb89f91d62221454f8071084a25843468ab30c7e3fcc117822d101d1a3644280711d622a7c21282010c6a1a32407cff700e22a7c2128961151a27e42f887930ca24ba47e98ab7156203dc40787350fba18741b98a8d070629fc13c8e90901f03dc212880e92c301c454685f1070629fc45f8f4e92bf267c4fc8f4911062a7c0388201084a257c1238a731fe6465c31f88491e022aca4afc88300e23d2454f8425040225844af85f10f2618d422e89810dde1f8c3ef82b10e6a1854310877725fa197453f876f0aa20dc430086b11dc6479c530480f901e14ca4cfc99f0312176c75889b5110a01c40d9926d124e20d461f8a33115210b4a2a846c936b3ac40c485db0be21e4c22e888313021f8c3ef84450e8a1d0430a86210cba01c40d9926d229e249c4198761136a20f43b783b104221ac430086ad0172147c2bd499d933a2782504d161125926761ba8a6914ca41bc4ce88d51dba10cc61f499d86ea28dc504899c94cb28dc5048a651206108c3fb8a6b9dba2eba51bca09146e282448184231dba2e9a534ca091e92220c532c071121a06cc4938b82946f2e9c46a8cee941309343c991df135e01c40d98927133233ba1bac37514123ac42f882431fca52e44e086651ca23fcc2a8845b0c2a483c39a8a37153e298655b8ab115922acc3dc820e94bb483c3b7908b14a34b043794a379fe6185490787350bb6062451b9169107e20d49368070946f339c66f893b19c528261ba8a09135228245604a298d161d32504c79323be28a45048a2b8366249c4cc4a298312176c3c991df19de45a441f883524da28264428070920b0434872437586ea28242f889c114522e742f889c1156623544868edd120a3272514c5f11382220c8378b9d0be2270455988d51dba10cc61c4a09941228464ce8ba69413265c4f0c9a9158127062bb908c937b458486449ada2c2444a1bac99f14e6267c4d48ac10be21e4c0fd89ad06ea0c0454f8ac9125e1ee454989bd156e15c432e86150fbe0fbc22f49bd8442210c4244375933e26b40fd864b13522b0431a8585151a220c54f8ac900e21ee47e38849108623b455b84e10e8e0dd24d6cf4920de2a340388fc7200222948938a7e93531fdc564499f8bb6265c4cf89a91706) (ReplayFast.packedGroup 6 0x319c32b91688b33028c027822f06de16643f5859514ae181c3058bb1125e0fcc64b46bb88523c5a336c5d7257d182e0df824121fe185c7828237067208d2303c37117e11666051804f0b2a1fac1008acb0bb645a48bb883f192e20d484483ef00e116563f58cf8890f27848b4447d84820ffe1c18f0485031ca407cc51b0a3a121c8e5404f845e0dbc051804f01f235dc52a83f3192a0a04a0a8c65086a0ffc5d781fb127a11f21ffc18d08da229c87f883d0c7e08440638d48850306d45198bae84f729545d78c6501e635dc6ac874f023a1cdc75542778ad21e1207cc0a306de08bc02787eb00ee0fcc64b80f914662ec207cc769031a27ac31a81b520fa45bc633842300e20da42368a09114e07f41ff883d11161ba49a4827b04220ed414085990d4a412a03bc7eb14ad01be2e8907301f1013e11785f106de028c027806f159229540c483ef192a1aec5d7911501da2fbc03d837103a620cc41b883d104e084409e80c70aa242346a4406f8fd618d45658a5713da27ac0c485db07de325c3b491ef22ee23a447194b10c162244422806f128e01ec03b83b50422216c3e680c513e5013e1b780a3009e35dc564807114aa0624218878d211206cc4868831106620d45d78893129620f4454912b01de09dc2ff846d0faa0d7ca0a873508a24e0a077c89f010d013e117836f014601c43f58acb14ae422441a88a901de013c0ead00318cd03be5658189211220cc41e8211018e352c31f80c5184602e40d980ef08f224345d885f108c618845f8851900f615442b485731ab630ac69d40d981b203848d69212836318fc17e851f0a3a15cc417406f9022211410a821103fe07f40618807036201bc0ea44fb8856310a231c20908a2455a1b7c0a306de165411784fb07e20914303846316f63c22303d0e90c6a16147f283f31aee192467b8c951a923564038820108561eec33644fb8fd6028c1b78595045e13ec12290e9181608ec9478cf91762352c69d8af71ab513ee3f5824507e206fca5b84fb0c2e042c11a45958b2a1fac564822f0b2a1fac2f8860711aa3abc4e08baf1a923f942718d588c0f0dbc2ca87eb19ed165611785f106de028c31a89c119f22b2c6a588d50bb62ec42ca94b908f634ea1ffc8a5114e224c374860686df0dbc1f883ff045e0dbc54c80a30e261d5c70f8ac88eaf08bc1b78a9907fe2eba389cacf176a1aec1f78c988d7707ec2ed89ae87ff0dbc1f887eb045e0dbc54c80a30c6a2b2c5d881890bb640321b7c22f0be21934051858506de270403883ff048a302ca5b928f0c2235dc6ac8d390bae127c2538baf12c61d3c9d48c65136e3bda253c78d0c923eec08fc1b9023d0ffe1ff94b9159235242538d388ab3354456784a71a7d0ffe1ff843114d62b221ffcacf121a2ed21b7c22f01461fac03883ff06de13ee038804f18ce17c44e08d4b0c6a3f9412194b91ab6469c69d84e30aa2129c56591ab07e603b45f88c97237609e40c687690ead129e0d990b487ff258c1b7cbb1269a243464b83f3159508be05181ed9b161fdc3f58d6e814708bc051836f07fe07ec496883b20021564006858f094e502c27d84331d6e28940f644fb89f608bc634892f1881129e9a6822f014613ec6518c6f03d90ffe11780a3094e0ffc2c78781175a09046418f148ab30dbc11780a309f6129c1ff858f21d209143c08f150ed237446a682010ab24a3c69e44fb86de0ffc25387af12c208bc5d6436f814608bc64940a387fe0fb405142c18d7635ca157c1fb1f8e41fca0140a380e208bc6b984a709f60b0438980a3055e08bc6018bac855f08bc52940a3894e028c1178d46814708bc2db83ff0be61f3c31a85851fa642349748a5319ea2eb469b855114b2355c10087b90c963f1c0dc85d7126226c41b792bf100223b439a883d0f0e028c3f1821708be0c0477482af026247ca389c22f14a635cc1ff81bf048243fc30b823501da22842a8898d045e1c4c0638cf51c8a24ec89c4713a1fe18fc6a342c1894e0ffc11790e9048a302ca5b823b251e111430886170aa206545d68cf51ae6351c6ab88c71a6d065612285f30ca206fc4ed94af046a081c0a38153029a07dc0ca819b0782008437b939f058113ee253807107fe1ebc1178bad045e0ffc3d784fb0c6a17cc3e387c103f63f1c0dc8849200220f445282170e26351c0638a1f224e2852389cfd325d2294c69b8d570bae1c4c3c392be8f8f114c5298bad1faa07ec0dc842f0e6a1d1c6ab8ecb1262351c7e98d3689f70ffc3d7822f0c6a43a41228c0b04764a3c2a88bad1ae6351c6ab8d370c9607ec7e384e308f621244b688c90f8e13ea49dc22f1b6921a62eb94168e531ca498f47af848245d2253c4a7045e35ca253c22f0d750ffe1178ac710d208bc2c783ff094e27e43d7883b107e400447185fd13a624ec5b649d387fe21a4006940a935f3a0c862892c894f41bc43443ff87fe21a4117906f094e2eb249dc8d501ba31023d7c1890c6a45a410a81fb17090ffe43481cb08b608bc1ff893b209a34b4312823d0f5e06241c182c31d911ebe22d8189067a1ebc767493b90d2072c22d893b209a34b43128dab047924ee0e5845b0f3a0ee41f542c385862fb21ffc86907fe249e12189ae8727116c3ce81cb28660e4c2b294051fa121a61178ac710d201c4117890d175921a6117886900e2)) (q (ReplayFast.packedGroup 6 0x74c15e85970c7a161c2f88653027e1e5c0e5844d222a50cc0808ff5040e105403292b90eea1f0c68d811b2552001c13983830ffd04fe31e85f114aa2b240e293c7282a46649748c951a9234e42a88187018e04fa0e2cac914aa50540ff8fd307721e342188c95030e08bc0e2932d18c907fea0a8071233234e46328d59036615445ac41d38ca608240e9930508a21e5c0e594330b2e18f42c385f104c207fc8f4879f213909863298209057a074c98284510f2e072ca19911501da29542cb863d0b0e17c47e98bf907d60e1c1cc92b904c21d848cc84910aa2061464a8bef1a7249441d9888d1049074e15e8a55159218f421d8071086206cc64a8d49030e031c108883b107e20f44688835114e49940e990f708da169c0958d39231e4f1c6ac443b8be201c4324878d1fa64ba464a8d391d7635621dcccbb186a3af465f42bd8ef2388423c904f030a0fbc15e8071233229545648c650aa20ed46a491fd112a24e45f743b5a33215443bc8e210c7a17c424292e91a72356403e849f10710af63bc904f033206842cb820908a2279c13091ad057a0ee420b436f9af23f320ffc63d0be2254a0fecd6501971fac061ceb1018609048108d6681873ac4565836f08ce3ac46bb863b2332154431e8eb10186352c06380cb192e061c108883f1082223441a88cd03a601ec03e8d3b278e356c8f1843b0a5a1d84078c6ab0769032e06385511d620fbc3bc8071209e38848f181b3030a11e46ad91d10ada20cc06540c393da27ac8cc85510c7a17c42778fd325d234ec6ad807d0bc6127c41c8c97030e074c8b98831106620dc30481ff03fa234441e88c32376084425d84bd01e2030c34e84828197394c69d40738bc646642a881870c7a51dc93685fb03fe07f441988370f0e1e3c3c5883d118611a4108856701961d849a4871d0e3613e48d080730975119e7588a5686df3ac46b341018412194c1b7408b811610d40f680110202152427d84668a9315243178a6513321fdc1008425282a11b44de88ad1dc6061448480c70bba081483b8d388a9329a4233c467145609342a485eb0fee0f6ca0a88bf070626dc7764549849a11744cc84251e110406008810108ce13ee1f9800d209a01c2245d0db0d19119e5158070820304041f98a692786119c6798c5f192210941c4846d114a224c1e7827917d1119e1f98cef0f721094646846d08ce43c2080c48b002213ec62a854919e62b141008425036611b445288a71152224c41e883522a2040487b8d451922269c69a45498c7633bc47f82010f723b8c23680c7114a229c6a18899107a43c48648407191913ee3c98981088a11743ef89dd0c2a11a4158448b8022293a21ac04f03350dbe3cb836e86e7161c5c486410f861832045ceb103d900460458265009e35943f5801084cb090c81042078f2e17ac086c587021907e621a84fa83bb185c0fc9434838b2294453894b107a17fc3ea40118116090c810804f0022022c6b382431fca3ac4a5c90211a821e4c7f986150fba1cd431490211b5a35946988d5319d6485432384e311e9043642883ea8117022c0f64101884a1a6a045c011009e1e4c8ef86530336161c2f58101001a1bbc826845d00e2022c3fb899907b6325496c89a9037e08fc1b989b71ddd022e03884230ca633bc0458ac1037e08fc1b9810d1ddd022e6b6808b1919040610285eb0f26477c82e877907e60fbc3d9807103ba22fc08089a90fee26641ed85df11fe2fbc4db9127101e0d9445288ad030a224c48490d10b420f3c2aa86150d62000c6ac87df21161bcc116903e8203161c8ef905d0ca633bc9e18201084a3b8c23680b9114e20f4864818521a21684309861508e6125c35887dd21161bcc86a84c109161d347f681c50d1e0402102cd430fee35220eec5eb0f261de43d9810b08ba1f7c4e686150c4a1efc3de846921a208e4822868d0782096c083837b02b626920e4c427135904360388c5b04f22f9a06bc54908890046027801081170e240c3835a80233fc40f686530f26477c30585870bd62e2432080d7001a1bbc82687dd08ba07240df823f06e6022c3358eef04e6267432981bf0ba21b5411f82071fe24f0c782837f01be0bf4798810d0ad63f74887816b0de6081400889948393003482683f481af2e242f585870f26194c1d382130ef23bf40cc859b0f661f5c1e086f30d1249bc36586d1034e07240ee822d0466035c7898e191e2a3bbc7708e871cae009435482648c173fc40cdc89d1ab9041e12c825b06a50416384872c81470fb4038404f8146013c84f40a3809e028c6ba4103820a09140df82071fca11148838021033607da06dc1070206036c1349418885b10b46538427186d10b62168425188916562af807f25d515667d28f3f052a3d6223ec8a9134511962ac8cd486df445413dc0b10ba108de2168a31211108be218846c81df062484490c501dd013e051836f045e17c4027847d19ee35dc52a820108561654a0a8c650c162b2411b8baf08ca490c13d884925d220f48a88d48846f43fc30b9155046d182e9a58cf68b2b0dbc23e8a55009e33dc0518d77045e17c42ca8ac90b32182c5d789b50f1a3f1c0dc8c031a924ba47e98d590cda34e22ccc37117dd165677a8bee88fb013c117836f014616643f585950cae295c633836908fa2ec435d89b48caf16543f58acb14ae) (ReplayFast.packedGroup 6 0x46e7e3884b106a313c3398ab480e7000c016863d0be200440808baf00e229cc5b58983130e3fcc8cc81f5048e2e644e08571173a2e7c323849f00e50406016800300221de482781a11c4218f42f89021233207d412389c102ba059c1e392351d29011e3bc904f0342388431e85f11fe61dbc8cc824713824672016c0030022013c01683f1174217c455d8047110607248378101128a0fbc08d4101885210cc61d402d8022013c016804717420fcc03881011e9233ac6b29099191504067e39001114a315c8938be2805b000c2f88011009e0404023813f005a07240cd811b9576061c645404782363592016c071038a1ddc3b98047027e17c40e4819b0c9a1e4c1ce83a703f63f1c4249001107a229410b80b9005a11b4675835f13aa0f0c1dd87ad03aa117c346920f0f6a200415283aa83ab192c3ef82b11bc23e1479d8f930f6a43741b088ed04aa0e2c34f826710021b0c238870322050716038876f008e04fc2f881c9033606143c981fb1f8e2124800883d114a085c23680b906be000467581c508be075430a863f0fba35041a381d3282211820eacfc720022294236835f039207ec424883d042e02e40fa8661048e27046a09411010e07543da87bf1002411415282fa83ab1f748458347217e1bcc35982f8838b1e4c2f8864d1ca2130c3ef82470d9618543da87bf0c861974400857102a20a949c540478be2072409f87931e9207140388777008d072631486390cc219748b68d40808f07ec7e38849200220f44528217017211b41af8047149627046a087072822021c1e182fe838b1e4ca4189030f8204fc2f8864d073a1dbc84581c50c5218fc6a081d300e207ec7e38849200220f44529411042e11b404380b906be07220e9c7930be24bf420841c985fe0bec13582b7057212620e2cf490f8217c40fa86610cba3a2452e419ba106251454a413f884610a42178903193d0406008804f1741000e0808011027e000c31781ed14221fdc3778c95084620ac1f889a8800707b40088003020204fc12586ef08b231541ff413f87de040600880030202284409f81ed03f6003403887f714ca483c2178735044635643b58747282904fe0f681010022000c027819b142201c45278c03040a35b4217800d241e07ec31d908313ba277c0c2876b28be3ae462a41018006013c080819b027e18bc53280711806420c2038204827f01c42178fc7149e40049f3915c82030044508408b8c76420a03bc5532375000e0f6801100ee022c00183f1142207ec3fb807107b64fdc3b5836517dd000e03b83f1000600343c98011086a022c50881fb0bd61fdc03886ef0fba27a44f3842f06760d1c3a08eb910d61ecc3b58185281e434c82285a881972ec43f58bae81870674248408b80ee000c00881ed0dde32341f88d6d03da1e4c2118a1103f601c484c876b19de10149e1407783da0044001808b142218bc3fb89a90dde01dc64a408b9ada2e9c31d8ac10dde323403bc4231055000e1f981ed002201dc21a83ef1422000c3c982490c5e1de42f587f7133226a403887b310a60264841873d109240040c28551107a229486985a112ca11b424b80b9283d000e0fd879304921de42f583ef0fee26a403887b31e9231949fb8bef0bbe3f1c4db8365109649dc44b818500060f3a03bc4350ef200440f68a1107de01c42178fc7109220f444d80771e9233bc6b685eb0f261ecc8bd87ed13ba06141c390d10b42436c30a86b10d1a483a03bcfc72002229421793c308d9011e1b48c568023022c0278011048240846b286750235004602780110116030c065804700ee040409f941514aa071456481f919ee0fbc64a8187137a11b431c88a91a923f4c41a92011a71071603b8d76827f505452a8ac91aee07e467b81c50ef2388423c904f030a46642a883b508da35248fe88a6820301dc31e85f10ca6295409f879708ae35dc0e48ac919ee10ac0808e368393161c78e413f80ee29546bb8cf7159204fc0e2c07107a6325209fc2010ef2413c0c283b51a9218e48b9810180f62fba03bc597020204fa023c08b0196013c0088047038a030c03b81d30fd6071431d81d507de319c5658c9706d207220eac1c519f1074e3f5842d19f22b2c0e98779209e06148bd883d114e07520e2c597027d01de2cb8077027f18f42c386530f263fcc09f800d0dde1f74114822d0e1a14fc313413f8c7a1e4c2348ff30b0e17c432987790ede2bec344926f045a069a023c08b0196013c008813f0202030c0e283ef03fa1fac31d8cf90402325c0238bf0838b04040e281fd8fd62b2a0e2c10101861fac0e28cf903a7325c0388187071210941ad41c58c761de4827818519f208048b9807b17e104fe0458101002201da080c45d0dde130c3bc874515f61dba065c04f1aca013c09f804f0022022c06180cb038a040452541c5809e241c08d40cb809e032c09fc88502371fac6b340cb8196013c0088a4b0116030c080c63b157601c46758c57036623fc100836908da3b8c45480c7106a350487b895881970fbc027808b1576040408a8fdf019504063f5804f020222146b341018c76013c0088a4b0116030c55d80cb1fa635040638d6719d6354c22e82010f7239142ab84c310761cd481740cb809e0044525808b018601c46758d310366109487b883508fa2f8a061c1fd0c7a43fc0fe80c30196))) (q (q (ReplayFast.packedGroup 6 0x212464a883d233207d4489816702ba0f1c0e241d58fea2b220a8c01102a2066612187f514a905462f381c880ef01dc00881118222046e3f78d768227465413a4111949a004203bc63d00221e8c08d824700ee221c1c9845504121f0431e85870222443c0cc836e80ef046c123863d00221e8c443824708aa1f04104864d0c7a161c313910f09ce01dc089836f03e6489c3a689d080ef11543e082091b7e18f42f3864d0b0e44543ce8077039609ea08dc2431112046c0278107159218f42f380112332467c4f48baf1a92279c69c85510ae207ec2178fc71ab2412442684e3030a235c8dd839f01f641e4632411b809e041c56481070c7a00443d18c93233e061c08d8bae820f1fd4008404f8bce2702008c011009e000c32d40dd8372439c7e34011820e000c06e80112042054412085b7048a01c45d68fc720022294236800305850546008902103aa048c1238003020e46642a8863d0bce03748558cf500e2080421283f913c6088c6a3915102a220fc6da883513ca07fc103877b09123882111c9e32156179c7e992e9033611140ff81231b6a11b44548835040f2b1c77c8d3683ff117401641fd983643220eac003020e004481091990c7a179c06e8cf500e2080452982430aee15e40b3815d24ea2eb484a8849107a0fe41e38d472822071643e8086820f041c00190aa82a318e406381c508d9041e08381510246004406e800303aa1ebc001812301ba36d40388bad18663c5a0eac7c1204218f412381fd0a85041e0a8812301ba00440018107036a1f1c03841a18336324a0a8c1510022408412281d482a3000c00880dd02a24664810863d03fe221c12381f5175a15c40d08fc7109a235c6318d471aae4f8469b41ffa04246642bb81fd048d05468108107048a294a083c4531faa1d1c2229021233218f42f381ff110e091c0fa816702a20574083907922760fe41e393450d6d07fe81091990aee066412341fd841218f42c387c108aa443c1b783f90223193431e858704121f0431384e709d211546df8fff0bce04448d68021239201947fa92f503371dec247419988a2082431e87c11ffe36fc22881b5041218f42f385870c9a1f040898627022213a48d692130332066a0d0c0dd00e1066e1ca91a282273edc3e084530835037602780030cb6004406e800303fa066a088c1a1092101de88a811302224c14222820903961e743e093e50eba41049e58fd103fe0d241cc839b0e5201dc0d1419b833600442f380dd000640844e08247011642aa0ffc58720ee124425693a48337004406e819b000607f685581f98bce18f432e89ab08ae072c3ce81f9209a3fa4a19800d005a1dec1a741f98f3a2602045c79d08b2022c3ef419b8022066c31e80030022294c5d681fb1a8e3b2c8a88d5710824f1c4138d37058616545f641c5914e22b441e866723da08420cdc0110c7a179c32e94b70ae211140018ac713c6004406e8bad0c7a179c855879d08b241bc3ef802d19ea00341cf8429030a071206ec003009e196c0018c6300220374001819a81bb037400885e700062eb44e092e903f610cc6da8a591dd103760018c630022000c06e819b839642ac3ce845b209a34b431287bf26a208f206ec0031a8e000c06e8db5033607560018a5281bb004431e85e700062eb432e919f296e15442b88d37158e355c24f80dd01f6138c9b441c99382091a0e2cd4728622eb20cdc003175a10cc00180111d8a318c6a38bad01e6031c84d40cb8e6e25d2045c3ed001901de95692c505f101ce271807680933bec1818eee808f11d423b88e0805b0ac487e40118582000e03983f10022000c0168073008e18f42c385f10c9a01243bc87710eea066c065808b1fe61bbc006906f233207d483d824704be05740a885770ae24c0c0b3887d0c5a0fa47938c25124a248c5fb408b992e022c0c38aca833710dc3f58ac9192a0714a1740cb910601243bc80470c7a2b2c6bb8c97035e13942f181f51a75022e5658d7718ce18ec2198944808f0fc45d780470ef2022c5b58a730f2e18f47f9800d233241bc12387dd0aa215c45c185770e6a2e7c3dc827f1739011e04587970c7a161c2f8864d008e1dbc0fa84690dde02fe1ef80be81171fac5d840498f2e17c48278e21009240848cc87b3048e15dc8ce4073800600b40088073019601c47e39001114a022c4f4819b039208bc6bb41c98b3218f4a5b8a54833701c421781fb0c7a11243c9800d1c2e1f74a5b89e71d7250543b5408b80e210bc0fd863d0fd6022c3b594b70c0e295a045c071011606148278771268e11cc3738fc72002229442688d7037210bc0fd863d08921e4c00687dd233252dc2a8819b1806272c538846c83371cd43b889511d7248dc50e8a4701f6200c94a8a4320ee291209fc63d296d0406217876a8197032c31e8449131226143c986ef001a385c23494b708461f743b88a0d0e6a48dc75c8b9f16c20da407b846d0a6222945ce88d11fa614cc5cc4073800600b40088073020218f40388fc7109620d409f819b1592325493281c58bc607d469c419b885e1fac5658ef1192d04fe0388fc7109a235c2cb863d0b0e17c432687930dde00347f98469233207d43ee82470ae205740b389c10e0e159c57f8eb908be21c409f81850116046e08d8d38827f4d1c9d39013000a0be416f8391182a304460b852f17ed) (ReplayFast.packedGroup 6 0x228c43d4437867e4cf221acfeb0fc22c32219c4f31ef110c609b812b1d410da65028b0906d22ca2217ce9905b63a92216d2c70ea910ae01c8157198d10a60b2833d070503fe1988711084d0146028812d01fd109e1719254884b017436893350126023c26381c317b1105636b871112360d0c79a828f20de1d2a208c1eb25f5101e02e83be87ff0d341d843f983de09321eac4c920250f4e1f285d0876713541d943cf998e024c26284d30f490efe01c81591bb50ee63d584c0876b1b2c8bc43b382ca16021d7c529167d0eae5818b3701f62b621cec9ff14be01f457443998f56190a1b2c36525850e563748846872714f490e4391949e4f9c68e438b80724e4a1c4c2cb07090e1e2f78954857b06fc15e436f93ee2a9403f8a7886c30d8462480f301f628ea1b0ca0b171a03dc5af435b93fe297c5758c1f15d10d3e56c8ad708f62b7217cc68d06764e7a17bc7932952246216fc2f705be3f5c69342f797222ec42158b8285bf10dc2208cd885872bf4157cb390e3e2d2a074c67d01d108de0018d22820f01f42f188c1106a041a0bdc1a302f64e6a013c0271e2108d616c8ee084430b2c08985e70c7a466481089c102ba059c0c64207819a39e20c6c2cb031907e6692871f1a0906d6681847b1a09065600180c5019a28e20c6cf2724f244ec8084181a10246c2080c5ed0202434209dd4691cad047e68787371899041e8e08e5280ef1fe403b41039e260c6c77d40ef8ec21d8c2cf865a81bb38c40928e9880f700d4371401181ce190496a400383f2000c00880778fea35b2039d1b9092a07da001c0110fde004411085850bb2041c03b80030c9635dc039818d048a302c9478d591a72022c24f80710f12047c7e34073820e01dc00181fb00e60632001c077020e06040c68d770006183c0814003820e06346bb8baf00ee01ec0c080031fca111464994b7047652e43088617032901de083822101de041c5d7818d01ba01dc085c24308ba042c93f407780f6041c11080dd00ee04ec4938a77170e2d8c8b48427107a229c236836516a904ee03d8107044201c467b8c05159101de03d810700ee08844fd8a35144245a4213883d114e11b41b28a1681bb01ec08380770442004452d8bb5159e33f4121818922d220fc47194b9220a34fc9358b1280f7041c06e807b03f635dc09d818d21d252dc9f78d4920de021c038897b2821063603b810714a904ee08380dd00f607ec09d8073a1d209146328d4918164a3c6ac80731a7104ee0088077020e037403d81fb0302289c51083ed145e1e242218a1680f7041c06e807b036a2eba03dc181020e037409d807700f61ebc5d7413ba2de040e1f68b6e80f7296c5da89f1193201ec8d540dd820e088406e80ef932e2b2206ec10700ee03bc5d780dd14a903be083807714b62ed454c810700ee088452d8bb5048652e4882846481bb090c3a9407b9f22040a03bc2210c6a004403b87f5132e01ec0c680dd0b3200443fa8181000603ba06ec40520de01c43c3842f01ba0abc1c39405010d01ee03b822100221fd4091818d282a265c00887f50302000c03d80ef81de324c1f68ac881df00443fa8cf7088e01c203dc0110fea41bc0fd801117de3194406807080ef0884008818d0fea04ec5d780110fea26340778cf700ee2b248af807b0fe503be4c680110fea41bc5648071119e03ba09dc0110fea2ebc00887f50246505400887f50c6a081c11b81bf048243fc45086170c7e15448c98235084603b423688a7115620f4413813b027a031c0368ce5286e07da11bc20700221fd45648c65090e33da103c0110fea41bc03887af159208dc632418d856e00420c0c0770302081c0c642bd92be43fa0c0c00300ee060416183a70f020af41208f1485870e9c64142bd80221fd45d742b78fea35da110c077031b000c32d4181802201dc001865b0bb218d40c68767225a223c1c383a7034a1e040c04073844203ec039884c85632a1438b427f8bce18f495680e50a76409a13dcdb51a4509d62a384ea84df116c2b24267805639a2130c69d090109562e2885883db07b4993423f847e2762117c4f90a55088e1df938c841f05247e04209805609ba103d3ed0021030e2f680c283fb011466641f98ff20042001c7a3000507ce27784fe83ab19e436641998aa6083a0a8c63b1f6901de03b9020823738245ae812b1c05044631e85e705fe0bdc05493fe82031d641d7407391ae01ca04cc83f042101de008807702360044526807780ee090412280110f46244431e85e7020e279c52a8baf0132167c3bd83ed00e21e242178fc70372212c44b83d5020241e467b8c031a923f4c9748d391b723562080c9b718c9026603b8241020e2ebc0fd824514aa179c2c3800d233202640388599020102662a8879d1b4a4dac3ef849d0a7211646ac8a4911b501de00881110022075403b80990246091c31e85e700221e8c2f2810713d2279c67b820102a2352431c80c7033201c41fc842503fa3b8c0c29415073e07fa0ccc077020e33dc100809902a2352406386390246091c0cc8ee3084e07e463241998246091c0fc941482a301dc0838cf713ce27a404c8123048e00443d1815100e20fe40cd8fd303fe34e4a0a897882a30264091824706fa466204cc01103aa00440cc801100ee054431e85e7048e041c5d78d4919ee07ec04c84290b3a)) (q (ReplayFast.packedGroup 6 0x12563e587ad1f0512461a3802c890f2bcc2438b0a891f2c3c53381a503163b22243c279162912161248f0489070b0491b4205840a3412219c9170865120633b8e0f04f201c223ec2931c61037606e8e6a88e31f2c7c1446d825a3a620f8d38712020caa0f0c1f103c21742234c25704b61d520acc029086a05641c7846d12de25c45a584691e921d143a08b1d16521fdc5a2810b11061dbc5708071216e4264587446d871e056421a80290d9611a43a38741088a3d244b78b4b16522c7459f87f70f72191c5a285f10216220c4e08ae100e22ce484c8203240e138c5878849216e25b457d8b4088d715c4528446996124ff45944467876e436a232c747088a096c1a381a6871f2ca41c78b4a88c31d54388894c86b713e4731435986b62b42098c13106b10a7e14f829105323d0214fcf29053e3d6a1edca1117210d961ed836525860d9c51e43db942629bc5ea439187220f6c33b8367087511663428e8a888734e43fb8d328877293c5328a3c886331343fa8c6486db1acc8114363a8960d8c1b68bb8885b095c85b93be861b009c0434307a35a08f2181c3071d2e0c0c7494307860e0c32098c137026239d21f2ce8f1d3a0ea47404275886238ec0978e0c84cf099c743402984ea3dfc014843516961f2c7c18b290f5a0f92208c9c5203227ba1c6c03d1b010b064b589c480ef0e3403b82c086e313e427b8f7907aa3dea184c6b3276a3b2401a86a30086174ca4683b71f060c247ba427584ea10d45948411168a17c44e08a0506e22bc2208c7f7169509d613a8410884b11649c742b78b12160c15b90aa82b3056457842bd84820af213ac0290d6609d412b8b2912e22ce42168b490876404c20386eb14ea109221dc0290d664ed43d687b11e5616845a58b410f9610ec7cf44418002363a21dc4370b223caa21bced71c9a13e4768443596522d24216c7f5169510965a68b450fd22d2a203d20d099246621b5ce071c7e13e471c43599c0e04d471d412b8256381c0938e0c85f70bec40e412b825604c472442758052101c1b580291bba0b9c13a8141011e2c2499b8357225e0d6213ac36b005237746e482e70d66010c12b80e5259221d400b808f09aa09d459f8a0516722c242ab83571bce10920e0c6010127024c04b85f903810dae1b584118052101e5a58b2907cb1fac3fb87f5169a2d145a4920f0ede0f3e1e1800c87732f546928aab1a060e66040821886d700a40218e2915e20e641b5920d233a46641d7cb4516961fdc59443998052010ca4d8dc90d66095c36886f105560fbc07e438d9c263472151c2a3052e3d6a1b5d49b0d660dac71c948d276a0edc10c8e431c222f0c71a436ba9361acc14b8f5d1eae00ac351948d276a0edc7b08ec31ea60c262c887cb16e90a766fa8de50b22368a133c12b1c31051e6298c5081fb1b443d88398811f215c18483071d4d00a65788147005203f414e808f1e9a4bdc7be80bd04ce3dec8468a05168a158c2ae8b3328922cfa133c4d504ce025a14ec029028e114474a408f8052017474a8039028e023c133c1ef1e0903f601481471d2a114474a842d0053051c7c08f3315e21d5474a80a91c620a4c1508f4d1efa10dc1c68f771d321f4c194836b00520b2c07e84351e0a514c0ae83af1ef503f657881471e6600a41658f810eaa38c41498f4d05423df421b8f770fa6375c3688255071a375474a80a904ce0a74071402986d613bc0a38f810eaa3ccc5788e3105263d341508f7d086e3ddc3e9838d00523dfc37d86a51d2a021c07e872301be0e9c48f8267116a142c7bc847f00fe281c00687e086d7051c71881471f021d547998af105263d341508f7d086e3ddc3e9838d1d323a541b58f0502ba3dec5a6852910522cfa1b5c1471f021d547998af105263d341508f7d086e3ddc3e98dd70da209541c68dd51d2a02a413380e5053b001499c83e5271e49c4503807f1669099e74c8f811ef604b42948a571052291a0a3caf1028e0dac59441479d2a2bc4043814701be056650283711651051e0438af10eaa3a54054814704ce3d0c0ac8f2925ee3d0424b8f3d08860c5479f4159810e051c1338f451b86371474a803900ba056479f92c91d1e14a4097829d06ef0554770426795e21d5474a80a9053e0a441338f5b1eba125c7ab84431eb20c562798b3884cf3a5457892c9053e00e402e82671f563a8c0908ded1f5205647d2852916722cfc279854d0a963f6c7ce85bb0c26486420891a8853b024c7ed8a4682b3017401c8159079d099e02e8e9500721d54054825b092e101c99a86d10a8e366c01082b3067e3f349c78b39169a2c7457084411f1d051e57881471e8a0a74720414795e2115c0fe86d10eaa0e346c48e95028e0c546e18f431e7e389474782671e7a0954358891707721bc218ac38d053a383471d8315025e14a421b8e370fa611ac39d843b06ed07f60fe8e2505463d020fec29f053a38f20a3caf108ae362474a8755028e11846e18f431c4a3a3c37d82a302560c547a081fd0da20954a6384371e7a3cec35187d308d60ddc43b887911ee23f439d87210a461f2c4cf8f470f5603aa230caf108ae1d5414f829d1c7a10dc71b846b1651051e57884570eaa3a540a38341140a0d9c58444579e420a741488e2a88a30554782444d895e15ea216c0390859111e2b08d1c888700e40ac80e48877) (ReplayFast.packedGroup 6 0xb8435f804b08e607b403b87930ca2095c06780f9204a184c32084c1099e345c0b5814f045a02dc851824882d7108c001816b04660f6c76e8eef15560fc424042638c2a40c2102c159010601dc0f686770632070428d82050aea05940a9920f040e0dfc17083b504c60ebc70780031a0638cc17184b51c55081e3c9920f06761f7a102c61523d505661c1830106320e14170807703da070416083af000634940ac824b05061ccc025948c82b3095c0ff845d04d61bba041c31900ee07b43c9808307aa111c0a981650cee070410283af0006081c692808702b20b841bd807f1c1d0f5602583d5241a404c2f48f6a82b30564359902509a21eb479593b50f96168421b8f9f0b22345a103c00303f2081a223c3830b0215f43a384a30fc612c43ee408383820c642238077040a020c807886306f60fbc240911f1eb1111e10283af0876031c00184471ce912ce0018a668773020c27a43198382050c12d867709ee0e0c03b8319096605940a9856b02fe0ee43658fec89670c640f680770f2613dc1c186770382050c28d84b309d60e0c35886cb204a3fb426784e91fb912cea4187dd2746185428e431989ee0e0c33b81c1098e0c62219c16709650ee633b817f0f5a07b43c987dd008e003430083af07e6000c1dc431986321564219820486330c6410244f783da07040a1832f066208e227acb3900063412275c17f072705841c944e9829e12ca24bc617242d0c8e0b2817e8633020c24b8329223e0c641498f4309ee397a18cce3f09ee381a171c29b063107060e082e301fe0dfc19783f8838307040ab815b06460bb4259867689cb2f540018af086470c8c0e044d39a3a000c5a241c18706070419c833d07f307b411cc4c300ed07061c282ed047200e433b83f9091e07b4328838300ee134c3c9835d0fbe1d1c30e84450381134e0f680770f2619441c1833b008e1f741548093091e180211cc3830cee05fc11c80770f560ce419e87e303d908e60bf80770f5607b4269845d0dde1f7c1f98625049a08e2269c24b096513360bf83f987f20e4a263c16702ca12ca25bc6d725da12dc14544c5870612f60f683370666130a25bc00f20de1d4207cd40904ae1acc36590250e9a15d434580f886530ca471d44b39dde38641498ee089630ce436244959ebe3d141498e40891f279c4ee87f7138510d674782931d250ca679f82931eb10b567a282d51ee50a261448fab1d460ca47c94309861239021b8c4351f3a12dc71c4317862e0dc221ac4b1096638f2219c435223e10cc14a84f71e8510d67d484f71ced02ae055843302523a8c14a8e8e8867397c14a8e76882b055c04b43939dc23bbc14a8f0e8647056c18643199c1a0c64717431786463a4c18b8e9686470c8c18e8f4a871f389471f82d51c5d0dc674f8f5506323da21b5cfab1ede0c84751435b9ed23cec16a8f9482b3098c1b5835b1eb9040e0e48b4f0205020e0418fa702b239e21b5c26306d60a6c7d484f91ced0ae60928e2485130a241508e411c1a0ca471b42899e8a3a3c1948f3a850f247414382890572520c33c92f485871b1c34f86e5254a4c320bfc2c302fd0db6a3885a4864f1094199868305190c961f9878285870b0c14a829b1c490c5674782d51d2d0c2671790551c190bf61908f12858f38bc72083211c19051e0a38c6118be1fc463542c39e8238f41498f5a8463161c11842639f3a38e414d8f568207040c77741c984c607247af83171ee5098e7b48f9706363d52104c2a90ca24e3c3f185bd27510726192831f1e95056627a8f9e82870bf44d240ab9cc604a474940839f3613dc2798e7280ff01fc7af8f4b06423a4a03fc07f10320c6c753407f9ee60c9c74b40539eda0b5479f4029875e05647bf805300523f4c21a85f113822d2c5998a050f963e0c82c8e3100fe2bc2014c05302b23dfc01480831efa2d2c3e58f83086a2ca43f58b4d20b20f0c71886ef03223d3414d8af0810705647bf83af00a611a401486b3010602ac81284070af208247bc40838106014c0ac8f7f1cd60dc424a8b3a81571acc3658dd51bae010c072801b015643747dc863d241a0c247bc40ab8086039405280ab014e1b2c6ea8dd702861f1431e920d1ef20724104c3151ef5072632c8f0482871acc7ec90248107014c1b6802880a70ebc0ac8f7f08d200a43aa8e951e6602a43528053181e050c7be8083086a1e8c2f8908d13824ba428580e3099a3de41658f4d25ee1b1c9a18262828718fc7e980a90e221b2c0a185f1211a4ba433083930e921d343c98f49068e0b1c37787df01c20fcc31283070391050e7e484bc80a73a543aa80a900521c441d781591efe11a41c780531efa2d2c3e58f83086a020c0728143099a3d3497b8af0828725c43a18571181642dc8cc848f1681020e0028039082a4fca029c38f00521d543888e95075e1b2c21a85f10f26014c041874d068e39443ef811182ba185432e408380a610d474a83af02b23dfc2b88f7b234e050c7ef84331671014e21a80290d960e3c0ac8f7f075e0b0c1658f330d4a3a543aa80a90e22039408880050012008c01c8045082a38c47bc8f4d0526014c988885b117220541048f7b07263a64041857b0e9a1bb4232408382b23de47188793075e17c46ea8dd700521d1c29c93d508c22c042e88eb120de0d3c0e780f3010512f67c187cb1695)))) (q (q (q (ReplayFast.packedGroup 6 0xd7401286ad00d2048c1c282f10052125473d85cd0252028478981ef006500a60128069024600a41c240a1824637a46f380bd01821744786805b198e07941ef822d0012073a014c2f102461ab41ae80a10b9a00a41d984d50a0203e2014c1230a9a00a46878de91bce03d405e80c1172217441168f0c814301fc06880a10572397a068c27d1cc5028668e82cb0d920a4c71783090e0221cc4518d2b0e7101a651e8069092a3d147b9815706f239ea034c025147a0dec0338087005201a49ad843280d30ca40ab8f5080cf1ab4a29856f0e5d00ce26a9188805314a4687402583da01dc3c98025006600a417d80a101a2130a014c07702d607b4019802905ce02841b6833f098500a60128029000601dc69280b903da1e4c3288d1d0c5e191401981c10dae36ac0fe8c4d26460a2c83789cf00d2019c66c8b91046208043dc8e451a2e20ec2c285d5200223bc2a8924509c2149c9878d0e83fb00cc0128029000607b40b580771a4a070436b8793138a09641a68f490e821bbc01687df19b210b41e083b707e61afc30a820126ce168c55587cb127e345a0e0c0b900061e4c261948319b2070462684a1011d0706001842508ba01c448a8b9082d700943aa81ed0066028403b87930986483ca41833f0f7e2532068d483067e0f7448e40a1868612da047c08f144502760fe8f331c620a847be405384ea0b047184051840a3862012c033004a0cb404e80a100660094290832d06fe014c028409d8dae01be25b907080a319dc028814b029e007a028c677006600941968e0f0a420274028805d1b361b640f6865104120aa49ae83e700de001c98a8076813b00cc012832d050e07b2029c85f2652003c9ae81ec80a30f7414440258066009402883371b564c8c03b81ed07e2273c1248f1080a30704165802500a63ea40288e791ee2027c0198faf013a383c190831f1d4a09b47ca409d8e020c0419982ad12523e52029c0251bde37c4019805102861b4420c91790bea0a0c19b932310be1e5c033806e804b00cc028814300a61b5c19b8dab26460a2c002806900ce09a416582912642009403b81ed0f2e0fc47b589cf049205ac2fa8f0f1e1612d42218d02804b45e416b84af019e36546c78de5045e0274092802509f20342148c03300a60cdc6d588091c5e3834148815885af1acc5ec4291863a064471b426980665004029c03300a2050c0298283038219dc03b81ed075e483c3c98003001a09a47b585f90bea2aac0408d0283830dfc0198145897a01da095c0470289014e095803300a2050c16b829106f6014c0e0805d007a366c36c807705334c547b541c183820b1a148c143010e403c14c81650a360ee2095c05102560e0c0198333066a03ac102829103d90b562508208825700cc16a805d0706096409542d5870a0b2c16b803307060c04199833505a90b5e028814300660a0e12c86d10d66414c0238419028b29d40f6405180a20a0c050405180a200cc0a28809066e0b5c0ad867706fe0bb400fc01f1c310b5e0198145066e0e0a0a2c0510289070671781c11c8105160198259028a055c02e838302570cd409541458cee02840a2815b05ae0dfc70782ed058e007e00f8f0e85af056c1bd830c85ab38bc71e83091c8238dc37e892883830c7c0e041cd800a330a095c047064e07b2028c051010e00cc82981cd025602840ad8e86839b00cc19b932100ee4c8c1c1885f05ae07340ad80691b5e4192095c0a102b6014c17e8efa814300cc262807680a70dec0ac4051a0a200cc16594010eb60e3c828803320a60c5416586f500a604b416a852902563cbc050832100a2207c451873b0f9e1f4c1ad8333028d04ae075815b1971037609580dc85c702a4173925a8167189c20780b30ea10b5e3c981ec858311b47bd426784ce3c120e0c1c11c6d0a6670382d71c5d0a464e6824a8507056c788426b9436000c50042059cae049474341c1969e38620accb0900063132075ca05000628f2019c0330ced020e18189228067020c014800302b200cc7ae8f4d01d60a7c82c826a81d70a0c019c159010600a4001803301d60a6414f8fa920b207047d640eb8052000c7bf8f7d01d64bda019c159010611a4014800300661acca4e807720b20edc1f983ef00e207b413c82051f120f347ca8f1104921174626420583da000c24089c51a4a07fc3e582491e2903ae82c8204806705640418e951b9e00e401982911b8601dc1bb803680673a543aa80a900723754799803308a200de3d587b1198e45fc04940339efe1a9401c86f7276212bc2678f7b1ef200dc279847f117224840198f830f961c9422880e38596038a019c6f7095e133c7bc8f7f0d4a00dc9d88f7b09e611fc45a88dd1172248426b8dd500721abc075902324de3e046638dd902460504019842e82b3020c0ac8f4d1c560a8c141c0831eba00a400180770f5a09ae0e08f6082b3020c0ac826387a20a6414b8e3c82b300a40018263052e01dc3d6815884c73dfc014800300ee1eb4102cf8303831f2c692415984323492068c81701a1054e22b847d1e6503e62a7857e81070c6403b8205009607b43c9816b1ed60564807837b05c2020c70780f90aea054c1da807e81f301dc18c82050d7e07b412b847300961e4c0b58f6b034e056404181c104c603e4907416b8bd617d441740f9892e0ebc001900f06f6) (ReplayFast.packedGroup 6 0xbc0f6803900ba1944154842509861e4c19f80690ffe01bc8c5403980ba0d0c99d83f123160e343ff402f803e00940f6843b00a603e406e4029804a005436890690d5a096409586d120d21ab437985f504b21c14863932500520d341d8841121c209548c1401f804a0124017801f05e20dfa00fc049005e056c0ab80251c5a19dc00f8025009200bc1788015066e0ccc11c815f02b6019c7868f1301363a1a017c025009200bc0ed8039005e00940248e2d002a1c1436b874d1b3600fc04e86768073023c707402f809207b4017804700ee005401780251c5a130c9078677067e015c04e805d0072055498a81531265015e12c86d10d5a1804379402f804a38b40e78077002a00bc1f7933b00ae19da01fc64f0dae096412a803e8093012400a802500fe07b411c833306fe383c17282ef012619dc1ee933d1b320dac15082c6812b349c0018b4c81273d1474783211e5d01fe024801500fe383c04781ed041201dc1b683dd050d01fe0248015004a07b411c833f08ba1ffc03b86b9084a0aa4328804704b229d490780fd050a04c4006924f02d101be02e85f91a51018638582e90d720b1202bc05d0139012600a86d7004a1c1402483370e960cdc991879d03221f7c03b83ef0019012600a8057004a1c143ff86b90092018401481ec80c31b5c3a68d9b28c1012602480578dae0d0c037404981421ffa01fd069217e431c3d587b1230500ce7128e11075238d2015c02b04c100be1a686ee80531b5c12c874707fd00560f68029004a123c03b8677005e10ec019801507060e1417882ef0e8e1d14103833d015611143de85590e520bda019c02f091e07b401280290e0a1ab4365803307061d1c19d83b0806700a401290610e0a411436586ad005e19dc03b848f03da00cc71680f901c20bac03f8057017a0e42019c029004a42fc38286cb0d5a00bc21d8077091e07b401981710e9a14f4241869100c2069a019c03f09aa0372017c677004a00bc00a80331c5a055c0bf4033805e005433b807703da00a4012803306fe0bbc27540338e0a1d1c3a2820706760dec30a8621012a0c8c350401583da01dc3c98677091e00940148705006606f435c8e2d206a01a43968093002a01640418e0f0e8a0d4c17c90b708cd00be0f680770f26123c328802500521c1435686cb208a42fc83090c70aea17d4017837b1e62120c2518fdd23061a443de814b034e10043d683df0a0a103486d402f8052009485f8705208a15d424790c7039e418436586ad03da01dc3c986770ca205b4707874d09063f7434881a700921ffc017820f014901267ee84a3120a1ab481a812711e2052402441278aea049a0b6c6ad02e211941a982f902da1ffca4e87ad08cd01860b887930e0a1b2c85f90c70e9a17d42a2918300c21004119936f198d02f63a383510761015e01286ad087601dc24781ed00ae020c0d38e0f08ba092c05e41cf8e0a411406f906082e31d1c3a28351069202543ff416f8b161ef406b87de829b348c0018b4882771d1c222825b092102f678680bd1e0901260248484824f36ec0b840d78ca21f6405940a18e0a1ae439540958e0a095c35c83b0807f00fc050814c812700cc0de803d04e5015e23a847701ad00fe0938e48805300a4012903503da00940148239007e0d147fc87c1241e01da01fc047027607b41548651004a00a4385825b0cee01dc0199045005e1e4c90786ad219e180430a862121ba0bac367854f0126015c367816f0a32078401f81d500b60252049c093007e15fc28c41c98e16096c87d92cd29064eba0a6ce9902523dea09dc025005207b41728239065e0db403b41279cd604bc73a40bd825e3a1a050c135024e3a8202bc163014901566e18dd505b2363a014c077004a00a435c8257039e015401e80bd03da028432882a90f26483c38386150c42189408282f30262527402b814d0a8e1464300930108920252098c79300d300f414c40578552194401e803680ab073c03b802500521ae405e81ed039219441548793241e1c1c30a8625020a015403481ed0ca219dc3d8800d07e6015c9fc86f324de08cc2428e19052e3bba02ac02500521ae403b81ed241e185415486510c4a041417987930e0e073c098850900aa01a60de867680ab07240f680bd001a01549da87ad07e6084c09d845d1c1e0e44034413b890a04ec53e8a4a82630094179813083930d540e48e0e837b098c0de8f4c826304c421d41cf80ee00a401281ed05de1ae432882a9241e18543128104838311046ea41bd84c60a8c715416b859e3a5a098c1311c6239ac0998f7a82a71ffc06f82cd010d040e6e984bf1b1d03e628782f681a304e49d640c1996e395a052c3a51dc100a633b80290ffe02f405280251b9e00bc01986ad007202841df85470282424c9c984d7091e07b47468021037a49bc53a9068817b020c1ab8e0e8143016499b80831c1d01fe019802f1b9e375401b40699e9a3d8c18d8f8080670a7c7a692f71ef900be0a984571e9900a6014802f0206383a017c02906720fe2014c07f1c1e01fc012835d0cee00a46cb8e931b2a3a5c7538e8f086a1c0414a8e0d1d46030435685cd005e1bdc83487a109ae49bc21281e507f500be6ca8d970f621eb42e88ea9085607941ef86a91c920fd4169809f005e0e9c98b40298052000c1d74029805205fc1c984cc8053)) (q (ReplayFast.packedGroup 6 0x1d84854411f8c921e340d990ad1ca503c659482830c7a466487f855102920adc07885731a06047c06281990b921de4107411f8c7a43fc0a491990ae6340c03e85691a1e2ca4102806f0c7615442f3864d023e38848698479030a041c04d883f0f221e548bd81dd04b2336208fc63d21fe05248cc85731a0601f42b487a32042179c2c38b290c9a1de43b8820f0b92462412f8e250f5a0fd471e886f030238aa078c28300de18f487f81492332154459481231a0a031c08f80f11a0601f40cc877904fe0ac470341999c42413c23c8185020e026208fc12301ce021a078c283233215b468784af16523414063806f0c7618f487f81490596047c3b08779041e061c108883f1082223441a88cd035603c49ed411fa33215b46878d050aa2478a017c4d3005e03ac04a8121023e2e441328282823f04845c882b72972340c2eb8fe51a1e127c12191051a0a138c59486350c9216142f8866100de185c3db81990fa2047c4b189ab047e33640388149040206cc47941218fd601ba017c09501d6071414182b70be2270403787b70fd600bc59481fb024207d64cb8148824317c44e08d050b0a192c605812b07e2343c681807109c6127c2eb878d024103e659c80f91665071615b863d296e4664810816702ba086c0fa85f1138215040c6c18d03890a0e5a080031a2d037e06f808685033c4477082db1e090826388806883e308240f8427d84120a0213ac2090d2d09b610488de839f08240e7426984124b32131c209060d09861048a7483ff08240ff425d84121ca206cc20901b10966104837282d308240b4402d841200b20d3c209034d09561048eb8849f0824300423984124fea0e3c209038d08ce10490388463082491b421f841242da101c20921f5068e10490dc80d3082434a402184120082019c2ed201d00761048c810e5a1a3c3828a748017002c32a848e80331e7412c825d08b6072c1f5400b840608c412b825d137e2684034800b0066087c210896712fa07ec4a789a10d26095c00c868104ba004c4e3877f0c761bbca3c8423232e426442489b3107a114c10a899b022e061407983e48017268412b801d001609740d1929d0066091a034c9bf00d226fc4d0825b04ba093c11982390846105c4d9424f848a087a11cc9a112ce096c00e800b04ba25740d182a7046501a64be803393420074005821f0482068c4b382570016097400982430482253c4ae818700d23f4c4dc809100fa00ca034c00b003201a407280c71c9908c611889c28467259c4d0895d1de2271a118c233000608c210fd02104ae0074005825d0352087c12742339392000c4bb42318fd625ca117c25b04ae4e7c33f421f8d261a043c142138cf24b02107cc7f00062c3a073c4ef01921c7c39880e71cf108264e2800312e102c6287908c815b18fc7de4065816202b40328116821b1e7432881c30bda0432102c9c30407000c4b741fd8ab6340a0f8c25b11cd058e0b184dc83db190489d41e583f6480c94641e1a58a4ab417f4141830e05020eac1f11e69043e0d7913f1f9e087a06dc189008d02ae087844501b500ee07a80aa803736646be4017807605ea007c01b001e001c00b81cfa85624d20e4c95705fd058e0b184d8837b195400a41b78006518a020c9930082393a099c63b0265060614a82c281af0d1c06b407b875a01ea07ec55301f905fe165836282e7101c80941718aae21fa0b6d4970f5105a638884988163171c05841578c7a1a620a9c115088a48420a5c00315c105262598aaa828f227468a4145a2f6431483540fd88f618c407e403981ee155c8de8831106e224c468882700724a54187813c81df03bc59f414183f60602099c7b9026504d647286091e4904ce10088ee82630fcc123412b8af208ea000cd7b000235fa093c47b0102178c462942481f3178c07c4121837223ca07ec49f1f9503e6318818b08f6430c74140ef89c6263a02fc89b00bd032e0fd86c0817b032c8ea81b68157127c2f0864b03721e243028a1880df01bc69240a5972a000c572403f96f600fa050d2050fa6517204dc5e30f661b7c89b409383661e24409408f829a01fe3fa806f80062d2a017c633005d016e2f3901b00b6024202fc7bb0811016e02d805f1fe901a64dd800312d1019e505800313f9015e31b82030b5901263d180ee808f02047d0403f807e2e5c65a403f993600fa020d30b254100fe21e8b7280731e248c2402f8c6e3502012c12f026a380200fc1331c8d005600a801f004a0cd401c4025802a007c012802f007e407483686790d0e011c6d5807703da1cb402081c905e9011e80e86d900c6217c0348076808305041c583f102820e2c12c8e8d263601ba01fc015003e0d2c6d583f8805f005400f802f007336ac16a81ec805f005400f8dab007200940178e2d002a007c1a5806304b2450c99c86790d0e02740168866805f007c01780151b5600e621281ec805f009400f801506821ffc35c834b04b2450c343802d03d900a6004804110d9007e00f8029070600bc014801f002a366c6cc86d70db600e418987a1011e0aa49ae81730bee0f8201cc015005e00a46cd86d90db61b5c02e885f1b32007c1f88069012e462c0b985f50ffe4d741ee8867028e0c4401c803e805f01dc00a801f098a00ba014c015028a00a201fc3e307a500e60908dd4805301dc00a801f0052) (ReplayFast.packedGroup 6 0xce0188cd10096161c90686bf04ae187c30d858d0c22144c01980b701aa077c06784cb0706023419b83350556515c6e0408d8c3e023419e9457058102362e085c3011902de2c3920d0c36184428980f10a3902262c38dd3058a126c096403180620f0401883c30111023636e82aa81130a742c38282807f161c14e8d411bde363c27c8de4806300c482c8031007e023404491331b5d00fe2dc8031293a170c3d983fc806300c42dc85c104fe1372018c5b90b8213740188257007e431c30e8119295500fe2dc85c109ba42cc88e803f02420bec05b81148233483c01741158b1a162c1d18164816f162c35981e703e21bac1fb93e5005d00fe2c3858d287200c412b861f0c3a162c2c685c10b8617142dc80b709ba136c359827f01aa047c1398005000e36bc0b3838302a6045412586550ada04640d5841d005a0e8c0e78337007d073e15586d106b906ae30e85c306761f7404c416585b2083a08ac61f0c3617140fb857d022a4ddc19d823c82a7059c1c1861f0c3a091c150815323220fd20a9c58b0b1a0e8c2e185c520a62d3c1f583f4816f00f4a4e80b70b8616e47b583fc816f00f413986790c3e06ac06a861b0242095c2c68089004202dc6d385c10b72527426c84290c3a05942c585c30b8a0e0c8218153039e1f941d1803f87d600fc6f14121808617042dc812129361372090d49d277e37d402185870b8616e47b58c82806300c409085750c3618440ee851f071204b412841dd8242143c018857507120b8c162412d9b1e0b3c6ea403183ba447430d861105a6147c2c3858b03ba519c09682b51ba604842b984ef0b0e36346db8dbd1b3a027c01841dd824215cc2ba807707e60772096c61b0c220b4c28f82570b16097409085730aea17042dc824d025a13743758076849b04842ba85730496186c30882d30a3e047c2c5861d0b0e163412694671baa0b5c1b4820f05420e8c16ccda31bea0eb46ef42d7800606f46908c7d245a3452126c2d704990b4e090857304ae16342e085b9008609d4169808909ba526c16bc3f300ed0b4e09085730aea07761268dae8243186c2e086110b72145c28c84db09b2077409042c18b8a17042c682c0858f143c618425b80060b4c163405b8c7a016a01dc55b007500a6021802883cf096c0f34029874e00a2059c347016505be3cc816e810b18ec04242d58da61162169c47b16790b4630a8864859718f49a39027274e404c7938086858f33fc0018b2e858b374c6ea82d11bdd0b0e8ea853484b31d8c12c42c180d6008215dcfb905290496334836e804b370c6f782db1ba9007e00f8e3b004a0492094c65d11d6198a092c1291c15011e0d78046820307a482783bb0201007e092801e846b3c1411a8e56841308cc20f4025804a1fec71d40258ff600920f3c6cb0411010622a8040828f14dc276412f96e641bc5be412d83ce0932094c12f02523812092c12d0249007e7258137003d018e03192b081a719441eb83df21b60dd412e4031806214442c888bb1036034c00181468573193c9fa42b784061012158c50d2149065e0cb802081fb485407e88d30f960e5212cc1890bfa3f8c44f41258ff6392c0928e6c836f1ae4158409584b2393a02fc7cf005f00bc59481b7013100be04a805f0fe200ba02fc0950fe2017c26942b38596213a073c2cb01cd0ac6165903a803b0b2c00e41e185964b8a043c1e1010d07560ea808683e307c4043427d84fa021a156d293010d09d613a808684db09b404341c98392021a007c00f010d073e0e7808680830b2c02042a785964282152c2cb1c45073616581cc81d30b2c07442a385964732008c2cb0021044e1658112836306c4043425d84ba021a06cc0d9010d041616581048543118c04340ab8156021a14fc32b010d0a6616592e0852f0b2c3fe42958596496a106c2cb04190a4e165830a85230b2c616428b85964e82144c2cb199d0a1e1658cbc850b0b2c405427f859643aa138c2cb25cd09961658c7084b30b2ca50423f85965262112d419010d085e9f780868423112c04341f5859640220eec2cb1bb907161658ee6836b0b2c96e41ab85964d5a0ccc2cb115d0606393808682430bcc043411f85de021a083c2e7010d03c6176808681c3038404340d585c2021a065c2bb010d030e1658270817b0b2c1c040a386f6021a050c2cb0e61026e06a80868133134c02f802e80f301e432e405f812a048c04c821b02422ca415b805f1a0a026c0508283019601c41f881f481434084823904e813704845948d0503f6086c3b0809b019626d202fc2b70be201bc04c809502422ca40fd821b024618fc7e992e9211a19846818d0f0aa2091c24f80f5014202f441d8941189a054404380f100be0a0c2c285d722ee129c051820e80bf1d8431d87b703f6086c1f980c3042e1f3405c8719020e0a9415982df19b2017c4d84107a70e050a078c123043617c433082470c7607ec1f88071044a175c141913d209d026e0918149048e1f248108282813302540908b91056e2ca4078858f0246026455590ff057a090431f8d05018e026c9648e56813709040fb83f3100a3ecc72b4099965203c404a809b1a063f4c6828b29018e0624272890f0131026e0c485f10c6a12bc04d8d0f25d234140da80c710d2157c0838609119613f204dc07d0312176c2c2855b093e047c03887970136))) (q (q (ReplayFast.packedGroup 6 0xdc60585710cba184c30a86170212483c3a1873f043e0694023845f129a3f0c02582fb00860a5c04d8021038e060a025c1b503a9011e10280370be215c432e8615241e1d0c014873f043e302c83783f4806f00fc0148793006e0fc422f9483116e084c1924037806e000c5c8803f0846014a01bc037029100fe2f889c1126600d4014912512061bbc3df83c3129900de2f889c1006a00a43b08037234e197430a8629241e2ca439a803f15c2084c45b8735126606bc1418159167e027c2ed9459093a2124374859308f210040b1815503ce0bea01fcb3f1666127c04f40378be227043c985510af2124c01b8ff30c2a2ca457081af1e1600fc59c91d704b500de2f889c1126600d4014865902ba3a5417d80b5078600a4a36800d02de483a01ac5f1138224cc01485f1006e46648d3865d02c2053c0ad82430c261854892920f040e00d48df88b704261e0c3d683ef0786137c22f81430cde12940f840358be200dc32e8615224a108c103920f0c52469c1218161047646644e080290ec208143c984930f5a00d403483c30d7a4ed40c88047009601d41b88b2080eb0dc4053404b841e38ec03a80a7096602040258aec80eb0f6476940358f2646642f8865d0c2a483c30886510daa1d0c01a4069a34e056c0a18711084617c4121823b2332270410f8047041e2b840a480f90505011e0018074806f00a42b881671fe618549078207116e408410987830c2215e40af87930be219441e181431fda1b5401ac5d1035a00a445b82130f060fcc39a85f1138200d400181490506139459c8b33024e2cfa01ac5f1138200d42f889c1029234141418bd501b6340a014c5f10ede00a401b80470c2a483c845820700d21994947846a80d3011c30a920f0e6a00dc8928423040e1dbc845863d0c2600a42f889c112661e4c0b0824502ce053c0ad8243011a1bb403491bf02864834200849d00f612cc04fc00315c22c2459c8b3f035e516407d84e3058502360468003014e027c53340a780062cca04fc06f04320204272408d80ea2c845958a6307322b9a023c037005217c48768ff2806f08143b780290be227043c980370fc6520c90784230c2a093c47c800d1fe619742da82430ae2011c03dcb2900eb2e44029c1491dba0a0a023c003163a01bc5708283167203bc5994037840a1dbc01485f1138224cc01b875505f60ed4359802b2972467c0d383ef076e0b44245845e806f1dbc36582050f2600dc1da86b3049e01a40d340378be200a44e089331d2a00dc7288111224900de3b782050be200a44e089331d2a02a401b86ed01721c443658afb08461f641a3905f011a1d3422a906f181615c41fa865d079218a40c2805300060524570828309ca2ce40238b3280a72e4459481e5029100de3658793034e068c0b440318e22275a014c03700621dbc2f8805307e60fc447c920f2116023481290bf076a3d2433d867d1d2a1d543a681c525d20724014820e80a700dc018876f0be2014c892920f2116023481290bf076a3d24837867b1d2a1d543a683f50152102c9748fb30791014e01b80310ede08142f886150c3a18943e087bf1fe6197402985f10c2a3fcc3df87c10c4a187401b80310ede081432887d9013e029c03a807a814f194449986ad020a42f4069926f045a117a04fc6151fe61174123408da24a483c81290bf076a19ec3aa83471299020e116824680f7253422f86b3017d01d6328845d045a253493786b304c1014e26190bf076a3a543aa894d069207d405487470af603841318246806f00c43b787930be200dc97e86b100ea1854310862511f23fcc1c18389048e17c432e820508ba25fc261857b067a147c7e680d8806f1dbc01882050f2617c40d386f30706422c367845d0c2a18647f981e3048d00c63b78205049e01d43c9876f0dda1bac102824f034e098403481910be23f4c49986510eaa0bec01580430062014c1db8037070e122c5828267010609aa034c3471fda05a4057907480a71dbc102824f0dda069c03a86eb04c206442f88fd312661e4c328807b0eaa05cc015804300620fbc1db803721b6122c9ea806917fe1c3c05386270cb2014c001836900063d3424384711efd014e0298a3c80f702a40b44075840e0e0a030c0b1126500d601a8b2a8097474c0c581af1daa3b0c0528ad1053652c201fc00307560d3c58080fb04b500d65928b23164e03f4590402ba77e174c3b7402393ee000c4fa4007800e03c40218e2d050e37bc00380f10086030c33d81e1076e008c1598dd305124cfc8288587006220bc14e8df51bbe368c6f58d9502ee379403d802b03a210546c2402b88de00d4015876d1161008e30f861d083e106c1978426800f001c2c3858d006650e401140338d7a521a011c0070066066408f40078b0e00c441783a707820edc1e18033023e001c6e98023000637d46f2829d1b1e377c6d182930d4e2f4406681771a02020441640078d72047c06180070c3e1874030828b065e106a011c6b90186008c2c38031105e094c6f2829d1b1e377c6d1829308de2cc4576809f02ee01d4040818e806718442c38031105e186c28f803e806300cc0188cd1006202341e183b70d7e161c90682570b1a012c285810701be09d46ea8de7005e03ac1b2813709164cdc6c2404b811a012c0e0408d90c600c2025c0310096161c2c683c10351) (ReplayFast.packedGroup 6 0x9663d83c903d602745eb4023845e1f0417d87ff0d72008c22980e9083a105c11c820b076e0e82011c7ff05f6008c08e83611c9205ac74c4023814206dc31f827700ca05d2008c5f3006618f482b4007818a03aa002c021000a19443e080210002006c2f98011186218fc32d8007004e008c2e18025080a076a011c6510f82006c0108001004e02a4071804505460a9c2f98011186218fc32d8007039a008c01880370fb64e443c0820d07da101414682910f320c0427780010efa1abc015403185223b242c88f788047008c05482a30ca21f040108001003617cc0088c310c7e196c00380030a0e09942098421079231fa013c5f3002230c431f865b000e02c43aa4007854a073400382e3052a010c1048fb9007e088c044829c80470084618863f00361f04328865f058e0e2401182e3052a0b147dc402380360084618863f0cbe0b1c1404021808202541258023006200841718026804701046188095049636bc00d87c10ca2145414c8fb90045010604a824b008e0104060804b036e508c05e4041808e40d40208234808f011c6508041817a0cc4a114023852a0a9c90d8405004302f403a81db00d5006e020821b048e005400180230c7e006c01040238082005400087c10ca2019c2dc85e70cb607ec10d8023018a091c0018e5705323acc0c48aaa8047000c0118a3f22162902033c0410436091c33080148043008461880a11cb101060208095048d010600a800100061f04328804100ce29b45c980a5018a09645d08e570bce004203ac24b059901ae125828080d31ad4030c70b20c5014e0008014809b3e0c16e8e7c8097395c6368f04808f3c4478282dd1cad00fe1de817c806f3ec47a382db1f0500d616487512505001e00382ba806706740cb40319e9201da016c3c50016003401680010f5a081c892920f04aa0d340d281eb121618ac33b402d878a0034a0583f68053031c31c886924d611ec09a402183f2000c157401f88a650ac3e088550eba194410882a1042e1d7c156841d072e187ca11868d0376007c05180ab044a0d4c0ae802900421e4c12485f90c8500a620285bd0cba01da00fc4050f820a8412582470be6000422982ad072e50aca11868d03761d043a38735042e1d7c20e862310aa1d742e785cb025204040f481ef011e007c1af833d066e01ac11980290af6097413a81b08053092c09485510376123402680b9147a343c9e88b90803f1ffc3aa826d26b2126c37f401d83fa343a00dc195140603245914005800a006c2bb83888037001431f908d0cc616f42df85f302b6091c05e845d0fc61f7c14294bc800b028400280ff1862056c0134005800a00742de87dd0c2a006c331401d8cca006e0ad8c3080131fd466c400582be30c2000c00100420e0c0008021005208141038615001a3fcc3bb81ff003900060108029040a17c400080050c22185431f920f00361dcc3bb868d04620f0c3c986511d2a1d54018894d015204e47f68eb120de039436a800907e64d3a00dc0050c2a483c892863d0c22000401080290f2617c432882d50036416413893bf053e0d1c7f6802d01d6007c32c811a805b0d1c2a280af0951006e00080050c2a483c31e85f105aa449431f802100523a543aa803101524a5c09c8347129a41bc14787ad007d00160008029040a17c432e800500363a543aa80a9006600b401887551d2a19443b9877704621a3401b402d806a051c0164037929a240c4388503081d00d6019800100361d5474a80050be21974281802c8067000400d87551d2a02a47f980210f261f8ca41920f0f7e0b2422e801d8262003200dc029078619c401485f10f260f0c002865d1fe6008400d82b903c60072016c0d70ddd006e01483c30d7a000400d82fb027622dc12f401d81061bba00dc02907864efa002c029000a0f0c01940059baa0aa4000875500421874892834706c9000600280010be20182002c5f125d224ca000c0010be200d432e801d0ca2001486089330a02006c1f988f9006e1bba00dc5f1040a00a401a8001003a001486089331fa61eb432e879325fa0084328801b012e000c016804710a20fd4315837d06b1011e04b87ad07de22fc01fc62b09c900b601a8ff30be21e4c97e8021040a07fc123401b8ca2025c5ea862b10de006c19f802c806f02cc9074005800a00d630a81d3241d001601483c3000a1dc412f402b9ef238c47be88b31e9900167f985f10cba00a482c83c3000200743c992fd040a194449994671fa6060428086850f7a189c130874d076208a41a88423005612b400293988057008401487610f2617c432885d110ba06b410780350056052201ac0dd149500ae848893701ba283a000c0290b0e162c00083c328d9000615485f10052081418280210f264bf43088ff30dae431c49985f10c2219747e99487078a0fcc8c480010c560494001839c803b17c43c992fd0039008601085f1138224cc01a80290ca218f48cc8779233e52dc01b8571001a088416582fb241e021c388816c804317c44e08933006a00a40108eb10486042c7f28ff30c2a483c45b82130f060f0c23040218be227044998035004200ac74a8755006e18548928347241d00de2f88ff302ba1972015c0210052081435e802d00560d1c1e7920e805700a42f889c1126600d417d83c3005500862f889c1126600d40148205007e)) (q (ReplayFast.packedGroup 6 0x4c0048b91008a490c4248943107a0004100863b0f72001c76091510f9a02e401584f48013007400d4007829a01540264005800e01bc00980090602000c0228023000a091c0058b7d16ce29b40c3802f1d66003422781a50a76075c00b817b0c7a179c08b92ad00a1002e022863b01e6083c0a08148800b000c66c80090386008c0058019008a01bc180802501e6083c017802100021e74227800d000a196c0078ff5021a12ac1cd8010804b004c00483cb00060092011c01300120f2c0018023004b04bc017402380120fb400c8013048e011407980ad09ea031c022830109ca0e0c1b38e8501a2395200cc06f002600741808003006601041b080191a16008463c800900260c0408e800306c2524c743402183f62ff449685ab235d0066009801d060204740018361001218f400c8aa707da3a1c02f8d130002113c080810c8033179c31e801303a2091c3304013803a006c0048019002a161c2f3802f007e004a00cc0150042002400a802307da3f9418080250c7e15a4017879d0032004c22d826f005217bc7ee9449007e00d401e87430b163a34081827c804b002400a8025005e00a60e5879d0032004c2f784a3212e4f5401f86190d62162c11891e4804b002400a802307da3f940e58301012e17bc251856d004a1e740214025808a00940188a2d2172408c38a4025800600a2011c00913f200ba00ec015004a193429180090602007400985ef03961e74696904d0c2a18743128c76803b01bc00e804b1832011200ec02f09ea008c02284f5000e012c00e8149048e307c01b401d809607ec18084f5000e148c08e804501ee01bc31d864d0c8e002400185f3003a1cd49f28cd90f7210fc9218d931b2a3a7c424889b11da1024292831b1d423a4c2b983e8803b011402584f50002053429180031fa600c400e9205117a44a42724009802a01c4022802f00b200040a680090062004c01d804a801301c40178001029a00e40178001001217cc02c804501ee194400386470a460c040018b91037e09043d788a121fe262c7e982bd204233642a8806f0c22108c27a8b050cb608043dc806309c6031c2c288431cc60214469831b25290166004800300b600c468780150ada228400a802f0002016202dc02f002a12bc000801300b30534038804b007307ec40684e4801300bc0a48015000205340018045000e01c40d9806f0c7643e468b863d0bce4664810824700263f4c9e384f5110e006c063800901ee10e40a28e450072061441d884100da4d1c46888cd099205c202ac63d000601243b28c7e80a715cc018404f80fe00840a6403d80b200f47e98090809b1d8c32d4035847e00d406594a2808f17bc0184045800e03aa019cb8d00062b6a003c02f000e012c00994b90029001e003806f005e00cc0a48047008a13d400a823b181604ac09f8551003600c4141849f0dc212e2003c00700de011e02687f50299001e037802f1652001c10793f10065001e023828303a2086c0038014809b014c0174047932e2ca2003c63d233e001a022c02f002a43a4000863f02920534022804b008e01bc3b187f516ae2ca2025c14b1721011e0278282808b1be400940438c9a01e2014c14d0cb6010c5958d0700522ab2021c65b0fce2cb45578d090053157c0144041962e000c66b403f8f3a072c8c14037a2fa00c2011cfd30025007e3e084530ebe107410592b5055a101400a85bd003e4d82009c03f165200fc6928023002a0004009865b006e080401f8aab2216005400082368047005400080130cb600fc32880310be606fc44090ff057a2634308863f00c601cc682847b1eae0534218807104f21392009c0150c7a43fc00a803f0062408412180eb002601f45554013802a179c02092e9233200fc810824301d6154431e80370002010c55580131b0e360c71889c30046161c31d82010ca203b45a7822b044e04f44108823026620f427082151256189c0c28c930f7e0e7c10181ff18ee09a2011ce0d002a408412180eb1b06179c97480232331004e00a9021048618f42f385870002016c80d879923c20244009805d008a066c5428156808b1e6c3288203034607fc27386270452273438883170805010e0208015006e080401f80312042090c2f392e923320df407580011556178c021919906fa0004038820528ee06840ff404384f6056403886031a1d010601f80152042090c07591990aa218f401b863b0f7208040188aab0bc601f4682915103e620ec41f88450b6216bc2d98133118220d44a481d909e212ea01fc07f006500de03781bd006e00548ef879d0f5e00041fd403799de00040048cf48067014c0a64031814e340a015c71911b1001e2f3863d2042091c02783c7000d00a60c48028800f179c31e91992042001c0b3818c803f007c3304027835e43da012c6550131008e2b980ed005e00040a6807f1a1e340c07a8b91057a0df40a4809300e10086000802e8037343c0018b3e800f19740ae8660800b006c0028389000e05fc0754007800e39aa00dc389000a00840008003004a3a5400d811318f61e040268fb080370e2400280251d2a000c00d80950042008c15f822f00020adc00186bf0d7a0a447c18e6b018a29040cf8a3e804b000c00d8095004200141c48023057e17cc00087c10ca240d4050806900c2064c02a81ed10c2009420982b112b5) (ReplayFast.packedGroup 4 0x540178001029a01fc0038015005e0004691800b19b22ca44e18003189a349400681491b22345c2f28201233207fc002837d033601c4a3b820e800b001c00a802f0002348c0058cd91652270c0018c4d1a4a011400681491b22345c8cc855103fe25fc6878d050012031c00291e3005a4d1a006c02f000e2ca40018c4d08ba262c00a400b805e004c3e08007012a0a82003c015009e01140058c4d001e3414692804b001a01c40dc802f165207ec063891519b21f0422980112476087468780ed0e8e26442e5854f0c461074003875e8023002c626802f009600340388d251652003c68280c7122a004466c400f808a003c009c00b1899003e31f8d25005e0004691800d00e2012c0098cd902f24a6c1078019029217cc594800f0092139442588fb0f4e005a00cc63f22d6212c41a8027008e005e029865c802700bc692804b1652003c008c849107a054400f400f809607ec0068071037200bc91d821d0176343a006c04f005e01140068aab1652000c0458c4c801b013c017906f19b23494025800d1a1e307c023800f1a0a014c846400f8f72015a006c02f0002013c69192cf0862002e0018b288013048c22640078246039a002c4890061000e00a802f000e00040a680050402004c0018b91008a052421f810f09c9001e03780050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29940 : (runProg 6 (evenMask 217) (s29940,get4 s29940 0) p29940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h30 h56 h64 h78 h84 h92 h94 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29940 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3322,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u45 Z628 45),(R Z4754 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1477,(R Z5441 u126 126),Z1477,Z1477⟩,⟨(R u45 Z2301 45),Z6713,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z161,Z3557,Z161,Z161⟩,⟨Z979,(R (R Z4950 u84 84) u126 126),Z979,Z979⟩,⟨Z1755,(R Z5614 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R (R Z7044 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z328,Z3758,Z328,Z328⟩,⟨Z1148,(R Z5106 u78 78),Z1148,Z1148⟩,⟨Z1972,(R Z5755 u96 96),Z1972,Z1972⟩,⟨(R u49 Z2694 49),(R Z7328 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4236,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1251 u96 96) u120 120),Z5263,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R Z2101 u120 120),Z5984,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2995 u126 126),(R (R Z7657 u30 30) u94 94),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z748 u16 16),(R Z4824 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1518,(R (R (R Z5504 u56 56) u120 120) u126 126),Z1518,Z1518⟩,⟨(R u109 Z2325 109),Z6779,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3596,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1005,Z5009,Z1005,Z1005⟩,⟨(R u43 Z1793 43),(R (R Z5659 u56 56) u120 120),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2527 49),(R (R Z7139 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z352,Z3816,Z352,Z352⟩,⟨Z1164,(R (R Z5148 u78 78) u96 96),Z1164,Z1164⟩,⟨Z1995,(R (R Z5781 u96 96) u126 126),Z1995,Z1995⟩,⟨(R Z2756 u56 56),(R Z7386 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z505,(R Z4430 u96 96),Z505,Z505⟩,⟨Z1304,(R (R Z5299 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2205,Z6174,Z2205,Z2205⟩,⟨Z3047,(R (R Z7779 u30 30) u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z810,(R (R Z4866 u96 96) u126 126),Z810,Z810⟩,⟨Z1588,Z5539,Z1588,Z1588⟩,⟨(R u109 Z2360 109),(R (R Z6853 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z257,Z3654,Z257,Z257⟩,⟨Z1089,(R (R Z5047 u56 56) u120 120),Z1089,Z1089⟩,⟨Z1866,Z5693,Z1866,Z1866⟩,⟨Z2574,(R (R Z7193 u30 30) u94 94),Z2574,Z2574⟩⟩,⟨⟨Z380,Z3873,Z380,Z380⟩,⟨Z1186,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1186,Z1186⟩,⟨Z2035,(R (R Z5824 u56 56) u120 120),Z2035,Z2035⟩,⟨Z2828,(R (R Z7456 u30 30) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u107 Z547 107),(R Z4572 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1347 92),(R Z5358 u84 84),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2232 107),Z6304,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3500,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z904,(R Z4910 u78 78),Z904,Z904⟩,⟨(R Z1620 u96 96),Z5580,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R Z2484 u128 128),Z6942,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z292,Z3708,Z292,Z292⟩,⟨Z1122,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1122,Z1122⟩,⟨Z1890,(R Z5723 u126 126),Z1890,Z1890⟩,⟨Z2648,(R (R (R Z7298 u16 16) u30 30) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z396,(R (R Z4108 u56 56) u120 120),Z396,Z396⟩,⟨Z1203,(R (R Z5231 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2064,(R Z5855 u126 126),Z2064,Z2064⟩,⟨Z2946,(R (R Z7537 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z596,(R Z4704 u126 126),Z596,Z596⟩,⟨(R u92 Z1393 92),(R (R Z5401 u84 84) u126 126),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2250 43),(R (R Z6569 u30 30) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3326,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 Z660 109),Z4773,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1490 u30 30),Z5458,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2310 45),(R Z6732 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z176,Z3563,Z176,Z176⟩,⟨(R Z984 u84 84),(R (R Z4962 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1771,(R (R Z5634 u56 56) u120 120),Z1771,Z1771⟩,⟨(R u113 Z2514 113),(R Z7060 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z333,Z3762,Z333,Z333⟩,⟨Z1152,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1152,Z1152⟩,⟨Z1981,(R Z5767 u96 96),Z1981,Z1981⟩,⟨(R u113 Z2713 113),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,(R (R Z4240 u56 56) u120 120),Z472,Z472⟩,⟨Z1255,Z5267,Z1255,Z1255⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5996 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3009 43),(R (R Z7701 u30 30) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z753,Z4838,Z753,Z753⟩,⟨Z1575,(R (R Z5517 u56 56) u120 120),Z1575,Z1575⟩,⟨Z2329,Z6794,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z226 65),Z3616,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1063,(R Z5015 u96 96),Z1063,Z1063⟩,⟨(R u107 Z1827 107),(R Z5663 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),(R (R Z7143 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z357,Z3825,Z357,Z357⟩,⟨Z1168,(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),Z1168,Z1168⟩,⟨Z2006,(R (R Z5786 u96 96) u126 126),Z2006,Z2006⟩,⟨Z2779,(R (R Z7402 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R Z510 u78 78),(R Z4474 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1315,Z5304,Z1315,Z1315⟩,⟨(R u43 Z2213 43),(R Z6242 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u92 Z3082 92),(R (R Z7787 u30 30) u94 94),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4887 u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1592,(R Z5544 u96 96),Z1592,Z1592⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6892 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z263,Z3672,Z263,Z263⟩,⟨Z1094,(R (R (R Z5052 u56 56) u120 120) u126 126),Z1094,Z1094⟩,⟨Z1875,Z5699,Z1875,Z1875⟩,⟨(R u49 Z2588 49),(R (R Z7229 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z384,Z3879,Z384,Z384⟩,⟨Z1190,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1190,Z1190⟩,⟨Z2044,(R (R (R Z5833 u56 56) u120 120) u126 126),Z2044,Z2044⟩,⟨(R Z2834 u120 120),Z7489,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4586 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1358 u94 94),(R (R (R Z5369 u56 56) u84 84) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2236 107),Z6332,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3163⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,Z4923,Z926,Z926⟩,⟨Z1624,(R Z5584 u126 126),Z1624,Z1624⟩,⟨(R u49 Z2491 49),Z6967,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3715,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1128,(R (R Z5079 u78 78) u84 84),Z1128,Z1128⟩,⟨(R u109 Z1925 109),Z5738,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2654 u56 56),(R Z7303 u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z400,(R Z4158 u78 78),Z400,Z400⟩,⟨Z1209,Z5242,Z1209,Z1209⟩,⟨Z2077,(R Z5860 u126 126),Z2077,Z2077⟩,⟨Z2965,(R (R Z7597 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u92 Z603 92),(R (R (R Z4716 u56 56) u120 120) u126 126),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1404,(R (R Z5410 u84 84) u126 126),Z1404,Z1404⟩,⟨(R u107 Z2270 107),(R (R Z6580 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4788 u84 84),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1507,(R (R Z5477 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u109 Z2314 109),(R (R Z6755 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z189,Z3570,Z189,Z189⟩,⟨Z990,Z4986,Z990,Z990⟩,⟨Z1775,(R Z5645 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2518 113),Z7083,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z340,Z3773,Z340,Z340⟩,⟨Z1156,(R Z5133 u78 78),Z1156,Z1156⟩,⟨Z1986,(R Z5771 u96 96),Z1986,Z1986⟩,⟨(R u113 Z2720 113),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z483,(R Z4259 u84 84),Z483,Z483⟩,⟨Z1279,(R (R (R Z5273 u56 56) u96 96) u120 120),Z1279,Z1279⟩,⟨Z2175,Z6124,Z2175,Z2175⟩,⟨(R u107 Z3028 107),(R (R Z7770 u30 30) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z764,Z4848,Z764,Z764⟩,⟨Z1579,(R (R Z5528 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u45 Z2334 45),(R (R Z6820 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3632,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1068,(R (R Z5025 u56 56) u120 120),Z1068,Z1068⟩,⟨Z1849,(R Z5667 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z7175 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z365,Z3847,Z365,Z365⟩,⟨Z1178,(R Z5159 u78 78),Z1178,Z1178⟩,⟨Z2020,(R (R Z5803 u56 56) u120 120),Z2020,Z2020⟩,⟨(R (R Z2784 u120 120) u126 126),Z7419,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4500 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1328 u28 28) u30 30),(R (R Z5309 u56 56) u120 120),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u43 Z2221 43),(R (R (R Z6259 u16 16) u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u92 Z3098 92),(R (R Z7792 u30 30) u94 94),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4896 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1612,(R (R Z5549 u96 96) u126 126),Z1612,Z1612⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6918 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z270,Z3680,Z270,Z270⟩,⟨Z1099,(R (R Z5057 u78 78) u84 84),Z1099,Z1099⟩,⟨Z1880,(R (R Z5704 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2605 113),(R (R Z7258 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z388,(R (R Z4034 u56 56) u120 120),Z388,Z388⟩,⟨Z1194,(R (R Z5198 u84 84) u96 96),Z1194,Z1194⟩,⟨Z2049,(R Z5837 u126 126),Z2049,Z2049⟩,⟨(R Z2838 u120 120),Z7507,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z565,(R (R Z4658 u56 56) u120 120),Z565,Z565⟩,⟨(R Z1382 u28 28),(R (R Z5376 u84 84) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2241 107),Z6372,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u64 Z3216 64)⟩⟩,⟨⟨⟨Z148,Z3524,Z148,Z148⟩,⟨(R Z932 u84 84),Z4932,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5598 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2499 49),(R (R Z7001 u30 30) u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z307,Z3724,Z307,Z307⟩,⟨Z1137,(R (R (R (R Z5084 u56 56) u78 78) u84 84) u120 120),Z1137,Z1137⟩,⟨Z1949,Z5744,Z1949,Z1949⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z7313 u16 16),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z405,(R (R (R Z4176 u56 56) u78 78) u120 120),Z405,Z405⟩,⟨Z1218,Z5247,Z1218,Z1218⟩,⟨Z2084,(R Z5868 u126 126),Z2084,Z2084⟩,⟨Z2975,(R (R Z7601 u30 30) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z609,(R Z4730 u126 126),Z609,Z609⟩,⟨(R u92 Z1449 92),(R (R (R Z5414 u56 56) u84 84) u120 120),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u107 Z2274 107),(R (R Z6588 u30 30) u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3378,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4809 u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1514 u94 94),(R (R Z5495 u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2320 109),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3589,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z996,(R (R Z4998 u56 56) u120 120),Z996,Z996⟩,⟨Z1781,(R Z5652 u126 126),Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R (R Z7109 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z348,Z3800,Z348,Z348⟩,⟨Z1160,(R Z5142 u78 78),Z1160,Z1160⟩,⟨Z1991,(R Z5776 u96 96),Z1991,Z1991⟩,⟨Z2734,(R Z7375 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z495,Z4379,Z495,Z495⟩,⟨Z1292,(R (R Z5281 u56 56) u120 120),Z1292,Z1292⟩,⟨Z2180,Z6140,Z2180,Z2180⟩,⟨(R u107 Z3037 107),(R (R Z7774 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3439,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z774,(R Z4860 u96 96),Z774,Z774⟩,⟨Z1583,Z5534,Z1583,Z1583⟩,⟨(R u45 Z2338 45),(R (R Z6849 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z247,Z3639,Z247,Z247⟩,⟨Z1077,(R Z5040 u126 126),Z1077,Z1077⟩,⟨Z1858,(R (R Z5683 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R Z7182 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3860,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1182,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1182,Z1182⟩,⟨Z2028,(R (R (R Z5812 u56 56) u120 120) u126 126),Z2028,Z2028⟩,⟨(R Z2809 u56 56),(R (R Z7435 u30 30) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4554 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1336 92),(R (R Z5330 u84 84) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2226 107),(R Z6278 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4901 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1616,(R Z5575 u126 126),Z1616,Z1616⟩,⟨Z2476,(R Z6928 u16 16),Z2476,Z2476⟩⟩,⟨⟨Z283,Z3686,Z283,Z283⟩,⟨Z1107,(R Z5065 u78 78),Z1107,Z1107⟩,⟨Z1884,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1884,Z1884⟩,⟨(R u113 Z2616 113),(R (R Z7262 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z392,Z4078,Z392,Z392⟩,⟨Z1198,(R Z5220 u126 126),Z1198,Z1198⟩,⟨Z2054,(R (R (R Z5848 u56 56) u120 120) u126 126),Z2054,Z2054⟩,⟨(R u113 Z2928 113),(R (R Z7533 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4688 u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1388 92),(R (R (R Z5380 u84 84) u96 96) u126 126),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2245 43),Z6464,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3252⟩⟩,⟨⟨⟨Z154,Z3546,Z154,Z154⟩,⟨Z941,(R (R Z4942 u84 84) u96 96),Z941,Z941⟩,⟨Z1731,(R Z5610 u96 96),Z1731,Z1731⟩,⟨(R u113 Z2506 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z318,Z3738,Z318,Z318⟩,⟨Z1144,(R Z5091 u78 78),Z1144,Z1144⟩,⟨Z1962,(R (R Z5749 u56 56) u120 120),Z1962,Z1962⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z7318 u16 16),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4210,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1227 u56 56),(R Z5256 u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2093,(R Z5872 u126 126),Z2093,Z2093⟩,⟨Z2988,(R (R Z7653 u30 30) u94 94),Z2988,Z2988⟩⟩,⟨⟨Z618,(R (R Z4747 u56 56) u120 120),Z618,Z618⟩,⟨(R (R u92 Z1462 92) u96 96),Z5434,(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u107 Z2278 107),Z6606,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3323,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 Z634 45),(R (R Z4758 u78 78) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1487 u30 30),(R (R Z5450 u56 56) u120 120),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2306 45),(R Z6715 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z162,Z3559,Z162,Z162⟩,⟨Z980,Z4952,Z980,Z980⟩,⟨Z1756,(R (R Z5615 u96 96) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R Z7053 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z329,Z3759,Z329,Z329⟩,⟨Z1149,(R Z5107 u78 78),Z1149,Z1149⟩,⟨Z1973,(R (R (R Z5757 u56 56) u96 96) u120 120),Z1973,Z1973⟩,⟨(R u49 Z2700 49),(R Z7330 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z455,(R (R Z4237 u56 56) u120 120),Z455,Z455⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R Z5264 u56 56) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨Z2102,(R (R Z5993 u30 30) u94 94),Z2102,Z2102⟩,⟨(R Z2997 u126 126),(R (R Z7658 u30 30) u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3393,Z35,Z35⟩,⟨(R Z749 u16 16),(R (R Z4834 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,(R (R Z5505 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u109 Z2326 109),Z6781,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3613,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1008,(R Z5010 u126 126),Z1008,Z1008⟩,⟨(R u107 Z1815 107),Z5660,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R (R Z7140 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,Z3817,Z353,Z353⟩,⟨Z1165,(R (R Z5149 u78 78) u96 96),Z1165,Z1165⟩,⟨Z1996,(R (R (R Z5783 u56 56) u96 96) u120 120),Z1996,Z1996⟩,⟨(R Z2757 u56 56),(R Z7392 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4448,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1305,Z5300,Z1305,Z1305⟩,⟨Z2206,(R (R Z6198 u30 30) u94 94),Z2206,Z2206⟩,⟨Z3052,(R (R Z7780 u30 30) u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z812,(R (R Z4872 u56 56) u120 120),Z812,Z812⟩,⟨Z1589,(R Z5540 u126 126),Z1589,Z1589⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z6854 u30 30) u94 94),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z258,Z3656,Z258,Z258⟩,⟨Z1090,Z5048,Z1090,Z1090⟩,⟨Z1869,(R (R Z5694 u56 56) u120 120),Z1869,Z1869⟩,⟨Z2575,(R (R Z7206 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z381,Z3874,Z381,Z381⟩,⟨Z1187,(R Z5180 u78 78),Z1187,Z1187⟩,⟨Z2038,(R (R Z5828 u56 56) u120 120),Z2038,Z2038⟩,⟨Z2830,(R (R Z7457 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4574 u56 56) u96 96) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1348 92),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2233 107),(R (R Z6314 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z906,(R (R Z4911 u78 78) u96 96),Z906,Z906⟩,⟨(R Z1621 u96 96),(R (R Z5581 u56 56) u120 120),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R Z2485 u128 128),(R (R Z6950 u30 30) u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R Z294 u78 78),Z3710,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1124,(R Z5070 u78 78),Z1124,Z1124⟩,⟨(R u45 Z1892 45),(R (R Z5728 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2649 u56 56),(R Z7299 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z397,(R Z4122 u78 78),Z397,Z397⟩,⟨Z1204,(R Z5233 u126 126),Z1204,Z1204⟩,⟨Z2067,(R (R Z5857 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2958,(R (R Z7569 u30 30) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z4710 u56 56) u120 120),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1394 92),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2251 43),(R (R Z6570 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 Z663 109),(R Z4774 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1503,(R (R Z5460 u56 56) u120 120),Z1503,Z1503⟩,⟨(R u45 Z2311 45),Z6736,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z178,Z3564,Z178,Z178⟩,⟨(R Z985 u84 84),Z4968,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1772,(R (R Z5639 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R Z7064 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z334,Z3763,Z334,Z334⟩,⟨Z1153,(R (R Z5113 u78 78) u126 126),Z1153,Z1153⟩,⟨Z1982,(R Z5768 u96 96),Z1982,Z1982⟩,⟨(R u113 Z2714 113),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z475,(R Z4246 u126 126),Z475,Z475⟩,⟨Z1267,(R Z5268 u96 96),Z1267,Z1267⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6012,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3015 43),(R (R Z7702 u30 30) u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z755,(R Z4839 u96 96),Z755,Z755⟩,⟨Z1576,(R Z5519 u126 126),Z1576,Z1576⟩,⟨(R u45 Z2330 45),(R (R Z6797 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3617,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1064,(R (R (R Z5017 u56 56) u96 96) u120 120),Z1064,Z1064⟩,⟨(R u107 Z1828 107),(R Z5664 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z7149,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z359,Z3830,Z359,Z359⟩,⟨Z1173,(R (R (R Z5155 u78 78) u96 96) u126 126),Z1173,Z1173⟩,⟨Z2012,(R Z5787 u96 96),Z2012,Z2012⟩,⟨(R (R Z2781 u120 120) u126 126),Z7406,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4497 u56 56) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1316,(R Z5305 u126 126),Z1316,Z1316⟩,⟨(R u43 Z2214 43),(R Z6244 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u92 Z3087 92),(R (R Z7788 u30 30) u94 94),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R (R Z4890 u56 56) u120 120),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1609,(R Z5546 u96 96),Z1609,Z1609⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6895,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z265,Z3674,Z265,Z265⟩,⟨Z1095,(R (R Z5053 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1876,(R Z5700 u126 126),Z1876,Z1876⟩,⟨(R u113 Z2602 113),Z7231,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z385,Z3880,Z385,Z385⟩,⟨Z1191,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z1191,Z1191⟩,⟨Z2046,(R (R Z5834 u56 56) u120 120),Z2046,Z2046⟩,⟨(R Z2835 u120 120),(R (R Z7492 u30 30) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4606 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1360,(R Z5370 u84 84),Z1360,Z1360⟩,⟨(R u107 Z2238 107),Z6356,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨Z139,Z3517,Z139,Z139⟩,⟨Z927,Z4926,Z927,Z927⟩,⟨(R u64 Z1634 64),(R Z5586 u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2492 49),(R (R Z6973 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3716,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1131,(R (R Z5081 u78 78) u84 84),Z1131,Z1131⟩,⟨(R u109 Z1931 109),(R (R Z5739 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,(R Z7305 u16 16),Z2662,Z2662⟩⟩,⟨⟨Z401,(R Z4166 u78 78),Z401,Z401⟩,⟨Z1212,(R (R Z5243 u56 56) u120 120),Z1212,Z1212⟩,⟨Z2079,(R (R Z5863 u56 56) u120 120),Z2079,Z2079⟩,⟨Z2968,(R (R Z7598 u30 30) u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4717 u56 56) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1412,(R Z5411 u84 84),Z1412,Z1412⟩,⟨(R u107 Z2271 107),(R (R Z6582 u30 30) u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3345,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z693 u16 16),(R (R (R Z4795 u56 56) u84 84) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1509,Z5482,Z1509,Z1509⟩,⟨(R u109 Z2315 109),(R Z6764 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3572,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z992,(R (R Z4987 u56 56) u120 120),Z992,Z992⟩,⟨Z1778,(R (R Z5647 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u113 Z2519 113),(R (R Z7086 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z343,Z3774,Z343,Z343⟩,⟨Z1157,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1157,Z1157⟩,⟨Z1988,(R Z5773 u96 96),Z1988,Z1988⟩,⟨(R u113 Z2725 113),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z484,(R Z4272 u84 84),Z484,Z484⟩,⟨Z1281,(R Z5274 u96 96),Z1281,Z1281⟩,⟨Z2176,(R (R Z6133 u30 30) u94 94),Z2176,Z2176⟩,⟨(R u107 Z3031 107),(R (R Z7771 u30 30) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z767,(R (R Z4855 u56 56) u120 120),Z767,Z767⟩,⟨Z1580,Z5529,Z1580,Z1580⟩,⟨(R u45 Z2335 45),Z6824,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3633,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1070,(R (R Z5032 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1850,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z366,Z3848,Z366,Z366⟩,⟨Z1179,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1179,Z1179⟩,⟨Z2021,(R (R Z5807 u56 56) u120 120),Z2021,Z2021⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7425 u30 30) u94 94),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4514 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1330 u28 28) u30 30),(R Z5310 u126 126),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2223 43),(R Z6262 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4898 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1613,(R Z5550 u96 96),Z1613,Z1613⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z272,Z3682,Z272,Z272⟩,⟨Z1101,(R Z5059 u78 78),Z1101,Z1101⟩,⟨Z1881,(R Z5705 u126 126),Z1881,Z1881⟩,⟨(R u113 Z2612 113),(R (R Z7259 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z389,Z4054,Z389,Z389⟩,⟨Z1195,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1195,Z1195⟩,⟨Z2050,(R (R Z5839 u56 56) u120 120),Z2050,Z2050⟩,⟨Z2839,(R (R Z7513 u30 30) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4660 u56 56) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1383 u28 28),(R (R Z5377 u84 84) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2242,(R (R Z6414 u30 30) u94 94),Z2242,Z2242⟩,(R u64 Z3220 64)⟩⟩,⟨⟨⟨Z150,Z3525,Z150,Z150⟩,⟨(R Z933 u84 84),(R (R Z4933 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5603,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2500 49),(R (R Z7002 u30 30) u94 94),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z308,Z3733,Z308,Z308⟩,⟨Z1140,(R (R (R Z5086 u78 78) u84 84) u126 126),Z1140,Z1140⟩,⟨Z1955,(R Z5745 u126 126),Z1955,Z1955⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7315 u16 16),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z406,(R (R Z4182 u78 78) u126 126),Z406,Z406⟩,⟨(R Z1223 u56 56),(R Z5248 u96 96),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2086,(R (R (R Z5869 u56 56) u120 120) u126 126),Z2086,Z2086⟩,⟨Z2976,(R (R Z7602 u30 30) u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u92 Z610 92),(R Z4732 u126 126),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1455 92),(R (R Z5415 u84 84) u126 126),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u107 Z2275 107),(R (R Z6590 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3380,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z724,(R Z4816 u96 96),Z724,Z724⟩,⟨(R Z1515 u94 94),(R Z5497 u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2322 109),(R Z6774 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z194,Z3591,Z194,Z194⟩,⟨Z999,Z5006,Z999,Z999⟩,⟨Z1782,(R Z5653 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z7112,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z349,Z3810,Z349,Z349⟩,⟨Z1161,(R Z5143 u78 78),Z1161,Z1161⟩,⟨Z1992,(R (R Z5777 u96 96) u126 126),Z1992,Z1992⟩,⟨Z2742,(R Z7379 u16 16),Z2742,Z2742⟩⟩,⟨⟨Z499,(R Z4382 u96 96),Z499,Z499⟩,⟨Z1293,(R Z5283 u126 126),Z1293,Z1293⟩,⟨Z2202,Z6160,Z2202,Z2202⟩,⟨(R u107 Z3042 107),(R (R Z7776 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z775,(R Z4861 u96 96),Z775,Z775⟩,⟨Z1584,Z5536,Z1584,Z1584⟩,⟨(R u45 Z2339 45),(R (R Z6850 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z249,Z3641,Z249,Z249⟩,⟨Z1078,(R (R Z5043 u56 56) u120 120),Z1078,Z1078⟩,⟨Z1859,(R Z5685 u126 126),Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R Z7184 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3861,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1183,(R (R Z5170 u78 78) u126 126),Z1183,Z1183⟩,⟨Z2029,(R (R Z5813 u56 56) u120 120),Z2029,Z2029⟩,⟨(R Z2811 u56 56),(R (R Z7453 u30 30) u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4558 u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1337 92),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2228 107),(R Z6280 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4903 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1617,(R (R Z5577 u56 56) u120 120),Z1617,Z1617⟩,⟨Z2479,Z6933,Z2479,Z2479⟩⟩,⟨⟨Z285,Z3688,Z285,Z285⟩,⟨Z1108,(R Z5066 u78 78),Z1108,Z1108⟩,⟨Z1885,(R Z5716 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2617 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z393,Z4080,Z393,Z393⟩,⟨Z1199,Z5223,Z1199,Z1199⟩,⟨Z2056,(R (R Z5849 u56 56) u120 120),Z2056,Z2056⟩,⟨(R u113 Z2934 113),(R (R Z7534 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4692,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1389 92),(R (R Z5381 u84 84) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2246 43),Z6476,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3255⟩⟩,⟨⟨⟨Z158,Z3551,Z158,Z158⟩,⟨Z953,(R Z4946 u84 84),Z953,Z953⟩,⟨Z1742,(R Z5611 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2507 113),(R (R Z7006 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z320,Z3739,Z320,Z320⟩,⟨(R Z1145 u94 94),(R Z5096 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1964,(R Z5750 u126 126),Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4212,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1230,Z5257,Z1230,Z1230⟩,⟨(R Z2098 u120 120),Z5954,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2992,(R (R Z7654 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u45 Z622 45),(R Z4749 u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u96 96),Z5435,(R (R u92 (R Z1464 u84 84) 92) u96 96),(R (R u92 (R Z1464 u84 84) 92) u96 96)⟩,⟨(R u45 Z2298 45),Z6610,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3324,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 Z657 109),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1488 u30 30),(R Z5452 u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2308 45),Z6719,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z164,Z3560,Z164,Z164⟩,⟨Z981,Z4953,Z981,Z981⟩,⟨Z1768,(R (R Z5621 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u113 Z2512 113),(R Z7056 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z331,Z3760,Z331,Z331⟩,⟨Z1150,(R Z5109 u78 78),Z1150,Z1150⟩,⟨Z1975,(R (R (R Z5764 u56 56) u96 96) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,(R (R Z4238 u56 56) u120 120),Z459,Z459⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z5265,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5994 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2998 u126 126),(R (R Z7697 u30 30) u94 94),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3394,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z750,Z4835,Z750,Z750⟩,⟨Z1573,Z5510,Z1573,Z1573⟩,⟨(R u109 Z2327 109),(R (R Z6784 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,(R Z5012 u96 96),Z1042,Z1042⟩,⟨(R u107 Z1818 107),(R Z5661 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),(R (R Z7141 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,Z3818,Z354,Z354⟩,⟨Z1166,(R (R Z5150 u78 78) u96 96),Z1166,Z1166⟩,⟨Z1999,(R (R (R (R Z5784 u56 56) u96 96) u120 120) u126 126),Z1999,Z1999⟩,⟨(R Z2760 u56 56),(R Z7393 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4456 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1306,(R Z5301 u126 126),Z1306,Z1306⟩,⟨(R u43 Z2210 43),(R Z6234 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u64 Z3063 64),(R (R Z7782 u30 30) u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z821,(R (R Z4879 u56 56) u120 120),Z821,Z821⟩,⟨Z1590,Z5541,Z1590,Z1590⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6885 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z261,Z3660,Z261,Z261⟩,⟨Z1091,(R Z5049 u126 126),Z1091,Z1091⟩,⟨Z1870,(R Z5696 u126 126),Z1870,Z1870⟩,⟨(R u49 Z2576 49),Z7208,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z382,Z3875,Z382,Z382⟩,⟨Z1188,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1188,Z1188⟩,⟨Z2041,(R Z5830 u126 126),Z2041,Z2041⟩,⟨Z2831,(R (R Z7458 u30 30) u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4576 u56 56) u96 96) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1349 92),(R (R Z5361 u84 84) u126 126),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2234 107),(R (R Z6316 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z907,(R Z4916 u78 78),Z907,Z907⟩,⟨(R Z1622 u96 96),(R (R (R Z5582 u56 56) u120 120) u126 126),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R Z2486 u128 128),Z6959,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z295 u78 78),Z3712,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1125,(R (R Z5071 u78 78) u126 126),Z1125,Z1125⟩,⟨(R u109 Z1918 109),(R Z5730 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2650 u56 56),(R Z7300 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z398,(R Z4124 u78 78),Z398,Z398⟩,⟨Z1206,Z5236,Z1206,Z1206⟩,⟨(R Z2072 u56 56),(R (R (R Z5858 u56 56) u120 120) u126 126),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2959,Z7574,Z2959,Z2959⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4712 u56 56) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1395 92),(R (R Z5406 u84 84) u126 126),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2252 43),(R (R Z6574 u30 30) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 Z664 109),(R (R Z4780 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1504,Z5463,Z1504,Z1504⟩,⟨(R u45 Z2312 45),(R (R Z6739 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z185,Z3566,Z185,Z185⟩,⟨(R Z986 u84 84),(R (R Z4975 u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1773,(R (R Z5643 u56 56) u120 120),Z1773,Z1773⟩,⟨(R u113 Z2516 113),(R Z7066 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z335,Z3764,Z335,Z335⟩,⟨Z1154,(R Z5114 u78 78),Z1154,Z1154⟩,⟨Z1983,(R Z5769 u96 96),Z1983,Z1983⟩,⟨(R u113 Z2718 113),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z478,(R Z4248 u126 126),Z478,Z478⟩,⟨Z1275,(R Z5270 u96 96),Z1275,Z1275⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6038 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3018 43),(R (R Z7703 u30 30) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z756,(R (R Z4845 u56 56) u120 120),Z756,Z756⟩,⟨Z1577,Z5521,Z1577,Z1577⟩,⟨(R u45 Z2331 45),Z6801,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3618,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1065,(R (R Z5019 u96 96) u126 126),Z1065,Z1065⟩,⟨Z1833,(R Z5665 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R Z7173 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z360,Z3842,Z360,Z360⟩,⟨Z1175,(R (R Z5156 u78 78) u96 96),Z1175,Z1175⟩,⟨Z2017,(R (R Z5792 u56 56) u120 120),Z2017,Z2017⟩,⟨(R (R Z2782 u120 120) u126 126),Z7411,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z512,(R (R Z4498 u56 56) u120 120),Z512,Z512⟩,⟨Z1317,(R (R Z5307 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u43 Z2216 43),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u92 Z3093 92),(R (R Z7789 u30 30) u94 94),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨Z87,Z3464,Z87,Z87⟩,⟨(R (R Z829 u78 78) u96 96),Z4891,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1610,(R (R (R Z5547 u56 56) u96 96) u120 120),Z1610,Z1610⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6908 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z267,Z3675,Z267,Z267⟩,⟨Z1096,(R Z5054 u126 126),Z1096,Z1096⟩,⟨Z1877,(R (R Z5702 u56 56) u120 120),Z1877,Z1877⟩,⟨(R u113 Z2603 113),(R (R Z7239 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨Z1192,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1192,Z1192⟩,⟨Z2047,(R Z5835 u126 126),Z2047,Z2047⟩,⟨(R Z2836 u120 120),(R (R Z7503 u30 30) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4634 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1371,(R (R Z5371 u84 84) u126 126),Z1371,Z1371⟩,⟨(R u107 Z2239 107),(R (R Z6366 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨Z141,Z3521,Z141,Z141⟩,⟨(R Z930 u84 84),(R Z4927 u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5594 u56 56) u120 120),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2495 49),Z6976,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z300,Z3719,Z300,Z300⟩,⟨Z1133,(R (R Z5082 u78 78) u84 84),Z1133,Z1133⟩,⟨Z1939,Z5740,Z1939,Z1939⟩,⟨Z2668,(R Z7308 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z402,(R Z4168 u78 78),Z402,Z402⟩,⟨Z1213,Z5244,Z1213,Z1213⟩,⟨Z2080,(R (R (R Z5864 u56 56) u120 120) u126 126),Z2080,Z2080⟩,⟨Z2970,(R (R Z7599 u30 30) u94 94),Z2970,Z2970⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4719 u56 56) u120 120),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1442 92),(R (R (R Z5412 u56 56) u84 84) u120 120),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2272 107),(R (R Z6584 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4796 u84 84),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1510,(R (R Z5484 u56 56) u120 120),Z1510,Z1510⟩,⟨(R u109 Z2316 109),(R Z6765 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3574,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z993,Z4996,Z993,Z993⟩,⟨Z1779,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2521 113),Z7087,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z346,Z3794,Z346,Z346⟩,⟨Z1158,(R (R Z5136 u78 78) u126 126),Z1158,Z1158⟩,⟨Z1989,(R Z5774 u96 96),Z1989,Z1989⟩,⟨(R u113 Z2726 113),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z488,(R Z4294 u84 84),Z488,Z488⟩,⟨Z1286,(R (R Z5275 u96 96) u126 126),Z1286,Z1286⟩,⟨Z2177,(R (R Z6134 u30 30) u94 94),Z2177,Z2177⟩,⟨(R u107 Z3033 107),(R (R Z7772 u30 30) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z772,(R Z4857 u126 126),Z772,Z772⟩,⟨Z1581,(R Z5530 u126 126),Z1581,Z1581⟩,⟨(R u45 Z2336 45),(R (R Z6830 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3635,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1071,(R Z5034 u126 126),Z1071,Z1071⟩,⟨Z1853,(R Z5671 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R Z7180 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z369,Z3849,Z369,Z369⟩,⟨Z1180,(R Z5164 u78 78),Z1180,Z1180⟩,⟨Z2022,(R Z5809 u126 126),Z2022,Z2022⟩,⟨Z2787,Z7429,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4538 u56 56) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5312 u126 126),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u43 Z2224 43),(R Z6264 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4899 u56 56) u120 120) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1614,(R Z5570 u126 126),Z1614,Z1614⟩,⟨Z2435,(R Z6920 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z276,Z3683,Z276,Z276⟩,⟨Z1102,(R Z5062 u78 78),Z1102,Z1102⟩,⟨Z1882,(R Z5707 u126 126),Z1882,Z1882⟩,⟨(R u113 Z2613 113),(R (R Z7260 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z390,Z4056,Z390,Z390⟩,⟨Z1196,(R (R Z5206 u84 84) u126 126),Z1196,Z1196⟩,⟨Z2051,(R (R Z5843 u56 56) u120 120),Z2051,Z2051⟩,⟨(R u49 Z2902 49),(R (R Z7531 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4678 u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1385 u28 28),(R (R (R (R Z5378 u56 56) u84 84) u96 96) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2243 43),(R (R Z6458 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3237⟩⟩,⟨⟨⟨Z151,Z3540,Z151,Z151⟩,⟨Z934,Z4934,Z934,Z934⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5604 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2502 49),(R (R Z7003 u30 30) u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z309,Z3735,Z309,Z309⟩,⟨(R Z1142 u94 94),(R Z5088 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1956,(R (R Z5747 u56 56) u120 120),Z1956,Z1956⟩,⟨(R Z2678 u84 84),(R Z7316 u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4184 u78 78) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1224 u56 56),(R (R Z5254 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2088,(R (R Z5870 u56 56) u120 120),Z2088,Z2088⟩,⟨Z2986,(R (R Z7634 u30 30) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u92 Z611 92),(R Z4733 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R Z5417 u84 84) u126 126),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u107 Z2276 107),(R (R Z6594 u30 30) u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z746 u16 16),(R (R Z4822 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1516 u94 94),(R (R Z5499 u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2323 109),(R Z6775 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3593,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1001,Z5007,Z1001,Z1001⟩,⟨Z1784,Z5655,Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R (R Z7119 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z350,Z3811,Z350,Z350⟩,⟨Z1162,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1162,Z1162⟩,⟨Z1993,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1993,Z1993⟩,⟨Z2751,(R Z7380 u16 16),Z2751,Z2751⟩⟩,⟨⟨Z500,Z4399,Z500,Z500⟩,⟨Z1301,(R (R Z5288 u56 56) u120 120),Z1301,Z1301⟩,⟨Z2203,(R Z6170 u16 16),Z2203,Z2203⟩,⟨(R u107 Z3044 107),(R (R Z7777 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z776,(R (R (R Z4864 u56 56) u96 96) u120 120),Z776,Z776⟩,⟨Z1585,Z5537,Z1585,Z1585⟩,⟨(R u109 Z2356 109),(R (R Z6851 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z255,Z3652,Z255,Z255⟩,⟨Z1082,Z5044,Z1082,Z1082⟩,⟨Z1862,(R (R Z5689 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2557 113),(R Z7185 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3866,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1184,(R Z5172 u78 78),Z1184,Z1184⟩,⟨Z2032,(R Z5814 u126 126),Z2032,Z2032⟩,⟨(R Z2812 u56 56),(R (R Z7454 u30 30) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4568 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1341,(R (R Z5338 u84 84) u126 126),Z1341,Z1341⟩,⟨(R u107 Z2229 107),(R Z6286 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4904 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1618,Z5578,Z1618,Z1618⟩,⟨(R Z2482 u128 128),Z6934,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z286,Z3691,Z286,Z286⟩,⟨Z1111,(R Z5067 u78 78),Z1111,Z1111⟩,⟨Z1887,Z5720,Z1887,Z1887⟩,⟨Z2626,(R Z7293 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z394,(R Z4082 u96 96),Z394,Z394⟩,⟨Z1200,Z5224,Z1200,Z1200⟩,⟨Z2058,(R (R Z5853 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u113 Z2937 113),(R (R Z7535 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z593,(R (R Z4694 u56 56) u120 120),Z593,Z593⟩,⟨(R u92 Z1391 92),(R (R (R Z5393 u56 56) u84 84) u120 120),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2247 43),Z6484,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z159,Z3553,Z159,Z159⟩,⟨Z958,(R Z4947 u84 84),Z958,Z958⟩,⟨Z1744,(R Z5612 u96 96),Z1744,Z1744⟩,⟨(R u113 Z2508 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z321,Z3741,Z321,Z321⟩,⟨(R Z1146 u94 94),(R (R (R Z5098 u56 56) u78 78) u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1965,(R Z5752 u126 126),Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R Z7325 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4214 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1248 u84 84) u96 96),(R Z5258 u96 96),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R Z2099 u120 120),Z5972,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2993 u126 126),(R (R Z7655 u30 30) u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4751 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u96 96),Z5437,(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R u92 (R Z1465 u84 84) 92) u96 96)⟩,⟨(R u45 Z2299 45),Z6620,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3325,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 Z659 109),(R Z4767 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1489 u30 30),Z5455,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2309 45),(R (R Z6722 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z172,Z3561,Z172,Z172⟩,⟨(R Z983 u84 84),Z4955,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1769,(R (R Z5628 u56 56) u120 120),Z1769,Z1769⟩,⟨(R u113 Z2513 113),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z332,Z3761,Z332,Z332⟩,⟨Z1151,(R Z5110 u78 78),Z1151,Z1151⟩,⟨Z1979,(R (R Z5766 u96 96) u126 126),Z1979,Z1979⟩,⟨(R u113 Z2712 113),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z471,(R (R Z4239 u56 56) u120 120),Z471,Z471⟩,⟨Z1254,(R Z5266 u126 126),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5995 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,(R (R Z7700 u30 30) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z752,(R Z4836 u126 126),Z752,Z752⟩,⟨Z1574,Z5516,Z1574,Z1574⟩,⟨(R u109 Z2328 109),Z6788,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3615,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1044,(R Z5014 u96 96),Z1044,Z1044⟩,⟨(R u107 Z1819 107),Z5662,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R (R Z7142 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z356,Z3823,Z356,Z356⟩,⟨Z1167,(R (R Z5151 u78 78) u96 96),Z1167,Z1167⟩,⟨Z2000,(R (R (R Z5785 u56 56) u96 96) u120 120),Z2000,Z2000⟩,⟨Z2770,Z7399,Z2770,Z2770⟩⟩,⟨⟨Z509,(R Z4464 u126 126),Z509,Z509⟩,⟨Z1307,(R (R Z5303 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u43 Z2212 43),(R Z6236 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3076 u28 28),(R (R Z7783 u30 30) u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4885 u56 56) u120 120),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1591,(R Z5542 u96 96),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6889,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z262,Z3671,Z262,Z262⟩,⟨Z1093,(R (R Z5051 u56 56) u120 120),Z1093,Z1093⟩,⟨Z1873,(R (R Z5698 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u49 Z2579 49),(R (R Z7218 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z383,Z3876,Z383,Z383⟩,⟨Z1189,(R Z5184 u78 78),Z1189,Z1189⟩,⟨Z2043,(R (R Z5832 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2833,(R (R Z7459 u30 30) u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4582 u96 96) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1353,(R Z5368 u84 84),Z1353,Z1353⟩,⟨(R u107 Z2235 107),Z6330,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z908,(R (R (R Z4917 u56 56) u78 78) u120 120),Z908,Z908⟩,⟨(R Z1623 u96 96),(R (R Z5583 u56 56) u120 120),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u49 Z2490 49),(R (R Z6962 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3713,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1127,(R (R (R Z5078 u78 78) u84 84) u96 96),Z1127,Z1127⟩,⟨(R u109 Z1924 109),(R (R Z5734 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2653 u56 56),(R Z7302 u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z399,(R (R Z4150 u78 78) u96 96),Z399,Z399⟩,⟨Z1207,(R Z5237 u96 96),Z1207,Z1207⟩,⟨Z2076,(R (R Z5859 u56 56) u120 120),Z2076,Z2076⟩,⟨Z2962,(R (R Z7579 u30 30) u94 94),Z2962,Z2962⟩⟩,⟨⟨Z602,(R (R (R Z4714 u56 56) u120 120) u126 126),Z602,Z602⟩,⟨Z1403,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1403,Z1403⟩,⟨(R u107 Z2269 107),(R (R Z6578 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z676,(R Z4782 u126 126),Z676,Z676⟩,⟨Z1506,(R (R (R Z5469 u56 56) u96 96) u120 120),Z1506,Z1506⟩,⟨(R u109 Z2313 109),(R Z6748 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3569,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z988,(R Z4977 u126 126),Z988,Z988⟩,⟨Z1774,Z5644,Z1774,Z1774⟩,⟨(R u113 Z2517 113),(R (R Z7073 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z336,Z3769,Z336,Z336⟩,⟨Z1155,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1155,Z1155⟩,⟨Z1985,(R (R (R Z5770 u56 56) u96 96) u120 120),Z1985,Z1985⟩,⟨(R u113 Z2719 113),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z481,Z4252,Z481,Z481⟩,⟨Z1278,(R Z5272 u96 96),Z1278,Z1278⟩,⟨Z2155,(R (R Z6066 u30 30) u94 94),Z2155,Z2155⟩,⟨(R u43 Z3019 43),(R (R Z7769 u30 30) u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z758,(R Z4847 u126 126),Z758,Z758⟩,⟨Z1578,Z5527,Z1578,Z1578⟩,⟨(R u45 Z2333 45),(R (R Z6809 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3620,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1067,(R Z5020 u96 96),Z1067,Z1067⟩,⟨Z1837,(R Z5666 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R Z7174 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z363,Z3845,Z363,Z363⟩,⟨Z1176,(R Z5158 u78 78),Z1176,Z1176⟩,⟨Z2018,(R Z5794 u126 126),Z2018,Z2018⟩,⟨(R Z2783 u120 120),(R (R Z7414 u30 30) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4499 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1327,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1327,Z1327⟩,⟨(R u43 Z2218 43),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u92 Z3094 92),(R (R Z7791 u30 30) u94 94),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z88,Z88⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4894 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1611,(R Z5548 u96 96),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z268,Z3677,Z268,Z268⟩,⟨Z1098,(R Z5056 u126 126),Z1098,Z1098⟩,⟨Z1879,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2604 113),(R (R Z7257 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z387,(R Z4010 u96 96),Z387,Z387⟩,⟨Z1193,(R (R Z5190 u78 78) u126 126),Z1193,Z1193⟩,⟨Z2048,Z5836,Z2048,Z2048⟩,⟨(R Z2837 u120 120),Z7504,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z559,(R Z4644 u126 126),Z559,Z559⟩,⟨(R Z1381 u28 28),(R Z5372 u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2240 107),(R (R Z6368 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3211⟩⟩,⟨⟨⟨Z146,Z3522,Z146,Z146⟩,⟨(R Z931 u84 84),Z4931,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5595,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),Z6978,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z305,Z3721,Z305,Z305⟩,⟨Z1134,(R (R Z5083 u78 78) u84 84),Z1134,Z1134⟩,⟨Z1943,(R (R Z5743 u56 56) u120 120),Z1943,Z1943⟩,⟨(R Z2675 u120 120),(R (R (R Z7311 u16 16) u30 30) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z403,(R (R (R Z4174 u56 56) u78 78) u120 120),Z403,Z403⟩,⟨Z1215,(R Z5245 u126 126),Z1215,Z1215⟩,⟨Z2082,(R (R Z5865 u56 56) u120 120),Z2082,Z2082⟩,⟨Z2971,(R (R Z7600 u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u92 Z608 92),(R (R Z4720 u56 56) u120 120),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1443 92),(R (R (R (R Z5413 u56 56) u84 84) u120 120) u126 126),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u107 Z2273 107),(R (R Z6586 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4797 u84 84) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1513 u94 94),(R (R Z5490 u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2317 109),(R Z6767 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3575,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z995,Z4997,Z995,Z995⟩,⟨Z1780,(R (R Z5649 u56 56) u120 120),Z1780,Z1780⟩,⟨Z2522,(R (R Z7098 u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z347,Z3799,Z347,Z347⟩,⟨Z1159,(R Z5141 u78 78),Z1159,Z1159⟩,⟨Z1990,(R (R (R Z5775 u56 56) u96 96) u120 120),Z1990,Z1990⟩,⟨Z2731,(R Z7373 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z489,(R Z4296 u84 84),Z489,Z489⟩,⟨Z1287,(R Z5276 u96 96),Z1287,Z1287⟩,⟨Z2178,(R (R Z6136 u30 30) u94 94),Z2178,Z2178⟩,⟨(R u107 Z3035 107),(R (R Z7773 u30 30) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3436,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z773,Z4858,Z773,Z773⟩,⟨Z1582,Z5531,Z1582,Z1582⟩,⟨(R u45 Z2337 45),(R (R Z6848 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z244,Z3637,Z244,Z244⟩,⟨Z1076,(R (R Z5038 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1856,(R (R Z5676 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R Z7181 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z372,Z3854,Z372,Z372⟩,⟨Z1181,(R Z5165 u78 78),Z1181,Z1181⟩,⟨Z2025,(R (R Z5811 u56 56) u120 120),Z2025,Z2025⟩,⟨Z2807,Z7430,Z2807,Z2807⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4540 u56 56) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u92 Z1335 92),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2225 43),(R Z6266 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z113,Z3491,Z113,Z113⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4900 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1615,(R (R Z5573 u56 56) u120 120),Z1615,Z1615⟩,⟨(R Z2457 u16 16),(R (R (R Z6923 u16 16) u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z277,Z3684,Z277,Z277⟩,⟨Z1105,(R Z5064 u78 78),Z1105,Z1105⟩,⟨Z1883,(R Z5710 u96 96),Z1883,Z1883⟩,⟨(R u113 Z2614 113),(R (R Z7261 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z391,Z4067,Z391,Z391⟩,⟨Z1197,(R (R Z5218 u56 56) u120 120),Z1197,Z1197⟩,⟨Z2053,(R (R Z5847 u56 56) u120 120),Z2053,Z2053⟩,⟨(R u113 Z2921 113),(R (R Z7532 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4680 u56 56) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1387 92),(R (R Z5379 u84 84) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2244 43),(R (R Z6460 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3250⟩⟩,⟨⟨⟨Z152,Z3545,Z152,Z152⟩,⟨Z936,(R Z4935 u126 126),Z936,Z936⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5607,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z7004 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z310,Z3737,Z310,Z310⟩,⟨(R Z1143 u94 94),(R Z5089 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1959,(R (R (R Z5748 u56 56) u120 120) u126 126),Z1959,Z1959⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z7317 u16 16),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4186 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1225 u56 56),Z5255,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2090,(R (R (R Z5871 u56 56) u120 120) u126 126),Z2090,Z2090⟩,⟨Z2987,(R (R Z7652 u30 30) u94 94),Z2987,Z2987⟩⟩,⟨⟨Z613,(R Z4741 u96 96),Z613,Z613⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u96 96),(R (R Z5427 u56 56) u120 120),(R (R u92 (R Z1461 u84 84) 92) u96 96),(R (R u92 (R Z1461 u84 84) 92) u96 96)⟩,⟨(R u107 Z2277 107),Z6602,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z747 u16 16),Z4823,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1517 u94 94),(R (R Z5503 u56 56) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2324 109),(R Z6777 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3595,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1002,(R (R Z5008 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u43 Z1789 43),Z5657,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R (R Z7137 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z351,Z3813,Z351,Z351⟩,⟨Z1163,(R Z5145 u78 78),Z1163,Z1163⟩,⟨Z1994,(R Z5780 u96 96),Z1994,Z1994⟩,⟨Z2754,(R Z7381 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z501,(R (R Z4408 u56 56) u120 120),Z501,Z501⟩,⟨Z1302,(R (R Z5294 u56 56) u120 120),Z1302,Z1302⟩,⟨Z2204,(R Z6172 u16 16),Z2204,Z2204⟩,⟨(R u107 Z3045 107),(R (R Z7778 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z808,(R Z4865 u96 96),Z808,Z808⟩,⟨Z1586,(R (R Z5538 u56 56) u120 120),Z1586,Z1586⟩,⟨(R u109 Z2357 109),(R (R Z6852 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z256,Z3653,Z256,Z256⟩,⟨Z1083,(R Z5045 u126 126),Z1083,Z1083⟩,⟨Z1864,(R Z5691 u126 126),Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R Z7186 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3868,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1185,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1185,Z1185⟩,⟨Z2034,(R Z5816 u126 126),Z2034,Z2034⟩,⟨Z2827,(R (R Z7455 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z545 107),(R Z4570 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1342,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1342,Z1342⟩,⟨(R u107 Z2230 107),(R Z6288 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3498,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z883,(R (R Z4905 u78 78) u84 84),Z883,Z883⟩,⟨(R Z1619 u96 96),(R Z5579 u126 126),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2483,(R (R Z6937 u30 30) u94 94),Z2483,Z2483⟩⟩,⟨⟨Z289,Z3707,Z289,Z289⟩,⟨Z1114,(R Z5068 u78 78),Z1114,Z1114⟩,⟨Z1888,(R (R Z5721 u56 56) u120 120),Z1888,Z1888⟩,⟨Z2628,(R Z7294 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z395,(R (R Z4106 u56 56) u120 120),Z395,Z395⟩,⟨Z1201,(R Z5225 u96 96),Z1201,Z1201⟩,⟨Z2062,Z5854,Z2062,Z2062⟩,⟨Z2942,(R (R Z7536 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4696 u56 56) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1392 92),(R (R Z5395 u84 84) u126 126),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2249 43),(R (R Z6498 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z160,Z3555,Z160,Z160⟩,⟨Z959,(R (R (R Z4948 u56 56) u84 84) u120 120),Z959,Z959⟩,⟨Z1754,(R (R (R Z5613 u56 56) u96 96) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R Z7037 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z323,Z3756,Z323,Z323⟩,⟨(R Z1147 u94 94),(R (R Z5100 u78 78) u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1967,(R Z5754 u96 96),Z1967,Z1967⟩,⟨(R u49 Z2693 49),(R Z7326 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z5262,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R Z2100 u120 120),Z5982,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2994 u126 126),(R (R Z7656 u30 30) u94 94),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4752 u78 78) u84 84),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1466,(R (R Z5439 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u45 Z2300 45),Z6622,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29940 ok29940)
