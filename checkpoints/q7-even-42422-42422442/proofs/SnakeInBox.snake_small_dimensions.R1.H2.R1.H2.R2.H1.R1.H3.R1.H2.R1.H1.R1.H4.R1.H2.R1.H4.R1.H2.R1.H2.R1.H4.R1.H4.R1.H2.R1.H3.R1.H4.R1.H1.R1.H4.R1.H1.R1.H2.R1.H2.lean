import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s31502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (node (lf 8633913991695749628042) (lf 112161863598126) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15772262603) (lf 9371846814931498893376) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 747687701855387684) (lf 7449960491) (lf 7449960491))) (node (node (lf 110511187370117) (lf 3285391) (lf 110511187370117) (lf 110511187370117)) (node (lf 1080969475564880040) (lf 14228095060) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 123709085556937) (lf 1004399484933111844) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084202577) (lf 1044926379994841126) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12282159251) (lf 16107044931) (lf 12282159251) (lf 12282159251)) (node (lf 11584825526706189451290) (lf 900806791724957726) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 761931) (lf 1153044112770859068) (lf 761931) (lf 761931)) (node (lf 2023607) (lf 9445579739234849751088) (lf 2023607) (lf 2023607))) (node (node (lf 125355399856260) (lf 1008911880586788928) (lf 125355399856260) (lf 125355399856260)) (node (lf 8657575985) (lf 8265006131814288850990) (lf 8657575985) (lf 8657575985)) (node (lf 1990891) (lf 8707601871202370748430) (lf 1990891) (lf 1990891)) (lf 17248952513))) (node (node (node (lf 1597579) (lf 3375433) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 1015860) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432133) (lf 1144019866925105216) (lf 14027432133) (lf 14027432133)) (node (lf 7584194637) (lf 6567833613938326896676) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286643) (lf 6715371531134182948888) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135043605) (lf 122606687027238) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 8560081977201117233194) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 972861642219094152) (lf 918841536568459288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224218816401005428890) (lf 1008893186271871006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728667) (lf 6936714436824497684488) (lf 1728667) (lf 1728667)) (node (lf 8523849851) (lf 1153019369732112434) (lf 8523849851) (lf 8523849851))) (node (node (lf 8486285992611741450374) (lf 131954482577520) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 1144009971320455214) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 7674692289463813898254) (lf 6778560549) (lf 6778560549)) (lf 3326217))) (node (node (node (lf 1351813) (lf 3391829) (lf 1351813) (lf 1351813)) (node (lf 131403519221927) (lf 123157785346106) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967755) (lf 1144030862041382996) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574767) (lf 936838887815708708) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198697607) (lf 13087473688) (lf 113811198697607) (lf 113811198697607)) (node (lf 33538661720085) (lf 9371729699350954491928) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038938879508502) (lf 1098994318964588586) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132506789224625) (lf 7231970447087142141994) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1810581) (lf 819750800632234030) (lf 1810581) (lf 1810581)) (node (lf 12953542815) (lf 7600878305864728363048) (lf 12953542815) (lf 12953542815)) (node (lf 1810645) (lf 7231889363602151653384) (lf 1810645) (lf 1810645)) (node (lf 114852675792889672658288700) (lf 1153055653616320568) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727649128485) (lf 139648178307096) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 112158508154932) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 6494019607249497178132) (lf 16577798375) (lf 16577798375)) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 3288719401) (lf 131954818023496) (lf 3288719401) (lf 3288719401)) (node (lf 53331750412361) (lf 1004406080526581774) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485231) (lf 8781713118765142343716) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840614172431630340) (lf 12885426211) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107986125593821334) (lf 918817895189413912) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288981) (lf 116011093688376) (lf 6510288981) (lf 6510288981)) (node (lf 2007157) (lf 801737494453698608) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 107215269134388) (lf 303139) (lf 303139)) (node (lf 17114259615) (lf 9371954888128416448552) (lf 17114259615) (lf 17114259615)) (node (lf 1153045214564942040) (lf 7231970428395444469768) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70927023841393) (lf 9445831947411052724284) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 128104984289445) (lf 11274715176) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035269) (lf 918834387863830582) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145191) (lf 846758097833099284) (lf 16175145191) (lf 16175145191)) (lf 3178801)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4093992997) (lf 131953073193006) (lf 4093992997) (lf 4093992997)) (node (lf 15772246155) (lf 9371864829330008408128) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 8781397866791225835556) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803497552822404) (lf 3441009) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131954281685160) (lf 139653010145376) (lf 131954281685160) (lf 131954281685160)) (node (lf 1008921229322191048) (lf 122606552809508) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129722695761) (lf 7674692302657953431590) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6715326495144419672198) (lf 1597564) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685107379) (lf 7527136360068471586846) (lf 12685107379) (lf 12685107379)) (node (lf 1007691) (lf 1153051261139943532) (lf 1007691) (lf 1007691)) (node (lf 16577896681) (lf 9445669811227397324848) (lf 16577896681) (lf 16577896681))) (node (node (lf 88859811120685952419553314) (lf 1008916280780783688) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17248559281) (lf 8265060175009817395246) (lf 17248559281) (lf 17248559281)) (node (lf 1990819) (lf 8707610878401625505806) (lf 1990819) (lf 1990819)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 109963377180726) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906480325) (lf 9371864833728054919240) (lf 15906480325) (lf 15906480325)) (node (lf 132507057873101) (lf 8560081973902582349860) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1679493) (lf 3506557) (lf 1679493) (lf 1679493)) (node (lf 33538661834789) (lf 7600815246673852039192) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771141) (lf 1004399485335765034) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074417) (lf 9445525692740786323498) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3959676955) (lf 89620399226904) (lf 3959676955) (lf 3959676955)) (node (lf 68723839311931) (lf 7084333443002902364200) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956932425629850) (lf 8781388844198808289288) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816755) (lf 9445795913116475555890) (lf 17114816755) (lf 17114816755))) (node (node (lf 26940786663461) (lf 95667712540696) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111478853765) (lf 864793387331960884) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 9445579720543152078862) (lf 15638241445) (lf 15638241445)) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 109964048269376) (lf 11745452199) (lf 11745452199)) (node (lf 113813078204559) (lf 1144046255204171888) (lf 113813078204559) (lf 113813078204559)) (node (lf 110621361578709332567834702) (lf 1153011673150717988) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 927837190347636870) (lf 11275624488) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 93091568025198314593337364) (lf 1008889885857579032) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2023641) (lf 1004406082808283184) (lf 2023641) (lf 2023641)) (node (lf 8892402629997261095088) (lf 8781496949281563050026) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1302559) (lf 954858789453594670) (lf 1302559) (lf 1302559)) (node (lf 17114341559) (lf 7600923341861002149928) (lf 17114341559) (lf 17114341559)) (node (lf 1040479) (lf 6936768480020026228744) (lf 1040479) (lf 1040479)) (node (lf 115457138711704186634747998) (lf 9445615774628938547260) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 31339370061833) (lf 100066161770526) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 1144037459110920244) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 9445498659048394145812) (lf 16040911015) (lf 16040911015)) (lf 3211559))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688745) (lf 116561923440716) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843418185) (lf 1004392886789505044) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 9445831934216913190948) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14295408787) (lf 13422362691) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558569) (lf 9371954879332323426328) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288921) (lf 950367286131720252) (lf 6510288921) (lf 6510288921)) (node (lf 68727329169461) (lf 846773490995888176) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1351843) (lf 10939760692) (lf 1351843) (lf 1351843)) (node (lf 1144019870952112286) (lf 819750793317351470) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 876645) (lf 8781496930589865377800) (lf 876645) (lf 876645)) (lf 70927023743041)) (node (node (lf 1044931881915957412) (lf 109962437656616) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035209) (lf 7527136375461634375738) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145189) (lf 1098959680723943444) (lf 16175145189) (lf 16175145189)) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 7315267621) (lf 12482723892) (lf 7315267621) (lf 7315267621)) (node (lf 100344827939109294114947140) (lf 8855392024062220468288) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 765702100364902436) (lf 16846250155) (lf 16846250155))) (node (node (lf 900812294652502148) (lf 3178869) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 92484965266054652776169490) (lf 7084261376612771282968) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1080987069898653896) (lf 1062965521542905892) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722499121) (lf 9445579733737291612198) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31337759285257) (lf 878288798956634136) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648939) (lf 864777998195752990) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810643) (lf 7674485120582419595272) (lf 1810643) (lf 1810643)) (node (lf 17248887001) (lf 9003074054247129382960) (lf 17248887001) (lf 17248887001))) (node (node (lf 100617059377319) (lf 1008922877850550356) (lf 100617059377319) (lf 100617059377319)) (node (lf 581699) (lf 8265096203806836424750) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 6936741461720796839950) (lf 7315726437) (lf 7315726437)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 3440975) (lf 2483200005) (lf 2483200005)) (node (lf 11142328842871013457934) (lf 123157516910646) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 44535523106831) (lf 8855446073854818779212) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080994218402152652) (lf 9445525689442251440164) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9961593105863866925062) (lf 3408255) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64324987412517) (lf 9371702677753190219800) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406036) (lf 1004406082405629994) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347177) (lf 846770192461004842) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1532059) (lf 1008913529518686238) (lf 1532059) (lf 1532059)) (node (lf 4362575925) (lf 783718702461075496) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 6936723444023752441864) (lf 8389402717) (lf 8389402717)) (node (lf 16846250171) (lf 1062952873400696888) (lf 16846250171) (lf 16846250171))) (node (node (lf 31339370061863) (lf 105563317338136) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 1144016568389681204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 6493992585651732906004) (lf 16443547845) (lf 16443547845)) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3490135) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (node (lf 8191291231262545068174) (lf 950362884595482632) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735787) (lf 8707709969688055742500) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 548916) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 7527136356769936703512) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728663) (lf 1062972119417978928) (lf 1728663) (lf 1728663)) (node (lf 1990771) (lf 8707800044979138199594) (lf 1990771) (lf 1990771))) (node (node (lf 10671546511) (lf 107214061666350) (lf 10671546511) (lf 10671546511)) (node (lf 12550856879) (lf 9371810772940340330536) (lf 12550856879) (lf 12550856879)) (node (lf 2089183) (lf 9445525674049088651272) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902529118) (lf 9445669817824467091516) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 89462576903014139050622984) (lf 112160789856286) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 57730333745221) (lf 8264979114614571089974) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 8707655917696434176020) (lf 1908841) (lf 1908841)) (lf 3457321))) (node (node (node (lf 9740205152082650513412) (lf 3228009) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7583834161) (lf 139651667968076) (lf 7583834161) (lf 7583834161)) (node (lf 12396716465226540220488) (lf 1062965520469164052) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9372022478413690945710) (lf 6567833615037838524454) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954846693886673028) (lf 13825065027) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953542169) (lf 6420223629252828135454) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777877) (lf 1044957721713770556) (lf 1777877) (lf 1777877)) (node (lf 16443547861) (lf 1098975073886732336) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351717) (lf 837769597188259894) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 95665833541678) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 8560226073697495678984) (lf 1925349) (lf 1925349)) (lf 70926889394241)) (node (node (lf 1044931881915941000) (lf 131952670539816) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560226109437932765320) (lf 9371810782835944980538) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145161) (lf 8707709960891962720276) (lf 16175145161) (lf 16175145161)) (lf 3408183)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 13825065012) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504260) (lf 1008911877969543232) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68727060930667) (lf 8707628904894762926116) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1269899) (lf 3449251) (lf 1269899) (lf 1269899)) (node (lf 1089973376620322978) (lf 8855148807692109463576) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728707) (lf 1153037514090479652) (lf 1728707) (lf 1728707)) (node (lf 70926083956785) (lf 6567833617236861780010) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 119307280490633) (lf 107212584681496) (lf 119307280490633) (lf 119307280490633)) (node (lf 16845856947) (lf 8265069173412979130398) (lf 16845856947) (lf 16845856947)) (node (lf 1827019) (lf 6125057697579801018376) (lf 1827019) (lf 1827019)) (node (lf 135256306680024) (lf 846774590507515954) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 100617059360903) (lf 123156242071648) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 1008901982364893230) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 8707655914397899292686) (lf 7315693637) (lf 7315693637)) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3244369) (lf 10000343173) (lf 10000343173)) (node (lf 97318524510351) (lf 105565599039546) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 1144026463994871884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 8707664933691781955620) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 3539327) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524332597) (lf 7527055291976643887128) (lf 64325524332597) (lf 64325524332597)) (node (lf 729111) (lf 1044951123436044330) (lf 729111) (lf 729111)) (node (lf 141303419347121) (lf 1062942977796014122) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269909) (lf 1008898686447255592) (lf 1269909) (lf 1269909)) (node (lf 12953559227) (lf 1008898681950601256) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 8781397851398063046664) (lf 15101305045) (lf 15101305045)) (node (lf 70926889492541) (lf 1062963868517138488) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 57728185999399) (lf 116558433779736) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 1080969471201902644) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 7674584206371291693076) (lf 7449944167) (lf 7449944167)) (lf 3293473))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 112163608428616) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 936823495659749384) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 8707800041680603316260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (node (lf 11437512781245968695318) (lf 864774699660869656) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 2023623) (lf 1153044111965552688) (lf 2023623) (lf 2023623)) (node (lf 16846332147) (lf 9003074050948594499626) (lf 16846332147) (lf 16846332147))) (node (node (lf 6510092319) (lf 107214597963828) (lf 6510092319) (lf 6510092319)) (node (lf 17114292399) (lf 927833890537193512) (lf 17114292399) (lf 17114292399)) (node (lf 106390194929471084095537232) (lf 1044909887320424456) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17114816751) (lf 8781713131959281877052) (lf 17114816751) (lf 17114816751))) (node (node (lf 97318121824393) (lf 131951999451166) (lf 97318121824393) (lf 97318121824393)) (node (lf 99135754527527676485877768) (lf 864791192335286326) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 7674647256766074994708) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391789))) (node (node (node (lf 92919001325703) (lf 3195245) (lf 92919001325703) (lf 92919001325703)) (node (lf 132503030849705) (lf 13825441870) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178595533) (lf 1004393987374891044) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 8707655927592038826022) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671562903) (lf 15033720928) (lf 10671562903) (lf 10671562903)) (node (lf 11511056563710617616424) (lf 7084333437505344225310) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15101272217) (lf 1071979319478042684) (lf 15101272217) (lf 15101272217)) (node (lf 8523800631) (lf 8560136023695180660784) (lf 8523800631) (lf 8523800631))) (node (node (lf 92370051022980) (lf 107214598537270) (lf 92370051022980) (lf 92370051022980)) (node (lf 8657575997) (lf 7084387489496965791790) (lf 8657575997) (lf 8657575997)) (node (lf 1925351) (lf 9445669789237164769288) (lf 1925351) (lf 1925351)) (lf 17249067201)) (node (node (lf 837765199679471754) (lf 100067235512366) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1663051) (lf 7527172407557188288576) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 9445795896623801139220) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178809))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 90117) (lf 90117)) (node (lf 3288686629) (lf 113261375242286) (lf 3288686629) (lf 3288686629)) (node (lf 13758980235) (lf 8265060184905422045248) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 6936723459416915230756) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111941) (lf 3342703) (lf 110512261111941) (lf 110512261111941)) (node (lf 131953275027624) (lf 139652204838996) (lf 131953275027624) (lf 131953275027624)) (node (lf 132505178579145) (lf 950357388916310052) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202545) (lf 1062940778772758566) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671546503) (lf 16107724912) (lf 10671546503) (lf 10671546503)) (node (lf 11585104750433446281258) (lf 8264961087021922041886) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1007709) (lf 1062965523690389572) (lf 1007709) (lf 1007709)) (node (lf 16577880247) (lf 8707746005082144538672) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368103) (lf 1080969474624847936) (lf 1368103) (lf 1368103)) (node (lf 11806492703664571351088) (lf 8855301942174068244526) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925315) (lf 6494001589552452780046) (lf 1925315) (lf 1925315)) (lf 17248821441))) (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (node (lf 61026184060967) (lf 17046683700) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832771277) (lf 8265060189303468556360) (lf 14832771277) (lf 14832771277)) (node (lf 7315693645) (lf 792723698129174564) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 3416479) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579237) (lf 7084306412609045069848) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 950362886608748582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 8707655929791062081578) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 118757524684936) (lf 954870333587488792) (lf 118757524684936) (lf 118757524684936)) (node (lf 1548349) (lf 9371954882630858309662) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 7674584199774221926408) (lf 2056395) (lf 2056395)) (node (lf 8389615675) (lf 8707709977384637136946) (lf 8389615675) (lf 8389615675))) (node (node (lf 8486322021408760414342) (lf 139651063988348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 864791188308672564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 8560136005003482988558) (lf 15906709733) (lf 15906709733)) (lf 3162383))) (node (node (node (lf 1613957) (lf 3424597) (lf 1613957) (lf 1613957)) (node (lf 11879702671) (lf 131953878499386) (lf 11879702671) (lf 11879702671)) (node (lf 131405666967751) (lf 1080987064193646688) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 1044925280483213348) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113811198828687) (lf 10940039198) (lf 113811198828687) (lf 113811198828687)) (node (lf 64325524299813) (lf 864774695634239512) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777875) (lf 1153037514493132842) (lf 1777875) (lf 1777875)) (node (lf 141303419117745) (lf 7674692304856976687146) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14832607381) (lf 837765199141748782) (lf 14832607381) (lf 14832607381)) (node (lf 17114341563) (lf 8264961092519480180776) (lf 17114341563) (lf 17114341563)) (node (lf 1810637) (lf 7674611221371986198536) (lf 1810637) (lf 1810637)) (node (lf 114852675792889672121417788) (lf 7674728343549600366652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31338833158153) (lf 92369580261406) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 116556554731572) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 765693304271880212) (lf 15638257863) (lf 15638257863)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 4362477615) (lf 13422788680) (lf 4362477615) (lf 4362477615)) (node (lf 62127843434569) (lf 1004417075643023374) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452463) (lf 9003074047650059616292) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10182981059645083369476) (lf 12886237248) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 9371873814539030609944) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 122608163455032) (lf 5973385289) (lf 5973385289)) (node (lf 68727329415253) (lf 6936777509209513541680) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 319523) (lf 109962102112308) (lf 319523) (lf 319523)) (node (lf 17114194079) (lf 1080956277868068904) (lf 17114194079) (lf 17114194079)) (node (lf 1153045214564942032) (lf 7674692286165279014920) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841377) (lf 9445777915210640457808) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 128104447385737) (lf 100066832859176) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 8265096208204882935862) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404873) (lf 882786895388934164) (lf 132506789404873) (lf 132506789404873)) (lf 3244337)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 7315218469) (lf 11677958190) (lf 7315218469) (lf 7315218469)) (node (lf 8634004080183119200394) (lf 8855365002464456196160) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 9445480653445977653284) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812293645844612) (lf 3457393) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1466419) (lf 16107143280) (lf 1466419) (lf 1466419)) (node (lf 1080978823360118984) (lf 950362886474530852) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695729) (lf 8560136018197622521894) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253401) (lf 17046986878) (lf 1253401) (lf 1253401)) (node (lf 12685107371) (lf 7600923336363444011038) (lf 12685107371) (lf 12685107371)) (node (lf 614427) (lf 1153051261945249900) (lf 614427) (lf 614427)) (node (lf 17249001705) (lf 8707908134668730171440) (lf 17249001705) (lf 17249001705))) (node (node (lf 88859811084653856798556166) (lf 109964250021960) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197728433) (lf 7822347324439237607470) (lf 141300197728433) (lf 141300197728433)) (node (lf 1597603) (lf 9445480641351349747726) (lf 1597603) (lf 1597603)) (lf 3195139))) (node (node (node (lf 1409359877) (lf 3490125) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810447) (lf 112162400469046) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906611405) (lf 1008916276016054344) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823949) (lf 8707655926492527198244) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13691338884) (lf 3539325) (lf 13691338884) (lf 13691338884)) (node (lf 33538661834773) (lf 7822176175558769311768) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470204565) (lf 950357389318963242) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419363537) (lf 801734195918815274) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1302683) (lf 107212585271320) (lf 1302683) (lf 1302683)) (node (lf 4094124085) (lf 7600842277067709333544) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 9445471630853560107016) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 9445831941913494585394) (lf 17114816747) (lf 17114816747))) (node (node (lf 31338833174565) (lf 10200973336) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 954865381221548084) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 8707908115977032499214) (lf 16443613413) (lf 16443613413)) (lf 3195157))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 112163071557696) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717199) (lf 1004392885984198664) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361578709332567834670) (lf 7231970443788607258660) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 927837191354310794) (lf 11677491246) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 93091568025198314593222676) (lf 7084369463003828371480) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777815) (lf 950367285326413872) (lf 1777815) (lf 1777815)) (node (lf 9445818464107209818288) (lf 9002857878166480322602) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2080595983) (lf 954870335063883822) (lf 2080595983) (lf 2080595983)) (node (lf 12953444511) (lf 8265006128515753967656) (lf 12953444511) (lf 12953444511)) (node (lf 778271) (lf 7674638242969750470664) (lf 778271) (lf 778271)) (node (lf 14093889002893577470046) (lf 8560226102284798001212) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 57728186064937) (lf 102265185058846) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259987013) (lf 131949717749812) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 6567833605142233874452) (lf 16577781927) (lf 16577781927)) (lf 3227943))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 123158993305676) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192781) (lf 950352989795991572) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 6494019617145101828134) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268876933) (lf 13423370312) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558553) (lf 1080947481775046680) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 1004410481660166204) (lf 5973286937) (lf 5973286937)) (node (lf 13724904574675183108148) (lf 936845484885475376) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1368227) (lf 13087244340) (lf 1368227) (lf 1368227)) (node (lf 1144019870952046750) (lf 837765192095268910) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 942183) (lf 9445579717244617195528) (lf 942183) (lf 942183)) (lf 70927023611969)) (node (node (lf 8560081976655523119240) (lf 113260972589096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906121) (lf 7600923351756606799930) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789388489) (lf 1153002877057695764) (lf 132506789388489) (lf 132506789388489)) (lf 3506485)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 7315365937) (lf 12885426228) (lf 7315365937) (lf 7315365937)) (node (lf 12249052440094493458500) (lf 954868682440998976) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15772246187) (lf 6936741473815424745508) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 7379409281792660979736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 696403) (lf 1062972118612672548) (lf 696403) (lf 696403)) (node (lf 70926084153425) (lf 8781695105466144456742) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 3825410057) (lf 783715955561054232) (lf 3825410057) (lf 3825410057)) (node (lf 138001394393267) (lf 9371810767442782191646) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810635) (lf 666607515399782408) (lf 1810635) (lf 1810635)) (node (lf 1153056760913527000) (lf 9445795912016963928112) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 96218610196615) (lf 116561319788628) (lf 96218610196615) (lf 96218610196615)) (node (lf 614467) (lf 8855392014166615818286) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 8560054940210190172174) (lf 7852597349) (lf 7852597349)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3457359) (lf 4630683653) (lf 4630683653)) (node (lf 11142328842871013425166) (lf 131953610063926) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 61028331806735) (lf 1008918475039309900) (lf 61028331806735) (lf 61028331806735)) (node (lf 131957302051020) (lf 801730897383931940) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 9961593105864873598986) (lf 3441023) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 64324987412501) (lf 783709901536215064) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 950367284923760682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 882798990016839722) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671579283) (lf 89620801880094) (lf 10671579283) (lf 10671579283)) (node (lf 68723839311925) (lf 9371729708147047514152) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241820749) (lf 7674593206973476683784) (lf 6241820749) (lf 6241820749)) (node (lf 1144052310303654074) (lf 1071960072789655608) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 26940786663433) (lf 109961363914776) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 900825483422728244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 6567779561946705330196) (lf 16443547813) (lf 16443547813)) (lf 3490073))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 131954281152576) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 1004406080123928584) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 8781496945983028166692) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422724115) (lf 1597492) (lf 3422724115) (lf 3422724115)) (node (lf 65424767508519) (lf 7822284261949826400280) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827015) (lf 1071972721602969648) (lf 1827015) (lf 1827015)) (node (lf 8255348851) (lf 8707908131370195288106) (lf 8255348851) (lf 8255348851))) (node (node (lf 999886538786652302) (lf 1144009973803499566) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12550856863) (lf 7527172394363048755240) (lf 12550856863) (lf 12550856863)) (node (lf 1826975) (lf 7674647250169005228040) (lf 1826975) (lf 1826975)) (node (lf 17249067259) (lf 8707908141265799938108) (lf 17249067259) (lf 17249067259))) (node (node (lf 97318121824421) (lf 113260301500446) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259970569) (lf 7379562420672666271798) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 9445525680646158417940) (lf 62129453998121) (lf 62129453998121)) (lf 3162411))) (node (node (node (lf 79791760605869319544422404) (lf 3260777) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 62126769446953) (lf 116562057658446) (lf 62126769446953) (lf 62126769446953)) (node (lf 12396716473473078755400) (lf 1099000914557960212) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1974385) (lf 792724797640802342) (lf 1974385) (lf 1974385))) (node (node (lf 3691192343) (lf 13826023502) (lf 3691192343) (lf 3691192343)) (node (lf 31339638497305) (lf 7084306415907579953182) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564368537) (lf 1062965523153518652) (lf 14564368537) (lf 14564368537)) (node (lf 134706416615636) (lf 1153018270220484656) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3557105701) (lf 1008906383028650038) (lf 3557105701) (lf 3557105701)) (node (lf 4362575929) (lf 1144009971319865390) (lf 4362575929) (lf 4362575929)) (node (lf 1990885) (lf 8707800026287440527368) (lf 1990885) (lf 1990885)) (lf 70926084087873)) (node (node (lf 1400875) (lf 11275305000) (lf 1400875) (lf 1400875)) (node (lf 8560262138234951729288) (lf 8265042167208377647162) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145129) (lf 9002857866071852417044) (lf 16175145129) (lf 16175145129)) (lf 3424567)))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 14227767348) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432139) (lf 9371954901322555981888) (lf 14027432139) (lf 14027432139)) (node (lf 7315742797) (lf 8781415881189735350308) (lf 7315742797) (lf 7315742797))) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 1089971177395601554) (lf 711652312329994264) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1990867) (lf 1153044111160246308) (lf 1990867) (lf 1990867)) (node (lf 111225898279995991998988336) (lf 792726996664057898) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84122707067016) (lf 878301993096364056) (lf 84122707067016) (lf 84122707067016)) (node (lf 12550758555) (lf 8855364983772758523934) (lf 12550758555) (lf 12550758555)) (node (lf 1826971) (lf 6272631650169745866760) (lf 1826971) (lf 1826971)) (node (lf 140753999036632) (lf 936846584397103154) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 127005338427527) (lf 123158389555296) (lf 127005338427527) (lf 127005338427527)) (node (lf 1613893) (lf 9371954891426951331886) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 846754799298215950) (lf 7315693605) (lf 7315693605)) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3293521) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221931) (lf 109963645616186) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929432590) (lf 1144027563506499662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856929871) (lf 9002812838871671652388) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 113811198697611) (lf 1335363) (lf 113811198697611) (lf 113811198697611)) (node (lf 31339638464533) (lf 7822203197156533583896) (lf 31339638464533) (lf 31339638464533)) (node (lf 974931) (lf 1062965521945559082) (lf 974931) (lf 974931)) (node (lf 132507057660081) (lf 1071950177184972842) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12684845205) (lf 92369916493864) (lf 12684845205) (lf 12684845205)) (node (lf 12886450362) (lf 92367298658344) (lf 12886450362) (lf 12886450362)) (node (lf 15101305037) (lf 6494019600652427411464) (lf 15101305037) (lf 15101305037)) (node (lf 68727329366077) (lf 1062977062656868408) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727112241161) (lf 123155503644696) (lf 57727112241161) (lf 57727112241161)) (node (lf 6912860231) (lf 105561438289972) (lf 6912860231) (lf 6912860231)) (node (lf 7047274535) (lf 8707601874500905631764) (lf 7047274535) (lf 7047274535)) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 16040452239) (lf 113263120072776) (lf 16040452239) (lf 16040452239)) (node (lf 44535523156041) (lf 1044957718224109576) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735759) (lf 9445669804630327558180) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7748434236364146507923) (lf 12483584058) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512781245968597014) (lf 9371810764144247308312) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1630359) (lf 116010422566962) (lf 1630359) (lf 1630359)) (node (lf 16443662515) (lf 9445795908718429044778) (lf 16443662515) (lf 16443662515))) (node (node (lf 6510092313) (lf 102265520603188) (lf 6510092313) (lf 6510092313)) (node (lf 17114292383) (lf 9371873823335123632168) (lf 17114292383) (lf 17114292383)) (node (lf 141302345441489) (lf 1062924286098341896) (lf 141302345441489) (lf 141302345441489)) (node (lf 17114783983) (lf 9003074060844199149628) (lf 17114783983) (lf 17114783983))) (node (node (lf 128104984289447) (lf 10604216350) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035271) (lf 9371810780636921724982) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 8707664924895688933396) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457325))) (node (node (node (lf 110511187370119) (lf 3162479) (lf 110511187370119) (lf 110511187370119)) (node (lf 132504104607919) (lf 139651802185806) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085573321) (lf 950352990869733412) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926084202601) (lf 9445525690541763067942) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10268893319) (lf 15033172035) (lf 10268893319) (lf 10268893319)) (node (lf 11511025036863824265240) (lf 8855220868584682405918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777865) (lf 1153024867290472508) (lf 1777865) (lf 1777865)) (node (lf 2023667) (lf 8707709976285125509168) (lf 2023667) (lf 2023667))) (node (node (lf 125355601207458) (lf 1144014371850010678) (lf 125355601207458) (lf 125355601207458)) (node (lf 4362543153) (lf 8264979110216524578862) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 8781695088973470040072) (lf 1990887) (lf 1990887)) (lf 141304358904033)) (node (node (lf 1053944579064422562) (lf 102266258800686) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5302231115) (lf 8265042170506912530496) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 9445831925420820168724) (lf 1925227) (lf 1925227)) (lf 3211577))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 90119) (lf 90119)) (node (lf 4094042155) (lf 116559910174766) (lf 4094042155) (lf 4094042155)) (node (lf 15772278987) (lf 8855355995265201438784) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 8560036937906308562980) (lf 16846266603) (lf 16846266603))) (node (node (lf 110512261243017) (lf 3375473) (lf 110512261243017) (lf 110512261243017)) (node (lf 131954281685166) (lf 131956428636256) (lf 131954281685166) (lf 131954281685166)) (node (lf 132506252353741) (lf 1004400584444756004) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 1153012772662345766) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282224791) (lf 1335420) (lf 12282224791) (lf 12282224791)) (node (lf 11585104750433446281242) (lf 7379535385880762466334) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 761883) (lf 1071979320820219984) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 8707800048277673082928) (lf 17114783927) (lf 17114783927))) (node (node (lf 30239724216359) (lf 1080971125838446656) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559217) (lf 864786794288775214) (lf 12953559217) (lf 12953559217)) (node (lf 1925283) (lf 6936723447322287325198) (lf 1925283) (lf 1925283)) (lf 141303419248833))) (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 61026184060943) (lf 102266795671606) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906513101) (lf 8855355999663247949896) (lf 15906513101) (lf 15906513101)) (node (lf 8389501005) (lf 6936768495413189017636) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 7379454317788934766616) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 1004406082137194534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 8781442906086034505770) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118757524668552) (lf 1008913529116033048) (lf 118757524668552) (lf 118757524668552)) (node (lf 35738222026805) (lf 9372026940224896368670) (lf 35738222026805) (lf 35738222026805)) (node (lf 1663131) (lf 8560027915313891016712) (lf 1663131) (lf 1663131)) (node (lf 8523833459) (lf 9002857882564526833714) (lf 8523833459) (lf 8523833459))) (node (node (lf 8486322024707295297670) (lf 86871619387416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 1008906378532012084) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 8707709957593427836942) (lf 16443580645) (lf 16443580645)) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 12483264570) (lf 16040468655) (lf 16040468655)) (node (lf 114912858267791) (lf 9372026976508780085344) (lf 114912858267791) (lf 114912858267791)) (node (lf 61029808201775) (lf 1062939679261130788) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 783713206178758790) (lf 10603749406) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325524299797) (lf 900803493190074392) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827033) (lf 122607358115888) (lf 1827033) (lf 1827033)) (node (lf 9445818464107210014928) (lf 8560136020396645777450) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1810621) (lf 864786796906020910) (lf 1810621) (lf 1810621)) (node (lf 12953510063) (lf 8264979106917989695528) (lf 12953510063) (lf 12953510063)) (node (lf 794719) (lf 8707628889501600137224) (lf 794719) (lf 794719)) (node (lf 114852675792886373586534460) (lf 8707746011679214305340) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57728185999397) (lf 95668115193886) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 1080987063388209204) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 6936741465019331723284) (lf 15638257831) (lf 15638257831)) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 7583703087) (lf 139651399532616) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192783) (lf 1062972117136277518) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773255855) (lf 9445795905419894161444) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182981059645284720644) (lf 12885450816) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772813353) (lf 8855446045267516456984) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385241) (lf 134154579509304) (lf 5973385241) (lf 5973385241)) (node (lf 64329148440629) (lf 7674647272159237783600) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 352291) (lf 123156241842228) (lf 352291) (lf 352291)) (node (lf 864793395251757214) (lf 9372026945722454507560) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1153045214564909264) (lf 8560136001704948105224) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70927023841345) (lf 9445795929609149972560) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 128104984289417) (lf 102265856147496) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595131529) (lf 1008906380411404342) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 936830091722686484) (lf 15638257865) (lf 15638257865)) (lf 3162419)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 7315365931) (lf 139649654702126) (lf 7315365931) (lf 7315365931)) (node (lf 1679437) (lf 9371873836529263165504) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 6494019616045590200356) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379454317793297612932) (lf 3482023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 32439284441139) (lf 139654083887216) (lf 32439284441139) (lf 32439284441139)) (node (lf 1080987069898670284) (lf 1004406082002976804) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 70926084186193) (lf 8707709970787567370278) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1677893641) (lf 17046683715) (lf 1677893641) (lf 1677893641)) (node (lf 12685107355) (lf 7822284265248361283614) (lf 12685107355) (lf 12685107355)) (node (lf 1007643) (lf 639585917635510280) (lf 1007643) (lf 1007643)) (node (lf 17248985321) (lf 9445777897618454413360) (lf 17248985321) (lf 17248985321))) (node (node (lf 88859811120682653817520134) (lf 1008918479804039244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441906352) (lf 8265069182209072152622) (lf 140750441906352) (lf 140750441906352)) (node (lf 8929278100447367282850) (lf 6494019603950962294798) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 3359055) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 113261912113206) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 9371954905720602493000) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 8781442902787499622436) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 8264898033328603856920) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406084) (lf 116009885696042) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363505) (lf 6936777505910978658346) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269907) (lf 1144021517937393688) (lf 1269907) (lf 1269907)) (node (lf 68723570860085) (lf 8264925063722461151272) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321749) (lf 6494001586253917896712) (lf 6510321749) (lf 6510321749)) (node (lf 17114816699) (lf 936852081955274808) (lf 17114816699) (lf 17114816699))) (node (node (lf 22542605918217) (lf 100065759117336) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 1008908577555300404) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 8781713106670514438158) (lf 15906676933) (lf 15906676933)) (lf 3277077))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971431) (lf 113262583201856) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532684431) (lf 950352988990685192) (lf 131405532684431) (lf 131405532684431)) (node (lf 110620845065368920025317422) (lf 7674692301558441803812) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 927837191354310790) (lf 13087653934) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1499191) (lf 8264961083723387158552) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 1044957720908464176) (lf 1728711) (lf 1728711)) (node (lf 9445818464106941382832) (lf 9445579735936314867754) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10551960965571011592206) (lf 1008901984982138926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341551) (lf 8855301938875533361192) (lf 17114341551) (lf 17114341551)) (node (lf 1843423) (lf 8560081958509419560968) (lf 1843423) (lf 1843423)) (node (lf 14093889002893577404510) (lf 8707800054874742849596) (lf 14093889002893577404510) (lf 14093889002893577404510))) (node (node (lf 57727649128457) (lf 105563719991326) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 1144046255204073524) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 792714902036152340) (lf 15503777959) (lf 15503777959)) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362477609) (lf 131955086458956) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192777) (lf 950356288330924052) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762365821102) (lf 6936741474914936373286) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295441557) (lf 13690830915) (lf 14295441557) (lf 14295441557)) (node (lf 31339772715033) (lf 9372026936926361485336) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272277) (lf 1004417078730031164) (lf 15101272277) (lf 15101272277)) (node (lf 13724936101521842143284) (lf 1044931877552980016) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1400995) (lf 139648916504628) (lf 1400995) (lf 1400995)) (node (lf 1144019870683611294) (lf 918829986595897390) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 106994141370981130044981282) (lf 7674728314962298044424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 70926889525345)) (node (node (lf 1044928033423917192) (lf 116559507521576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443769540) (lf 8855301948771138011194) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 7231970434992514236436) (lf 15638241481) (lf 15638241481)) (lf 3522869)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 7315365925) (lf 13422362676) (lf 7315365925) (lf 7315365925)) (node (lf 12249124497688531386436) (lf 9371900858127027437632) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444023324234301610) (lf 7674611236765148987428) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 3277173) (lf 2885804043) (lf 2885804043)) (node (lf 133603213631667) (lf 7822131139562495524888) (lf 133603213631667) (lf 133603213631667)) (node (lf 680003) (lf 1098994318561935396) (lf 680003) (lf 680003)) (node (lf 70926084153393) (lf 8781713119864653971494) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 84628054252196339615170568) (lf 878297595049787416) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001394393259) (lf 7822320294045380313118) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056413) (lf 6936642379230459625480) (lf 2056413) (lf 2056413)) (node (lf 140753999134952) (lf 9445804919216218685488) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 127005338443943) (lf 1080987066810892384) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 9371900848231422787630) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 8707628892800135020558) (lf 7047258181) (lf 7047258181)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 3539279) (lf 4630814725) (lf 4630814725)) (node (lf 97318524510375) (lf 12214829110) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465414) (lf 9371954907919625748556) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307833233612) (lf 6936777502612443775012) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9961593105864873598982) (lf 3473791) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 33538930286629) (lf 6715398552731947221016) (lf 33538930286629) (lf 33538930286629)) (node (lf 729159) (lf 950373881993625642) (lf 729159) (lf 729159)) (node (lf 132507057856689) (lf 936842186350592042) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671579275) (lf 92369915904040) (lf 10671579275) (lf 10671579275)) (node (lf 8389140541) (lf 819747494782468136) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 8560036922513145774088) (lf 8389369941) (lf 8389369941)) (node (lf 70926889558125) (lf 1098981670956531768) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 57727649128487) (lf 112160387203096) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 918839882200645684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 738671706507608084) (lf 15369543845) (lf 15369543845)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 11745419407) (lf 12885917760) (lf 11745419407) (lf 11745419407)) (node (lf 8781650092566125265038) (lf 936823494854443016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192090799) (lf 9002857874867945439268) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (node (lf 11437233557518980268054) (lf 8265006119719660945432) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 2023647) (lf 1098994319367241776) (lf 2023647) (lf 2023647)) (node (lf 7852679219) (lf 9445777894319919530026) (lf 7852679219) (lf 7852679219))) (node (node (lf 4362330137) (lf 1144021519413788718) (lf 4362330137) (lf 4362330137)) (node (lf 17114292407) (lf 8265060171711282511912) (lf 17114292407) (lf 17114292407)) (node (lf 1843297) (lf 846751500763332616) (lf 1843297) (lf 1843297)) (node (lf 17249067255) (lf 8781695117560772362300) (lf 17249067255) (lf 17249067255))) (node (node (lf 92919941079177) (lf 116558836432926) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 7527136373262611120182) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 801722101290909716) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195179))) (node (node (node (lf 9740205152083657170950) (lf 3309929) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11216124835161333678120) (lf 123159127523406) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 114912858317001) (lf 1153037513016737812) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 6936768496512700645414) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 14228414548) (lf 3691241495) (lf 3691241495)) (node (lf 35737953443865) (lf 7600815249972386922526) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101272265) (lf 1062972120223285308) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 7231970450385677025328) (lf 2023543) (lf 2023543))) (node (node (lf 6778429477) (lf 1008913531129298998) (lf 6778429477) (lf 6778429477)) (node (lf 70922862567481) (lf 7084369475098456277038) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876163) (lf 8781587002582412951560) (lf 1876163) (lf 1876163)) (lf 17249067249)) (node (node (lf 3959808043) (lf 139649252048936) (lf 3959808043) (lf 3959808043)) (node (lf 8560262142083443769480) (lf 8855446063959214129210) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789159081) (lf 9445579723841686962196) (lf 132506789159081) (lf 132506789159081)) (lf 3473719)))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 26941189349391) (lf 15033172020) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980293) (lf 1080969472007602240) (lf 13758980293) (lf 13758980293)) (node (lf 68727060930637) (lf 9002776810074652622884) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 1089973376418857106) (lf 6420223625954293252120) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728659) (lf 950352991003951142) (lf 1728659) (lf 1728659)) (node (lf 111225898279994892218925104) (lf 6936768498711723900970) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 972861642219094152) (lf 837759151089598488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16845856939) (lf 9371873817837565493278) (lf 16845856939) (lf 16845856939)) (node (lf 1728715) (lf 6493992579054663139336) (lf 1728715) (lf 1728715)) (node (lf 140753864818904) (lf 1062947375842525234) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 6715398561535624495238) (lf 1144037463741677664) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412161093) (lf 1080959576402952238) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 1062927584633225230) (lf 7852564549) (lf 7852564549)) (lf 3227913))) (node (node (node (lf 13221568645) (lf 3342673) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 113262180548666) (lf 11879702695) (lf 11879702695)) (node (lf 100949364644899552838074382) (lf 1008922873085821012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856929839) (lf 9445534696641506197540) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 96217938911367) (lf 10939990040) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864357) (lf 8264925054926368129048) (lf 64325255864357) (lf 64325255864357)) (node (lf 974919) (lf 1062972119015325738) (lf 974919) (lf 974919)) (node (lf 141303419314385) (lf 1098971775351849002) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1548443) (lf 1144006675268616232) (lf 1548443) (lf 1548443)) (node (lf 12953542839) (lf 1144006672784982056) (lf 12953542839) (lf 12953542839)) (node (lf 1843421) (lf 765686707202113544) (lf 1843421) (lf 1843421)) (node (lf 114852675792889672658419804) (lf 1071986461069115448) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31339370061861) (lf 131951596797976) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 1144019866924613684) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 9002749779680795328532) (lf 7449927719) (lf 7449927719)) (lf 3195173))) (node (node (node (lf 13355786375) (lf 3473761) (lf 13355786375) (lf 13355786375)) (node (lf 8781442908838841073806) (lf 116561655005256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412365) (lf 1004392886386851854) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735727) (lf 8707908128071660404772) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 12482797626) (lf 1220629) (lf 1220629)) (node (lf 12282388647) (lf 8265042148516679974936) (lf 12282388647) (lf 12282388647)) (node (lf 2023575) (lf 1098994319501459506) (lf 2023575) (lf 2023575)) (node (lf 16846315699) (lf 9445804915917683802154) (lf 16846315699) (lf 16846315699))) (node (node (lf 158336117096472) (lf 107214866432052) (lf 158336117096472) (lf 158336117096472)) (node (lf 12282355871) (lf 8855446054063609479208) (lf 12282355871) (lf 12282355871)) (node (lf 9445746397716005191888) (lf 1071931485487300616) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 9445881521099734106334) (lf 9445795918614033694780) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128104447402121) (lf 139648580960286) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 8265042165009354391606) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960348811304) (lf 9002812830075578630164) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3359023))) (node (node (node (lf 110512261111943) (lf 3211631) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607913) (lf 123159530176596) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178595529) (lf 1004396186398179364) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 801731996895559718) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282175639) (lf 15033983072) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 783713204902936606) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 1153037515701092412) (lf 14564270233) (lf 14564270233)) (node (lf 2089207) (lf 8781496952580097933360) (lf 2089207) (lf 2089207))) (node (node (lf 1026913085091496068) (lf 102265521143866) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 70922862534705) (lf 8855274920576303972398) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892547) (lf 6272631653468280750094) (lf 1892547) (lf 1892547)) (lf 141304358904001)) (node (node (lf 1053937981793255562) (lf 105564793733166) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7181295691) (lf 8855337980866691924032) (lf 7181295691) (lf 7181295691)) (node (lf 7449976939) (lf 6272640672762163413028) (lf 7449976939) (lf 7449976939)) (lf 3277113))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 7315267627) (lf 123156980039726) (lf 7315267627) (lf 7315267627)) (node (lf 13893197963) (lf 918839885421969472) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 8707610890496253411364) (lf 15906726091) (lf 15906726091))) (node (node (lf 756688309476966532) (lf 3408241) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1080969475564880040) (lf 15033401440) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 132506252353737) (lf 116009483042852) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186217) (lf 7231970444888118886438) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12282159239) (lf 1015875) (lf 12282159239) (lf 12282159239)) (node (lf 11585104750433446215706) (lf 7379562407478526738462) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 680011) (lf 1099008065611399276) (lf 680011) (lf 680011)) (node (lf 17249001717) (lf 9002947953457562779696) (lf 17249001717) (lf 17249001717))) (node (node (lf 88858040197222780681601030) (lf 105564056027200) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17248559293) (lf 9371810776238875213870) (lf 17248559293) (lf 17248559293)) (node (lf 1990851) (lf 7674593210272011567118) (lf 1990851) (lf 1990851)) (lf 1157564758318907584))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 105565330604086) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738501) (lf 918844283468480584) (lf 14832738501) (lf 14832738501)) (node (lf 110016824881924623630630988) (lf 7674638258362913259556) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1679499) (lf 3473789) (lf 1679499) (lf 1679499)) (node (lf 64325255864371) (lf 7527028270378879615000) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 950356289807319082) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 9002803834970951778346) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 1080971123154092056) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 6715398561528040243240) (lf 4362575931) (lf 4362575931)) (node (lf 2056347) (lf 8707601867903835865096) (lf 2056347) (lf 2056347)) (node (lf 8523833403) (lf 9445579740334361378866) (lf 8523833403) (lf 8523833403))) (node (node (lf 1384489) (lf 92369177608216) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 100063880069172) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 8781496933888400261134) (lf 15638241477) (lf 15638241477)) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221903) (lf 139650460008506) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967695) (lf 1144037459111149664) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 1098968476816965668) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927828394254614662) (lf 13087522846) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987297813) (lf 954846689523826712) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 950362887279837232) (lf 1777863) (lf 1777863)) (node (lf 9445818464107210014896) (lf 8707709972986590625834) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 120958896783508) (lf 864786790463569966) (lf 120958896783508) (lf 120958896783508)) (node (lf 12953510047) (lf 9371783751342576058408) (lf 12953510047) (lf 12953510047)) (node (lf 778319) (lf 792708304966385672) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 8781532987974186729532) (lf 2089087) (lf 2089087))) (node (node (lf 57727112224777) (lf 10603626526) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 123153624596532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 8707628896098669903892) (lf 16040911047) (lf 16040911047)) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622121) (lf 113263388508236) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395977) (lf 950349691261059092) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 9445804912619148918820) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268876947) (lf 13087801408) (lf 10268876947) (lf 10268876947)) (node (lf 31339772813337) (lf 1008889887736987672) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 134155384815672) (lf 6510288969) (lf 6510288969)) (node (lf 68727329300565) (lf 8707664940288851722288) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 417827) (lf 123158389325876) (lf 417827) (lf 417827)) (node (lf 1144019870952112302) (lf 1144006672785571880) (lf 1144019870952112302) (lf 1144019870952112302)) (node (lf 843877) (lf 8707709954294892953608) (lf 843877) (lf 843877)) (node (lf 70927023743073) (lf 9445831973799331790956) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 792726454291169416) (lf 105564391079976) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107668971721) (lf 9371954895824997842998) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257833) (lf 1062930883168108564) (lf 15638257833) (lf 15638257833)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 4094042149) (lf 12214255668) (lf 4094042149) (lf 4094042149)) (node (lf 59928820162629) (lf 8265096213702441074752) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 6567806592340562624548) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812294652502150) (lf 3391859) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 63225878470707) (lf 17046683772) (lf 63225878470707) (lf 63225878470707)) (node (lf 1080987069898670280) (lf 1044957720103157796) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084186161) (lf 8781496947082539794470) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3825410069) (lf 17047249022) (lf 3825410069) (lf 3825410069)) (node (lf 16845873339) (lf 8855301933377975222302) (lf 16845873339) (lf 16845873339)) (node (lf 104576584825608356753915930) (lf 6936615357632695353352) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443580633) (lf 8781713125362212110384) (lf 16443580633) (lf 16443580633))) (node (node (lf 88859811120685952352403462) (lf 1008919579315667022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565315) (lf 927837189072076846) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 765690005736996878) (lf 1876069) (lf 1876069)) (lf 3227907))) (node (node (node (lf 4630585349) (lf 3408207) (lf 4630585349) (lf 4630585349)) (node (lf 11142049619144025096206) (lf 116560447045686) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1695823) (lf 1144024264971616328) (lf 1695823) (lf 1695823)) (node (lf 131957302051044) (lf 9002803831672416895012) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 43433863667727) (lf 3383707) (lf 43433863667727) (lf 43433863667727)) (node (lf 29140480991253) (lf 756688308603781144) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 950362886877184042) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507191877809) (lf 8707664936990316838954) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269899) (lf 107212987334686) (lf 1269899) (lf 1269899)) (node (lf 8389107771) (lf 8855220874082240544808) (lf 8389107771) (lf 8389107771)) (node (lf 6510321741) (lf 747672308692598792) (lf 6510321741) (lf 6510321741)) (node (lf 16846315707) (lf 1044938474622779448) (lf 16846315707) (lf 16846315707))) (node (node (lf 57727112241189) (lf 102264782405656) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 102262903357492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 6272631656766815633428) (lf 15906676901) (lf 15906676901)) (lf 3293461))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (node (lf 11745452175) (lf 116561118134336) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092566125297862) (lf 1004399483054063624) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361574202983892762670) (lf 8560136017098110894116) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7600842271574514024582) (lf 1335348) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339772796967) (lf 8264979098121896673304) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023635) (lf 1062965522348212272) (lf 2023635) (lf 2023635)) (node (lf 9445818463007429755056) (lf 9445615764733333897258) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671579279) (lf 95668451377198) (lf 10671579279) (lf 10671579279)) (node (lf 17114341535) (lf 864783495753891880) (lf 17114341535) (lf 17114341535)) (node (lf 1827023) (lf 8707655911099364409352) (lf 1827023) (lf 1827023)) (node (lf 14093889002893308969054) (lf 8781587031169715273788) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 57728185999369) (lf 109961766567966) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 139646433460276) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 6936768486617095995412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326247))) (node (node (node (lf 9740061028098481635332) (lf 3211625) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7583703081) (lf 13691224140) (lf 7583703081) (lf 7583703081)) (node (lf 101553901350691461298487368) (lf 122605479067668) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9372026984762097385646) (lf 8707628905994274553894) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14295408773) (lf 13691805772) (lf 14295408773) (lf 14295408773)) (node (lf 35737953542185) (lf 1143997876692549656) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564368585) (lf 1044951124644003900) (lf 14564368585) (lf 14564368585)) (node (lf 16443662549) (lf 1062946276330897456) (lf 16443662549) (lf 16443662549))) (node (node (lf 1466531) (lf 139651063988276) (lf 1466531) (lf 1466531)) (node (lf 1144016572148727966) (lf 1008901980485484590) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 1892581) (lf 8781532959386884407304) (lf 1892581) (lf 1892581)) (lf 70926889525313)) (node (node (lf 1044931881915957384) (lf 123156577386536) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7969930299079227113608) (lf 864793391358541882) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241449) (lf 7674692292762348781588) (lf 15638241449) (lf 15638241449)) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 1351139265865973802) (lf 13690830900) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 12249124504285802504266) (lf 8855446067257749012544) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1941613) (lf 8560054952304818077732) (lf 1941613) (lf 1941613))) (node (node (lf 1171595) (lf 3252619) (lf 1171595) (lf 1171595)) (node (lf 837769598262853778) (lf 8264852997332330070040) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1745107) (lf 1099000915631702052) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 9445795906519405789222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84122774184073) (lf 89620398637080) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824107) (lf 900806795214782494) (lf 12550824107) (lf 12550824107)) (node (lf 1810587) (lf 7674512142180183867400) (lf 1810587) (lf 1810587)) (node (lf 140753999134936) (lf 9445831940813982957616) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 127005875314855) (lf 1080987068958376032) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 8855446057362144362542) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 6936768483318561112078) (lf 7047258149) (lf 7047258149)) (lf 3449251))) (node (node (node (lf 1122437) (lf 3211601) (lf 1122437) (lf 1122437)) (node (lf 11879702699) (lf 139650191573046) (lf 11879702699) (lf 11879702699)) (node (lf 100948774286038799349235726) (lf 1080976069077368908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131957302001868) (lf 7674647265562168016932) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 96217938911371) (lf 3506559) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538930286613) (lf 7084333434206809341976) (lf 33538930286613) (lf 33538930286613)) (node (lf 974937) (lf 1004417077522071594) (lf 974937) (lf 974937)) (node (lf 141303419347153) (lf 1044928579018096682) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12550660251) (lf 819747502097350696) (lf 12550660251) (lf 12550660251)) (node (lf 8389107765) (lf 837761893560385576) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 8707610875103090622472) (lf 8389369933) (lf 8389369933)) (node (lf 70926889558077) (lf 1153024867290284088) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 31338833174537) (lf 113259898847256) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 954868679756480564) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 6936714443421567451156) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490079))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 16040452263) (lf 139650862661696) (lf 16040452263) (lf 16040452263)) (node (lf 8781650092016033906830) (lf 950373879711924232) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 9445579732637779984420) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968695334) (lf 8855301930079440338968) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1826967) (lf 1153037514895786032) (lf 1826967) (lf 1826967)) (node (lf 111830139851395719213236274) (lf 8781713122063677227050) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 6509813785) (lf 100066497314868) (lf 6509813785) (lf 6509813785)) (node (lf 12550791327) (lf 8855364989270316662824) (lf 12550791327) (lf 12550791327)) (node (lf 8657838161) (lf 936823494652919816) (lf 8657838161) (lf 8657838161)) (node (lf 17249067247) (lf 9445777904215524180028) (lf 17249067247) (lf 17249067247))) (node (node (lf 128104447402149) (lf 123155906297886) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 7600923349557583544374) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960349040680) (lf 6936777493816350752788) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326251))) (node (node (node (lf 9740205152083657170948) (lf 3342697) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 106114751783081) (lf 131955220676686) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709085573325) (lf 1153044110086504468) (lf 123709085573325) (lf 123709085573325)) (node (lf 70926084202605) (lf 8560081975002093977638) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893331) (lf 14228676692) (lf 10268893331) (lf 10268893331)) (node (lf 94298575369917379513745432) (lf 8855193846986918133790) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1843417) (lf 1071972722408276028) (lf 1843417) (lf 1843417)) (node (lf 8523800691) (lf 7674692308155511570480) (lf 8523800691) (lf 8523800691))) (node (node (lf 88255274414891845003001860) (lf 100066497888310) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575921) (lf 8264961095818015064110) (lf 4362575921) (lf 4362575921)) (node (lf 1876131) (lf 9002947931467330224136) (lf 1876131) (lf 1876131)) (lf 17249067233)) (node (node (lf 90068884532267569981440010) (lf 11677368366) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443753096) (lf 9371954898024021098554) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638012073) (lf 9445615752638705991700) (lf 15638012073) (lf 15638012073)) (lf 3522871)))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 61026184060971) (lf 16107044916) (lf 61026184060971) (lf 61026184060971)) (node (lf 15906480331) (lf 9372026958916594040896) (lf 15906480331) (lf 15906480331)) (node (lf 8389533805) (lf 9445498667844487168036) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403045515) (lf 3375485) (lf 10403045515) (lf 10403045515)) (node (lf 8929061901273685835922) (lf 756688303771942936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 1004399485067329574) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 7674638261661448142890) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118757524684948) (lf 900827138058944536) (lf 118757524684948) (lf 118757524684948)) (node (lf 102816351084699) (lf 8265096195010743402526) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056403) (lf 738665109437841416) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 1098976173398360114) (lf 2056315) (lf 2056315))) (node (node (lf 8486322024707362447522) (lf 131952335093872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 9372026949020989390894) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 7231970431693979353102) (lf 7852564517) (lf 7852564517)) (lf 3293449))) (node (node (node (lf 1220741) (lf 3375445) (lf 1220741) (lf 1220741)) (node (lf 97318524477583) (lf 116560715481146) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 9371954912317672259668) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574799) (lf 846766893926121508) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955783) (lf 10201096216) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325255864341) (lf 8855220865286147522584) (lf 64325255864341) (lf 64325255864341)) (node (lf 974871) (lf 1071972721200316458) (lf 974871) (lf 974871)) (node (lf 141303419314353) (lf 1153014971685601322) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1548437) (lf 95668450787374) (lf 1548437) (lf 1548437)) (node (lf 12953542831) (lf 7084369471799921393704) (lf 12953542831) (lf 12953542831)) (node (lf 14832804045) (lf 6936741458422261956616) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658419772) (lf 1099008059235991608) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 26940786647049) (lf 10201563160) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 1144024264971190324) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 9445471637450629873684) (lf 16040927463) (lf 16040927463)) (lf 3227941))) (node (node (node (lf 10134610055) (lf 3490145) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 950352989393338382) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191861423) (lf 8781695104366632828964) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46732801155093) (lf 13087752250) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282290327) (lf 8855355973274968883224) (lf 12282290327) (lf 12282290327)) (node (lf 9076798002143725928598) (lf 1153044112099770418) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9224480056519836713138) (lf 9445831937515448074282) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 158336117375006) (lf 105564055535668) (lf 158336117375006) (lf 158336117375006)) (node (lf 17114259631) (lf 1008898683830009896) (lf 17114259631) (lf 17114259631)) (node (lf 1013431976714764496) (lf 1152996279987929096) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2105473) (lf 9445804925813288452156) (lf 2105473) (lf 2105473))) (node (node (lf 97318121808009) (lf 95668786282536) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 8265060179407863906358) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282160193960214593576) (lf 9445534687845413175316) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3457327))) (node (node (node (lf 92919001325701) (lf 3244399) (lf 92919001325701) (lf 92919001325701)) (node (lf 105564995961000) (lf 131955623329876) (lf 105564995961000) (lf 105564995961000)) (node (lf 132506252353743) (lf 950356289404665892) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913457) (lf 846767993437749286) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 16107462768) (lf 10671546515) (lf 10671546515)) (node (lf 33539064487979) (lf 864777994169122846) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777817) (lf 1153024867290570812) (lf 1777817) (lf 1777817)) (node (lf 2023655) (lf 9002857881465015205936) (lf 2023655) (lf 2023655))) (node (node (lf 1026913085091496068) (lf 927847081589628992) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8657575993) (lf 7600923345159537033262) (lf 8657575993) (lf 8657575993)) (node (lf 1892515) (lf 6936714440123032567822) (lf 1892515) (lf 1892515)) (lf 17248952545)) (node (node (lf 1053944578863022218) (lf 109962840309806) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893214411) (lf 900825486912454720) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 6494001601647080685604) (lf 7315742763) (lf 7315742763)) (lf 3309881))))))
set_option maxRecDepth 524288 in
private def p31502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3df26bbc38b0675345e6ab80d31a460aec15e8d171aee1e460b787909f9b08fc2e281db0f293f2e06b829782de0a5a7e4c9f113de1db44f94fc78b7e19a27e1c53909613f0627d85f70e313e3e0508f8e9f57026c0554f9382de1b6c14d481d90ae20727c7c23903f93db63c687ba9ed715cc2c086349aeb107c21585289ae710742944d71841208546a18d7301c7026c0714d6d8b8216326a9c3c1004d35060b785790b02069400b829e9a67005400e81a50af60a7a1fbc16f01a6348c10182111a8635cc04d83f69a2313bc26f4c598d3e17e262bc067034531562e684de912b011c7c9471d812e031238ac71509921c72449c7e310e3225c43848918c0618ba439c5810cd120c6125806103fa15e40d247ff8c1218ba3c5c78b00111fee0a880c481a7034c6a582810b5e35cc1098d63040e350c2b8816901360c2c0ff47f98cfe175a327c64f04e90ed61ca8429076916761c7859d09420e8a3f2c1691ed51f5644d87e48f9716bc0bfc16902fd1ebe1ca83b48f57019c26f47978b7e17e23cac06103411e4e0ce819f002a15e4100417b82d205ea3c8c0d71f751e3644d87c68f1305a42d9804102fd038607087c68e6f1e443e545c7872e018c22685c7078d1bb631686eb8c0a181c2944143828614a2327c7c711361f821fbc31101c503863c4886d0bad034e0b48d571eda345c06982bf01c10f4644e87d481a7034c1e5c1d302f105f60e98169046a0bec0be856f0ae23f0217dc00b001a06842bc81fc82f305a4020817881c335dc2d980e0830305a40c040d381a635dc169c5b3050305a4070c0410301034e699816901c2034c6b881e10dd5034e0698d53059a355c1698d6302c616ec0dc82810e761cdc6b98d790b5e0e2435c862f0bf6180c3048d751a8608a41688d11012a1ed43e4878d0faa0cbc0fb42d184860a12140cd57037216ec2c98f6d1a2e0a042ed83c905f61bb444887890f8e0b42169c1691f550b466ab85931eda345c0dc85bb0502176c1e482fb0dda22543c9881b0bae0b4c16886e118b231541fb86d31ada0e3c01983d107960e8c260884f0f2e20c4459864f0c4235ca369c395009216d41d8464f90f6219433985bb0b26058c62c85af0c6217ec30186090ada35d46a18d410da619ec3da874b0c9e0fec21b43f79eda345c20683f71ada0e3c01983a287ef3db462b8395009216d41d9853f09e212c217dc49f094235b417cc395009216d41d942818b263db468b816910de1e3444986ed09420a02071c60903fd03866998f6d1a2e03840d381e11ae2164c2dd80e3093e12846b68395009216d41d983c90bb621cc3c987fd05f5038e699816901c60a066b680491f1d038e07081e11ae216ec2c981a702c63db468b8033050219cc2eb886d10de1e243c687c70f560fdc00380e285033db468b803307360e3c07081e11ae216ec2c981a702c60a043c487c703120bec3fd87fd0f1a1e4c40b889310e60e8437682f90bad0bee17d8d5685f30be430f8d7285f316bc31786030c123502140c38f0b26205443688910746175c376840d050103867b68d171aae3ed46b6838f0b3a00cc25087d31ae216ec0dc87f90dda03843e38789102a21b41d185d7081a19cc140c61d0c6635ca070cd57037216ec0b18d1703120fdc10c8007050219cc2eb886f0f1a1eac7b780e08503345c6ab828106e20be47b787ff01c21e543d747f9837216ec0b1889111261e243c687c70ff621bc0c482f90bae08641b8867305011f4e0b486eb8b5205ea36ac89b0fa5034e0b18f6d1a2e355c06986d5059e0a4c3f2878911221fe47da8d6d0b3a128437547f99aae0b3c0b186d51eda345c06982930fca1e243fc81a705f73dbc17d4f6d82d201147b68d730b5e06027b6cf6d1f86350a7e2c4f302453f0e09f820d1ac53db60b48f6d013608dc0fe4fc1834200540fe4fbf89de3ef62a084b09033225c40c4fbb8db60a727dcc23703f13ede0b481789f6b05a402485b502f91efe44b87be9f67184c05281fe9f63182431a48698f2221a42b64faf8c1e07f27d5c309052e0a640078573030118de29c84ed0abd18ce31985710c6d1ed60b28055044e062a066c8af0f69032e06580150199116e7d78fab08d2116c53b4faf9f56298422f8a5a9f5b05bc096813105393eae5338a6d08c629627d4c0510b76062a7d3c0a50a5135be0508609040135066a082291aea0f346b74d419a860f346a04fa58d860a1a7d1c54d092e13b426f4d25836a06a46924fa18a9a13dc3bf85609f3f04ac0a94f9d8a9e3e127cdc16302c205946fe475b8eb619b27ccc61103f93e5e1908f958e621cbc2c643f78b7606321f8c3f7098e0fc27c9c395095616c41da4f9182d23e3e2da81808c17183430585289f1b04b40978026908313f409145df90b6177645188408acf177c2b385dc9f17228c42d4f89880e115a7c3c54f077a0ffc23a84509f0b0ef422a4f83877a153423d84509f030ffc2164f7f9a5a351c0dc8d4c8cdf183c100466d8cde15e43364f7d89fe048a41bc7b710c222da092c1f903fa04c430886130a51046e09284cb023511ce1e7839f08e6205c44e88369ef716e4300864c9ef309640d24f7785c60a3416c4f7589b2132404283f29ee70a3419282c89ee319f433c8f529edf345c0878d568133026404e85289edb16142b88f6b808a06027b4c0d70535) (ReplayFast.packedGroup 6 0xeac256488d89b20fb2080c101004d220e2088435105a2092239c38f08e504960b6812491031be416d487b8eea316243cc0411f2121de1718f7290d70b1482c486788fa40623c9c16d0f2520c60b6883090c3181431748138366349217dc1bb1f510a4e0b682fa830f058c0c3429182d63de20b3c167052507de0b382908317058c0c5418f82c6063a0c4c163031105960b281f6873f0e3c1cf43a1871e0e821d1c38f074510de2a38436894f124c25344a38926128a2acc5450ab11d2e2a4874a829b152c0a6474d8a921d323a4c5490e911d462a48750887b151c21e443b8a8e10ea21ac547086910e62a3843882ef05840bb48079026201a3f6c8130fd92136430884c8013225c004479d912e1e72428c89d10a11e2e44e878a902f227440b47bd913a1ef2432c89d10f120a644688288fb722343ed47d1911a1f42260c89909811fa644c87e88daf228c36b484f9146213a413c8a3104d1f6645187d88a1f22bc2874801915e20023eec8af0fb92026404888290af202443b483d901220f240fc809103d20ee42b883a8f73215c3dc47a990ae1ea23cfc8570f3d1ff644087fc8f5b22043d6456d913615b242ac89b10f51e8e44d87a28daf223c36b456d90ca15b2429c86b0ad92146433856c8a1f214c287484f90aa143a260c84f0981213642884c08f1f213426040098f1e002283ac5bb031b058c0c650278a8a409a839c31703f616040fc9071803a0a723a7c5490e9d413627f904c9f0b11f47c24f83892e3e0a2cec0330b3935c60b58d709f1f05b47c7479582d61e52126c16d04993e7e2a98f9e9adf05b46b74fbb82de3eea7ccc16d1f313e262a78f888cdf05b433743b3872a0eca36fc49b0dbd036e24e80da834705ac0d141a582d606920fcc16d03f1158e2a685628abf15342af455d8a9a15720d0c16b0341067e0b5819e833b05ac0ce44b3892e12ca257c497095d102e1cc840a875f0e541d743b1872a0ec2228c54f08a115962a68564878f0e5c1e3420182da08020fdc16d03f507fe0b681fe83fb05b40fe44538a9e114a227c54f089d11562a7845488af153c22b475d8aa21d7214ec16f05390a7e0b7829e853705bc14d429982de0a627b4c16f1ed1054e2a98152911313d444440e382da038a7e6c16b1f993ece0b68fb2a0df009c7f880f70239158629e854d09ea1582836c75f1fdd41ae2a684f70ac141a628a8146a0cf11ac30e8f64a0cb005c07850638be21c4a830c037010d417e26e811ea0bb153c1de84dea0b71d7c3a387210f0e1d042f886e10e31416615f82c71c7d41561ef84de99ab128466a48898a9a4152243c54d09f61dfc24348239112208a415c8611055415e42388a8890f121c2b250558a7612042af505390220e0a828cfd907053e1632f8f84915b22bc2a488ad0e95413e3938ff8a09b1c0438d4f858aa6030c7c244a589261292825c3fb082d41262a6856087b30ee41ec488991322222823c6fd0e2d41162d1858ca0330ef480c484790c2211a69cc54d09f21582694cd7b1a5206bc69c482d915e20b2800c16d2001410e7ff88849edf125c7b7488b911a222a820c4cb09ba1c5a7bfce77039e3dfa81fc06b07e90b6e0c282daa07b11f47ce503b916a1f7e44687dea0732284406503787fe14a281ac32d0e8140ce07680fd09e6047a818c44701953efe24b8fbea05f13f408f47f1860a1fc4401c8a3100540b63908ff8a05700dc05547ef915e1fba7fdc5411ff5212e457884b09813ef624b8fbc9023204c4085029916a20ce4468832a01b1524806502789ce11b42ac5025893614a2811c5c50bf1408604c80269fdf153427b8feea03f1c0438b4fc3892e3f0a80ec2d90fe722643f947b191321ec280dc6ff0df616327eccfd91159406632d844ea02f1cac394858ca02b08ac77e44b1892e14fc2584fdd892e12c242fc5a30c5d12b624b84ac8123218442f408f811e002c0484c598bd23f72331c5bf0b463162330c6610cc61632809c5a50de5404639183290e81403e27f811ea01b19043a6500b85ce0b62804c123012e015c7f8500789fe3f6a802c53d028d1fde40987f69faf0ccc7eb500389f617c438d4fe98a9a13dc7f450018c1207f27ffc8af11593ff62f886ce9ff703b40a34ff98a921be43a54ff78a0a1d027fac5f10d993fce37c8fe29fe303ac07380269fdf14f42b04fed877a0fd2450c8a31141210e4218741113222927f5c28d05913fa629e87830ac13f9e27f8fde9fcb22644214fe38a921c843b28fd70e963f8645088a311613f7e07c811e9f173e2c4504fdd8dfa15442f0858d0e5619443ae4fdb81fa047a3dbc8610f6d3f66457880a9faf1d947e8c7210e81102620485288c6f153431b4faf89e21c5a7c1c4ef0a8212ba7b7c53f074a12ba6bcc4071f05093604d824d1f5d35de03887c78f8e226c3cc4c578c1e19a22e6c16b0b9a315a62ac6ff18a903662c0858501b20a723d9c8610f65352e0b68d769a4716ac352862e9a2f09ec19d43f7827a35d2069cd171a96034c691820f07ee358a6bbc09b03fd35c62e28fd09aaf16ac31a4d438cf6175a051c0a30a51345e0b78d431a2e35c46b183851aae35dc09f8d791ede046c1bf8ac29f73026c7dc4d3382de34ca6a1c0d31a460c5c1848d430412358a7eac4fb09bd3f4e2c0862e9fa301840d24d7181a635c46914fcf81fa)) (q (ReplayFast.packedGroup 6 0x682623c7730ed21dbc623418d80a206328fdc54f0aa6025c8f351f98cfe47de2dc85d8a3eb015411691ee8f1f016c01346d78dae1e3a8f9c5bf0a9e1544301869f0ccd47c6089806ea3df16f40c5466f814219ba8f6c18b23d717648f4c8570f9d479e02b80c6a3cb270c8f1c9ef02ae269a8f0c5c90f290b5e27f871a85ab0adc15d8e54822f0b5c25f82d4811b13ec27f808c8213045c08451df8142092c0fe51dd80ce018422851db80e2207c3d04dd5a3b637541608e32a3b70aac1548db4a3b3191c3a644378772118421b4f1b8c86119421c4ad382ae05645694e3789f2047a710c4dd0eba172412b82df034936e66dc8de51c820abc78d4dd985760a947104db99b72376415d8e369b730a8c1528db8a3af475c15d82a51c71475e72282af1e394756301862ca0cf1db483346578cae0f0c22751d38a7e0ffc23c862b075610b28e8c3e50b4e00f41d9484589c621128e7c5a30b561c4a8e6c4e708c215628e5c5310ab14726393900ca38f119431f84b50e9212dc25e8559219a10d225ac8b5116e20cc0488435096a15628d9c23b03f934b607684ae9a3334b40e081b5039a3462696d1b3038e06bc69651b3a36634728e2d1c51d8a393c1018ef8a38b4714102820f1c2d471671482091d41470e307912aa383196c24486cea37f0f241cf51bd81ae0a7a4c7c1af036a38924c4c9971312118c4c7455d88ee15728d8ca41135e055c4e54e2f83ea46c270ece1d1cc6081c71751bb856237ea8dcc23b236d2eb65b781f5175946de30781faa36b01fc03c8026a36706ec6ff51b184c23832773c1df1f6d3abe75791b11dce080c71c51b1840e082c7104eaf9d5e3a641088e0ea35f46bc8d88e3b057e36ca8d8c2bd057637728d7cf1f1baa0b1c71951ad8b5e05ea148c5c9052146ae29c84ed209146a64de846b1369469e2fa913aa34b14bc2ac51a38a5e11ac2ac51a18a5e119c2ac519f817e02e4013519d808a0124257519b8a8212b28ccc61f0c422f028aad15510b5465e2a0913ea32b142421a51938bea0fd28c8cc550349463e26d810308a2463620380269edf13bc7b7518b89de0fd28c4c03f008612ba8c3cd3b021a37028c2c5a303d5460e020914ca3031c8c3a0517f812e03228bec8570f8945ee0958543028d45e63939136a2ef132c26d83f2a2eb0ab416c4fa982663ea28b9c12b028d45c62ec807122df1e7c43a516d888e12328b5c3fb087142160819084a2d300dc854513d8a7644f28b3c7230c3a1d0a8b2c12d028d44fe0988339028d2116299839d10890b26253913f0591458e3128742a2c344fc7f5515f840608441078ec6a2bb08241058efa821303540845065801641928adc04522b316cc0c045c3801a007407843e787ce0f6c26f45c18b86170426f51578a5a129a56ec4e109ca138c56e5155904e105a8a9c28d146145460ab89aaa29f08241078ea8a26f44dc2ac514d8b5e06028a5c5530aa20dba8a4c03f01ae03c28a3c39d0949415e82b8fd0a28b02442ac51438db63da22b1c47f0ac5450601f80f08fef1fdc45c513f908e1faa89ec4850ac53fae1968feaa03b1be480e88b2a2770ef423e83f49f07021407e884087530ea40778f82a2731c0488e5137915a216289ac4fb0be20fb2899c00d011144c627b901ea11b138c8464831814220c2897c5d104be1a72896c5f7092144ae04d81fca253197c893c47908a5449602d9060a2470a6c890c01d001e02aa88fc3990a5144763c09002a237196c22751198dd240d288bd0170eb944562d591138c061632888c779208d40d63919034a21f17dc38d510d837e3bca885c4f9220144262d683b0a20f04d405c8152a20b02b40a95103878e137a880c53d209143fe01b90b2908b128c4228418a1fb1c8c28750fb81ea40b437c90f9898222ca87bc305100f201c45550f581f6022a879c3bd089d43c607e8122a1df01e407d811ca1db01e407d90d2a1d7010c1d750e989fe417c87150e7808643962d883b2a1c713fc870c5f30e35421e29684e108ce0e7484350df8be61c5286ec0b7017a009a148c0610521436e2a18f8d028d3e0623c8f80a1b31dd486bc6fd0e351b7e37e875c852b0a5436f50d58bde1632869c4ff024116d62da87aea1a303e47cf50cf89ba048a866c83310b9432e07c8122a193142420b50c781f641ba862c3bd0919430e02d81e8a183125c29484af0086107485050bf80860ec285ed0570e7942ee4138418a173152407986f9109a22dc3a450b7886a40a43a450b5817e3e7a859c097015542c623e909aa15f015c7cf50ad8a6a037c37484a6a15717dc2f783b0a153015c04450a787e6429626c871aa14714243a450a1813202aa84fc4050ca6113a84ec03701560054044509b877a114284cc0a7004d425e2d58718a12b16ac3175093880214a2848c4f70efe1592080c1070201423e27b877f0ab9177e2ef84a2a11b0e742528411108b20a4422508b88764226814874ca10f12942ee885b0ab1421607f8026a1071c843a5508182a604dc1b3507f8b620ec283ec75f0e2941ee1ff844ea0f30ee421d507789ee416629e855ea0330fec21b4fa981fe036a7c8c5a707613de62fa83f09ee70fec21a43d78e320e6c2e883d69a4b1c040d24c598c821d3a457c7212019228e3808718913b0ef41f6489b807200f42574899820e225e02e84de911f) (ReplayFast.packedGroup 6 0xe642038ff0a5f3079c6b881f0a5ef04bc29080fd253a4aa444c8ff09d2715f41cb858307323a4a97ac00b01554bce04b8cdf80ae03122dacc9b18ee0abc66f4049809216d2978c6a30eb94bbe0fa862124854bb62b885730e654bae06b829ca5d30f1424546d3a2b61b4c69452e7833a067c0328c54a5cb13b47e1907f21a93e461f1889b0761344609c852888330f046884415882a140420c43e187c23e42971c6d90e654b861e0807d07e54b7e02b8086968f1c8c3908b46a3af043c6f84de78b62010c3d74ddba3ae379c6dd82a31bb52fde391872117ed4b762628528a5b716ac2d684b2a1fb15cc2c0862c959f0cbc567454b8a9643f296cc3fb08ba191c25a874ea5af18240fd52d588ba469295dc5b302fd3efe2a08fbf25754b4e7668ea9041e387a968c3c508ad4b3e2a08528a59b3b9c72b52cb90b614244138412a593144c2928146a187430c0f852c783ea3b32961c7232585430e8618088a383470436352c588ce28a2961c32f22c54a0e23e9282a18b0fcc86283f0a5831c8489b52bf80b6022a2efc467073a177c2ac52bd88a6115c1de8490a5771b4c25952b988ce298293dc4f324f54ade19592b583ea0c1a959c0ed254a226c08e52b1870640e439f50c980160034062474b84e6269a281c885110e3ffc413874b0a064322957c0e901de009a897c1e7225e07b2956d141028d4aae715915d1d4536066d28d8104123652954c3970932137a953ca4f215a284a952cd2d09e641fc93d50c78996431a70ece1d254a08441018ed8a54b3c441058ea6a54703dc06d52a189864a7e268811ea0bf132482f406981f601a294ec16f02d60b8294dc4cf09364a6614e82e0a52f4a5c1b9837b1e014a5e77983771e6d49f62a084f324f94a5602b9293806e022a948c15913b54a3e4ea928d82b229f2945ca1d251305644e3528788d6117c53a52859162200c1824077892614cc427407580ea000403b52838cbe43ca8b5c63f0e9e40a48b550fd825243f2940c0bb1f1149fe07d807b023949f6696927b0b6246241d8527b81da3ef293cc32724ef09c41c144f589ea11ec2af5275898e157a8a3c533228d49ce4d2927182b226ea900c16b2401471e3b391c6a2cf14dc8b3526f8df23162936c0ff02a50b5615f82d4a2bb080c8ae52698ec222ba91fc55124d146ce296923e8a1b16c428643038e420c0a892c1d92249157629d855c9c430194710410980b20422307c60f23653b9e01d8ee6a2631e0c89850ad89ca42b2433c55110cd3ee60b68fb8a1ab13b486a4e3781fa38da8cac63f232a1d328c6c45508a60f148c6485da04e11b442e888b0d39344624b8d1091070fec441526b826e054a934c499072e13fc37e84dea4cf1c9c8e352658652459a782ced11e0a08147a64f3f9e7e499415c82c31c8949967988f5b057a394279fcf3f1cc60ad47ad5263851a46ba421c6e9108545168a288a89087210c253519b89e2466a704cd2d0b0e15d43794d2d8a8234b2694c4ed0a7212b268ccd191a5206ec0e38e08a4c31e0c27b853b2091497e37e877905ad49763998528a4b71bcc888c4ff222149468d78de9054636f2749c66908ad397e0ef817e9af723f40ab88c092ab190c31f89549a3335ec74981ad1cbd204e68c9251102638140df8d34a4b30e541cb84fd07e545de8bb8840a4af09f42f981ee86370c6c2945255a4a63ae41088e9aa4a7080c1058eeea48b09f41c647058e0a4912696c4f31a59494668c8d4d1c5206b473b5135872a0e5c89a524f83c21f4a926c4f124971504257524989e212ba923c4ff09320e5c380924581fa137a921c2651d45208e1058d4b1d610f6623183d910461a72920c7750dbd47568ea862d0c0a1d7291fc4e10ab142f629a90bd094d48be23e889ca1ab14e4257450d89560eca181c7651ff10c06181850d06011d162f390d48e7f1cfc28187449963187c34d4c81876610b263ecc81245e32c41078c7ca45f08149174c81999232041048ca8a003026c800833f01c5316e62d8cc8a45b002c00a80aa99a348b491f820f042a334291fcc810426324a1dac0430b5a0ed232ac6590caa16324a8c36b03220b82067c54f0aa6002c00680ce929f253c4a8858ca47b3064588815715b148ee6858d01042a326a91cc09b200132f665e8cb1041633d265ec209042a32f291bc1ab19190bee0b182faa46b314c64681ad1949313e02d80869897312c62752338af207f28bed17d0bad48c60b681ff0b06009a917c203191948b667a8cc904223232915c09b03f133661018cd8a45317140cf52278be61e1a912c5a903c6488e01d817ea43f077490f522190aa21b2666c1e50d820a22624cc490ed6310a647c43314ed316e62981bf1919312e6258c5b037e323a625c1c1189533162e481a2989f320462781c7199932862e281a2993f016c02b825c98f331e46628c810356327a63cd22118f206f46505221836206a4644521f8b8a487602d81a2989707346254b8f8c7e2e3a90dc5c9033d4866030819ca42f2e7c3b18761172d48562198f7aa4271dc43b28b9aa4232e043b18b86a41f323466481a91949483601c808aa4031714900520b80b60682904c05b0339481e02d92058b8a0682595c6410c7e2caa5abcb2f0c8e2d5a7b6cf6d23e9480e26a855109ae154c170836ca403068400d858ca3ff01448f751fd8b92))) (q (q (ReplayFast.packedGroup 6 0x37de01a80311bed37b62ab8a50806700cc01880351bd900ce6db80331c954ffe2cf82c7006205da9fec59702ed4fee0d58176a7f31d949bf53f789fa354c013807b07dd158e3c28562a32b3ffc416863f23294fd602b917e8827209c20950f5823e43d408d4f91a4f634b42d880ed0a8213cc08d8f910c6d465e0769196a2d7117c8b553f3949627440ac8a6aa7e34fc415d82af1e414fc66f582a31bbd4a2e9458a12a18b4f8c8628490a2a729048a98a1ca7df49cc4d853eda7da4fbc6df82ab1c794fbe16082a91bbd4fb672b8df5055e3c9a9f5cd6b07a63d229f4c021002602aa9f3c01f002202aa9f2c5b1217d4f8e27d84f709214f8601a88170c420e7a9efc40508ad4f7600b801d01914f6e34b93d987aa29829ebc32d2715312e973819f0b8a312a9eac0a104014f4e0f881e900b606927b1c8a9012246ca4abc95912ae43745b44f0d814207e2784cf631e1a19f47844f638d0a19fc7b153d18db60a62209c39d08254f3e2c885bb07aa1a242ec53cd8b2a0bec9e5c39f2793205c3e453a78b421ef440b93a702ed4f1e02b8089001a03229e2c4ef23114f0e30881fe9e3f4f0c71d8f25056a3c7a9e1d3c31caa0a8c79a53c385420aa472353c18aa604ac88f53bf85ca06141468e7ca77b481c1b74439905a3ffc21c53bb825642cc0a94233830a08ca986cfff105a191c9868748a77313dc2b253b7889e114c1e280c4a76b13fc38b53b3a4921bca9d8c0550442062a721ce231c8606d470053af9b6a0acc723510398aa440a0fdc61103f54eb636c92ed0de5227623a889c9e831be43b591369bf737ec7a082bb1cd1428e24b849b0de510e621d8439097a428a9d5c6fd1f42424428a86af0eb940a63a7902908794ea6396875ca74f037c1d053a5801e003418893a383fe160414e53a187a60e7a6f4cde11bd20b0c6da520789fe03f47e790070e02413480f879103ca481c170539f89ee1ddc824539d8dfa1dd4871539b908612dc7f153998c2607f299ec4f70eee4402620cb850eda2e0a060c0c125a117b607e8701253917962f685e5202d304e609876b0ee23102609cc130ec630525ffcbff0ec61dc4600527f8032007c062526d8a621db48e9488f8de213c444752658ede49928abc4e122ad451e270933c852b1c0c14a4d4189c6451a699c4fd24fd04ce099926c85bb0b7412483171a66350410050bb8a6642ea860c5412181463e07f918ea1f7152487d4473805e11ca933c76724cd499629b9264a72f1b6c37950a5898e42929cac65b26414dd60ed8286985f4dd45774bff97fe1dac617462b8c561b3a9c9c65d24814e462d986f290a70cdc429538f8dfe1c6a9c6c6e926554e2e29884e110854e263a281f0a70f16a43f253858bca1c6a9c1c5ab0de50eae8ac83ab03014e0639e82b90e854dfe3908742a6fb127424d829aa32b1d3c25e9194a08f1dd4823537b8bc216329bcd37918421db460f53798ece1d8c60e53778ec62b625e6d377179e1db45e653778ece1d8c5e54aeda6ea2bb43b68aeea6eb1d9c3b18aea91030bb444053739f0e091c9aa52d187fe4b4282dcb29015e2d22429c61f0e851b9e80184fb20b512c627884b08dc71b8c3738852a6e3006c0108397018a1142990c54f07fe11e4990907aa61b1174986536f80823eaa88fc499223d4db62988742a6d7148444c5365a6ca2922765cf5b1d96081c77f52f18d6e4bc29b4c0fd12a14d9e1958beea6cb11b452953638a623f429b0c3ff08a5206e7c587428f5b1eb440d533d8a5a128a8e9c7230c3e4cf2034c19300d1449e1ff91268caf125c2a783ff08f2195c8e950378a9e40da1d6c3ad095d44a61ff9128a6bf02bc53c535d884a107c227535ba3b60e7a9acc5d9073e4d5e40b886ea6ab0ffc23a90f2a61f029c06251d3a3a64c3a812c58d1f2a409288dc3ff08f2446a810c4d101f6408241bc83702994b6629792d8a6a703b408d50cf8992433a9a8c19103cd43be27990ef095e0eb4013450d805a166c0bb45018a0210d2023c0470a194d3e40487cea69b219443e4aa9836647fa54eca9d015e2aa29a5c04525754d2603081a285b703d416d53478b5a16ac25653458af218ba9a1c129100f1c8c40353418a6a210a403c1f5065e187c18388070e854cfe2c2862ea6570cdc995533d865e1d0a983c535260d4cee02b8026a67308ac0b25337805a05da99aca8114c60e745375333941609ac545533184c6282a997c42121d50eae1d584b2890b14ec242855ea65b09b413889f0a657187c39f532980c20312984c41126121cf2985d30b0cb611fc2898515089e13643ae5327935209ac4de532582623fea991c3a51a594c862668528a6030e941f84f6f9ede029c980531f84d60e0a93ac53b08ee49d483d531d88ee157a980c3a926024aba98dc9b308c626da98cc2711961110e22184dea033117480c53178652284298ac39d17c5414e8298848a62709b44f751638a6e0cd48b152b38a8213cc959503ba07608c2988c3f9109d4c3e7ca85289f8713b47e1530d897a3dca6a9c3971aa54b96276918925c94c2e3bd8562a6130e6c3708d28a60f037c421530584ca27f2981c2031cad3e9e7d3812480ef0fec03b52c38a6e4b0a980c10108314bfe79a82c11c8d37566ea8e3f1e320abc6f050f7a1ee40d297ec1a50786172422b525d8b0e160c1cc925ca5f7) (ReplayFast.packedGroup 6 0x3c62527c0d71ed20cf414e46538ca643ca51fc311053928be111864c940b03e493549d5905a3ffc7b98749897a1d2221fc53b26390b7e50d926514fa10fc52782df06862a0c804843f149e0b7c19e89d493db15bc2e286f30e31275621f8a4f05be0ce41a089d524ca29f41a18a83145e1be4540902d0e4214c445888b311421fcc51f833f140a0b6c4f69245283d0b6e17282da947f28bc21f8a4f05be0d0c5418a81205a22c4450926514fa14c43908781283d22b639086f9115a227a4dcc1db240923d63c2913c8dcf22c440190788acb139c23392c307cf3e2c8d242df947e10fc5278a1b11ea4a1453f89b9277e2a0c1f38a7d0ece2a041968565140a472445882df10061b9a2b2c43f068a293a1f3c4ff01fa1c042a691310f0638dc69c856505ae3f3c3c8851107ce16942e082e103ba17e24dcc8f5087e293c4dc83471fd249dc4ea5285887e293c47a834511ea10fc5279285068e2752942c43f149e1e0447a8701250a26e407e93b505ae438c2f085e90de61b6c1708a5d8342016c7e748f594ba4a3447a89d4a51b29745178a1b087e293ca0c8a3f025228fc21f8a4f277e2a0c393928d201223da946ca3f065a2a0252eca5d13aa26e4942d26524ef055c53e5265887e3fa45274a5d945e26e40798a1b05ce28fc146843f149e297454186f905b21fcc459904f283240263b18a8094bb10fc1a78a4e85bf286c51f88f513aa2a0419687230252086421f8a4f277e13fc7f48a8314fa14c447b8a2f01fa0b7c45888af14fe297493242df8e020cb4391880311420c147e8828b05620a9c37082e11c7e3cdc6708ce30e32075c2d4878105bd23de1469285209d23d647b88f501f23e7c27f9009201d49969de838ca0f31c8c19792b494e70e1c1c28ef294bb10fc3c08a4e8dcf10fc5278339147e286c39192b703ea04a418089d5051a500a25ac64707f612d48ec443f950210fc93b8a3f282629f483c8a830a621dc40ac89d5020a3e7c0ad89b906524994502940914fe1c841b888f711ea1c048038fcf01d6039c02b8027017229cc8ec88b1116e228404886e7239a297293bd26520f22a0c21f8a7d251e0d4ca085265887e4a3c21f8a7d15021dc41ae8357280e28fa83cd07913aa2a0421f836128260d6c51f508f897a10f283cd28d087f10fc3af931f25b62752534c19104b910fe540843f267a2a0a21fd07906524c7c4ea82fd0a9a0dc43a3940709ee1c0429e81550abe3e844dc845914fe3f3c8038a1b25ee039c21f89ed04e60bbc1c1880b101a46544508a7324ca11dc534443f81fa4da47c18079053a15ec24d86dd09be14a421f83c6a0f314f4540933d15061c843b2931f13aa13dc93b8a05211e22d4419888b283a29fc13586410abe116434d861d14d2120423b8a5d14e602bc83c541d8a7a3e82847d00d23b229fc539847f211d49de29e8a81267a2a0c3b2941d145e40b445c88111f4229fc50d833305c649daa0fc85314fd50761a88a3ea82f424c2c6531fa82e28fc98f8353145d4c7e27b941d15024c7c1998a1aa63f4cf45418a810eca40b445c8811282e28fc1ab8a1b140a0b8c98f5417a82e2a02a0eca7f0efe4402a0dc0670341505e99e8a830eca501c08284f71fde1dfc53f9417116222d4450883324ca29a429e8f9f0abe0d7444480ad08b211dc5028a5d14e6190483c5417a3920d74502487b90f61ca49205407945e505c54186f9205a22cc3f9941b137203cca03541b945e505c541902d116a20cc45888a11006504c1948723221641643bf845914fe4994534888908ee2974539863f077210d42858305051a286aa0bd33d282729f40ad89b9143628bc53e82e3051a14c43b883290e46504c541902d116222e440188a110220c043a1820707054efe9df8349145d4efe1a789d5068628fc8888a81277e29fca0b94199fd229f29dfc2cd24be44442d28343147e13fc47b88f50dfa15449ce887b069a178450d90a313da38ec36d93bf1409505e29881290dc21db450d90f78e460a3419690f6a827505453e928f06b60d841b18a3f145e281450d8a8105c60a3419286fd0ee2505c53f939d13da099c0c294130705505e298877105c60a34192826b0706202c406880f0fde22840488117206a409c0c286e114ba3f044f654158eee442aa09c80b0fde045a82cc4f920b150465178a050ed62a0481688b91022286c19982e32817098c1c1540995025024a05540f88722162a05ca7d0a6228bc3b5902d1172204445888a1251e502c1ab8a0504d6286ca06c33305c60e0aa05d1d3147d50261b887470ce61e1c5408a7d0ed61c04947815b06ba0d4c4dc8a05147e4ed48e483290dc222c44509362a80f3ddc50d540581f601ec4205403868e28baa00cf5d1cae4de61058ecca5b7442c0aa89b8a103168c38a4fdd8e5a0cea7b6c1fd067e07fa277c05b07d2023c906900f01fa487a259d2db09663f7421484ef217d3c963ab825b0cd90b7e2e285f909f61c2c71d834505be1eac0d04c17a6f2305c60d876118310ece2d383b29cab103c1e7839e8acb13e42b244718cf210cc2384e3b8b9a068c03284de9bbb3db40bb4a038866280a162d08106d90b0600a800d01150aae15582c11e4a0b0c1548ddc855750041558e55056638d2155c2ab058a38eaa00cdb31b6e0ab46de4f258582375c1588df285830b1c16082af1e49)) (q (ReplayFast.packedGroup 6 0x514e37f86fb222b1b3c88a86cc910303cc44054519aaa0e147bbcd471a5e06a468f462b8fde3dda269c02f09a517ae2f5862aa2c31ba406f90ad05ce45826aec4f10e3534f637e84fb0bca1c6a686cd5d1a7a08ac686544f9d020704739544d89c6129aa25cd391a61512637e887b05ad511e73a8d97044e3a72a22c55124364b9ca21c51f0dbd510624e84970a424ab2a1fc2572435195e29f86568fe31fc408b543d82564eee9dd943b807e051a47ac8f50c6950de2d1869f0c5d50ce02683d300e245bc2b3430d861a0c3c6ba4d238c06348a04fc14f013e50c69db80ca97072e0c5cb87711739503e5988b290ee22cb21f0c42107c14fde2d390bea65316ec0dc8055044e038295ac24123f900ae088802b00e54a962dc85d910da1e3411482fa9ae7010c6b990a0a47f417c16b51eb837647aa913c8750bb547ae2dd83d3005e16649e682fb0c4247aa8f6c5a90501039625080e4a14f06bc2dd805523d9423e09e8528a11747440f283e524f6023a811c3e31436022272fc1db20452f3e0888ac6979721bc43a93a70f3e01ca5e1c5bb01c12efe01d8e5e976f16042d5833b0de6150409886ea8f5b4d5c2b340e58f5a03925d8c6dd05392eae30f92b0974f0c9c95a4a1ba54a0eba4b6c23f265125ae27d90a690c713ec380910e909300dc04447dda50a48323a0d08509bd10eea18801f143910e67f0874c845f191c845401f8876285421c836313ee1d0421c8363286603e47cf801f045d1d0621c82ff81f248fa117cfe701da286c7f3843906c20d6c5d3896b12da037407c8f9f015a13842968a131422283c17f845908ca117450f8a170e820e6c252883f10921f743f7881110c608bc4f04863a73a10e217fc43906c23f9c507835b14222e9c509896b01ba03e47cf80ad2366216c2ee91570dc21bf417f8fc113c10bfe431881110b21fbc3ee822f84ce06141748383045e0bfc08b44398872288a5d3c43916e30d3c511496b887210eca1980f91f3e25ac1a7834b177e50148bf496fa81e46ca21cc8cf0876285421c895f8ec6288221cc43912de257429684e112da284c1a38341141e284437c872725b244dc22c895e92df3f9c07380eb01f23e7c46990dd13ed10e64b6843b0ed610e422c845d142a2574270852d119e257e469895d1fce039c07580dd01f23e7c05690dd13ee285c32387410736129441f882d1ffe1d343a789578a12423a21cc76b12da3f9c07380eb01f23e7c056895d2366216421c864712ae27da4aecfe701da0b7a4abc76b236621647ff837106ba0d5c4ab895f209e25724afc52d09c21d1c4af90dd0e4e256a4b6d43314311d0607380eb014e4fda21dd43314320f2421d8741069e25ae510877114251d063a0896b17761dac5e7496b8ec61dc45de474189fe2f343af8fe701d603e47cf83470696048c02b8741241925663b1896c8e83438c2f9827d0dfe1c548ac93d288773f9c076943701f23e7c05691cd10b220044168fff086e142c284843b06820d3c1a58741179e47645b84741868e2f2c5d8907916e510ee07c8f9f015a3f9c0769437239a216441684370a120ee4230843b10b622842ee8fff09ce154c5d5874112de25ac816924712b11d062738fe701da50dc8e6885b0bba228407c8f9f015a216441683b908c210ec21b850917560f2407380eb01ba257c5d38bb70dc2129c3a08bc2974f03e47cf8fe701d6039c273846101da50dc05691cd10b220b421b850910b6177445083b908762eac4af8fff06a6489c5dd8bcf1e822e9a913c35314462f2e81691d916d1257e10c835d21ba255c4b68f4112bd2ede7f380eb286203e47cf836709fe1c047e787170e32015c913808a97573f9c076943701ba50cc07c8f9f06b60d8c91f8bcb0e821b8400f80f9247e0d8ca1d4741894e1d045db8329175550ee4fb86390c86287c27f86fd28752f2e31c8b7112d22f0c32184ff0dfa455c5e586e128771dd443d8712a86f14b4a1b41d1830a0742a1cd3f5023950de2988bc2a86b03b42798fdea867234c46780f91f3e42d405c8ff1201d50c646780f91f3e13e409180571fbe025c4698ff0a85f1c04170542d8bee5062a15c6470ea150a63c1906aa84f1dac96c48438a6a138c421542589f61c6aa11c4fb20b912d6297845d0969508607b900ea18f431c091541f8c8e1c9c3a8541989f60fd2a09c4470cd94e863b3876116bd134e2ca93a087bf134c26384db099a17040f283df0bf150467628e8b044e368a070c0e103150e9629f83a5085950267af8ecd04523a42a03ca510ec6295aa01c70109fe413438b85a5272d4efe9be8f690dba14a2420c085108142d607d90b4a77b3ecc30480a303fd007e00c801f01914cde24d829ca63f016c906531d81f2054a97fc0dd26814b6e09492b78dd243da946d32d04df279c1378a528e0b1544382528581f6225a93bc09f0256031a810c56f26892c962cf9336963b1094319444181ee4082205c60b0882102a58dcb1b163a190c5924b1b8c8e190458d515d8d860a12898c131063a3e9a7eac5f90e023f52804d0091ee23d2c33a8f4ca0133d3c7aa86891eb13e2e7c5915f22ba3a727c5ce251ca2081c7094e379e6e395c0d58e909bd31aa443d4d39838606dc7014a839d1206ac726486b9bd221ac97f42c3858638ca540c2ad1e3d29f653e82a7057a38d253ece3f0562) (q (ReplayFast.packedGroup 6 0x2440ab91cd118223ac4c88d2d126246cc16f499b9326262e010801b131625541a088e69327031c46f4991890644d24c6c53f2491262e5028357019126267f0874292f33b24752820f1c3525d67618e9f041e38524aac15b118124c62328902925b1da45cf492b9d9a3c041038f5c924f43548ad8d28922313ec887470584b203222efc347146512be27085de818f1c14257890f1222031c4608927069e231a491c28d1e3924865bb91af054e0ac49d744af895e239c4908923118e0d2c466492782ae23f2490c9231242231a491c911018e35ea490c347018e230447988d90df2507c45987f32016234a063c70505fa00942c380c7059a0a7c27f83950026160c2ba8d2d1246060437991110e66249c490926311a5249e26a83870e2d248e063892305fa00942c382cd053e234c146892705873c7c49282c314f9249e00985750301249678f82b914f9248e1ca8e0892430e6424c81438276050a48dc6f30e291c1625788e6818f12bc47384ff12220bf4479858309320e5c010857d0036246c46c8705248e1c045b983451242031c1008671124a123c491898908c211945304925810a17dc92c49239a0a318c65b895504562822490c78121c5246e17e88d90b0e00942be801b01fa1c041a281a1253124667198ee104063aaa48ac78109fe1c04803945b28be407a488c4af0fd33fa447344af92121fa446084af1222153492388d8922312bc48c89110252442c3af83951a5a499448a88d2895f12bc47e4919895e1fa448d855312320bf417f8499025624844c6854324b9248648c8553248e0bfc4ba8967064a0e546968991133a14cc4cd891f8dd23fca48cc2fd1231246e17e8925123313dc2a984990a7a04ac880877724b9244625789310fd224442a6924705fa0dc4a0a8368922b14d495b44af895e1fb60ac88c6895f1fa44798f63122a0bfc49582ff0aa612bc48d810516e62e2c27d8923123e11844a48918895f14c417f84af12461fb442d88a1223224623f6d1cd2366247c22c8465226a249a257c39509e2466c2a086e1095e246406e901110ee1fb445549159ec61fa417e88f30b06161c4bc87230a621ccc4c5892d278215042a189231242138422e84b51e8224541ae891a9317262c27f855301f24aa437a85310652243c7f186e9003d262e1ca8d2d05bd25e67b185530fd2268c495924712f2413c45b809111e6264c232898b1515264e1ca91b31a5a264a7b1c7710fd23d8c17f892a9ec71dac48747e982b61fa483688fc931723cc2308459226a262a3f4c7e91bc30554463448589ee12123f4c7e90b0e0bf42c18733278214f40ad88fc973f1c9c31f874c8fd305543f4815b267a24c25cac39507322dae2a1842c8fd34cf43f48b6b0e46056c5c8896696d74cf45cf47e9972a3fbc3f48b6a972b1fa43bb8b6b82b626423f4c7e90aa20e6424c812b0a821d4c29447e98aa21bf42788b6b172a0374278839507321264880812b2336150429486e10e3e1fa45cfc15b13351fa63f4815b12e91fa6194815b05d6259c7f5828d0fce1fa440088a51fee0c125cac39524952e4e396854d0a7a04c488f4b9189ca0ccc9834b8b89e21c049544b7da17622c25bdc13106d12dde8d79251054a0abc7234b738e022dae2a9810525512da606e9006964b18248ef4abf850a06441444ab590121f5a559c6eb10bd286e15e8b2492970f5403a47858b664e5a285c421143512c61a0834706960d3c3c28b7709622dac5b9843b16d22ad455944b18f0a2ddc29884b106820d1c1a5834f0a1628cc5be8b9f0ec651b48168abf116250d445091191725142e1a3834b0a1627e24a4c5311ec64462285c341069627ec1a7834b0f0a2ddc3b68b7b135203e47cf94350a621c8c19684ff201e037407580e721964e2c02b8b951296252401388f70172142c9338b8a96f70d041a589fb06960d3ca368a0c96ef1e147f484b106820d1c1a5834f16ee2dec5cd8b970ec2378429a8b91286a2dbca368abc9bc31e141a7834b1fd22e6c2588b970ec20d1c5bb86f9210622c4450834123a62dea3c2c34b1415158e95d8712896312c43c2913d069614f4880856309963e7c593c09725ea45fa258cde10696282c1a0834706960d3c4fc8a0d13f612c455a89a895731ba48ab44b18ec61e042589245068e0d2c07c84ff02463f9c01c9209065e2ae45938fb71c6d12c62588341069627ea258c34b14160d1c1a7834b09622aee09f8fe6957313fc07c81230ec6413c45888a126c61b8438a90df0be242bc90644b1827e12c44fc8a0d156b1d8ca3689f6896314c41918ab515821d8c8278ab311622ae4450936322321b842588aba9bc30d2c5034b6d9a4206cc7014ab98df2420c45888a125862ae4a368b6c9a2b51e46f081131a2951e6087810d1aa939ee0de8e7aa8ef119431f896ea8db1be4a36904ea8eb226444d8086a8e706ac77654718a52106c850546f8e024382a36c7f720154c2e3bd930aa01703cc146900a8107020c27d91a6a8d713c47de5469848e0a12a33c45f0c3a1c849fc863f13aa227aa32c61d07f618fc4ea8825082d46768ce9158a2071eac881546384723c32a30c6fb2769513629a944ca8bf03f4170833d0f2139f628a8614855306141728e011cfa0e141548e7ea8bb03b4379545b81fa5154091545981f6048aa2bc6ff0bc21c6aa2ac3452415) (ReplayFast.packedGroup 6 0x1c64e83750ad618542e281db241631340e18b290c8e2d2230ac75f0b3f133c261871a8ad71d7c31c8007193a147426684cf098615aa1f7c639000e327428e84cd099e130c1c483ef0ad715ac22b43ef8712001c64e8521099e134426183ef02a615ae7e6871a87df130c28883892092330c3a383af02ce32bc1f7864716362c642ab8cb50d76455a1f7c4c30a220e248248cc3099e281c2ab8767196a2bec360871a875f001c11e8c9c85ef0fa494941f787920f4c1ea8cb3265e32d20b8c04d00e1059e09f8c6b021e04fc9508007193a05c4626813f18d6061c24b8ac703ee076454f81c51972474465984a102ce33020fbc187000e32740b88c4d194e06f454f81dd031a44241088cba82e304fc6358187092e1344261806b038604440908ac702e233049ff84a10f8632cc3cf818d092e010c1d983c900e9063626784c30e3105c60c384c3027e1344035812118d604440e18a9f0062001c64e8171221232ec28687c3103a1e7c0c68c5f009a01ba0c6ccbb00d605ac28f851d0932127426684c300c2025c01380431966395465a87050c2a06347e68cb907e60f4c562418d893612649c44187856a0aec8f08cae82cf169485140078306001c15a82a323be3bb465783091955001e24b9245000e0b3c655849b059a471a003c59f075e1eec3ea878d0356060c0b882f7195e07dc3fe8007189a01440c681870b7a32fc0b38c5f04420fba0b3c16707df329c1c286a90509059e12f81e702ce40c422386a70cda0d844f14167989a32cc26684c3196a0fbc1e789e8800f1f04653899b0312061c2b5800700aa059c62f8cab02de46ba4cdc4cf09a2088462f91af253a23523fec2190312061c2de8055197e096c62f47c1870a079413f8219048a06242de8cbe83ef060c290851f099e13442888cb90b7641d40c681890096001c02a8c4d0432317c04b91af019205bc94e8cab126e07dc0f482fd070a0d9c9f3939505090bde2cf87c10ffa06ac24b849d06e6266c17b8c6b021645024cdc37313350ebe3e288570f861e7c0d5849700860ebc65a9249197247441d98c4d079200b4028811300e50ebe021849707c2108465c83af0b760f242ed5249892e0ed465d85bb0d12175a8f0c13f18d5167e24b91e10b1e167c8518cc0a48b16842cd8cb3076a32ea8f0d3fb006a00c46598c6b076a455c09f8caea3bf0a8c9be8caaa38f127414d51af806e126424e80972675462e8ab8c91041a31ea8abc215041232ea89ec4c325b944d60d6911e9033103c40c511f8b7a47d49a7864ca23310cc3d4d1f50f9a1ea4058510f89ca42f2224c44f013e1122884c5ab21453c7e2b785710cd137ce24b92ce9b7b006c01080c495030b54184892094fb1c849a0486b94b211ac52f44498a9e1334224852885ab21ac6de82d51b6e0af46f942c3858629f478f42c395020b0a6dec86b05aa0ad415c8dbc9b5b0aec6e24d6d8e021bf41b6431b863a0c6a41cc1d91b59206672a83cf103220e423847038e0635b2877ca0704d62a12866d35f141542be23f9090a11b1ad43194705812e111c030870494070894501500b805e4f327fec5a127c13fde01893a680d301e40344e558b3239527f5c781248931663b48c589eff1ddc9d544af8a5e12ba776c49d1dd939a62d08e689437070c50d46538c0650da202c4050ca53a561cc8e949d273a4c06340a5814a4e62447c53f111d1e5612587950af2477a7bbc53f21dd3dce28d92f69047085441143ab8a7e0eaa7b1c76f26313c7698d89bc9ddb134494d4eab8a66423274ad371018d3a063b193629cef14d488c4e738a724b92734c0350745390e1a689f68f57452c0d280650f5538a62e281dd28aa487a704c6ff0b8a0b5a702c56f0af61bfc2f38d5d9aba1bca6ffc4830f023ff214ac72f05291ebe2a185410f5d36b602d92b49ab3010c1da84292316442212cc25923c135360d981b11eed351e15782b31cd10eb629f83ac9a6b351c6a68f7f0396072469a4d4d9a8e34bc73981cd1d01351e6a68d47036606d46ac4d479a9a351c0dd8eec9a9b06c40dc81b71a9934166d68d051c8606c40dc8e289b5b36b4a2781bd038a39da6d6ce011bfe072c7024d05835206bca394cb78ae2428c2944c6388ba29da5c9c5810ae21bca5c5d1a91375047627e80810239268e4d18e95044a36224d1c223044236b2337c9f513de1d8c4f9425384a619ba4cdc10f05ed22be3b788ae923f1364a0c48f389fe432a46fc49924b91fa6323874e818f031c3f488c6818f266c29e80c711ce50a44cd40c79336031c2a69247123d031e46c80c711be23cc1ac89a296ef18fc3b4874e93472424487891f072a34b4469899d91d60b7a48fc155118123ae29a88ea91e71fa41b8836506e2266c5c987e906d923ae199891e8fd323ac47e87e909ee2dcc06388f311be2364484835b121e2674a0e8902933b0c0c45a888b0ede18fc29e855f08b24c623f4c7e9133723ac47e44bd88ba14bc25b84bd0ab243347b9498b90b246ca475c8eb1315264e37e87752751264627d83f29317266c06388df11de262c1a1890f11e611742aa8395118e35ec4848d2d0ec61c8419f82df2366233498688589317239c06388df13161fb2498c52f07f61c848e348eb9212266c47587ed11cd23ae4cd88c7132623cc1a1890f11d60cf446c48eb8ec614c41ca902d116e))))) (q (q (q (ReplayFast.packedGroup 6 0x85495545e38cb2178c3664f2581363db232ac6551c7e3ac41018ee88cab195474d820f1c21195610482051c45151e32f80c70ca901de2a38076996732ac6598dc39b8636c2783c2211cd93bc61018ef09dd73aa41088eda9b8f387c6e68e30995b371c6564e299c520b82772c03b229937ee04d9230995b32b4711441588d20e7420a4deb807648948ac87149bb300ec0ea8fb6997732ec9d28180895b46742564dcd8406081c7324dcb8c061a7c7e34dc7a4aa38441038e449b8732ac1038dba95ef4fc457b8dbe9b8302142fb81f09a874f0c2944d0783923912681cd031a0e37341578ee09a0f0aec1518dca9a07388c6ec8db099870a9c6414cb383e6080c6594cc1858e37341018dc2997f37ec65f82bd057e36fa65fcdeb058e392265dc5710ae641c40ff4cb980763eda65ac299052e160400e81fe996732b415d8dc1195f082c6e84cada4a63a6a655cdc71b8208446d74ca7840e460c6fc4a5d8b8a297264ec6fd284931ee62a920a985f1db46174c718712481a635d1ab221603c262fc0b91f1131361618c418aee162437948738af621ca555c76d16cd2a9e553839d15553036291875908ad2fae29f84f1095920de27b855e8ea3113c2288639015a20dc3a8491fa23a17c448f4b978a621db44294b87a36a046a5c0c6e11d012dfe7728eeb054e3c1a5bcc4fb0dfa1dd48314b75899e182c80d4b5b8f02437c13e94530e352d5e3a287148e7f18743b7873e96674fbc599815b02aa275a599ca5102ae2732595c0a101911f1e03787c723fd2ca661a876518652c6e2a8854f0cd9053e2c292f3235e053c3054b19a1461c4a585c0430f5d2bee57c8b81172e1dbc5cc47fb89e2137a02fc05f0ff52be662087710ee62e721f3c76d07cd1fc6172828d030a1fc257bce49054a38f21f3c46b07ce459a070c5bb0b2e03823fcc7f91a61169e27885a690370e5c0638dbd0cb6115a2d3c5a70de21c4a2acc81b0ab12bd655b901e95e7132c55b90408b4f169c2d284ac95e317b44bb4ad7801e022a563c5d72442192a3d5cc550f552b1602a85bb0442038255bc5a50e352aa62d990168ff31fe47454a9d85223a424cdc22704563a3a4bfc5af2309251e400880a8ffb35240dd8ef88ff3071c70147d5893a4cda3e0d05120591eee17183290ebb0a3478c4705849e3c32335c6c90f0d19161258f0c8c7731c468384a11a0504461118110893705b424d84990c12411228fc1b50a3d185630190948b27111c3558f24831b16e42c981cb0ff106262e48257034904460d882cf0b7a0622003c00718f60444912800718f6044401d9159031904460888cac83ef4d5c2ec4111989a001c63d84d10986185463581210222191465c80410c7607dc8ac8ac5057e3302322c00723da31ea31ec4d10986048a31dc497099a130c1f983f50842012230ac497093a13442618045024603c22cfc5b30e31001e0038cac8ad71adc316451f8b764ec21f7c597035e16ec2ec43af84462aa20c3c5bf030d07de24b81f682cf0f4c805400782ce32bc003820f194d061e24d84990b46444a003c007193a061c65f85c902d6126c24c84cf09860ebc301858d0b46425a1d7c16722ae32ba1bac6a50c0619aa0c3c3af0a3a133431c818702920dd41f7851f0ad63e9422780ca8ad7147c1f781870c720ebc0b38caf000e327428e84cd18be115c2cf8cb90b8a482c62681c30ad5167e266851d0c72115c62f851f07de061c1d78167195e07142b5c37320b5147e1f78375075e001c64e81a703b2076c65c85b90e0a19f48ae8cb487df0e241bac1870c720ebc0038c9d0a3a133426884c319860fbc1ba859f03b63f347148c5f08ae313409181c302262a721f7c4cf09861c6c0038c9d03b6147a0c3c639000e327428e84cd099e130c0c384571f9a1c6c31c8187075e133428e844f071245720c3c3ef075e185428f863b189a070c0c38b5b166619143218b650e0a1afc65c41878c7631340e183ef0c2a147c1d78007193a0e240c38cb90d7e48a41b08af115ea190c57b41878c7631340e1802d07de185428f83af02ce32bc0c381610b2e16e438293fd0f761f1442b83730ad518ee1f786150a3e0ebc0b38caf000e327402d920b2412171465c81c50c760d841c4837315e518ee5ad8b330c862d943618cb5086645fc62f451f875e001c64e84cf0986147c90585c50e35147e31c851f099e1d7462681c313e918560c38007193a069c0ec81db189a32e401685970b724ff43e288570c2a350c6614615800e32740ed8cb9034e061c0ec8c4d005a4ff43e288570f7616e42cb83ef075e059c65781610e0a0dcc1c4856b8b72126c24e856b0c7a2dfc4a38af90c7615b41b0835b16ea0a7c30a8b788c7b126c24e863d0c8625fc585856d06c20d6c5eb829f17d618561478caa8ad716e45c38c0d0c86307c2ec86c307aa32d21f7c3ef0c720ebc0b38caf000e327428e84cd09a2130c1ba8cc30ad6113c3618fa506e60764626812302262adc3208ad68ad70fbc1ba8cc3075e059c6578007193a15ac65c81c50b7218543e0863f0faa07641b98b288fab0714382c597030e1c123e0c3af02ce32bc1b98b7e8c2b15ac65c85b9038a165c0c38007193a191c320861503b21c16626802d22fa4ff230ac1c513d515ae1d78007193a17140ed86bf241631340e18b2b16ad0dd61d78167195e) (ReplayFast.packedGroup 6 0x42d41b0910709fe1bf43d5905d09be171c50390d1281205b49ea85831fe23f7a223c447152f2a142468f51250e29aa223ca97068e0d3c2238f511b862e2a223c34f152e111c2ef8bf5188a4b4c5724447869e04ac1a38a89096219047af84471b52054c08181891d22089c1108ecd23723c026e1ca41151228c4a368a1c952f0d1c7f388f31f9610ec79b838d1e4e0a8c1538e571ec2077c9a5481b9b86206c54b51e3935202bc4db5063939a27f40578a4c952f507454b83690fbb33f46808b3309fe1c0482690071f9e51bc2f887dc952f2a5c1af93930a2a149c3948147237a454c7934a9799fa34041b28b330dfa4e7427f900b01fa401c3c891849037206c6e191e3152e3fa41b791391fd641148314a97952e478e13d838c952f3fa41b79139208a0e3496c8a9690373fa46e1881b13ad3ef652f806d13dd206e1a6881b1f7a1bf47f5900320c7478c0478d6b137601b452f4fbd869a3ef49ce84ff20c651140b48e3712714b6613e808f1e6e044c6b552d3a8da2f1254ec21b043a087c54e40d981b214a2967c6e91ec14b0e27f90b89fa714dc9bf4dc39fde310e3198c311eb930ce79b8e571c6e070c41c8d6a986330c46218621186532be2c88bc2995715cc7e947499b8632ac1018cae88bf0fec31f845f0e9101de393807711622e7a3a4c549109e20bc458874908694af62008f6ca18700dc8614c318c3e189461852b795c20b7a575d347240d2b863909102808b32e47db804502352b7e5708aeb0c4a2b7a570c61f0c422b82955ce5105463c8a954d2a90c3e188460352a9983a18946024b8f971e2baa714c0fd0e0243c4a018e2920990e961ff83a48a0f1e04a37446388c613ac37c8506904b117c41245078c7e0ee428350298c8e40a2952c3891dd14a6e1ea8ef6953b3d7c54e8da8a533352477b83cf1de94a4e0eb86c8a4df180402885bd0452499e0c5934f0c9549960fa8bd1030a2d1208bc185022d498e503826713dd49761388a8ca4b309ac8288c58a4a709ac62c86412075140e32085028a17010c28552518a6e4942517c5bd145d23de39388f688171474205518d9c1a463240cc02f10312bd63808af48a4b19f42924c478a22510260bcc47182d1a860dd93ce8c2b1a8430a4af389ba2bca72ac02f1ca90f8602183e0880b11f42024bcb848e40c2209c533082527b62bd89ec806300c45e552518eca519a90ac1bb25493dce3ba944889df0774277444189ae1102205c5130815046608c8f72a14f165c85345258456485204fc525013d440e27293069aa71534444843f22050fd66a983f4a49310cc116911e987b21e44934c37872e0e6461d4ba5832207b217ac2f117490ba617a82e8982730dc60987651879491624b94749f8313747e052418ee61dc454552318cb64902917c497111e14fc910cf95282d424e2419220987f1bfc80d8f95212512f632384bd284d1bb624b93470dd930de6098c3e97132e243b98771186d2e26618876f18652d565c48bdf030a2d525a1c451018d0bd617582f5168548862f89300a40f1bac3174b378996054a59acb35209e2cda43bc87716860bbc5d2517d81f2154c883914f22fa009a8f0c26314192f9e2b3916f00e92e6e5f38b61030a2e6a8efcf4b1c9a06bc74451d18be2255e27d922e8fd3191c3f4895723b1471e3b88a8895df2bbc3b88ae89fb30e0c7ec87e8a36b1da4135926f233b0b8c828518598aa0b828bec62b250945d618188af13f1315626f8c55283531260b5816903cd311e6238c490ee21d94622400d83fa00340bf50159b2e405474e51718836108c2944ac995920b8c56642e985d22b3240dc3991035459e4aa88fc85d30ba455646618cca031c3304b39a02e1b7a43bc2e905c62ce2139c27313dd18ae290815289730a3443b82c90fce12e425b862a928f0b8c4a3515f830a360a8abc5230dbd453e88380bf004d45060d48e4ca2273f848e4510d877e19c2281c5030d3542e637e91cf23a942de37c92d8a12f4af424650718e2a1bec379475182521c9c3a85063a4be37a41c6505b83f61b7a2acc5310e460cb42ac4947864a0a344a38382a08b1e047de4947928e0c12805c70127693ef682685f309fe515c48a4d2b9a5634127c4c20b1e25167e2d4859e9877115c06345eb890617aa5d0d01b09bd2d6e0948727065a23da553c5f316b5247e241891e954b2a9c55249d58e421be407a8ff9116222cc45087f30e7a1d0c9c09174845f02bc1174507a16e141c85c48258c7e1c8429b861d07f62754412889f26112e3e5c78c3b0c862e825c7c641171d389e008801909fe13ec0444b3f835e39fa551cd6b1cae071c7ab4aa195460bc41718aa095472cfc1738aa295b72b6c9bb8ad49907304c6074b5196a21d8c5a54c67827e3ef24bac97518ce08247c44c679c4e3932159cc6719060acc64a4cb39d5e32b41528cb29de700b4742c0510b7645c269dcd49041234ea73dcdcf04063712718cec9044a36426a8c02f2865224e44982749a5734ac6a8921f1c623bcc0d48e849c6306ac73d4d2b9c9238c40e481b11a56487c7054fc79aa2392471881c91a5535467e38d5f037a35427e3c1c32219389e4ba82051c4d3e2676182031ded38669698e1926063c0270cd14f040a38c2706c3970732113c06346599f161964706820504263862706ce2b041a383232ccf8b22be)) (q (ReplayFast.packedGroup 6 0x3d5c17d91e90d410f6e7af887907b514ce6b5802b081a10847a483db1ebe470c12682191d22059c8f68f5687b73d242cc8d6b005610348f68f57039a0ed69f582c189a64d5c54e41039ad600ac1e58f011cae06fc016840d084a10a47a88f490b420f3c1cf8e19103e1e840b880711b5201445928e908057040c01583b50a660b0443b8e56858314cc1da8037015642347ab809d012e3eac76683db05821a9431942c18b2e3d446d48f5f08a619f4219860104563dec43f8871058205cc50c42c18b72447c2ec8e910792076416043db87b614ce8c183b5006e3eac70c43b5a3060ed2238c433223d0ed672b85331eae165c55184711ea235ac1da8cfd1a021c941f880430b5a1ebc85086050c691c961ea85550fae21ac3528f5f0b72176443a879f00ea27a413e815b149114ce84683b488e30ed41edc6bb0c650ed68c183b4878300bc2ca817122de47e21dacd6b1e02395c0df802d19fa34041ed8f5108e23d5c34b83d50b2e3a14748816b0a660fc41ca8043076a16b46ac854107821bde7c686d78dd618d2299cf571e0235ac7a88e57037e0f540f889e888e3168c7d88e1887b735ac7808e57037e00b42aa83db1eae165c23883c90a6605dc70c8fab007e37d415d8f368a67165c0df802d0f861f143cf885702e247e46d4881b1ebd11c672b85971ad63c040df802d09221a8c7af87ab27d647e443688750f1a1e7c0b88e191b522c941d78e9087b7168c3598532805700ac1ed8ee71cae3d7401b8fab26f10f6e015803707b50f2e7ae8f010422395a015c02b079611c2324c1a71f6d0f2e6b58f5d249e3d5c0208fab01563b3404b8da907963a4411391eb0adb21e47a44471805601041edcfab12550e866318a6c80a701446bb83ae809f0ebc9a78a2e80573d740818e57005608447804031822601d2015ce571ad629647ae8e5704163b3404d860f1ebe166c6b5855500560f240278f511f5600fc0218df51e92014c7ab8a9d10de00c43de804d0a1a36a49f6823920e5014e7d580431e920f2404d860f1ebe1b041ed848d085e014c052922b050a115c1a090c880a717f410c8239046a36a4748913523ea3ff43e4404f8792082c766809b0c1e3d7c2cd802d08b2013c6d48f9d009a10cc03887990f421e3441e885723ea11c454e8e910c4a3d5c0ed8b58809f026c3078f8f0472184c8798b2680573d7404d860f1ebe17f42cd802d02c2155467d8cff00563d447d58491091200fc02186730d8210bc6fa8f491eae0e3c54b83d30b7221b443780310ada21543de8817009e014c324850d27fe0e8437b8725055e138436b402b8136183c0158f490c63010c7d5402b8c623d7c7ae867908b2103c72a8b53184a207c36287a11f5600ac01f8df4953b19d48fb402b83b63a4479b805100552a5e33986c10d5e3d5c7af83d323ed29660e18f3690ef16bc5df481b8d4645b23eec3cd073d1f5e3eb846b25711f5e536846d14b11eae2d690be8c630f541e78f5727ee3d22299c6310c123862223ccfd1a0224ac174c09b0249040e7f7810284e7077c0f087aa820709cc081835304e6040c1ab827302060d045288c4304e6040c098835b0a66498c17490d11ff6486443b843b07063a44405880d17362d547ff88a1088e2f945f185370dd23f42223c3030fad0ba69318cfd1a02111c17484fb25ce3a445cd838310163ffc3ee47d78fae2e623eeca0714621f5e0c2830316bd14ce0988b8b01f23fec86f90e910823cdc44a843b1e920b8c3eb4273820609cc62142f595920bac17a42738a660d4413947d797be4c545ee42738a6609cc5998359026228c45448a511ff62a1c50e88eb251d14ce67e8d0104e62ccc299836d01fa35b427f90e32006461493e94028a67275c3ee8da90a66032a139c38d04e6086433982fd0486091411b823d1b523d7c7668e91012a18042de81650fae2024326843314d63d4435d8f5d0c4a2a1a3eeca07015e29d4299c65b132509ce13987dd04e62ccc1b6939d04fe09ce13e833d140e33f468089ef1462061479b8e9105da4b9c27f89ba83132a141398a5082bb370c5424103903604ac08191010a7a132c9dd41039036040c1ae818917ea206c0c481030256052408590d11ff6095412d824f1d223d7c76681630b7a180454b88fb14d628c454482df02ba14cc3dc8a870dc63fca54bc81b020608642588a50888f26ec0478fbd1ad5040e0c4844710362a5c94b8102952f281c52081f515c9040e081834714a1094e01b92de82070d9c6228f0109622a7476681031ade094c3638f5f1ae22a5a081cda902063e7a622c36704fa311478692191d9a3a449328a06988b33f46808da91f3e132c25892e71d22089c572418990360d8440d8363188a206a081c103044a08847af81891d2131161a78a51188a281c5208f0d258d31168688b8b946231144dd4a9784463a423d5d3eb1ead111e7f78a9710362a143d5835d17163d446e187ab088e29448778f0110c60a1a6e1cdc314d51eae3d5844706ce030c8688bf49b8711a44354b8b8f562e2c06190d106ba2fd66e189ba97171eac223812b06ce04140a98a0722da3d7c3208a888f57111c3d58bf51ea22e2c1b08a51146231161758f3697eb1bf42488cfd27c641741b18a0702a212441de812b1b52054c6068e211d2208841138f0115cb3ee476647ab86c633f468080f921a2) (ReplayFast.packedGroup 6 0x26c02786cb00ce33441398ef71df6331c77e86790bfa49246cb824f024a14f42ab8c3084e700ac027806700a20dd416e83af0f9a1e7c28682110bfa0ed47269249085e09cc6bf450d9e9a3944016807107bf0f241e793f71e8909ce7c5824f164d019e0278f8b00ce3bdc77d8efd1cea0df46cb863110323bd2033c02b1f16040c1be8f8b0c62019a0b1cd7f044a0924504404f80563e2c1f0827302c614340278e251dea3bec77e802d0b360e3c2fe85bd07be365c8fa8ddd0f9221443688ee905760a8c6e78ee3062e4baa1efccc719920f8477a8f8b013601ac1278fab2456049401f90c906b6150429e8dcf0682043460b85f100be434c552404f8a1a09cc0158375009e0f7a16ecf590422394a027c37513e23e2c7d5803f0016026c339804f085e17c416e450d84e6060c03581e688e305b47ca93c287bf060c1ef8da513463d641ed91f487bf084472983af04460f6e3c687e1070209d2027cf8b076a3d6402785fb049e07f21dac2111ca617f402742dd891249dc80242738056040c1f08f8b06fa019c71282dd1b2d019e1ba82731c96394c6bf8e3f005e019a1bec09b00c20df2081c1031c050df6322824b10620d4c06243758d1e1a0c7ac4067809a019a139c27302cd0b7677d8ee9009a00b4089806f0f361ef428682a305ba3b8a139c04d005a08447988f5900cf0df4112806704e9059e6cb82111b49040e73a82111d19019e3f1879d23e100ae081806702ce0dd443b85af1ad6493c7ab802b034e06ec0bf8e9100164ad2015c10302ce0dd401588771ad61034214924f235a3d247ab81d304e616542698e91103a16ec913437580ce040c619816700ce040c01583751ad60f6c76688391d22395c1da8da90ca63d5c2dd83df27921ed21dac6030d4a091c9799469069e3c7c31743759cae059c01583751d220ed47a88051005a10342148f490b420f3c9ad43db82ce019c081823b24710dd672b802d00ce059c30181030d4a00ac12085c906ea19a41ff83b523ba06840d281db06aa3d5c79b83df103a1f0c9fe8a1b05760a8c7b08df50f223c9a1dac3db02cf019c081802b1eba11c47ab83b51cae010432483b51cae059c7738d6a82cf0ed472b840d0f423a440b3856d1ea1059e0be8ecd081a10847a48167044e1eac6d4456d8d4221bc40b84d30ad91eae12386af1796504c1a782848f4301ac12085c903a606847da804b1e924fac269802f23b511c603381031eba493c72b83b5a6f205f611d91c280cf040c0158f5f00ce05f443b8d6b076a3d5c2388e91037616e46b5840d084a10a47a88f4927d619f42ca81f783ee134a238c10300ce05f40e991ac876b040c927817d80ce3d7c0158e5702fa3d5c1da8e91084a10a41ef8f511e92207433e83cd10ea0fba1efc597081a10942148f511e9200d43ee43b59ebe05f47ab85b91cae165c0338103005610341da8ecd084a10a47a88f490cfa00d41e6839f102a207442a88750a4a17646d4872515450ed6238806682fb395c0338f5f020600ac20686b50b4605f474883b5281210942148f511e921e846b583df03ca41ec1418e37048636a421989ea8f43168401a81ad00a20f3c9e591ee82fb168c35a8f5f081a33f46808fcd03b6171472f8da9079205f4766822b012a10942148f511e9210cc01a85a1073e20543d187a11ad60f7c90f912501fa3f523d0c04d016111c6081823524710ed6081806702fb1ad4304885e80cf3d7c081802b1eba019c0be8ecd04164b320becee71eba33f46808e570b36026c2a18125043208e411a8da91d2201540be8f570cea06bc5e1417d9cae150c04d8cfd1a02049411a8e91047236a410c8e3700aa166c2fe840d23de1f240be8f490f42108433c8f5082fb205c2de8161071e00d473488510f5a3772033cf5f1eba040c015840d1ad6019c0be8ecd0082493c7ab85910cea11c432483b488e3493c7ab8fb50842074c7a88e9107aa48520becd6b1eba17f4081802b081a05f474884711eae164433a81bb076a1e8667e8d010f4111c6927810280cf35ac7af8f5d0bfa040c015840d19fa340472b859b04163b340338e91035a11c47ab8675076a1e8621087a11ea249246d444719ebe16f40d68f5d04163b34016859b0bfa00ac3d58da9045a37748fa87c90f8a3d242108f510cf211c23e2c8171eba166c0b085fd081a0e3c73488510f5b127c37286d120263d823d5c1030056340467e87a1047202943d58b6a8f4308e404d87a08f5708e40528f0d08460c6a033cf5d1cae082c766809b0b3635ac7af81030056103467e8d01046a019c7ab8aa30f420ed66b583b51e91019e7ae820b1d9a026c081823503fa160c2bc857102da3d7c0158cfd1a023f340ed92291b520a4c0d0810100ce3f543608f5110323d243d0c42702491c9611f81d900ae45fc9aa9294879721b4437878d102e062c000839e82070f2c081802b1dca33f46808e19088f10ac20f831b01c50f2e1e5892b04a2470a1e5c7250f423d447808f5d1eae1a2c1e5810300563d7c2fe892b1bb23a440da822308e236a42a1824f088d1e8639283cb020600ac2118f5d1eae1644780868b1bb224ac2238f011d223d5c0da824f158a36a2392c3cb244a040a299c057011509363d684d2820709348c1810287b71094015424d9eba040c6b58f01125614cc7a883db2386093410c8e9123da))) (q (q (ReplayFast.packedGroup 6 0xb4c86f481d9f16094440e49a39df226863438698932f17dc85584911dea3bdc3468a53081e2e224c2c1ad1a91219602a8bc2903f1bbc7d7479d8dd20b7a353c6a7035206d472746a79c0607047454189809e00ac35381890a8641ac1c6881f182e4a3433286990f3a21942fb848e903f0e3434c82712609062640f933d03111a3e744840f1d0d0626015804f0d4e207c0c48665091a0d34432869883131a3c1c6818915f21a643b9826913cd1a3e99e838d0d1d24ae54289d910ef055c4de468f8d1e1a6210dcec304363a2234cca852482294a347c68f0d321e748968f4c90e3295c3b08a54903f00ac353881e90cb1a3c34c8f4c903f3fbc3eec38d182d1e7634786951ea51a9e027802b0d4e1f7432e91c30cb21e7432e91c3078219623eec81f02f2150c40f80a90fba470c32c817f1f6a15bc2b88f810ce121567028714903f3fac40f483d941a282c3b18a06903f12141c04815938226fc3b189ba8c8b19141ce8c828d4f013c40a86a70d9e17cc3e9865d103b470c7c546a78dfa400c353481ba73a2cca353c6a7283a470240ac38d10291d062a98740903315c41404815a83a0e040154809a10a3e7a3f1c6dd05310e061c087e1a80e29523eec2511f15087610e8d910436361210ec21d1e0d1f1686181f08f8700ec62747ad969a2d743b88b628f4326144d08771132d166e08082e08b33166c2cc479d8be61f4a3cac5bd24cd0d965468a8b0ec62a12027c04f23da0f020cbc72d202e065c0ca83648dcb294c546876515151a861ce8f448cf3485c5ce41ff96c607fc5ae46498dbe1bf4394871b0e2a13c49c844c9898e13242e791168c8b2ffc5fd459b96521dc43b58c388b33301c6048763180515868858561011d15b638a86df0dfa1ca46ae450d8116023c27f928487830b4c38a43a3839a06cc74542dd812e0b721bacaad0ec62ac216ec04101550b067f48a84855748445c241c9855635940e48f2e855707340e58d5483ff1d8c5b241bd840e3ac20b3ce31043e08746d3404f82ce389402781bd1cea06ac77441bd82ce06f4712804f03fe3be40e28ee8837b059c6a481671c4a013c0e18ee883633fc486d4167809e059c0de82ab1c0606c471f42ab82ce06f402781ff1c9e072c71f41bd809e06f40d48e7f009e06f40e08f2f03ff013c0d38f8b0b8a0924905417182e234840e68e4e82e307040df8d6482cf013c0b38d21039238fa0b3c04f037e06f46aa410396da06fc0d48d30809f00ac7c5809b009e05c46648efb198e3bf46a485fd0cee07fc0b38ef70556365c924810304920ec2155c1ff198e33241558f8a82cf07fc01b8efb1dfa38942cd8cc719923e2c04d84210836108c1d88ef5006a0e8c1e0816683ff00dc7d58f8a82e300ac7c5837503fe1b2c0b882dd0582322c726850d26c2323c6bf42c185ba00ac7c581ff0d9605c41ba821119e60b047a6450d99a20aae04d850c84eb3fc404341ff85ba00ac0b88421081a0dd40278f8b013633440ff8c8b1ca2392c2cc83b1055609246bf82190bfa380c2de827523e90aae7c5809b19a2322c28641ff99a2108c20d84211f16026c1088cf31ace3d1401b80350b420ec42b6824902cf059c668809b0206377418d93c303fe51c42b8858102723eb49d982aa8adb3e2c04d8cd1042233cc286c24f07610fbe2d08035073e4d5c1f743db844647ba0b8c04f1f163eac01b8d210422359a0b1c5b90b7a3a2a038c5cb0349013e02780710d96058c7128cc719923e2c04d817107460ec62a181248747093c7c541719df63bf477b867902e1058e16e80710746393472885fd191600ac7c5804f06ea334404d8543024a058c7019249049e35fa0b1c3750d963e2c1be8162874701c4015804f0d960dd41088f4d19e63e2c160ccd10136150c092824f02e3059c9b08c8e80e3013c206842100e2389477d8efd1dea166c0b88ef907a60b020b8c071009e108c77e840d1c4a3bec2fe83b11b2e108477a838f0b3600b40b081711cea16f48fa8ddd0f92205c42883a30da21b9424f90131dfd05c6027842300e205c21e0c249063648aa0b8ccc7199205c21dac39718750ec66638cc91f16026c033407180560dd402784230842103416e8071076a39447258d7f0bfa166411283b11c0616f41d782758f921f3c3c6886510121f84313864b0eca09d21d8c42319160ec21dac02b0422059c11283b51d1a0f6c1d743b58846084467983b199a205c67c5809b04920492038ccd11f16026c0388c8b00cd01c66688f8b013608446798067849e0492027c06b00563e2c0278067201205c477b8e251df63bf477c83d5005a166c54e88750f3e3a140388103009a0ed46cb4171a01201ac16e81711ca2393c72685fd0b2216e41ea91f910da1e3442a83af02060ed46bf8225086619320b8c06b005a08447a68f5307aa165c8fc8e8510ea040c3cf8171076a059a033c6c71f16019c7128efd1df6166c77c806b1f5600fc0218dcf1dea0f4c54e886f1fee2b7c88590c480cf1b1c7c5809b06ea0b740338e511c9e16441e08d7f044a09cc725804307024aa413a87e31eda21c42b88a9d07920ec21e0ce511c9e16440358fab0086392c1e991f910da1e341d78103076b07c43ca40679f1608440338f5284e70f4c1e040678b2e08447d5803f008637c47a283d323f221bc43a8ff70f3e01d2027c02b1f16) (ReplayFast.packedGroup 6 0x4ac2b446a195b22d443b8876516c1151e155941106ea19ba123c6a90e2a091c0be879527ce08642cc86a90d5e19cc43f85470dde379c350487f8432166433985b10de21a8654b828f0d42296243ecd211ace21a61058d3e9047207471a82a51b6d207615182bb1bad1fe694a895727e91cde7098e03044e35fa1bac37513211b5654e8f4c8d1f1a3c7278d21039e38fa347c68f038607146b2468f9e5e071c6aa464b9eaa3b141158da28c4738fc4118f308ad33fec6f34375837206bc71f419d833e06742b7800b02fd0a3e6098c82810f021c0c48041051e09f47db428f810e01040c480ab012e4fa47d5802b051e05e40e9827913360aaa147c189249e05a4147827f03a60a4e37e86df0e2a42942e78aa8851f062413ac04104f23eda01cc057007209d20c7c68f0ff1033e0ce819f002a48ca049c99320b5021e015818905261b1433980cf06ea086413c922d010e1d1c1af835904861e5411e8f9b0c3615a402a8037204602ac045801d01260f2452c8aa314da16441c785bb214e394c70985fd0c9621fc43e873710d20f440c786d102ca0a3c14f8e348ad31e5430d80550d1e15a47a980e11ca1186e4d08e8c810f0a4c362922d27ce4fa413d8279043219cc2cc82430f2a08f440e80370156022c043809307924134868836905fa29644d086250c36188c56c8a6d0b7617540d7886d1c261b540b24a6d9c9e082c7624a599ea639448538e8c903b166440e8a5909111916875864494b31c549f2864509e21bc438d901b09b24f7a479d24d0c8920761e4847d1342189456c868f955a06bc0dd8d2088fb3d647a98e511d8e359c746859724290dd6067802b03120a4c9f493e7245a1a3c13e837511e611f41a486df24be067469e8849103a479223ec2930d8a48b413e837511e61e5452c8037010e022c826847d033a266c5038a6d0ec62832536d0cd15f92966149827d14b220743374a59a45a06842b7857b14b2515a500ca630ec6297a479c347033a266c258437584fa0a4c362922d012e280438e80ab068e23cc01f9219069e12c468a83751a322ab44c88229035e384a1bac375155d20764c88aad037206eca28479595f23692347c02b03120a4c91693e727d2033c13f881d0d1e4e7436f8b3306c21e5469e909c8f2b1bf436f81a70d8a19cc5929003091115a64cd8af9134229b402a85690b221e547aa4b258a461d1c60692fd0786405c2c78a6d1eb23b1c6b3926f1d1929b64cd8af9134201545e18f551aca49bc762468f8556266c34784fb10c6515c0d2468f8556266c86f81d90d8a4f94347864509e21bc480d871a903b0a4c362922d012e2c9c38e80ab08fa04ac01f80370086493432290690dbd19162cc881d1ea6359c7a283d30c8a2ffc536876518592076551862510392be66bf820b1b212b965ff8a5e95b32d7c5b3876b169d2b2669f8d690456343a562c2291a612ac64f789f30ee2279a556ce4f1aca06b4745481d903a29b23fdc4970ff50aae155921314152966278891a94034a5423e93f493233a2c70181c51cfd033e015818905261b147d580370086033c13d80a5245648b41a0871d214a25ae22b89910911033e11b80ce903b19141ce8c12819f0a4c362912b245a3eac01b827f0086033c0f6868f8af206944b5946f0912131c9ef40cfa45604c489585810ae209fc04d8f99014a3eac0678df30de6437a227c0a528c602845588063089e0d0406542938d8219cc3478f591e9a39441498ec70c02280413e827b245a48147468229103a48b413d84b10e39280676386010d823d343398a59047a3a34121881d9b4a49240d58f3085271a3c72886c11e9a3d64339809b1f5648b401b80431ace3d141e7881d04fa09ec149912b24563a342fd8ab1035a49246d2481d9ace394452c823504f23a340d685f113d11a3e360868f103a09f413d8a0115392a962ab8a06940348b42f893f71546103c2f081a113422a9438e899b14012a961a3855716a92076347881d14b21b7c3608a970be24fda347c81d0d8219cc04d8fab245a00fc01b8043155a09f413d8293225648ac05285fb06862ac42f881310d1e2a94562840f14022b247298d69035a19ba564c22d1afe343c1a081ad02364792562ce4b1e8e35846cf81ad24912ac61a080c4954b33b47268f431ac637bc6f981ad021a046c552468f9d1234c4743868f079e308c613876318512ab611b8a598be609fa40ec5f11039266e4cd8e8f1cda08ac6c2481da7ce1b047068de927ee1b04706881d152e29624cdcaad133608a46d34a9784f6166454e840f154529663608e0d103a4fdc54b8a59153a2a8c2078a01155a08a41058e52955b3b241168d909547392c1058ec0953b3b0c1058e4c952f1b04706881d0bc217cc91681a11341296691685230a2a45fc04b80c5089e136ca1e49a39e9e08b46d049a19c06265e1058e6c903b18446a5872f0bd24dea2e3d15b028d06267f7804f871a29640158189009e3be44d08efa809f29642e3802b009e062440e8efb182e19943e985f7091e3bdc34686988e6b35246a88d968b8f0e34027881d02f200ac0278189103a296460b8efb0dfa268c8e1804103ae078c7748d490bee331c6648997014e2a5ca2385c700be137c27f870f1dfe1cd4089837f15b12a5e5c18af90c3e2e6252cc04f103a29640bc4a6d97fe30aa52cc81d145f)) (q (ReplayFast.packedGroup 6 0xe430782928073021c0678483172a013c023827b04fa00ac05386d503ee15a417d8039154a0ecc30d403999be45ec01c855706ea24e21d9c737035e0dfa17dc0870c3607dc2b485bb0b22033c24186d50792013c023827b014e19cc1f8887f031e10742ec886d0f1a0bec2a383b310ce0d3c06543b38056013c023827d0cdd07de2f880cf809e011c13e808701523edc043804f008e09f40fb827b07660fbc915833d019d0fbe05380a904fa4afc13d887f0ad20fbc35785c92436096436a81a1068e1e541ea846f13fe296c05789ce88df0ffc8ee43ef8ad209f4362842103120f4c34789e88767021c053802b0152013c023827d03ee4afc13d887f24520d2433783b300da3f3c40a43b3940229920fbc04f008e09f404380a91f6e013c0fb817d0d5e1aa4023827d00561b541ba837e83ef013c023827d010e02a47db804f010e011c13d827d0056029c054867307661b1421081f70116023c94a804b1a5a0fbc0fe85710b02246a1f7c61b133615a42c88375178507de206887f03ee11bc1d88ca5191a33ac1f78cf088df328c6458ce919de0fbe1e983ee876709ec13e80a90a8619cc360846f011e4a542b180a5245610b48cb83b28ac71b544cd8aa488df029c054854310fe11bc0fe80a524563e6422785fb085a04c41d98df3194a48d467c8ced24923182237c61b0daa155c4f782479a7206b471f41f7881a063c0fb887e808f013c12386a90d5e011c23782411072175413f446f808e021c02782470d5e1aa4054846f0ac6077c2ead0a52859158e27d8fb5111a158a237c047009e091c354846f09f64362237c02b010e013c123817d0c361aa42b485bb0b221abc36a80470792150c206867309f6175443a883b132209e432880852006515c59984cf09aa04ac3058671085e155c237465189f6069c36a8673285a1fe48d3862380c645fa023c087009e091c357817d0d5200ac05380a90ce6206c0d38279008e074c41c86d50ad221fc1ea8ae50cb611f43ca871521b213c46a890e50311011e02782470d520f04027881b04f2069c043824702fa1aa405486730ad2186c2c885bb008e196c328939d0bae2ccc1ad886d0f1a07b49fa80890e2a188c3ca801700963eec994907509530b3c7564047809e091c0be802b010e1aa42b486af0daa206c13c8b95014e02a42a18ae507aa0f3443f8189083a1c5487280470b6212a4a2b946f152e42942a1845106da0d9c338812b0b0a29b254bd17319bd268e30d87950e6e089c6d6481b810e02a47db8247009e09fc32e82410d5226440154247810e091c24182938be21b12123c087014e150c2068673009e206c3628479083610840638247034e09e4149816b03a6076443f8a970b8f15a40c4824d87a60932149c04f048e09e4043881b0d8a106c23c89a3018e0a4c2e34a9d9a7e2b146b4429382d20a4a2e3c169018e150c54e80cb0e2a04ac2e349a3809e091c13c81a7010e206c3628479018e106c05380a90a8619cc4d18aa327ea01e4554816d03fa48ac7c68027153a15c42bc8581093a15449104aa98f2a15a430d899b00aa2962551c247103607b24d1c04f048e09e40d3808710361b1423c80c70836029c0548673134602249e3801900962a742a89443076215a430d899b14b12a76053854300560aac4cd8a9783fa48ac7cc8571026244f4536c71b12ae135461f4a598b222f0a4d1c04f048e09e40d3808710361b14210841b014e150c206867310fe07dc9158f99026244f405381fd0ae2255c1d889a18aa62cca4abc4cf163107de2b4861b031216442dd83d303ed091e027827f047a255c043881b0152091c0458fb7005613fc4c8855128861bf494249918d420dd64c883751e5e06ac7274247810e013c13f881b0d8a108405486731f6e013c11b8243048d255e027827f047a021c047881b0152255c7db818e92af013c13f802b0d4223ce1b18b32903717cc40d487f98a631441d8887c9037013c13f823d010e013c360827f10fe206c5ca924f005623cc1ac88f310f605b42c2861b0c4606dc46448f38d4234e471f81ad1cfd21fe043804f0d822e5492780a90056022c047801900b603ec02e887f0766422c24b84a910f61c2435084df19c648dc652487f810e013c3608b950a8610b428e8519080217a427f8ba090d3394c1058ec89037013c927823710f919164d18e88848f06244cd824688fb01848bf42478ad2186c123847d07a6359a123d1eb10d234820c4caa31e89021e0438a2f02f2021e0158189010e091c13d827d245a47f4357817d0daa09f4354864506fd1fe630d85690b221e542a388648c8b05f41ba8568848f00ac0c48247010d11366d181af1afd0dfe2ab89ee848f1aa40be824704f248b41bf88390b920694226836110351136a37886309e219121bfc6a902fa091c2b485910d5e1b5413c81a70ce6186c226865b164e1e5402a8bc3044e3ac42ab837f14a116462c885971ca115a65368f52889b091c0be861b0d5e1b549f3922d27d209e435486730b320aac226803701563e3438a80970f2a1cdc1138cbd1d8e103c55193e50b62400c3d78b74889b0aac36a81a70a8e025c59380ab089a00fc021942d11e5151e30d879528221cdc11385971a7e0f547794247848e197413f42478d521a8412388390d1d091e0be86a9048e1c54350818f006e151c97992df0ff2) (q (ReplayFast.packedGroup 6 0x11862548eb0875f088c32783ae88b7281c3b38a0c87df016444b421d843a511a1e0c03b25750b464f789e90cde118432d89ea85271c2438790550a1906d63fe81b5036635920ffc103130a3892067c0cf03fd07de2a381f6818303043d64291846e09fa0c4c4fb28323fb4886417d8b1216144a789450ee225320a7c48f25a21242067d3a115562d82060c0c10ede1dcc5af40c196961db45a74087847a0a1a027c34306921e4a01cc71b09f6023a019c04f05f600e4015804f0182033c019823502fa0a0c0ed83c08067013c0158039006603040678291014e103414988390482053c43e8283010e1e540d381db084201342b48189005e0f4c8ed84d2852700ac02780390182033c1e081db047a0a0a148c289050a076c12083c0819f03040b58033014e150c01c804f019e08d489580a524563e6414185710b0604c489e81db14d9033e0608033014e02a401c804f019e20e422d414f92da0d1c14840cf818205ac01980a70152150c02780cf224a1c9402d8c371f1a3fc40a340cf818200cc2068039009e21f411e8283034e076c2e38569214a108436a941927b1030601980a70a8600ac02780c1029e0a4c0be922b1f32033c0988fa719e619dc67b4293829e013c019803901820a0c0d3802b015210347cd861b07de1abc16881e50ad20a4c38a85910b761a1c21087ab1ca23b1c6d281890f6a025402a838f006a1f243de88170f164fec73480d105760a8c24f87f91e4603c4a01914285a3013c015803900660b44060814f07de0a0c0f685ef10fa1abc05380a9022611bc2eb84ff22223df408d80ed0de603ec2c4858720dd175e4df876d137511be4398815219e046ca2e93b487df00ac019804f00720304141814f07821abc0f2887d05a2029c08983ef00be3df423786df069e1cac394927f1b7a1d12237cc2f15ce1d8457443ef9336281c3b68a0a829f013c019803901820a0c16883ef02fa186c23781ed05061c540be86af0ad2164458d81a7014e150c2eb879527ea337c0a783ff02560d041a792e31e3e44f44ab90368baf16ec2eb886d0f1a01549949075059a0b3c75691430bb71b6c2eacfad028d11be019804f07de00e40608283014e02a40f2845b82fa1abc43e811311fe240c4de84ff218d0fbe01c80c105a200ac1f7922b06860d921f7c02b006600e4357861b05a2150c1b2834306921b7c51985270e520b3c0a391bd1d5a38d41058f228183013c11b80c0878301c41e040c181820b44027802b007209142b4807104ee0dd41a681fe819f33d433b8cf881830304122804e8183116c168804f04ee00cc01c802b019e03041a6802b08b60b44027827707dd116e30782d081830fa406043c19ea619dc7aa40c18152022c060848e85a300ac019840d0072013c1448285046e069c10c861b182e0b443ca805508b6151c1da8569052616442dd867b0d0e10840c58e511eb23d143e480350cca205c8df848e876b17bc1e08587073219841da445b807200ac60b8219034e013c0fb87a108de0f062f385ef048a2ce2019c033009e0bee92783c080e319ec3438f588067116c17d8039092200cc2ea922d10c601c448845d588b6013c01c828285f700ac027803900660bec2ed85d5010f033c1498fcd03b6021c1a4921a8bab013c01580390066176c2fd81db03b2175438a93e50d1a44ac7d585710b0200fc306d24d0de517ee027802b007200cc14185db848208d411f80cf0daa2a141d08f9d0fad0bee01980390056013c17d93e3047a4dd42fd42fb8066116c0278039050e076c17d802a88b700cc11e804e88a300dc95f444f95063cb21d9cb2d0eda2cc2043c5bf0cda19a478f860d21361e5a019c651007200ac0278087006e4f9c9f4922d05063eac0558f8d034e079430d8097013a1abc2b483b30b2216ec22793e3092212341f190970e360f242a784cf0dfe1bf42ed866910da21bc305878d0f7a05040c58033134605dc39b444f8ad21644852861b034e1b54149845108b62f0c488875b1335021e01586510072013c14181ed0bee12449fb8087019e05f436a887d03120f3c4354087a7d24f9c027865100720a0c04381ed0bce17dc24885ef00561a340be80a5089e2ce4229867908b61912346c4910daa1f5c54246518072013c3468491091a0ef43288037015609149404651809e00e4346865102fa08e47d59097007e4b22328c087009e00e41a68651005609dc337887d0c3606b47288c310c421d9c53843ef87de19ba3fccdc51b6e082c6f846af9d623cc41058e3e8d1b1944027802b048a033a328c0870c1f00ac01c834d06c917ee86b8c168ac73a2476182291e9d151e2a3876f0ee626622a3c9810eda261a043c04f00720a140438039009e124424683bd0056305c33286df04863032123c247289639fa123c2471a4206ac6aa43ef87de19dc7288e8d035a359a1f7ce8f1ca606b46b44087809e00ac11b8219010e069c9f393e90c361b541d983ef052611be52c856887df00e40158c170bce17dc2f7845b0cca2ce21d9c05100aa21f487f879485f71a64149c2931e9a1a1c7a542938d1a1a4c7a941f7933e26543b88982819f033c7a786771e99033e340868d1eb1021e01c8289009d011e0308b2a807300e404380cf0906013c023827b04fa07dc3629139243500e6043804f008e09f40548fb7010e033c241804f014e) (ReplayFast.packedGroup 6 0x131e01991ad098d148e060818700be00cc2e481930cba148c3508563a35a05c2291c05f00660d140d1800b0f96131e0b8866e832700cc0608187235a05c47e440c1830e017c0b58033018207540ff90a5098e0e340c98c370d9a109426c84dd20364f7c2448f9f10822cca26cd0e320061f120c9c715032605ac351844728a6438c8018848898f017c019819502d60e3412b8c37019e305a060c05f032a064c0c3816b00660e3413684c70d9a109406080330d9a109402f816b186e19cc0d383811992331c77c87351dea16b402187af0ded030661b93931672148c2d680c112d509b61c681ae830f061c02f826d00b6113601b808a84db061c2f8805f02d600cc34f8c3710f6136435986b5089a1a8457287e104da4a6421493f689b300cc0c386b507190e861d08a84830f00cc02f85c50b4605ac0c38257186e13620c3c033089a017c2e285a302d60d14650801b030e2ce404f41879942006c2e285a30bf213ec0b58603030e47cc80d8e3a889b17cc22684c7186e017c01985a30b8a05ac26ccb39182d131e12b805e889b017c0ed838c87d7109424843b5847a017a1bac16b0b8a168c2f285f886cb394c6bf822b1c25003630485af001909362068429049a086a168c3b50cf63d3a10dcf471b3e08ac76041f7a472059a067c1ff1671030626384d9239d017e060805f03ee196c32e836527ea00cc351869f22fe018c6ac83f1019e032c35281b5089a48e41a7940f05a2086a1b2c05f006607dc34f86a5036a1134060865d247208744ef803303ee017c35281b50ac5033e34f86a5019d07de0fb81af8d3206bc92085ee8437086c77b41f7871a07dc1418033071a017c301862f195615d4691857716ad07de1a680c181820e342fd409f813e0d92060c1f70066017c060825b9e3e2242060c1f707d60302067d18303d5030601985c10b5e488c019805f03ee0dd42df825b0182033a2e0c5bf06ea07dc02f80330c1e096e12d8dca8b7f07dc06780330c3616bc2df83750b81186e2df837503ee183e22680ce8b7f07dc019805f0c06168c2df86630cce3e1c31645c7811e4b7c27d803d07d90dd601985c703ee46b41ba80ce8bf707dc60b45c783ee00cc02f86030b46372c2df86630cce4dcc31645c1889a488c0604591927624f43b189388ac71a7c0f441f78066017c352838d0066460c0fb44c989e21bbc38941f78066017c352869f03d207da22dc153166511260958b7a888f0e5c1cc8b4283ef017c019869f0d4a1134350405f83ee00cc02f86fd2752038a0fbc05f006607dc1d1c609052307fc31741f783ee00cc1d18291084a1b321d9c01522650a46019805f0c120a4413c912a874700cc02f860903fe18d2148c05f00661824148827b225507de0fb83a30fba00cc2f991ac8747493c0fb42678ec22f220fbc03303ee400402f41f7982e017c0fb80330d6a483c30485a30c6a178424d844684bb026c81541f78be61a820c7c2d712220222081c10303ed027e04f8767031d022e2f985f1011506d68c18032818306d40608e7483ef3bf433d8ef882071a0c34a8f54818306d41d18d3080bf00cc8c1805f071a099c36f872900661814081805f018209740fb83b3084a38343a281e887671bf485c92c323aa13ec8b4897e84cf099c02f838c84cf305c081c05f018217cc0f4405f80be0ecc01986df03fe218204fca8f0eda063a02fc0c10766040c019845b0c66099c2128033182e18cc215841f012e07fc31786050bee079402f809f08923df4065855309622acc2b18a9d19c2044c78e445b8766040c4cd844f88b619e2081c24302050ed634986811ea9040e61b80c104ee0ecc019844f03ee0ed4081444f876603041f5c277182d0ece01986bb1c1a1ad4060810300661aec060827904fa0aac2b185571bda2a241bfc765150d099e0f690a526ba4fd2081c6fd03da07fc38d8e27099103060608103071907fe2d5908083630ecc597410383620a0c060810303620d3406741b18182040c01986bb036209ec4ef41b186fe158a081c0c1071a040c01983750b46423442f84250af216142c18b39089e155c0c7ca89150a1d84543417d814e06c2081c103071a0302081c0330d6a0dd2060c17d0182063c0be825d012e00cc9078103089a168c01b81ff05ee383494a92df07d607dc60b91af004e03dc2e08b3884bb087412e8afa83ff015c64f821d15f505f60c781ff02fa503c2e389e70b22498a0bec033031e11343598e0d0b4607fc0be85c704ce1f84471887a8b8f39d474e82291df905f615585e102fa21ea0ffcab1031e00cc22686b303fe3bdc8a08e88889b1a9c73a898f1df107fe0c7810304ba4a5422c8ff4820707fc0818e74831f09fc121899b031e2beca0780330d761ad42e391df0bf610cc2268d848bf700cc35a86bb23be0aac2ab8b8d22ae114a0c7c18f051117be3b78a868baf2ad432641af94a21db452a418f933600cc35a818f1b0a36446d38d7f1b4616f43008597035e175c3a386a08baf19cc563418f831e2ac22c8c77113e5063e01986b50d76063c01b91df0b8e10cc2ab88f90b2229d22e3ce8f1eaa06bc7294591a31a44a400e80aa82cf059c80a41cf8b8a172c70489110f8907260e48ef91dd2073c6a4417182e238946a481c71df10a4e149900a8a8f506457244d3a09a38240d244a9956a1492237c4b11389)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7c88189b082e304fc08d405f80be05c43bb8a2280bf0a5427b90cb00bd019629e84f502561534082835d0e02054c20c917e80bf0dc429e829500be1ddc41b845909ee09b40b8875f0676019421f82d105be1ba499588a9114e211c44590ad1ec62b8c321835715810b4614a875f00be05c4136877700ca0dc419d832305a209c430f8353146e0b8c95842d18a7a20dc37084212335019603282ab85be4e344548847215a2702032c53d106e1164191806509ea187c538853705561cfc454882b209629ea155c6e1027e3f0a14ac29500be4d4ca0a826d02e21d7c1918fcf05be1ba4155827117550aae1718a36852b1ddc0b88293938205544ee426d82e21dfc129c7771519086e1ad8a8c83ef0d4c06041978a7a11dc41b4171832e017c3bf875f064605c41a9819d0876073e50f8271141e26ac18182eb20a1067629e883708b213dc3af819d06a61c84138861f043607dc51681cf0c7e22246588a29110a094c44341f786a610fc5158fd3113e3ffc1ab9174833b0d4c519821b04c60d5c504417180be13dc390853d0ebe0c8c0ce8fcf031205c441b82710c3e11640fb89a517220b7c61e826d13a6494431f89d119622224442888704a6273a136c4f7087e13d44e889cf1fa6227c4538fff111622bc34e89c50ba2174c5d289c284a720b445083b90a02214a0fbc61f04e205540fb89b7049b18fc8ca8885196107de390853d087e13d44da89b303623f4c61e889f114e3ffc445900d0d3a26a42e885d3174a269a0e4c61d1fa5067602f877f0ebe0c8c0ce81f7049a4d4c0e482710435072682c845904a611ec23b81c884b31ba442242538e4228b416f863f08724e32126c3230efe017c0fb875f040309c4100821ba33a0c0a100c9ad02aa27220fbca3311d603049a98a7e833b017c3bf84f70a7a0c8c0ce8a1f106e13d421f8459233206249a98a15141e285c16f8303073a2df20cec75f143e06249a9819d138d06c639082df17221ba44d981b11369073e51692511455072616f8a29145606d637481b18c3a21120ceca1924a206744448a16833b285450782df0772124c27190fa832f0dc419d4189938e05544d54187888a188a0b8c77f018305c40608a9882e305544de405f80be1dfc3af8a8b02e2505454741719f9e0c8c0b3c16704e2416422c8383101620347ff8a350df23fe43a78b770a1218e453c927508f629bc531927d08260b7a0b3ca3505c6288202fc77f0072017c54587770646033e1a98a8f144228d48da83571415017e01c89bf019e1ddc3bf875f151e291402f88b91022059c1788a2080bf4724827805e82cf0c8c1c1933306ba28d4a368a20819f1dfc54540c182aa2762043c2df1446291c391910280cb04fc739405f946a0d74505404f82aa276a01cc9db02aa26fa019c46b149500ae015800d8072013c02f8033001a3f340ff90a50d761a9411f847d26ba427c31a404f80be003401c8033195608fc7e680610e2a07fc84a8579034a1c046ae40398072017c006804f04a605ac8d7803723f6019407e8293209901961298e09269100e602f800d009e01841c6803924324814043817100ca1a82043c05f001a013c12c806100724814324805f001a013c0308039240a131a027c03900be003403080870be603040ea804e8183021c2f981b503e1021e01c805f001a018404381dd03aa134c1c68c17193a1f12043c03900be0034030838d010e4be40328c16810f017c0068039071a01840eb8c1710aa0694032c3610e3900e6006825500bd0036006805f018201940ec803880cb017c00680c100ca00e690585cb00b64814269803880cb017c060800d04da07540ee805b009f073c69284d8801b017c019804f00ca021c06080cf001a09fc01986b524be0d241a7819d0d1e4792006c66f107a1ad40068ac90c96071c8d68364801b00343474065809e033c0608282809f021c61b80cf0182017c0b58033009e019443d85632472059c4ef410382ae26a2032cc3702d619bc41e81670c12003462d81710b8a168c90292292402126c381801500ca3154100870f0529013e0438c37019e030402f8033035e040c02786df02ce0dd42b181b0820707dc22740878182033c02f85c9243600cc30181030d4a021c1a486688207017c06080cf243600cc081869f209a061c0c4819386c22cca0c3c349039219ba081c0c1019e017c2e4921b0066180c3348349035d033e0c38c3700be040c0ed816b006607fc067827d03261b7c86c8527166e065a0c9c103019e09f401986bb00be076c852818701820aac2a392391ab22b2432583d30435033e02f803303fe061c61b816b03264d140674193830e017c08181db034e0304019844f0c660e8c564864b084a0b4412641878066180c08186a50521040e06080332472064c0b38c3700be05ac1c086df0c0a1ca43a2810314121b34212818703e10e0606080332472064c0b3883c832700cc1c681af0d3e460c0f8418980661a8c34f86030182062457283811a924a6c77c40c1876a03020c3c5af0c6903060c3805f0182064c02d848920c2016c82684ff28ae068a244c05f030e03040c984890a46305a244c05b0dfa1222291c05f0326016c0608187068a068c2e5848985ae41820c9c0c1030e017c019852303261b342d691ad084a05c4350835f272617346068c9d091116b6060834d030e) (ReplayFast.packedGroup 6 0x92c023423f847e11f2264c6fb0991151e0ea87c28a471bec40f44d38072401225cc4cf187d128619284b8837706ec742449b94ba48a2243c2bd198112068848bb688f71bfc4f6444f8ec220920c1c1831a9910e606180c721b900360068f0088271d7c006423188ce2922093c1f50e4e098c32091c9116222d440187df174e08c40939104880f150c99043d9a4f64a3a1ebc54311be42621dacd2b243a3f1a1bac647207647621b2c9bf02b62952168ca0b018629e2155cdd11e06128478841c98eda0722049c775236e024a149c12920f109be30f924284b313c41eb8bea823b03e47d4811d229d08060ad8a9a839314c49368465228906d601c8b32836307d41308e2f1d3606ac73541679e26033e6e68eda81771d840e440878a6e021a032c6e500ca21c201cc0391fdd021e1ce84e30dd2415c25140818e0203f417040658dca1da43b78a8e80bf1da4a3640398eee021c05d8f910176416422c84f9010e00e429e878300be1d7c2a6832303621dfc040848b00ca059c1378201019e0fa40da82590c3a072416f83b5113e3ffc422902d0dd22e8a0dacaff160e2c340da8b0e819f2fbc5dd8bd909362c42032c48b025642d446f8064810306c405d84f9007214f43c1805f0ebe020427a80cf033a0dd2137cc21182a2ef45ed8b1317e20fa496d425997da2ee45ad8a328403301c6048bb51612113c5f440cf818e4344067820111c643720d8c0bb20b2021c01c87830ebe1dfc0d8847b14aa0c8c95484591576096413783e9033a0ed416f839d108a42ec37488b1082640b45d1426f87d230245fc82df176a1c844ea884316d22f5212ccb0915fe2c1c5868259162106c601c8783010e1dfc95486330176416429e805f0a9a122c042808104de0a2429140878eee021c05d81b120b1021e191875f0f0600e43bf8087017641642408477052606741b24293983a307c5fe8bb91822302c39084e31086124c1dc80dd21f6401c51940bb8f0602ec01c89b0810f1e0c19d87830072017c05d8293010e2732149c293152102ee3bb840707b20aac08580390a7a1e0c02f875f064613dc1688497113610e447188e71496284c52b85370c3a275441281c9144e293444f87011ffe134c9348089017627f221cc77f00721e0c529440787b21dfc155810b007214f43c1805f0ebe0c8c5298a4b142627341d984f5149a10e43bb8a568177417405d810087d314d416f43d9821600e429e878300be1d7c2a682930eee13dc1ec84971136223c44480890032006c26987070e023f0c09d8c3f06e90f663bb82d1821600e43c1875f05a102ee05d8d78855700e43c18a54852722241d94253a53a1e3c2cd40398eee00e2126c54d1edd086e276889b09a60222032d0d10916019406185ed06cd08069fa90d080cb03e42458fe7220e3fc201cc06520b211643bf80390f06017c100821b0c662a345478a7124ba187c12680851f22299412c82de849b0a2465c89f502e638aa10dc2010efe019482c803900be01ac3af8197111206c40638a8d151e242c53d8a6505be497430f938d0dd2138c45483d9108e174ca2689f501ba01fc03c900f01ee4262100c0391445021e1ab90d100be065c9fa406580720a4c3bf8201007214f402f8323076620dc1f1821b049a2704444812b09ee14f43af854d010e288c5238a710dda492c03282f10c3a3f2c4918a36849b1dfc01c8252843714f401c877f0402017c1d9821b106e0f8c27b875f14460aac09f924a840300e454741cf806a37720b3c70101fa17b4803848725f604ec90689510faa093201cc3230ebe017c01c877f040204fc27c843f20b214f427a927d08b2153480380370156101c04b92a1023e428426d871f08ae18e40b381cf1ec6410c3a64201827e151c01c905900be1dfc100848b07c634b41f48081018e1d1c27c811f20be1c649d68c410a7a11022a3c13f0efe00e402f90590402122c042932d0f060a2431983e31a5a020429e875f0a9a0c8c8038167039e187c291cccf061e4282100c2010f060cea243c05b1dda4a12126c5290dba4baa100c039027e04c482c84f90a7a153420d830f253e14a20e7ca1f133a28ca0d8c4211a59067609f900682cf059c54540cf81ce3f7a01cc7830676067401c877f019e14f402f875f064606c4060818902aa20dc100827108b21c0412684d3136e13d442441b1833a00e43bf80cf0a7a017c3af832301820624100870109a6212444484f513a249444e9419d8efe14f441b84590072033c3af819d018206240aa8271049a26dc0cb847b0361067601c80cf0ebe0c8c0c492b7134900e601c80cf80be0c8c1d98487019e0d4c3af819d039d033e02f83b3090e0c8c5458747019d134e02c805d1f450ece1d9801b10910ece42483b30016006402b880880ef04a403b44c78a6e35047558fe50a1222943a143b597660ed4600449b825223da244c2e517b1113e5ad8bd4876b27545e9436586ca0ed221ccae1104a0b7a02fc77700bd0b4619182d0882730845de8c151812096460043b594ae295451382df205a14d41c04375939a295c52a8a39144e2d6c50942d194ae0b4452a426da8da284a02fcfe906ea017c3af826c8747167c140426d89ee0c3c098854d064604fc08d8a55218209b43908a5687033f849bf43759fd20cea1b2c61f14a90b46390826c852b125c575426d9426)) (q (ReplayFast.packedGroup 6 0x15d42c8817305ca31e46568c8707ee18d20b3c0190a0611e4464858502da05a40b5857702de05cc1728c79195a24647118c870c6a0a34130830d1285006628185890b0a05b40b4857f0aee00640b3897712760d1419e8173129e38bc4be4167803211e4281803902da05a40b5816712e624dc0b98d2b0ec625ec1a68343128238bc4b84167803211e4281803902da05a41a28349067a17b42ba859102ce05cc71182f3122638bc48e457582d205bc09f8af682cf1644130894d0ec6254a00cc50302ce05ac0b481e91892004400c85f70bda02220b3c16908f2140c0b581e9007216142bb85f30c5e059a273c13f0e91059e0b6816912ee139c519861f02cd140e1c2847889cf25cc519876d12ed11e6467858502da05a42bb84e70a061964317878102da05a432c85770b0a18d4212897508f2386419b85571331140e27388cf0b1205a42bb816f071211e4161833706561bcc4cc897d232e0d0449481571265139e467858902d215dc0b784e705861bcc1c491aa89cf16140b681690aee196447a862e8933083471c447982da05a40b784131cae3c9c76682a3040611ea1ccc3890e510e5600981a5002a01844044267979a099c5e34377865e288217fc0fb0e0e4a14091429b8a7a00e48b940c783de4e1c0f340c59c9211ec1048ebe804b413c458880306560a3418081f509610086010837706f63cc2010cefb06e63bba00dc4e72341004e009801b018e42bc47e40138042004c473401b804a006c4604025804a14f49cf8903004a14f427b80c70a9e0314095910116e6237c21f855f0ebe11641ab88cd0f5a243c48488d90a0623ba062c0131bc2239a012c0130036459c473402180362552009c013004202ac012834306820cfc32140258a8600947f4801b1af6231a012c0c70a9e04ac1a788de8037031c2a792470b0e009414d80c527d211e42a180130b0615d400d81810c5e126417f824507310bfe06393e90aea031423c801b0b0e0e5469686f30026060427f843f0afa0ce409f892105fd12669f48575018a11e4063801b0b0e0e5469686f3002606042a184ff087e15f461b8499067204fc490928a8933090c2c185750c5e004c0c08399818e153c1cc84990636196223cc0c708f2197c706401b818e4fa42c185750c5e2e5423a83951a5a031427f843f0026006c0128dfb0a86153c2c385fb11be04e409e811b20be43d437984ff002615d438c81810c5517ee1a6857d11ce1fb447e437986f2104a2c5c13f124115f600980250b1610e4868455d8aba3b841bb8f188abb0dec1b98ee2872f1bcc16142ff92ce25840ac892e818b006c0638399072e00842ae857d05fe03143ab84568afb4fa42ae839709fe031c2a784990c8603e426f87070876161c063854f248e009414d80130aea3f9c0c0813f058515769f480c70a9e004c2c18499072e00842be85750aba190c2fd86530cd24d741d88fe7030204fc32c4653a7d2031c23c8b95018e4fa423c8e0d09fe0e542ba86531a5a1a0a2fdc0c70a9e4fa42ae86430f5617ec211812b050a0d0446f47ab818e11e470686a51729190e063864308f23a522aec7ab27d20e5c063911b0f5a157446947ad919a099448147aba7d2031c1cb911b072a161c2ba8d2d24b60a122aed3e905fe3a54063801b004203147c38397223613fc2ae83eb018e161c2a79247004a0a6c0098499004215d41d881810cb21e8609f8d028f2b1004375842c8e8734cc3a143ab80820b4c1d58fbe8ea31c9c37c875088631edc07a8129029a10c4426475181ea04a498887508f270d1c3c090df069638142e5478f86663cda3c5d17325fe10ea333c6610ccd1d6e09490f68e8702a40be473f86661f0239bc53125811cd631b842121a91ca6a0087291cca083470f47298412085476d472582b2230a387c0ed22e51c261068d7c8e0748ac32c46f7814202947cc8528895b21e4256464589d2472a28cc6451a0905763eb815c856f375428c82b7054236ca0cfce09033d0e9623a83a4855b0ab477046e589f21a047f846b38f0200aa353c72327ad1a8e37480df221d1a6650e8b5b14810ea61d48ffa8d2b1c8c196869385be021606e938a809317dc6e08085009245da176c1a705da01b40c2808f1a5e1e4ca1f92191a191a3e73b89ae8d1b1a2477c468785863f2c16a45e78bce4e3a341d0710e351a0603c94588cf71c5469a83c11a0919e637f84fb2709099e1338bc48cef13fc30787150e2e489486745038c3a1be42814663917a2354485946d11b50ea607683a90cc519b6a368a1e8ccf0a341968f268ccb26fc3278a868cb71c8c32d46639a663e32330cfcb22ca0a5a32dc32d22050f0e19692ce877f0efc1e1848a8ca3067c91492e70ade1bfc58c464f82ae276a325c0f5203a40b2324c8810fee40b2322d2091895190e6de8e928c5b0a6c16141218f223eec31181208c57079432c4623802e2b5a30dc9d90ece2772307d34b0782046a23dc47d1e6d068623d81a08bf715f42c186691c1917e63b18a448bdf257c51145e592b225a22e6c553243218ac97345cba1be17cc13e93d30b6606046f5800b034a495a2e4c6f9285508ce13082328807100c95e45c1807a408a2dfc5e710a916b63b49258888f111c8c745638ece51da28cc2b5103909ce0e6827288fb0e1c952418384be060a205c519081511460ec8450808f) (ReplayFast.packedGroup 6 0x6b4741462f8c5e39741048ed28c5f08541068e16838b18bc0e28b3e8c5f380c0dc8e3e8c57081468d461b8426081c736460d8eae3c7a301caa105ca0bbc1798aca87330e6432c4441802611022e8c33706622d3a2e3c3531f2516762d593968a33069c28c4589a6ca2942158c589190e33941588cda8b1316246618c948b130a8c15e8cdc8b0b13fc38c453f8672038a237c4cf09aa35d2072c38701c90fde6658cd518d90396655811f01ca16ac9c1853f085204fc9d9413b827e32fa072c11f07ee460c09d840d0852400409f8ebf1c3e3b7c7678cbf1b9237dc08780e487ef460c0a1813b023e0ce409e813f197e287c23783f719b2326a237ccd7040632621fbc425085635d49038ab325da1d647848e6704063c520a1c11f083e10ac0a18cab27060e2c0ff8861027a0fac0ff846f240d099e82f93b481cb03942ce4143823e10a409f898c827704fc3af81ff0276047c31784290b2104ee3af81ff0c5e181c30282ed04ce047c1f5833907ee04ec8c1892082771d7c1f581ff0c5e181c302811f0a86050c09d846fa27a133c38b43f78a8603663ea80d887d7131426a871686ef0c247d440c5818a41143c084ff28ae172c8a5813f0236417c9508037223a1432081ca1d22a2271a062c3770f020e34062810306de3fa48d886fd0f020fdc35482d682071e041c68fe9069e0ddc522846f0d4a46dc394810308260cdc21d43778f020e347f483eb06560dda237cfe90d660cdc197846f069e48ac21d81038f020e347f480c5020614c452387630e421ca430b86b50e2a1b8439e889f1ffe40b4512446f8f020e34062836f1efe46c41fbc01300323dca176c013204218bc2c286031671040e50380c504fa0fac08182ed0be213ec86c836e87d70e241c2802a85db09f450380c50712040c17683892006137427d85f104fa48b47cf9061227645fa176c2ed0207040c5678ae685db17c448f9003214a137424185c71f3d040e081832f17a22d141768bf282072f945af82ed185503161c2833d06920d141a38c71018a3fa420991b1065e2a1c3278814818b040c1a2833d18e20d1c1c4838504be48ac39480c507d6387c14186bb0d6a424476a81c523c90fae1c48385068a0cf49158729020631c41a382830d7642441fb4103868a0cf4915846f24c20e24431827d18e20d1c1a483852362027c053872903fe18bc1f5841f0c0650c42298589020600ac0fa832f1dba193c5c745898712281c5448a8503ea190476e446f8712218c1a2833d18e20d1c1a483851f7209f431987290b123fa40ae8491186211bc768411f823e0e1c2e885fb8026004414081790ae215cc5ab45d185a6047a2c8c5810c1915d626a90a0823f18cc01c811f143e0e142ba82670b220d3491585d10eda390c5d792ef178117465e38bad04de2dba2bac633023e287c8cc8385070e39946848d0b1e26080c2ba8eda8b230d0c133c03904cd15fe3b68a20823f0ce408f44e79466188430f8be0823f0e1409f811f0ba218cc3a482bb24a9047e2e88633023e32b408f8145027e139c3198039071632247228db51c9230c42ab8e410922179401b93c50236164208fc145027e139c319811f0bf615fc6dd82bf1cc644847dd45fb823600dc2f245f7857e38722f2c7d50156428400e8bb08aff174409f863315be043c1c28748823f131426b8c9318d2047c2bf45d189ce352c2c08a3f001e3eaa2bfc10f15bd139e2bf8633070a139a2c8cadf01be0b7a273ceaf195a0a9427345898c36055c5764587991232141528c688b0714a489e84cf156e428a2bfc58b1f6604f40a28d4b0ae2160430886f3227a46247d54575867212067d9809b027a05146a143a187424a1c240846514d512069438a6688df09dc1fbd1b103ea281c081c10308dd0e5e2408d56836336d40868d1e819f1bf438083668023006400888e2804722b47404011802204fc011401180221c94008815b1fce22f2011c397004625f40d88011019e2bc41fb40cf864a05bc171875c80470e5c46d8011019e06c4011857501da1a52011c02303610e5e1cb85758aea00421cbc1b1026216240b4857702de3fec1cb457d840636fa2bac15b117915ae3708503a4f60b7a0d8c1b111860564008447983ea0c9c76643f782b624a20d8c0110876056c48b40cf80221dc44824011802223e2011c16902de008a008d33d00320044471402383623752008c0cf11f200444618155119e033c47c890b002200e412f8019117a442c2f6875f00460fdc0988ffb11aa267448243f792e225f4171873e80470bf41b44011919e00440b5816f11aa0414a1740118046004414d8c6b059a0fdc31b86c3007214f4387875f00320a141ab866287ef00e40b4816f1899033e06788f8856f351c8dd8dbe819f05b40b480390cb214f427b85850aee157c0679048836305a40b78167856e208a067c4250ad5006623c838708f20e1400c80cf126a11e401c896502da05a40b581b11a5617941a1834d02cd06c60b6816902d60d1419e8167927e06c44ad40cf88f200e400c896512d214c42c2816d02d205ac2bb81e90ba217cc2fb8a1f0c5e258c3b6861f019e217200cc1670032140c23c833902d205ac0f4858902da00442bb816f028a04fc49093b30bee41fc2148eaf051a236a0b3c0190a0611e401c85890b0a05b40b4816b0aee059c1a6833f0e66))) (q (q (ReplayFast.packedGroup 6 0x35cc2618497000e0fd4873820b05650eae206827d04f2023430b81ed05a60a041d5856f0ae2163c33883f106ca215416f89b110bb270447589ac90ab023401c832302b60b7c3f08ae114ad0fc630782df07e211ce361871487e3023406f867300720c8c36283f10ebe2b742398c1914fa306a239c2f11a2637942398de28c1f00e45738ad50c1e2b32421c1e50236201c2f98839870a0cec1ab8284900f00e4599880704fa199430f89d8900f00e4599827d100e187c332480790ee2a123c9ca9502b62c7a26bca2503ea27e2057c0af033a135a3b3c30905c11c9635c86b52099192e01d859f030102be057803902b228c226bc155029200e493943d98a0626ba057c159015d0ed6918939323c502be0a483710072192c59980af04e24c4c9ce8a84815f05241da837107b200e4599864b06760234171832309ae2a141ac80ae87b30dc401c8b33011a1b8437483d8815f00e450384ff1fba154416681490eea48c49ce8a75019609fc4f78651015e457a325c371076a0cec098808d05c60524008803916662a2418187650e4223ac45888b90c964a3c4508811051603b48b1940d254629ac98980a70e49183e0468039157a2ba413183030eca22e4408940c8aff13c463344d78ede2eaa1ebcfdd27250ed601c8a8683ef14d47e8408d811a00e450e408d811a0ce441c81f71086271a0fbc08d0072052419c928a81eb1be407a88b103ee22ca0cdc76708ca46544c5408d867602341eb84d70f2628440ab834d01261e0472181f5070a0d24754884504c20ed40628a9e811b1e4c1eb808d033603148a8419b87ae1e0451783b4811b0f5c13d8781033602341da85f31bd61b1c12b9256876b1e243e98714811b1e4c1eb834509ae15fc04689e083371e4c1eb834509ae185c2bf91ad0c1e023613d87811a563f1c1da819b006e0234a2b460f86462cf459d8b47166a14c44c4457f8f0204fc874915089af0f5c3c985ef069a4544888939d0c1e03121ebca1f0afe287c3c98a1107ae04a41a68a2113ee14c440343d7823e2154008813f027a02a480784d701f603dc1eb4855a2a21e4e4e388391086271c3c9834f0bdd21162df85ca907320e4944406381de125c35487cb00c61d02421c43b158620ee0ad8a12875b03bc1d64793938e20ec21d89ab1072284c5b888390f26283c1a38a128f27284441c904f1162284c4508a2124da287c3c989e10c920d2c4fb483b938e20e419c8a12907310ec0ad89aa905717cc36448258b521b22411c6b50d721c52216c87908590f4e2098cfc879b16541e685b926b106ee2ca83d30375207e37c9028888b12749ee84450e8120767dd859a8ea30a6c0828f9f01d203bc04b8fa300c6009a336c0970cc513067e58791201507de26083b70ea1061e542906d01830b045428399030e2a3452989bd143e0bc40fb8a330df2030454583570666420c50488b91022502a0fbc1f714a5061e5468a43030e28cc1cc866d1379061e0c389bd07330e6488541878e02294c545853d09ee153450f865b02aa0b7c4ec849706ba041426f8837030e3e7a40dc4131e6d1f9601b803f1ace04346f84785a28644fa3bcc4131d9911861ad8c1687330dbc50f80110ebe294c1d49415073228cc80380dd08c22a2c16f8a8d0d0f14d4374872127350e66a0a839888c30ccc545439995162674546436f8ef21d7c1b7900f20be046c07d801908c20ce48cb8131227e05f428a80370c663eac1908399244a1e142c244618032403c07d80f709ae046c01b865f08c20f5c28a811f028d118608d900f01f600dc07b8dfb09ae417c27f865f08820f5c0a2863307460e621b7c77909fe1d7c07580ed0022287c1b7838707120cfc1a284610fca3edc2cf92ed0d02133c26a866302820262230c687275a1184655938288c30e64668813902823c947d98cb686df287c00887790f0613fc40481490ebe0e1c1c4846106de48ac3808fcf07461c0c63e87fd0c6622640be4461828204e400880ed01d613fc19e8461014e05f43b68079008a206c8008cab0caa3da49c1892490370e646688f25226241cc2b890a30561118627f8633245a02ac7d58399013a05e41d191590092137426784d5092205748c893bf1e0a2dfc1098460901b00dc32f417d815205f2404c9d909fe3f7c86880970022198c02b90ca875300e493d8d2d01da0ea439a93e4858b03e42a98057140a054c16280cf26d51ff600387fd040a080c64547fd998e082463f47f9807e04e46ba90a08fef1fe43fb8f0a8ff308141098ed28fef083475047ed81360ec491647dd88263d723a1c1411a211b9e3a191c90a0a1b9a3a1d11323a5004e00987428dcb004c37243a980260ea23ebc013233d0476009811c84a7004c129424d802609320bec01302f911c600984708b37004c2cd474180261d023e5c01310111f0e009917c8973004c25c47b7802648ba3dac013154d1ebe009901a8f5b004c5c347ab802644523b6c013218d1d7600990848eb3004c6f44745802621ea39fc01320491c960098f768caf004c32b46a980264aba080c01302011a5600987448cd3004c86d466380263fc232fc0131f19194e0098f948c9f004c7cb458d80261632013c013004d105641384148c370c2c1848cb288c3081c30d846109cd15de2bb933e8c87346c6fe81b71c2106ae10a86431ab606ac69b46438386) (ReplayFast.packedGroup 6 0x130c0208179050216a497088ac87ef18ec10383f68b5f28bc8d645758476315a29dc8d301ae0b0c0cf420f871200aa101c203041e14ec086862b1a39080e2ba8203021a39ea101cd3b040634fa2bacdb7021a3482107c20f0412461a29dcdb1040a36ba25cc63323063dac29d84b9119a234a29dc5ab097218cc31a86090c0e181429d803f02720504a14913d0f0215d4850838d09aa423438d45758986133c1e980070e36081410486b50be646b463f453b8b5618d430286331ed61bcc85185910a8213c48c490bf0aea447225cc11f027a04fc0a284b92212355c2d585910dd642fc26a911c89730ce48c18145027e04f408f808d12421f543c083eb03fe1b5a137c61f04320a142d1826f1e1e190425c426f84320a1430f85a304de12e625c81af1e260d6c3c344b980723bec19a835b14ad09be30f8219050a168c3a387611e261e1c01c8efb066a470c529861f026e00e410c82850b460d6c52b864104de14ec32c84b91e1d14ee01c854d0c6614ec32a85af1e3e235232ad2071122334a137c21904de096c7524615800e168c10c82851952294c0d78a551d5209bc3c38633204232ac2a1861502561bac9039095111e3a9c16f86e9011a3a741ad832f1471185652a826f14a214c465488e3139a4d0c51c81310f6e4e0c50982df0dd23a9a2d1c26304ca294a216d14d085914663c088c1118e14641c486550c6610944ba86150f061c348e285a3125519561c48633084a25d430a836f0e1a47142d1c6970cfa236a28cc709002223041c488c70f0223243fe8c7d10ee146446c852702721d4a28cc389118e1c2432a88c10f021ff463e85a310ee004446485190ff21d4e220900e8a3315bc1c4875325da13fc42e8319067e14649e9892513c11c263c18389118e1954460878111921ff463e87090ff2149c3a988d925da0c64492810291b725e446ac8d51df92366464920691ab082471648d385aa067a467c19f05aa0b0c0a087f90dba293a466c19f149e0b0a464c42b0c65231e460878101c9230e75e8ef11c8d23061c483870cb122b605380268d2b1a540f6448d891a22b2384c2d50205006600c817c8c87501433144b99e3e0a021d0d13d09721c62123c45907423e740ae41cf8b2a073a0dbcd8115f2085438441ab8d5e091c0d588a50c8606dc1068e06915b0e8436ac6d5115a083410a8e14915b3b441048e58914b346c1068d268e131c246c04899a80a05f244bced71eb20824730462fa45604c439b45698c42187c53741fb8c5e15a2051c0a503f6028c0fc488d89fe515a43bc037007e046a381d2d70e05211643b8c7e8cef10a49d945ef8b5610a423544318a8a1be48279179086222da0cfd41d143a2234509819f138e0d2c4fb808d068e283c21d834f144626ac51085ef0c923fac4f0419f944222345098781111a284c0cf827b011a0e320cfc88d1426067c7f48a1c833f22345098555033e288c3be834313ee0234508832f03ea48ac3bc419f8a6227dc4468a13011a1d8c3908897141e055c81689ab116222843c088450cee27840cf838d030a38dc70582150e7a3a5c3708822912f15540a4888d1426411408144bd8ed612f2446c371111a20ee2aa883b25152236a0e8a1c907710ec41d89aa8ed31ff48c188848e6f051c01f8faa8e5748b4830421b8a72086a305c72b0c150f3633e83cc8b2315c42c846e78ec61cda0ddc02f037505ae3b086e680c305ac030470f8a821c3a0b7c16f0db61632093c769024d12e626a84b889430b8c25044098ca610242c648879fb61122369c03901361b4c32c4885800e2214102820d199d2216663820719e521fe6a58fb30ae23202357c6af10fe384410a8eb890ff08241068e4490f721dc63f8c910426322a43bc877041e0854667487799e608446634871a316001c679820b1915188e7ce8623231921be438887710de347243bc21104263482438cd4f1a4e083c6b3486f842a3522412c5af104921ae0c0914d1049218e0f282868d9f180404a933880c3025c030802688171b3c20586c690c326b44e088eb137d2176380858488e71b042394315862a4f0a42ac921027e2492421c2371d6920e67c991432841182e2a8860b0dbd201e2d986828ce31b74399460f811a00e417782f315b50e7616f8a49073a292a2ccc9c3015e279a158c7d5056111b60758663250a1db2221c54f088511ae36d93b2856f0adc71e8f2b058e377a232c4390f9508c61188a5087e30fd41f8858887eb29442358a5287e30fc40c79355006630120c7c18f14a50fc65428c0326aa063a1d5c9cf08da27621c5c039031e02bc188846513a5063e5288465149902661d5827d023e210c04c838b002202a405388070f5a046c82f8017031d0eae04c801100720514599811b00fe403c220830f06750c4601c89d7015e294211fc3111969026641c827d067609f413c813d028a154c008803906a608fc8688f9f0996134426d84dd06b60c3c86080990e8202a41d585990c4a0d921d5c08d0756189416f83f110aa217456843f1811a00e4191860f15c230d21d5c03906cb0d94543423f812e08fc0558041006e010c13c922d06a6051442183ab03da06942b7857b27650eae11f809701560104159ca81011908fe04b837706a609e409e81450aa6210c008808d01520d6c1878309061605443eb93f5047e3df41d588790842)) (q (ReplayFast.packedGroup 6 0x1b40128311135a27242a982cb0182023419181a3146a2b840ad82df144e125c2a0834b09ae27e4051816b09e2177c25687810552387c0b989e2862301b401289c912ba03040d1802500da28d416589c90e4e0234191938b060303747f340258596023419181a328da413c47b88b10a0a228401289a513b60bce0468323087a4602012c2cb03460234012833a85972914165806d144a03040468323034640b445888a11d021b8437483d8859701b451286f9018200440468323034613a40ad815705ce28e44e58a4515c20b7c278834b13f619244f28a730dce099422c87b5148507de370857e80db01b419d41c9a00e40cc349406d80da0d1c01c819d0cc901b61a3803903ee0b7c81991b1018213c48198347011a068c16584e902ae07243c091390a0e273c04789c300da0bcc6af41c9811a047c4ec80e50c3e07242ac89d3074a0eaa165c0c1068e0c8c4d28129068a26a40b59079137a20043c0889f1702407a0fbc0c103460234374832303ee227c4008721271603745708347200e26bc4d28293068a26a2060c08d00720c8c0d18a8701820b7c37481f7113e20047ff82cb14820cec8278a31068e275c1498345140d0b2e06082df00722a1c046833914a20c4447583531461030601c8a8703460234060833914a20c441a98a31060622e4408940d0363098c1ab8a06818304fc01c81a30a82023416589bb148251b451884f1095a1c0406089ef05e605cc64492450361030619d803914822a1c0d187470a0e0d14060816b140d0b2e01c81a3150e023427980ed05960ce47ef8a4113ae2d6c8198a30859703b427983110676154c09581d1861e43020d1c1a303a21dac1bf41d18e8e060c3f081a383061d1ca0e806483073fa43a3809f033e3fa40c181a30822104a0d1cfe90e8e027c0d18a0122720e4c37c85f109f6060c40a875f011a0ce4154866f02e60bcc165883d04c222043fa87f30fa222cc0e8806b22760e442e4941f0e422912165cfe90e8e060c40a808d0ebe027c154866f05e605cc0088323034628042f8854904f60d141c986f901e60b2c25c86c702f20c043958812860348b466242cb84f637fc2f582cb0c521eba165c4fb0be2120c38985e30f561b8426482df0926139406f82cb0fce1fac42587b3076e40fc08a42a98be6437c13e82d303d20aa412b86c70d9a12e424183008553437c13e82d30b7e17cc2e5870109b1068e7f48747013e060c3af83c905521d1c0c181a31fd21d1c0c1809f082610d60cf841186560cdc52283410cc90e4653c876314e90c062f9827d0b5e1f12154c5f321be09f416987c4834702341e48fe9102a19bc047806d02e60bcc0bc8d1e83071d7c885874709fe027c1808e290ebe442c3a3809f03063fac09f90e883071d7c88583930e8e027c446866f030617c488e94050e2a1bec82f81a30f123da433d819f04f60aa441e41838ebe442c3a3866f0726027c0c186fb219e417c7b4931f1bd6067c0b982e51c6638041468185107a0cfc2fc915283071d7c885866f013e223427f82d70e2e17a43c4839101d6067c851817305ca32242868e3b1c02060c0c28e2304f620f21c9ca310ec628d21c8c4ff10ee43d2180c4ff01da34b49a9905f21d200f488e90f4818b1044062890d06021d8c483430186022394062890d086e10d41c882df2066234446b890716b6465c46e4391818a243421b8435082215141c78495072614b4270839111ba04a4393850f109e20fc45884a5209e037480388d687230c04472841109c203144868435092a0e4448390fb067a235a180c43502b21042062c435082203140ac88e4818b10dc2088343069244441a688dd11a2235c465828d065607d41808801113e241c169926d018a240221bc4350822055c45f4435882218ac4728435086e237431d890d0c56239420889070ee2130c47888c507220e4c868835306ae02b446b881f119510de31588e50822241c3b88531118a11dc45f8437105e007c4509011087b39dc2b544378c762434483862b11ca130c4788411118a0e441c990d1015a406421b843d003e23b447486472646232c16f835d11d6235a31dc62b11ca10444838771098623c44628391072611dc45f90d101f20d6c1b180ad11ba18ec80c843711da23a427e932328720b7c06e86a711a118ee31d8901118a10441ad88dd0c56239448387710a62130c478882f105a228442c9011239a1b845bc88e88c7710444628477117e0d8446b836311964344056862b11ca241c3b884c311e20e4c78d826b106a2044a06801e88ef18ac23b88e48c57241c462862b069e2432315c4110ec60d1c46b834111a2009446e44c3918a22ec31588e5069e243431d84c3117d18ee208834711ae12541c884e901e6241c2a286f90ec643e4816462b8822231421a88bb098703e485a91070cc63f9a23bc15b082110d60ad88be8823241c315890111f6130c472853d0ede18ec4868721082223c421a8459106d104647d853d106e18ec486862b1202130c47288fb071e0e4c22c847711da14dc30e84111052229c9fc833311a110d61c883930c7e422421a463ba67a23ea315d41d11f5130e7f488fa87ef157c599400790f2001a1f9c1d70fa5001e26684c307ee001c9278ee707e50fde0208497093a1344078884102f1001e8c1862b092e0b4c9b7800707ee0b7a315c169093a) (q (ReplayFast.packedGroup 6 0x2c8c10bc27b07ad065e057803903ee02340cb82ef0646097c68b8b210eca0d443e08b0283ef07dc107c03900462a220fbc27b03e70d6c19d41d182b600320cbc1d106c6065a0e8c27b04f216620cbc279004627d20b3c24321a105364cb8e8c819b36ac6d1820d1b25030619b93668177059c6ea4093877e173a036c155001b021c049806d138223cc006409380da4cf44e0408780da27041a6800c80db26fc0e8806d1362003419f806d1362003410c808709622692043c9bf00da26c4043861f137a18944da8485137626bc04988b111423a0440187210046068c0948307060a081c23d82a71355024e03689b1034602ec006408780da26c40d1800d010e227c7ff8093135e02ee82783451359024e006806d067e26c2043c06d136226fc39081a326da024a036c00d010e26b40368351135d01b64df8025137613dc036843f117a01b44df80251376021c4d681a3283a26f44d58701018202ec16f824d13660ccc4db8f1d0c7e24b41dc88b1116a2284419850126fd03064df80251376507430f89bc817726fc19481a3004a26eca0e89bd00da14d49fc889f09ee3ffc5cf843f136d021e4df8303116a222c0368025137650744de853d032e26dc31f883708b23d8a036c9ab137e00944dd941d137a26d400683330176227c7ff8303135a0d444df81a3004a26eca0e89bd136a02ec44f8fff0e420c0c4d6806d134a1d3431c9083097612fc380853d24a226dc27a89b3114e222c40080cd06e21d1c41b84590c3a14dc00689af02520c1c182854b029a07cc14583f9015a115c26d80870d3a174c4a889a6810f097c534874a801b021c4d889bf001a27040118025137650744de93271352190419a82850c3e3bf412d8efa810f021c049cfe91375021e4df8555001a270401189a9010e26bc197816b0d6626f2043c00d1382068c4df8087113e0cf47ff902d1359021e19e89ad135600344e081a3137e021c4d2902d11661fcc37c8721004626a45cb82db137a3fac4d34087801a27040d189a9137e0d1c4d6902d11621f640438781137a09941a080c0810f021c16f800d138226fc0d18347135a40b445888a113560d043474087868e26b400689c10046068c4df854113560d0433389ae801b00341ad800d06c2021c19d89af135626b404389b1137e00343dd89bf135e26ac19993d11f960a6ca3589bb08260b7c1e189490eea45ec8d44087869e00364d4800d04c6099413089b1137a269c3be82a8801b003404389b11fd2021c4d88385137e024c0e8c3371355024e043820f1361021e1b88b3306e20a144df8335134a02bc3bd930b090a478c06589b50c4a4ee435d8da4801b26942a889a9137e021c4d7812903ea0cbc14988050fb600344d8833b02b23a7466389bb0a7a0ba2006c9bf135e0cbc39189a9018226f43be8093001a02341a489ad05521fc44d34093937e26bc19789a903ea00e40498e9c818326fc4d7832f135207d430f8216810f021c1a189b0810f1cb44d289bf015e0cd4043875f08261dbc36f93b9137a40c41da8d96810f26fc19a80af1e021ddc938406d820a0d741a989a9024e26ba012c371004a0ccc41d402586e220ec39081a3004a01b44d68303116222849b68617117220442988ff30dc205644d288bd00461d1c430940d188e0b7c12f946b2336021c8b189b4810f04ac2a084f10aa6029c44784ad1ae6018c3d786110cb101b60ac8025134a22f4390802303461c044d5806d136a45ec05380dd27160b7c278806280db008c0128c47135605644d2835d135204147cf8701025622f40d184bd136e441c05f94231366021c16f85410d52051a012c7210346009403680c10239055e02b8026823b072400f40c18666007a036c0250e42068c1b8855525160ccc0e4402582b214c41b88555004a272418188b111424a2c0518fd6804b008c38782df09c203e42a985310e42068c21d8333014623ac3c58e811fc614442a184ff11521bd4515809109be469496a92c5077a28b2011c02500da0d4c0128023067206d2036c0250672008c060806d144e056c4d6406d804a01b409b85530046023419181a3023a26c452a8ae105be13c40e881a3004626c40468323004a030452a8ae105be1c8417380f3026e004406e902d022b14c427488b1116622dc45087b101224db45cb81150c4a294c0358a4b0cae424c52691cd149104760608023011a0c8c3a3815b137e21842988ff303ee0b7a036c06d004603044e6815b134901b601180c1015e055c4d84023804a0304008808d0646068c098806d00460b2c4ed835301f2434451a835706120c3c05686f905c64cc45058383236a202c4078a8b105a3ffc04887e90e9e29e431c90b5220e198c08e8a630036101c53742cb8182023419181a30e4207240608323011a028c740889f1ffe20b401185311fe601b401280110346272427f80f921a20d5c05689f90fd228b485a91070cc63f7a011c06d004a0ce4060808d0646068c4e68a5506a6028c0118a2680db009419c80c1011a0c8c0d180af14aa028c740889f00da3ffc8168a2681471b84374850280db009419c80af14aa1c84060808d0646068c0e440258182023419181a30a9201b41658727004a04a447b8a350a62055c4d682f3113e22a40668fff0122420c3a684bf096e12ec31c814d2396143c056843308b20fe42298a2c804b) (ReplayFast.packedGroup 6 0x4d452b88e309ee157c21f8a5508b2293439083b9232a08bc41089fd022a0b7c1d683a90e6a0034074817509d6118c00a8a2702021c040cc835105c23eec12c4115826a14f427b855f08b210fc5268a5714aa12145299195113e14d452b8a550e4212145298135021b214c50940ffa64a2cca07ac26d1471036e52b8727026a1be489b8459209e151421880f51499034e7e790070e021304826808126d2126c12b825509de188a041c0ad13fa29345138a51049a295c09a90b7149645ec0a88367012e4fd40418f7d0019020e4fe86470df21d3c45a87df0466279c45b809111661fcc45885dd01ba294485b8a4b0a8604ac2a988e309d203cc04182df092e049450982e705b20a2c190871f14aa0cdc08a40838a5a158c4b791cd094a294c22c8a4907363de2030c0c3147204ac52888e306c20d74082824d14ae04d44fe81530e4e02b404187d7149a12d4525917b03ea01849fa837504be098406389e681070d84041800d019303ac80340c3823a00745138a390256295411d826514aa289c099801714a2150c2a08a4b05be13840618a4d01920d8c0e240c394aa150c525854105be294451c8a270a2a138413a8279025603fc11d80db0266030c1048367149208c40078017003e48c40068089035e1244069810d210d09e609580ff1472289c11d80db093a003c52888e3065a458414c8413001a1bec27f89490e82117411883bd149909d60998323049a0f9c1b18a5324624f72132c33b028d08ee00b88e30cc603a40068a1322c20b7a08ec017147229444718361049a295c09a8a130e4e2954196811d001a440c16f854101d213c40b9420981fe127406794228407080c0548a4a8407003459980830326289c52a808314a213a410181f3025629440a3851306b6189451c8723065e104c9b683e70aca22a45298a490122219c96a8a4c8407020c0778a1305be45840e7c35b1471020e528824d0152292c2978041026a13a401f803714aa18940e78a270106293422e83fb22aa4b520e7ca5506a60d7451c922b13fa07d419782030ef23b1c35c86148107295c3908a510152292c297813509d21be489b813514ae0fd41188f8513fa192404189e6838b295c37c845d0dcd06e68bd8a4a832f13b429c84ad142600441d48189002213b429c819f143e1534046829b025603bc074843908ca3e7c053809b09b60a5432c824518be288450c8a17089e288a0bdc08d03f61c64357889506e639447a281cf1d1905d605386a882e7051c8c4865e82cb1c04083841925d21fea000c2750001022e44b82cb041a085470d4001847a022c0b986bf09fe1dd400087010e3203f404086db06a24bac807408b82ca022c392817282cb0b5c045c237283a065c13d872908260de404581650001022e0b98175006e41342f6900b0e02022c1a88015002e066440e417582e63f3ca0e8197046e1ca4209827b047600020b9d41d04f62ccc1ae83630001059e43e88a5042a08246a2416586b20aa209ac1a314ad00060b38135000208dc35c819704f609e40cf86030d5d00060b98165000105ce579817282cf05cc00085a90b66059426584dd0e3105961218f9e826b059c00040b7826a02dc0a9414d8a7618b40cf40cd87a6326410a8d08800305cc0cb827b04f208dc12282d70002033436184730b661abc8858603033d03360b985e90efe1b12000c23705ae09ec1b482fd048a090c0b9858f032e09e433982db0d861afc0a68fb50b6600040b280cd1e5e3ccc7588f2d02ea366a0b2ceb91e7a3cec6ce81751e71033610c820d1d6e3af44218d8f1d763acc39d85b90bfa10cc2078264800309e413d819702e608dc121824505ae0b6c0a68fb50d7e1b0c1b482fd047a163c10c867302f607140008e6d1d8a364402a81b9195d00060e285ff00023d2c0668f5502c61b3c21985d6800317fc0b28d851b42369c6cf81b9081e2f0c00083cc82cb4ca404a8e891d1e12a40b241c59d1a3b1c6d293291ea5053613d8279032e08dc16b86af029a05ee149819e829b08dc16b819704f209ec0b98243048a0b6c36186d50d7e07ec0db875f047a163c10c867302f607140a642db85b61b0438a85b30e521abc0cf829308250b6e2f486c485af05cc35c81fe829b21940a642a98182067a132c64d269a189a12dc4210c6108ee1ac819f046b0cc4060421782b600920d5c0a314a905ee0cb827b1cae1ab435c86bf046e090c1b48e531c9e384c0db82fd02eb149455a86ce82e709e40bd819f035609ec10b817306620cdc52a417388b2065c71f817302ea08d435786b92772206a11ac197043219cc11d8239046a3ccc6cd8e7f00aa49245e185fd1e5e1ad4798421784f205ec0cb82370d5e1aec7968e4104123ad20d5c19704f609e412d8011033e05ec1498237047a090c12281ab0daa1b0436182170e5209947d08412835705ec0cf8293059606dc301801108b210cc0d582a9224e114c81e922d25f649f416a9397017506ae17781ab05ca00dc3118bd6859721a444b42a996920b8c5a0429386620cdc24485d084cb144c73e425b80221ad435c827b04f2067c30181ff09fe0b5c10b868309ba135430286290c0e37cc7e2922d1019085e30187af05ad065e13d8197042e09360118a5683ef008c4ee419784f60f5c0cb81f702b6008c0b389c083ef008c05789dc832f07dc01c80af032e))))) (q (q (q (ReplayFast.packedGroup 6 0x3e407d8109088211b40be809b074618cc32c828906d208f439787310d29034e008853d0072051c80780fb0cbd0126069801109f21534867811b0c7a012423640d3802203bca0a80d302620daa069c039002203bc885905909f250542a684d30092198c372805b1f4a0db46b680d3010211b421290731109012600880ef014e034c02440ef89f25054095829b21964c74162866c81d350540304049809213e4a0a90cb06d9012629e8fa10c6600441d4905909f2505414280db02f2192c024807909ba417c2458663220e0db206dc53d007218bc32c40d38a7a3e8427c80391f9e1c0406192f301a6026c319864b050a1962069c53d00223f3c80380e70e0203f406483a91f42442c82c84f90a9a198c372846d04a6190c02e851d0916115c3068797272e228a061cfcf200e1c0408c853d007203247d084f90a9a1cdc319864b0cb22afc1a885e50101020e1d18ee7219d018e509803380c24cf40198b3300c2073c0958a27006600341738a5514a214c403082fd22c20cb414682df0a82020c061829700c61b848c08f2111521dd43ab809107e21912031c033144e2954528800d22c20b7c19684f100c21bf427488e3208e51ac529806307ce00540ba8a4a810713c424b80610dfa238c3af81af0b4e182c2918077a8ae1632019ca27006628e452a832d00c206ac528853100ee4e744f380830676104a041c2e5051a0cb403091810eb6227c4e687ef06c6045c4fe4077944e00cc51c828d14aa0cb427f81ab14a214c40308a53035e46043ad88a9139a02441b180f90186409c4fe8297149221044f382870b9a06141348e708067294452a813100663fec16f807714a606bc04180bf90b622849c64083835e294c52881311ff60b7c2708a550a62238c81391a314922264525407780c20d6c39686fd144e1dd41ac9231273a264c4fe90630196279ca1f81851b0a362c39c85571b124bc46c3403389fe01840d58a5114aa0d6c03b8a53035e4cac4548091108e00cc06e80ed15720b7a019ca5300c20d6c098872d14a2154486082df09c2472c0198589031e34cc1ac930f1f0d01de030872d09fe289c2a8877506b248c49ce89fd0ca2418c065859904fe06141308d8280c304d452b806101062734080853d14963e8403b811514a6289c52a82df07d2187437c8721205a124c4588415149213d4526845f029645aa041c061283a01dc030829b007e238c041800d09ee295405f82df01d2045421f80a708ca049205fc13514ae289c030829b0106295481688b10bba209c45b87210a7a13dc2af8459001a03cc37c85550292057c3dc941d14a603742a488e1018a124c24f84e50a6a213425284a7017e293423183bb14921b8c444861907fa105c52540bf89ea10fc1ce408380c20a6c01f88e301f2434407387d708724fd47be4061817e018404140bf849a2ccc05f82df1ff603b42798886817f034c528852d026a295c5138a550e42047445888a101b60434529408394a203bc513813514ae0034041835701e9020e1018a57144e294400684e90df2238c041812f02a21f5c05f8a55093a295c528800d09d21be412688e3023a1b9c45885dd020e292c1fa8231080a4744a1187af074e4a9a083c8e322f605d406e810705bd04be4718f9f088e11643738a54810727f45288a27026a295c4718a4d010642dc3e580a71495047652b8135205903be52b8a270df204d4126801f0e1e0b7c29684e114aa06ac390902d0dce22c42ee88a11572128c39e80dd081e06e206dd41d144e04d452b824d139a2ccc06d82df01fe284c52a8b5b1471036e5138a57139a507452886f9026a0934249852d09c2295406d902d0dce28e445881310bba03bc06e81079572284a077ca51028e144c2a18a4b08ba08c45268d3325061c7485840d3826a295c03b812f14aa1c84a0e8a511666284c19b81c880ef034c16f812f00ed034e38088e301a603b4077875100c103be4e68b3302020452069c4f10a821c0412688e3200e051c0b98a550a3604ac0838419139a2ccc080811c8017150400580ef02e501de4e6824d14aa034c0648b330a7a01dc51c81312875034e24f8a53139a04d452b87210a6a034c51c8165149a066c52884f70a7a04042af8a4b08b251920b2c9cd0a9e059429e810109ea04720b2cb330f0e13fc07e90f120164134a0185a506a2020485181dd18f5034e52989cd14ae238c17e807714a22ccc3c3819b01a62932097ca5700c20d4c1ae941d147227f4529816b14a901de529853d026a295c0808a4b023a01dc27a8a4c824b12145298a5713fa1c8409a8a4d111229240808463139a289c1a9816b147101861a98060823b292c5298a4908d2295c29b861d023a293431f89310772220c528844f073904765248a53149604740928a510f0e1244599906701fa4acc87e938320150496525861d14ae1c8409a811505be0494803800d0d46284a092c4e314ae1c8409a80dd217a1ba4509411d91c60d74082835300c23e7c883853d053602fc41b803f004e13dc3808444822b14f47d08a531496295430e853714ae1c8427b854d026a093447183a9089e284c0068a4d09ea0454513946d13aa28e44e6813706ae1bb413789fc822b0ea429e84f70abe11647d0854d0e02059410d81730d5204bc37684ad10a61b4c4538289157e222c8974101911229242428a530a7a) (ReplayFast.packedGroup 6 0x47c008813f027a00dc053900f254601640134107802e1c54046807f0fa6162c00b93b50df641048058f69201d038e0118a8e80ff005c09f8267027e046c00b8deb00fe04fc87684ff0022023407190e31fb6403c41c80f715ee009c08380a7023d041e01c81ae81c704fc82f40c181822ea41978bba811f00dc12e8543002e023c0a3813100f2146c290816d0cd2038c8bd8b3311121cd443f855b07de1d54380836881a7046405d408f80f204e404780c303b209742a1816d1f7208dc18b831d050a480c7d38485020d023e01b809b027209740b68079002e023c069812310f602cc12787cb025a2cca091d22500f2023c01b813904ba048c444813520ca0222096c543013602d420d8836824709740b680790206041e26891af08b5040e2a1809b0762094405a8fb308360d6433540b58636350a047c13904ba150c20f842501c648e418e8357011d02ce668887b0761023e89e83f680f3005c1c481230092059401b812f013604cc43d825d19a20ec41a581070806150c0968f250c2214a43a1865f01760164807808f1112040a002c0b3000a02d200cc079003105ce01d9158825b04bc0b2812d007606042b88f24825b005c1c48165025e048c668887b025a05cc174412d825e0e2412481e90e1a0e2409780170696048c79286130c22059404d887b19a2041c02482c302e61d0c294812d0f5a1e0c08141738a8609720b2c165002e048c1c4813310f6334409781e704921c0c0f881e7067e0cf42e287ed034905961c4801702ca04bc099834b06821c0a0b2c12f002e048c1c48133013601243c1878102ca13fc43b876c82cb21bc332817302ca47920b9c61f125505960b281bf1a0d059677781c31c55057e382833d106104ce09788191e4904be0998017071204bc1a3834b024619640af817923da07ba0afc659008201241ca856f0501054e35e848e826704bc09581230712005c32c804902664c740a8c2dd00ae05f2099c12f0712005c09186590a8e0ecc0918389002e1964912812f068212c41a3834f069604ac020804902ca04cc3e58153043a029c26584db02be084c10681511b1a39ac1168ea502e61aac43c83ec82e70e24439829f1d320b3c273415f8712005c09784b1043a048c0af82051b2a0884737416580820b749fa854307fe11d4216415f825e0e2400b812309620d2c32c80411d4639e411382291b323c3c16e93f50b26112c2a1842c82a30e240af820d1d3504be0918389002e1964169812f0f0619941c480170246196409288790206466c3ce412f8f021e0c0918389002e1964024836f09fe21e40bc91ed07461a047ba817d092205740a88f04824b04bc092415f802e3cc40de847c82a305443fb8213041a1a2474f415182a21a4434641519e961a2c77b414b9df63d4c33f8f58826b18dc2108926824b3b2c0928f10825f3b2c10982051db104961068ea68247400425c8425083e10ac2148389002e02a4092855302561da41a0842d0f2a35d41a792e3119e048a092d00123061462091c4b9085604ac1a08d7525da481a083c1070972150c08390010972109421481230712005c63e85190ffa1e541a0834f0ce235d2091c12302561462091c5270a36148428b831f277904767d6814701ae4ab208ccfb301b2352a083c389002e196418b8106822f0aac6e88bcf1ddd041e1c480170cb21c0c6a58581068a0a6200bc387002d02fe089800c802f005c05f81b4815f51ac0468039022e02bc08386e904022c8208bd23d0dd2041c5698c0e81d31d5c3568786817f02fc074824c813302646ed40e9817e005c074800c817f1dd405f411580660bc400640bf807207cc3c34017822a02bc00b875f022e2aec08e8809023213fc057808d0dd2048c05f812f11520492097c091108e46cc8a3838b07560e6c44e4125a71a023205fc08d007202fc27091a327e5048e057803913ad04763ba80af157607da08bc95d022e00e494780390f0e154427f8011092e49ec2a08d2d26a60bfc44d865f1fba35ca08cc0af00724a44590411792ba02bc3ba81f6822b023408a82cd006504560ce8a26820f1e4c58640178e1a47b409f80171242023200bc08d0e1a045419c87d5020e32ec09f80170901041e08a810707121c348f68108822b0c2419d4017802e339c64b82bb18e5005e00b82bd058e31ba00bcc69057e322200ac015002e4e8a084c08d027e0424656410d85620232084c5f70e91041e35880e48203067c50f40fb8ede1e3a07ac5430bb503be05d8a1e81d3056c10740d38a9a2682061c27f00020a2205bc13f0131027613880608107020c15c82a71dc5020e1568ee8809305a40b68658808b50540308083009213e4077812300b601e429e8fa10732442c82c80390a9a48b4022928d084a027430f89f31a0a1c2c42283ee813b00e40104083809213e4077812300f214f47d08288809313e4077812310ee034c09c80e70022505429e8fa1073201248859059007205f42e08027018602dc04d863301d203ec04e808310e102762a6809d277e3e84319809b012e13e40918011007203d437d86ff0e161c1c07d80830b6e10241b440fb8c6615a401040f58072153426f864b077e0f741e386590d5e06dc9068451088607941b981a7011607ec33a8f231ca20a8c0bd40ef90ee034c00880490a7a3e8427c94150072153426884dd01fa)) (q (ReplayFast.packedGroup 6 0x3eac098857102820e8201ec00f0d5e2ccc049801101a60ecc7e08f9e8073003c00a858510ba1bec0a64023802a1c5200bc00f06f1005600785f300221f4c469853b002e1c2c38886bf19a2196443d8015001e026c09c814108da4ab200ac00f0bc217a404d84710be61f4c469803f002214ec01385f1033e0b0c00a831f1be6466c20e93f6802f003c2f987d3002e3ebc2918701029900763098742802f003c2f987d311a600fc00b800f0a76234c0a6946101e1005e00788d3007e14ec80580f0801f003c1698082801f00e4011808b011a04fc09e800f021a0424490833b002e12e42a883490fc635d200bc4b901ca18a400b867107d635d2007c03d027a04fc0a280390046022c00b808d0676047c25c8cad0e920a9475793d11f760d2400e800f227241fc2c8846b0ce2169457a840b227900f609e813f028a02a4046803d2212109421485ef0b5636e49d985570db2083c2a88d74807b008c01c833b027e022c6568749021e00f40434039807a0ce4011808d007204fc30d40398072268409f8023028a02a4045808d00b201dc25988c3090e02bc6da835b013901de884830d072d016609f81310022005c02c81ff0b7e0acc85186531aea0e5a02cc0a9011a01641aa86028047008c01e807680470e1409f833b0152005c01c846106ee030c01185c721bd01de1c281b48047008c04c808c804701dc06d80a9002e00e40118c1703fe0bb2011c6b50d4a208c03f80a900721f8401191c701c501fe2d580170ad901de03f801703fe004425c842b083e031c35a88230c5244243d780770e364e0c26286d9211d02a6054808301aa02a606c80b7027e051400b808d15ee03bc0548385016d03be2f784b881b31b8406c40b7816e0cea06cc01705a605e48c180fd01b102be370803d015d02de09f80b701de04c40458017011a372463a8c771b7e082c6fc81450dd6041c31a8d7506261cbc33b82b6820f005c077808b1b9202dc6df820b1bf202342d58cbe816f041c0778017027e05e48c180b71bf1041e09f810701de022c00b8dc9194e374a083c0ef0116005c09f8dc90afa374a077c1310022005c04680dd01de041c5c9811705a602a42ce93830b56355c0a2841f0b6a15ec39f4117820e0b4c0778107172603740988017011a045c2ce93832212355c2da86d91ae9045e19c80c3020e037401e8017011a00e405b8e6516660abc1bb83531f263ca2083c0dd002e02340418cbe81fb02dc7b340ef81ba51ac06e8309249a0b4c2a084970262005c04685b5061e35ca06fc75d24d5036e13e80e481b3022c00b8edf1ece081c78b40d5802e04ec04640a98116005c6e380a91dd5034e01b809702ad031e0a180c2817f016c4dc40a98116005c6e38dcd1f11022e185833b070a022a04ec08d007200f414780df15b62bbc3b2876b15cd022e045830b0675022e29f808a80ef004400b852309e201da045c017011a026c18a830b1e4a3ecc91583450ae208fc140813f028a04f42c585831bb6340c10885868107005c2fd404f86e220ec50e400b801613dc29e941d163a157a005c04f01523fa401c86af008a002c041808b007e170c83280ab11122124049c0bf02cd022e080853d1fd2011401c8147053604c451081890c3e2b0c06091d68107002c27b853d20923fa4022804f015200e432c80c30d5e21c4041870d0e0e022c05d86db0239022e7f48045007e170c83280f1015603544448d53109207b2041c03905aa452442a400b89ee14f42af8fe9009e02a401c8659283a0a1435788710a9a020c0058fc310aa34a409c83e11ae6108445186dd2245020e99e8fe9032d002e37886ef09ee14f482487070e1a004401c800b0abe3fa402780a90cb2507414280c30d5e21c499e854d0aaa061c041808b0262051ca388653032a07b41f78175048a024a045c23525561e442ea4083807213dc29e90490e1a07ec383865910e2153433a808b048215a40f6873507de05d2027c4f7187a47b4027877f100e1c52027d1ed050216cc83e84f71fd24cf461e82810b3e1c04267854d0a7a01042af8083050a027402792ed089251c2027c28509ee14f42af8045267a1534098835728e21c7c16f8061001a2e44027409d80823fa4022853d09ee157c99e859f099e15cc2b8854d018e04e4a38809d0e65031e29e8fe909ee167c380933d0072034a041c0391fd24cf40208fb7187a011429e84f70152460c1408573023a167c38084cf09ba16cc2b88083018e034e2248146818f3fa4022853d09ee157c99e854d0b86419409c80ab28e222243998849018e464404ec35703120182041c039024a1554041809d030d02a605484f7008206042cf870101a502a607e80a901b200e404d80b301b5036691c80a98152034e27b933d1fd200e42a680450a7a311c224855f0e6e45c404d831d278502a612480fd09ee3fa400880390a9a1c041a88fb31dda011429e941d2092041c04d8d4b011e02d49e180d910de4d4409c859b251a03bc069800b0152010c2b48b93022d041e304810710be228a083c5ab0ffd03f611b8fe9283a0a1203fc33b0672030a02cc0390c1e1a8201ec059002e0464a0180fd209a1c04083807f09fe3f3c69683e5007a048495f87668233041c02c830927a1016609f80170232046c807923f00b2113208cc171020e01fc1e0808d0232030c94687a08233) (ReplayFast.packedGroup 6 0x3bec01a8ec7043e00b41e483e30095013600780491d1a011c02b802f1df600d4763821f001200ec01686390a660bdc1e483e31ea6052c025cf450b2a01fc20682dc8093003c0048169008e034c01d8cf319ea07542a392bf09fa03dc12a8c7a808f003c0178009008e37647464047801e369477d802d001216f49d887cf244a215c7a98f31031a0b4c7ad4035801e002401d802f1df648947a9803503aa3cc474680371b4a011c7ad818d10da1e340888f23062e1c12023c173001100de00780090a3e1f3c42b818d22b23d6a01accb9001100be06c8009005e08dc9b7800f050a457406a402f801e3b1c007802f01b500c6007802d07121f747ae8183267a27d2017c00f001200746b3802d03c2074c79881631d1a044c028822903161f343cf800d00de01d49a9802f07920be47a2401d8012077c00e402d801e00240168d67001e069c0188efb01b2030a018c00f034e07343e98f52805b003c0d3801d1df600c40168f528063003c0e58f30805b1f4c004401d81c6030a004c00f001200c432c824f001e3944004801d005a3d1401a80970cb23bec6798cf51e1a3e643f6871d026e0d4c8b888312166097474687e50132359a018c031003a002400780d9050a45743ee848508fe2c9a018c243001100b62108043216500760078f31003a359c31c80311ea600dc007801d1ace00240168f4d0c72011c77d86850201011e0388239033e218a01bc65900e207940614031801e002400e8d671e6200b47a6867d020100b60078e5125560aec0088df101ae034a00ec00f1e9a007477d8031006e33d4004823919e6518c31c80a1014a50c409b86f71f1e15c47e68e8d00a239440d6802d16163d142d083cf1e62044c039879b0f7a05dc83992aa806f003c72880091f9a3a340d6802d1d8e039411491ff0f9a1e7c028806e8063003c7288f4d0c723d4c80485970b72071c1ea85d910ea1e7c798811312950076007806b1e9a0024728863904be1a140df8659003a3d4c36489f127b607ac1258047014a43ca00ec00f0012097c32c801d06fa3a3200ec00f0012097c04b86591ca206fc7a6802d19e633d402983cf01523d1421380668013003c72880091df619640188d67005a06fc00e8005801e3bec6d2809b01ca003c7a68433009a089431c809900de3a343cc87a3000a05241248a03014a4eda00ec00f1b4a002477d80311ace39440df802d009a196404d8cf319ea00dc085809900de3a343cd87bd04b63d1479885a104e6286c0bb8f531eb64aac15d85c50b4a37c404e8471003900de007803101fa359a018c0090062012400780370cb2026c0558485011e1f72024c00f1ca2002477d804900b63a340d4804b00aa00c433980370cb2026c6d2822500f6142c7a285a10156108c2428f810fba054c5e18f528093003c02a8031006e002432c805d0092022202ec48304b901260078049006e197c32c809b004e198c951801501ea02aa02ac00f0062002432c80490c721b2412e805d00aa01a6007817c80bb003c6d280091df63d3431c8e510cb200c412e93610866280c365805b00ba3a340d489eb00d2023a02ac037011217d48304031801e00dc0048efb1b4a18e40188f4d08661a1453b8f9d08aa4d840ae83c520b20222018c037001200c40078659013602ac12480b28063003c02a80370012196404d8e510156096c7a285a10061015601b8095001e39440048efb1d1a06a46d2805507b61f2440b86590136012431c8cf319ea02ac946825b081a150c20d8f45006a168405a839f0cbe0f247f4814e812b003c0048efb1ca218e42778f53029607044f84009801e18e40048d6700e2369472880c3012a069c0ec81e520123a347a98055045a0382038c00f0712038c3ee8f5d03ca09f42aa8f5300e20b0204ac00f0012359c6d28e5102c233340618f53034e076479885970b723a348fa87c907a200c412e9121245a3b1c2e086010d9e3d1417e838f006a21446ee86d1053a4aaa018c00f034e36947468f311ca233cc67a842108363d1401a8ddd1e7e0aec9558df101ae1b6c14e83190e850026035800f01b2359c0078e510c7203c407780c3001208dc142915d0d7e00c2004c00f034e39440168da5009a3b1c081840d001210bc2198f4d0d8610842478f45079216849ad4009801e08ac04a81a7018a3944016804d02c2031c0588e8d0f4e1e940ed87bf00120f447a98f3127fa03440834103801e3694763822b012a069c728802d009a448408180c701623a343d387a503b61efc1e88f531e624ff4083c6cf25563cfc17e8fba8207003c2178433091a1b0c7a640fd81ca0032078c00f0fba03be022800d001e03960898f3081c7003c1c485610fb9036600780d881b7030c06cc3891fd21f7206ac4850fb9031e02a822d0f5102de02a822d223102be51983d517ce159c17588928153003c1ef409d8b4a05ba04cc1b300a2088c3e3409382b2056c40489bc8063003c7ac81a71e9a3d4c80483d50b72165c2ec88750f3e00c4798408d9ea606ec43c8f44811701e4043c00f0719020e36c87f9085618d203fc5bb0796176203bc00f06f24a5a02cc337247900f6007923a8073003c0a34015801e00e432c887b19a2234c00a8023007e1dfc3c08fab0272040a01cc00f0002234c00a80110a76008c01f877f0f02030c01c803d013648ac89580a51f32))) (q (q (ReplayFast.packedGroup 6 0x116462c86410b5a22d4445869b00ae029c10680df015a494a02bd41d15161884537402780f22a3c4828019148a1c9c02f800d00122a1c014943521a20b7c29684e100ae28d40138f41043202f4168806908ba29ba02bc05f001a002454380190052434403c8a8f120a0d7450584ff1fce01fc7e780c901ce015c3e1806914f212f4537405f80f22a3c52280190216055403789db283a2a2c02f8a3506ba04140938a0a80bf0064085806f283a2a2c03c8a8f148a017c5104079810a003403c8a35267a0064014835b01f22914510807305c60a3401a8fcb201d021600c933d02b62a1a03cc36100324cf4014407380f20c941998a4480db002403640458a8601ca015c32703ea098c015400980120112030c00900c1020e004819280c70024031407f8012033a032c00900c901f600493f280f7002414340518012289a026c0091471010e0048a50808300244e640398012294a013c00906cd005600489fc800f0024046400190f210a400a8427000212ac01c40018852005400085b10db21bca000c009085210742108043084e44f400084cd093a125c0038093011205b404d80150186009c873807d2325001e24b800705f10006214841d084e121481b8529001221e40268001033e154c06580410662418c632821518b901060048879009a005400085530082014404d81fd03f202345c94079a62e2882037c00906c9011e037800514c2020c037835b147601bc03c8a6300f61dcc041804700de056c4d98363286a007c03f82df1cee40e4a0640838106273a023c0471451020e03d815900de01e699e8a5e80df01e4532405d8c66150c58e8836808f01e4532805d06c2011c1aa8b04808f017499e836100f601bc52f876f06521c8c0239033200e2c540428b0080bb4cf402e807a80ff01ec13589fe80df4cf41b0807b00de297a03cc07f0a7a13dc82480790e8e20dc2aa8a6300f6061c01bc61f066a00dc001403d8c3e0cd401e401d884a007203cca6300f6507403c407f80f601e4531407b8012292203cc21714bd01be0ac8b1680a7434485a80530172198a02ec15914bd016618182eb01e64072023c15b152500f61c08302806f1adc58e4029a5222a1a002c6fd0eea00148708029002200143ba86fd21b21c5c3a2869f0cba1e248e1803680531dd400286fd00221d6438d400580124cf427f8b33001200140cf8331267a005c27f877506c204540144005801200f41ad84ff267a067c02c8004807b00240608004804700245994021801206ba00cca5500133fa404583890032002425c827d0522100481080210aee07fc32987ff085604c4023846f227a0cf43c287168013022c03c801900120e2413b802300420d0c13e809e804701bc01e808f01360ec2004c01904fa09dc1c48079001215e42f3867927c60574895807a8013006413e8277071200841a18079245a0d0438e8023014a15d412390970012027c72d82151ec9008e03c809f00dd006600c802101160cfc14140198f02021c3c080790046006425c81ff0c521ad4008819f21461ebc38d84c509e24e5c9c1808300b900663c0802100460cfc03c819f012a465c446891510722e4c895806f00fe00640334095886a002203cc08b00f20bea011c7150d6a008a007c00f01f5024e007887a811f003c066408d801e03fa044c00f10e101fe00786ae80f7003c36a4075801e11e2009c00f002501ce007878a80e3003c2ae406f801e1ca2035c00f0cc1019e007841280bb003c05d4055801e4ab2029c00f22e501460078cbc809b003c668404b801e45ea024c00f1ff5011e007864e8083003c646403b801e3cca01bc00f0cb100d60078f188067003c7974031801e3bfa017c00f1e6900b60078e7e8057003c74e4029801e3cda010c079001e0084014832f005500a6010800f14220cdc0154021948a003c510832b00f200aa00ec61f0005006615082b50932383a004c00f00550016007933d0eea00aa001c005283a003c0028fe9267a01842aa818700063d64004800f000a4cf47f48061050a0082004c24504e23bea002c00f0fba01e400780050042003c0018f5901d21f72002c00f0fba000c7ac875700c1000e0018009000a074c0184005801e000c77d8019000a089410f85a31b4a057c7634005801e00640178f4d1df61a14001802d001218e400280328033000c01780090c720fcc3644005801e00bc7a68685000600b400489f103aa075c0c88d671e6202bc7a94003801e000c0178f4d1d1a007477d8685005a00646b383af0052088c0048639000a3b1c9378747006a024c0c34035808221aa002c24f10562822001c00f0032359c746801d005e3d3477d8685005a369492480b70c02000c0028ec68033003c746801d1df6002401d92251ea63cc400c80371b4900660078639005e002491286c91e9a3bec342801906f6294a014c00f00123ed47a2802f1e9a007477d8685005a18e44f886c9104a48940bf8d6700520f3c029401d803a00c601880c2803b003c004801d1ace00bc7a681e11ee20232019c9df25262822017c047006a00bc0078d671e620084089800d14263f3c0194047801e00bc03c838c803300ec0b480d3012e0b7400c935523ce0d2c9ee4019801e4a5400c90a8806b003c0048169008e00ec01a8151215100d6007802f0c72002402681e302963d4c0248e8d008e) (ReplayFast.packedGroup 5 0x2041aa8fba804f1c3401881e500f5007e1af904d280601dc05f80808037000c00c875f0ede006c7f78005150900560018159003e000c00a80188043000400c89c7271a276200fc00300321dc42aa8001010605648039033009e037416f86a706aa272a00ac001042e2772001c061000601341aa80628007000c01c8061267a008400c80430a6200040209343002a0d7c0314003800a0182000c001059a018c00f933d00320004013802900060b34520832900560b7ca1a82f522a63f2c01a402b81ba14d450e86e90941000e14d8a410652019c1668a1d22a60b8c7f3800d00060b7ca3593d1006900a61ad801e804f07447f390d1015a50d416f801f06c60d6c00c877101ba039c0758011087601cc3eb86a715724e2c4fd8a3d107e1424002882d1e36290a00fc0010032006c013855502b6085c006890b286a434416f801f14e201a40258335017a037402791e115720b8c829401fa86a0b7c27085310052007c19982e301460c041644029a86a0b7c07c82cd003e13fc19982e301460a342578a4706ae011c506884113ea17340c2802c804f006c00082cd0032009c18188b9102200a40159435001a013c02c940d0362454a015c2df11d6013a014c0010032009c00d941d030e00a416f8535007900a629e8837003200dc8d54027951214f4a0e8837151a006400ec0371fdd006e00c87650ee20194a0e8a888007290432d8a1c800304ac00c801b003a0d84030800102b61dc410b800d148e012416f843b16d21a9a000c1051f3e02b41b0806106ba04ac00c807f004e005c5fb8a41140e2a24194816b030e3c340fa8263005601d41ba86b914ea000c3128a6b0a8600047c04027802214f441b812b020a3e7c04b829b007e13dc004853d06ba1d442228054803b006c00c8051144a0ca4013800d02b628c4a0e853d146620dc00e8a2b0c3a0174001402780a2006400d8a2506521c8c09580090092005c51882df042e138451b8027008a28aa013c0091462012416f84e100a2006419483e7000a28ca00dc01906a6014400d821706b628da00dc35300a20064518941d0a7a0d6c1ab8837030e28dc4fc84590c8222bc45a888b1ec50066013801906a6006c51a40198032276c03680288037009c03c8a8f120a00641ab8a0b00ae002486880f9150e014c53784bd14f242d405c8663205e015c0138079151e00640048a8700a629bc098804905be138429681a3008e4cd4233801b25963d02029c057120a009c1ab8a0b00f22a3c37c80190346150c0298a21266229e417183311fb1015e482802706ae282c03c8a8f0df2068c00c800d00de0baca0e853d053620dc5459333007e)) (q (ReplayFast.packedGroup 3 0x49e2009c00302b2003a008c003001e056400280110032003c2988015001200044ec89c7000e0b7c270802111520244423902723462ae4023807d01ba004a007c003000200244eb800b1462005400c8a1d05c6028c0078a4122a61c8c094875b128e14ac12f806b00e1003e002800906662a14007802f0e1a1d5c1ac8033007643bc33a92b0802b002400b80028017002c00a801b0006000400c8a1d00460ccc80380dd01da0b7c3438a8906be000c00a801b0002008c7e7900701da287400c833301ba0b7c3438a89003e001454280e709fe028c00890ef004e2174014805b00d2068403e8f830c3a011c0ae84c68053) (q (ReplayFast.packedGroup 2 0x16001800100320034002800f0022003400280090016000c000801914622a2450e88eb000e0b7a008c00d000a0054004800b0002006400889d714621a645444011801a001400180010032003e012815913b9001600a800b0006000400c800f0a6200140088013139227644e389cb01460b8c81a88ab1022) (ReplayFast.packedGroup 0 0x18019000200140aa810b004650744ec801d20ed)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31502 : (runProg 6 (evenMask 217) (s31502,get4 s31502 0) p31502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h70 h72 h78 h90 h92 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1094,(R (R Z4818 u8 8) u72 72),Z1094,Z1094⟩,⟨(R u109 Z1924 109),Z5760,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),(R Z7401 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z182,Z3823,Z182,Z182⟩,⟨(R Z1249 u86 86),(R (R (R Z4892 u8 8) u72 72) u126 126),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2086,Z6304,Z2086,Z2086⟩,⟨Z2848,(R Z7526 u92 92),Z2848,Z2848⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4035 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1487 u31 31),(R Z5238 u90 90),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u45 Z2299 45),Z6600,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7659,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z4570,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u16 Z1645 16),Z5546,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2515 113),Z7078,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1154,(R (R (R (R Z4836 u8 8) u72 72) u90 90) u126 126),Z1154,Z1154⟩,⟨(R u70 Z1982 70),(R Z5788 u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u22 Z2750 22),Z7423,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1308,Z4940,Z1308,Z1308⟩,⟨Z2175,(R Z6364 u92 92),Z2175,Z2175⟩,⟨Z2868,Z7573,Z2868,Z2868⟩⟩,⟨⟨(R Z615 u92 92),Z4092,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1517,(R Z5305 u126 126),Z1517,Z1517⟩,⟨(R u109 Z2324 109),Z6784,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3108 45),(R Z7696 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z985,(R Z4716 u126 126),Z985,Z985⟩,⟨Z1755,(R Z5586 u126 126),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z7139,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3708,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1181,(R (R Z4854 u8 8) u72 72),Z1181,Z1181⟩,⟨Z2025,(R Z5862 u126 126),Z2025,Z2025⟩,⟨Z2796,(R Z7447 u92 92),Z2796,Z2796⟩⟩,⟨⟨Z345,(R (R Z3976 u8 8) u72 72),Z345,Z345⟩,⟨Z1324,Z4978,Z1324,Z1324⟩,⟨(R u43 Z2225 43),Z6442,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2885,Z7598,Z2885,Z2885⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4374,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u95 Z1601 95),Z5356,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6811,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3181,(R Z7768 u92 92),Z3181,Z3181⟩⟩,⟨⟨Z1002,(R (R Z4750 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u107 Z1819 107),(R (R Z5630 u90 90) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),Z7215,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1202 22),(R (R Z4872 u8 8) u72 72),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2054,Z6136,Z2054,Z2054⟩,⟨Z2828,Z7483,Z2828,Z2828⟩⟩,⟨⟨Z483,(R (R Z4009 u8 8) u72 72),Z483,Z483⟩,⟨(R Z1410 u92 92),(R Z5034 u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2243 43),(R Z6534 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2946,(R Z7633 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4432 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1617 95),Z5411,(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R Z2484 u80 80),Z6849,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3266,Z7796,Z3266,Z3266⟩⟩,⟨⟨Z1028,(R (R (R Z4786 u8 8) u72 72) u90 90),Z1028,Z1028⟩,⟨Z1875,(R Z5685 u126 126),Z1875,Z1875⟩,⟨(R u124 Z2659 124),(R Z7248 u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1100 22),(R (R Z4822 u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1936 109),Z5767,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),Z7408,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3828,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z4897 u8 8) u72 72),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2097 u72 72),(R Z6312 u92 92),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2852,Z7533,Z2852,Z2852⟩⟩,⟨⟨Z559,(R (R (R Z4044 u8 8) u72 72) u126 126),Z559,Z559⟩,⟨(R u95 Z1493 95),Z5269,(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u45 Z2309 45),Z6698,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3080 124),Z7677,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z958,Z4604,Z958,Z958⟩,⟨(R u95 Z1660 95),Z5561,(R u95 Z1660 95),(R u95 Z1660 95)⟩,⟨(R u113 Z2519 113),Z7091,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨Z1161,(R (R Z4840 u8 8) u72 72),Z1161,Z1161⟩,⟨(R u70 Z1988 70),Z5795,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2763,Z7429,Z2763,Z2763⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3878,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1312,Z4945,Z1312,Z1312⟩,⟨Z2195,Z6404,Z2195,Z2195⟩,⟨Z2873,Z7577,Z2873,Z2873⟩⟩,⟨⟨(R u45 Z634 45),(R Z4114 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1523,Z5330,Z1523,Z1523⟩,⟨(R u109 Z2328 109),Z6790,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3143 109),Z7729,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z990,(R (R Z4737 u8 8) u72 72),Z990,Z990⟩,⟨Z1772,(R Z5598 u90 90),Z1772,Z1772⟩,⟨(R u113 Z2552 113),Z7144,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u95 Z1185 95),(R (R Z4859 u8 8) u72 72),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2035,(R Z5871 u126 126),Z2035,Z2035⟩,⟨Z2808,(R Z7452 u92 92),Z2808,Z2808⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3986 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1330,(R Z4986 u90 90),Z1330,Z1330⟩,⟨(R u107 Z2229 107),Z6460,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2889,Z7602,Z2889,Z2889⟩⟩,⟨⟨Z724,Z4398,Z724,Z724⟩,⟨(R u95 Z1605 95),Z5375,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6820,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3232,Z7781,Z3232,Z3232⟩⟩,⟨⟨Z1006,(R (R Z4772 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1837,(R Z5646 u90 90),Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z7226,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3500⟩⟩,⟨⟨⟨Z139,Z3769,Z139,Z139⟩,⟨Z1208,(R (R Z4877 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2061,Z6176,Z2061,Z2061⟩,⟨Z2835,Z7488,Z2835,Z2835⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4015 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1418,Z5050,Z1418,Z1418⟩,⟨(R u43 Z2249 43),Z6574,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2965,(R Z7643 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4462 u90 90) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u95 Z1621 95),(R Z5509 u90 90),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨(R u49 Z2491 49),Z6853,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3273⟩,⟨⟨(R Z1037 u92 92),(R (R Z4790 u8 8) u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1882,Z5709,Z1882,Z1882⟩,⟨(R u124 Z2665 124),(R Z7255 u92 92),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1108 22),(R (R (R Z4827 u8 8) u72 72) u90 90),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1964,Z5775,Z1964,Z1964⟩,⟨(R u113 Z2725 113),(R Z7413 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3842,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1275,Z4927,Z1275,Z1275⟩,⟨(R Z2101 u72 72),Z6334,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2856,Z7538,Z2856,Z2856⟩⟩,⟨⟨Z579,Z4056,Z579,Z579⟩,⟨Z1497,(R Z5275 u126 126),Z1497,Z1497⟩,⟨(R u109 Z2314 109),Z6742,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3095 124),Z7683,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z967,Z4676,Z967,Z967⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5572,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),Z7098,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1172 u31 31),(R (R Z4844 u8 8) u72 72),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2003,Z5828,Z2003,Z2003⟩,⟨(R Z2783 u86 86),Z7433,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z323 u8 8),Z3882,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1316,Z4951,Z1316,Z1316⟩,⟨Z2204,Z6416,Z2204,Z2204⟩,⟨Z2877,(R Z7588 u92 92),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4236,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u22 Z1530 22),(R Z5338 u126 126),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 Z2332 45),Z6797,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3151 109),(R Z7737 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z994,(R (R Z4741 u8 8) u72 72),Z994,Z994⟩,⟨Z1780,(R Z5607 u90 90),Z1780,Z1780⟩,⟨(R u113 Z2556 113),Z7190,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u95 Z1189 95),(R (R Z4863 u8 8) u72 72),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2044,Z5994,Z2044,Z2044⟩,⟨Z2815,Z7457,Z2815,Z2815⟩⟩,⟨⟨Z406,(R (R (R Z3999 u8 8) u72 72) u90 90),Z406,Z406⟩,⟨Z1368,Z5013,Z1368,Z1368⟩,⟨(R u107 Z2234 107),Z6480,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2893,Z7619,Z2893,Z2893⟩⟩,⟨⟨(R u95 Z767 95),(R Z4416 u126 126),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u95 Z1609 95),Z5381,(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6828,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3237 u31 31),Z7786,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z1010,(R (R Z4776 u8 8) u72 72),Z1010,Z1010⟩,⟨Z1851,Z5658,Z1851,Z1851⟩,⟨Z2628,Z7234,Z2628,Z2628⟩,Z3512⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3795,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u22 Z1216 22),(R (R Z4882 u8 8) u72 72),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z2072 u8 8),Z6218,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2839,Z7501,Z2839,Z2839⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4023 u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1425,Z5194,Z1425,Z1425⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6584,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2986 124),(R Z7650 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z883,Z4470,Z883,Z883⟩,⟨Z1625,(R (R Z5519 u90 90) u126 126),Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z6869,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3280⟩,⟨⟨(R Z1041 u92 92),(R (R Z4795 u8 8) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1886,Z5716,Z1886,Z1886⟩,⟨(R u124 Z2671 124),Z7261,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,(R (R (R Z4831 u8 8) u72 72) u90 90),Z1148,Z1148⟩,⟨(R Z1969 u6 6),(R Z5781 u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2736,Z7419,Z2736,Z2736⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3861,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1302 u90 90),Z4933,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6346,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2860,Z7567,Z2860,Z2860⟩⟩,⟨⟨Z606,(R Z4072 u90 90),Z606,Z606⟩,⟨(R u95 Z1505 95),Z5293,(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u109 Z2319 109),Z6779,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7688 u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z979,(R Z4702 u126 126),Z979,Z979⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5579 u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),Z7114,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1177,(R (R Z4849 u8 8) u72 72),Z1177,Z1177⟩,⟨Z2020,(R Z5837 u126 126),Z2020,Z2020⟩,⟨Z2787,Z7440,Z2787,Z2787⟩⟩,⟨⟨Z341,Z3886,Z341,Z341⟩,⟨Z1320,Z4971,Z1320,Z1320⟩,⟨(R u43 Z2214 43),Z6430,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2881,(R Z7593 u92 92),Z2881,Z2881⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4294,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u78 Z1548 78),(R Z5347 u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2356 109),Z6803,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3173,(R Z7755 u92 92),Z3173,Z3173⟩⟩,⟨⟨Z998,(R (R Z4745 u8 8) u72 72),Z998,Z998⟩,⟨(R u43 Z1789 43),(R Z5613 u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),Z7196,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,(R (R Z4868 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2049,Z6007,Z2049,Z2049⟩,⟨Z2820,Z7475,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4004 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1383 u31 31),(R Z5019 u126 126),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u107 Z2238 107),Z6492,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2924 113),Z7628,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4424 u90 90),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u95 Z1613 95),(R Z5401 u126 126),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨Z2456,(R Z6843 u92 92),Z2456,Z2456⟩,⟨(R u95 Z3252 95),Z7791,(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩,⟨⟨Z1021,(R (R Z4780 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1862,(R Z5670 u126 126),Z1862,Z1862⟩,⟨Z2651,Z7242,Z2651,Z2651⟩,Z3528⟩⟩,⟨⟨⟨Z175,Z3811,Z175,Z175⟩,⟨Z1234,(R (R (R Z4887 u8 8) u72 72) u126 126),Z1234,Z1234⟩,⟨Z2078,Z6296,Z2078,Z2078⟩,⟨Z2843,Z7508,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4030 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1435 u60 60),Z5225,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2275 107),Z6592,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3018 43),Z7655,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z4508 u126 126),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u16 Z1641 16),Z5532,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2511 113),Z6873,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z1089 u86 86),(R (R Z4814 u8 8) u72 72),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1890,Z5753,Z1890,Z1890⟩,⟨Z2677,Z7289,Z2677,Z2677⟩,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1096 22),(R (R Z4819 u8 8) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 Z1925 109),Z5763,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),Z7402,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z183,Z3825,Z183,Z183⟩,⟨(R (R Z1250 u72 72) u86 86),(R (R Z4893 u8 8) u72 72),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨Z2087,Z6306,Z2087,Z2087⟩,⟨Z2849,(R Z7527 u92 92),Z2849,Z2849⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4036 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1488 u31 31),Z5253,(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u45 Z2300 45),Z6638,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3041 107),Z7669,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z936,Z4574,Z936,Z936⟩,⟨(R Z1647 u31 31),Z5547,(R Z1647 u31 31),(R Z1647 u31 31)⟩,⟨(R u113 Z2516 113),Z7083,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,(R (R (R Z4837 u8 8) u72 72) u90 90),Z1155,Z1155⟩,⟨(R u70 Z1984 70),Z5791,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u22 Z2753 22),(R Z7424 u92 92),(R u22 Z2753 22),(R u22 Z2753 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1309,Z4942,Z1309,Z1309⟩,⟨Z2176,Z6366,Z2176,Z2176⟩,⟨Z2869,Z7574,Z2869,Z2869⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4100,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1519,Z5306,Z1519,Z1519⟩,⟨(R u109 Z2325 109),Z6787,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3115 45),Z7701,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z986,(R Z4732 u126 126),Z986,Z986⟩,⟨Z1756,(R Z5588 u90 90),Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z7140,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3710,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u95 Z1182 95),(R (R Z4855 u8 8) u72 72),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2028,(R Z5864 u126 126),Z2028,Z2028⟩,⟨Z2797,(R Z7448 u92 92),Z2797,Z2797⟩⟩,⟨⟨Z346,(R (R Z3982 u8 8) u72 72),Z346,Z346⟩,⟨Z1325,(R Z4981 u90 90),Z1325,Z1325⟩,⟨(R u107 Z2226 107),Z6446,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2886,Z7599,Z2886,Z2886⟩⟩,⟨⟨(R u78 Z716 78),Z4378,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u95 Z1602 95),Z5358,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6812,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3182,Z7776,Z3182,Z3182⟩⟩,⟨⟨Z1003,(R (R Z4768 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u107 Z1827 107),(R (R Z5641 u90 90) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R Z7217 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1203 22),(R (R (R Z4874 u8 8) u72 72) u126 126),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2055,Z6148,Z2055,Z2055⟩,⟨Z2831,Z7484,Z2831,Z2831⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4010 u8 8) u72 72),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1414,Z5041,Z1414,Z1414⟩,⟨(R u43 Z2244 43),(R Z6536 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2952,Z7634,Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4434 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 Z1618 95),(R Z5413 u126 126),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R Z2485 u80 80),Z6850,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3267,Z7836,Z3267,Z3267⟩⟩,⟨⟨Z1031,(R (R Z4787 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1876,Z5693,Z1876,Z1876⟩,⟨Z2660,(R Z7250 u92 92),Z2660,Z2660⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1102 22),(R (R (R Z4824 u8 8) u72 72) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1939,Z5770,Z1939,Z1939⟩,⟨(R u113 Z2718 113),Z7410,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3829,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1254,(R (R (R Z4899 u8 8) u72 72) u126 126),Z1254,Z1254⟩,⟨(R Z2098 u72 72),Z6314,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2853,Z7534,Z2853,Z2853⟩⟩,⟨⟨Z565,(R (R Z4046 u8 8) u72 72),Z565,Z565⟩,⟨(R u95 Z1494 95),Z5270,(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u45 Z2310 45),Z6700,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3083 124),Z7678,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z959,(R Z4616 u126 126),Z959,Z959⟩,⟨Z1666,Z5566,Z1666,Z1666⟩,⟨(R u113 Z2520 113),Z7094,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1164,(R (R Z4841 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u70 Z1989 70),(R Z5809 u126 126),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2772,Z7430,Z2772,Z2772⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z3879,(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1313,Z4946,Z1313,Z1313⟩,⟨Z2201,Z6406,Z2201,Z2201⟩,⟨Z2874,(R Z7578 u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4116 u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u22 Z1524 22),Z5333,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨Z2329,Z6792,Z2329,Z2329⟩,⟨(R u109 Z3145 109),Z7732,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z991,(R (R (R Z4738 u8 8) u72 72) u90 90),Z991,Z991⟩,⟨Z1774,(R Z5602 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2553 113),Z7163,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3413⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨Z1186,(R (R Z4860 u8 8) u72 72),Z1186,Z1186⟩,⟨Z2038,Z5972,Z2038,Z2038⟩,⟨Z2809,Z7454,Z2809,Z2809⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z3995 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1333,Z4992,Z1333,Z1333⟩,⟨(R u107 Z2230 107),Z6466,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2890,Z7603,Z2890,Z2890⟩⟩,⟨⟨(R u16 Z726 16),Z4400,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u95 Z1606 95),Z5377,(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6823,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3234 u31 31),Z7782,(R Z3234 u31 31),(R Z3234 u31 31)⟩⟩,⟨⟨Z1007,(R (R Z4773 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1840,(R (R Z5648 u90 90) u126 126),Z1840,Z1840⟩,⟨(R u113 Z2616 113),Z7227,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3501⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨Z1210,(R (R Z4878 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2063,Z6182,Z2063,Z2063⟩,⟨Z2836,Z7489,Z2836,Z2836⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4016 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1419,(R Z5052 u126 126),Z1419,Z1419⟩,⟨(R u43 Z2251 43),Z6576,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2970 u60 60),(R Z7646 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4464 u90 90) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u95 Z1622 95),(R Z5510 u90 90),(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨(R u49 Z2496 49),Z6855,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3274⟩,⟨⟨Z1038,(R (R Z4792 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1883,Z5710,Z1883,Z1883⟩,⟨Z2666,(R Z7256 u92 92),Z2666,Z2666⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1110 22),(R (R (R Z4828 u8 8) u72 72) u90 90),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z1965 u6 6),(R Z5777 u126 126),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2726 113),Z7414,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨Z1278,Z4928,Z1278,Z1278⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6336,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2857,Z7558,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z582 16),Z4066,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1499,Z5276,Z1499,Z1499⟩,⟨(R u109 Z2315 109),(R Z6754 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3099 124),Z7684,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z968,(R Z4688 u126 126),Z968,Z968⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5573,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2524 49),Z7102,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1173 u31 31),(R (R Z4845 u8 8) u72 72),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2006,(R Z5830 u126 126),Z2006,Z2006⟩,⟨(R (R Z2784 u86 86) u126 126),(R Z7434 u92 92),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R Z324 u8 8),Z3883,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1317,(R Z4966 u90 90),Z1317,Z1317⟩,⟨Z2206,Z6422,Z2206,Z2206⟩,⟨Z2878,(R Z7590 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u109 Z657 109),(R Z4246 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1532,Z5339,Z1532,Z1532⟩,⟨(R u45 Z2334 45),Z6800,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3153 u126 126),(R Z7738 u92 92),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z995,(R (R Z4742 u8 8) u72 72),Z995,Z995⟩,⟨Z1781,(R Z5608 u90 90),Z1781,Z1781⟩,⟨(R u113 Z2557 113),Z7191,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1190,(R (R Z4864 u8 8) u72 72),Z1190,Z1190⟩,⟨Z2046,Z5996,Z2046,Z2046⟩,⟨Z2816,Z7458,Z2816,Z2816⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4000 u8 8) u72 72) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1369,Z5015,Z1369,Z1369⟩,⟨(R u107 Z2235 107),Z6482,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u49 Z2898 49),Z7623,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z772 u80 80),Z4418,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1610 95),Z5382,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6833,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u95 Z3241 95),Z7787,(R u95 Z3241 95),(R u95 Z3241 95)⟩⟩,⟨⟨Z1016,(R (R Z4777 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1853,Z5663,Z1853,Z1853⟩,⟨Z2647,Z7237,Z2647,Z2647⟩,Z3517⟩⟩,⟨⟨⟨Z165,Z3797,Z165,Z165⟩,⟨Z1219,(R (R Z4883 u8 8) u72 72),Z1219,Z1219⟩,⟨(R Z2075 u8 8),Z6228,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2840,(R Z7502 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4024 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1427,Z5198,Z1427,Z1427⟩,⟨(R u107 Z2272 107),Z6586,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7651 u92 92),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u22 Z894 22),Z4494,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u16 Z1637 16),(R Z5520 u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2508 113),Z6870,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3284⟩,⟨⟨Z1042,(R (R (R Z4797 u8 8) u72 72) u126 126),Z1042,Z1042⟩,⟨Z1887,Z5720,Z1887,Z1887⟩,⟨(R u124 Z2672 124),Z7263,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1149,(R (R (R Z4832 u8 8) u72 72) u90 90),Z1149,Z1149⟩,⟨(R u70 Z1973 70),Z5782,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u22 Z2744 22),Z7420,(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3866,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1304 u90 90),(R Z4935 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6348,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2864,(R Z7568 u92 92),Z2864,Z2864⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4076,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u95 Z1506 95),Z5294,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2321 109),Z6780,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7691 u92 92),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z981,(R Z4704 u126 126),Z981,Z981⟩,⟨Z1731,Z5580,Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R Z7128 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1178,(R (R Z4850 u8 8) u72 72),Z1178,Z1178⟩,⟨Z2021,(R Z5852 u126 126),Z2021,Z2021⟩,⟨Z2790,Z7442,Z2790,Z2790⟩⟩,⟨⟨Z342,(R (R Z3895 u8 8) u72 72),Z342,Z342⟩,⟨Z1321,Z4973,Z1321,Z1321⟩,⟨(R u43 Z2217 43),Z6434,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2882,(R Z7594 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z703 78),(R Z4306 u126 126),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R Z5350 u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨(R u109 Z2357 109),Z6806,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3176,(R Z7759 u92 92),Z3176,Z3176⟩⟩,⟨⟨Z999,(R (R Z4746 u8 8) u72 72),Z999,Z999⟩,⟨(R u43 Z1801 43),(R (R Z5615 u90 90) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2579 49),Z7198,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u95 Z1194 95),(R (R Z4869 u8 8) u72 72),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2050,Z6012,Z2050,Z2050⟩,⟨Z2821,Z7478,Z2821,Z2821⟩⟩,⟨⟨Z455,(R (R Z4006 u8 8) u72 72),Z455,Z455⟩,⟨(R Z1385 u31 31),Z5020,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2239 107),(R Z6494 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2928 113),Z7629,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4426 u90 90),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u95 Z1614 95),Z5402,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨Z2478,(R Z6844 u92 92),Z2478,Z2478⟩,⟨(R u95 Z3255 95),Z7792,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨Z1022,(R (R (R Z4782 u8 8) u72 72) u126 126),Z1022,Z1022⟩,⟨Z1869,Z5671,Z1869,Z1869⟩,⟨(R Z2652 u60 60),Z7244,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3531⟩⟩,⟨⟨⟨Z176,Z3818,Z176,Z176⟩,⟨Z1236,(R (R Z4888 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2080,Z6298,Z2080,Z2080⟩,⟨Z2845,Z7511,Z2845,Z2845⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4031 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1437 u60 60),Z5231,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6597,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7656,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z4510,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u16 Z1642 16),Z5537,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2512 113),Z6875,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3298⟩,⟨⟨(R Z1090 u86 86),(R (R Z4815 u8 8) u72 72),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u45 Z1892 45),Z5756,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,Z7292,Z2681,Z2681⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u22 Z1097 22),(R (R Z4820 u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u109 Z1930 109),Z5764,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),Z7406,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z187,Z3826,Z187,Z187⟩,⟨(R (R Z1251 u72 72) u86 86),(R (R Z4894 u8 8) u72 72),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2089,Z6308,Z2089,Z2089⟩,⟨Z2850,(R Z7530 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4042 u8 8) u72 72) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1489 u31 31),Z5259,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 Z2301 45),Z6664,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),Z7674,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z941,Z4576,Z941,Z941⟩,⟨(R u95 Z1653 95),(R Z5549 u126 126),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u113 Z2517 113),Z7086,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1158,(R (R Z4838 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u70 Z1985 70),Z5792,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u22 Z2754 22),Z7425,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1310,Z4943,Z1310,Z1310⟩,⟨Z2177,Z6368,Z2177,Z2177⟩,⟨Z2870,Z7575,Z2870,Z2870⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4104,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1520,Z5309,Z1520,Z1520⟩,⟨(R u109 Z2326 109),Z6788,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3117 45),Z7703,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z988,(R (R Z4734 u8 8) u72 72),Z988,Z988⟩,⟨Z1768,(R Z5593 u90 90),Z1768,Z1768⟩,⟨(R u113 Z2550 113),Z7141,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u95 Z1183 95),(R (R (R Z4857 u8 8) u72 72) u126 126),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨Z2806,(R Z7449 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z3983 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1326,(R Z4982 u90 90),Z1326,Z1326⟩,⟨(R u107 Z2227 107),(R Z6456 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2887,Z7600,Z2887,Z2887⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4382,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u95 Z1603 95),Z5368,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6814,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3184,Z7778,Z3184,Z3184⟩⟩,⟨⟨Z1004,(R (R Z4770 u8 8) u72 72),Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R Z5643 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),Z7218,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1205 22),(R (R Z4875 u8 8) u72 72),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2057,Z6156,Z2057,Z2057⟩,⟨Z2833,Z7485,Z2833,Z2833⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4011 u8 8) u72 72),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1415,Z5047,Z1415,Z1415⟩,⟨(R u43 Z2246 43),(R Z6562 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2956,Z7637,Z2956,Z2956⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4450 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u95 Z1619 95),Z5414,(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨(R Z2486 u80 80),Z6851,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3268,Z7839,Z3268,Z3268⟩⟩,⟨⟨Z1034,(R (R Z4788 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1879,(R Z5700 u126 126),Z1879,Z1879⟩,⟨(R u124 Z2662 124),(R Z7251 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1104 22),(R (R Z4825 u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1943,Z5773,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z7411,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z191,Z3830,Z191,Z191⟩,⟨Z1255,(R (R Z4900 u8 8) u72 72),Z1255,Z1255⟩,⟨(R Z2099 u72 72),Z6316,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2854,Z7535,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4047 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u95 Z1495 95),Z5271,(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u45 Z2311 45),(R Z6738 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3089 124),Z7681,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z960,Z4632,Z960,Z960⟩,⟨(R (R Z1677 u80 80) u92 92),Z5567,(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u113 Z2521 113),Z7095,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R (R Z4842 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1990,Z5810,Z1990,Z1990⟩,⟨(R Z2781 u126 126),Z7431,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨Z1314,Z4947,Z1314,Z1314⟩,⟨Z2202,(R Z6410 u92 92),Z2202,Z2202⟩,⟨Z2875,Z7579,Z2875,Z2875⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4120,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1526,Z5335,Z1526,Z1526⟩,⟨(R u45 Z2330 45),Z6794,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3147 109),(R Z7735 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z992,(R (R Z4739 u8 8) u72 72),Z992,Z992⟩,⟨Z1775,(R Z5603 u90 90),Z1775,Z1775⟩,⟨(R u113 Z2554 113),Z7167,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1187,(R (R Z4861 u8 8) u72 72),Z1187,Z1187⟩,⟨Z2041,Z5978,Z2041,Z2041⟩,⟨Z2810,Z7455,Z2810,Z2810⟩⟩,⟨⟨(R Z351 u72 72),(R (R Z3996 u8 8) u72 72),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1360,Z4997,Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z6476,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2891,Z7604,Z2891,Z2891⟩⟩,⟨⟨(R Z750 u31 31),Z4402,(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u95 Z1607 95),Z5378,(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6824,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3235 u31 31),Z7783,(R Z3235 u31 31),(R Z3235 u31 31)⟩⟩,⟨⟨Z1008,(R (R Z4774 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1849,(R Z5649 u90 90),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z7228 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3505⟩⟩,⟨⟨⟨Z161,Z3793,Z161,Z161⟩,⟨(R u22 Z1212 22),(R (R Z4879 u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2066,Z6186,Z2066,Z2066⟩,⟨Z2837,Z7492,Z2837,Z2837⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4019 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1421,Z5053,Z1421,Z1421⟩,⟨(R u107 Z2269 107),Z6580,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2972 u60 60),(R Z7647 u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4466 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u95 Z1623 95),(R Z5513 u90 90),(R u95 Z1623 95),(R u95 Z1623 95)⟩,⟨(R u49 Z2505 49),Z6863,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3278⟩,⟨⟨(R Z1039 u92 92),(R (R Z4793 u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1884,Z5713,Z1884,Z1884⟩,⟨(R u124 Z2668 124),Z7258,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1113 22),(R (R (R Z4829 u8 8) u72 72) u90 90),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R Z1966 u6 6),Z5778,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2731,Z7417,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),Z3847,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1293,Z4931,Z1293,Z1293⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6342,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2858,Z7561,Z2858,Z2858⟩⟩,⟨⟨Z589,Z4068,Z589,Z589⟩,⟨Z1501,Z5279,Z1501,Z1501⟩,⟨(R u109 Z2316 109),Z6755,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7686,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z969,Z4694,Z969,Z969⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5576,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),Z7103,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1175,(R (R (R Z4847 u8 8) u72 72) u126 126),Z1175,Z1175⟩,⟨Z2017,Z5831,Z2017,Z2017⟩,⟨(R (R Z2785 u86 86) u126 126),Z7435,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z325 u8 8),Z3884,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1318,Z4967,Z1318,Z1318⟩,⟨(R u43 Z2212 43),Z6426,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2879,(R Z7591 u92 92),Z2879,Z2879⟩⟩,⟨⟨(R u109 Z659 109),(R Z4262 u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u22 Z1534 22),(R Z5340 u90 90),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2335 45),Z6801,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3169,(R Z7739 u92 92),Z3169,Z3169⟩⟩,⟨⟨Z996,(R (R Z4743 u8 8) u72 72),Z996,Z996⟩,⟨Z1782,(R Z5609 u90 90),Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R Z7192 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u95 Z1191 95),(R (R (R Z4866 u8 8) u72 72) u126 126),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2047,Z6005,Z2047,Z2047⟩,⟨Z2817,Z7459,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4002 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1381 u31 31),Z5016,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2236 107),Z6486,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2902 49),Z7626,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z783 16),Z4420,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u95 Z1611 95),Z5392,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨Z2435,(R Z6839 u92 92),Z2435,Z2435⟩,⟨(R u95 Z3244 95),Z7788,(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩,⟨⟨Z1018,(R (R Z4778 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1856,Z5664,Z1856,Z1856⟩,⟨(R Z2649 u60 60),(R Z7238 u92 92),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3519⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3799,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1226 u8 8),(R (R Z4884 u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2076,Z6230,Z2076,Z2076⟩,⟨Z2841,Z7503,Z2841,Z2841⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4026 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1430,Z5201,Z1430,Z1430⟩,⟨(R u107 Z2273 107),Z6588,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,Z7653,Z2999,Z2999⟩⟩,⟨⟨(R u22 Z901 22),Z4496,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1638,Z5522,Z1638,Z1638⟩,⟨(R u113 Z2509 113),Z6871,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u22 Z1044 22),(R (R Z4798 u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1888,Z5743,Z1888,Z1888⟩,⟨Z2673,Z7264,Z2673,Z2673⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1151,(R (R (R Z4833 u8 8) u72 72) u90 90),Z1151,Z1151⟩,⟨(R u70 Z1976 70),(R Z5784 u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2748,Z7421,Z2748,Z2748⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3868,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1305 u90 90),Z4938,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6350,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2866,Z7569,Z2866,Z2866⟩⟩,⟨⟨(R Z613 u80 80),Z4078,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u95 Z1507 95),Z5297,(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2322 109),Z6781,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7693 u92 92),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z983,Z4708,Z983,Z983⟩,⟨Z1742,(R Z5582 u126 126),Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R Z7133 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u95 Z1179 95),(R (R Z4852 u8 8) u72 72),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z2022,(R Z5855 u126 126),Z2022,Z2022⟩,⟨Z2791,Z7443,Z2791,Z2791⟩⟩,⟨⟨Z343,(R (R Z3974 u8 8) u72 72),Z343,Z343⟩,⟨Z1322,Z4974,Z1322,Z1322⟩,⟨(R u43 Z2222 43),Z6436,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2883,(R Z7595 u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4310,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u95 Z1599 95),(R Z5351 u90 90),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6808 u92 92),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3179,(R Z7763 u92 92),Z3179,Z3179⟩⟩,⟨⟨Z1000,(R (R Z4747 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u107 Z1815 107),(R Z5616 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),Z7200,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1197,(R (R Z4870 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2051,Z6112,Z2051,Z2051⟩,⟨Z2822,Z7479,Z2822,Z2822⟩⟩,⟨⟨Z459,(R (R Z4007 u8 8) u72 72),Z459,Z459⟩,⟨(R u95 Z1397 95),Z5024,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2240 107),Z6526,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2937 113),Z7631,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4428 u90 90),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u95 Z1615 95),Z5408,(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨Z2482,(R Z6845 u92 92),Z2482,Z2482⟩,⟨Z3258,Z7793,Z3258,Z3258⟩⟩,⟨⟨Z1025,(R (R Z4783 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1870,Z5675,Z1870,Z1870⟩,⟨(R Z2653 u60 60),Z7246,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3536⟩⟩,⟨⟨⟨Z177,Z3820,Z177,Z177⟩,⟨Z1245,(R (R Z4889 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2081,Z6300,Z2081,Z2081⟩,⟨Z2846,(R Z7512 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4032 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1466,(R Z5233 u126 126),Z1466,Z1466⟩,⟨(R u107 Z2277 107),Z6598,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7657,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4546 u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1643,Z5538,Z1643,Z1643⟩,⟨(R u113 Z2513 113),Z7069,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3299⟩,⟨⟨(R Z1091 u86 86),(R (R Z4816 u8 8) u72 72),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u45 Z1904 45),Z5757,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2682 49),Z7398,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1099 22),(R (R Z4821 u8 8) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u109 Z1931 109),(R Z5766 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),Z7407,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3827,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1252 u72 72),(R (R (R Z4896 u8 8) u72 72) u126 126),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2092,(R Z6310 u92 92),Z2092,Z2092⟩,⟨Z2851,Z7532,Z2851,Z2851⟩⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4043 u8 8) u72 72) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1490 u31 31),Z5268,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 Z2306 45),Z6694,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3079 124),Z7676,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z957,(R Z4582 u126 126),Z957,Z957⟩,⟨(R u95 Z1655 95),Z5550,(R u95 Z1655 95),(R u95 Z1655 95)⟩,⟨(R u113 Z2518 113),Z7089,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,(R (R Z4839 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u70 Z1987 70),(R Z5794 u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2755,Z7428,Z2755,Z2755⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3877,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1311,Z4944,Z1311,Z1311⟩,⟨Z2178,Z6402,Z2178,Z2178⟩,⟨Z2872,Z7576,Z2872,Z2872⟩⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,⟨(R u22 Z1521 22),Z5328,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2327 109),Z6789,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3121 45),Z7704,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z989,(R (R Z4735 u8 8) u72 72),Z989,Z989⟩,⟨Z1771,(R (R Z5596 u90 90) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2551 113),Z7142,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1184,(R (R Z4858 u8 8) u72 72),Z1184,Z1184⟩,⟨Z2032,(R Z5868 u126 126),Z2032,Z2032⟩,⟨Z2807,(R Z7451 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z3984 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1327,(R Z4985 u90 90),Z1327,Z1327⟩,⟨(R u107 Z2228 107),Z6458,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2888,Z7601,Z2888,Z2888⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4383,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u95 Z1604 95),Z5372,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6819 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,Z7779,Z3211,Z3211⟩⟩,⟨⟨Z1005,(R (R (R Z4771 u8 8) u72 72) u90 90),Z1005,Z1005⟩,⟨Z1833,(R (R Z5645 u90 90) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z7223,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1206,(R (R Z4876 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2060,Z6174,Z2060,Z2060⟩,⟨Z2834,Z7487,Z2834,Z2834⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4012 u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1416,(R Z5049 u126 126),Z1416,Z1416⟩,⟨(R u43 Z2247 43),(R Z6564 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2963,Z7639,Z2963,Z2963⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4452 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u95 Z1620 95),(R Z5417 u126 126),(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨(R u49 Z2490 49),Z6852,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3272,Z7851,Z3272,Z3272⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z4789 u8 8) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1880,Z5701,Z1880,Z1880⟩,⟨(R u124 Z2663 124),(R Z7253 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1106 22),(R (R (R Z4826 u8 8) u72 72) u90 90),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1955,Z5774,Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z7412,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3835,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1267,(R (R (R Z4903 u8 8) u72 72) u126 126),Z1267,Z1267⟩,⟨(R Z2100 u72 72),Z6332,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2855,Z7536,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4048 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u95 Z1496 95),Z5273,(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u45 Z2312 45),Z6739,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3092 124),Z7682,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z962,Z4656,Z962,Z962⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5570 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,(R Z7097 u92 92),Z2522,Z2522⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1169 u31 31),(R (R Z4843 u8 8) u72 72),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z1996,(R Z5816 u126 126),Z1996,Z1996⟩,⟨(R (R Z2782 u86 86) u126 126),Z7432,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z320,Z3881,Z320,Z320⟩,⟨Z1315,(R Z4950 u126 126),Z1315,Z1315⟩,⟨Z2203,Z6414,Z2203,Z2203⟩,⟨Z2876,Z7584,Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4204 u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u22 Z1528 22),Z5336,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2331 45),(R Z6796 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3150 109),(R Z7736 u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z993,(R (R Z4740 u8 8) u72 72),Z993,Z993⟩,⟨Z1779,(R (R Z5606 u90 90) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2555 113),Z7189,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u95 Z1188 95),(R (R Z4862 u8 8) u72 72),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2043,Z5984,Z2043,Z2043⟩,⟨Z2813,Z7456,Z2813,Z2813⟩⟩,⟨⟨Z352,(R (R (R Z3998 u8 8) u72 72) u90 90),Z352,Z352⟩,⟨Z1362,Z5007,Z1362,Z1362⟩,⟨(R u107 Z2233 107),Z6478,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2892,Z7617,Z2892,Z2892⟩⟩,⟨⟨(R u95 Z764 95),(R Z4414 u126 126),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1608 95),(R Z5380 u126 126),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6825,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3236 u31 31),Z7784,(R Z3236 u31 31),(R Z3236 u31 31)⟩⟩,⟨⟨Z1009,(R (R Z4775 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1850,(R (R Z5652 u90 90) u126 126),Z1850,Z1850⟩,⟨Z2626,Z7229,Z2626,Z2626⟩,Z3506⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3794,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u22 Z1214 22),(R (R (R Z4881 u8 8) u72 72) u126 126),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2070,(R Z6196 u92 92),Z2070,Z2070⟩,⟨Z2838,Z7497,Z2838,Z2838⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4020 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1424,(R Z5056 u126 126),Z1424,Z1424⟩,⟨(R u107 Z2270 107),Z6582,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z2975 124),(R Z7648 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4468 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u95 Z1624 95),(R Z5516 u90 90),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R u113 Z2506 113),Z6866,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3279⟩,⟨⟨(R Z1040 u92 92),(R (R Z4794 u8 8) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1885,(R Z5715 u126 126),Z1885,Z1885⟩,⟨(R u124 Z2669 124),Z7259,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 (R Z1119 u6 6) 22),(R (R (R Z4830 u8 8) u72 72) u90 90),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨(R Z1967 u6 6),Z5779,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2734,Z7418,Z2734,Z2734⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3854,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1301 u90 90),Z4932,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6344,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2859,Z7563,Z2859,Z2859⟩⟩,⟨⟨Z593,(R Z4070 u90 90),Z593,Z593⟩,⟨(R u95 Z1503 95),(R Z5283 u126 126),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u109 Z2317 109),Z6758,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7687,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z971,Z4696,Z971,Z971⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5577,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),Z7109,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3690,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u95 Z1176 95),(R (R Z4848 u8 8) u72 72),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z2018,(R Z5833 u126 126),Z2018,Z2018⟩,⟨(R (R Z2786 u86 86) u126 126),Z7438,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z340,Z3885,Z340,Z340⟩,⟨Z1319,Z4969,Z1319,Z1319⟩,⟨(R u43 Z2213 43),Z6428,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2880,(R Z7592 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u109 Z660 109),Z4266,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u22 Z1537 22),(R Z5341 u90 90),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2337 45),Z6802,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3171,(R Z7740 u92 92),Z3171,Z3171⟩⟩,⟨⟨Z997,(R (R Z4744 u8 8) u72 72),Z997,Z997⟩,⟨Z1784,(R Z5611 u90 90),Z1784,Z1784⟩,⟨Z2574,Z7193,Z2574,Z2574⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u95 Z1192 95),(R (R Z4867 u8 8) u72 72),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2048,Z6006,Z2048,Z2048⟩,⟨Z2819,Z7460,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4003 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1382 u31 31),Z5017,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2237 107),Z6490,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2916,Z7627,Z2916,Z2916⟩⟩,⟨⟨(R u16 Z784 16),(R Z4422 u90 90),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u95 Z1612 95),Z5399,(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u16 Z2455 16),(R Z6842 u92 92),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u95 Z3246 95),Z7790,(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨Z1019,(R (R Z4779 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1858,Z5665,Z1858,Z1858⟩,⟨(R Z2650 u60 60),Z7239,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3525⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3800,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1232,(R (R Z4885 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2077,Z6232,Z2077,Z2077⟩,⟨Z2842,Z7507,Z2842,Z2842⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4028 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1434,Z5204,Z1434,Z1434⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6590,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u43 Z3011 43),Z7654,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z907,(R Z4506 u126 126),Z907,Z907⟩,⟨(R u16 Z1639 16),Z5527,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2510 113),Z6872,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u124 Z3296 124)⟩,⟨⟨Z1068,(R (R (R Z4813 u8 8) u72 72) u90 90),Z1068,Z1068⟩,⟨Z1889,Z5746,Z1889,Z1889⟩,⟨(R u124 Z2674 124),Z7277,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1152,(R (R (R Z4834 u8 8) u72 72) u90 90),Z1152,Z1152⟩,⟨(R u70 Z1979 70),Z5785,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u22 Z2749 22),Z7422,(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u65 Z231 65),Z3873,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1306,(R Z4939 u90 90),Z1306,Z1306⟩,⟨Z2155,Z6356,Z2155,Z2155⟩,⟨Z2867,Z7572,Z2867,Z2867⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4088,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1509,Z5298,Z1509,Z1509⟩,⟨(R u109 Z2323 109),(R Z6783 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,(R Z7695 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z984,(R Z4714 u126 126),Z984,Z984⟩,⟨Z1754,Z5583,Z1754,Z1754⟩,⟨(R u49 Z2531 49),Z7138,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3707,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1180,(R (R Z4853 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2023,Z5856,Z2023,Z2023⟩,⟨Z2795,(R Z7444 u92 92),Z2795,Z2795⟩⟩,⟨⟨Z344,(R (R Z3975 u8 8) u72 72),Z344,Z344⟩,⟨Z1323,Z4975,Z1323,Z1323⟩,⟨(R u43 Z2224 43),Z6438,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2884,(R Z7596 u92 92),Z2884,Z2884⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4370 u90 90),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u95 Z1600 95),Z5353,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u109 Z2360 109),Z6809,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3180,(R Z7764 u92 92),Z3180,Z3180⟩⟩,⟨⟨Z1001,(R (R (R Z4749 u8 8) u72 72) u126 126),Z1001,Z1001⟩,⟨(R u107 Z1818 107),(R Z5624 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),Z7201,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,(R (R Z4871 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2052,Z6118,Z2052,Z2052⟩,⟨Z2823,Z7480,Z2823,Z2823⟩⟩,⟨⟨Z475,(R (R Z4008 u8 8) u72 72),Z475,Z475⟩,⟨(R u95 Z1403 95),Z5032,(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2241 107),Z6532,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2942,Z7632,Z2942,Z2942⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4430 u90 90),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u95 Z1616 95),(R Z5410 u126 126),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R Z2483 u80 80),(R Z6847 u92 92),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3264,Z7795,Z3264,Z3264⟩⟩,⟨⟨Z1027,(R (R Z4785 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1873,Z5682,Z1873,Z1873⟩,⟨(R Z2654 u60 60),Z7247,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3540⟩⟩,⟨⟨⟨Z181,Z3821,Z181,Z181⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z4890 u8 8) u72 72),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2083,Z6302,Z2083,Z2083⟩,⟨Z2847,(R Z7522 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4034 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1471,(R Z5237 u90 90),Z1471,Z1471⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6599,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7658,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z933 u90 90),Z4563,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u16 Z1644 16),Z5544,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2514 113),Z7073,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z1093 u86 86),(R (R Z4817 u8 8) u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 Z1918 109),(R Z5759 u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),Z7399,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3586⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31502 ok31502)
