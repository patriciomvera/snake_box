import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s16607 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822347323339725979692) (lf 57349) (lf 57349)) (node (lf 8781505959783715618958) (lf 765703203097755686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15503777959) (lf 107214866989114)) (node (node (lf 11476885643) (lf 100064014762038) (lf 11476885643) (lf 11476885643)) (lf 94905178124558541550665754) (lf 14020088513050675347516) (lf 837753097467363352)) (node (node (lf 1269899) (lf 116009886089258) (lf 1269899) (lf 1269899)) (lf 97926681115941660810297348) (lf 3457357) (lf 774706004842872862)) (node (node (lf 90068884478223274941366282) (lf 846751504521461768) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14295908500) (lf 83570400452632) (lf 4295393320))) (node (node (node (lf 1597587) (lf 837765196524503086) (lf 1597587) (lf 1597587)) (node (lf 7583703085) (lf 8781442906086034505770) (lf 7583703085) (lf 7583703085)) (lf 16846250155) (lf 113260637421646)) (node (node (lf 113810124955783) (lf 109958679560256) (lf 113810124955783) (lf 113810124955783)) (lf 68723570860085) (lf 3326217) (lf 837753097870065688)) (node (node (lf 104464276209806) (lf 950367286265937982) (lf 104464276209806) (lf 104464276209806)) (lf 12101532535098123517960) (lf 3162467) (lf 954849988058710046)) (node (node (lf 59927477723179) (lf 1071934784022577166) (lf 59927477723179) (lf 59927477723179)) (lf 1007643) (lf 918841536971112478) (lf 112158508154920))) (node (node (node (lf 2617319431) (lf 109955995140148) (lf 2617319431) (lf 2617319431)) (node (lf 8929061901273685835922) (lf 1062946276331290672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 69826572574767) (lf 7600770210677578252312)) (node (node (lf 7748434236364146507923) (lf 8456634432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738356146207) (lf 3309863) (lf 7822320290746845429784)) (node (node (lf 88255274378863047984037892) (lf 6272631650169745866760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1679563) (lf 3449251) (lf 837756400431480862)) (node (node (lf 1433647) (lf 8781505944386189901844) (lf 1433647) (lf 1433647)) (lf 942187) (lf 94568939651116) (lf 783720901484331052))) (node (node (node (lf 4899151881) (lf 837769594571014198) (lf 4899151881) (lf 4899151881)) (node (lf 12819292339) (lf 1062953972912685118) (lf 12819292339) (lf 12819292339)) (lf 64329148440629) (lf 7822194189957278826520)) (node (node (lf 12282175639) (lf 950352989393338382) (lf 12282175639) (lf 12282175639)) (lf 105015642808479) (lf 3350935) (lf 83571340345368)) (node (node (lf 1035927981061849222) (lf 765686710423339016) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1695949) (lf 3539327) (lf 954849990877544478)) (node (node (lf 97318524477583) (lf 7010555471708161441828) (lf 97318524477583) (lf 97318524477583)) (lf 7315726437) (lf 113260637044788) (lf 900814488306450476)))) (node (node (node (node (lf 1138821) (lf 954857687458938924) (lf 1138821) (lf 1138821)) (node (lf 3288719405) (lf 792724800862027814) (lf 3288719405) (lf 3288719405)) (lf 108807456308923179341512744) (lf 113260637044800)) (node (node (lf 1417349) (lf 927843783054721082) (lf 1417349) (lf 1417349)) (lf 105015911211163) (lf 14093884496544902529118) (lf 927825091356950552)) (node (node (lf 12550660251) (lf 950357389721616432) (lf 12550660251) (lf 12550660251)) (lf 8412634141899923931268) (lf 3490127) (lf 6715398556030482104350)) (node (node (lf 102816082649227) (lf 74774576168968) (lf 102816082649227) (lf 102816082649227)) (lf 974871) (lf 83571205759000) (lf 954863182198259752))) (node (node (node (lf 4630683653) (lf 927837185984954414) (lf 4630683653) (lf 4630683653)) (node (lf 7583834161) (lf 6936777509209513541680) (lf 7583834161) (lf 7583834161)) (lf 68727060930637) (lf 10939777136)) (node (node (lf 927828394254614662) (lf 954875276826345536) (lf 927828394254614662) (lf 927828394254614662)) (lf 68723839311917) (lf 3277077) (lf 837753101091291160)) (node (node (lf 4362330137) (lf 116011228364862) (lf 4362330137) (lf 4362330137)) (lf 110514207752328) (lf 3309929) (lf 6863008537417445982238)) (node (node (lf 59927477723173) (lf 6936714443421567451156) (lf 59927477723173) (lf 59927477723173)) (lf 2056395) (lf 89620801880094) (lf 116556688949288))) (node (node (node (lf 11208302727) (lf 7516717108) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 7010609522600271380530) (lf 29140480991253) (lf 29140480991253)) (lf 131407344877742) (lf 711652312464211992)) (node (node (lf 10268876947) (lf 954875278705459276) (lf 10268876947) (lf 10268876947)) (lf 34638576148511) (lf 3244331) (lf 7600977376260437671960)) (node (node (lf 125355399856260) (lf 738665112659066888) (lf 125355399856260) (lf 125355399856260)) (lf 1941709) (lf 3391869) (lf 927828389891932190)) (node (node (lf 61026184060967) (lf 6936723459416915230756) (lf 61026184060967) (lf 61026184060967)) (lf 1990885) (lf 94566322036780) (lf 94566321913900))) (node (node (node (lf 110511187370117) (lf 927841584031465526) (lf 110511187370117) (lf 110511187370117)) (lf 12819292311) (lf 8523800631) (lf 783709901536215064)) (node (node (lf 12282224791) (lf 950363984912433172) (lf 12282224791) (lf 12282224791)) (lf 105015844126878) (lf 3473729) (lf 86865713889310)) (node (node (lf 26940786663433) (lf 7010555456314998652936) (lf 26940786663433) (lf 26940786663433)) (lf 696403) (lf 774708756306296856) (lf 94561490010152)) (node (node (lf 131403519221903) (lf 7010564478907416199204) (lf 131403519221903) (lf 131403519221903)) (lf 7852564549) (lf 13087244340) (lf 94565516705836)))) (node (node (node (node (lf 1138823) (lf 95661807009838) (lf 1138823) (lf 1138823)) (node (lf 62125695688745) (lf 846767996390572070) (lf 62125695688745) (lf 62125695688745)) (lf 7449960491) (lf 13087146048)) (node (node (lf 1171471) (lf 102263037624378) (lf 1171471) (lf 1171471)) (lf 9224227824150620029082) (lf 115457101795695841518534718) (lf 6863008534118911098904)) (node (node (lf 1548437) (lf 1062965522348212272) (lf 1548437) (lf 1548437)) (lf 15503794375) (lf 3424597) (lf 783713204902936606)) (node (node (lf 8633913990596238000266) (lf 6567833601843698991118) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1630359) (lf 878296495940796446) (lf 102262903357480))) (node (node (node (lf 11074084997) (lf 927837189072076846) (lf 11074084997) (lf 11074084997)) (node (lf 1450156) (lf 846773493948710960) (lf 1450156) (lf 1450156)) (lf 110016824881924623630630956) (lf 6346391613663047041048)) (node (node (lf 122889) (lf 954876376337989696) (lf 122889) (lf 122889)) (lf 1564735) (lf 3178789) (lf 918817891968090136)) (node (node (lf 319523) (lf 6051171642093026263048) (lf 319523) (lf 319523)) (lf 8634004080183119200394) (lf 3375473) (lf 7600878300367170224158)) (node (node (lf 15906218155) (lf 7010555462912068419604) (lf 15906218155) (lf 15906218155)) (lf 8389369941) (lf 10939170856) (lf 783720896652492844))) (node (node (node (lf 13355835527) (lf 954875276826345524) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299813) (lf 855787290273235004) (lf 64325524299813) (lf 64325524299813)) (lf 62129856946225) (lf 83571205537816)) (node (node (lf 14295408773) (lf 113258020077646) (lf 14295408773) (lf 14295408773)) (lf 69823216705567) (lf 3178801) (lf 918817895323631640)) (node (node (lf 56628540153895) (lf 6494001586253917896712) (lf 56628540153895) (lf 56628540153895)) (lf 12322848423038629232654) (lf 3506557) (lf 86869874835486)) (node (node (lf 61026049777679) (lf 6494019616045590200356) (lf 61026049777679) (lf 61026049777679)) (lf 1892547) (lf 107214061174830) (lf 7379517379178834346028))) (node (node (node (lf 109961364447366) (lf 100064014368822) (lf 109961364447366) (lf 109961364447366)) (lf 855784546461073558) (lf 8523833459) (lf 7379481339386699038744)) (node (node (lf 10330573011789929414664) (lf 950363985986175012) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1441187619047702576) (lf 3260741) (lf 6420241643651337650206)) (node (node (lf 57727649128485) (lf 792708308992917512) (lf 57727649128485) (lf 57727649128485)) (lf 1728659) (lf 878301993096364056) (lf 94566321848360)) (node (node (lf 105015105904783) (lf 846766896878944292) (lf 105015105904783) (lf 105015105904783)) (lf 15906676901) (lf 107214598045750) (lf 900814490990870572)))) (node (node (node (node (lf 1204363) (lf 819750797209681966) (lf 1204363) (lf 1204363)) (node (lf 35737416605737) (lf 6936768498711723900970) (lf 35737416605737) (lf 35737416605737)) (lf 15906726059) (lf 13087260736)) (node (node (lf 96217938911371) (lf 102263038017594) (lf 96217938911371) (lf 96217938911371)) (lf 35738222026805) (lf 3293443) (lf 7600878297068635340824)) (node (node (lf 86441664369572064459407374) (lf 950363987596787772) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1646665) (lf 3391835) (lf 86865713987614)) (node (node (lf 33538393350187) (lf 846754802251038734) (lf 33538393350187) (lf 33538393350187)) (lf 5973286937) (lf 878301993499017246) (lf 7516717096))) (node (node (node (lf 1613957) (lf 100063074762804) (lf 1613957) (lf 1613957)) (node (lf 92487031319405306755432466) (lf 855780693203468336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 130307833036972) (lf 6862900447727854010392)) (node (node (lf 1204243) (lf 116555749425216) (lf 1204243) (lf 1204243)) (lf 69823350956091) (lf 3309861) (lf 83571205734424)) (node (node (lf 1368227) (lf 8781289765007005958152) (lf 1368227) (lf 1368227)) (lf 1495245658989871172) (lf 3482023) (lf 819742002056183838)) (node (node (lf 12684992677) (lf 801722105317441556) (lf 12684992677) (lf 12684992677)) (lf 778271) (lf 900814494413422636) (lf 7527055302971760164908))) (node (node (node (lf 1122313) (lf 8322416692) (lf 1122313) (lf 1122313)) (node (lf 11437260579116744491030) (lf 1062952873401057340) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1657386792662138928) (lf 774702703086764056)) (node (node (lf 3691241495) (lf 950352988990685192) (lf 3691241495) (lf 3691241495)) (lf 69823216607263) (lf 3424567) (lf 954846691403137048)) (node (node (lf 127005338427527) (lf 8781397851398063046664) (lf 127005338427527) (lf 127005338427527)) (lf 13893165199) (lf 3408255) (lf 918821193858514974)) (node (node (lf 105015240155307) (lf 765702103586127908) (lf 105015240155307) (lf 105015240155307)) (lf 1990851) (lf 10939269172) (lf 819749698637578284))) (node (node (node (lf 1269899) (lf 927841587118587958) (lf 1269899) (lf 1269899)) (lf 34638710399019) (lf 16846250171) (lf 783709905562746904)) (node (node (lf 84122707067016) (lf 950356289807319082) (lf 84122707067016) (lf 84122707067016)) (lf 1663171) (lf 3457353) (lf 7379472335485979164702)) (node (node (lf 1400875) (lf 7231970428395444469768) (lf 1400875) (lf 1400875)) (lf 102762974726248130400632852) (lf 918841536568459288) (lf 954858784151683112)) (node (node (lf 7010555477762724118670) (lf 8707718976887310499876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 7047274535) (lf 100066497904694) (lf 7822338316140471222316))))) (node (node (node (node (node (lf 90119) (lf 927836088755142700) (lf 90119) (lf 90119)) (node (lf 8781505959233624260750) (lf 6567833615037838524454) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 62129454243913) (lf 109962102112320)) (node (node (lf 13624500363) (lf 100064014860342) (lf 13624500363) (lf 13624500363)) (lf 105016045559987) (lf 14020088513050675216444) (lf 83567179104280)) (node (node (lf 1532059) (lf 1062965521945559082) (lf 1532059) (lf 1532059)) (lf 117111478853765) (lf 3490125) (lf 774706005648179230)) (node (node (lf 90068884532266470469812234) (lf 855758702970912776) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 729159) (lf 107212585173016) (lf 116553870114856))) (node (node (node (lf 7158066364012550996100) (lf 837765196658720814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477609) (lf 7010609518202224869418) (lf 4362477609) (lf 4362477609)) (lf 15772246187) (lf 116559172206676)) (node (node (lf 113811198697607) (lf 109959484866624) (lf 113811198697607) (lf 113811198697607)) (lf 68723570860077) (lf 3375377) (lf 7379535382582227583000)) (node (node (lf 104464276177038) (lf 116011228266558) (lf 104464276177038) (lf 104464276177038)) (lf 13490512069) (lf 3342691) (lf 86868935213086)) (node (node (lf 33538393350181) (lf 8781713106670514438158) (lf 33538393350181) (lf 33538393350181)) (lf 104576584825608356753915930) (lf 927848736225869854) (lf 113258019799080))) (node (node (node (lf 2617368583) (lf 112155286831156) (lf 2617368583) (lf 2617368583)) (node (lf 33538661834789) (lf 96764808724528) (lf 33538661834789) (lf 33538661834789)) (lf 62129856700463) (lf 7822131139562495524888)) (node (node (lf 1220629) (lf 8456732736) (lf 1220629) (lf 1220629)) (lf 69823350956079) (lf 3326247) (lf 900803495874592792)) (node (node (lf 88255274414891845003001860) (lf 6493992579054663139336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15906480331) (lf 3187075) (lf 837756400565698590)) (node (node (lf 26941189349415) (lf 1062930883705405460) (lf 26941189349415) (lf 26941189349415)) (lf 106994141370981130044981282) (lf 107213927350316) (lf 783720901618548780))) (node (node (node (lf 4899282953) (lf 837769594705231926) (lf 4899282953) (lf 4899282953)) (node (lf 12282388647) (lf 1071961172301643838) (lf 12282388647) (lf 12282388647)) (lf 68727329300565) (lf 774702706307989528)) (node (node (lf 10671546515) (lf 950356287928270862) (lf 10671546515) (lf 10671546515)) (lf 860289795624386718) (lf 3375425) (lf 83571340443672)) (node (node (lf 26940786663461) (lf 8707628889501600137224) (lf 26940786663461) (lf 26940786663461)) (lf 1695945) (lf 10939293760) (lf 86869741010974)) (node (node (lf 131403519221927) (lf 792723701350400036) (lf 131403519221927) (lf 131403519221927)) (lf 7047258181) (lf 116559171977268) (lf 918828887084367916)))) (node (node (node (node (lf 1204357) (lf 94566322405420) (lf 1204357) (lf 1204357)) (node (lf 62125695688749) (lf 8707655927592038826022) (lf 62125695688749) (lf 62125695688749)) (lf 13282128667113555558440) (lf 113262784528448)) (node (node (lf 1679493) (lf 954865381221597242) (lf 1679493) (lf 1679493)) (lf 138001528610987) (lf 14093884496544902398014) (lf 83570400329752)) (node (node (lf 1269909) (lf 950362887279837232) (lf 1269909) (lf 1269909)) (lf 8412670172895966150788) (lf 3539279) (lf 6862972508620426952734)) (node (node (lf 6862972516324592599178) (lf 6493992582353198022670) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 103367511432038938879508502) (lf 107212585271320) (lf 100063074762792))) (node (node (node (lf 4630814725) (lf 95665028333614) (lf 4630814725) (lf 4630814725)) (node (lf 91882494649641645491191848) (lf 8707664940288851722288) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 68727060930605) (lf 13087260784)) (node (node (lf 927837190347636870) (lf 112157702848576) (lf 927837190347636870) (lf 927837190347636870)) (lf 68723570810925) (lf 3424537) (lf 837753101896597528)) (node (node (lf 532511) (lf 129756532932712) (lf 532511) (lf 532511)) (lf 5302231115) (lf 3342697) (lf 819741997895434270)) (node (node (lf 11879686315) (lf 7010501419716539875348) (lf 11879686315) (lf 11879686315)) (lf 2056347) (lf 107212987924510) (lf 8322416680))) (node (node (node (lf 13355786375) (lf 8322023476) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 846774594265645106) (lf 64324987412517) (lf 64324987412517)) (lf 131407344681134) (lf 774702701744554008)) (node (node (lf 14295408787) (lf 954875279510765644) (lf 14295408787) (lf 14295408787)) (lf 69823216705591) (lf 3326251) (lf 7822338305145354944536)) (node (node (lf 1026915284114751620) (lf 8707601867903835865096) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15906480325) (lf 3416479) (lf 954849988058808350)) (node (node (lf 25841409253391) (lf 7010510435711887654948) (lf 25841409253391) (lf 25841409253391)) (lf 1876163) (lf 107213927448620) (lf 94566456131628))) (node (node (node (lf 83572078723204) (lf 954863182198341686) (lf 83572078723204) (lf 83572078723204)) (lf 12282290327) (lf 2056315) (lf 6715398552731947221016)) (node (node (lf 12282159239) (lf 950352990869733412) (lf 12282159239) (lf 12282159239)) (lf 105015575691422) (lf 3522881) (lf 954849988058611742)) (node (node (lf 57727649128487) (lf 7231916385199915925512) (lf 57727649128487) (lf 57727649128487)) (lf 1745107) (lf 878296495538143256) (lf 819749693805658152)) (node (node (lf 105015105904807) (lf 801730901410463780) (lf 105015105904807) (lf 105015105904807)) (lf 7852564517) (lf 10939777076) (lf 94566322012204)))) (node (node (node (node (lf 1204359) (lf 95665028235310) (lf 1204359) (lf 1204359)) (node (lf 4362477615) (lf 8707709970787567370278) (lf 4362477615) (lf 4362477615)) (lf 16040960235) (lf 10939760704)) (node (node (lf 3154370575) (lf 927843785336537146) (lf 3154370575) (lf 3154370575)) (lf 9224227824150619963546) (lf 3227907) (lf 819738699360550936)) (node (node (lf 12617728148) (lf 1071972721602969648) (lf 12617728148) (lf 12617728148)) (lf 13490512007) (lf 3473749) (lf 783713205037154334)) (node (node (lf 8633913991695749628042) (lf 6936768483318561112078) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14094483606) (lf 89620801290270) (lf 109955995140136))) (node (node (node (lf 13221568645) (lf 954858786836348974) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 8707709976285125509168) (lf 1466419) (lf 1466419)) (lf 110016824868412175078228012) (lf 6420178589958019465240)) (node (node (lf 401423) (lf 113257214492736) (lf 401423) (lf 401423)) (lf 35738356244535) (lf 3195173) (lf 927825091357048856)) (node (node (lf 352291) (lf 6493893499862860808200) (lf 352291) (lf 352291)) (lf 1679437) (lf 3408241) (lf 7822239229252087496734)) (node (node (lf 11879686309) (lf 8707655917696434176020) (lf 11879686309) (lf 11879686309)) (lf 8389369933) (lf 10939269160) (lf 6715398563727063498796))) (node (node (node (lf 11208417415) (lf 112158508154932) (lf 11208417415) (lf 11208417415)) (node (lf 64325524299797) (lf 8707718990081450033212) (lf 64325524299797) (lf 64325524299797)) (lf 62129856913457) (lf 6420241640352802766872)) (node (node (lf 954846693886673028) (lf 113258154393678) (lf 954846693886673028) (lf 954846693886673028)) (lf 34638307647519) (lf 3162419) (lf 927825093638864920)) (node (node (lf 88859811120685952419553314) (lf 6936723444023752441864) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 12322920488879339945998) (lf 3539325) (lf 900806795349000222)) (node (node (lf 91277957943850287122169894) (lf 6936741473815424745508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1990891) (lf 95665833492515) (lf 7527091331768779194412))) (node (node (node (lf 109961364447364) (lf 900819989354315830) (lf 109961364447364) (lf 109961364447364)) (lf 1499289) (lf 8523833451) (lf 7527055291976643887128)) (node (node (lf 10268893333) (lf 1062965521542905892) (lf 10268893333) (lf 10268893333)) (lf 565315) (lf 3293509) (lf 774706000816341022)) (node (node (lf 57727112224777) (lf 801715507442368520) (lf 57727112224777) (lf 57727112224777)) (lf 64327135043605) (lf 89620398735384) (lf 94566456066088)) (node (node (lf 105015105872015) (lf 8707709969688055742500) (lf 105015105872015) (lf 105015105872015)) (lf 15369543845) (lf 918834390481076278) (lf 900814491796176940)))) (node (node (node (node (lf 1335435) (lf 819750798014988334) (lf 1335435) (lf 1335435)) (node (lf 3288703017) (lf 7010555475006696325162) (lf 3288703017) (lf 3288703017)) (lf 16846282987) (lf 954875282128011340)) (node (node (lf 113810124955787) (lf 102263038115898) (lf 113810124955787) (lf 113810124955787)) (lf 35738222026797) (lf 3350935) (lf 819738702581776408)) (node (node (lf 105014032031887) (lf 116011094048828) (lf 105014032031887) (lf 105014032031887)) (lf 57729259970569) (lf 3490139) (lf 900806791724957726)) (node (node (lf 59926672416811) (lf 8707709957593427836942) (lf 59926672416811) (lf 59926672416811)) (lf 761931) (lf 837759151492251678) (lf 8322023464))) (node (node (node (lf 11074183301) (lf 100063880069172) (lf 11074183301) (lf 11074183301)) (node (lf 837769598262853778) (lf 8707718983484380266544) (lf 837769598262853778) (lf 837769598262853778)) (lf 130307430383788) (lf 711652308303462424)) (node (node (lf 10134659219) (lf 116556554731584) (lf 10134659219) (lf 10134659219)) (lf 35738356211759) (lf 3162407) (lf 83571339952152)) (node (node (lf 1400995) (lf 639585921662042120) (lf 1400995) (lf 1400995)) (lf 1495254455082893380) (lf 3506545) (lf 837756396404949022)) (node (node (lf 15906218149) (lf 7010609506107596963860) (lf 15906218149) (lf 15906218149)) (lf 876645) (lf 900827139401121836) (lf 7600842279266732589100))) (node (node (node (lf 4899020807) (lf 8456732724) (lf 4899020807) (lf 4899020807)) (node (lf 11437512784544503578662) (lf 1071960072790016060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1657386792527921200) (lf 7379472332187444281368)) (node (node (lf 10268893331) (lf 950356287525617672) (lf 10268893331) (lf 10268893331)) (lf 105015911309487) (lf 3522871) (lf 954846692208443416)) (node (node (lf 819750800901554310) (lf 747672312719130632) (lf 819750800901554310) (lf 819750800901554310)) (lf 16040714383) (lf 3441023) (lf 927828392979054622)) (node (node (lf 97318524510351) (lf 8707628904894762926116) (lf 97318524510351) (lf 97318524510351)) (lf 1990819) (lf 13086752820) (lf 837764092986343468))) (node (node (node (lf 1400971) (lf 954863184077553718) (lf 1400971) (lf 1400971)) (lf 33539064487979) (lf 138004951548090) (lf 783709906368053272)) (node (node (lf 3959676955) (lf 950357389318963242) (lf 3959676955) (lf 3959676955)) (lf 1613893) (lf 3490121) (lf 7527046288075924013086)) (node (node (lf 32438747504683) (lf 846751503716155400) (lf 32438747504683) (lf 32438747504683)) (lf 102762974726246480931749908) (lf 927848735823216664) (lf 95665028186152)) (node (node (lf 8781505959783715651750) (lf 1062939679261524004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449927719) (lf 102265520652346) (lf 918828889500385324))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927836089560449068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 6936768496512700645414) (lf 1450033) (lf 1450033)) (lf 62129454227529) (lf 112161125400640)) (node (node (lf 1417355) (lf 900822184887844922) (lf 1417355) (lf 1417355)) (lf 138001528627387) (lf 14020088513050138345532) (lf 900803493190074392)) (node (node (lf 10671579283) (lf 1071972721200316458) (lf 10671579283) (lf 10671579283)) (lf 8412670172896167502018) (lf 3359055) (lf 774706005782396958)) (node (node (lf 102816082665643) (lf 8707718961494147710984) (lf 102816082665643) (lf 102816082665643)) (lf 974937) (lf 83571205496856) (lf 8321925160))) (node (node (node (lf 2483101701) (lf 900815587818078254) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446953) (lf 8707709972986590625834) (lf 62126769446953) (lf 62126769446953)) (lf 68727060930661) (lf 116559172321364)) (node (node (lf 113811198828687) (lf 109959619084352) (lf 113811198828687) (lf 113811198828687)) (lf 35738221977645) (lf 3457297) (lf 7527109335172172431384)) (node (node (lf 855771350710796430) (lf 1062965523287736382) (lf 855771350710796430) (lf 855771350710796430)) (lf 13490512009) (lf 3178857) (lf 86869740519454)) (node (node (lf 59926672416805) (lf 1071934784425279502) (lf 59926672416805) (lf 59926672416805)) (lf 2056403) (lf 954870333990141982) (lf 116555749425192))) (node (node (node (lf 9597689991) (lf 113254932676660) (lf 9597689991) (lf 9597689991)) (node (lf 33538661834773) (lf 8781713125362212110384) (lf 33538661834773) (lf 33538661834773)) (lf 69826438094895) (lf 711652311524687896)) (node (node (lf 46732801155093) (lf 109959619510344) (lf 46732801155093) (lf 46732801155093)) (lf 69823350956063) (lf 3424553) (lf 900803496679899160)) (node (node (lf 88255274414894044026257412) (lf 6936714436824497684488) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15906480325) (lf 3219847) (lf 900806791725056030)) (node (node (lf 61026184060971) (lf 6272640672762163413028) (lf 61026184060971) (lf 61026184060971)) (lf 1892581) (lf 94566321848355) (lf 837764092583641132))) (node (node (node (lf 79791760605869319544422404) (lf 900819985864589366) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12282388631) (lf 8781713133058793504830) (lf 12282388631) (lf 12282388631)) (lf 68727329169461) (lf 774702707113295896)) (node (node (lf 12282159251) (lf 950363984509779982) (lf 12282159251) (lf 12282159251)) (lf 105015844192430) (lf 3408193) (lf 774706000279437342)) (node (node (lf 22542605918217) (lf 6567833598545164107784) (lf 22542605918217) (lf 22542605918217)) (lf 1679561) (lf 734173610880778264) (lf 86869875228702)) (node (node (lf 105015240155279) (lf 8707655926492527198244) (lf 105015240155279) (lf 105015240155279)) (lf 7047258149) (lf 10939662388) (lf 927836086473326636)))) (node (node (node (node (lf 1335429) (lf 94566456623148) (lf 1335429) (lf 1335429)) (node (lf 35737416622121) (lf 792724801667334182) (lf 35737416622121) (lf 35737416622121)) (lf 7449976939) (lf 116559171977280)) (node (node (lf 1679533) (lf 102262098100282) (lf 1679533) (lf 1679533)) (lf 7010609527555859234970) (lf 14093884496544365527102) (lf 83571205636120)) (node (node (lf 12684845205) (lf 950363986791481392) (lf 12684845205) (lf 12684845205)) (lf 5302198343) (lf 3375445) (lf 783713200876404766)) (node (node (lf 8633913991695816810658) (lf 8781388847497343172622) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 1728711) (lf 89620399243288) (lf 100063880069160))) (node (node (node (lf 1122437) (lf 95665833639982) (lf 1122437) (lf 1122437)) (node (lf 11879694508) (lf 7010609521500759752752) (lf 11879694508) (lf 11879694508)) (lf 62129722466349) (lf 10939777148)) (node (node (lf 927837191354310794) (lf 112158508154944) (lf 927837191354310794) (lf 927837191354310794)) (lf 12685107373) (lf 3473695) (lf 837753102030815256)) (node (node (lf 532505) (lf 130856044576872) (lf 532505) (lf 532505)) (lf 5167996939) (lf 3178861) (lf 7379517371482252951582)) (node (node (lf 11611234469) (lf 738671710534139924) (lf 11611234469) (lf 11611234469)) (lf 137453047988378) (lf 89620801896478) (lf 8456634408))) (node (node (node (lf 10134610055) (lf 8456241204) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412501) (lf 855781793520402482) (lf 64324987412501) (lf 64324987412501)) (lf 131407076245678) (lf 83567179005976)) (node (node (lf 10268876933) (lf 954875279644983372) (lf 10268876933) (lf 10268876933)) (lf 34638576082975) (lf 3457327) (lf 918817894384107544)) (node (node (lf 1368103) (lf 8781388844198808289288) (lf 1368103) (lf 1368103)) (lf 1695823) (lf 3441021) (lf 86868935311390)) (node (node (lf 61026049810471) (lf 747687705076613156) (lf 61026049810471) (lf 61026049810471)) (lf 1876131) (lf 837765199141748782) (lf 6863008545114027376684))) (node (node (node (lf 900803497552822404) (lf 100063074844726) (lf 900803497552822404) (lf 900803497552822404)) (lf 105015642841255) (lf 8523849851) (lf 6862972505321892069400)) (node (node (lf 1253401) (lf 950356289404665892) (lf 1253401) (lf 1253401)) (lf 4362592317) (lf 3547567) (lf 86869740421150)) (node (node (lf 57727112241161) (lf 792708308187611144) (lf 57727112241161) (lf 57727112241161)) (lf 1728707) (lf 878297595049787416) (lf 94562295316520)) (node (node (lf 96218744414351) (lf 7010609514903689986084) (lf 96218744414351) (lf 96218744414351)) (lf 6778560549) (lf 837769597188259894) (lf 94566456229932)))) (node (node (node (node (lf 1335431) (lf 95665967759406) (lf 1335431) (lf 1335431)) (node (lf 62126769446959) (lf 855775195645329446) (lf 62126769446959) (lf 62126769446959)) (lf 16846266603) (lf 13087244352)) (node (node (lf 5301854223) (lf 954865383100809274) (lf 5301854223) (lf 5301854223)) (lf 9224218816401005428890) (lf 3252619) (lf 7379517368183718068248)) (node (node (lf 1302559) (lf 116010288840752) (lf 1302559) (lf 1302559)) (lf 13893165191) (lf 3490133) (lf 819741997224329246)) (node (node (lf 1417261) (lf 8707655914397899292686) (lf 1417261) (lf 1417261)) (lf 5973385289) (lf 107212987334686) (lf 112155286831144))) (node (node (node (lf 1220741) (lf 95665968349230) (lf 1220741) (lf 1220741)) (node (lf 32439284441139) (lf 8781496952580097933360) (lf 32439284441139) (lf 32439284441139)) (lf 130307833233612) (lf 711652307498156056)) (node (node (lf 401417) (lf 113258019799104) (lf 401417) (lf 401417)) (lf 35738356244527) (lf 3227941) (lf 954846689523925016)) (node (node (lf 417827) (lf 6567680476157833232392) (lf 417827) (lf 417827)) (lf 59928551710789) (lf 3441009) (lf 819742001116659742)) (node (node (lf 12685025453) (lf 6936777493816350752788) (lf 12685025453) (lf 12685025453)) (lf 778319) (lf 116559171977256) (lf 783720897457799212))) (node (node (node (lf 13356032135) (lf 113258019799092) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 8781505966376422457404) (lf 64324987297813) (lf 64324987297813)) (lf 62129722695729) (lf 774702702281457688)) (node (node (lf 1237015) (lf 116556689178708) (lf 1237015) (lf 1237015)) (lf 69823216672815) (lf 3227955) (lf 927825094444171288)) (node (node (lf 88859811084653856798556166) (lf 7010510420318724866056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12322920488879339913230) (lf 3359103) (lf 7822338308443889827870)) (node (node (lf 91277957943850287122137102) (lf 7010528450110397169700) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1925315) (lf 95665833664558) (lf 7600878308063751618604))) (node (node (node (lf 2885804043) (lf 918834387058524214) (lf 2885804043) (lf 2885804043)) (lf 1491096) (lf 8523833403) (lf 7600842268271616311320)) (node (node (lf 10268893321) (lf 950352991003951142) (lf 10268893321) (lf 10268893321)) (lf 1614019) (lf 3342661) (lf 6715389548831227346974)) (node (node (lf 57727649128457) (lf 8707664918298619166728) (lf 57727649128457) (lf 57727649128457)) (lf 102762974726248130400632900) (lf 107212584779800) (lf 819750793317302312)) (node (node (lf 131403384938639) (lf 846766897684250660) (lf 131403384938639) (lf 131403384938639)) (lf 129757741613220) (lf 100066497790006) (lf 900814491930394668)))) (node (node (node (node (lf 1597579) (lf 837765192497971246) (lf 1597579) (lf 1597579)) (node (lf 4362477613) (lf 7231916403891613597738) (lf 4362477613) (lf 4362477613)) (lf 16040943819) (lf 954875284275494988)) (node (node (lf 113811198697611) (lf 918844280247222336) (lf 113811198697611) (lf 113811198697611)) (lf 68723839311931) (lf 3514795) (lf 819738703387082776)) (node (node (lf 87421510402190) (lf 1062965523153518652) (lf 87421510402190) (lf 87421510402190)) (lf 12101460469257547055112) (lf 3318163) (lf 918821190502875166)) (node (node (lf 33538124898341) (lf 8781496933888400261134) (lf 33538124898341) (lf 33538124898341)) (lf 1007709) (lf 89620801388574) (lf 8456241192))) (node (node (node (lf 13221666949) (lf 102258876825652) (lf 13221666949) (lf 13221666949)) (node (lf 1089971177395601554) (lf 8781505959779352690736) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1957999) (lf 7379409281792660979736)) (node (node (lf 12013707411) (lf 116556688949312) (lf 12013707411) (lf 12013707411)) (lf 35738356211743) (lf 3211559) (lf 7527172385566955733016)) (node (node (lf 1466531) (lf 6493920521460625080328) (lf 1466531) (lf 1466531)) (lf 1495254456089550922) (lf 3277173) (lf 7822257243650597011486)) (node (node (lf 15906349229) (lf 8707709960891962720276) (lf 15906349229) (lf 15906349229)) (lf 942181) (lf 954857689941966892) (lf 7822203208151649861676))) (node (node (node (lf 4899020805) (lf 837769590544482358) (lf 4899020805) (lf 4899020805)) (node (lf 11437512784544503578646) (lf 8781713131959281877052) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7852679219) (lf 7527046284777389129752)) (node (node (lf 10671562903) (lf 950362884595482632) (lf 10671562903) (lf 10671562903)) (lf 105015911309471) (lf 3391803) (lf 954846692342661144)) (node (node (lf 1035927981531652258) (lf 6494019600652427411464) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1071970524325265550) (lf 3473791) (lf 927828393113272350)) (node (node (lf 131403519221931) (lf 765702104391434276) (lf 131403519221931) (lf 131403519221931)) (lf 1597603) (lf 109962102112308) (lf 7527109346167288709164))) (node (node (node (lf 1663115) (lf 954863185017077814) (lf 1663115) (lf 1663115)) (lf 94902964506261946789871642) (lf 68727329366077) (lf 783709906502271000)) (node (node (lf 1302683) (lf 950362886877184042) (lf 1302683) (lf 1302683)) (lf 46734412161093) (lf 3375437) (lf 7600833264370896437278)) (node (node (lf 32438613270539) (lf 8707709954294892953608) (lf 32438613270539) (lf 32438613270539)) (lf 14295908548) (lf 83570400190488) (lf 95665833492520)) (node (node (lf 8781442908838841073806) (lf 1071946878650482724) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 16040911047) (lf 107214866481210) (lf 918828890305691692))))) (node (node (node (node (node (lf 1106053) (lf 927836089694666796) (lf 1106053) (lf 1106053)) (node (lf 35737416622125) (lf 7010555472807673069606) (lf 35737416622125) (lf 35737416622125)) (lf 62129453998121) (lf 112163272884288)) (node (node (lf 1679499) (lf 918836583665762362) (lf 1679499) (lf 1679499)) (lf 138001394393267) (lf 14020088509751603462204) (lf 918817891967991832)) (node (node (lf 10671579275) (lf 116009886187562) (lf 10671579275) (lf 10671579275)) (lf 7822338331541218279556) (lf 3457359) (lf 783713200071098398)) (node (node (lf 129204361732267) (lf 1071931485487693832) (lf 129204361732267) (lf 129204361732267)) (lf 974919) (lf 89620399226904) (lf 100059853537320))) (node (node (node (lf 2483200005) (lf 918829986595995694) (lf 2483200005) (lf 2483200005)) (node (lf 7583703081) (lf 8707718980185845383210) (lf 7583703081) (lf 7583703081)) (lf 62129722662989) (lf 116561319805012)) (node (node (lf 783713206178758790) (lf 927853678659469376) (lf 783713206178758790) (lf 783713206178758790)) (lf 68723839311925) (lf 3490065) (lf 7600896311467144855576)) (node (node (lf 253977) (lf 1071972722542493758) (lf 253977) (lf 253977)) (lf 13490495625) (lf 3211625) (lf 86869874737182)) (node (node (lf 59927477755949) (lf 6567779561946705330196) (lf 59927477755949) (lf 59927477755949)) (lf 1728667) (lf 107212987826206) (lf 116556554731560))) (node (node (node (lf 10134560903) (lf 116553870213172) (lf 10134560903) (lf 10134560903)) (node (lf 64325524299827) (lf 1062946276868194352) (lf 64325524299827) (lf 64325524299827)) (lf 131407344877774) (lf 711652312329994264)) (node (node (lf 10182981059645284720644) (lf 7822347340931912024140) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 34638576148527) (lf 3162411) (lf 900803496814116888)) (node (node (lf 94569074278532) (lf 7010501413119470108680) (lf 94569074278532) (lf 94569074278532)) (lf 1679557) (lf 3375485) (lf 918821190502973470)) (node (node (lf 26941189316623) (lf 6494001601647080685604) (lf 26941189316623) (lf 26941189316623)) (lf 1925349) (lf 94568939749420) (lf 94562295382060))) (node (node (node (lf 110511187370119) (lf 918834384642506806) (lf 110511187370119) (lf 110511187370119)) (lf 12819292327) (lf 13724904574675183108148) (lf 774702707247513624)) (node (node (lf 10671546503) (lf 950352989795991572) (lf 10671546503) (lf 10671546503)) (lf 105015844192414) (lf 3440961) (lf 86864908582942)) (node (node (lf 57727112241189) (lf 6936768480020026228744) (lf 57727112241189) (lf 57727112241189)) (lf 13826097352) (lf 878288798956634136) (lf 86869875327006)) (node (node (lf 131404458762415) (lf 6936777502612443775012) (lf 131404458762415) (lf 131404458762415)) (lf 7315693605) (lf 10939760692) (lf 954857684640202796)))) (node (node (node (node (lf 1597573) (lf 94566456721452) (lf 1597573) (lf 1597573)) (node (lf 3288719401) (lf 7010609516003201613862) (lf 3288719401) (lf 3288719401)) (lf 7315742763) (lf 10939662400)) (node (node (lf 112161729888388) (lf 102262903406650) (lf 112161729888388) (lf 112161729888388)) (lf 9224227824150620029098) (lf 14093884494345342271550) (lf 83571339853848)) (node (node (lf 1548443) (lf 116010288742448) (lf 1548443) (lf 1548443)) (lf 13893181639) (lf 3391829) (lf 783713204097630238)) (node (node (lf 8633859947400709554314) (lf 6494019603950962294798) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1728663) (lf 107212585287704) (lf 102258876825640))) (node (node (node (lf 10000343173) (lf 95665967857710) (lf 10000343173) (lf 10000343173)) (node (lf 1450158) (lf 7231970450385677025328) (lf 1450158) (lf 1450158)) (lf 68726792233005) (lf 711652306692849688)) (node (node (lf 927837191354310790) (lf 112158642372672) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685099180) (lf 3522847) (lf 900803493190172696)) (node (node (lf 303139) (lf 1071986467847127148) (lf 303139) (lf 303139)) (lf 13893197963) (lf 3285391) (lf 7527091324072197799966)) (node (node (lf 12684992683) (lf 6936768486617095995412) (lf 12684992683) (lf 12684992683)) (lf 6241820749) (lf 107212987940894) (lf 8456732712))) (node (node (node (lf 11208351879) (lf 109959484866612) (lf 11208351879) (lf 11208351879)) (node (lf 33538661720085) (lf 7231979464182001549372) (lf 33538661720085) (lf 33538661720085)) (lf 62129856946281) (lf 918817891967893528)) (node (node (lf 14295441557) (lf 112158508449868) (lf 14295441557) (lf 14295441557)) (lf 69823216705583) (lf 3522863) (lf 918817895189413912)) (node (node (lf 30239724216359) (lf 6272640657369000624136) (lf 30239724216359) (lf 30239724216359)) (lf 12322920488879339946054) (lf 3473789) (lf 86869740617758)) (node (node (lf 61026049810447) (lf 8781397866791225835556) (lf 61026049810447) (lf 61026049810447)) (lf 1925351) (lf 95668450885678) (lf 819749694476828716))) (node (node (node (lf 109960357789828) (lf 100063880151094) (lf 109960357789828) (lf 109960357789828)) (lf 105015642841239) (lf 8389615675) (lf 783709902341521432)) (node (node (lf 1677893641) (lf 950362886474530852) (lf 1677893641) (lf 1677893641)) (lf 4362592305) (lf 3195205) (lf 86869874638878)) (node (node (lf 26940786647049) (lf 8707655911099364409352) (lf 26940786647049) (lf 26940786647049)) (lf 1990867) (lf 819744752580083736) (lf 94565516541992)) (node (node (lf 131403384971431) (lf 7231970443788607258660) (lf 131403384971431) (lf 131403384971431)) (lf 15906676933) (lf 100066497396790) (lf 7600959372857044434988)))) (node (node (node (node (lf 1597575) (lf 819750793988456494) (lf 1597575) (lf 1597575)) (node (lf 7583703087) (lf 1071947978162110502) (lf 7583703087) (lf 7583703087)) (lf 15906726091) (lf 10939777088)) (node (node (lf 5301985295) (lf 102262903799866) (lf 5301985295) (lf 5301985295)) (lf 1548349) (lf 3285391) (lf 7527091320773662916632)) (node (node (lf 4228112399) (lf 950363986925699122) (lf 4228112399) (lf 4228112399)) (lf 15503777927) (lf 3424599) (lf 837756396002246686)) (node (node (lf 26941055131685) (lf 792711607527800846) (lf 26941055131685) (lf 26941055131685)) (lf 5973385241) (lf 819744752982736926) (lf 116553870213160))) (node (node (node (lf 1351813) (lf 100059853537332) (lf 1351813) (lf 1351813)) (node (lf 63225610018867) (lf 846773494754017328) (lf 63225610018867) (lf 63225610018867)) (lf 130307833233580) (lf 6715326495137909162008)) (node (node (lf 149536802717704) (lf 113258154016832) (lf 149536802717704) (lf 149536802717704)) (lf 35738356244511) (lf 3260709) (lf 83570400428056)) (node (node (lf 1351843) (lf 6936615357632695353352) (lf 1351843) (lf 1351843)) (lf 12249124504285601153092) (lf 3457393) (lf 819742001921966110)) (node (node (lf 15906250925) (lf 7010564470111323176980) (lf 15906250925) (lf 15906250925)) (lf 1040479) (lf 10939777064) (lf 7379481350381815316524))) (node (node (node (lf 7305658333200028598407) (lf 116556554731572) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 8707746011679214305340) (lf 1499191) (lf 1499191)) (lf 1657386792662171696) (lf 6715389545532692463640)) (node (node (lf 3691192343) (lf 8456732784) (lf 3691192343) (lf 3691192343)) (lf 69823216672799) (lf 3359031) (lf 927825094578389016)) (node (node (lf 100617059360903) (lf 747672311913824264) (lf 100617059360903) (lf 100617059360903)) (lf 13893197967) (lf 3383707) (lf 918821193724297246)) (node (node (lf 97318524510375) (lf 7231889378995314442276) (lf 97318524510375) (lf 97318524510375)) (lf 1925283) (lf 100066497314868) (lf 819749698503360556))) (node (node (node (lf 1171595) (lf 927841586313281590) (lf 1171595) (lf 1171595)) (lf 1531963) (lf 16846315707) (lf 7822203197156533583896)) (node (node (lf 10268876937) (lf 950362886608748582) (lf 10268876937) (lf 10268876937)) (lf 1630403) (lf 3424585) (lf 774706001621647390)) (node (node (lf 10920940892388331929636) (lf 7010609499510527197192) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 102762089264516544363790356) (lf 900809545872900120) (lf 95661806960680)) (node (node (lf 131404458745999) (lf 855774096133701668) (lf 131404458745999) (lf 131404458745999)) (lf 7449944167) (lf 107214598438966) (lf 7600977387255553949740)))) (node (node (node (node (lf 1335443) (lf 837765195719196718) (lf 1335443) (lf 1335443)) (node (lf 62126769446957) (lf 8707655929791062081578) (lf 62126769446957) (lf 62126769446957)) (lf 16040943787) (lf 112161125810252)) (node (node (lf 96217938911367) (lf 927851479636181056) (lf 96217938911367) (lf 96217938911367)) (lf 33539064504365) (lf 3293449) (lf 819738703521300504)) (node (node (lf 104464276209814) (lf 1071972722408276028) (lf 104464276209814) (lf 104464276209814)) (lf 12101532535098123534344) (lf 3514795) (lf 927828389891833886)) (node (node (lf 59926403964965) (lf 8781505941087655018510) (lf 59926403964965) (lf 59926403964965)) (lf 1007691) (lf 107212987432990) (lf 109959484866600))) (node (node (node (lf 13221798021) (lf 102262903357492) (lf 13221798021) (lf 13221798021)) (node (lf 1089973376418857106) (lf 8707746005082144538672) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 69826572574799) (lf 7526983234382605828120)) (node (node (lf 12013723795) (lf 8322416704) (lf 12013723795) (lf 12013723795)) (lf 69823350956087) (lf 3227943) (lf 7600959361861928157208)) (node (node (lf 29140078370853) (lf 6125057697579801018376) (lf 29140078370853) (lf 29140078370853)) (lf 1495254456089550916) (lf 3252619) (lf 837756399626174494)) (node (node (lf 8707709976289488486564) (lf 846758101591228436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 876647) (lf 954870334929666092) (lf 783720900679024684))) (node (node (node (lf 2751668233) (lf 837769593765707830) (lf 2751668233) (lf 2751668233)) (node (lf 11437512784544503480342) (lf 8781532989073698357310) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16846315699) (lf 7600833261072361553944)) (node (node (lf 10268893319) (lf 950363984107126792) (lf 10268893319) (lf 10268893319)) (lf 105015911243935) (lf 3522875) (lf 83571206127640)) (node (node (lf 1035923583015338118) (lf 6936741458422261956616) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13893214409) (lf 3506559) (lf 954849989938020382)) (node (node (lf 105015240155303) (lf 6936768495413189017636) (lf 105015240155303) (lf 105015240155303)) (lf 8929278100447367282850) (lf 112161125400628) (lf 837764097012875308))) (node (node (node (lf 11476787339) (lf 100063880544310) (lf 11476787339) (lf 11476787339)) (lf 94905178124558541550665770) (lf 14020088513050675347548) (lf 819738698689445912)) (node (node (lf 1269907) (lf 950367284923760682) (lf 1269907) (lf 1269907)) (lf 97926681079912863791333380) (lf 3391821) (lf 7822194193255813709854)) (node (node (lf 90068884532267570048622626) (lf 8781496930589865377800) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 117112082825364) (lf 89620399128600) (lf 95665967710248)) (node (node (lf 8781505959783715651726) (lf 6494019617145101828134) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16040911015) (lf 102265521160250) (lf 918828890439909420))))))
set_option maxRecDepth 524288 in
private def p16607 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29cc07c8113008a0abc16f80aa960b196413987cf0fda0e2e06c877308d20e2c2ad44df8502137c2a94aeb88522bac19b4b03861a1462092c1251603026404f80228867142408943c3878610ca297c4690a5d2bfe048835495fb03745394afb873e0cf257cc0df12b12bde55b850508da10fc244838706a9146e061851a81e3035c078445f88be29a257acad908fd2bce27f833e95e302845394aef80ee023a576c0e914e52bae1cf847e95d30ec4062846506f12b9e022806c95cb141c2564073809a01ca571c349011d2b5e220848c94ef0e7c244494980f2023a3edc02f00d91096212847e8a9700cc183454585c20b7c3f687cf15a61f6a072c0eb01c9150628085128a7f0d543b7848c889b113429d453981c6008a297c46d077114ae21484568a3f110c1aa451d87ca299a28dcad706f11466195834e8a2f0e7c24244ed88820b54247448b805e00cc1bf428f80960e4a072c0e5004505fe28284fc826704cc0bf41cb82760a3a0a0c3ed028104c609881ca85ff05a44a44239842629da09ac13504710556098815482a704c40a94181826606020c1c13303050bce17982fe86030bcc1804145825e05121a8c3b506a10de61b4837886eb0da41ba437b86d20dea1dcc3b7091504661dc8118891b0edc2464489876e1222248c3b709210d561da8354869f0ed41a74353876a0d4a0a1c12f0285137e27684de8747147c1d144a78a3e129a27dc51f09f5001629f800489df151427744b38a8a12ca280c5390a01129629c84a4871715041c544c58a821312249c54b092513fe2a584fe89c3138429544f589c213d224fc51d093d12a629784a88747146c1d144938a320e8a1c5c51707150016249800495c303f4560c0dd023d123e1db848e839f04cc0e744bf827212fa182c2f5060903061b880c082c304e40b0418b8276062a0afc13902bd057609c815c82b704e40ad437f86d60dfa198c2f906610c1e17a830686130bd418441938276064a0c6c13b0319064609d8190831f04ec0c7423f827a08fa120c13d048108f609e823c94d304f45344a8182762a0253ec13b14f925660118aad01b603e232cc7e90cb2192c118805f044e049c37b89590c961fa4113865900be08c43f583650fc610e4214891112de2b0429a49598fc201c44ac4adf8026034a56ec10905be048229ac02d00d513de29a84f695b71544281c51f0a052b6628a855095af11943e34ad595460bc226ac53f09a92b4e23a83b7059611a42454ad186e20e4a1bbc36906ed2566203896c929b14c422c431f861a0c7a29ac5410a691266002851d0931145628f85148aaf261c4a6816712b114162ab8504957304ec55c4acf956e14c229bc5390a6d133e27684ce959b053c12f4acb8aba133629c84cc959315242724ac78542120a26ec54b09b92b161b482fd06e91dce2368ab08ee300b404744d78aae135a275c4ed09d51dbe2ae85078a72141a3b6c07900451dae04c8022895f13b4257476984ba13662a084d88957150425546e58132027c06580228c971db4372876d0c961dcc3b6877108da1dbc06e827300fa1da43b582b1054e2ad42aac5550452155c5614aa395461552561c4e305e10e061b5838086fb0dac1be4ac181ce01ce189839280e301c40038072957f11bc14e8482957b08d452446e582561b9226dc4ed09b52aee1538aa0957310640c74ab78aae155255ac3b708d20afc2454ab3819e044a558c3b708d20b5c245464b825a192a557c469057e2a9a556c0cd0192008a2a4c54b0a91144628884830a821532555c5410a212aa616e80e914dd2a9e1db846d1542122c552c5490a961562551c55709c52a862368482952f0374537414180560502200c1390726100454b4431886212c254fc19504612a0620c807b1501020604083ac839f10440e7807503012a760538a9b809a0e4a54cc0bd047704f411d41cb80ea072c0c04a9780aa057a54ac07b011d2a4e09e845f047913ce28e84f2952312ec258434386860eb2547c1e5045d1036227840c95130c4c0114a8585e60dcc1804a81836206422a1c401072514f603b80a68a5b132424a80ae8a4310841d644d3832a2a12185c2f506960c2a218c54309a5103620683f708620f0e1e1852d0a861482291c3f1029304dc0a444f180a20e4a24bc2f50615119e27884970a7a119a0a3c137006e06e40a344bf809e057a25dc54309750fce09b83f2893706b454043f3832a2a2201fc137007e0fcc0a44495892a12fa0bfc17f081e132c1e1849b0a4505fe207817e951b10d420a841707592a2e0d98a80951300dc0a34a8782060a420a5c13702952a1609b803702952a0e0f2822c898f150c2634a81806e29fe09b81468a1f04dc01f850e896b14fc25a4a7d8846020c0c8443b837a10e621c83c7087502be099804303960552056c0ad002202ba53dc13d01fe040c11f44f98a7213e253cc229042619e253bc21704121fa253ac36b072525260b58163129129ce07e811c8837106c2234a71852a11e623c847707bd143e1f9814a883b0704049850e8837107420d83ac8a1f18cc04b86408a1303fc0808022893b152c287432f865e0d72226c49d0a11112e22683cf08950a3e0c5818f0206108421183ac851b0a3c1d5828c94df042408f4a6d856629ae11a825c80fb03f408f407980f201f41d64a69817a08f2533c12f0281) (ReplayFast.packedGroup 6 0xaba226c459089a0d525c7c21f168d2bee2178afb15bd2e3629b854e966f0b5c59b4b8b855a044a5c4c1ad15292b2656482f095bf0ecc1548ade8ceb024c04a867484cb09941c94a8985ee2a223e5c2a705521f2a072c08501c92e1e216833c970b0bec1be4b75818a14425b5c46d08de2242249c32b0925146e1d98b6a8983126426044df89be146a0b0c54302c1255e1e28b7485f30f641ea82f912ad24fe1e882f707aa0be449f4b8380ee2e0602280a696ff10640c94b7d878e0f2423d415d817a08fa029c15b02ba014c2a14b7b82160eb219fc08303250cee19d839b067d25b64b6854e96f30c4c1944b778ce20d8c33a4b75879e10d21a8c09506a12dce022806a96e306ac54a426f84de0e4a1f8c3c907a610d20a5c3f102952dbe21782ab09012db6051802296d711bc1518ade96d310bc19e4aab81fa01f4090807715552cae024806e90c70af415b8862942f2cac50b874296cf0bc4564848096cb110c585844d08ad2d8e2218b0b089a14aa585c44316152d86111821d0c952d7e2988533156e13fc1dc8afb873a2bea50fc0cb01a2008a3e4c299053a0a6c3e4453b8a0614ea26dc4db022524be4f289fd143d24ae488892b08a624ba5aec74f024e1ae23f1c103055a1f8a5adc1270b3d2d660c883c702952d5e17b836d07252c1600c837116092d56216845696a7036c060415982b205825a8c31300ad285e15b8a16969f01145a6c02d00dd2d2e4a880cf064e03e2140c55909ba0a02249c369075e124a5a4c43f0b33123c3b78b0a8b2f165c2cc8022965316a42d58022962b04ac3af4b07819e0e02537c2df14dd2bd6095864695d303a4170807c8c6304ac3184377875e0dda555c0e70176008a50bc2b305721ce2504c3b3160d056609c8158902f0afc59442d985b2205a276c46909d9038e071811c93fb065c55549cf88da2ad24e6c03114fd05061cb8ae8825f04bc0a04987887e2c54246496d8a6e116a084c1090239155e14e8b068a231194288837887430e842ab816d02e6273a4abc47b075924fe224835c89ef099c17f43a1930e285c0b289fc85ff24fc1d082ff139a05bc4ab428985120eb21d0c93f12da278c0b28a0881c30db417b80e107250c7e18f84f708b509fe1d88af506f109f613f83a104f9121e1108b46890312041ce8486968f10ac22b4b4582561c9a5a1c09501261eea185c03907de0c2a5a0c0970eb51f9603d87e4967f04f409d8294886310c409a4b3d80f6062a59dc49f097105661e8815900452ce6024804503f92c965928750966f0b4442e4b3580920582599c43f10612cc6027815a965f0b644484b2d812a20a240bc2c505ae205a0afc04902bd2cae16282bf05721ca2594c2d705961cea593c04116412c96164889087ff0ffc0af4b23882206021fbc45307ee10220e8c04303a22c861fd8154963f01dc0544b1d8a0a2adc1a8838707712b9602280a884b70ffc25f425984b60e2412c4a2d80fe07b40c749c7804a299a30ec4450919186e30e861b004510361ca8ae487c30f84206454d88ea15324a8c0cf06fd24fe4a8817102d605d449f4951938e05cc0b38950938f271c4a14a1b82ce05ac4ef49e1943627840ce8a2c96372c6c58e89f9034e27b258ec1a3034a294a58dc9e1147606a451649c782da271a58cc0a10136008a58ac39f069d147e195843f067a147c244476b961e2c5403e80fd02420344073876a962f00d401c837e88bf0a4c22f828c962b01f458780fd01ce04841bf80770072008a291c0370a452c4e03b80aa962304240904b0f820a038c08f425d848e0972586c0fd02252c2e195835296130614146453981ce14e24dbc243136d2c1e237842909092c1607f833107591f1e3e3811895d703fc0894ae5875e0bf458243a38746154256fc42f09092b1e0cb81a503462892555c19d033e28ca3f6c00715bd1fae004801901a51fa634681270e490dde17e83768fcf2b6455047e583622ae23f1c1850525136e01a80d28733136c2b040f187320184078476988d21da42ad4303860603441bf47e1801201b2241c54909051f3e220848e8f8f2b941aa47b588ea0b3c1dc46f780f6063a32cc2f90759157e232851a8a9b0b3c56b451b88de2b1a286c6590a1a033c28d4545820e026c08e4123887e11b455b8af7091a024415881228a370e04286c6590abe1bdc06e87eb0fce146c3f183af14e6024458380c30f8e1194286837b05fa1f841b187e90fca1fb421487ce8a1b1f9c3f586590a36157c37b87c708ca2b843f183af0a1a144c5558ab70a0214dc2a685450f6a2c243f082fd15d61fa2584c3630fd208e43f284290886115a583c0f9005a2bba3e7c46d15ee151c23f455f8fd61f9c28d87e3075e157c1c183950fc20d8c3e787e48abf1fac3f387c708ca146c3f183af0abe1f941b187e10fd20bf42148b0586ea150419f455f8fd61f9c28d87e3075e0cac2af47cf86561fa404a842906a205fe0bf833c8abf196413987e90f9e1fb42148773067a147e281855e8a370d943f087e7072a1fac1d88b050186146c37b87c708ca0de42868505156e196406e83650fc20d843f2830d0fd22b8453985450122147c3da451b960a1f9c3f583610fca02541d883650fc21fa41ca851b0a1a2bdc3f64b058fce1fac1b287e10cb20d843f2830d076a0e541b48087160a1bdc06e8ae101fa)) (q (ReplayFast.packedGroup 6 0x1c0413983be8b73143442987f30cb61fd428687f10b720d843f785bb09c608a45708105056226d22ddcab715ee273c04a80970fa2216437c45b98a1a196c2dc85bb06ce177c429c12b0df11976195843f0a3213f419e465b8cba2a9c32d465f814a2b7232ec853154e0d9432e850d06c6197c1148665137e199a42dc1e903ce048242ccae90ca521563ea89bf0fb1214e286812d0cc5213e1d8839506f120ee4ff8a0504f6280a41cc37106d60e9c26d4819805e034a3e4c2b315791f1615387c90f8913062608b2087ff078c1ff452980522a1224fc04701ea01aa180c5270a520c0424f80648f170c640364735960e0c1a34dc30d0a7d17de016806c8beb14e41c945e9885e0cea2f3c30d06a91796552848c8a7f111429f45e386562da22f0c0dd14e62d3c07c45b1820a216c08280dd14e6024457082b10bce17a442c85b1109e177c42a843f061a0d54283855d091a123c23a8469107e2aa441d45df81ba29cc555809b155a2d3407c45b186ca0d8c4298855065610fc5a4835308d2141c41d855d1552123423a883e820b04142f585b1160e178a082c27302090a0e07e836d175e0a1417c410581ba29cc57080fd16ae0efc54782df086204140888077155a2a6c1d28ba5052a1f942ee884913d60a0c48845dd92560a0c2ebc45108aa24b2141c90b08fa2452082cae105be037453980fd022603e41418045005a04122d8c0dd14e6024457082b101fa17642f282730bae14bc2ee8561018613ac089829705e2088c2d845dd88d214bc2ac855d093a141c2fa85e1169210fc2ef835506ca0c342ee45f586c20d8c2ef83770bb9073616f8a96826321fc3c5886d0446073442f812d02561a6c39a8a97110220e415882df08da0a9c098881905e2138c2728ab70a92187455d887707660d8443a413188ca04c20e6c5f5039a1a6a2fac27710da17d42fb83bf02561cd21dfc0dd14e62b841728099013e2ab458680f9055e02240378b01064a2b420e6c12d10d904c6583887a80070fec20881cd000502be25d84c7015e0efc0984ad7960207c45874aab81be2bc2390c7210e4a0a7438b472185320a9c3a0471b8e360bf43904aa386de08fa525cb6f15b62da24fec0dd0239113604b844c93eb030c5cb49eb8426204a3e1c7230e7e08d439a44df81f6119426f47bf96c214343ddc21b04421e623dcc10317151ede058896e8f6728e451e844f14751ec606f828e88770d2421d476d81b61db2378c441088a200a329c6f1154e194a378c6f10f661f043d883650f6e1efc1b087c308961eec286822d057e10fc1868229139e28f42ae82e505d6141c57f81088f631ec428646f18a1a04ac37889ad055e2bca3d8c7b10f71274e4e98ac713fa28624e9c9df13e6066c4e9427f872a09fa3e3c30d012a1f1a200c0f7005e2dca029c05304d61002084c0dd021126fe21f846d0a5614c428cc505156e14641c38488937300d45554281846a0a0456944dd88da2b5a13ec5590ab6158426e84d909d609f412c81c305e1137e23782350542137a4dac2a705e126b616e8ae0935303a403e452d95462b4a26ac1e908630d6c22543c18a5a04c21ddc3bb078210c40a244b583ee112a233c37308ce2a1209ac4c9096a135409a440f881e060a4d3c011001201ba129c253149626d412882431371094e4d3825313ea09344f34253848a094c4f549a7934e26a412389ac936b292c4da824b137d292e12a824f0492292a265c011001201aa0c0c4c30996000e0aa8003030129de3b7861c822f2adc282843f14ee045c5d14b65885208545b24bb9808a2c4a5dbc50d0cab04b432a4631825a18c25dac01d001e023a5d9c223044e20aa5d8c013003202aa05fc23b153202fc07c4b81887e29da210c03f06510ef609b83bd02910fb603f818a823303ec06c82c902310c061f684b309de0c040a1410580ee01ac0118b81020a2d4a0c8c42103212ebe07e865894ef141455b8a76975b053c0ea41c78086071c0aa412181fa048212fc46904bd0636210818c8f9f0b0c3e74a7786aa0d4c1c38a76860303141804aa7825a14323d8c7c10f8604b43298aa70f612bce2868af301fa04ac3784af38a1a1efc3e087c315e60d8411687bb089608a421f8a35054e1ec2579c113006a1434047812b025a01dc3788afd0ca52a9e55386f1054e0ecc5d68aa90f662bcc5574bad954e1bc45708bab84e60b92579c46515e52a9e095850c8a2311942888385154d108e211818e95e72c1c3de4a1784e617ba431c863142d0dde1ca837681c70414071433f88460cfa1dbc3af15e50e2e1db838a8aaf0ecc2ab4491870e124243ec47d12e10af615e82c510f90a46148829503e20baa5cfc2ab173d2ea62328b84974f11b42424ba586e20dbc11e481585820b1440a4ba3891e0e1c4c34ba188da12325cfc42b09092e2601b8b888cb30db432c4b6d853e223a04ec09d16d92d561108b5488b7088422d476d871e037c3b64b3f82062cfa5cec39b069d00ee01d8a7e90c70b144314b9b82d22c9a566c13d02760a32169c0d905a62b325ccc3ef06f91136221844c859b0b344174b97876214425c2c2ab17092dd61d88b749537014454d4483890615625cac04500452e4e10a82250ef923161b288c49063025441843bd8796008a09ac135077a05125c2c42b09010cde5c28336957f0ec455f4b91811a) (ReplayFast.packedGroup 6 0x24ba249c3af0ad90ed61da84928a1f0bf419d415f8a86057a197c09b065d12de2988456896b0a34549829289532b3c2954481812e14fa170c0dd01f1086610f82190ef5049607482e102491016214848087db01fc05543eb87ca05cc533426984d20e4a1b9c37312a50eee109822910250dce5088173139109861b88aa284ab2b54297423f8c960414031812b16c209541df8b07046209843e282af12ce03dc586823e84c3073411f425582562d8432582730dea03740e687cd0fb204c408283bf080e09543e983610faa048c2024255885225b42ab423f8e0a1bcc08681c982561bfa0e3c1f107d904d60e4813483070c9c2a5415386b612d20a2c26703e62cc209ac3fb02a5031e1dd81350305010e0e28b22806700cc4758147074e0e941b7837100860a4c14a82610479010e1b78371047e23ec06388f90b3e23f401988eb0a46051448188fd006623ac1b58043007e241c47388ff08fa16aa063c03311d606cc0634145848e241a063c907018e00cc01d88ea818f2404473803311d6143c47f8373018e0e3c07c838d018e0ca446c88ff06360dac07786c0818f00cc47589cd006606cc475404380620dac1b880f701a500ce1b5837107d600cc2d288e68067241c2c88195004e24041f28255028a12c425d80c711fe12a447a890107f2059c01988e10086071c0aa88f9038208ba019c3eb00660114193806e89530db41b883eb006604e40248023010a16421f4c3e502ce0fe420440c78b220654013890107ca09540a284b909e612dc25483eb06e60fa418c807101da031a2d7c3a70225169e18c807087d70fac46c80b511f116860e48b9a87d7236411785a7004a0fac25884bb0b5e16821f5c591032a299c1f589068b5f07040f481e1120a2c9c47a45a782e624022c8c2310b21169607b88188b23241c47c85a7034a240c2c88171120116462d2859106d60c2c47f836b0f0604441b988e68b2309542c845ab86e6215a2d3c8f9120205c432545a5920205c447e81a30c95168605888e08b3f02d446c45918222239a224c02d06da0dc403b8b94878b0f141e384488af70dac1d640a7802e0074053456d872a2b12144c28b0511157e04988308a53174400b801d0846029c09685cb0ad9056e10b815a89bb0ecc2f143e987d214a2211c93f0211020e0418422895f0d84084446783da12fc1e78a2c82b7025c5b1415982b2056a223c3b10abd10de1628b3687ff12243b785e684b701241ff41f583ea096a1e8c3e908cd0f2e51589e5049226ca17cc2c309b90bd61b682f8821312bc084857b07aa0f4422385af0b56169c2cf843f045226fc2d082f507960aa40468590879702342d585a707aa0f2c2c884370856044452e42f58b560bd41bf808d0b4a16441d882a908562e3c2d1cb8d174d12be0958619025615ec30a8611087e025457b8531095d159e21f848e892308a4178410d87620a9c37c41098ace04342d18601021212422d1c6590b8e15ec08485a30bfa04b42c545fd887e08a44df85fd025a15c415f808d0b8215ac2988b8e8bfb04b42bc45a3825a160a2b3c5c7021a15ec2fe85f10c2218542d1846b0c3212b421f855d0a6e12be243850d011a05fc30344ad887e11a42444109803a005c08481cd01550e8e23783b506560e8a248c12d0b1d0d56095856682332a945d3410d821a15ec2488277095a185423780e10be2025408c861106aa1862248c10d092209dc256c6590b3d124608681270ae90d562578561095a141c21f82d109220d52086c6650256043237cc465155d199613b865986da03f417c45c9844a0bc2086c12d0ace00840078017003a03842cb82b304ee2ca414e85c90b4a005c00e800f00422ca41d885a70b2e15ec17a83d506da0f442d7844705ce0be421f8aaf14be29541b9810d1381182e23a843f0919168e08186588af7182c2d1812d0af5196e1cb82a716e9168e30585cb0256168a2efc10305cd172e06e8b568b930bd44a845c781d22d5a2e2c3a507250cf645b8443105d05fe21483b306560cf40bf8352867b10a41d980b30a5614ec19e45b9868e1cd2239c96708e302cc49b4169928a05a44e440d7859611a406b8ad2889b15742838b02880b10fc4a64403825a199a1e1c3ad0682252206bc39901ae29aa1dfc50d0b92172c2e285c7025a04ac08286650e060c64407880b0bbe03742dc8229100a0d9c53983bf061a10fc2e0833301221f0422685310a7e100c202845708e211cc1e145b98b720ae43ef43bf8b96171c574812d0cca07341df45c1956e141421f8ba28b73203c28682c5057e1c0c55487d6820b16e41b2865b020a143409583630dfa08a42e087ff100e1c1408481cd0122194c5b1880e8b830d94286812b06c61bf42e08aa90df11706286812b0dfa08a437c81cd0b821f5c42a87d28df304ac37c86fa8b8311a428682bf0206194c116844b0de21f3c51e856105d613ac08482f1052e170408946fd8e0220343fd880315c226b408481cd02620ac4048865308d21bc42cc465d885211b45d3843f0b8714642a345bb88da0ecc214865c87470e8c50441058b72196c2dd81050a1a0d941b185c30df204ac38246f9845204ac38189bf0df9170e06e8a73055e2c342e0c0cd15dd041628683650fba1ff43ff812b06c61bec3fb80dd1696048c08287f90a8e119455f45bb8cb614342e085c30256))) (q (q (ReplayFast.packedGroup 6 0x1c5a246c12d0d49048e39480e915d226a4158848d011a0d9c18c8229024604b4353cb770d9216ac2ab448d88da123409687fc891b0d94246812d0d4d123621f848d0aba04b428386a30a7619b2394c72905721cf42aa89ce8e7b023439e878387a21d5e09686968e7b04b434c47298e2e273c15f85548e2f04b434846eb8e520d843ab873d0dd62ba438b85570a8e2adc2a6812d0cd11cf64e785590a92282438b47298eae1ca437580e915d20eec34481238572048c5614729939e15642a48a09011a1c5e09686868d1304b434446eb825a19fa119c783073e09cc4318b0701aa0abc14b871702561ca411987330e7a111c232836306c21544396872f0a2a124a119c233021a1baa39ec7310e6617042a384468e531ca4086873c8eb71194214840c8e2f1d6c1b0812b0e2e1c5438e89cf154a155a3adc12b011a1d6a3c1c0d50f060aba401c64107a218fa3fec6a707a21a923c1c39f052e200c1b087fd057204ac3c185570aa613ac2484803852e04ac096864107a202343c147fd825a1ff23d2c68907a21a1a3adc71f07a21c723abc12d0d0118d6095812d0c6903561cf80d504e604c4583875705c22b8457e85b1019a032417281f3013e02640f2810d0f4a0ef417f47578dca043444a859f0ebd1b96095872281ab0e7c39b80fd05ea1d043ab82b901fa1d6c096857f14f22ba409889cf021a11a42ad86d909b229b406a8381162e1b9408e475b852e04b43ad82f08a230ec4288475b81fa11b427184e5156e15244e7848d088e04c436c80e915d2047453a867906b21b4e22286d28eaf04b43544741825a1a2a39bc12b025a19121cfc567073e0444170462196020294310439f8ace1b8c1cf86ed82561d9a1cfc273052e1bb415683bf073b087c0958737057e0bc427184e5156e170427f8ab50eb60e741cf8361170e1d5a376c27310c604ac3a0873704661bb2371c12b0ec5159e09682970dbe1b8c3ff82ad077e087c57a8aa90d3a11a415f860105e219ec2718add156e02942b347ff8dc61b7c355829715ea1ffc2b084eb057212423ffcad30a9a1a74574867a8ffb04ac31c451188da14423fdc32b0c4d1fe608883808fef0ecc28c47ef825a2bd23f0c6bb024e1d42317c12d025618ba277c03709dd09ae13583928bbf03f42ef47d980221f823b8c07b0ee113be0dd807715c511ce04387d882d31fbc0b48a0482df05bc4ef896702e628c2238c47308e213ba3fac047051d1fce03188a28fdf05a43f789de8fe317d454e43ed809e0fb205dc0bb01e6034a0cfca2313da067c529437386e61fc40b3816d12891c462af87108fe327c44bd816514211fbe0b28966847328140b68966841b0834107c20f1765086e5b0823904361dda3efc53914e51f7601b808d14fd13c6054804d09e11ec603787b100e1013602680a88007131c0014471816a11c23eccaad08651f5e0d28a588387012401681c282df05bc4a2817513e105be0b8816f12f505a60b4816f02c6254a37bc31906cd149e059899a86130c64184420d841a1e62277c0b1132505560ee841f03561bda000c5250a4e12ec277815500020bca0e1c49f00de0c941c9418183860fe420484e103011f5601c8b708fa706544e640af82ce02bc258812e829706540a5477b808a01ba109c19508710836106821304521dea106c20d17651f460ca808e8f9f00b45b947cd80c61932049c09316591f1609687c0874703ec1d147c18c7e190c17e863c8f0704b431f476f8cb614623aac3b3174d1cd63a384290e9d148611187ac867f0cfc29043b588ea0ed42ac85908e4f11b41cb471b954a14ba384c2d50a5d10be2178703885610b4456442f917e10bc45543998d620cdc35942d388d213b41cc82d28dff119424946fd8dfa110421f88288dfb22cc222882a8b3308445d64097888a025c2cc46fb9092119445c46f994ee2c2a365c4290d611b0640a872705861c1a332c02500ca2cec163465d85860ae43854659842a1f3c1618ad48b7304ac31a43eb807216e21e8c3b30cb900a601483d0850311d414042c7804a0faa13ec2c704f9189e1d98a4a8603009c180428185960a02312c13b15ad0e5e1cb8b748c3b21e41b188728bcf08a42f3461b8d5a0adc324453b888a14ea2fec35907250b6616c85fd0e251136222844d0c39182e1b58b9915190b6616182d88c030b0c10a8ad509d917f616082bb0e710b6615f82d90e110ff61fe841a8a5b1c6c38e44b7887e170425b42338a5a17220bcc23302f20a322b3c5670da90c8620383208bcf084c38745e392e205b45064459880e11622e8c5450142008a29dc0970bcd145e5aa853b170d0d4e22b85310a6614142a4851706a514ae5af852a8b572a942a645a5971a121a1ffc43f07fd086631386250045081e10382188b3f0b4407d84750b3d146645488cb0a3223322cfc2a10501146609686cb0a3204ac3aa45198b3e14641b188c68b3f2bf41b385e10136028406480cd0c3514661b2812d11921b2c114812b0eaa037409184e30a3201f415882f08a330a9c42844bf83e612fa27ec42d0f410976236846901b20b5c55885590ab6152426c847f04ba121219bc43f08da0ecc214832b0a3213f419b459185a2182a2b6c54b11a6110c41a454b88822cca2a1c967033a257229fc9d30a7e150c0cc81a713b5150e4f281a113a114fe4e98ac70352) (ReplayFast.packedGroup 6 0x18dc2988ab7170212b404a872a87131aec20286bb0d4211d41c443ff824e1d3a170c6a115a61a4a06ac3610d6502fe06a80bf07fe044417086b7118222fc14b88490e4e1fe445c43ff817e03543a68111117e230414b8381109222e437d83b10e4e2a8435b854704e62adc3b9813082b31c9c42440bf817e035414b811108760b841c083ff040a06d4116850d055e2b74537809100ee029408485e908ae230c42686bb117a11940ac43ff82220e04170843b07fe0ab428682210cfe10bc2158365109622ec35c88a3018a018449e43ff82220b8414b82af037209d41ff84f7135119ce29c807c8c9b1edc4ca44578b6e115c29885331702127445a86b3108a050445845b7887e16da313c84b0a07230c31386b8867b07ac0f68120837b0b44167870c82b303144e141479186213445e88af0b6a2292087c6fd067903be21f8845114e1d24434864d116902fe06a8147055a0444087808d037a06d4042808903720e0405f82730d1219cc33f40bf87020b9c20180bf01de2614281896881df02d433f89b101de192205fc0bf01f20d4c5a980df02b20bfa1ffc3ff0f351a26113864a8ce71cd409386488a07115405a898286a71ba43cd87870f1e1e042cf879c828f0354286822102220e0421d814704e6140c118867e828f04441c0850d0442051c28187e1052e0d4c33981270e9e1a1e38c87270e9519fe4d98a4712de03bc35c868308ca1ad20a3c43b0222143407c8231028e19fc217842b095e022c043861315f119fe33f8a4112de05cc4f2467f8dd21e6c3c387970f0213943ce46738d721a0c31d86930d6219361d9825c8c931b2c35c43ff8f02193421b8796871318ec35786b30c9202541c483fe8c931a8431d80fb0c91192e37481270c99192631d86af0d6610fc3e34627911e035c43745e9885e10ac04586130a7116de35988b1108a1c9c45a440388062c94438450388562d721a9c36116ba0a5c2368503052e049c35a86b3076210fc04a83528a071c643a583970c7513961d8825c88b7116c42643a38d721a8431d86b50d621acc1d883a288b7230c45e86bb086f2dac1cb4403886e100a202c6a105a218ea201c8170e550e7e5748698867704ac3248803091a0d8c2a887c50a0617a206ac33b01aa0e7c2d8812d0d1d0e7e19d80d516890cee22d833b01aa0e7c14b840304e62c1c1708ae115fa033406482b105062a3c202822905ca2cc417882ad09ca00ec2a482ff0c962ea43d44405960207cc09b82ff0b6d100e201808d08060ab422d833b01aa0e7c14b87f9080a0d8c09686d10dae1b7435684290bc61a7c11484650c4d178e07e80e915d2047404885e2880b1fe41cf833b01aa0a5c09684050da1189e1598b668bc72d9433e440388b60e7c19d80d5055e178c1b086730c4e100c2328109170a15442a785150a6e05045c7858d0dae110c33e8087011614e45374673873e035419d86730bc519de2c6876b0cf919ce1a3837c8bc70a5c3fc85e3080a0c641b1810509bb189c5d485510a0614540a084dd0dad101631384650ce62b64202467388ca050424986c68c4f04b436e45e3825a1b4222dc5e3073e2c1c139833b01aa189c1b2845b055a02fc43182e702561d0c39c8761046a1194526445b82561c143b0875308562ea42a7853708b619ae20386ee8c4f09cc14b8627055a218c09587590ec208a432dc42908ca2d9a313c12b0e0a1d643b0842b08ca189c206832b0ea60d8c3ae45e381aa1446096812b0c910cee06a839f067609cc583862b0c522354232812b0eca0b845708afd019a03243d68a8f1602088c5218b310bc50cee06a8123825a1b8206ac0d5055a0e7c14b812315520cec2d88741176e087c215812d0cfe273c15f8559096e1524344848d06c21a1a19dcaa904660b845708afd160e073406182b1045a00ec3df8b310a220d3417f8788846708cc5548229025a0d3432b842b0cb61a6425b8637056214c419d8b108cb72aa41b086970eaa151c55b82f90cbe19aa19dc091170108ce5548131069a04b410e866282470354156839f024609cc31a8737025618c42368297025a08cc3208803087e18dc1b285310a6618f42828549061a2e745cf4233825a18c4215836106c608cc31f85510a060cec3fc87c4822f10fc08b8531168d18de21f8486891b10a43aa423395be0d8431f412381aa0ab41cf8297024608cc2468b070a5a18041a6821f0b4914b6296836306c204ac37a87330e5a1cbc21585b588ca10322d2c23f0ca514b609587310dea1ccc21f85a51751123614b839f055a08cc318821f069a04ac0968636869b273c15f8ad4846704c44e782bf021a158427582f104662c1c58a4233843a18c2091c0d5055a0e7c091836306c218d45838233139e156409584ff0de61c7429685e8846704ac38a41238dca04ac37987150e3e087c21582bf096d03561cf82970466035407e82f505c22b8457e85b104e62c1c06180cd01920ac4172809f013207940f983bd0a22008c17f85b481ab0e7c11980fd01aa0abc14b86eb02460d341b0848d01d22ba408e835914ea1c5c2d585570a8e154455b85150a9a04b45bb86ff0ced16ae23685190cb6111c2d586728e2f11b438b84290eaa151c55b82f9025a19b238bc76f0d4912361b08297091a0ae4114825504520ae43ab86c99592155a246c48d08521d542a38ab7139e)) (q (ReplayFast.packedGroup 6 0x2ba41b183a2822f03d401480d50d621ad414b848d0aa21454341846509261abc2868363069d035606a839f06ca048c08a80f500521adc08b8361071103565c88029024603541b2836102b202fc02c82ad0a1a09cc0d788c3117a213445b8221175202542a884a7016d06be1b081af0856045420288b1108a139443441af86c2016445a8221012a2e0425180b682b322fc46088a1117222cc1ca8369061a0e2c139813081ab048c07a8029052e1adc35c86bb0d061ad41d884651542151c55b81170d42164406a411781ea00a435b8123022a0ab41b081170a19048e07a8029017e048c1cf8b91052e00a405f80f502460d84156850d036a088c3a74123824618ea07ac12701ea02fc245824d03f203b40148159035e1d1c3a883370e9201b6023836300d906be05f80ed000e0c9c0d7415981ea03b401480bf04321d3207ac1f9049a0abc0768029017e0a5c1198533000e0d8c0ac8429090e03d428682ad086e2dac22d8845090a16dc2e140f581da0d3c42680f5116d0566460815911710abe1d887f6849b03b405f824d09160d94023806c849b02fc076812303f200a414b812704671a1c3a842238e9a1d443a5874908560ec42d1863683f300a407681f911760ffc05f8219800e0c9c1be41f9805203b40fc88ad117e0ebc1ff8029118602fc0038363116a086428682ad111e189c23a80e915d226a4539882d0562024437c4219865610fc28b41f9817e03b4091802907fd048e1b28006805308cc114822303f208cc10c812300520a5c13988630dda093409586c90e85093609587588467086401482328433093411180bf024616c40fc8029052e0a0c114821885072bf4570833b06cd086607e82f515fa011457082b101ba01a41b1832516960e1413080991602086430f865b0c5909865dc8afc849b088c05f812315fa011457082b10b6203740fc8029052e18a4315889911ae0984290824c84c303741b385e10a8a2ab2126cb4b11aa2b242234223811a0abc0fcc029017e0ab40fc8223049a08cc21c812b04521d9c382842b0e0a08c44e686ef027e2792126c1f9055a048c01480bf06c20e7c119836500b204ac11487670ec21c143ae8753072a10ac335831e846704ac3b2422383f200a45a241f9863a048a0dac1cd15fa02fc1b08bb8824700a42888567005202fc14b800706ca0d8c0da8123025a1ab436886d70452155c2f185530d3e13ac15982f0824700a409141b5817e001c1b1810906ca0c642b38029055a0414091812d0d1e1b4436b84dd02b619dc16f867c835f04441bf40f588ca1fea014c111017e08cc111802906c603d413982e7055e218c0da81af037200b45958b4f0f6207e413088e9122e24344788249077503d605f8029055a0d841b1802d134e023a014c111050608cc05f833106ce0c9c1928319044609cc43182e701ea0e4c494826111d2248448b845d049a00a2141c233017e0cc41b382ad16c208c418c810508720c9c4a8806904460a5c1398283069a0e7421583b912220a144a4433186622e421a0c12b0b250cc61198223055a0cc41cf83d107b602b4116844b04e60bac1a085a50de2267c51e8b430bcd0d061198273052e0d021edc27307390f46119839f06620ab41118297047e09cc1ce8341869a10ac10f82ad02060d0421d83d1050a0eb4118891087a30ab411883b8869b04c410e834c8773087c2158a3a873f0d1c4a8439d858a0afc38a852d02610cc6156823304460a5c1df827305070e743714223846602fc14b8ae115fa0a0c111839f055e023419d85b115c22bf40a980dd06ce01a41928b4b070a2eac07e8ae90132079458083cd07ae0f6c21a833108f60eb41dc892b0852175c1a685f28773153c311439f863a08ca111c23315c22bf405f8283052e0c74157808d04460cee0528baa84472b8457e815301220ac406e836700d20c941118229070a0cec2a5822f12260e4a1c2c0dd15a1088e44b88cf11a21eac23a832b04460bc458e84e2867702443108b8109c6124218ecafd017e07345dc836305f704442f04233817e0a5c119839f0e6e0cec096812b08da016431c82b907a218fc401855706c6151c2a8863d156e13ec1dc8385070e0c7417d87c106fe011c3ed43d186ca01c21cfc233017e0a5c003836506c60c94298812d0b821ff43d2836306ca0c64114834d073e1e0c1e880e915d229d42d545c1864e0d8c345854f06fa1b622a7c10d026203a45748bb914e50e7e1cf86a68a6308cc19dc12d0ffd08ce095833b0a6208cc05f82970e6e011c2fb836506c604b4401433b84660ab4318812b0a6208cc14b87370c6a04b43218ba90a9e14dc31b864106c20cec31f4531825a2bd4119c2ad052e08cc05f800715520ab414b85e90632041410f83630a620bc427185c1025a1b522f4c12d0dbd14c615f812d0d39012e162865c808f011c0258a74800f001c00b85f6800f17dc3ec8007002a01143ef41198232273a1dacaf70a6103ee07d83b4890f22f423684868a6722bc42187270a31122645e8489108d12b642084ad1149121e45e8519090e22c2140c0fb050113de2cf8866895b097443244898a3221ac1d9825d0e95121e21f85c30919115e093874a8737167c309434f88da10ac2db84870a6214cc2828ab70a9212245d3838707360ec41a788b0822f1aec35c863b0d66088408b440588da) (ReplayFast.packedGroup 6 0xa6440f844511250b2e04b838709010b1601982c50332065c47742c59216067447642c196362a044f042b5806a042c1a18948800712ec00140e580f6072a007c00f01c90276007809c8567003c58c42af801e1fc2156c00f08e50a5e00785f4851f003c3ef4287801e1742092c00f02490a1600785388507003c312425f801e26e212ac00f15f109360078a1e847f003c2194237801e2562105c00f155908160078508837b003c23c4151801e29c2099c00f07bd008e0078022825309343704111954a146a06cc0d913e21f5c51840d981b2068c0d48a4081b327ec0d389e281ab06644a040cf801e1db2046c0d5059a1d4200fc00f0ce5006e0468104801b00340df823f0222006c2ce85d90052007c13b8103159a2cfc2358613019e16742b185d9005204ec09b8a1704e62acc06c852f05d6183c30685590ab6070423283b10a921364105825d173e06f4550825f048608dc2d981510266277200fc59d003e17ea067c1270ae5007e09385730736285a00dc01b0bf60a142ec80290bde04a406b80cf0ae5006e00d8029159a2aa416f85ef0c2614bc2ac822d0a92183c046848d0c09006e2ec80290c260a8415585fb020a2b3455482df011a17bc2e786050476183a006c1bf047e04441418205003e003400d8015050e04ac096856504e616a412a8596850f06fc1a0828382520a0c01480cf050a04b42b74283825200a4067825704e904a600f80fd0052136c57e8a8f15c1044601481bf0276007c2f58129050e03f408885ff096a0b7c11741118c2e17e4014813d04ee044417281e515fa0a0a143c5ad0256185a094c1bf050a16b430b812904e61632142cae9045d0a0e096858c847f00a409d813d05620a3411f85eb0c2e17fc08882b70bf226a42d6423f827604f401482b1051a08fc2fd82cb059e0b442f785cf15d2167211fc13b027a00a4158828d05860b1415f82b90b9a166c57485ec837f04ec09b8029014e04261eb83cd01c30d2421a40a7837e14fc0824085810a0412010c0210d1604b44244021804216c439140218256212200ec7e30209005e0148b0c801f008400e800f0b06005c2c5810907aa0f6404685c7175e15e42b8858f08f6197c11d85288043007400783550ae9007600e8109004203f42e382f506c2197c294812d0c3218542f8823b0c0d00860968b5a803b04b43084017895e2ed2007c0a7050a08fc014828307b20384010823d003a003c00b83bd04a50a16007802107ba03ec57e428386da0bdc0798392847f176c0958594814f172c05341c983921c2c41182c5103907260e482c1165d07263a182c30e75048615b82b50e250416286812b077e072408282a70ca904160e48029020a044c07e8630820b0724318823f0242194c1618029020a0c640038283050a04b40148a79045a198c238844102a628d2142c9b912ee01842b54121806a08fc1418285161e03ec090428595d20efc23682b1025a195c55a85550cc50a0e096856883930a0c0e485a485070efc1538282839308fc0828b0703920e541df83b108da00a414286f30e02119424182f8850b2c344fa85b0847f0efc014812d0cce08fc329880d042a08b4095870501fa2bf45608b0d02a61f2c0668aef06c228d42218806850716c43794255854e09520e4c50d039214341df880908da00a42df85bd01fa0414089803513720ac41418afd01ba08fc06480910ba21ef434d8800850714340968660819f033c58642818c2e182421f860e84c3084422c424d8da619e2072c08901c909262a68441042e12a211dc42905aa085c22084690a55064e19f819281eb0b5422080f484671d84111c46f044508c654c8aeb0475088e150839684372e942784219893e0a3c035420b81b20b5c3b4877283f327b41248a48814f029c21141bd88c610920dac227042e1dda0d7c063064103d607a84ec8307082c3bb4159832a086a0a3c1ed07d9045e014811282230a643e440fb814a042458040f595961662077c2d50e35035615c81bc817f0434098406d876601b2047c12b0c7d01b617e839508ca1f9c1ba406990c6100a014c06d160e01b406a8029052e023c034828304e6100c07d8111017e0abc07781230852123424484ad0a8e2adc206877308ca20da077c7190e8a1d2c3ad874c817f223c425886f05021d3a034c08f00da035401480bf052e01a41b1832501ea09cc1a9840301de03ee46188bd109a21c43a88891055e137a077c111080603ec5b58117024610a424680ef0bc9048e44688490b3e04c208bc7490e9a089c4df40fb911e22fc45d88b501f61d3a088c8ad115e210c3a384f7110d03d60848afd070a098458086170c1e184c30485bb0c09023e05f806d01aa060c01482ad0a1a023c1b180f5022e0ab4286842f05f6044409182af04e612b424482fd081a0edc2328559028e1dcc41b4123855e22bc421825d04e6219a08bc50d085e10e445d88a3115a088417e8231147d04463a387190e8a1d2c2da874e81eb10bc45f88ab114222e437d840c811f00a4156850d01aa10bc21c806d017e0d9c03487bb0462273448881111292023c142828700ee2a5c1e58995108a025438c406d81aa03d401480bf0d761adc35c81170732122c0364117852e00a407a86bb01aa1ac435c86b7091a154428a8547156e1ad41b4868308ca124c3578117055a1a84170854d0cde)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc06c85b102561c9206cc20704e62c1c09180ef021a03d40d281490306220c0a782bb0b92138c27384d7098a0964125823502ee05e420388c501b1060e300844105861964178838709c613a42828ab70a6e261c130861c829309cc0068b07024603bc08680f5034a081c07b80290ba620cc41a85d51036118423482bf0b92138c1178ab712ce242c518816f091e014c0b683f30a460f8450540f5840e09cc583800d024603bc08680f700520a9414c808502f203d40a4882082f300a4042820704e62c1c006812301de043407b889b0293040c00d82af045e0224079820b030606a40d6839303460d0207ac02901de0a940428299040e09cc583800d0246043407b8441058603d4430801b055e08bc04480f30416060c0d4814907260f1448940f5888213b40a780f505a6156c2ae809109b2133457e825903a60bac0bc8354840f09cc583812301de0434103878d0f5e1e143d3877d08d20afc27686010ab20a9414c849d0f22006c15787a10186025c1bb87a306c61e7a103c2070b6204ac3734207960e0a9c0d284650f121de430087a8834b00a41178a36821b08945c9821502721dd43bf810d0ef103be0918b0704e603bc0d28211176503be3ce87810f361e5c3c3846d040e03bc3bb420788ca0ec423f8b850852006c3ca41a5801a069407bc02901ee00b41a88112834b08bc1398183006e0fcc0a48085078a00340148037046e095409187dd0352148c0d283928353004c18a8a8906cd069603388db0bba1fca0c1c2ff056a014c59880b111c503660918029042606a411683f301b20c740d28175040e060a0d4c213045a1f4c01481a9014d0e260898b170409049607e8124870b00dc17b403b80761f4c07c4099820e026408e438382da27121bfc3470fa90dee152837482cb0dec500816512c10dee0b98167129d0cd619a8a1502ca260a19ac17306690de64fb89cb02da251a1bac2ab16d90db615382990d550da620f8413014d0d56390873a86a701140114351874e1fd4102434384f620fa16ec229044e1e6a0dcc0850045068e1d383a506de0dc4149829505ba08f2033c1a306d60dc401b80d3026e0e341f98421010a019c10541a387e606e42d740d5866e068c06a894286430f1c269419183220eb20cfc38f071a0dc4190419d833a067a16ac213014d06a616a81030685020e12f80168103020c1448080831b262c0588942831710ac27e408181060634040818a8033006400587d0833b06a40d0819d13f106a64ea81a9144d0d3e0ce898e834b0694053429b85520a6c41f434d86ee15042874139869a1c1c2d881390cd10d360958810834b1f9403d818f03960f1c0d284d311d90d0e0898035055904e60968810818b04e4062418182d606021a0c2eb08bd0cfe00680fd13fa1fac147433b801a097a19bc54312850cd60b3895486631c442af8b408657107433a86328643015c011431f834a23b447981a711dd06960d281a3035224420d2c91d034a242a18ec31f06420c744a14321834a069c4a2431f92de252c0d1897c863b06a44b340c580ee013c0114065818a0192186c16d02d625a217ac2ff01ee09d215ac2ff11b6014a0e3c1c703fd0a1e3a7863b0e76088c3a540fb81f60a3a0e3c26703f905f61da863681a30304011405181a20dac126828f00a20a5a0bdc285023904a645a84651161001e37086b7000e04ac32240078dbe1adc00386a90afe005c12f82df14f219e45548131057e1c242b084eb136a0082003c0fd0afe005c12f8277000e0b94074811d00ee00d401486b70dbe0a740a9817b00460a1c0288129123e0e4a0bdc37117620d6414b4007802e00d435b857f15d204c40038085051e03ec06586d90042043436f4007800e1b3435b8ad30ab213fc2a48afb0dbd001e13b86b70afe16042be8029002e0d9400d825f006a021c36180070536087414781c705ea28644b3817d02f6016c031805d0cf203ec0f981f7017202f441d84c11469065600b80e914e6032c068807714ea0144011409f81fa2b0457e8b0d05ca027c1054105832a0ad2072c19501c9003e007810485f72c2408242f7832a2bba17ac19515050b860ca877085af065455c42d5832a2cf20e3c195038d0b460ca8466859f06543df403b832a00ea166c19507850abe3dc8104832306540c8418d832a0632041c19501050ab60ca8a94853f06545ac425d832a29f20ddc1bb020906e60dc8104835b06b408241b3836604120dbc1b7020906c60d881048113022408241ab835604120c3c1870209062e0ca818a845b0654116418f832a063a0e5c195039506160c281048247008405f8029160e04ac46088bf117211941d882730262048c16b852f04ba040c2ac855d0226127428380c306f60de4427838311420d941b188ab11660cd41a8420d853e0aac44b40bf817e09cc0068afd002e033406480fb041909f604582ac817f1d3405f87650c522bf400b80cd019203ec139820c817f09f405f8afd002e026404f800d041502fe0108b070ebe09cc05f876284fb09cc15781310e1e008413e81030ec600a40868ab30ebd09f6098802108d21cfc3e187b5053209f2157c2af041b16c40068afd0052005c06680c900ee008c117820d15362e944858909048e2452157c9ad15fa00342d88029002e0334064807708620acc0118051045e083415789131216) (ReplayFast.packedGroup 6 0x55451280431336016403883eb009d01660148327009f29640578a56808701140f4835b162500c6014800114ba02c426a899a804f00a40008a5d04b625f40fa806e800300a4000897d00b202d4519400180520394509804300b228cc06d8a25038a10440138031009e10f43bd8319064e296406f8a5707c600040c0833307090396014891d0385010e014805901b6289401380311466013c4cd807501ca284c5958319064e296452b83e307ee149426387d300850396014899b14662894208804f087a05341fd81fd02b20f0206dc027035a1f4c013406f8162266a027c04f00b32a2c013404f805228cc027817512f9013e013849b0052009c01b849f1466013c21e891d14b205ac509804902be071c0b0404f8052009c027897d005206245458a32809f00a40138a8b146601dc09b818314b200a40188b7301b60114037891d02d6284c0a28161161e09ac1878ae4804f00a44f98027009e25f4014891d14b2059c0cc404f805205cc52c40278052009c0538059123a039409a81911426013c04480c4809f051c1ab804f00fe2c3a0c8c029026a039402c819112fa064c5c141918052009c51989f30b422a440c841938052009c09a805900a628cc0c98a53014e24745dc835700fd064e01482b1016a25f40c18b0f170504d601480e5004e029c519805300b210f40e081ed03e206145098a5305de02d44be8183161e04d425d84d101be08aa09ac02914660bbc09a86e9024e0b2401d86a081cb00a402c8027014e28cc02980e503e2046c014804503060b840168b0f04fa2c7c1af8ae681cb00a4053891d01c9046e05a897c80ff01fc08d82890325009e117802913e60704013897d00b207845098b27097a12cc0c8819d098613841fd802914ae29641f2831b081506761a3803905ed009e014805913e6100454f89bd004e08bc0f081db1426289400184b10a3a29620c8c029058e296202cc02900b2149c51940598052266c4f9891d00b225f454f81ab144a073c2648495032206660e18a12832300a40e8816714b1016602c8029133602c44be4189805205d60ba8a58820b00a41628104826700a41b782c502761064099400187f200042044183805a01dc1a94179879a0f5c21a805282ef0d1c01c82ac829f115c35a4149810a09341c441238bfa02aa089c5b90d0504361ba883d0546212a07cc20d004103de12e819081eb0c7c0e540f39256175c487844f122503be0cc896281bf28cc52c845314b9013e027853c81bb29ec08980bd09b5027e3d9809f08aa1144531409f813e2982067c00d01f503260648006819b14640a088ac8193223445f82231171027e2298a6481330acc14740798506038a02ac923124e113c4924053826e04ec053404d866a0de201dc27300f2014c1738069001a00a402a803b01be05241028037011203640ce403b805201340298273046201e403482e700aa026400680f701f200ec1c980cd010a006c0d482368133246448b89290066091c1a1405584e601e402982e700d2013400680f7024600a4540807b00aa022400d81ab04aa08dc0d4839305ba243202ac3f301e9014e03c800d01ee09cc029810300aa045c06680c9019e02640c2818903d60a2c0cf82cc8133040c08b80f3019a01540148273001a00ec042801b01ba082a026c05300520264081811701e6013404281890075013604c805500a609cc03c8103022e032401480cd019e03cc026800d01ee048c583820b013e00ec00d80dd81de05e201dc03b01b22a7c05340d98692084a04fc0f3018609cc0ec818503d600ec2158b5105ea036202ac05304e601e40818117019200a406680cf01e6003402a409980f209cc03482e7013200440808148813309cc03c82e700d2003407b80290132037c12a827d0219026600680f701f2082c066827300f20b9c03481230052026400d81a90726237c0a780b5036e243204cc03b04422a7c160407984e600340298029039a037404c809e809b09cc02685df022e03cc06682e7001a048c029802901de01e41058177003606140bcc1a9052a2e941c94177843e0aa41668a9f121501e608b80f30052021403d807900762a7c16240ef84e6177c08b80f30052171414580ef010a021c01d8a9f05a903be06480cd001a082c544831703520fac0de87dd06920fd2067c00d005201dc04e821b09e20e94148404d801a03dc1398123005203bc0bb811301f201dc1d5810301be033c026806904fa02241ad8213043e2a7c3d9417781de003402980cd019202740bb8a9b163d05de077827300520e941d38ba5052201a448c812b0e4103be139800d00a600a4077811701e605dc02ac45f0312082c02a83a5174a2a1a0bbc0ef022e03cc00680f704e6014c034814900aa237c05888e480ab0e4c18a8055062e106c1018201153e06aa0a7c929123211f44924149822e03cc06480cd001a00a413e8023010a01ec01d8213033903be00680f704e600a4081806901de09f4102810d806e022410980f5953e2c6a077c0df021603e206cc79d0f021e6c3cb879308da119413f4053805209cc0068b07024603dc077810d040e036407a82a7034a119402980fd13fa08bc59882391461014e1758053057a0b62029c029123229444bb805302da283a07ac20704e62c1c006812301de043407b85b105d61b041178a39061a24340298a0681b3)) (q (ReplayFast.packedGroup 6 0x54400c8a69055d01ae05384150036041408b4027821a009200cc0a70692083406c8085004e2ba400c81fd03f601ac051807306cd01ae1eb80d9001e105420b8b7b01122c7c068835904dd00661eb80a701b2003c0448085041a01ac00c402787ae029c06c8089004e0dc4092811a804f029c10683d701b20214044800f003201ac0fd82ff044a2ce429a844903060c94102826f004d01ae1eb8415082e055c062820506e22dec13180c08033003c04481fd03fe055c136803b01a201ac00c407582060512025c04b011a0722025c04b02420722027c04f000101c601d80d2804b2a7c0124065865208aa012c0d9040601c40128385033a00ac021c3650455009610580b5014e00941688202804b029c0bb8025005608aa012c20b02be0104021800102b20f9c0538177038a01ec18c83650fa200d418181990602009421683e902d1009601282f30a3213cc27a84b9094201940a140718442082410e860f105602d40c9807106920004105819b01de01d410a803b0e9a049c003407580f6040407b407184260004105819b171203ba027c239038611540de402b829a013c0b440238042089c0154019801a01c401a8023017a093414782030032148c05480750c9a01f4058896512e2076412387e880fb01d44998991132e017c123811280eb02d40598227127624d412380208033080c053830b003100ae1148780803302e40548019005602d40598227126224d412180208057063403e80b112ca25ac4ae827b048600ac03a80c680fb24cc4c8805f0486044a00cc0a706920062038c01100f601dc042853507e6035410180b1016a0d3c0c64067802205243f5404984e201a200fc649000d000e0068002802b18142148612800700ec00a80030002012400f812d024e017c038801b059e019a038c001085e0224042807101060a3c03e814d044e083c45f81f302d501f6117805901f501c639a874c803f000c000803b0092005400f406780360d9454f823702990126024812d000e194421480df0c9d01263cc879b0852037c3ca401f803e001a00ac03b005a14d40388015009201f4033821880fb08640e881d302ce069a00fc22700fa080c0b4844f003e07d40e1407d953e08bc0d9821b03c2078c03e844f038202c40d6407d82ea02c40a3401f88aa05340b6815e8007000c11f801f0405013e18d81c4803f08fc291803b0a6a012400f8015899600b400a80a8803f013c0b881ce8007000c11f852300761f3c0b74003800600ec3e7400380060c2c1a583ef003e2c1c054401f86d603f45464003847e01dc2918349042602240d8807d016a068c0e380ef025e12c405a817912ae000c00f811b807602a6317864a800712fc0a981550006070203ec349042606c4044823f00ee148c0ac81c5023604bc258817912ae02a4142807d097e054c0af8003038502a60e2814d02d20c6c115836316f202a211fca9f036d0406080803702060a7a11cc451089e05a2086c10d06f60a6a118c1270e75085616f8082832f10ac11840d5842a03540d1819701dd08de031822a84630aa4000422b846208ac01d812d0d8d08c6115812d046e00ec118822b00621a1411c82a700361af41d984290256046431e8aa90d2908e621582a901b2000211bc237047204b41154239807608ac095863c846f08c4115812d007608ac01886a30aee0a7406f86bd06ce092421486710002084c10f40df80360d2406f4231807608ac09686c4845708ac3a2803b024e1aba115c60301060ac445088a3114a08c400d8361044210ac25b822a8463228445288a30c06020c44e8367046210a441282df043e221406c823585460002118c249047622145548864837302240dc422b80761afc096889e82d70764115847d02ea05ac0aa422b92b605ac4c441d990fa05320b8c04f02be05c40ec407980f203ea112c1b1169e07f2068c20501a107be0f780a682a3040c0a8421f810a0294044828e831f00d414740f580f60c840c74029805203d20bcc02902f10526014814881bb00a406e40538052014a10dc02906e50856014833681ab00a406a421180520c7a106c02906d1082e014831c840f00a417d416f805205ba101c02908e10806014883883f300a412941f780522b320f6c02909b5076e014823e82a300a40a841d9805227220e9c02911ed0746014891a839f00a450841cd805229420e5c029149d071e0148978838b00a451741c3805228d20e0c02912fd06f60148a5a835b00a44ce41a98052279a0d3c02911dd069601489ee834700a44a240a78052029a0ccc029135d064e01488dc832300a41494189805228a20c0c02912ed05d6014897a82d300a45184163805228da0b0c0291301057e0148a0482b300a44ef41558052254a0a6c02912cd051e0148998828b00a414a413580520a3208dc029143103be014895e802b14d43e78015051d039607280ef12dd03960d081a712b9037e215800081b7021c04580fa815f00a41a480a680df00a403781f9137501be03789ab048a27a2037c24f136d016607181e5161d013e0148a1b1462058c4f84043805205a2013c20b16a5000601480271466149c01480271466014c0008a5d06b6010c00b825f016a07dc5dc897c808700a40008a5d06b6009c519807715ca046a018c03b000d009e54f8029004e284c018897d005206cc4f9800114ba) (ReplayFast.packedGroup 6 0x19a010c0210061012613b8502808f09dc086404584ee0a1a021c2af006101061038030807309dc077403784ee2df2019c103006100a613b82e8804f09dc172402385b600c2008c2df0061002600880090136041c4fe878a803b0074013803b0086022c0438a9f0692014c3c58045051e00741a480070062008c00f401d8fba00740458a9f06920844021803b002500761a48a9f003a0fcc105804300c600ec01080a8804710ac11a401f8076032200ec22d003a007c01b801d815e01ec00e401f81ea052c00f8025059e008c1548007005206841b0844b0ada2882014c2cf000e0d84225856d1489008e00f80e50076010c03087cc803f021c3e9801d805202ba00cc0db0399004e3fa878a801700fc01d801f0016004c042801900a6029c01c80790151006600f8013010a00ec054801700b200f406740138016007c00c80c7007e004c00e803100660bfc0f380228067078c0f7402385fe086c02681dd04f2017a00ec0130032002c00f80c1018e00fc0c280a703c6079c0f4803903ee04d4042801d055e067c23b80bd017d004e00c801f0076031c01f80230066013400982db04e9004e01f8019018e008c17f801f0066013401c81e5043600ec060803100820a740968013071e0e9c08e80c88027086c018829d04d20b9c2c38012808300fc00c80c7004600cc0268039074201f4060804104d20a0400982e6808300fc00c80c700460bfc00f8033009a0794060838f06e20dac02b808d079a06e2019c023003e0ac4019838f06de0e941d3811f003a045c0ae804880670064063803f00460ac400f803b018200cc0c2813504ca09d2019c21b05fe00c413c81ab00bd008e005801f0032001c060803f0046029c079818503d60cf41358069013d008e005801f000e077c0eb8023074a0e9c02a8033032200c413c8002804700ec00c80c1008d003e0f285df001e015a005c01900860fbc00f803f036206dc0058434803f0064042803b0182007c00b803d001a0a14011401f8096010400c803b00fa010c225801e80d70cc4049809c803f02b400380c9013a049c33a801f012a268a025c0410032021401d800700fa010c060803f00ea2dfc0db806b06d6182c07f810b07e205e40a480d101fa012c03740d181d60e4a037c2e3048201bc064809d018b049c341409d8e1a1d1c0ad874880eb040c305830a808300ec1008019010a00ec003807d00860304063803f00ea023c2258041025a0caa020c0ad045204b409586410c662c2c221850b134224e44c681ad099e03dc176804103a9023e096808e80eb005c01e800d052d01ae18580a680bf05944a0838313b1011e1358274804708041c9401980320fbc1a28309162e034200cc0190072006c0664019803600341c0803d06120f2400c86f7000e032c1b5803b06fe02140dc8099062a02fc01180310b4e03c40544023862a01d409a83a900be2a6c1ae4019807e0d1c01c80cd06120e040298085049a032c01d804700a6021437b8099000e00641e2804f000e032401180d5054e037c0628061003e291a011c139042e037c03081128033021402980fb013a0064101806b04a2008c326847d01931fbc5ae40678062019c06440f1880e018c4b9817504f6258206fc1d912dd036e0c0831b03950326341829d0d19031623e825113c902fe132823c81472aa401840958d66110c337406780620db415086b880bf079c1e24031806204b4018878f00be019c42e80ed012a01f400385a7044e08c45768ae901d217f411788da812b224404a88870f1e22240038227137e223a04ac01b000e02541b08888812b223c448842b0bf6088425b817d05620254041873a80cf028c05f800704ae17ec39d8083002e0ac41728891111e14bc2ac849d0a9200d42fd803101da20f40a0888b0196036c07d888700ce043424640bf824e00c2051c12d0061025e0628392806300ec01886ab0d021a84153809701be1a9204bc6a10d5a0ecc214848d0232151c3488ab705f219b40958ae90c71001e018812d000d008610a82df03ed001e46080f11156028c30780830562001c41580f9012e223423a8017006a02fc042828f0076008422688b30566032c06440f9812e223423a807d059622ca003c0a30076001c0108097111a2ba446080d7026103c60518017006a00ec30780970036021c07c828f004a01143c58042817f025c4468213085e08d445f409781462aa4098860f0146045405f800701060854158882b118222fc297855b0aba12ac283809711560d84021853b1165025e23480a3002e030c30780830562025c45980f100f901fe0f8807e80530b5c01440f782e61992077c61b0d7503960728024811b00e404640d5845206d2068c3190609033618c8306818f0c9c11540c5864a08aa060c323045502ce189822a81630c4411540a38076001c39b81270e9902361a3849680fb0d8c1154073830e002a038c0cd0d6101ae0c680b5016624c200cc019016a02c44cb4019927602cc4b84013810a0a5a005c013014e002c0858089082a105c5bd857b06e201c2009c11701fe03f4005808900d600641068013018a0b9c0fd401380d6006410682e703fd002e1e78019041a0f5c005801303062cd40fe401380d6009a005c0a7082a105c1e383cf02662dec1eb80130016076a035c0a7020601cc035821280e70f3c1eb83d3078e))) (q (q (ReplayFast.packedGroup 5 0x124425402b90d2035c42240278046005c19d808d004d00a6065801c8047049c001874e803b003c03a800f007604b4037401b809602aa007c03b017e000c01d800f0b7204b4001400f8006018c007801980160df2007c00d0006018c01d8201054e003c00c80130046025a00cc00d0006018c153803b001e080400c8393011202ea00cc00b01121fb410080b5001a034c10280bd0072006403e80b10836006c0208203009e092c27781588037034c11f801b00b2026a00cc391016a03d40158359047e29cc00d400f816a002c00b811700860224102801d06a2012c00c80f50056177c1338029062a003a011c02f0175001e01e80cc800700ec00180710126015c00380670046049c0454023807601c4574802101ae021a003c03b000601c40498057001a02bc093808b01060804158802317420df42ac849d0099000e0018057018a00ec100802306fa00b403e80ad000e036c22589a5019e04a2016c0950b6a053a011c03b0046002c03e801300a5000e02b803b0006080403e801300a6002c0224013805a004a022c37d000601f402b80c50076023c1508045024e1aec03686b4811f014c019804303da02f4047400380ae000c1be802381ea002c06380528007025402b803b0006045c01982a10002032429180dd03f1000e01d8057006a1fac06980bd01e609d401182a10005031601d80bf811a09d204dc33f0fd61fb4055408d8076080400b800d15d206540748aed0fd61fb40914057811a213404d871900ae20dc57480a301de04e202bc00d010611b404683b3012a11a407580bf0272211402b821e813700ec062406b81b2026c1558000807301ac01c80f701f100e606c803900021f4c0d4813f01e103e605a818881ef08bc01d808f804609d2035c2990005006e01d8001011e025400f4007800e006c035408f8036023a07ac01b0ded03ce00d87d0819b006c066401580360054003404f809e001a078c01b0316001a077c249000d03ae11d800681bf06bc00340db821e001a06ac00700361c0a068c56d000d033e0bf8006819716ec003409f813e001a064c01b07e1030600d8b04817f147c00340b58452001a057c441000d02a62138006813b10b4003409b8856001a04ac429000d024e00d88ae811b006c421408b80361d1a043c01b10cd01d600d88ac80e3006c358406f80361b3a034c217000d019e00d882680c7006c0038213032d017e065809880af0ac400881110a5d0156042829706e206e2012c039004a0aac35c404182c602d40b0402380460102029c2ab0049013600d807080730a94012401d85720adc01c82330ecd006e00e801a809702cc032403184ee) (ReplayFast.packedGroup 4 0x4a008c027001e00fc09b803b00fa0054025838d011206ec10283fd009e000c00c80130062004404f40278366003e00980d90082000402382cf00fa00842258027001e034200ec3770039014e17e801c80a30cb400e404d875e0072024c00f0b0901160078586808702a400e4041813a007201ec339003900e600785888067003c36d402d801e191a015c00f0cf500a6007868c800704b40014023854a000a00fc12b0005006617680028027003c00f400d8046005a001c0031186004c45e803b001a1aea009c0130031003600682231099008e00e80c3069a01f2006c01d002600340198003109a230c01d80950d76045c0428089024e1d440108051013622f42da807c8027000c426806b1185000e01d801300061ae200ac00b00c9004e01180fd002e00d400a8021014600a4009807d0dfa112c0158085001605ec5dc801a8057036406a82cf004f08b452240138046005401080a30052005c19d80ed00c2009c53980e3071e039c00981b901b208b404080e48053007430985cf01d617ba013c017001a03d4050803500ee03cc1ac8054802b008c0768027005201f403080a514e6039c1c8838f01c601f400b80350026005407d81b9065e01ec06c885b01c9005609e813b021200544ba800104f6258a014c023004e2ba4076802b0052)) (q (ReplayFast.packedGroup 3 0x144c04284f9094a140404c817b01be00f405c837101220d5c02880b700fe016c02e80050932132425c89c7003206cc0e2800f1439006602089d7034a003e018840e801300ec0228017006a002c02f8029010a0024012400b80260064005803b001e01f400a801a8033002c01d800f002603f400b8019010a00bc0df87cf02f5006e00b80851772063a008c0030055002e00180110076003c03e8045003e005c042818f0016006a008c0110032004a00fc03b003e00b200cc00f00760164042808901f6005600180448023003c00a8011016600640108012803301f40078073037e06e40608089010a00dc07080a700f2) (q (ReplayFast.packedGroup 1 0x42000c04101b2008c0004005801603d4009803b000601140248039002e00d419d80c301fa01a40058009000e00cc026800d072a014c00e80410086) (ReplayFast.packedGroup 0 0xec0028001000600a2002c013000a00ec00580f5002a087a002c03b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16607 : (runProg 6 (evenMask 217) (s16607,get4 s16607 0) p16607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h84 h90 h92 h96 h112 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u104 := (R u112 (R (R (R (R Z2483 u80 80) u108 108) u110 110) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2484 u80 80) u108 108) u110 110) u111 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u120 := (R u128 (R u124 (R u112 Z3307 112) 124) 128)
  have u40 := (R u104 Z2049 104)
  have good : Claims4 f s16607 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1199,(R Z7496 u116 116),Z1199,Z1199⟩,(R u113 Z2617 113),(R Z4552 u127 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5704 u120 120) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1489,(R Z3180 u64 64),(R Z4980 u90 90)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z6430 u116 116),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z1755,Z3675,(R Z5218 u120 120)⟩,⟨⟨Z1065,(R Z6854 u122 122),Z1065,Z1065⟩,(R (R (R Z2204 u108 108) u110 110) u122 122),(R Z4107 u120 120),(R (R (R Z5342 u84 84) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5540 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1217 8),Z7575,(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u113 Z2725 113),(R Z4666 u126 126)⟩,⟨⟨Z344,(R (R Z5757 u96 96) u120 120),Z344,Z344⟩,Z1526,Z3359,(R Z5002 u96 96)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6602,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R Z1863 u40 40),Z3765,(R Z5241 u90 90)⟩,⟨⟨Z1104,(R Z7164 u116 116),Z1104,Z1104⟩,(R u45 Z2311 45),Z4224,(R (R Z5395 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5608 u90 90) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1306,(R Z7678 u116 116),Z1306,Z1306⟩,Z2796,Z4930⟩,⟨⟨Z455,(R (R (R Z5785 u96 96) u120 120) u127 127),Z455,Z455⟩,Z1580,Z3505,Z5023⟩,⟨⟨Z906,Z6780,Z906,Z906⟩,(R u104 (R u70 Z1973 70) 104),Z3861,(R Z5266 u126 126)⟩,⟨⟨Z1148,Z7269,Z1148,Z1148⟩,(R u49 Z2499 49),(R Z4354 u120 120),(R Z5429 u126 126)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5661 u126 126),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u92 Z1387 92),(R Z7808 u116 116),(R u92 Z1387 92),(R u92 Z1387 92)⟩,Z2956,Z4960⟩,⟨⟨(R u107 Z548 107),Z6118,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1615,Z3613,(R (R Z5053 u120 120) u127 127)⟩,⟨⟨(R Z986 u84 84),(R Z6813 u116 116),(R Z986 u84 84),(R Z986 u84 84)⟩,(R u112 (R u104 Z2077 104) 112),Z3886,(R Z5302 u127 127)⟩,⟨⟨Z1180,Z7426,Z1180,Z1180⟩,(R u49 Z2523 49),(R Z4442 u90 90),(R Z5464 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5498 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1204 8),(R Z7507 u116 116),(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2651,(R Z4562 u96 96)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z5710 u96 96),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,Z1506,(R Z3232 u64 64),(R Z4984 u90 90)⟩,⟨⟨(R u109 Z660 109),Z6450,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1780,Z3686,Z5223⟩,⟨⟨Z1082,(R (R Z6876 u116 116) u122 122),Z1082,Z1082⟩,(R u43 Z2224 43),(R Z4115 u126 126),(R Z5357 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5544 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1221 8),Z7634,(R u8 Z1221 8),(R u8 Z1221 8)⟩,Z2748,(R (R Z4718 u120 120) u127 127)⟩,⟨⟨(R Z348 u72 72),(R Z5762 u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,Z1534,Z3417,(R Z5008 u120 120)⟩,⟨⟨(R u16 Z783 16),(R Z6622 u122 122),(R u16 Z783 16),(R u16 Z783 16)⟩,(R (R Z1887 u108 108) u116 116),Z3799,Z5247⟩,⟨⟨Z1113,Z7193,Z1113,Z1113⟩,(R u109 Z2325 109),(R Z4246 u126 126),(R (R Z5407 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5613 u90 90) u96 96) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,Z7697,Z1315,Z1315⟩,(R (R Z2835 u120 120) u127 127),(R Z4936 u127 127)⟩,⟨⟨(R u78 Z486 78),(R Z5824 u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,Z1584,Z3521,Z5029⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R Z6788 u116 116),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,(R u104 (R u70 Z1985 70) 104),Z3874,(R Z5270 u96 96)⟩,⟨⟨Z1155,Z7402,Z1155,Z1155⟩,(R u113 Z2508 113),(R Z4363 u126 126),(R (R Z5441 u90 90) u126 126)⟩⟩,⟨⟨⟨Z182,(R Z5665 u96 96),Z182,Z182⟩,(R u92 Z1392 92),(R u43 Z3018 43),(R Z4966 u90 90)⟩,⟨⟨(R u107 Z557 107),Z6202,(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1622 u96 96) u127 127),Z3617,(R (R Z5198 u84 84) u96 96)⟩,⟨⟨Z995,Z6821,Z995,Z995⟩,(R u45 (R u43 Z2103 43) 45),Z4062,(R (R Z5314 u84 84) u90 90)⟩,⟨⟨Z1184,Z7436,Z1184,Z1184⟩,(R u49 Z2530 49),(R (R Z4464 u90 90) u126 126),(R (R Z5469 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5511 u90 90) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1208,(R Z7534 u116 116),Z1208,Z1208⟩,(R u49 Z2694 49),(R (R Z4576 u96 96) u120 120)⟩,⟨⟨Z300,(R (R Z5716 u96 96) u127 127),Z300,Z300⟩,Z1515,Z3237,Z4991⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z6478,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,(R u107 Z1818 107),Z3710,(R Z5233 u126 126)⟩,⟨⟨Z1093,Z7107,Z1093,Z1093⟩,(R u107 Z2239 107),Z4196,(R (R Z5371 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5570 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R Z7655 u116 116),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,Z2756,Z4922⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z5768 u96 96),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,Z1572,Z3488,(R Z5013 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6733,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1939,Z3826,Z5251⟩,⟨⟨(R u70 Z1131 70),Z7230,(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u45 Z2335 45),(R (R Z4262 u84 84) u90 90),(R Z5418 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5626 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1325,(R Z7771 u116 116),Z1325,Z1325⟩,Z2844,(R (R Z4950 u84 84) u126 126)⟩,⟨⟨(R u78 Z503 78),(R (R Z5848 u120 120) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1588,Z3545,(R Z5035 u127 127)⟩,⟨⟨Z945,Z6794,Z945,Z945⟩,(R Z2018 u40 40),Z3878,(R (R Z5276 u96 96) u127 127)⟩,⟨⟨Z1167,Z7411,Z1167,Z1167⟩,(R u113 Z2513 113),(R Z4384 u96 96),Z5445⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5671 u96 96) u127 127),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,(R Z1412 u123 123),(R u45 Z3117 45),Z4970⟩,⟨⟨(R Z589 u28 28),Z6318,(R Z589 u28 28),(R Z589 u28 28)⟩,(R (R Z1647 u28 28) u64 64),Z3637,Z5208⟩,⟨⟨Z1002,(R Z6827 u122 122),Z1002,Z1002⟩,(R u109 (R u107 Z2141 107) 109),Z4076,(R (R Z5325 u84 84) u126 126)⟩,⟨⟨Z1188,(R Z7456 u116 116),Z1188,Z1188⟩,(R u113 Z2555 113),(R Z4476 u96 96),(R Z5477 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5528 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1212,Z7569,Z1212,Z1212⟩,(R u113 Z2714 113),(R (R Z4588 u96 96) u127 127)⟩,⟨⟨Z340,(R (R Z5749 u120 120) u127 127),Z340,Z340⟩,Z1520,Z3325,Z4995⟩,⟨⟨Z750,Z6570,Z750,Z750⟩,Z1837,Z3735,(R (R Z5237 u90 90) u96 96)⟩,⟨⟨Z1097,(R Z7140 u116 116),Z1097,Z1097⟩,(R u43 Z2251 43),Z4208,(R (R (R Z5378 u84 84) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5594 u90 90) u120 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1279,(R Z7662 u116 116),Z1279,Z1279⟩,(R (R Z2784 u120 120) u126 126),Z4926⟩,⟨⟨Z406,(R (R Z5775 u96 96) u120 120),Z406,Z406⟩,Z1576,Z3495,(R (R Z5019 u96 96) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6745,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1965 u6 6) u40 40),Z3830,(R Z5257 u127 127)⟩,⟨⟨(R u70 Z1138 70),(R Z7246 u122 122),(R u70 Z1138 70),(R u70 Z1138 70)⟩,(R u45 (R u43 Z2395 43) 45),Z4334,Z5423⟩⟩,⟨⟨⟨Z141,(R (R (R Z5648 u90 90) u120 120) u126 126),Z141,Z141⟩,⟨(R Z1381 u28 28),(R Z7787 u116 116),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R (R Z2865 u40 40) u64 64),(R Z4956 u96 96)⟩,⟨⟨(R u43 Z531 43),Z5978,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1592,Z3575,(R Z5043 u120 120)⟩,⟨⟨Z981,Z6803,Z981,Z981⟩,(R u104 Z2029 104),Z3882,(R Z5291 u127 127)⟩,⟨⟨Z1176,(R Z7418 u116 116),Z1176,Z1176⟩,(R u113 Z2518 113),(R (R Z4430 u90 90) u96 96),(R Z5453 u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z5691 u126 126),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,Z1468,(R u109 Z3151 109),(R Z4975 u120 120)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6402,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u113 (R u65 Z1723 65) 113),Z3656,Z5213⟩,⟨⟨Z1042,Z6849,Z1042,Z1042⟩,Z2178,Z4092,(R Z5334 u84 84)⟩,⟨⟨Z1195,Z7464,Z1195,Z1195⟩,(R u49 Z2579 49),(R Z4510 u127 127),Z5482⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5490 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1200,Z7501,Z1200,Z1200⟩,Z2634,(R Z4554 u96 96)⟩,⟨⟨(R u65 Z239 65),(R (R Z5707 u126 126) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1493,(R Z3181 u64 64),(R (R Z4981 u90 90) u96 96)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z6434,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z1772,Z3677,(R Z5220 u126 126)⟩,⟨⟨Z1067,(R Z6858 u116 116),Z1067,Z1067⟩,(R u43 Z2212 43),(R Z4108 u120 120),(R (R Z5346 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5541 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1218 8),Z7597,(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u113 Z2726 113),(R Z4678 u120 120)⟩,⟨⟨Z345,(R (R Z5759 u96 96) u126 126),Z345,Z345⟩,Z1528,Z3392,Z5003⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z6610 u116 116),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R u104 Z1864 104),Z3774,(R (R Z5243 u90 90) u120 120)⟩,⟨⟨Z1106,Z7167,Z1106,Z1106⟩,(R u45 Z2312 45),Z4228,(R (R Z5401 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5609 u90 90) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1312,(R (R Z7680 u116 116) u122 122),Z1312,Z1312⟩,Z2797,Z4931⟩,⟨⟨Z459,(R (R (R Z5788 u96 96) u126 126) u127 127),Z459,Z459⟩,Z1581,Z3506,(R Z5025 u120 120)⟩,⟨⟨Z907,Z6781,Z907,Z907⟩,(R u70 Z1979 70),Z3866,(R Z5267 u127 127)⟩,⟨⟨Z1149,(R Z7288 u122 122),Z1149,Z1149⟩,(R u49 Z2505 49),(R Z4356 u120 120),(R Z5430 u127 127)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5662 u127 127),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u92 Z1388 92),(R Z7809 u116 116),(R u92 Z1388 92),(R u92 Z1388 92)⟩,Z2963,(R Z4962 u120 120)⟩,⟨⟨(R u107 Z551 107),Z6122,(R u107 Z551 107),(R u107 Z551 107)⟩,(R Z1619 u96 96),Z3614,(R (R Z5056 u126 126) u127 127)⟩,⟨⟨Z990,Z6814,Z990,Z990⟩,(R u112 (R u104 Z2080 104) 112),(R Z3935 u96 96),(R (R Z5308 u120 120) u126 126)⟩,⟨⟨Z1181,(R Z7429 u116 116),Z1181,Z1181⟩,(R u49 Z2525 49),(R Z4446 u90 90),(R Z5465 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5504 u120 120) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1205,Z7508,Z1205,Z1205⟩,(R Z2652 u60 60),(R Z4564 u96 96)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z5711 u96 96),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,Z1507,(R Z3234 u64 64),(R (R Z4987 u90 90) u120 120)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z6458,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,Z1782,Z3688,Z5224⟩,⟨⟨Z1089,Z7070,Z1089,Z1089⟩,(R u43 Z2225 43),(R Z4116 u126 126),(R (R Z5359 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5547 u96 96) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1223,Z7639,Z1223,Z1223⟩,Z2749,(R (R Z4720 u120 120) u127 127)⟩,⟨⟨(R Z349 u72 72),(R (R Z5764 u96 96) u120 120),(R Z349 u72 72),(R Z349 u72 72)⟩,Z1537,Z3434,(R Z5010 u126 126)⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z6674 u116 116),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,(R u45 Z1892 45),Z3800,(R Z5248 u96 96)⟩,⟨⟨(R u70 Z1124 70),Z7194,(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u109 Z2327 109),(R Z4248 u126 126),(R (R (R Z5413 u84 84) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,(R Z7703 u122 122),Z1316,Z1316⟩,(R (R Z2837 u120 120) u127 127),(R Z4937 u84 84)⟩,⟨⟨(R u78 Z492 78),(R Z5826 u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1585,Z3525,Z5030⟩,⟨⟨(R Z934 u90 90),Z6789,(R Z934 u90 90),(R Z934 u90 90)⟩,(R u70 Z1988 70),Z3875,(R Z5271 u96 96)⟩,⟨⟨Z1160,Z7403,Z1160,Z1160⟩,(R u113 Z2509 113),(R Z4364 u126 126),(R (R Z5442 u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z5666 u96 96),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,(R u92 Z1394 92),Z3105,Z4967⟩,⟨⟨(R u107 Z558 107),Z6298,(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1623 u96 96) u127 127),Z3619,(R Z5202 u84 84)⟩,⟨⟨Z996,Z6822,Z996,Z996⟩,(R u109 (R u107 Z2129 107) 109),Z4064,(R Z5315 u84 84)⟩,⟨⟨Z1185,(R Z7442 u122 122),Z1185,Z1185⟩,(R u49 Z2531 49),(R (R Z4466 u90 90) u127 127),(R (R Z5471 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5517 u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1209 8),Z7535,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u113 Z2708 113),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨(R u8 Z308 8),(R Z5734 u120 120),(R u8 Z308 8),(R u8 Z308 8)⟩,Z1516,Z3321,(R Z4992 u96 96)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z6482,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,(R u107 Z1819 107),Z3712,(R Z5234 u127 127)⟩,⟨⟨Z1094,Z7109,Z1094,Z1094⟩,(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R Z4202 u90 90),(R (R Z5373 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5575 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1254,Z7656,Z1254,Z1254⟩,Z2759,Z4923⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z5770 u96 96) u120 120),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,Z1573,Z3489,(R Z5014 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6736,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1943,Z3827,Z5252⟩,⟨⟨(R u70 Z1133 70),Z7234,(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u45 Z2337 45),(R (R Z4274 u84 84) u96 96),Z5419⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5630 u90 90) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1326,Z7772,Z1326,Z1326⟩,Z2847,Z4952⟩,⟨⟨(R Z509 u90 90),(R (R Z5852 u126 126) u127 127),(R Z509 u90 90),(R Z509 u90 90)⟩,Z1589,Z3553,(R Z5038 u120 120)⟩,⟨⟨Z958,Z6797,Z958,Z958⟩,(R Z2020 u40 40),Z3879,(R Z5284 u127 127)⟩,⟨⟨Z1170,Z7414,Z1170,Z1170⟩,(R u113 Z2515 113),(R Z4413 u126 126),Z5446⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z5678 u126 126),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,(R u124 (R u92 Z1449 92) 124),(R u45 Z3119 45),Z4971⟩,⟨⟨(R u92 Z594 92),Z6334,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u49 (R u1 Z1688 1) 49),Z3639,(R Z5209 u90 90)⟩,⟨⟨Z1005,(R Z6834 u116 116),Z1005,Z1005⟩,Z2175,(R Z4082 u96 96),(R (R Z5326 u84 84) u127 127)⟩,⟨⟨Z1191,Z7457,Z1191,Z1191⟩,(R u113 Z2558 113),Z4482,(R Z5479 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5530 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u8 Z1213 8),Z7570,(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u113 Z2718 113),Z4626⟩,⟨⟨Z341,(R (R Z5752 u126 126) u127 127),Z341,Z341⟩,Z1521,Z3328,(R Z4998 u120 120)⟩,⟨⟨Z764,(R Z6582 u116 116),Z764,Z764⟩,Z1853,Z3739,(R Z5238 u90 90)⟩,⟨⟨Z1099,Z7141,Z1099,Z1099⟩,(R u45 Z2299 45),Z4210,(R (R (R Z5380 u84 84) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5596 u90 90) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1301 u90 90),Z7663,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R (R Z2786 u120 120) u126 126),(R Z4927 u96 96)⟩,⟨⟨(R u65 Z434 65),(R (R Z5777 u96 96) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1577,Z3498,(R (R Z5020 u96 96) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6746 u122 122),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z1966 u6 6) u40 40),Z3831,(R Z5258 u96 96)⟩,⟨⟨(R u70 Z1140 70),Z7257,(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u49 Z2491 49),Z4336,Z5424⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R (R Z5652 u90 90) u126 126) u127 127),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1382 u28 28),(R Z7788 u116 116),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R (R Z2866 u40 40) u64 64),Z4957⟩,⟨⟨(R u107 Z542 107),Z5982,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1609,Z3579,(R Z5045 u126 126)⟩,⟨⟨(R Z983 u84 84),(R Z6804 u122 122),(R Z983 u84 84),(R Z983 u84 84)⟩,(R u104 Z2032 104),Z3883,(R Z5296 u126 126)⟩,⟨⟨Z1177,Z7419,Z1177,Z1177⟩,(R u113 Z2519 113),(R (R Z4432 u90 90) u96 96),(R Z5454 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5694 u120 120),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1471,(R (R Z3153 u126 126) u127 127),(R Z4977 u126 126)⟩,⟨⟨(R u45 Z634 45),Z6406,(R u45 Z634 45),(R u45 Z634 45)⟩,Z1731,Z3658,Z5214⟩,⟨⟨Z1044,(R Z6851 u116 116),Z1044,Z1044⟩,Z2180,Z4096,(R (R Z5336 u84 84) u120 120)⟩,⟨⟨Z1196,(R Z7479 u116 116),Z1196,Z1196⟩,(R u49 Z2588 49),(R Z4514 u96 96),(R Z5484 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5492 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1201,Z7503,Z1201,Z1201⟩,Z2640,(R Z4558 u96 96)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z5708 u96 96),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,Z1496,(R Z3182 u64 64),(R Z4982 u90 90)⟩,⟨⟨(R u109 Z657 109),Z6438,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1778,Z3680,(R Z5221 u127 127)⟩,⟨⟨Z1070,Z6859,Z1070,Z1070⟩,(R u43 Z2213 43),(R Z4113 u126 126),(R (R (R Z5350 u84 84) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5542 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1219,Z7601,Z1219,Z1219⟩,Z2745,(R Z4690 u127 127)⟩,⟨⟨Z346,(R (R Z5760 u96 96) u127 127),Z346,Z346⟩,Z1530,Z3395,Z5004⟩,⟨⟨(R Z776 u111 111),Z6614,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u104 Z1870 104),Z3793,(R (R Z5245 u90 90) u126 126)⟩,⟨⟨Z1108,(R Z7170 u122 122),Z1108,Z1108⟩,(R u109 Z2323 109),Z4232,(R (R Z5404 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5610 u90 90) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1313,Z7682,Z1313,Z1313⟩,Z2807,(R Z4933 u120 120)⟩,⟨⟨Z475,(R (R Z5816 u126 126) u127 127),Z475,Z475⟩,Z1582,Z3510,(R Z5027 u126 126)⟩,⟨⟨Z908,Z6784,Z908,Z908⟩,(R u104 Z1981 104),Z3868,(R Z5268 u96 96)⟩,⟨⟨Z1152,Z7398,Z1152,Z1152⟩,(R u113 Z2506 113),(R Z4361 u126 126),(R Z5432 u90 90)⟩⟩,⟨⟨⟨Z165,(R Z5663 u96 96),Z165,Z165⟩,⟨(R u92 Z1389 92),Z7812,(R u92 Z1389 92),(R u92 Z1389 92)⟩,Z2965,(R Z4964 u126 126)⟩,⟨⟨(R u107 Z554 107),Z6138,(R u107 Z554 107),(R u107 Z554 107)⟩,(R (R Z1620 u96 96) u127 127),Z3615,(R Z5193 u84 84)⟩,⟨⟨Z992,Z6818,Z992,Z992⟩,(R u112 (R u104 Z2086 104) 112),Z4054,(R (R Z5309 u120 120) u127 127)⟩,⟨⟨Z1182,Z7430,Z1182,Z1182⟩,(R u49 Z2526 49),(R (R Z4454 u90 90) u120 120),(R Z5466 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5505 u120 120) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1206,(R Z7510 u122 122),Z1206,Z1206⟩,(R u49 Z2682 49),(R Z4566 u96 96)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z5713 u96 96) u120 120),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,Z1513,(R Z3235 u64 64),(R (R Z4989 u90 90) u126 126)⟩,⟨⟨(R u78 Z703 78),Z6462,(R u78 Z703 78),(R u78 Z703 78)⟩,(R u43 Z1789 43),Z3707,(R Z5225 u96 96)⟩,⟨⟨Z1090,Z7079,Z1090,Z1090⟩,(R u107 Z2232 107),(R Z4118 u127 127),(R (R Z5361 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5549 u96 96) u126 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z7652,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,Z2750,(R (R Z4730 u126 126) u127 127)⟩,⟨⟨(R Z350 u72 72),(R (R Z5766 u96 96) u126 126),(R Z350 u72 72),(R Z350 u72 72)⟩,(R u78 Z1553 78),Z3464,(R Z5011 u127 127)⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z6678 u116 116),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,(R u45 Z1899 45),Z3810,Z5249⟩,⟨⟨(R u70 Z1127 70),(R Z7200 u122 122),(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),(R Z4250 u127 127),(R (R (R Z5414 u84 84) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5616 u90 90) u96 96) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1317,(R Z7710 u122 122),Z1317,Z1317⟩,(R (R Z2838 u120 120) u127 127),(R (R Z4942 u84 84) u96 96)⟩,⟨⟨(R u78 Z496 78),(R Z5827 u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,Z1586,Z3540,(R Z5032 u120 120)⟩,⟨⟨Z936,Z6790,Z936,Z936⟩,Z1996,Z3876,(R (R Z5273 u96 96) u120 120)⟩,⟨⟨Z1161,(R Z7406 u116 116),Z1161,Z1161⟩,(R u113 Z2510 113),Z4378,Z5443⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5668 u96 96) u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1397,(R u45 Z3108 45),Z4968⟩,⟨⟨Z565,Z6302,Z565,Z565⟩,(R u16 Z1628 16),Z3620,(R (R Z5206 u84 84) u126 126)⟩,⟨⟨Z999,(R Z6824 u116 116),Z999,Z999⟩,(R u109 (R u107 Z2139 107) 109),Z4068,(R (R Z5317 u84 84) u96 96)⟩,⟨⟨Z1186,Z7453,Z1186,Z1186⟩,(R u49 Z2532 49),Z4470,(R (R Z5472 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5520 u90 90) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1210,(R Z7541 u116 116),Z1210,Z1210⟩,(R u113 Z2712 113),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨(R u8 Z309 8),(R Z5739 u120 120),(R u8 Z309 8),(R u8 Z309 8)⟩,Z1517,Z3322,Z4993⟩,⟨⟨Z724,(R Z6486 u122 122),Z724,Z724⟩,(R u107 Z1828 107),Z3713,(R Z5235 u90 90)⟩,⟨⟨Z1095,Z7114,Z1095,Z1095⟩,(R u43 Z2244 43),(R Z4204 u90 90),(R (R Z5374 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5586 u126 126) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1255,Z7657,Z1255,Z1255⟩,(R (R Z2781 u120 120) u126 126),(R Z4924 u90 90)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z5772 u96 96) u126 126),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,Z1574,Z3491,(R Z5015 u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6737,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1949,Z3828,(R Z5254 u120 120)⟩,⟨⟨(R u70 Z1135 70),Z7239,(R u70 Z1135 70),(R u70 Z1135 70)⟩,(R u45 (R u43 Z2393 43) 45),(R Z4290 u84 84),(R Z5421 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5636 u90 90) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,Z7773,Z1327,Z1327⟩,Z2853,(R Z4953 u90 90)⟩,⟨⟨Z512,(R (R Z5859 u120 120) u127 127),Z512,Z512⟩,Z1590,Z3557,(R Z5040 u126 126)⟩,⟨⟨Z959,Z6798,Z959,Z959⟩,(R Z2021 u40 40),Z3880,Z5286⟩,⟨⟨Z1173,Z7415,Z1173,Z1173⟩,(R u113 Z2516 113),(R Z4415 u126 126),Z5447⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5683 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R u92 (R (R Z1460 u84 84) u90 90) 92) u96 96),(R u45 Z3121 45),Z4972⟩,⟨⟨(R u92 Z599 92),Z6350,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u113 (R u65 Z1714 65) 113),Z3641,Z5210⟩,⟨⟨Z1008,Z6835,Z1008,Z1008⟩,Z2176,(R Z4084 u96 96),(R Z5328 u84 84)⟩,⟨⟨Z1193,(R Z7459 u122 122),Z1193,Z1193⟩,(R (R Z2574 u116 116) u122 122),(R Z4498 u120 120),(R Z5480 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5532 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u8 Z1215 8),Z7571,(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u113 Z2719 113),Z4628⟩,⟨⟨Z342,(R Z5753 u96 96),Z342,Z342⟩,Z1523,Z3337,(R Z5000 u126 126)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z6586,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R Z1859 u40 40),Z3756,(R Z5239 u90 90)⟩,⟨⟨Z1100,Z7142,Z1100,Z1100⟩,(R u45 Z2300 45),(R Z4214 u96 96),(R (R (R Z5381 u84 84) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5598 u90 90) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1304 u90 90),Z7664,(R Z1304 u90 90),(R Z1304 u90 90)⟩,Z2787,Z4928⟩,⟨⟨(R u65 Z440 65),(R (R Z5778 u96 96) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1578,Z3500,Z5021⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6752,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z1967 u6 6) u40 40),Z3847,Z5262⟩,⟨⟨(R u70 Z1141 70),Z7261,(R u70 Z1141 70),(R u70 Z1141 70)⟩,(R u49 Z2492 49),Z4346,Z5425⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z5653 u96 96),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R Z1383 u28 28),Z7791,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u49 Z2902 49),Z4958⟩,⟨⟨(R u107 Z545 107),Z5994,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1610,Z3591,(R Z5046 u127 127)⟩,⟨⟨(R Z984 u84 84),Z6806,(R Z984 u84 84),(R Z984 u84 84)⟩,(R Z2048 u111 111),Z3884,(R Z5297 u127 127)⟩,⟨⟨Z1178,(R Z7421 u122 122),Z1178,Z1178⟩,(R u113 Z2520 113),(R Z4434 u90 90),Z5456⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5697 u127 127),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1487,Z3176,(R Z4978 u127 127)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6414,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z1742,Z3671,Z5215⟩,⟨⟨Z1050,Z6852,Z1050,Z1050⟩,(R (R (R Z2202 u108 108) u110 110) u122 122),(R Z4105 u120 120),(R (R Z5338 u84 84) u126 126)⟩,⟨⟨Z1197,(R Z7480 u116 116),Z1197,Z1197⟩,(R u113 Z2613 113),(R Z4516 u96 96),(R Z5486 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5493 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1203,Z7504,Z1203,Z1203⟩,Z2647,(R Z4560 u96 96)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z5709 u96 96),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,Z1499,(R Z3184 u64 64),(R Z4983 u90 90)⟩,⟨⟨(R u109 Z659 109),(R Z6442 u122 122),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1779,Z3684,(R Z5222 u90 90)⟩,⟨⟨Z1072,(R Z6875 u116 116),Z1072,Z1072⟩,(R u43 Z2222 43),(R Z4114 u126 126),(R (R Z5353 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5543 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1220 8),Z7608,(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2746,(R Z4692 u127 127)⟩,⟨⟨(R Z347 u72 72),(R Z5761 u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1532,Z3397,Z5005⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z6618,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,(R u104 Z1876 104),Z3794,(R (R Z5246 u90 90) u127 127)⟩,⟨⟨Z1110,Z7191,Z1110,Z1110⟩,(R u109 Z2324 109),(R Z4240 u120 120),(R (R Z5406 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5611 u90 90) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1314,(R Z7683 u122 122),Z1314,Z1314⟩,(R (R Z2834 u120 120) u127 127),(R Z4935 u126 126)⟩,⟨⟨(R Z485 u14 14),Z5817,(R Z485 u14 14),(R Z485 u14 14)⟩,Z1583,Z3517,(R Z5028 u127 127)⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z6785,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,(R u104 (R u70 Z1982 70) 104),Z3873,(R Z5269 u96 96)⟩,⟨⟨Z1154,Z7399,Z1154,Z1154⟩,(R u113 Z2507 113),(R Z4362 u126 126),(R (R Z5433 u90 90) u96 96)⟩⟩,⟨⟨⟨Z176,(R Z5664 u96 96),Z176,Z176⟩,(R u92 Z1391 92),(R Z2970 u60 60),(R Z4965 u127 127)⟩,⟨⟨(R u107 Z556 107),Z6182,(R u107 Z556 107),(R u107 Z556 107)⟩,(R (R Z1621 u96 96) u127 127),Z3616,(R (R Z5195 u84 84) u90 90)⟩,⟨⟨Z993,Z6820,Z993,Z993⟩,(R (R u104 (R Z2098 u72 72) 104) u120 120),Z4056,(R (R Z5312 u126 126) u127 127)⟩,⟨⟨Z1183,Z7435,Z1183,Z1183⟩,(R u49 Z2529 49),(R (R Z4462 u90 90) u126 126),(R Z5467 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5508 u126 126) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u8 Z1207 8),Z7531,(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u49 Z2688 49),(R (R Z4574 u96 96) u120 120)⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z5715 u96 96) u126 126),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,Z1514,(R Z3236 u64 64),(R (R Z4990 u90 90) u127 127)⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z6474 u116 116),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,(R u107 Z1815 107),Z3708,(R Z5231 u120 120)⟩,⟨⟨Z1091,Z7095,Z1091,Z1091⟩,(R u107 Z2234 107),(R Z4120 u127 127),(R (R Z5363 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5550 u96 96) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),Z7653,(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,Z2754,(R Z4921 u84 84)⟩,⟨⟨(R Z351 u72 72),(R (R Z5767 u96 96) u127 127),(R Z351 u72 72),(R Z351 u72 72)⟩,(R (R (R Z1567 u90 90) u96 96) u126 126),Z3467,(R Z5012 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6690,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z1931 109),Z3823,Z5250⟩,⟨⟨(R u70 Z1129 70),Z7229,(R u70 Z1129 70),(R u70 Z1129 70)⟩,(R u45 Z2334 45),(R Z4252 u127 127),(R (R (R Z5417 u84 84) u126 126) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5623 u90 90) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1324,Z7769,Z1324,Z1324⟩,Z2841,(R Z4944 u84 84)⟩,⟨⟨(R u78 Z498 78),(R (R Z5833 u120 120) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,Z1587,Z3543,(R Z5034 u126 126)⟩,⟨⟨Z941,Z6793,Z941,Z941⟩,(R Z2017 u40 40),Z3877,(R (R Z5275 u96 96) u126 126)⟩,⟨⟨Z1164,Z7408,Z1164,Z1164⟩,(R u113 Z2511 113),(R Z4382 u96 96),(R Z5444 u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5670 u96 96) u126 126),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1398,(R u45 Z3115 45),(R Z4969 u96 96)⟩,⟨⟨(R u16 Z576 16),Z6314,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u16 Z1633 16),Z3633,(R (R Z5207 u84 84) u127 127)⟩,⟨⟨Z1001,Z6825,Z1001,Z1001⟩,(R u109 (R u107 Z2140 107) 109),Z4074,(R (R Z5323 u84 84) u120 120)⟩,⟨⟨Z1187,Z7454,Z1187,Z1187⟩,(R u113 Z2554 113),(R Z4474 u96 96),Z5474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5522 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1211 8),(R Z7558 u116 116),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u113 Z2713 113),(R (R Z4586 u96 96) u127 127)⟩,⟨⟨(R u8 Z310 8),(R (R Z5748 u120 120) u126 126),(R u8 Z310 8),(R u8 Z310 8)⟩,Z1519,Z3324,Z4994⟩,⟨⟨(R u16 Z732 16),Z6502,(R u16 Z732 16),(R u16 Z732 16)⟩,(R u107 Z1830 107),Z3719,(R Z5236 u90 90)⟩,⟨⟨Z1096,(R Z7116 u122 122),Z1096,Z1096⟩,(R u43 Z2246 43),Z4206,(R (R Z5376 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z5588 u90 90) u96 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1258,(R Z7658 u122 122),Z1258,Z1258⟩,(R (R Z2782 u120 120) u126 126),Z4925⟩,⟨⟨(R (R u8 (R Z376 u6 6) 8) u40 40),(R (R Z5773 u96 96) u127 127),(R (R u8 (R Z376 u6 6) 8) u40 40),(R (R u8 (R Z376 u6 6) 8) u40 40)⟩,Z1575,Z3493,(R (R Z5017 u96 96) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6739,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1964 u40 40),Z3829,(R Z5256 u126 126)⟩,⟨⟨(R u70 Z1137 70),Z7240,(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u45 (R u43 Z2394 43) 45),(R (R Z4310 u84 84) u127 127),Z5422⟩⟩,⟨⟨⟨Z139,(R (R Z5641 u90 90) u126 126),Z139,Z139⟩,⟨Z1360,Z7778,Z1360,Z1360⟩,(R (R Z2864 u40 40) u64 64),Z4954⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1591,Z3572,(R Z5041 u127 127)⟩,⟨⟨Z979,(R Z6801 u116 116),Z979,Z979⟩,(R u104 Z2026 104),Z3881,(R Z5290 u126 126)⟩,⟨⟨Z1175,Z7416,Z1175,Z1175⟩,(R u113 Z2517 113),(R Z4422 u90 90),(R Z5452 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5689 u120 120),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1466,(R u109 Z3150 109),Z4973⟩,⟨⟨(R u92 Z605 92),Z6366,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u113 (R u65 Z1720 65) 113),Z3654,(R Z5212 u96 96)⟩,⟨⟨(R Z1011 u28 28),Z6848,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z2177,Z4086,(R (R Z5330 u84 84) u96 96)⟩,⟨⟨Z1194,(R Z7463 u116 116),Z1194,Z1194⟩,(R u49 Z2576 49),(R Z4500 u120 120),Z5481⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5538 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1216,Z7574,Z1216,Z1216⟩,(R u113 Z2720 113),(R Z4646 u127 127)⟩,⟨⟨Z343,(R Z5754 u96 96),Z343,Z343⟩,Z1524,Z3357,(R Z5001 u127 127)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6590,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R Z1862 u40 40),Z3763,(R Z5240 u90 90)⟩,⟨⟨Z1102,Z7149,Z1102,Z1102⟩,(R u45 Z2309 45),(R Z4216 u96 96),(R (R Z5388 u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5606 u90 90) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1305 u90 90),Z7669,(R Z1305 u90 90),(R Z1305 u90 90)⟩,Z2795,Z4929⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5784 u96 96) u120 120) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1579,Z3501,Z5022⟩,⟨⟨Z894,Z6779,Z894,Z894⟩,(R (R Z1969 u6 6) u40 40),Z3854,(R Z5264 u120 120)⟩,⟨⟨Z1143,(R Z7263 u122 122),Z1143,Z1143⟩,(R u49 Z2495 49),Z4348,(R Z5427 u120 120)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5659 u120 120),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1385 u28 28),Z7800,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2937 113),Z4959⟩,⟨⟨(R u107 Z547 107),Z5998,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1612,Z3596,(R (R Z5052 u120 120) u126 126)⟩,⟨⟨(R Z985 u84 84),Z6809,(R Z985 u84 84),(R Z985 u84 84)⟩,(R u104 Z2076 104),Z3885,(R Z5299 u120 120)⟩,⟨⟨Z1179,Z7425,Z1179,Z1179⟩,(R u113 Z2521 113),(R Z4438 u90 90),(R Z5462 u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5703 u120 120) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1488,(R Z3179 u64 64),(R Z4979 u90 90)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6422,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1754,Z3672,Z5216⟩,⟨⟨Z1064,Z6853,Z1064,Z1064⟩,(R (R Z2203 u108 108) u110 110),(R Z4106 u120 120),(R (R Z5339 u84 84) u127 127)⟩,⟨⟨Z1198,Z7489,Z1198,Z1198⟩,(R u113 Z2614 113),(R Z4550 u127 127),(R Z5487 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16607 ok16607)
