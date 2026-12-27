import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s19259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102260219002910) (lf 57349) (lf 57349)) (node (lf 66524816023577) (lf 139646433230924) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449976939) (lf 1071950177185005610) (lf 7449976939) (lf 7449976939)) (lf 3506553)) (node (node (lf 13892706443) (lf 900812289551695912) (lf 13892706443) (lf 13892706443)) (node (lf 55530505183301) (lf 1044909887320457224) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507057856721) (lf 140751447654460) (lf 132507057856721) (lf 132507057856721)) (lf 131954482479150)) (node (node (lf 31338833174565) (lf 837769591886659638) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535523156041) (lf 855780690384781324) (lf 44535523156041) (lf 44535523156041)) (lf 1711436585663037500) (lf 13087014988)) (node (node (lf 26941189349391) (lf 1080966173472718906) (lf 26941189349391) (lf 26941189349391)) (node (lf 1925349) (lf 6494019616045590200356) (lf 1925349) (lf 1925349)) (lf 3424567) (lf 102259682131992))) (node (node (node (lf 1409359877) (lf 1117002666804314142) (lf 1409359877) (lf 1409359877)) (node (lf 12550815914) (lf 936823495659749384) (lf 12550815914) (lf 12550815914)) (node (lf 15906717924) (lf 855780690384879664) (lf 15906717924) (lf 15906717924)) (lf 107213658325027)) (node (node (lf 1243006692703223812) (lf 900819985864507438) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 13490512007) (lf 8707908112678497615880) (lf 13490512007) (lf 13490512007)) (node (lf 2007157) (lf 1153035866970128452) (lf 2007157) (lf 2007157)) (lf 102258876825635)) (node (node (lf 57728186064937) (lf 900819987475267638) (lf 57728186064937) (lf 57728186064937)) (node (lf 696403) (lf 104457765879820) (lf 696403) (lf 696403)) (lf 3162371) (lf 8322285603)) (node (node (lf 4362477609) (lf 131948912148544) (lf 4362477609) (lf 4362477609)) (node (lf 7315693637) (lf 828752495416639524) (lf 7315693637) (lf 7315693637)) (lf 3195205) (lf 927851479636181016))) (node (node (node (lf 11208417415) (lf 139646433460254) (lf 11208417415) (lf 11208417415)) (node (lf 34638576148527) (lf 738665109706276872) (lf 34638576148527) (lf 34638576148527)) (node (lf 132507192090831) (lf 8560226095687728234544) (lf 132507192090831) (lf 132507192090831)) (lf 139651063988248)) (node (node (lf 2080595987) (lf 5100797998) (lf 2080595987) (lf 2080595987)) (node (lf 7969930299079227113608) (lf 129749619998732) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8523800631) (lf 5100797987)) (node (node (lf 128105521225897) (lf 9150666024534118629430) (lf 128105521225897) (lf 128105521225897)) (node (lf 2023623) (lf 1062977062656868364) (lf 2023623) (lf 2023623)) (lf 3244301) (lf 109955994861592)) (node (node (lf 16443187365) (lf 131949717749824) (lf 16443187365) (lf 16443187365)) (node (lf 7449927719) (lf 1153051257985663012) (lf 7449927719) (lf 7449927719)) (lf 3359063) (lf 8322285592))) (node (node (node (lf 1138699) (lf 9150404808059149271080) (lf 1138699) (lf 1138699)) (node (lf 35738356260921) (lf 1153014972222357512) (lf 35738356260921) (lf 35738356260921)) (node (lf 62129722695761) (lf 8707746009480191049784) (lf 62129722695761) (lf 62129722695761)) (lf 13087244318)) (node (node (lf 10773348921001831055364) (lf 5637767214) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 936839987327189004) (lf 1695823) (lf 1695823)) (lf 141303956283625) (lf 109964249628744)) (node (node (lf 2885984269) (lf 900822188377571386) (lf 2885984269) (lf 2885984269)) (node (lf 679963) (lf 8707908115977032499214) (lf 679963) (lf 679963)) (lf 3473695) (lf 6442827800)) (node (node (lf 105015777091751) (lf 109959485063240) (lf 105015777091751) (lf 105015777091751)) (node (lf 136905372803303) (lf 792726996932493354) (lf 136905372803303) (lf 136905372803303)) (lf 3309929) (lf 109955994992670)))) (node (node (node (node (lf 1138821) (lf 102262903357470) (lf 1138821) (lf 1138821)) (node (lf 16711622839) (lf 113258019946574) (lf 16711622839) (lf 16711622839)) (node (lf 1941613) (lf 7674728333653995716650) (lf 1941613) (lf 1941613)) (lf 3375485)) (node (node (lf 1450127) (lf 92367298854952) (lf 1450127) (lf 1450127)) (node (lf 97926681115943859833552900) (lf 7231979435594699227144) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507057660081) (lf 1071986461069115452) (lf 132507057660081) (lf 132507057660081)) (lf 139651063988270)) (node (node (lf 26940786663433) (lf 900819985864589366) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192783) (lf 1062946276330831884) (lf 62128917192783) (lf 62128917192783)) (lf 14093884496544365527102) (lf 139651063988300)) (node (node (lf 61026184060943) (lf 1144016568390221882) (lf 61026184060943) (lf 61026184060943)) (node (lf 1892547) (lf 7674611236765148987428) (lf 1892547) (lf 1892547)) (lf 3359035) (lf 102262903357464))) (node (node (node (lf 4630618117) (lf 6443073566) (lf 4630618117) (lf 4630618117)) (node (lf 8389140541) (lf 828737101985054728) (lf 8389140541) (lf 8389140541)) (node (lf 62129856897071) (lf 1062946276330930224) (lf 62129856897071) (lf 62129856897071)) (lf 102265520603160)) (node (node (lf 1237015) (lf 1080963973643681838) (lf 1237015) (lf 1237015)) (node (lf 57729796874309) (lf 747675606019325964) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727329300565) (lf 8707908152260916215888) (lf 68727329300565) (lf 68727329300565)) (lf 102261024309283)) (node (node (lf 97318121824421) (lf 100062001201206) (lf 97318121824421) (lf 97318121824421)) (node (lf 12544308436063486623764) (lf 129749620326412) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3227907) (lf 139651063988320)) (node (node (lf 16174686377) (lf 113255335444544) (lf 16174686377) (lf 16174686377)) (node (lf 15906709733) (lf 855774093315112996) (lf 15906709733) (lf 15906709733)) (lf 3424585) (lf 109959484866584))) (node (node (node (lf 40134926082057) (lf 92364077383720) (lf 40134926082057) (lf 40134926082057)) (node (lf 69823216705583) (lf 8707601867903835865096) (lf 69823216705583) (lf 69823216705583)) (node (lf 140203773485263) (lf 8781695110963702595632) (lf 140203773485263) (lf 140203773485263)) (lf 107214597963806)) (node (node (lf 10551960982613777399830) (lf 131948912050222) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560262142083443753096) (lf 828752495148040204) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16712130791) (lf 13086916672)) (node (node (lf 3959808043) (lf 927843783054721082) (lf 3959808043) (lf 3959808043)) (node (lf 1777753) (lf 140753326931980) (lf 1777753) (lf 1777753)) (lf 3293455) (lf 92362064068632)) (node (node (lf 16376021156) (lf 109957605851208) (lf 16376021156) (lf 16376021156)) (node (lf 16040911015) (lf 828753594928267302) (lf 16040911015) (lf 16040911015)) (lf 3375457) (lf 92362064068638))) (node (node (node (lf 11476787339) (lf 837761894768394280) (lf 11476787339) (lf 11476787339)) (node (lf 11806208975238779568176) (lf 7231916385199915925512) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13577312605488510992464) (lf 1153051259327840312) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 819747495654899752)) (node (node (lf 30239724216359) (lf 139646433067054) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465414) (lf 828755793682972684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9445854497302812360888) (lf 109956800512067)) (node (node (lf 7315218445) (lf 1116994970222952506) (lf 7315218445) (lf 7315218445)) (node (lf 12765696389844098957338) (lf 140748897206292) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3309861) (lf 837769590141796376)) (node (node (lf 9076653869361651925142) (lf 9372026963314640552008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904835899561) (lf 8560081977201117233194) (lf 136904835899561) (lf 136904835899561)) (lf 3342703) (lf 8321875998)))) (node (node (node (node (lf 1204359) (lf 6442975262) (lf 1204359) (lf 1204359)) (node (lf 1531963) (lf 131949717749844) (lf 1531963) (lf 1531963)) (node (lf 8389533805) (lf 8707800044979138199594) (lf 8389533805) (lf 8389533805)) (lf 3539325)) (node (node (lf 1712265) (lf 1144006672785244200) (lf 1712265) (lf 1712265)) (node (lf 1026930679425286276) (lf 7674728314962298044424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141303419117745) (lf 140753863868476) (lf 141303419117745) (lf 141303419117745)) (lf 900819991971561526)) (node (node (lf 57727112241161) (lf 100062001102902) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192777) (lf 1044932977064558604) (lf 62128917192777) (lf 62128917192777)) (lf 140754603131118) (lf 113262784905294)) (node (node (lf 61026049777679) (lf 109957605818432) (lf 61026049777679) (lf 61026049777679)) (node (lf 1990819) (lf 6789194542823244169252) (lf 1990819) (lf 1990819)) (lf 3375425) (lf 113254932676632))) (node (node (node (lf 13221798021) (lf 131948912214046) (lf 13221798021) (lf 13221798021)) (node (lf 35738356244511) (lf 1044909887320064008) (lf 35738356244511) (lf 35738356244511)) (node (lf 69826438324303) (lf 7231979457584931782704) (lf 69826438324303) (lf 69826438324303)) (lf 109962102112280)) (node (node (lf 3691241495) (lf 900822184887795758) (lf 3691241495) (lf 3691241495)) (node (lf 57729796874249) (lf 78069352218636) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712114419) (lf 1153055658985029712) (lf 16712114419) (lf 16712114419)) (lf 1080971125435793466)) (node (node (lf 97318121824393) (lf 927841587118587958) (lf 97318121824393) (lf 97318121824393)) (node (lf 778263) (lf 1062953972912341004) (lf 778263) (lf 778263)) (lf 3449251) (lf 131954482577520)) (node (node (lf 11289920815357025861650) (lf 6443139136) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16443613413) (lf 1062939679261163556) (lf 16443613413) (lf 16443613413)) (lf 3359055) (lf 8322121752))) (node (node (node (lf 79791760605869319544422404) (lf 92367298609192) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 69823216672799) (lf 8707610875103090622472) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144045712696983758) (lf 1062947375842558002) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 109964249595934)) (node (node (lf 319523) (lf 927851479636181038) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 936838887815544844) (lf 59928820162629) (lf 59928820162629)) (lf 17114783975) (lf 131948912074816)) (node (node (lf 128654337392778) (lf 1116994970222854202) (lf 128654337392778) (lf 128654337392778)) (node (lf 5973385241) (lf 8707610878401625505806) (lf 5973385241) (lf 5973385241)) (lf 3277077) (lf 900812289282998296)) (node (node (lf 34638441930791) (lf 927851480844189768) (lf 34638441930791) (lf 34638441930791)) (node (lf 57731273269289) (lf 1153029267886997542) (lf 57731273269289) (lf 57731273269289)) (lf 3490145) (lf 900812289282998302))) (node (node (node (lf 1207006482449645572) (lf 900812289283194920) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1441187618913452080) (lf 7674647250169005228040) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141303419363565) (lf 140750239547452) (lf 141303419363565) (lf 141303419363565)) (lf 107214597963822)) (node (node (lf 127005875314855) (lf 139646433132590) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644899552838074382) (lf 936842186350477324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 9445854496202495295672) (lf 1080973869248479299)) (node (node (lf 4094042125) (lf 927843786141843514) (lf 4094042125) (lf 4094042125)) (node (lf 778271) (lf 104457765879828) (lf 778271) (lf 778271)) (lf 3326247) (lf 100061195714584)) (node (node (lf 35737953558569) (lf 6443139148) (lf 35737953558569) (lf 35737953558569)) (node (lf 136904835670185) (lf 828755793951522858) (lf 136904835670185) (lf 136904835670185)) (lf 3178869) (lf 900819985864507422)))) (node (node (node (node (lf 1597587) (lf 927851479636181022) (lf 1597587) (lf 1597587)) (node (lf 105015911276715) (lf 139646433460320) (lf 105015911276715) (lf 105015911276715)) (node (lf 131957302051044) (lf 8707664940288851722288) (lf 131957302051044) (lf 131957302051044)) (lf 3441023)) (node (node (lf 3422724115) (lf 1116985074887098408) (lf 3422724115) (lf 3422724115)) (node (lf 4899528711) (lf 8707800026287440527368) (lf 4899528711) (lf 4899528711)) (node (lf 9445818464106941382832) (lf 8560226103384309628990) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 107214598307894)) (node (node (lf 31338833158153) (lf 1144014369366474806) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027448521) (lf 1044936275599491084) (lf 14027448521) (lf 14027448521)) (lf 141304358969585) (lf 13087244372)) (node (node (lf 4362477615) (lf 1144024264971190336) (lf 4362477615) (lf 4362477615)) (node (lf 7852597349) (lf 7674638258362913259556) (lf 7852597349) (lf 7852597349)) (lf 3506497) (lf 136347495432216))) (node (node (node (lf 2617368583) (lf 139646433230878) (lf 2617368583) (lf 2617368583)) (node (lf 69823350956087) (lf 7674485120582419595272) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826438094895) (lf 7674728336952530599984) (lf 69826438094895) (lf 69826438094895)) (lf 13087014936)) (node (node (lf 31337759285257) (lf 1116994970222805038) (lf 31337759285257) (lf 31337759285257)) (node (lf 99135754527527676485861384) (lf 93461307097100) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8121147447) (lf 107214866972730)) (node (node (lf 128104984289445) (lf 1080963973644025910) (lf 128104984289445) (lf 128104984289445)) (node (lf 103367511432038938879508502) (lf 140750642249740) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3211529) (lf 1144050657881211000)) (node (node (lf 16308986035) (lf 136347495694400) (lf 16308986035) (lf 16308986035)) (node (lf 16443547813) (lf 8560226089090658467876) (lf 16443547813) (lf 16443547813)) (lf 3211601) (lf 131948912214040))) (node (node (node (lf 13490004103) (lf 7600878305864728363048) (lf 13490004103) (lf 13490004103)) (node (lf 139650796044470) (lf 765686707470549000) (lf 139650796044470) (lf 139650796044470)) (node (lf 62129856946225) (lf 8707718987882426777656) (lf 62129856946225) (lf 62129856946225)) (lf 13087014942)) (node (node (lf 1368227) (lf 1117002666804314158) (lf 1368227) (lf 1368227)) (node (lf 12249124497688531386436) (lf 140748494503948) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 13872496543863466033208) (lf 10939760704)) (node (node (lf 4094042155) (lf 900822185693216826) (lf 4094042155) (lf 4094042155)) (node (lf 8120901705) (lf 8707655914397899292686) (lf 8120901705) (lf 8120901705)) (lf 3490073) (lf 102258474074136)) (node (node (lf 93696104730989123407855654) (lf 9371873840927309676616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66527500509225) (lf 1153049059096592422) (lf 66527500509225) (lf 66527500509225)) (lf 3195235) (lf 1144006672784883742))) (node (node (node (lf 25840603750407) (lf 92365419708456) (lf 25840603750407) (lf 25840603750407)) (node (lf 1614019) (lf 8707691939896383438856) (lf 1614019) (lf 1614019)) (node (lf 141303419363537) (lf 140750642249788) (lf 141303419363537) (lf 141303419363537)) (lf 109964249595950)) (node (node (lf 8486322021408760414342) (lf 131949717749806) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130855844044942) (lf 1098971775351734284) (lf 130855844044942) (lf 130855844044942)) (lf 68727329366077) (lf 1144024269602144328)) (node (node (lf 7315365925) (lf 1080966172667281466) (lf 7315365925) (lf 7315365925)) (node (lf 193520556818512) (lf 747687702123823140) (lf 193520556818512) (lf 193520556818512)) (lf 3162419) (lf 100063880069144)) (node (node (lf 66524279136297) (lf 139646433132620) (lf 66524279136297) (lf 66524279136297)) (node (lf 9150634525732254580904) (lf 882798990016872490) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375481) (lf 1144014369366392862))))) (node (node (node (node (node (lf 155655) (lf 102261024309278) (lf 155655) (lf 155655)) (node (lf 66524279021593) (lf 1117024657037197388) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040960235) (lf 1098971775351881770) (lf 16040960235) (lf 16040960235)) (lf 3539321)) (node (node (lf 113259295359110) (lf 7600959370658021179432) (lf 113259295359110) (lf 113259295359110)) (node (lf 46734412128261) (lf 1062924286098374664) (lf 46734412128261) (lf 46734412128261)) (node (lf 132507057856689) (lf 1062977062656868412) (lf 132507057856689) (lf 132507057856689)) (lf 136352529055790)) (node (node (lf 22542605918217) (lf 837769592691966006) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412365) (lf 882802288551657484) (lf 53331750412365) (lf 53331750412365)) (lf 2089087) (lf 131954482479180)) (node (node (lf 26941189316623) (lf 9372026955618059157562) (lf 26941189316623) (lf 26941189316623)) (node (lf 1876163) (lf 6789167521225479897124) (lf 1876163) (lf 1876163)) (lf 3506487) (lf 102260219002904))) (node (node (node (lf 2483101701) (lf 109959484866590) (lf 2483101701) (lf 2483101701)) (node (lf 4362575931) (lf 738665108095467528) (lf 4362575931) (lf 4362575931)) (node (lf 16108069092) (lf 882802288551755824) (lf 16108069092) (lf 16108069092)) (lf 13086605347)) (node (node (lf 10182981044251920580612) (lf 100060658843694) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1646665) (lf 1153051256106614792) (lf 1646665) (lf 1646665)) (node (lf 68727597867123) (lf 8707908145663846449220) (lf 68727597867123) (lf 68727597867123)) (lf 102265520652346)) (node (node (lf 57727649128457) (lf 900819989354315830) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135043605) (lf 107756703416332) (lf 64327135043605) (lf 64327135043605)) (lf 3187075) (lf 10939760736)) (node (node (lf 7583703081) (lf 136347495530560) (lf 7583703081) (lf 7583703081)) (node (lf 7852564549) (lf 8560118002699601379364) (lf 7852564549) (lf 7852564549)) (lf 3227973) (lf 109956800512024))) (node (node (node (lf 13356032135) (lf 819747494782418984) (lf 13356032135) (lf 13356032135)) (node (lf 34638576148511) (lf 7231862342004387381256) (lf 34638576148511) (lf 34638576148511)) (node (lf 140203907735783) (lf 8707800048277673082928) (lf 140203907735783) (lf 140203907735783)) (lf 107213658325022)) (node (node (lf 2080595979) (lf 113254932676654) (lf 2080595979) (lf 2080595979)) (node (lf 8560226109437932765320) (lf 747687700647411724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7986798647) (lf 13086851136)) (node (node (lf 8560118009301034123400) (lf 1080963974449463350) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630359) (lf 1099005860212703244) (lf 1630359) (lf 1630359)) (lf 3162383) (lf 6442696728)) (node (node (lf 12349489316) (lf 1144046255204073536) (lf 12349489316) (lf 12349489316)) (node (lf 6912794663) (lf 792724797909237798) (lf 6912794663) (lf 6912794663)) (lf 3424599) (lf 139646433230872))) (node (node (node (lf 1006739467) (lf 819747499480105000) (lf 1006739467) (lf 1006739467)) (node (lf 35738356260913) (lf 6789194527430081380360) (lf 35738356260913) (lf 35738356260913)) (node (lf 62129722695729) (lf 8560226100085774745656) (lf 62129722695729) (lf 62129722695729)) (lf 139651063988254)) (node (node (lf 15369314469) (lf 6443073582) (lf 15369314469) (lf 15369314469)) (node (lf 61028331806735) (lf 1044926379994693644) (lf 61028331806735) (lf 61028331806735)) (lf 141303956283577) (lf 927851485340483656)) (node (node (lf 7315218469) (lf 9371846811632964010042) (lf 7315218469) (lf 7315218469)) (node (lf 1007691) (lf 8781713106670514438158) (lf 1007691) (lf 1007691)) (lf 3490079) (lf 131948911902744)) (node (node (lf 105015642841255) (lf 1144024264971386952) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904835915977) (lf 7010555475006696325162) (lf 136904835915977) (lf 136904835915977)) (lf 3342697) (lf 5637521438)))) (node (node (node (node (lf 1204357) (lf 1144016568389681182) (lf 1204357) (lf 1204357)) (node (lf 136901614297257) (lf 1144027563506499662) (lf 136901614297257) (lf 136901614297257)) (node (lf 68727060930661) (lf 8560172049193664806954) (lf 68727060930661) (lf 68727060930661)) (lf 3391869)) (node (node (lf 1712271) (lf 8855364989270316662824) (lf 1712271) (lf 1712271)) (node (lf 125357748953282) (lf 7674701293364533772296) (lf 125357748953282) (lf 125357748953282)) (node (lf 141303419314385) (lf 1099008059235991612) (lf 141303419314385) (lf 141303419314385)) (lf 100059853537315)) (node (node (lf 57727649128487) (lf 100060658925622) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750395977) (lf 1071953475719790604) (lf 53331750395977) (lf 53331750395977)) (lf 14093884494345342271550) (lf 113262784577614)) (node (node (lf 25841409253391) (lf 109956263641152) (lf 25841409253391) (lf 25841409253391)) (node (lf 1990891) (lf 8707628904894762926116) (lf 1990891) (lf 1990891)) (lf 3391803) (lf 1144016568389681176))) (node (node (node (lf 4630683653) (lf 131948912148510) (lf 4630683653) (lf 4630683653)) (node (lf 1564735) (lf 74770817318920) (lf 1564735) (lf 1564735)) (node (lf 69826572574799) (lf 1071953475719888944) (lf 69826572574799) (lf 69826572574799)) (lf 4295254040)) (node (node (lf 2080579607) (lf 100063880069166) (lf 2080579607) (lf 2080579607)) (node (lf 44535120437257) (lf 765690004797243404) (lf 44535120437257) (lf 44535120437257)) (node (lf 13724918087124272316500) (lf 8781695128555888640080) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 102265520914490)) (node (node (lf 101716168335525) (lf 1080963973643862070) (lf 101716168335525) (lf 101716168335525)) (node (lf 729159) (lf 130849266171916) (lf 729159) (lf 729159)) (lf 3260675) (lf 1117024657037197347)) (node (node (lf 16107577512) (lf 113256140750912) (lf 16107577512) (lf 16107577512)) (node (lf 16443580645) (lf 882795691481989156) (lf 16443580645) (lf 16443580645)) (lf 3539273) (lf 1144024264971190296))) (node (node (node (lf 9740061028098481635332) (lf 927833887449923624) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 69823216705567) (lf 1153011673687425032) (lf 69823216705567) (lf 69823216705567)) (node (lf 140203773452495) (lf 8781713125362212110384) (lf 140203773452495) (lf 140203773452495)) (lf 107214866432030)) (node (node (lf 10551960982613777399822) (lf 8322023470) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302231115) (lf 90163980304396) (lf 5302231115) (lf 5302231115)) (lf 16712130743) (lf 10939531328)) (node (node (lf 90068884532267569981440010) (lf 102260219052090) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510288981) (lf 738668408241160206) (lf 6510288981) (lf 6510288981)) (lf 3326223) (lf 819747494782369816)) (node (node (lf 16376070308) (lf 1080973869248512072) (lf 16376070308) (lf 16376070308)) (node (lf 16577781927) (lf 1044926379994873894) (lf 16577781927) (lf 16577781927)) (lf 3408225) (lf 819747494782369822))) (node (node (node (lf 11409670283) (lf 837761895305265192) (lf 11409670283) (lf 11409670283)) (node (lf 1441187619047702584) (lf 7674638242969750470664) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13577312605488510795824) (lf 882809985133166652) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 900827139132686376)) (node (node (lf 30239724199943) (lf 113258019799086) (lf 30239724199943) (lf 30239724199943)) (node (lf 100948774286038799349235726) (lf 93462515236876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9445854497302812229816) (lf 109964249694280)) (node (node (lf 4094042149) (lf 102262903504954) (lf 4094042149) (lf 4094042149)) (node (lf 794719) (lf 96761050169364) (lf 794719) (lf 794719)) (lf 3162407) (lf 100059853537304)) (node (node (lf 9076626847213796245654) (lf 1117002667073142856) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136905372803273) (lf 8707655929791062081578) (lf 136905372803273) (lf 136905372803273)) (lf 3457393) (lf 139646432821278)))) (node (node (node (node (lf 1597575) (lf 131948912050206) (lf 1597575) (lf 1597575)) (node (lf 33539064487979) (lf 1144046255204073556) (lf 33539064487979) (lf 33539064487979)) (node (lf 7584194637) (lf 8707908131370195288106) (lf 7584194637) (lf 7584194637)) (lf 3359103)) (node (node (lf 14027202697) (lf 1116985074618466344) (lf 14027202697) (lf 14027202697)) (node (lf 125357547602052) (lf 8707745983091911983112) (lf 125357547602052) (lf 125357547602052)) (node (lf 9445818464107210014928) (lf 7674728344649111994430) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 107214598144054)) (node (node (lf 31339370061861) (lf 1080963973643763766) (lf 31339370061861) (lf 31339370061861)) (node (lf 12396716465226540220488) (lf 101159096745996) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 140754603131070) (lf 1144027568137027662)) (node (node (lf 61027123585039) (lf 1080973869248479296) (lf 61027123585039) (lf 61027123585039)) (node (lf 8929278100447367282850) (lf 792723698397610020) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193) (lf 5637668888))) (node (node (node (lf 1006706695) (lf 131948912312350) (lf 1006706695) (lf 1006706695)) (node (lf 69823350956091) (lf 1062924286097981448) (lf 69823350956091) (lf 69823350956091)) (node (lf 69826438324271) (lf 8707718983484380266544) (lf 69826438324271) (lf 69826438324271)) (lf 109964249595928)) (node (node (lf 12282159251) (lf 102259682132014) (lf 12282159251) (lf 12282159251)) (node (lf 99135754527527676485877828) (lf 1044913185854963724) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712114405) (lf 8781713156148537688168) (lf 16712114405) (lf 16712114405)) (lf 102262903357475)) (node (node (lf 128104984289447) (lf 100062001266742) (lf 128104984289447) (lf 128104984289447)) (node (lf 974919) (lf 936856480001851404) (lf 974919) (lf 974919)) (lf 3514795) (lf 1144046255204073539)) (node (node (lf 12550856883) (lf 131948912214080) (lf 12550856883) (lf 12550856883)) (node (lf 15906676933) (lf 1071946878650122276) (lf 15906676933) (lf 15906676933)) (lf 3440975) (lf 139646433067032))) (node (node (node (lf 9740205152083657170950) (lf 1144006672784932904) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 69823216607263) (lf 1153012773199069192) (lf 69823216607263) (lf 69823216607263)) (node (lf 1974385) (lf 1044936275599523896) (lf 1974385) (lf 1974385)) (lf 13086851102)) (node (node (lf 352291) (lf 109956800512046) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 1044925280483049484) (lf 44535388872717) (lf 44535388872717)) (lf 17114783927) (lf 131954482479168)) (node (node (lf 1053944578863022218) (lf 102262903406650) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510288969) (lf 765690006005432334) (lf 6510288969) (lf 6510288969)) (lf 3375385) (lf 92365419511832)) (node (node (lf 31339772698647) (lf 8855365006862502707272) (lf 31339772698647) (lf 31339772698647)) (node (lf 66528037642313) (lf 8560226090190170095654) (lf 66528037642313) (lf 66528037642313)) (lf 3514795) (lf 92365419511838))) (node (node (node (lf 1171471) (lf 92364077531176) (lf 1171471) (lf 1171471)) (node (lf 1597507) (lf 828737102253850632) (lf 1597507) (lf 1597507)) (node (lf 132507192107185) (lf 936856480001851452) (lf 132507192107185) (lf 132507192107185)) (lf 107214866432046)) (node (node (lf 819747502366670982) (lf 131948912312366) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 131405666967695) (lf 1044928579017981964) (lf 131405666967695) (lf 131405666967695)) (lf 8523849851) (lf 1117002671837872200)) (node (node (lf 7315365937) (lf 1080966172667183162) (lf 7315365937) (lf 7315365937)) (node (lf 1585320401457315920) (lf 129749620326420) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457321) (lf 100062001020952)) (node (node (lf 35737953558553) (lf 131948912214092) (lf 35737953558553) (lf 35737953558553)) (node (lf 9150666052579048063176) (lf 8560118005998136262698) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195253) (lf 100062001020958)))) (node (node (node (node (lf 7158066364012550996100) (lf 109956800512030) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104466155454634) (lf 1117024657305698416) (lf 104466155454634) (lf 104466155454634)) (node (lf 131957302051044) (lf 828759092486406192) (lf 131957302051044) (lf 131957302051044)) (lf 3473791)) (node (node (lf 11946606739) (lf 1144006672785571880) (lf 11946606739) (lf 11946606739)) (node (lf 6912860231) (lf 8781587002582412951560) (lf 6912860231) (lf 6912860231)) (node (lf 8255348851) (lf 8707800055974254477374) (lf 8255348851) (lf 8255348851)) (lf 107214598537270)) (node (node (lf 57728185999397) (lf 900819986133090358) (lf 57728185999397) (lf 57728185999397)) (node (lf 16174948559) (lf 1062950674377408524) (lf 16174948559) (lf 16174948559)) (lf 17249059064) (lf 139651063988308)) (node (node (lf 7583703087) (lf 113254932774976) (lf 7583703087) (lf 7583703087)) (node (lf 7047258181) (lf 8560081973902582349860) (lf 7047258181) (lf 7047258181)) (lf 3522881) (lf 8322023448))) (node (node (node (lf 4765048839) (lf 1117024657037197342) (lf 4765048839) (lf 4765048839)) (node (lf 35738356146207) (lf 936823494652624904) (lf 35738356146207) (lf 35738356146207)) (node (lf 110620845065368920025317422) (lf 8560172052492199690288) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 131954482479128)) (node (node (lf 10330573011789929414664) (lf 102262903357486) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 114912455598217) (lf 96760244633612) (lf 114912455598217) (lf 114912455598217)) (lf 8523800691) (lf 109955995140131)) (node (node (lf 101716168319113) (lf 1116992771199860790) (lf 101716168319113) (lf 101716168319113)) (node (lf 1777863) (lf 1044949469739221004) (lf 1777863) (lf 1777863)) (lf 3293449) (lf 100059182252056)) (node (node (lf 8929061901273685835922) (lf 8322285632) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15369543845) (lf 8707800041680603316260) (lf 15369543845) (lf 15369543845)) (lf 3293521) (lf 8322187288))) (node (node (node (lf 13490004101) (lf 819747496795750440) (lf 13490004101) (lf 13490004101)) (node (lf 139650796044470) (lf 7231889363602151653384) (lf 139650796044470) (lf 139650796044470)) (node (lf 62129856913489) (lf 1153025970560024632) (lf 62129856913489) (lf 62129856913489)) (lf 131954482479134)) (node (node (lf 1400995) (lf 109959484866606) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531386380) (lf 792724797103849484) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 13872496543862660726840) (lf 8322048064)) (node (node (lf 3288686605) (lf 900822186498523194) (lf 3288686605) (lf 3288686605)) (node (lf 5973286937) (lf 882783596854083598) (lf 5973286937) (lf 5973286937)) (lf 3522841) (lf 4295344152)) (node (node (lf 93696104730989123407855638) (lf 1080973869248577608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 108807751488355205487820840) (lf 8781713119864653971494) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309923) (lf 100059182383134))) (node (node (node (lf 43432789794823) (lf 1080956277062369320) (lf 43432789794823) (lf 43432789794823)) (node (lf 1630403) (lf 855758700152324104) (lf 1630403) (lf 1630403)) (node (lf 141303419363505) (lf 1044949469739221052) (lf 141303419363505) (lf 141303419363505)) (lf 13086851118)) (node (node (lf 1035927981061849222) (lf 1144050653250650158) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071971074416623758) (lf 140748897206284) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1711436586065756268) (lf 113262784528460)) (node (node (lf 7315169293) (lf 1116994970223116346) (lf 7315169293) (lf 7315169293)) (node (lf 942183) (lf 7674593222366639472676) (lf 942183) (lf 942183)) (lf 3195187) (lf 1144014369366392856)) (node (node (lf 66524279136281) (lf 131948912312396) (lf 66524279136281) (lf 66524279136281)) (node (lf 9150666052579047833768) (lf 936842186350624810) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408249) (lf 102258876825630))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080966172666970142) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11511308765289750265880) (lf 136347764326476) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15906726059) (lf 140748897353770) (lf 15906726059) (lf 15906726059)) (lf 3187075)) (node (node (lf 1171593) (lf 92365419806760) (lf 1171593) (lf 1171593)) (node (lf 97926681079912863791333380) (lf 1071931485487333384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141303419347153) (lf 1071984262045827132) (lf 141303419347153) (lf 141303419347153)) (lf 10939760686)) (node (node (lf 57727112241189) (lf 837769594571014198) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434573) (lf 936845484885409804) (lf 62127843434573) (lf 62127843434573)) (lf 14093884496544902529118) (lf 136352529055820)) (node (node (lf 61026184060967) (lf 1116994970491748410) (lf 61026184060967) (lf 61026184060967)) (node (lf 1925351) (lf 765702100633337892) (lf 1925351) (lf 1925351)) (lf 3178809) (lf 102261024309272))) (node (node (node (lf 4630585349) (lf 1144024264971190302) (lf 4630585349) (lf 4630585349)) (node (lf 68723839311931) (lf 765686706262343688) (lf 68723839311931) (lf 68723839311931)) (node (lf 1957999) (lf 936845484885508144) (lf 1957999) (lf 1957999)) (lf 13086474264)) (node (node (lf 1243039678052057092) (lf 100061195714606) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 57729259987013) (lf 1153055654153191432) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727329415253) (lf 1153051260133146692) (lf 68727329415253) (lf 68727329415253)) (lf 107214866579514)) (node (node (lf 57728185999369) (lf 9371846809433940754486) (lf 57728185999369) (lf 57728185999369)) (node (lf 12544308436063486623812) (lf 114354578489356) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3195139) (lf 8322285635)) (node (node (lf 7583834161) (lf 8322121792) (lf 7583834161) (lf 7583834161)) (node (lf 7852564517) (lf 8707691955289546227748) (lf 7852564517) (lf 7852564517)) (lf 3260741) (lf 109957605818392))) (node (node (node (lf 1122313) (lf 92363272077352) (lf 1122313) (lf 1122313)) (node (lf 69823216705591) (lf 7674584199774221926408) (lf 69823216705591) (lf 69823216705591)) (node (lf 132507192058063) (lf 8781587024572645507120) (lf 132507192058063) (lf 132507192058063)) (lf 13086605342)) (node (node (lf 3959676955) (lf 5637668910) (lf 3959676955) (lf 3959676955)) (node (lf 8560262138234951729288) (lf 765702099425329164) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16712130803) (lf 113262784528448)) (node (node (lf 8560118009301034107016) (lf 900822184887844922) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 2023575) (lf 140753058463756) (lf 2023575) (lf 2023575)) (lf 3211535) (lf 131948911771672)) (node (node (lf 134152768077988) (lf 136347764326464) (lf 134152768077988) (lf 134152768077988)) (node (lf 16040927463) (lf 8707655927592038826022) (lf 16040927463) (lf 16040927463)) (lf 3391835) (lf 131949717749784))) (node (node (node (lf 2885787659) (lf 9371765736944066543656) (lf 2885787659) (lf 2885787659)) (node (lf 35738356228145) (lf 792708305234821128) (lf 35738356228145) (lf 35738356228145)) (node (lf 62129722499121) (lf 8707800052675719594040) (lf 62129722499121) (lf 62129722499121)) (lf 107213658374184)) (node (node (lf 1026913085091496068) (lf 131948912148526) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 61028197556239) (lf 1071947978161569804) (lf 61028197556239) (lf 61028197556239)) (lf 141303956185273) (lf 927851487487967304)) (node (node (lf 4093992973) (lf 102260219150394) (lf 4093992973) (lf 4093992973)) (node (lf 614427) (lf 792726996127137812) (lf 614427) (lf 614427)) (lf 3522847) (lf 8321875992)) (node (node (lf 7010591510958326464662) (lf 9150666034429723279432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904835915945) (lf 7231916403891613597738) (lf 136904835915945) (lf 136904835915945)) (lf 3162479) (lf 6442827806)))) (node (node (node (node (lf 1597573) (lf 109955995140126) (lf 1597573) (lf 1597573)) (node (lf 16711622825) (lf 136347495694420) (lf 16711622825) (lf 16711622825)) (node (lf 7584194661) (lf 1153029268155433002) (lf 7584194661) (lf 7584194661)) (lf 3416479)) (node (node (lf 14027202703) (lf 927833890537193512) (lf 14027202703) (lf 14027202703)) (node (lf 109964384813188) (lf 8560145008904202862600) (lf 109964384813188) (lf 109964384813188)) (node (lf 141303419314353) (lf 140753326932028) (lf 141303419314353) (lf 141303419314353)) (lf 100066497396790)) (node (node (lf 31338833174537) (lf 927841584031465526) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843418185) (lf 1098975073886666764) (lf 62127843418185) (lf 62127843418185)) (lf 115457101795695841518534718) (lf 113262784675918)) (node (node (lf 61026049810471) (lf 927851479636181056) (lf 61026049810471) (lf 61026049810471)) (node (lf 1925315) (lf 8781415881189735350308) (lf 1925315) (lf 1925315)) (lf 3522875) (lf 109955995140120))) (node (node (node (lf 11074084997) (lf 8322121758) (lf 11074084997) (lf 11074084997)) (node (lf 35738356244535) (lf 882780298318807048) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826572574767) (lf 1098975073886765104) (lf 69826572574767) (lf 69826572574767)) (lf 4496818200)) (node (node (lf 3691192343) (lf 1144014369366392878) (lf 3691192343) (lf 3691192343)) (node (lf 57730333745221) (lf 792711602964119564) (lf 57730333745221) (lf 57730333745221)) (node (lf 13724936101522781798484) (lf 8781713142954398154832) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 102261024383034)) (node (node (lf 92919941079177) (lf 100063880249398) (lf 92919941079177) (lf 92919941079177)) (node (lf 974937) (lf 134148203708428) (lf 974937) (lf 974937)) (lf 3285391) (lf 1117024657037197379)) (node (node (lf 1466419) (lf 1080977167783411776) (lf 1466419) (lf 1466419)) (node (lf 15638241477) (lf 936838887815741476) (lf 15638241477) (lf 15638241477)) (lf 3375437) (lf 5637767192))) (node (node (node (lf 9740205143286557491204) (lf 92365419561000) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34638307647519) (lf 747672308961034248) (lf 34638307647519) (lf 34638307647519)) (node (lf 1144046262788374758) (lf 9003074054247129382960) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 13086752798)) (node (node (lf 10551960982613777367054) (lf 139646432968750) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7181279307) (lf 855774093314916364) (lf 7181279307) (lf 7181279307)) (lf 17114783987) (lf 13087014976)) (node (node (lf 102266058326154) (lf 102261024358458) (lf 102266058326154) (lf 102266058326154)) (node (lf 5973385289) (lf 8707601871202370748430) (lf 5973385289) (lf 5973385289)) (lf 3178773) (lf 837761893560287256)) (node (node (lf 1499191) (lf 109959484899400) (lf 1499191) (lf 1499191)) (node (lf 15503777959) (lf 1062940778772791334) (lf 15503777959) (lf 15503777959)) (lf 3440993) (lf 837761893560287262))) (node (node (node (lf 5167489035) (lf 837761896110571560) (lf 5167489035) (lf 5167489035)) (node (lf 1441187619047702576) (lf 8560081958509419560968) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13577312605488242360368) (lf 1062953972912341052) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 107213658619944)) (node (node (lf 88859811084653856798556166) (lf 6443139118) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 855777391849848844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9187586568371679461560) (lf 109964249792584)) (node (node (lf 3288637453) (lf 927843784262795322) (lf 3288637453) (lf 3288637453)) (node (lf 778319) (lf 855780690384781332) (lf 778319) (lf 778319)) (lf 3211559) (lf 900819985864507416)) (node (node (lf 9076653869361651826838) (lf 1144024264971616328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136905372803241) (lf 9002803834970951778346) (lf 136905372803241) (lf 136905372803241)) (lf 3482023) (lf 837769590141796382)))) (node (node (node (node (lf 1204363) (lf 8322023454) (lf 1204363) (lf 1204363)) (node (lf 94905178124558541550665754) (lf 131949717749856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68726792429645) (lf 1153051258388316202) (lf 68726792429645) (lf 68726792429645)) (lf 3383707)) (node (node (lf 1712305) (lf 92367299018792) (lf 1712305) (lf 1712305)) (node (lf 1630279) (lf 8781532959386884407304) (lf 1630279) (lf 1630279)) (node (lf 8892402629997261095088) (lf 8560172060188781084734) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 927848737836482614)) (node (node (lf 26940786647049) (lf 1116992771199598646) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078771788) (lf 882806686598234124) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 140754603065534) (lf 131954482479188)) (node (node (lf 1450033) (lf 1117002666804314176) (lf 1450033) (lf 1450033)) (node (lf 1876069) (lf 7010555471708161441828) (lf 1876069) (lf 1876069)) (lf 3440961) (lf 6442975256))) (node (node (node (lf 2617319431) (lf 136347495694366) (lf 2617319431) (lf 2617319431)) (node (lf 35738356211759) (lf 140746615259144) (lf 35738356211759) (lf 35738356211759)) (node (lf 69826438291535) (lf 9002866888664269963312) (lf 69826438291535) (lf 69826438291535)) (lf 13086851096)) (node (node (lf 12282159239) (lf 102260219002926) (lf 12282159239) (lf 12282159239)) (node (lf 99135164195684672269221896) (lf 1062927584632881164) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136355885498596) (lf 1153051262549065832) (lf 136355885498596) (lf 136355885498596)) (lf 102265521143866)) (node (node (lf 101716705222821) (lf 100063880314934) (lf 101716705222821) (lf 101716705222821)) (node (lf 581655) (lf 1044942872669356044) (lf 581655) (lf 581655)) (lf 3547567) (lf 1144046259834699888)) (node (node (lf 12282388627) (lf 139646433132608) (lf 12282388627) (lf 12282388627)) (node (lf 15906676901) (lf 140748494700580) (lf 15906676901) (lf 15906676901)) (lf 3457359) (lf 113256140750872))) (node (node (node (lf 9740205152083657170948) (lf 819747495453573160) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 140200551866551) (lf 6494019600652427411464) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129856946281) (lf 1062950674377441336) (lf 62129856946281) (lf 62129856946281)) (lf 113262784528414)) (node (node (lf 417827) (lf 109957605818414) (lf 417827) (lf 417827)) (node (lf 59928820162573) (lf 1062939679260966924) (lf 59928820162573) (lf 59928820162573)) (lf 2039929) (lf 136352529055808)) (node (node (lf 1053944578863022218) (lf 1144016568389730362) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8120967257) (lf 792711603769704462) (lf 8120967257) (lf 8120967257)) (lf 3424537) (lf 1116985074618007576)) (node (node (lf 65424767508519) (lf 9150512912042392404040) (lf 65424767508519) (lf 65424767508519)) (node (lf 66528037642281) (lf 8707800042780114944038) (lf 66528037642281) (lf 66528037642281)) (lf 3539297) (lf 1080956277062172702))) (node (node (node (lf 25840603750411) (lf 927833887450071080) (lf 25840603750411) (lf 25840603750411)) (node (lf 565315) (lf 7674674271766769500168) (lf 565315) (lf 565315)) (node (lf 141303419363561) (lf 1044942872669356092) (lf 141303419363561) (lf 141303419363561)) (lf 13086752814)) (node (node (lf 1035927981128999074) (lf 8322285614) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130855844044998) (lf 1062942977795899404) (lf 130855844044998) (lf 130855844044998)) (lf 8389615675) (lf 1144024264971190307)) (node (node (lf 7315267597) (lf 102262903570490) (lf 7315267597) (lf 7315267597)) (node (lf 1585320401457315920) (lf 17180360724) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195179) (lf 1080963973643681816)) (node (node (lf 66524816023607) (lf 136347495596108) (lf 66524816023607) (lf 66524816023607)) (node (lf 9150666052579048063144) (lf 8707691958588081111082) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277173) (lf 1080963973643681822)))) (node (node (node (node (lf 1089541) (lf 109957605818398) (lf 1089541) (lf 1089541)) (node (lf 12752216242) (lf 9372063014101892137072) (lf 12752216242) (lf 12752216242)) (node (lf 131957302051044) (lf 8560118009296671146032) (lf 131957302051044) (lf 131957302051044)) (lf 3506559)) (node (node (lf 46730922074131) (lf 837769590141796398) (lf 46730922074131) (lf 46730922074131)) (node (lf 13893181639) (lf 9002947931467330224136) (lf 13893181639) (lf 13893181639)) (node (lf 7852679219) (lf 1153035866567475262) (lf 7852679219) (lf 7852679219)) (lf 1144014369366392867)) (node (node (lf 57727112224777) (lf 7600959378354602573878) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948553) (lf 1071957873766367244) (lf 16174948553) (lf 16174948553)) (lf 17249059056) (lf 131954482479200)) (node (node (lf 35737416622121) (lf 5637767232) (lf 35737416622121) (lf 35737416622121)) (node (lf 7047258149) (lf 8707655926492527198244) (lf 7047258149) (lf 7047258149)) (lf 3547567) (lf 139646432968728))) (node (node (node (lf 11208302727) (lf 131949717749790) (lf 11208302727) (lf 11208302727)) (node (lf 69823350956079) (lf 6493992579054663139336) (lf 69823350956079) (lf 69823350956079)) (node (lf 110621361574202983892762670) (lf 8707746005082144538672) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 136352529055768)) (node (node (lf 10330573028832560988180) (lf 1144016568389681198) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 128106595131529) (lf 4026695692) (lf 128106595131529) (lf 128106595131529)) (lf 7986896951) (lf 109955995164736)) (node (node (lf 128105521160357) (lf 100063880413238) (lf 128105521160357) (lf 128105521160357)) (node (lf 2023641) (lf 1062963868517138444) (lf 2023641) (lf 2023641)) (lf 3326217) (lf 102258473943064)) (node (node (lf 12416606373) (lf 139646433230912) (lf 12416606373) (lf 12416606373)) (node (lf 7449944167) (lf 8707908128071660404772) (lf 7449944167) (lf 7449944167)) (lf 3375445) (lf 131948912312344))) (node (node (node (lf 13490266249) (lf 819747497601056808) (lf 13490266249) (lf 13490266249)) (node (lf 17047216314) (lf 7674611221371986198536) (lf 17047216314) (lf 17047216314)) (node (lf 62129856913457) (lf 7674728341350577111096) (lf 62129856913457) (lf 62129856913457)) (lf 136352529055774)) (node (node (lf 1466531) (lf 1144024264971190318) (lf 1466531) (lf 1466531)) (node (lf 12249124496039062568972) (lf 828753594659684364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 13872496542763149099064) (lf 13087244352)) (node (node (lf 7315267627) (lf 8855337977568157040698) (lf 7315267627) (lf 7315267627)) (node (lf 8120901657) (lf 1062927584633257998) (lf 8120901657) (lf 8120901657)) (lf 3359007) (lf 109955994992664)) (node (node (lf 93696104730989123407757334) (lf 109959484964936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 108807456308923179341512744) (lf 1153051258119880742) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178857) (lf 102258474074142))) (node (node (node (lf 43433863667727) (lf 1116985074618204200) (lf 43433863667727) (lf 43433863667727)) (node (lf 1613893) (lf 882780298319200264) (lf 1613893) (lf 1613893)) (node (lf 132507191877809) (lf 1062963868517138492) (lf 132507191877809) (lf 132507191877809)) (lf 113262784528430)) (node (node (lf 1384489) (lf 139646433460270) (lf 1384489) (lf 1384489)) (node (lf 130855776862350) (lf 828759092217905164) (lf 130855776862350) (lf 130855776862350)) (lf 1711436586065756220) (lf 6443073571)) (node (node (lf 7315365901) (lf 102262903668794) (lf 7315365901) (lf 7315365901)) (node (lf 106994141370981130044981282) (lf 8707610890496253411364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309875) (lf 102258876825624)) (node (node (lf 35737953443865) (lf 136347495694412) (lf 35737953443865) (lf 35737953443865)) (node (lf 9150666052578913616040) (lf 1044928579018129450) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424633) (lf 900822184887795742))))) (node (node (node (node (node (lf 1106053) (lf 1116994970222805022) (lf 1106053) (lf 1106053)) (node (lf 12416639145) (lf 139646433460300) (lf 12416639145) (lf 12416639145)) (node (lf 16040943787) (lf 8707718980185845383210) (lf 16040943787) (lf 16040943787)) (lf 3219847)) (node (node (lf 11879440521) (lf 1080956277062467624) (lf 11879440521) (lf 11879440521)) (node (lf 97926681115941660810297348) (lf 140746615652360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141303419347121) (lf 140753058463804) (lf 141303419347121) (lf 141303419347121)) (lf 13087244334)) (node (node (lf 31339370061863) (lf 9371783759039157452854) (lf 31339370061863) (lf 31339370061863)) (node (lf 53331750412361) (lf 1044931877552914444) (lf 53331750412361) (lf 53331750412361)) (lf 14093884496544902398014) (lf 13087244364)) (node (node (lf 34637904994319) (lf 9372062984415078187066) (lf 34637904994319) (lf 34637904994319)) (node (lf 1990887) (lf 7010528450110397169700) (lf 1990887) (lf 1990887)) (lf 3211577) (lf 1116994970222805016))) (node (node (node (lf 2483134469) (lf 5637767198) (lf 2483134469) (lf 2483134469)) (node (lf 8389107771) (lf 792708304429219848) (lf 8389107771) (lf 8389107771)) (node (lf 62129856929839) (lf 1044931877553012784) (lf 62129856929839) (lf 62129856929839)) (lf 13086605336)) (node (node (lf 1243039678253408260) (lf 100062001020974) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 57729259986953) (lf 738668406630367244) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727597867093) (lf 1153055658179723332) (lf 68727597867093) (lf 68727597867093)) (lf 927848738104918074)) (node (node (lf 89462576903014139050622984) (lf 100061195894838) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12544182333624451366932) (lf 127550328635404) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3219847) (lf 13087244384)) (node (node (lf 62126769446953) (lf 139646433067072) (lf 62126769446953) (lf 62126769446953)) (node (lf 6778560549) (lf 1153022670682914852) (lf 6778560549) (lf 6778560549)) (lf 3342661) (lf 1117002666804314136))) (node (node (node (lf 40133852209157) (lf 900812289283047464) (lf 40133852209157) (lf 40133852209157)) (node (lf 34638576082975) (lf 8560027915313891016712) (lf 34638576082975) (lf 34638576082975)) (node (lf 140203907735759) (lf 8707908134668730171440) (lf 140203907735759) (lf 140203907735759)) (lf 100066497314846)) (node (node (lf 10551960965571011592206) (lf 6442975278) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560262142083443769480) (lf 792723697592205324) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17114800375) (lf 5637668899)) (node (node (lf 1400875) (lf 102259682181178) (lf 1400875) (lf 1400875)) (node (lf 135254427353238) (lf 1099008059235991564) (lf 135254427353238) (lf 135254427353238)) (lf 3244303) (lf 8321744920)) (node (node (lf 16376070322) (lf 139646433460288) (lf 16376070322) (lf 16376070322)) (node (lf 15638257831) (lf 1153018272770555942) (lf 15638257831) (lf 15638257831)) (lf 3318163) (lf 139646433460248))) (node (node (node (lf 2885804043) (lf 837761893963087912) (lf 2885804043) (lf 2885804043)) (node (lf 35738222010417) (lf 7010555456314998652936) (lf 35738222010417) (lf 35738222010417)) (node (lf 62129454063665) (lf 1153035866164822072) (lf 62129454063665) (lf 62129454063665)) (lf 819747494782369827)) (node (node (lf 1368103) (lf 8322121774) (lf 1368103) (lf 1368103)) (node (lf 61028197523471) (lf 792726996127137804) (lf 61028197523471) (lf 61028197523471)) (lf 9445854497302812360920) (lf 109956800512035)) (node (node (lf 7315365931) (lf 1080966172667117626) (lf 7315365931) (lf 7315365931)) (node (lf 1007643) (lf 93462515236884) (lf 1007643) (lf 1007643)) (lf 3195173) (lf 139646432821272)) (node (node (lf 9076653869361651925158) (lf 1080973870054113352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136905372803301) (lf 7674638261661448142890) (lf 136905372803301) (lf 136905372803301)) (lf 3285391) (lf 131948911902750)))) (node (node (node (node (lf 1138823) (lf 5100797982) (lf 1138823) (lf 1138823)) (node (lf 136351858475176) (lf 8322285652) (lf 136351858475176) (lf 136351858475176)) (node (lf 68727060930637) (lf 8560226092389193351210) (lf 68727060930637) (lf 68727060930637)) (lf 3506557)) (node (node (lf 1450121) (lf 1080956277062533160) (lf 1450121) (lf 1450121)) (node (lf 1026930679425286276) (lf 8707718961494147710984) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789224625) (lf 140753461166140) (lf 132506789224625) (lf 132506789224625)) (lf 100060054945846)) (node (node (lf 57728185999399) (lf 100061195796534) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192781) (lf 140749299908620) (lf 62128917192781) (lf 62128917192781)) (lf 141304358887615) (lf 1117005970372755534)) (node (node (lf 34637770711055) (lf 109956800512064) (lf 34637770711055) (lf 34637770711055)) (node (lf 1990851) (lf 1153014974101405732) (lf 1990851) (lf 1990851)) (lf 3350935) (lf 5100797976))) (node (node (node (lf 13221568645) (lf 6443139102) (lf 13221568645) (lf 13221568645)) (node (lf 35738356244527) (lf 936823494652559368) (lf 35738356244527) (lf 35738356244527)) (node (lf 62129856700463) (lf 140749300006960) (lf 62129856700463) (lf 62129856700463)) (lf 13086752792)) (node (node (lf 2080563219) (lf 102258876825646) (lf 2080563219) (lf 2080563219)) (node (lf 57729259970569) (lf 828740400519954444) (lf 57729259970569) (lf 57729259970569)) (node (lf 13724936103172250566740) (lf 1153051260938453072) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 107214866743354)) (node (node (lf 128104447402149) (lf 927841585239539766) (lf 128104447402149) (lf 128104447402149)) (node (lf 729111) (lf 17180360716) (lf 729111) (lf 729111)) (lf 3293443) (lf 1117024662070427760)) (node (node (lf 11289920813158002606098) (lf 1144027563506122816) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15638241445) (lf 1044925280483246116) (lf 15638241445) (lf 15638241445)) (lf 3391821) (lf 6443073560))) (node (node (node (lf 9740205152082650513412) (lf 1080956277062221864) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 69823216672815) (lf 7674593206973476683784) (lf 69823216672815) (lf 69823216672815)) (node (lf 1080995317913796814) (lf 1153051258790969392) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 109962102112286)) (node (node (lf 303139) (lf 109956263641134) (lf 303139) (lf 303139)) (node (lf 59928551710789) (lf 882795691481792524) (lf 59928551710789) (lf 59928551710789)) (lf 16577880247) (lf 131948912050211)) (node (node (lf 128655344099490) (lf 1080966172667019322) (lf 128655344099490) (lf 128655344099490)) (node (lf 8120901717) (lf 7674593210272011567118) (lf 8120901717) (lf 8120901717)) (lf 3195157) (lf 92363272028184)) (node (node (lf 31339772796967) (lf 1144024264971223112) (lf 31339772796967) (lf 31339772796967)) (node (lf 1908841) (lf 140748628918310) (lf 1908841) (lf 1908841)) (lf 3473761) (lf 92363272028190))) (node (node (node (lf 5167489029) (lf 837761897989619752) (lf 5167489029) (lf 5167489029)) (node (lf 1441187619047669808) (lf 8707655911099364409352) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 13577312604388730732592) (lf 1098982770468175932) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1144021519011135528)) (node (node (lf 88859811120682653817520134) (lf 8322187310) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 882798990016725004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9445854497302006923448) (lf 1080973869248479267)) (node (node (lf 7315267621) (lf 9150512904345811009594) (lf 7315267621) (lf 7315267621)) (node (lf 1040479) (lf 1062946276330831892) (lf 1040479) (lf 1040479)) (lf 3309863) (lf 100060658843672)) (node (node (lf 1515577) (lf 113255335444556) (lf 1515577) (lf 1515577)) (node (lf 132506789159081) (lf 1153018273038991402) (lf 132506789159081) (lf 132506789159081)) (lf 3506545) (lf 100059853537310)))) (node (node (node (node (lf 1597579) (lf 139646432968734) (lf 1597579) (lf 1597579)) (node (lf 94905178124558541550600218) (lf 136347764326496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389501005) (lf 1153055656434892842) (lf 8389501005) (lf 8389501005)) (lf 3408255)) (node (node (lf 114361021612168) (lf 9150666016837537234984) (lf 114361021612168) (lf 114361021612168)) (node (lf 5302198343) (lf 8560226073697495678984) (lf 5302198343) (lf 5302198343)) (node (lf 9445818464107209818288) (lf 8707746012778725933118) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 100066497658934)) (node (node (lf 57727649128485) (lf 100063880151094) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178595529) (lf 936849882931986444) (lf 132505178595529) (lf 132505178595529)) (lf 140204243271870) (lf 136352529055828)) (node (node (lf 3288719401) (lf 109959484866624) (lf 3288719401) (lf 3288719401)) (node (lf 7315726437) (lf 7231916400593078714404) (lf 7315726437) (lf 7315726437)) (lf 3473729) (lf 131948912050200))) (node (node (node (lf 4764803079) (lf 8322285598) (lf 4764803079) (lf 4764803079)) (node (lf 35738356211743) (lf 639585917903945736) (lf 35738356211743) (lf 35738356211743)) (node (lf 69826438291503) (lf 1153025970023153712) (lf 69826438291503) (lf 69826438291503)) (lf 113262784528408)) (node (node (lf 100065692762246) (lf 102261024309294) (lf 100065692762246) (lf 100065692762246)) (node (lf 99135754527527676485877768) (lf 1071934784021839884) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8523817079) (lf 1153055660864077932) (lf 8523817079) (lf 8523817079)) (lf 102262903431226)) (node (node (lf 97318121808009) (lf 1144014369366638646) (lf 97318121808009) (lf 97318121808009)) (node (lf 974871) (lf 1062957271447273484) (lf 974871) (lf 974871)) (lf 3178761) (lf 136352529088632)) (node (node (lf 16308953267) (lf 131948912312384) (lf 16308953267) (lf 16308953267)) (node (lf 16443547845) (lf 8707718976887310499876) (lf 16443547845) (lf 16443547845)) (lf 3490127) (lf 113258019799064))) (node (node (node (lf 11342520455) (lf 819747496258879528) (lf 11342520455) (lf 11342520455)) (node (lf 12819316918) (lf 6789167505832317108232) (lf 12819316918) (lf 12819316918)) (node (lf 62129856946257) (lf 140749836877880) (lf 62129856946257) (lf 62129856946257)) (lf 13086916638)) (node (node (lf 1351843) (lf 1080973869248479278) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 1071946878649925644) (lf 59928551661581) (lf 59928551661581)) (lf 66528306077753) (lf 8322023459)) (node (node (lf 3288686629) (lf 7600959380553625829434) (lf 3288686629) (lf 3288686629)) (node (lf 6510288921) (lf 7674638246268285353998) (lf 6510288921) (lf 6510288921)) (lf 3473689) (lf 100059182383128)) (node (node (lf 93694038668630720082395158) (lf 927851482723237960) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62129453998121) (lf 8707908129171172032550) (lf 62129453998121) (lf 62129453998121)) (lf 3162467) (lf 92367298560030))) (node (node (node (lf 43432789794827) (lf 92364614402088) (lf 43432789794827) (lf 43432789794827)) (node (lf 581699) (lf 8560117987306438590472) (lf 581699) (lf 581699)) (node (lf 132507192074417) (lf 1062957271447273532) (lf 132507192074417) (lf 132507192074417)) (lf 109955995164718)) (node (node (lf 1035920284480454790) (lf 139646433230894) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114363102445710) (lf 1071950177184858124) (lf 114363102445710) (lf 114363102445710)) (lf 8523833403) (lf 1144024264971190339)) (node (node (lf 4093943821) (lf 1144016568389894202) (lf 4093943821) (lf 4093943821)) (node (lf 193520556818520) (lf 6789149506826970382372) (lf 193520556818520) (lf 193520556818520)) (lf 3457325) (lf 1116992771199516696)) (node (node (lf 31339772715033) (lf 8322187340) (lf 31339772715033) (lf 31339772715033)) (node (lf 8855486620552901755048) (lf 855777391849996330) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3252619) (lf 100063880069150)))) (node (node (node (node (lf 872488965) (lf 1080973869248479262) (lf 872488965) (lf 872488965)) (node (lf 12752216234) (lf 936823494854443016) (lf 12752216234) (lf 12752216234)) (node (lf 16108069098) (lf 8707691961886615994416) (lf 16108069098) (lf 16108069098)) (lf 3539327)) (node (node (lf 46730922074117) (lf 100059853537326) (lf 46730922074117) (lf 46730922074117)) (node (lf 15503794375) (lf 1153035862943596552) (lf 15503794375) (lf 15503794375)) (node (lf 135256306770098) (lf 8707800059272789360708) (lf 135256306770098) (lf 135256306770098)) (lf 1144014369366499382)) (node (node (lf 31339370061833) (lf 900819986669961270) (lf 31339370061833) (lf 31339370061833)) (node (lf 131955422773448) (lf 140749836845068) (lf 131955422773448) (lf 131955422773448)) (lf 17249009904) (lf 136352529055840)) (node (node (lf 62126769446959) (lf 6443073600) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852630117) (lf 1153018272636338212) (lf 7852630117) (lf 7852630117)) (lf 3178821) (lf 109956263641112))) (node (node (node (lf 11208351879) (lf 1144046255204073502) (lf 11208351879) (lf 11208351879)) (node (lf 69823350956063) (lf 6789140484234552836104) (lf 69823350956063) (lf 69823350956063)) (node (lf 140203907735787) (lf 9002893910262034235440) (lf 140203907735787) (lf 140203907735787)) (lf 13087244312)) (node (node (lf 10330573028832560988168) (lf 109955995140142) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8560262142083443769540) (lf 127550328307724) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8523800679) (lf 109964249595968)) (node (node (lf 128104447385737) (lf 1144014369366736950) (lf 128104447385737) (lf 128104447385737)) (node (lf 1777815) (lf 140751447654412) (lf 1777815) (lf 1777815)) (lf 3195149) (lf 4295213080)) (node (node (lf 16443138213) (lf 1117024657037197376) (lf 16443138213) (lf 16443138213)) (node (lf 7047274535) (lf 1153049058962374692) (lf 7047274535) (lf 7047274535)) (lf 3391829) (lf 136347495694360))) (node (node (node (lf 900812293645844612) (lf 8855256902879259574312) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 17047216310) (lf 8560054936911655288840) (lf 17047216310) (lf 17047216310)) (node (lf 62129856716849) (lf 8560172056890246201400) (lf 62129856716849) (lf 62129856716849)) (lf 10939760670)) (node (node (lf 1351717) (lf 113254932774958) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531337228) (lf 91263491948556) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 141303956300021) (lf 139651063988288)) (node (node (lf 4093992997) (lf 9150485882748046737466) (lf 4093992997) (lf 4093992997)) (node (lf 16711885001) (lf 140747018305550) (lf 16711885001) (lf 16711885001)) (lf 3408159) (lf 5637521432)) (node (node (lf 101717107957927) (lf 1144024264971288648) (lf 101717107957927) (lf 101717107957927)) (node (lf 108807751456828358694338600) (lf 6789194546121779052586) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211625) (lf 4295344158))) (node (node (node (lf 9961593105863866925062) (lf 1144006672785080360) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 46734412161093) (lf 936823494652952584) (lf 46734412161093) (lf 46734412161093)) (node (lf 141303419347177) (lf 1071971067906097212) (lf 141303419347177) (lf 141303419347177)) (lf 13087014958)) (node (node (lf 26940786663461) (lf 837769590544482358) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712209) (lf 96761050169356) (lf 1712209) (lf 1712209)) (lf 1711436586065690684) (lf 6443073603)) (node (node (lf 11068532865974057336844) (lf 1144016568389992506) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 1892581) (lf 1153012775078117412) (lf 1892581) (lf 1892581)) (lf 3359031) (lf 900822184887795736)) (node (node (lf 66524816023593) (lf 8322285644) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925227) (lf 1062942977796046890) (lf 1925227) (lf 1925227)) (lf 3449251) (lf 102259682131998))))))
set_option maxRecDepth 524288 in
private def p19259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9fc1924d238c2a15fa690cce30bf1170630a85c10671134626684d10725347e674826e99cf0d9c66d459b8b3a166a2e8c5d1044a339a68ec61b0b6b17b42da4cff86e2094467f4d1b8a0e33941bb4cf186de094c678437386a60c441b94d1984fe0b6268bc31b05f534562798cda9a1b0cd405d4cff89e6343465d45d38b22166430a85d30aba174467f80c899b3336405585d5019215962ce85649a27076c2c0c5ff0b0134462e685558bfe1552687c40f196d132626484c5072528e630a8a389a1b16e466d45f38be60322673cce704d5342e306860b09fd34262cc85d30ba20dda2eec5dd0c25341e22382f499df33bc2ae45638ac6339c1364d0586d616442e4860904da0de423284fe9a07174c2e84cc9999202f2680c0ab15350f861f383e099ff0cbc1bb4cfd896212cc1c94cfb833e09ba67cc1b3043533de27a822509f933d60d9821c99e710fc221839299e310b42844ced86de33b2677c6150b9128e61b78a3899db0ddc2e48615147315743098a38949f0dbc5274ceb997a09ac674c5d119cf174c2cc4ce58b92338e30a861299c30dbc26082390a0d33762e48cbc99b70dbc26082510a0d33661ab837699ab141c30986150b2209aa527c5b3149e182c196860d0b960dda54fc5b709f92a76306860a95370dc411880c501912a46190834b065229c66668cbc949f0dbc27985b30a0e28ee305860d0c2d28e606483370a0d16de2db860a87c3131c1f08393087e1442510c5d30ac5287e26c85f58ba2174c30045f384d617962ae85dd8c2a16422d9c4f309f915ae100835d017d0f36027856b0c0a14da1e5c3cd07960d1a2d2c40708991616269851289e303641e684f08ab318042e985588af30ea420e457586be0d1a2b6c405029d156e26384ec8a7f121c28f4535878e04cc152453189960d7c1f884ec8a5b01a40a84527820a293a1c3c003148a29fc0bb8a2e837709d41918286802303741c2838b01f600440dd401581ba003c00a80fb070e06ea278c04301f113a6274833d09e1106e201841a8a4b181c29f45218a420012291c525000912b61da841a8007000c5358a7f02e228ba24dc6050af110f605f85350ab50a4e13c829287fb0f141fb428984ea0a2425682ad8b4a179c2fa42a5807e03da0eac6050ad5074e1e284e107e9000e00181d114ba28bc0b28a7e83a304a406b818d01ca0dfc1c08a70831b001c00480f7070a05420a5c40502a1000e0018cdb14fd000e53f8003153a0ee40a58cdf14ba0594517414b890e2a7a00ec5790c0a1612001ca4f000629fc00e8cdd152d007600e8a7514fe03441df810f03a213e454c8a9f076a121c20d83ff0806101454d8a5d031a022451c806719aa15b42938575044e052a0e8c01d14ea043c1df84d7073228ec2ee83df054617cc25785f10a4615ac00e8a7509ae0e6451d810f077e17741ef82a30be612bc2fa852d0b4a0f6c0ea81d303a20a445488a3b054617cc00e8a75021e0e645108a1f04ea09f401582ad054a0a2419c85c30a6216cc30c83fd08262a621fec5e50bae114c1df839901a228841da841d07fe100c202837d153629741fe849b19aa141c21e82cb05d517ce1918a91052309e401883bb0521177600e8a7509ae0e6451d85df0a4e17cc257832315220b2613c803107760a4a001ca4f01a228ec00e8a7519c203f409c8a970732135c1df800306462a4413c803107760a4415183df19b21772001ca4f19c204e454b83bf003a29d426b839901fa28ec6718a9104f200c41dd800307be0a8c148400381a217742ef85230a4e15ac2a782c90002000a671cce102722a5c1df801d14ea135c1cc80fd01a228ec0158ce308a60f6c2ee85df0a46149c2b5854f0592000e00180a499c728ec0158ce102722a5c1df801d14ea135c07e80d119c63366291856b19b1338e13a83990b3e17742f8828907b6339c2574ce19476007453a8cd7152209d41d1802b0646338454b84d7077e043c67184af19ca15ac291859f0bba0a241ed845319cf103c20f8a9899cb29d408780d119b1338e08783bf0be6149c2ef83db08a606aa670ca7f19bb337466dccdb145d33761d78a2f14fe337466f816514b9337e202841a99bb29fc517848319b705f454c4cd9859200e40448a388af715b4303857a94e303dc00781508b471504109c5f70b45007609a80d719ae2a4466c8009003a28ec0de81c114e22a7453f80d50132127419180a50a9a148c2bc81b10422084c0a68a5c99b304d466b8a9101ae03940de81c107020e541da8a3b14e22a7453f8a9901320c8c06a849d09f212b42f885230af206c41088213029e297266bc0d700620eec0724423880e054220fc41f0702108a66ac0d30072062c0764cd38c2a157264ec1ff03ea08043a541f983f2080c3b54c6798ce32041308c9c99a300d41df80ec952b09bc2fe85ff0b290ff61fe818d15360aa454a43fd94ba0aa452d43fb87fa0dfc1fd4ccf880e113a0aac21903760e2c0aa42c9877e03ba161c2c906760b0a666c5cb0b7f18342df45b78c1a172a299c5330b6d0cc619b83310a0d332e14e82fa9993157430a8552998f141c2dcc5630ba618722d0c5a10c0e16e2662c27506220c3c1424cc386ba07ec26c4cc1846e32ea65fc45b08ae320a65ec36b06960dda65dc0b1019132e61ab83729487290c01380231459290e567801f1485) (ReplayFast.packedGroup 6 0x37460b48dd09bb72ca45d8816117fd37666ec816502ee2e2a6eccaf502be2b526ebc16918f9301e6eb8dd9180e05945984dd982ce05f45764dd798da2fdc0b48b2086530d2c1944dd5965e05846024dd3975a2c940b68c249ba305ec5c24dcf880e053a6e6c30f06e9372e1c4838d089d37261c0844e9b8f0d546cacd9506ed17fe0108d51019a0d8406180c100660ce405282770bfd37161ae80bc9a8335040d84dc389ea13f26c9c35706ed35a66c98d689b6301746d84dc199de359a6dfc4c10bf5287e50f83769b7b0f740278dbb8a7617826dcc3031b6f0b2c0704d1b894e346a6dac40f09ea13fa68dcd1b064933260588cc91ad136ce20b84fe9b630fbc18e82c29b5736ac6d98db117c205dc5734db382ae05b40b58aea9b63057c0b08afe9b5736ac5c98ac702ca2e026d5cdab158a05c45c24daf82ae05bc0b58bfe9b5b057c0b18c289b57056c0ac8aca97db30b4586816517d936a602e82c299cb33941ba4da7815a02f26d2c27f064d34862798d210a0d368e68183749b4300240a84d138982344c30c4d9f853a0c5c1634d9d846e175c1354d9b86be0fac15f4d99898e144a6cbc4050959365665d85c88beb17f42fa8cbc9b2733bc65e4d918b72142a1f4c3e909d1363e13f8c7299db334c69e45058b06160451086190a091376062824b09ee33b2101c20307aa13726c6c0e5000e03da308c3ed09d116362c686109b17340c1bb4d8986820b1a6c3c29d05e91316262849e8bd30a5c2f44d8586960c2c13f8d08859b0b3430245878a9e161a277c519098e13ba275c4c709d5360e26385109b030fa41c94d7f8b6a173a686c3030bd10ae612180c51ad10ade15c82b7064634326bec3f107d20a3a6bdc619015a0ce26bcc5130a2208ac21280cd01c235de2da8560899f10b428441b7899e06dc24f4ce786ce141a65dccd319c614166738cba816713cc25b8504813702cc04d4d7580d2108a2acc5df0ab2330a205c40b09f535b61288d6d19b535ce25b85069a8f07ec6a34d71853a0bda6b7c27f1ab5177e05681fb017d14ae25b85fa87b70f6c29585de8813102424a4d6d8c3a35ae51080cc9ab7129c65e8ccd999a0c9269dc3270b7e172c1bb4d09864e16fc2e583748a6714cc2f74cd1896e185627985068bc70d7c1f885e30589183602280ba836b0f3c276409b836a026a303c2cb05d50ca61ba8ccd0651181629785c28bff14842a645fd894e330a2fbccd30bdb17241ba45e985960ba22f3c1b303c9178e1a084ec8bb7008404e8523809e148c29c45d983ee356a2d6c2d905d216c42d644eb8a3213aa2ebc36b1a11174e1b585d285130e8c14443e18a320f820aac0dd02a9167618b8d3a8adb036c2b641f983fe07e2286c11119a1063606d818c81970dc406541af81aa06ba0d8c0d5036103b606880ec850b09d4142428784ea0a1a175c36d05d50ca61908328864b0c84192437986d60de2283c36f0a0d031e1b880c6819b0dc4066450986de1422282c36f0a090bc61b7850c85df0db417842ed86da0bba174c36d05d103861b682ec819f033c070458d8b3a1632294c5f70a5114ae303852a8a47181c291454f8c0e153a2b3c6070acd15de2f685768ae717b42b943398bfe0ce22e3c5ff0bf90da630683688b5f18342d745898c2a16222c7c58f0bd117162c785e28b4f163c2d345bb8b8e16ea2a4c5c70a9114ee2e3853a8aa3179c2a8437d8c0a0df2290c6050a41150e302854286fb175c1be45c38bb60df2295c5d906f90da62e283688673170c19c40058a560012294c5290009349e25b84f7018a349a077c0d101dd0dce1b583729ad302c4064c3710191359e1ab837586d60dd2285c36f0a15330e25c8cc299830dc4660452d81b614b2298c20b0a610a9606c82a49acb0f24667428b84f20a2a072c0d701c903e606c80f881f7036407d414d81b6053207bc0d901ed03d606c80f481e70364079428d84f20a32147c279051d053e06d814e82a7036c0a9415181b60542522c003148914d606c85349ac709fc15a4d61861e103c6574d5f853a0c641634d5d85960b626adc0ad19730d5c1b580bf1a2232e26acc357197a355e21e85d49aab0fac2734d219a4213626a9c0ad03b935161d783f689d713ac27784b107c10f661ae820300920f646a2437786d60dda6a8c371015603226a1c3071a85353e2ee826e9a9b164413645a98bfe16a26a5c35b017d35262ca826a9a8b351405f46138c2a0dbc309850699db33b4197832d198d351e25c84da864f0c841934d2b86e234aa6a2c33709b5350e14b82b68c17035c0e2455d847e12dc0ff837101560d74305855c9a8315f4297c0050b8e14ba66cc37119b1108e06d84229a7f02ac05e4cbb86e2094465d4d3d86e2093465d4d3b853a341a2d8c6150b61052e06d814a9a7315542ca4d378baa166c13845eb8bda17aa1a2c33f068a13aa69ac19d047a09ba2bfc1dd0afe1854699c59104dd182e30a85910bf2154c13784db024602fa2f9c3710be5079e0f3860a8bcb08c4055826b0bca2a6a698ca9d0b25349e1258cc786de331a68dcd2709b133561b78cd48bf70dac2798d1a8abb157430980c906ce141a0f3c60d0bf507960f2834503cd331e66380c89a5f0c8425383289a5b0894135458584aa1612695c0c90bca09ba694c5dd04d9349e2df85fa8b1718342c54d258642)) (q (ReplayFast.packedGroup 6 0x1aa60cc884c87b3080c10080ab14320f642f9c41704d617cc2f2c59306ce342a2c6c4d51a12146c100820718ae0f6610080ab04522864309819911e9080e11f8e86814b079c10080ab1cfa16342f287530d5a1aa44be88b710da0674695826f0182030c2c8859519a6171c2aa80cd1b8a15ac1ec807300fa01e4010895b12da148414e83190a9a0bec0528447094e080c4bc47538156396c72b88f5033a22522f2c207040213542f2897d0a7e22da2f2c2011cb1163673e82010156135428d825d18b6081c2c685e50d5225f4744897e8bcb0894693458d840217943a9855d12fd079e0f381fb122226ec2c68d09137a3a1474884170c2d087e1108e1f043d079e46389bb1d26244420b8e9109720d7466181e70bf20d9c6764e9393760d742c68d09137a12dc74884d90bf2338c7428cd09d23129c4d8458d937625340628e7d118e13d42c64e8f846e154c2aa8cd31a46165406681dd030609ba29fc229082e066462b8c550a7e306a746c23b046e229a745c52f0add3a2610080ab06ba0dc425b823f09e6141c72986190c3a17e42a98a2109b215ac05e84a70bfd3a1e11d88f69ca7334c6718e529d0b094c4634ccb8632332a6d4c3191b513956182807d1ca93a0e2238e6e9d031e5411887849cfb39f473fc23b046222da73ec94d048e231a73bc049017d1d4e43c87530bca21b2721c38904f60e3472145819cee160449f42cf86e2031427a82ce9cf7338c2854e79882611ba73bc25304a2229a19fc33d067e07aa697c34f1a5d39d619e833f03d1185e279861687170e041c584b49ce70e2c0a746178c2e3342174c2cb060610e4174850a9ce30c0c1ba4cc984a233220f3c1e709b1349e6938a189cdf0c6c17c4581849a23da0d6c1fb0972171c2c08cc303b612840d681c6829313d41138e6b0c12162410b81490ec139b61238e248b1b39ac11381490b1939ae27a8e6a8b1b163410b4d73896e35cc6688e5f09ee1e22735c2271b6539a618189ac9ccf105c27d4e638f2e270440989b71b2617246698e631226338c7348e67138539a666882531191399e6848e65929e389412388c89cc717d44d94081853a0202167ca9d0b7e0d3c2538325059e014a666c30b04fe33341ba4a1f896e287a280c4170a010b3e16784fa9cc307ec69f4e5f9c6a141a72ecd3f1c0734446c947c79c8e1f1a483c2370462241a1b4ce0306d2202a72dc2250bc914ce2178e550a6611aa72ac42f1b6d34c6698826c9aef35dc1754cdb99a6338c72a4cc9815a02f4664855306ce338c66d4e598446179272bc0c5046234aa309c4b7047e09bc695859106ce184a72ac23f1ca735cc1b38d509ca3334c67180cb06ce35ca0f3c1e709f5393e5ce815717d5393613d83469c97104c2354e49961a0c8c55d43f987020e141fc4d6f81ba03640f54c91984630b41918b6a8c930c8c6484369846235ba02ac3ad0525014e19083688003014c00080548c8f191c324801a8cbf197c330801a9ae30c646b84e479a121de26f6c27f1a3535be11682330ff115661ae85589adb0d4c6b7420386ba080a1d5c0b11ad9091611c824483a70eac0e94dad823637b20abc1571b59356e1a58d5a9a8f0d746a345df86ba177a722c4f319c101a6034814c9a13095467a4cf3869634221b9c3730622173c2f5846e899b133467985148b5b0b2c2d64db5844a36d26d1cda30c1d185e30b8a9d09f532ae6548c4108b232aa721c44d05f9374609b80e4971337445c44e418496141c71fc33701912d6e06f816302f237620c0cc2316b606045fc4e3d9c7a0c0c18586e49c7b1bec18386e09c770c6c683c27b1a0d366e13c827b1b351c6e38486f904fe1c6a6e2c2011b89020604082f69b0314646c143e587ca360271cc41108d538de03e80ca9c6b0d9c66c4083800e002404146858d0a1a1c1c94d8d878e04a41d78d8c9c5b05340a780091c5938ce06e80db04411436068850c9c630e140a84e2f8bae09ba716c38101c915a62b480ce9a6f34dc65e4e2b878e03d2714c49d0361389e00781509c4b03146a84e23875e04fc710c02d01c9387e0d9825e8a9f153c29c45698a7615a270ec385083903e61e380f89c03380440b4e1b849623fa70cc42b11d5385e1e480f49c2b094c4aa4e13807a03da708c03d01e5383e01e8e0d878e03da705c033009d093e12787d9049a2192127c253049e1f2a704c1d51bed381e151831e9c0b0d4c4c74e03847e08e411987ec848b094412287fa9beb00d46fa4e01848625526ffc03d1bfb0f2407b4dfb806a03ba6fcc45d077a0f726fbc039032237d61e080ec9be70d2c1ba4df190f221d418188729bdf03b41ee85c50ae107661e482a483af076419b81d69bdb045c08e8a628b4700a414285a300e137ae202852c9bd30a44147802f0289379e2d3853c9bcb10e42844de3885e0c240704de186a60c1c1ba4ddf86a60dd230dc32b066a0dd467780c885d3186c30e85b51a060ba419583749bbb2bfc5c9817b18510af601783ad057a0a3a6edc5eb0b9d2e7e6ed8c2f173e05dc5874ddb9bb62ed40b68b2e9bb705ac0b88ad89bab37545d78b2702da309a6eacdd5160e05ac5694dd582ee05c45cd4b8f9baa2e3c57d8177180937566ea816502be2b626eacdd5176937466e88bad02c22c926e8c16502be2b425c4cbfb15e205dc5c441639bb6374457581631595) (q (ReplayFast.packedGroup 6 0x526075800506aa136c0a487b10f8e391c2ca8765096e0ba41bb87b70b92338c728850b00e610942168e6f0f8905261aa820103fe34240a488aa83ff336c100835511fa05262eb857e81d703ac1aa83770baa166c0028d2b02921d6411d82291d6105261aa83770baa166c69580ab040205241ec8d2b06aa0ddc2ea859b040205242e58a9d0476140425388b4829315fc45940eb86aa0ddc2ea859b000a128c0a48d0901d607fc3ab8e851d5d07fe68484a30156080415c84a707b208ec45240eb8ede03ac4514149829200120edc4a10a0105260ed835506ee17542cd85c919c6165c0a482b90942129c10388f1112208ec0ff42b986aa0ddc2e58a9d0a01076e251835506ee17542cd85c919c6165c0a485cd0aaa334c3bd88ad0d3a1a7c0558dc5047624dc2b581ff1aa203346b680c300f2176a0a4c8e90f6603ae100857e800b0d541bb85c90b9a334c6918ce30b8e1554002879b119637b44e38e6d12a602ac36b86db0422342448b8d3f097207ec66185df049a076c0ee8d3d0042127404c80eb01863502002c35506ee172c54e85bf0b92334c2e6858d000a052415c878f1cd61df215cc5c919a6172c54e8e351c4a251c733894a829316341aa83770b9a172466985cb0b7e2a7400282b909a616c426a822b06b2052428985170a3e109422385f082930b3c0a445f1915e36cc4a442b98be217d43b582b90ef917d62aa835506e202ac71288ff0d4212e42ef85f50bfd17c675382b9049a22ba123c24711fd001668486010be21dac316862b0eb602c469e824d0186030406680790f26356c0028d2e8be3342430085550b8e0d541b880ab119a243c36385f10d81233626a85f51ab6129c6b6827d119a242420782d105ae398c6d8831d1d42083c58b48cd8156330c27d889f121e0d9c6b680c7121201cc03e8d7112191b0625c85df0bff17fc73046018aaa0d541b886c11182242c3c780b117a516361aa83770b962a742e48ce319a616343008d731c3e091c26e88cc8c03338c2c68dc719a626d40d98211015608741158cd1019a2334300807300fa35b44d78d711331371e460878f1bda269a4daceb5136a3a226b9cd730f3a38944aa49b59b8e1e742fa89b49d1324642798eb71ccf129c73341ff83fe3a2275bc90f1b8e26d275ac9a71b8e242a759c2231d652fbe0b28bee9d6706641364eb184d609b410081990eb13abe0cc8ead845209b273dce7b0b910f4e1e984689d57111c28f4601929634244da457b953a351a26dc355054e07d411b8601093a175c1bb81f5046e09bc25c80b10b9217346698d230b8e0ae466080cd03ba136c0608039030606841df857a9b8b02ac6e2489d846222726a3c4f50822351a69fc0ab1b8a34fc0fd891697a712e40fd85f50bbe09342ff8e5c81c314442898425045617dc065836506ea35fc0704bb98b92359a54bca971772040c5e94e69861e39a2754c90d1caa227a753c8ff048e227a2f8c5f1121d133626685129d4b0c44187898a9d470ecc1494e79834639e2750c1f90e9e07ec42a48a9847622a274fcd93006d3a760d2826c9d330c4474c4e9b8ba609b274cc5c91bbd3a5e2c785709d2b0a5c6ef85c90b623432749c03711090fe61fc81509d2306744544e8f816208dc066489d846e2272744c19d04dd241e11f89069d0f04246fa4e85846e33b21eac3d5034e11b2493cd09124d3a0611d8cfa9cfb067c3ae4e5b847622c272bc29706020ad22c6c58d0f39387e4578ded12a9386e4cc8253117d37b625b82531cbd36ce181807d1b6d0d661ac89469a93242c69e88c09a8f089c27f45f1849a23121acc2471181033e1ac8dec8047008c067437d86fa17c269cc4a719ed128e695835506ee17542cd85cd0b8e17246918cd3097207d411b80b10c020a9c66081dd09b609bc06684a3018200e41df810b030615ee0d8857b01d9227611d889c9a570d541bb85d50b36172c54e85c90b120314118822509ea085c1368d2782ba13fa685cd3904e1158e2b180c88bd30c042f44ced84761d5a66dc35519b62a562e4837692db0d541bb4601897202c40ed8d8b0b050a9e1538d8b0c011c862c287210a3d0fee11d8237115505060a083fa91e713fc1b182d8909b08ec3ac46078606181a3b3c4470d591d4e1288e1a8e4b099c61c400585060012390c51b08f21ab626982550a2d0a2e1d9828a8c2f0b2c14b830100fa0baa309c0e911e917ce1148db289b32a5426c4595847e16522cbc23f19a1165611d87668b1b3344129875a8aef15dc2cb42078366081a2bfc23b033209ba280c2290a01081e10381c68abb1654137455189a6144229fc2471199052612388c4806f00dc0a487c0800b00142a880a08293052401b87950452105c29f877303ea08dc05883d88a7f06cc68487c3096e08fc279861719aa12840f781c6854f12e40fa84d8829300dc3c28e810f8203140a441e78a1a00d41e641ad834a066447940a5834209c201bc1e7014a3a3410080ab09aa00dc10781ad127a23d444a84b9033a03a42bf403781fa079c0528e8d040202ac1ae83710a7e1c94390893d11ea12e40cc8e8f1a5609bc6e2856b06c2030c2c8859519a617042e385ff006e351c15385da8a7f079c746820101560f6611485f2835b3a3410080ab09aa14fc10088a7035a08a46a440a583ce0294684858d040202ac1ec855d0c26) (ReplayFast.packedGroup 6 0x33ea183c053060e1b1431b86e504f236c400286250ca60d5473886a70baa166c2e48cd3040234041378643033a1912029c0530d8a1c7c31e8717197a17246698d010cb919f6116867c8dd7196430dc0370e0117b651d869c860f014c18386f30dda001432843078dca17b431b82cb060e1b1402986eb0cba031430d86828dd735cc3308d6d0cad17b631b86c50dca0c1c1a9867b0bda08bc6698653018a38da372c70100a61c7c01b86588d8b1b3402986d5000a19322c5c34b199915ee05585f10cfd0db638a86950dd5014e2c586cd0d8618dc165857b0d7e0c1c317836d0dba13d432680c51ace172c02986c88af7162c31786cd06ae18dc34a86d306121b741ba857b0b9518ee2e48e7082c72d6c0b1458b8c76162c31c463b8b1618dc31286c51bc218ec1bc46c5818a08c42e48cd3019601f4313463b8c660bfc1848d9b0c751a5618e8d9a8cab0a5c1838983017e0ad41cd81fd07b5162e32a84f5044a1a5405582311a0203143ba82178abe162c54e8d27042d1a5632c835706ee17542cd86948d4f08bc32246959ad6191233ec0c51ad1195633080ab1536334c2e48719197a1c9a31bc6550cfa1a5438987110d8a18dc386835706ee172411f83310e1623342ea859b03123ab234ac6950e1e350c38646958e1a1c4431b86551a961a9c26386c506ae0ddc2e485cb19a616bc38586fb1a121a5405b81f3198236741af83650dca38f4666827f09f20b626a5c6550c6e35fc3624d43800a19524c1c3531a85185611889828a9710042a5432d86ee0cb430a4cdd83e622b22aec55d017d23363fa8cdc8a0b02c428288cc9a6708e465d81f31a6534863ac8d4c816f004c00c80b71c9934461268a38959701246a5494386be0fac6cf458f862e361a20ecd111595100e201847308390dee010837b006a14dc025405181720084028454b88ae0f04171807f0876163c2a5404d806600941d082ab009a12ba033c0d300ce00cc29049418b8a0f720ddc02b03750dee04c837a81df00d41df811101dd24e608283bf007237ba495c0991c51244e2418578915300b46e848a5803e0b4c452485f81720b5c19187ac85130c8c01582888feb08fc2854775818a08942b144f789ee142225bc34f094e12dc690450184a6032a174c23d05d104de4a189391152217c3fa80051282083449587751226107c20b813704522dca09bc92b06ae0ddc2e58a9d083e105c11485f30a02315471a84a104ca02e40e58c29026e2a0a454c7750fea244c454891303fa24e41ab85d71d2209ba2aec5550ab935fe062823119b135de0628cd898130d7c16340d981ba03640f248a5873622925bdcc0916f6044454b4c0981be047454b4a5d98120abc52e4a43804a290a6b9c005006d34761128d1c9ad708bc7594611841a18426adc1a1109d227644e8cbf0fda08bc3ed4cbf845a08d43ee404d8b4e14f402643a5855e168a011c3a50045090e45787df0486227a642c5851b9e14422bac3f707ea132c2ba4b93972632fc63d845518f92e4e63f8c8508c232220abcb931b5e055c5f04b9397262ec40ae8b84898b11dc6c041af87260fd425881b909890076102801d035d35061ab85fa9a7f0c3c1bc4d2f9b16183a696c1331c19133e27984ce8a570d5429544ab8bae09b21bec37d095534ae112822f04d534a602180f691230d5c2eb88909a3b067c117826c99cf16442eb85d319c60cb46734cd5896e080466a4bd3847e142c6a64ad589660ea42744ac5878e0a92156c3a3055912be16882ab05090ab619181bb055a12ba0b1c1631bb205f40b38ac48147026405141af893a06ba1bdc1cf06f522460f98890959707cc6d34a3980fa26d605880cc8c3701f411d80cb0c3635da144c49d0511028604c80a08d532a1c1578c7889370684354437b83aa126c6fd837b035d26be6f38284926f00cc350c01f009d05be0b786a0920f31540e78c5091e3108c00780f691d300e40c180ec82df05bc474816b02da2ca2474c16f161205dc6ee416f82f205ec0b78afe8d4323a43508ac702fa3772350c1730d4123a65ce8ad502e22ec2466c4c103b922b611a8cfa866f134c28b42f1819a032c19a833706ca0d9c1778d1d05e122961578284914708e46948e44912308b469640b5816a07a23e3c0c50462032a198c23f19c6334c19845f7819a0cbc1ba42ed8ac217dc2da832b05d90da62fb8e24864b241c1b441e386960c920e9c34d1b49005623a81d28023078c10c80150022054a15bc35b056d1ece28c8d988eb303146718cd309ee390236dc23f0856142a36bc3c90b491b1e11b823f126d1b0611f8a388663032c06683670661038603e80e08a17334c67185090a160d9c71f46a182ea2b2a34fcd1101751a7627984fe8bff094c2ff462d84523a72315c1f104dd180628c858483ff01f40ff45ff89e637942f8861d065e362a2f8c5f11bc917d61ab81f31b3917c630e807d1ad5177e279850885d735fc17545db84a610b471a85090c3a165e6818d928b1b0d5c6ca457f87d60b0a2b5c3571cb9144e023809f0175136e25284a90b85128e1298de486b302ac06642b9894a12a4302414986aa394c54a40eb80ee10d4302408186320202002c149000a03ac15c87890eca0b3e06282310ba63aca15cc0ab04020ae474f85c90baa334c2cd8a9b0afe22ea15cc2011cb225aa0ffc23b0199)))) (q (q (ReplayFast.packedGroup 6 0x1494038465386fe38720f3c01f03cd0fde1d7813907ed192e1af82c08c8f00d428682b100420f3231bc6371499191673688be8c8701246ac45b78b6e13ea31bc637179518f65e18191185518de08e8b788c4f214c12887c88c43042c3104623825a384a0eac1d50be118861df88e88c3700bc75145fd873a04141df83dc8be3061474345dd81fa06aa2e3c211125504c60988e0e8b4300d40274313850a1684189443b878237dc74b843a8aa30b8c6fb856f0a9201fa2a5c159165114ce299854b15ce059c57f454b82fa05a45f0453396122fac0b28c2888d30dfc1c0844c869b0d34692442b866217221edc3db1672328416a8ca487b70f6c65782d316910f6e16882d7167d0f5e13785dd0a110f4e58b83d316350f5612b855104b90f4e1688b1485e700e40c880630a95098e7248b028417011c105831b0cfe082c13182f30d06366c33c830b0cf50bce33a820b07b61a2433f862719b61912131c38d071e0e241c1868504160f6c344867f0cea011c13d82f5084a0bdc03980b30d06366c33c8ddf0b920cc432240b386aa3394059420b8d02011c1c6827b071219fc33a820b089a10ac34482f500e60c64322867906623a62105c6450cf60e0c1c686810cfe1a1c33a83d50cf20c446ef85cf0bd6172c54e85af0b92334c023827b1b6a103c20c86730b8e0bcc17e842507a611a4235868307ae199413182af0122082a131c27b008e0bf42078279194a23cc28782630a65082e13d804705fa19d4551850f0a6608dc1328671041629e2179c04700e60bcc74786ad0ce1171e023827904f60bdc17a8c9f084a0214234857b855e2a621eac0471ae201cc3138d930b92334c3e38e8f0ce6342433843d38d020f54332804704f211a41e983cf1b5219e2299c279192e011c13d82f71ae214b46198533055e024454745338cf2067c35f452d808e09ec04a82f6850f0abc1434513847e339a156c02b0559090e44e8242899f134c64244af874212ba21ac237197d10c60228a4283770e8c0dd442b9c86011a1edcd07008d0db671d8046854b0a941c2852c869f0c142994307869e346a174c3510a250b9e11f875285cb03141128e9a85670acc5ed818916a10ace0c2818316c50a060ba8281030a060c55b428195ca0624554427395b62c2c0c88aac81d72f14625819116b103864178837094e20d2065c23d099d02de03e823b0195014e12985f0808f02dc029861b008d02de0298005008d014e023865906aa014c32584d50c6e003400c801700261894330830706ea172467180e1016e191c07587210cc503ae37280b2816f0d5418383750b9a171c05b40e18c6e011c029864b0cb218943308355060e0dd42e685c709aa00341c78019002e0e0c0098657096a129c2fe8cb10c8e342428d40b78bfa195a023c0470c7a014c31b86af016e1ca407082550cfe196434c80b100fa1b342638701059607fc2b085b51caa1c7428c8d7905fe0c046cd86ec81c3011c31e80b70e52131c1c683891b32145c28c844e816f011c36680470cb218dc393823f09e615ec31c407b86ae33746748dcc808f18f4023807b016e19ec31b87030612014c352842f0d4e372c384807d098e1ab428b8693045609ca05bc63d008e01ec02986370606038405b83790b9216c472a8672816f18f402380e1016e01ec26386370606372c3568517045603ac343869b00fa10bc139c2ed147103ae18183790b9217542d8859b1caa18b433a40e1816e18dc181807b00a61ac436983790b92334c6e586810d5a01f47478136816f18dc181807b016e1cd43538680816f18dc03d830306f217242d88e55016e1b6c34440b786060de42e485b11caa19d203dc019001a004c00b807b0c8e196c329863701c2198c05b842f0c8903861818642816f01ec31b8653098e0c0c74a865106be02da03dc38d0712196c31b865300a6192c326844f06061ab4331842b0cae37cc2e485b11a1a0ccc1748644808f18f431b86951c7a0db407080471b021b94331407789e617ca023c6370c7a1a5471e836d01c2360434a845304e61b841ab80ab0df601dc07e86210d4e10d4218823f1c6a0dd42cb8e030b92172c2e6861d06621b042d785a91cbe01ec17382e5018212ec33c86230cf619541ed804705660a0407546218e1239c42e48cd303fe1a2203bc0ab00ee1be4337804903fa32e203bc0ab06ae09cc3538435086208fc71a83750b2e380c2e485cb0b9a187419886c10b5e16a472f807b00ee0b9c17280c109761c34336866b0c420f6c32a80470c0a0a04159470d83fa02fc02486788e17048408d8a3c8df71b7c35386748dc3360432086a70c4d0386370870b06a63a5437d80e08e171a546c086f90d4e19e2370c6950dc10db634a8e3d0c6e10941b686e18ca63a54328436d8d2a0db437083531c7a18dc1c6838901c2140c22840e18e12131c33d851901c117a66ef87f50b910db634a8e3d0c6e114c2f485b10b9239c46f9835306d917a621286950bd236cc33c463b86a617a42d8863a8df71a9c33d46e5887219121edc3db07360e5c16c46c586be0b12353c07d0872094c17682f08a0301f428046438982193432d8657047210ac73d8df28c7b1c1431b871f0c7a0d5c73886d50cba17240558cd303fe1a0a183c3030ca5014e372805306aa1b1418380050c4a080432d86531b9a17542cd8645045e) (ReplayFast.packedGroup 6 0x46408d8a80914b314c08e8a728c6f229431b48e196ba2ac40bd8b4a919f05ec59040f381e603d40078e30914b22940828111148122965d78a8102062f2a440cc7d175a05ec59246e18dc20e7a1d2c063074916962038ccf0102054a200c3c50b49017e007800900bd0bf620082fc8d131a24540811f18a51a26091812114e51996151828e80e30abc03840a1817202822d1c4070ce115a6019807e8a6732340bd8b2e889f01fc170844e857715a40274071804a0e6c7058dbb1bf101960328c790576186c0328c790592019463c82bb00e22e7c59783b305462ed454381610806301464784051bd6337c4898b5f08a6321c344839d077a24dc6dd83dc857732340328c79165e0b244934065965e019415d8533185d0aee03285a30576323416ac3b511510aee03285a300e22cbc15d88a907720b52324c063051501960328b9e8b472cbc2d18c2f173e14ce0ba85331919168e03885a3012a09f41618483083d168e0328b2f00e20a8c64682d70cca169c29e8169180a07445e78a87006a0a8c350810d18ae070416ac39f0c922dd2032cb2f00e20a8c5da83a7124e323403282d519021506244841e85ab0b4c2d1407180e20b542a08533876a14cc329c405084115060388b9e87f304b46ff43f7878a04fc6a242d5965e01c4617817519190a2e15483f680e3023c5978a8700e20b546468483091201946438c8105620a2c1fbc2d30736168a16aca8705aa32042478c87011a2d7c0318983074b0e5c16b83a485ab0b544ce81a91102233c0bd8169176a301414881d118f22f3c1d08111021a03a42d18c8718ae246c030820907f101c64dc8b2f12ca01941fb8c87150e2384158801f139601c422d8541191e084c4528c790766106a032c06500c624ac60243f78752337c60281610ca60fdc5da49cd81122d7a4b2ca87165e25944dcc0951901259664682d512ca2676155898398f205ec1488bb492cb272c20889cc85770b5416b8c81057631e24a7ce1b101924e648888c701d221e2470c2d505a62382495cdeb16bd249e0bd8bb48d531aa464348939d26224a47ec99f006e26e23d6c0c50f592386646828b851631e230ac8fd11c218544e148fd902620fc119880491c308fc125894e90a7214c50a841313fd22b63d78743006e1efa44ecb13174205845f8489b96262e840bd8c5490a7104420b89fa90a3094c28084391b211fe63fc88278822104c4d247f99382105c4d0471397662cac0b08c0084e30664138420384061c4c41c47f5825e12523edc479012d0b9611882e48a0b0944282428787360a1a332c2d70cc912be01284ae8faf110c21f8447008e0e4a3e3c39d127110ee0228b7a85fb0b8c0c8843a84f709ec17e47ad8462158a3bac047063619e21a9c35306ed1c3638683308e071c0c11c82350fd5192e14e864a8d6308e43584757888e3602052c1fd01491d56265820909d91d4e473892d01d22222372c40f0dc91cd6119823f100d1c8611d819909551c7611f8d208e3308f411987dc8e2b06743ab4713847a08fc3f24711847208fc3f9470f83fa34d2386c1890fe907ae0f583cb868e0f2c69441b5836a11ba381c7f9047a1f6a315c235033a18aa299c533185d18f631e8b548e03082428c84e9036e0f8237dca9f06ed1b96187846a8b5707d4456443d887a16aa370c4170826284236dc233044a0df2123c199048d1b061d783b909d90bf617e80468d3b131c28b45fb84a610b4285439f873e267225fc4a119ed0e7e41387ad097e27cc4f8839f13f208fc2cb8e350c3a33c447044bf93ee27c41cf89f911c217fc4f7831b097e0ddc2e483310fea01cc2ccc42505f112fe1ab87ac873f27dc4f8839f13e6238411d819f05ca259449389f111c20e7c4f984bf0b32165c3d644bf99ba1eb21cfc7ad13e20d5c1cf8cd315290e7e4f8800513ea02ac6c088e1088e07fc4f7437d89e633541ab8a4f06ee17ec2e485cb097612fc6718a9d0a121a741cf840106f91ac667081f31a9d1abe35786b1175e05f456946b182f205ec59346af96822ef40bb8c828d4f1a9c505842f11f91a9e2168e188d330c2c6ef4689950e2ed408e8c868d0f2cbc646816918091a1616a83d28d0700d41df8dbc8d032aec51380b915f919fe2998c2f17de2c3a33dcc23160605945f245338a6630140b88afa8cf309ec17a804682af055c33c867b02b205cc5c5467b973a059c5c0467982ae36bc0bc8e4e8ceb19d433c8afd02e62c6a33cc17d02e2307a33acc1b162605d462a4673880e1142338cda101c919be5908b0102d62b322f3c27b0bce011a313c0ab1ab1152e5f6854b165a056c601454b82e2056457c453382b60564597415d8a660574313815b0a95189e0ae8bff02e22bd20aec17302ea057457545e786360bda0f6c4cb068a07b21fac3af07e902d605a81e48bc7179c35681b3016b0f2405a449f8fae2144129889a816b03d407b84d30169093e1278627108506e60dc849e822b045408c811f1735045660e811517450cb6106805d0bc5091e0d28d5a8487338c681832c848322741218247048209343fd4247848e1fba2e9c661193a07f40f8877684d7031411885d304d519b61af84c70a323552335cd0b017d19961d0802905091986330874f193a1d52330c66110aa07ec43e466183e6327443046558caa08f411f87e08cab237411d88248a4b)) (q (ReplayFast.packedGroup 6 0x79407880b4871f1454263851e871b305c5b4832318190e265648ba102fa2e942438ba6870719544a7436d971a05dc57b432f865e2ed456c817d17810cbe299817902ee2d2213dcbbb02ee2cf20f3c2af03cd09e6099804084172fa4579817117f902ce2f281a5065e12aa023c0db01ae36aa00cc37f1b91005e0768e8e80270d5c05581f3153d003621580470a5a003436e86d50d921b0c253858b0d7e004c2ce858f0a36109400b4013801a1b7421586d50d92129c361838f070612d41c684190a3e343c369400d841614b41b6800d00260db42968019073e129c1aa804706ee0a6c2e485cb0d26338c54e807b1a721c243b386a48033004c00c877480f708f4668401980260db4296842b008e10942308447000a005c2538656802f14b4215838f070612d40238279194e005c65880b3062e1c6a00bc27908560e3c1c184b5194e0e341688421196d004e009838d071209ec22684250856147c296836d000a196c0cf835506ee17542e7859b0bd634742d586e50d4a16143494013871a0e2413d844d0a5a0db41aa87310e0e37340cf85d50b3618fc03d82010d3609bc684822f0d7100360068019002e004c002865e84f709ec045867886db14b4215804704f20e341c187170e6e1c141b684190a3e1cbc6b0840f194a09fc18c86f286db14b4215871708561dd41b684250cba233439c452d88561bac38f442b885614b4044842b870610ac1c68419071a005c0a8815c8acb29bc294c2af187910ae2dc85650a5210ac10585e700e61b3432686c304a60c2c6e083588b7310ac1b686de8acb10ac317452988561a5435f442b86da1a5429486ed0ca21be421586328a530db429486410a5218d429486390eea109418585e90c4914a610585e700e61dd4212835b0a5208f42dc865906b2159430f850909e61c9a2dcc20b047a1dd4212800d0032005c009842b06ee1724671850909e6197a294c20b0bce01cc1b687290cc608ec1ac870919a60c2c5dc442b86ae08fc2cb8e350c3a1424212867904f60bfc039842b06e9130e1548a8c897b35d40ae432186421f7445e823f115d0c86190823b1c290c86405823d0ff50a9e11887ea85370d5415341dd89661b040e541d78ba20dda0d8c0d101aa075a076c033013a00846918321015a14a429785470afa03b40c185b903b903b62b780331a4601fc0d885c103ba0a6c07641b18afa15bc25e84c30362075c076c10901d916e60eb84bd036115fe18e857e8b6f038c54744a38616358a1e1c1fd0c850eae1a585b6815f072c7118754813f14643088d81015e249a01dc4f306a20c840f9850506de332467f83ab00760f0c04e809f01863a2c4744467844a1eb2135c22504d50f9610683e4836b128427c81b488c33aac28d42f1894616e4178445b832a119c293445588aa310462384571891115622a846108b6312a22ac4551885149e655845f08ca32ca233c45d08ce32b221dc43b152e149c52249a3901e00144d14b0b82222b0a57eca3515b204745a24af995f22a9c0be8b4c95f305e40bb8ab495eb056455c832315dd2bae0b8816516ca0c8c5f24ae782fa313a572c16517c52b4e27986fa887b0d6c21e4abd89e6090c27d4ab78bb622e2294c09f013a14a2341c683069916de20785b71b99285e25081c6912720dc01b89fe8fa720dc4ff8037142d094644987d2816302c41288d131a292aa61ab80ab153f355c6c9469f86ae02ac34f8d92953305d46124a95881e346206ec0dd01ae070a205c4a908152a3e25981ca8c170374305445588aa3112325c3190c951a0e25081ca852f0c0414b462d83f618b20fcc1fd03f101c609180708c8f044434141e78222079a276c1110c8d0f960dc83e509d9085611f82149503066445b4609800a261a121c6090486183a124c23304910fa60fe8c5a842b144c13640af841a12cc1f4401d842a0cbc057801d147529f65b78c3d06463132527c19b03462112521c34b1c0928f60d18a3c8e03146410484d30e020d146b745e384aa178a51ecdf31bb638e20dbc4b1036d28ee6978dc28b5b351c1848da2852f09fc14b443d83ee39da192c0ab04fe07f4024832481430084050432586b610f472b4297852e16b2122c32504891c6611f87188bdb17b472248f3921607dc43941f983f207dc48a42e78e7e09443b54245848a380448c424b902a094448b424984960922122c2e7048a1fba316c4b91aa5179620881a50c5a17942b147eb845e1faa3efc5af153a23ca3d6c0ab0f59092612487de947317cc0cc8d3086df0dbc2608d7b1c89282e61f82d7161927ee0fc86608cd70d7410080ab0cd527d615882af18b9100e1d48402914b22944fa438586fe0e124fcc3b508410e161c284208ce310141da867093ef2d4c0b08b4a93e727cc51549b993720c2c181898c850f009414349f598f629fc1578c7293e729640b08a4093e3056c59249ef957a2c8c1918b2c820f041c0858c529373264418089aa933b2ea45fb8161164123c609783af0083010471546898d12309c60d812514c901061e38e0d008601021e4c3c911e1260e1bf83811c4e03da4b2cbfb1bae2c92350c0350d4115d646080e912150106020857492570ebc1fe491b94b22a0c0b48a2a8203040462a48a5914a246a493c4b10fad246e63a82b114f9229615482ab1501046e08d8baf148204945d0411b914a) (q (ReplayFast.packedGroup 6 0x574739813902ba0ebc13b83f10522098c097871d0d3a01a4140871e816708a4059471f84561f8c3af88b51aee23b238ec3ed027214742f2471b94163132308c9b113520c0c1cf42698c2209a236ccaa3194a32d421e8bdc82af15b40ab433d867a362236ac50f0a390f7e08883de8d9305dc36a41b983720e4a331cd750fb5179638585e482cf2594331817d02ce2bc2358c63b1b6e22fc03e880c8d0b1a8c11386d88987130c3428a8a8007130c001868599260abc64c44c389862a241588c9489870aac261463d8e9e1f3c43f88790b1a2152159c13b1c410a0607582810c7a05f413940eb856603aa328cc2d02ea2cb22f3c1711465161e0b9817d144d0dee62a8b7318a22f341bd8a8288bb30a4641845d191115de5f381651609082e105865089cb179c35886c887eb0f4c169868518c105a652d816914590f7e1cd83de879b24242c5890a84d329dc6d68a3e8003169c29e800082ff05fc2bb826881df00d41e680ee840b04bc1fa4141891a13940a040a7984600945b58c910172029c2c382048e2f099c1308c35160230c46198b6d10be299a389cb7114f631bc6368c6b10be2c82388c199034a23e2385c70b02ea05c4646470b969205cc59745758aea21ca2dcc4e30a3d0f7e15783bf0b720f7a366c22b066e09020afc2e30322237a0abc15f1339035e06b80db02ad1b0e3618b0485e3094c178467b8cf61b32384c87d04522262383c491090e09ea321c20f03f2190a382c9a3133d092e12589c68e03181c113825b902a271400289ba848b096c12246b5844608a435a46f99452059452b46f398d205f458f46ed823a041452846eb95be2cac17e8b28848b0914603469b8d361bac0be817915991bae4678ba88dcb123c24884e88c87190c44e46df8e2224fa36ec239046e1f6236acbbf16fe0444525469396fa2ef40888a488bc31784349816902fa2fc2349cae902ce1a4a2f0cbf51636059462a45b9855e178429d86a0874b299457f8c29184e2d541d28c228b6b29942dc8c1a85df16d417746d3845212aa143c20106aa08d47174067827206aa015c27500560a1c033859e8cb701ac00d46438c86059432d415f8da62e1c0bb815e8417082c0b2815b184d1b4e4ce816502bd19ee33d815b02e22fe2358c6b115c90d061a08daa8d9b19ec0ac8aee8ca32bcc3288b268d93179c3588b0082bf2674576815f15991b0e612817717311b06004814a8d7f05ac56746b997f627c4612436d8e260db40b2815f15ad184e309893c8d6305c40ac8aec8d4b049438546438c862c4a34dcbb7166205dc636469585620aac59a469398aa05a458946258562189462e468196ee05dc56e467999062a0c0928c548cc72cf40b28c108cb327dc32c46618cc22bcc0be8c128cc3059c0b28b408cbf2fcc629816516311976124889a8cb72e0c574817717e119665558aa702be2ac232bc40513f119460ac8b068493092458d8177174919360b38b488c872ba40af8ac88c732be447045e5985e2b9c58745c1860635722dbc2391c5d10761ab841d1b2513460fe8aca848707cc68f4077848601da195c2cb060608ec03e832b019a17dc19a82ea87230e4431c443d804a17021b7c0ad087909de06d84d081ab08342db40b18452179201dc35106de07cc058827701aa00ea178c07d08720bc22e9c3b5075e124a1b7ccff06c20dba0fcc9fb0ba619840fc87988c8305440ab463f950e2a9427c8aa28c7311a40dc4635967a05cc58245e9876a17a22f8c035079a17c2319c50d0ade14ec01a82af009d13461e284d08c5f08a4052460792a2253400287fa8657334c2e485610b6a39c4195860686031ed43d783010f490c4e154802907360b4c1894625855e0aa453a4113822629b2266c5190999187e18583030f41184608a8611023a2e42308c1230229149e0d68e69134113f62c98a9d09f900de01b839e871f0e3c28b436986ae0da2231c35515a5116e1da841a86eb11bc6ed837488ab115422d84630a4d125e24a849707da146a2f4c3af0929179e6108b2102b62fda2e8c51b0cfd17061cd82af0c8d078e53881e28a0b1d143e2879704521ee40d6834b0a0a1e5a2dcc10d178516ae00281ac8b3b286c002883c8a0b1c843b140bf845228e201dc0ab09e60d440f98cbb0a0a1ac401d8553017d0d060df8340817f042405f41ad936e2854114859d00ca147c28e8d09026e26dc0d6841f10a630a40d5820d0f7a07cc62a459d906626dc4bc8223035a1eb43de458f9a1204da2a5c2230e3914fe40682230ff914b60b98b40838b06cc0e243f5878e0fd228ac52d0a2a05c40ac8a248a5b14fc0b881650a5914fe340815915d202e455c4533950e29840b28a348a5b2f7c05c8b648a2b289c0b28a5489d738b40ae426389d6098c0b88173166e2d1c1918ac08683152c1a08c9113de056c5b3832317f1098e53e817d04c50d065758af504c507ae19d8343068207aa275cc9113de05d45b98c770646322a268c40707250036006870087cb00341f244c9801a1322266c00d099906be00681ae896b00342754469801a33f21f0c00d07c1118600684d0872700341c9401b801a006a13dc27b1101113663d817d167509ee13d817902fa2b42223cc47184e05f4583442b8a1e11a220ccdfd092900de4178037141909260bc817d15910796211816281e3092429f8816816b) (ReplayFast.packedGroup 6 0x28c02481ba80830ebc01a80408057011407e83cf022219e45e6804b00862d740e8802b17fd035e04a8c7c8057335c0e08c7719162dcc191802b013206f4628404b80962f3407380fd01ad012e0218b5d1852012c644803501de2a0c0b788f1190601c41648c7681df039c096816e81cf010c5ae8c29009632240c4803501ce320c22e884f022e042c0918bb1179a2a0c311802d0435039e61480ef179a039c54180d701fe388c5d840d781ae05ba073c04316ba00e4614804b1912062401a8045021237d4427856f08be14ec2a480e681df00d41e380f7008223c400783810c81035e0218b5d007230a40258c891bee15bc29d854901ae117c63e809101cf2a0c63e804316ba30a40258c89031200d45948063126e01fc15182e1063d035e0218b5d009632246fb856f0a9200e4614818901ae2ca4031807f05c631f407780e701222a0a073cc2900862d740258c890312039a077c04316ba012c6448c29031200e46fb856f0a922ca4031807f05c631f4170853b006a388c5418e07126d035e614804b1912010c5ae8cd718ee37dc0c480350ade152401c8b2900c600a403f82e105c631f406b8c831c462a0c70385f081af010c5ae804b191230a40c48b2919ae31dc0148633068a2a0a025c03500962f340b788f102de012c5e68c2900862d7401a8c8307f22a0c04b815d0dae359418c8c8d0522143c63b8c6d055e061c45f81a511ad012e07783c500862d746148183007200d4594815d00c6101c02585370a86113a025c0ef01ae05bc59480911506007c614810900862d7401c80351c16012c151892b027a315405c8b7281af03bc1e280d7008600d404b816f02ba0fdc09f83af080e06bc2d240ef990603bc541804316ba024463e8b2902de192463b83bb19ae0acc02e8de881df30a40218b5d0c4215bc29d810b03062ca40b7893703ce0a8c1488c768087022c63e8b29008631dc1698089185200d407788e5034a2302077cb2900860224614819b18fa31dc169803503322682021c089007f0b240b7403581de30a40448035025600fc0778c291bfa322409780431a5a320c63b8c7d08a62d741718313165103be021803f006a04ac70681950831010e0978c7701de2a0c1228c8d1906124423c8c29191201c40458b5c807f04bc63b80ef150600d401f8b5d008609146468c83092211e41238c28808703bc01a803f012e03bc541812f18ee31f41558035007e2d74021812b08a60654646848d08f6320c1618c891a2e0b8c189888311a2263408e8125032605fa097c0ef006a04ac0ea812f1906050c562809683ab0c74646829104b104be01a812b025e2d7466b82a502c504be0778a8318fa0ac4594801f006a04ac229803319ae2ec40b1811d073a0f240278c890a7a0ef44a040ef811e02440778035007a04ac706849481df00d401e812b1bf900d60778c77006a04ac66b816e806b2f3401a8a8301de31dc15e8c830256021c0498cd716ba31f45d88105191a11ec64482f905c6064442540ef979a00d454180ef011e320c01a8a8318520994085839b077e00d454184530c4215c42e283dd0552024463e40ef83aa2f3401a8e23150500d601a8109022230a40a18c82806b03bc01a82a3025e31dc148824b19060ac463e8c8d04b312440b7424b85220756646848d02dd04be229843d0556320c1228c7c81df00845b94035806a114c027853d0b8a04bc64185fd0c8e03bc5d88399191607040df8906825f04bc0a1c48d191904be61485f104b104ae0d4816f035230a4229815d071a2a0c0978c83028604ac5e680e7030606145ae8d75191104be1c68a83035205745948c2901fa0fbc0978291179a31dc1228c7d012e0aac6ba86a11912075429b4245891632320a1c38d150606a40ae8c29079e050c1228b5d012e0c7464682910cc6092a122cd7504890e36594805d027e0a446418c77068b02140488b5d0c9231f2132c08516b9039e0228c8301fa039c1df843d0a1a050c63b85710522171415181c107ba0e646454259991211d4646424b98ee091e0388c88848b06a404587f502dd086e1bf80e483db08446e741e98ca2322a0b5cdd30d8605ac0b88ad082ab10141c940f9848e293c464819710f5002e380822304522612003c00701f2072a003c00703d2360400582590436058c10c81c68017001c1f383ed02ba05bc0728009001605540e341e987ce0fb423b815d0b4605ba003c007099603e40b78163091a0d140f681e91a5a06cc007814c81f3071c0d98264800f001c0b780a7891a0cba003c3e70c1613341f68e2301ca001c07c821b0cea335c13184d5014e18f43c981f7121d029e38b80a70e2607c436e421b84360f9c1f680e50012335c0058e2307d6168c246848f029a09140e381b302aa022417c824b071a0f6c62d88f30f1d0e366388c6704520b9c1f483db11110b9e180861f0f61092e127838304961c0c10185950d8e02ac1e1424b849618fc02482e70f39091610d83e707da0394004814d041206f412f821c8437058c0ae84eb098a0e3410481bd048a097c10d44eb82c6019c0ae416582ca30540be8afa871b057409c8cd7091a1b94343816507b60e341cf4265875e1a74072800700120994275848d098a0534706825d03da09120b2c1650c9913ae132869d0355099634e84ea814f1c5c38982650b6a029c532469d8272))))) (q (q (q (ReplayFast.packedGroup 6 0x37920c3c15310421d0440e817f9b2617246718e45104a17542cd864f0fc23374315881f013e1f420a9c81b094e20740a9882512da0a6c2e587f1153a34e40b2cd090ff9054e29585030705050e253852b06aa118c1308a1e828308bc3f0413f882e0052020c9d11032010409f89568083275c46887a1131a01044ec8d930b920cc411f8e350b2e1874284818904520852020c0410f420d5c0a089d30bae2634684891d19ba23420a0c6e3131a18043d988d1123a027c3d0822b026a0674441413f818a26341188cd90f4104f60f985b6826b0d5c0f98e2e826708a420f801480a711fc24080528263309453282ab184504be1578b26825b00b40b7411f8392138c0e1409d88d213a2036cbd9055e2f42029cc79150e0aac6404019823a00640f7806d013a014c48b893506a2047c09b81a7122e24f41fd8e2e823f047400c820f00da02740298917126a02ac0f7893d1ab20f0c022892306be0fac18e857f1b3e302449884f1125a0b24181843a80a7047400c820f00da02740f780531b262aa42e485d50b9e011402485b10b3617ac08f81370c5e2424485835f061e39e41e78d5f1d51047e08e8019041e01b404e80531b2617542cd85cb0b5e07bc5548049008a18bc4858909082e0d7c1f5857f1b3e09f42e0890c80a702ac0f7891112660d4408f8053125e1d5c36f88a7033a1574022804912862482029c9110156014c49084d10aa6334c0ff88a680a71a5c095893f09e6014c453412b9b0204a63368443087e11a208fc137122202ac74680b0813b1dcc3b8876b03de0d2c1bb85d50b36027438a826e80330064036c7f70e761fcc3f78d930252047200cc06d023a1dcc3b8834b000a00643bb409d99da1daa00cc76f0ed61de40d08229082e006410a84ab083e1dec11587b280db04ac002835701560474096868d122e243c48a890b082e0ddc2e485cb0b9e334c2d785bf153a17ac036835f023e027427d836709e638d40638919045601cc25a838f1ae204dc2128e691479047e1ab856b0d3e0c9c022811f024a09f42bf864b026e39a4237409d8942245c20b890f0646072c2e08cd7121a35c4042864a80db0d5c1bb85cd0aaa16a42e585bf0b5e242c20b868b0d1e24241e6804905d2074c13f830b094a12a404e82b705be0ad416c83d100da0a64166412d834207f41ab83771c5e17542cd862f07f504ae08e893d122207f40d082291836315c4948417002a121c20f41298baa166c3174123847e048a08ec11d10c5048e289826e823b217442188550f9600144308129023a1d2c6c985c919a60d6403e88590eae048c3868864825321543e586670cd204dc42b88431a7e103c187823b033e17242e585cf19a616bc54e85eb0e96354423583591c6a0d9406080c30852109c03c84fb05b60b6442d80290571048e42a83570f961b4c08ec8550476210a08cc17502fa05bc18e8291185e122c04cc09101160e92040c09901020052088c23b047e23dc11d823f000a23ea084cc5d18ca0b5c1e9410395c205f45ea4101968e2c340b981e881ff05dc5ca40f599ae070413140ef8a6628d46cb817d1545039e0be8b5881af2ad40b98aac81a71bcc62b403582e200d2068cc071c5a1a6a050c58714dd026604c8a99164902660be86348103310c0b88b3c80a302842a7805080ff05f40b88c3280972c9c0ba8446808705943434041800a275201cc87110e621dc14b8874806b05d400a402b96f205ec56f402785c615a200ac0991506010c5ae8b2900320054641804b012a31f4158803300562ec4013839d0575006600a8c8300562ec4025811d0081005601581631762012c00a837f070200645418039179a04cc07a80f7001e054c01a811918aa07840ef821c806b005402580430056006454183ad18ee0e545948bb1004e00d45ae40398096010c5ae8b2900562ec40138015072a0eb463b80191506040c01ac0d700470aac16989af126d00660158bb100862d7459480630096024c0988c7d179a006464480a30046040200cc04316ba012c0988bcd0072024c63e8015075a31dc1ca8b2900562ec4013803500320b8403f818f18da10ac646407f85a6018c472807f0a8e084c66288e2804700541d68c771652012c0498c7d05a604c45e6804316ba10940c882e311be332c0a08c8c802b00ac0b180db009600d413c8bcd002a03f40118c89080e10041e2827703ca373c2308ccf01020e441f9402380862d7459480630046012a00ac04b0082010c5ae8035009609e45e6802b17622ca40318103002a3224011c0a301ad00560158bb1006a012c13c8bcd02062ca40218b5d07fa0a8c6468937002a14e46458567004500ae0158b72814700e40c885508057012c0158129006a06aa015c04b01ae2f3404c8a830096010c0158b5d006a06ac09a813918aa320c05c84ed06f6062c0c8818f17fe322463682191b9d0266047804a8057012c0158041811e2a0a015c0fd00862d745948063009600cc00f802b19060ebc0208bff03a2168c66b80e5179a322463b800901a204341e0827516e631540e081bd191631441d18099093a181429783ff0afa171c0a940418056320c07e8041179a043462a8b7301460704645832319ae31da051c02b190603f40208bcd021a31545b980d31652007c0218b5d0066018c66b81c118ee06f4645827518a20264290854d0b3e) (ReplayFast.packedGroup 6 0x3266c084250252032210dc29d0039054e2088152842f18946314215845209c20fdc24d097207ec1ae80ab198613642fc8cd31a4603340c1862c8427131c224844b03ff11a41f2410987ea04220b4c08905f1059e45281670cc20aa415881691525075e25e8494839b37ac17c41af82b629620cfc6b50d0906760c681798d5e18dc0ce81790dd9067631b86af0d2605f45858a22831311fc5cf417f867a0d7c604834307950596298801c82a708a400a413f84be093c261413d85860072076c51f0cfe17946cb8b9e816f08ec03e8309085e0bb406680b70bee0cd41b282ea81970bc41b3807d05e2140442883630ac20ccc17740c98c760072062cd87003901d61878e4b1bb634fa020c6a9090a2292010c15d095a36aa00ec041104601043a080210ffa007403a819d044a03241ab889114761fc4250800d104201043a0819d0192364c2ea859b00421ff41008d2b0fc10076020801d103d0106020801d004225740ce8231019235dc2824041833a032403a8021018a00144af87570efe04f402080ab0b92334c0ff88b0818b032c062819d0462032403a800501da1ea40c489dd1ad2248a076c19d0462032403a82e51aee1e9c04f81a10ea1032e0ce8231019235dc31840758192032c46e80cb00ea067401082cf12c501d6065882480430324010819d00ea08a40a980ed104204fc39088d8827f0084076819d02a603241ab87a68267107c114813e80eb06740a980ed13d500860ce81330192007406589e90dde1bc440f88d70476364c2e48cd306b2354403a80790182163c1ab85d70026107431580210a4504ce00e8505033a054c3d380ed81da067200ec165033a032400e81330e8205fc411416582661d0406481331042067400e81a5050e1f820a0c2431acd007600e87f1026703240ce801d0266248c450823b016504ce0ce80c9026608dc05987a8826703240ce8237034a04d200ec4530196067400e89ed139e103c099401d803a06bc0b28741033e067400e820106ba03240a081d6803b00743a0801d033e03246c985cb153a351c0b2401d833e07340ce80c9003a34240ce8e5b033a0324059819e803b0b9411880c5044a13d413581a71aee34146698589003a2a6a0efc23106d1067e3d48823031306740648d0912c2340466985c9197a277209eccbd1b261e8a065c13d019232f40cf8189019606840ce419f833a077c0cf80ed0192084c411418983be17240ce819f01da032c0c487fd0e1a22c20c4c4f30b962a742e48ce3033a077c0658195033e08cc3ac84f7044a1f440c4842509fe0fb418d8408827b06740ef819f01da032409e89590dd21b9c36d89dc83bf067406480cb03be207c4ed8cbd0b921c3446b41df833a069406541bb844a019209ec0cb027a067473e8504827b067c0ce80c901da1d0426e877e8197077c065813d019206743f0875d11b6048c0dd81fd0942081c423413d833a032c09e80cb0eb904f60648357027a2282065c1df033e0674065821501da141210ac0cb033a032421687a3119a1d02065c0c9033e067411e81df01da032c4e5807713cd032e0ce85db103632f42e48ce30196208a109c4dd12c1077e0ce80c903be152c10a822912c1077e0ce80c90a7e1d043fe8357046612aa0cfc19d02a60674064819f13ca208411f80b313d5067e0cf819c83ab10542548abc833b20340ea8383117e2664064878d1486176c055899306ee38d42e482f119a6142c02080cd084a0c6c0ce41d58192203435e86bb132e1e344c780ab197a17242e58cd30b5e07544c981df128a34244c58ea51212103c45f824d1a7a38d406683650182030c1d5807905b60b6414183230a4215ac34f853703ee24da0efc0c9131e32f42e48cd30c8a1e320eac0c9101a00144ca87570082263c65e85c90b6236044c5842513721ac20c3c227002903b606480ed0c02061c0ea87a90e8208fc06480770f3d07560ef882313ba08fc4668cbd1c6a10942e4833100e6075446d41e983fa068409141e784520df20efc2090366285c0ddcd930b962a7411485b2830f27b44ef8825069608a439088dc81db03240dd81df01da061c41140ed84220dac11b81e71c66131c6c085190eae10fc221804108d20e441f084e709d20d240f783770bae09bc2e48cd31a4633044da8d110362030c3ae88d30cee004c076841c83cf08dc1b587ab0dea1bdc4ef81e186ae364c00981f3083a04d466c85c90186334c07689b483bf2494348809f003106ee06481bb12461db448f88a10fe2364c2e4833100e6233421284f303ab0bc473780408377130411c81d5037636fa0eac8230b1a1ea20ddcd4106961e8a0a9c1af02a6208a0d7c0050191067e410823f01921e9c71a88d905e201042cb861d0a12109418d8d930b920cc40cec07305f103264c8819d019220720cec19d12b6264446a89e11a1224843d2881d139202b40f9823507b106764f08991044a13d440e80c504621e94680821708cd03264f189c9047e1e9405580c9033a08a44f0419d84da066446a40c9847e16442c98cd3153a03241b385f313c1064e27980be831f320459782d318f1062640e82290312063c0c8c51d00c9063e0208189103e061c3f88d0910361ff41a585ac8313061c3f88153104201043a08d930b962a740c486010ffa12fc00641898e82364c2e48ce3104a13cc41287e10caa)) (q (ReplayFast.packedGroup 6 0x87a001ccd71c42000c09e4019809603c4190400b8016036c719819f00cd002e01c80190b0a133c03387010016088c1148809000a25f201cc0190b0a003425884b30f661f5c1ea4019835201b426284c70a2210fc221809d00e2335c06f81ef08d2385c239847d084a04ac00e87570032065404780990072007a04cc001003a026407480a30ea6184c06488ea81470004114863f00921d6a04cc01d0206026418082e7061608a43c7409986de01242ab8573024d00e60008cd7003a1314229808302fa00e41148753111a032444a4083809a020c517843d1665020e34a82a9145901c6263851108e60cba036c1a900da07e40d4820f0c86315c124838901e6052c2398483091237ac0bb868100c22c6458b8aaf163a0414051406d835201b40fc80710ce2034a038c1a919ae019c2f0848309120b5432f82c30df2189400e406d8352083a033c00100860b545c7406580021b2457e40638586059c00e405588421014110404b8e320a9c1904041845633d2015c6c50039009e2b28c46803f01b4529401198720abc62040018022007c020843100aa0194033807100562eac5a58083170a012c0e78b89075200045bc818b08360db41698063004e14942a240018022012c03281cf0752015413c80008107000404a8065080a004402a8579039d00ae00880010056020c032840500aa15e2041c05500021774033801f00e2010432c816100222fe41d384310002008c04a8b8880e3022400040678002019c0448ab080cf000404a801f00820044591806500aa10c400081cf164a0aac1d48033035609e407e8adf009e100c29b8e091655019602a801f002201042188001002a019c02581cf04f612bc15585a70a7a019403886390066177402740718a6a06ac56f80fd0b41019600a84af0b4e14f4155817b00ca18e429a81ab16f203f435040658742177401140558082000402a806509220cba033cb2302f62eaa032c04100aa000400880a7039d0156008806500010106008800100820152032c4890906073a02ac01100ca01c400a805500020ebc09c85a300ce123c2468b2f179e323c64082f31399019e033800080e30004038813903561234021407180220196015800080ab000404a8001002236340e7401f803e27cc48d80110002010604a81cf0906019a00fc001003e1014489801f000200442a081ce803f00045158015150e004400f802b812a073a00fc00102f6290424680668023000400881a919ae01040b1832f091a007c0bc802a803f06344c18292802301040008055001200c40f28095011201c4032827b02c6147c0c885b909c2137c28b811b0d5e2e4c0e18011003d01c603280010a3e072c10681aa80ab0a34020801500020654032851f06be1fe414986e110a6015469b83b703de019428f855b0321012e04a80008083107c000848704660b245c74025858a0072000c041002a08e40ad8001003a01c42f280250232122c0978b22804b0004038804102b6179400e80150472020c01284e10a3d009600a804b01320abc012408384c61b82038c001003a056c02080150472020409882ab004b05d45914001808205bc0ad8001039e0ebc0ae809700e200941f7808301c901c66ba8d86804b0104000809702ba056c0e780151aea08c428281ad00ca0204293807106ae0ddc2ea859b014a221c181888a8003056c020801504720bfc18e831900ca000401285050ff206b46b385d50b36029403887d5111e001413184e1112d01c61f8851e804b0054025815d011602640ba823d16462ac456f80711aca2caa000c041002a104c1cf831d00ca0bfc151815b04720094131804102de03d433a80150826103403282390942000434481a309c208142da400180022212012c0150826103418e82ff054605bc07e81af0942070433a88530003078c1948025050a02e400041af863a0cb428f415b807e01060208dab04820a44120801d0082090c105822502b60abc0d7424184820c7420f42418482090e0208243083d06be0d78a2a848711fc33f415b9646056c5fc4241808236ac16481ce846b090412b84e48083107c1218235048a0c7400e8b9f05220102122c0971aea126211ac243090a08d2121c4051bd6025c2408578844b29941128c26847b2c8c21e8b26805700ac242849102de0054025831d003a08e4157811905222c8a11cca6502ea28aa015c1cf005608d41648daa846b025c6f581d684671b04751402b8352073c66b845308f6121c38386af0112007e00a802b072e08cc31c82b10dd6007c3234233949a2a1453f82fd146d08c6118846508ae30aa118cc2508b231fa083c1071795043e090810f178508be6298c1b02162f22112c2af1845014e1858d8e8083014c02041cf8586229400e410d863a0072046c79b044e1df2026c04d011e28c2026c2311682335c0468ab3166a04340de8abf163202e4026822e821b08c45a08045044a2bcc0e88ae319ae2cd45888233163204340e7811d067e06ac0f582c5003a2d1434a8491167508ce59381c1157e2d0c27c828905a208ba118c2250ce22bca112cb2719ae051c33082d51462025459d82c3044908be04a8b3a811b02340438b3b058628c4112c695003906c66778d92802f05bc66f8daa802707cc11b835106e235a465e81350b2e107400980c30b92160c66981b1002d04a6191817105bd) (q (ReplayFast.packedGroup 6 0x1d3404f8786817b013c0d284aa8163013c1a5873d1b2a1e2a056c04f00de10d4675406f809e1e0c2fa880080cf044410d8114809f1e14027806f12f6200c4a6803900020114540866a809f200c4a6886d0f0a013c4bd80390342019a027c86d129a1e140fe8039034200044be808f009e082460d407981e20452027c86d129a240c3c2804f0006253401c81a1114630bc28c897e80df00e44be88030f0a02ac4a686ab116e39fc0cc80b10026027c001825d1841013e009804f00de08dc05680b112f901be401804f80260d5c0f980ad034a03d40738809045a088c2ae804500010076077821b0039004e06c80e9002616ac4df4013835a03a400980d90a0a364c2e48cd3009e04dc0368e64809f03a446480e90a0a03640d689b31b26172c2d785c919a634f41b2804f01de2684185827f0ff20b62027c0e90a0a26cc06c81ad01d227046c985c919a609341ac807900e634444d68d3d018603041b28e350b9a15542e58a9d0b5e02ac36786d113421fe427d813100de148429b804f06460b6417f830b0177086c17b404f86ae02f46c280bb03ee013a098c35705b60b7417f830b04fa0c8c10d860d022504be10b813c8257145400040f5846e04d2014c0f502dd008e0148022824f1be4000411b869634ea08cc2a305190076163801c822b0afc00e411385820072088c3170039043e18c801c80b7016c00e410787de0072082c3eb0039017602e801c82070f8c00e405980b20072079c2a1003903c614f801c81df0d7c00e40af841202ba074c1ad0a0a03a409b80d901de364c2e48cd31a02004c684813312cd03be06c80130b56286c0d680e9026e14146c985c919a63404036898081d3036411b81ad01d21414388813481d303a40d640e781ce011403d40e980f6011428280e79b260d5c05681f31aad0366409883d026620aa03dc2290001004e0d6801301b214141ab83770b92338c07380e9107e20ec03d87e681d3039c07480d9035a1414009800502222874396872b03cd03a60d6801301de03640d6801301d200140888a1d00ee280a074c0d9002603a40d640ef902600144df40e9907e050c41d40d9802616740d640138a3a06b40738013107e03a406c880481d320f44188cbd0b92338c722813704120d2c27981b3038e128411486fa81b306ec41e401381ce06b428280e9026e16340f987331426036400940e98a0a06b4074861501de35dc4b940ef835a1414074861501ce32f42e48cd31a02260465e85c919a634042cb860f1c6a17cc4b340e9841206b4282835701ce14740d980410bae03a40e181c709422a4410481b3038e12cc1108d970bca1c2c06988a904da02e407740e9835a28445098077073d039e4e181ad138226cc40986cf0da214140558d930b9217346698ce30aaa23244d08253019607542ef8cd91cbe0d644d68425086e10cc06080c3097601cc03c8ccb0b8614bc174801c81bf114c28f40db87e20072006c443087e11a400640cb8872032a06cc26b0cfa284206bc6b90aee05c40ac8af081a3039c06b40c994ba0aa41588a5a816b303c60582ab14bd0046161801d016a03240088a6a81930aa41588a68816b0b0c05a801c80bf032402f86bf160503265918bab02da308a05acc4114da0aac61d409d813a0002053c0031b2d02962268ca88133088c00040838106026401a8c228147111c01a852d164d028600080990556027605085870bcd0266041803502fa30f2049c2af06e9021e00181aa81072c0c59b8173164501b6104825501b201b2038cb4f030a2d5a036c4d30b0a1ab40d98cf90a3e101c10480b51cea07fc2f14067800201143354065845e043c0838c2680c71b3400c405f82e205dc5cb4043973e195c2f24039808600e2026cdab037a0882025cd810886131c21f839107c20272021c223045225f201cc9bb044e253200fc469099206e2005c2690d4a04540898a46801308240e240038006121c24684910012002c04780628017010c00f81d1035200240018491091a121c229800b0206023c161801d010605f40078ca8801700240018491091a002c00e808f0585002e00f81d10006121c0048491091a11ec0d48039009a05f46598ca300162f5c169808705f2057c5b04039854606a400f8003090e002415882a9007238841c0805f02a1007e001848700121244246808f0d5e09ec00082c3003a0ac415480388013022404780430012000c23d8491090e06a466b816305f209ec246804b00ca007c0bc8983051d019634d8df10452098432e849f0a320cdc107404b8d3609ec19e85170a3605fc0bc849f045237c2021c08f0001002600184870352335c0b1800907020edc0a782190391002666b800902c5007e66b8163005e0672004c293001205340a882190392047c1c5400f8af6327a005caa10556328a001c1a9001e002c12e801901a211cc241848902ae174c001400f801e010c007801f065d00e6516817d1525007e007801f08ee123c00581a919ae388c000816907b600e44d2880f1182267c4d385ff133500e611488890f6220b44ff81e9140d007e1978039012a00040e881a919ae114c161801d0db2007c0be80828073002c0d4808701263884249837f0702108c2288d7100bd003e24480390352120c0058405029619c4210823307620724007838501ee06cc04782c300ca04fc00e40398016) (ReplayFast.packedGroup 6 0x4ee08481ed003503ce09d805281af05bc1548083017b0eec33240b780a6335c00a82d10105020606b816b0cae0202003c0dd09c2001a012c0f30049004e05b80128167114c059401788a6005a02dc45300b5016602c8012808302f4009400d8082003200fc01f00190026004800c827f084c006404b8026012c006406d801a114c036404d809a003209bc211046900e61088038826b075c009408d8422023202ac055001903b622980ec800f001c00940f988a603e2099c189002504c622986d48257114c3884129843a0032093c5e90025048e24b80128243114c20f409f813e004a08ec45311e104660098601001904566c08012822738cc0064111843e0032086c20700190426108856c820f342400641058a32004a081c485002503f6238801281ef110400940e987da004a073c4450025037623f801281b3086400640c983660032061c4530a3903062088186816f027404185e5055e122c05140b5812e37ac03440b381da02cc6c14069800200440ac80688167179422d8b9e815f05ac02f82a91ba901e60778078815b017404b40a987660eb400d4017812a05bc1d98016814f0884006407780d604f44fa8c5e80d301a409e406b945201ac52b8a7302e205dc0be8a63147e029c53c406b828e049a034c0c9016900f60348097007a37f47078053003501a60ec8deb158a006a02dc41f04f5016608281110039014e1da8e208007000c009404f820e004a024c6ad0019008618d80128037115400cc495002500360068053009e02cc00c805900922aa403540198036008400c4059809e016c65e85d50b360034029806900b2202c38787dc80df086c087811280d7006c035405980d2013c02d8cbd0b92006c059805300b20004114898880d3006400d8069002603040564069803601a4035c07b101101a6027805b197a17542cd80b300363a0403d88ba80b7006c059800d009e0d5c029806f0032252c400890106ee2aa42e485d50092166c02c8977018202bc009405982460cc40ca81a700e602c404b401b81660034027804500362aa4400401b803202cc027804500ee132c0478047010a02440068357197a356455485cd01520cd42d4809b041206dc3ff84a301de016c02c81dd068e01a400d80f10212055403540b3803201bc006805303fa23fc010804f129606dc65e85cd0aaa16a404780850122132c04d86a303de03f44a380b301de016c02c81dd00d2006c03c806b0726101c20288af01ee0a02059c045005e162c185827f056e048461c40af9d0222d2029c0af0032014c010804f001a02cc1ad83770b9616fc106807b101225d44b580b704fe162c185868309420b2406180950256195c1314053809e0034059835b00320ddc2e585bf041a024404780dd00a6252c06c894681bb023c048804f001a02cc1ad801906ee172c2df820d12ea25ac06cc30b0d06038c06c405381660064017808f0122013c006835b0452014c39080d501b20c2c45940d98102194c06b4053809e02cc40080530ffd02de027800d01660d6c00c83770b9616fc34f8045004201ec4ba81d312d502ce027801901b6017401080ad00f6059440489750942078c13e813d017a043c0098971016e22ea057c0af0165031e08280128187031c1c34079820601e2057c01910d601bc08e804f10d2030c4338cbd0b962a7405781db10dd031e05c8c5c818702cc00c80ef009e21a4185804f001a1f34055886b10ce01146ac808f012221a4017827f0e4a31ca059c86700f621ba03bc06f001a240431387ec80df01bc3518077003200343fd80b3013e013c43381f71552011401040b380de1fec00689550b1a013a03bc00d009e0d5c037801912a60ddc2e585af0026251c207830f0042252c03b827f1b0a162c01787df011e02440948c3880ef0034022805d0bb2219a00cc0b31172013c05988070c0e08ec00680ab12d200641958d9312de172466980cd00e6261403b8e83002502ce0278005001a181c404804f06ba0ddc2ea859b040208543ee4019809e02cc4aa8951001a1fec00c81488167013c00680b3130a262466d88088167030c303851b009e02cc063800d100e364c2e4873504ba004c0018c370e1a22e2061c607018602cc02740c38186031e027800502862002061c987001a201c55b804e80ef181c229804f026601da060c0ef020a0824277402f805e0462059c609101501de4b480050ffd01a61648a8f0525019e009810500cd00363c087890e7a013c3be80050f0e00343c5823f00ed00363be806f0ed201a40098629001a3602049c21b021e0bea034c73d0f121df4027884d0165018e65e85cf0bd60d2c05c8cf3152206d427c809301dd008602780c10186004c457877d0ff602ac4a583510bb60ddc4aa85c90b96334c2d885af12a60d6406383651bc6252406e80d900d2022403184490041037617f810f152a251a060c0c3115e1fec039807d1292036404a80c081b3013c04b81950026251c2cc8074818722bc3fd877d0006013c6c985c919a616c406180d906b201cc04b40d984561ecc00c40c3863604344a38617129103064a5810f128e107c13f816f0592020a05ec10d027902c60868012815b01bc03d890480df01bc027836b015a08dc3c486b70d6607844ba40ad901201be11480ad00de07c40fa81f303de013c1a5873d016208dc06e80bd0026)))) (q (q (ReplayFast.packedGroup 6 0xa6382839f00ca203c014809501122304043824d1a22083462c899b01a6143c17c402980ca19d41068028813302643c7409b80ca000204cc99f101e268c04c806d013502664cf880f1b26172466980988137269c03088c0813339b44604007801a001c010801b006e019404bc009012a32ba046c10f003901ee08780c48003030400040798166000200bc0170001016e02d800080c7018c000406d80da000203ac075000101de076800080e303e4000406b82620002034c12b0001019e69f800080cb048400040618bb6000202fc40b0001016608e800080af209c00040558bf60002029c6a70001013e66e8000809b0d3c000404b9c960002023c3730001010e0cd800080830694000403d885a000201dc413000100e62088000806f103c0004031860a0002016c30d000100861878000803f0c44000401b81be000200cc46d0001004e0618000802311bc000400d800204840a9400b808e232a004c0430cfd001e47e8810800b09344da4003800615d440788c1133601f45a7400386f2172466985b10006001443a87cf1a222112002c3790b92334c2ec873f0f2234443ad40038fde227c486807d00e236e2000c007000600040028091010a04b4040816f1c46028c06b805d1c420ee405d816f19ae098c30840058002000c0b78001000e002401c8003000a025c04081350016013c0638cd70e0a006412d8083082e041c16981f9041e2c6a005c30b01421c1466b80311af9001600080b1011a00c405e4001802200041c280070006024404280f301022e7c0998dab01fa3754202814b039a108403080a9015e017c02e828b1c2637c400f810b022e2b0a000c0070012000c0008091010a020401080531c46195c01683b500ba082c332830b0552230433d81808003000432b8003001900060008007001200e40018b9f0266002c0a287cf000a1c24082863d0192070a003c003000e006c01b8013004100de00d8007007200240018091010200840298657005a0ed402e829300aa0c2c1a0839e804336ac20284210762072a00dc007070a002400181ef003601140488085010203cc5cf8dab026603f4202814b1baa108403080a9015e017c056828b1c26007c0d081990f922aa43a4401f84e62ab456d87c7158d006e003801180060044009c657001b003433f401180062e7c0268dab020608cc05a4007801200e40018007002201ec0b782c9038207bc00f826304561eec4778357033238ba008c0070072000c048816f0bca0acc093801f0a1e097c1048018800f000c0038091010a04b40b7815d0cea0204711801b0146108c06b8061015a0b24072803d01060ee4145810109ae004405b806515622b7c57f8183109100461148267055a2aea003c00302de004c001816f000e0b240084007800600e401b80210bca19d400381f88043000c004807b01d2013c010830b010100de08380c9038e1794270801880432814002882c803f06f409440118006073c020801104ce01ac03b82ab025d004e05882c900250036081865701ba0b24034400980ae002441b88290072007c08388390fca00340c9401f80121fcc0048829003e20dc02b807b0452105c04880150bda186c41c8105031d007e00488350e8600e402b8037106e080400f87f3020e20e410184b6803f015c004883510521d0c01b80e1106e080425c855919860c1c06780450c0609f4020859b009e094431587e480130024001804b0033174428d804280130064025803900ae019c00488e311ee23d4476803b114e08a420b80c904120054010805501fa2b52004c04b0032019c02b8203007201e44ff8a19141e00241b38d510abe334c2df85910e1e225402c834d094204340cc8d331279002603c804b14321c8c00c806700ae080c01c81991a6624f406482090042109407380f707ae007c23481fd0012038c44a4021804200e400180a705ea073409181ea80f3012c00c80670156015c101802105c2000c11481990102158c1368593153a01e41b385f3140101e6114819904da13cc05f8bd30dfa1bfc1cf8315086e10cc27e85bb09b5019e02b82030f821ebc3b081930f85016602e80588033015c0018019018e03a40268e2300f61f044ff8a09141e0c9444a404d826605ba00cc04b0072044403c804b000619cc026840502de0064164806680f3000c1c2816f01460b24041808d01020aa403c408d8006019e04880130161013600180430072044c025801f08d219cc02680910162040c0b783bb002501360018043009600e402b81270012160406a811f01b2126c33780ff1841012e01c80030226019c082804b00860132033c0670072015c3df87d313fa02ac083893b046e07cc1ec40678072015c26a8d73115a019c083892880cf224c26a8037094e07ec4714057902223f43ca803900061b2c4638057137a045408c809f020a24e443c8e17032e2f1a02bc9b1118e094c4dd84f3019626ac02b85070c3a28841ac80730c3202ac663836100420dc41a88339052a0bda02bc021007213044888067084a0be403983590abe16fc02b40678982244401c850b0b7a015e4cf8209019226c40e182c900ae285c1a6405781de019a023c79b00ae205201cc003008e000404c82270072023440a88cb00af06c4736404781220214023816f02ba388c09d4047808e04246d58137005a014c04d80570cb5) (ReplayFast.packedGroup 5 0xec0148087001e32a2030c10f000d00060a0800080bf077c000405381ea0002002c71b0009000e001805280bb0f6c002404f809e000202dc63b0009015e00182ac80ab35ac000404b80960012026c223000101060208000808b000c498403b80760012018c031000900b6016800480430084002403f8006282201cc0030f6d00de0018746806b000c3b2402f84760002015c00311d5009600188f48047000c455401d800620da00cc0030fd1004600187f6801b000c4204007800e000c0028169084a06540068075106d003e09c805a801b01940018001000a001c0068011003a003c1e78195005a109400c85ef1a061a6403588f5047600ec64d401d82d2001a008c01100090036002800d0023003c016800500ca00ec657400f800e022405d400d801a003c00e801a801f023c003400d800e0654002802d00ca00ec00780a4800f001c164800d0176021403780ef00ed0036002802d0101000e00680018006000404d89ba801719d4092809c8003000c03280010015001e032816e8007001c008800300da24444638023049a2042011c0050006001c00888c70086008c4d589bb006e26c40898025010e025404482f705f20cec09f4025800a019400a800902de2c2403f82c900d6020c13f807a8047001400189bb006e204400fc00500fa0132008c003004626f2001c065000a008403385cf0bd6007c0098057006a01d400884250092000c0078091012a00fc017400f9886023c02d82c9001d000e002802100ae019c2e785eb00220f3c03a8425000e13540778039000600a404a8a6f02de2c241648083005600941ef80f101f62f12014c0290592016a001c0050042011404780850122017470880028073043c0498085003900d6002805700ce172c2d78021000e00d402182db05be0b2c462827f00e2230c06d805d011900be002802114de14a40084029879e00a200fc0050042015c00f8caf012a01e2014c00f0279001e002800704b5008e00280230eb61e5403385c900aa1cfa011c00500460bfc0168021006220444d580ab118e00f412989bb0bbe187451080cd00e602ea011c503003f007c00980950011007e0328057002632ba002c01f000a269200fc00513fe007c00280230052281c03088e6805300a46808cd30b9232f41cf4029800a041c496806901e9008e002882c803f1ec4002c00d0f1e0194407899f1b26172c54e85c919a61c1404c890b0b1a269c263839f0072005401481ef11e607dc4608d4906ce13ec02f8043000a007c08d869f1582008c031401f80ca02e400f832300ba00bc0478c3c803f019400a8a33013a05dc04a8a49148a0b2409c801f0279)) (q (ReplayFast.packedGroup 3 0x1a6c64d82c90011000601d8065002a01340058043003e00bc002802d001a003c00980490002001c1648016801f019401d8096801b019400685e5012a0172006c03b00ca0054026800b0086007c0178013009200040038009801600bc0218005012a022c0488009186605bc013806b00b203aa005c01d000a0d4c2e785eb0baa166c021802d00aa012c212803d001a0124008804f006d0006010803f00720004022400580c200ec0208065002a00840078c43189e006c26a808b012205bc0688a6f00660b245b7808300ae001427084e3037e028c33a800b00a23062007c061001e00860108031007d003e047809500ca) (q (ReplayFast.packedGroup 1 0x4012800700120004002802d008200ac00c805b00a6017c21280030092008a005c0010049002601a800180ca00ec005802f000a00b4007800100d6) (ReplayFast.packedGroup 0 0x809500160004002803b00820194023816f079e0b2404880268003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19259 : (runProg 6 (evenMask 217) (s19259,get4 s19259 0) p19259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h70 h72 h78 h80 h87 h90 h94 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u74 := (R u110 (R u80 (R u78 Z710 78) 80) 110)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5262 u79 79) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1432,(R (R Z5831 u102 102) u112 112),Z1432,Z1432⟩,⟨(R u49 Z2682 49),(R Z7602 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3863⟩,⟨⟨(R u72 Z330 72),(R Z5382 u102 102),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1743,(R Z6851 u94 94),Z1743,Z1743⟩,⟨Z2878,(R (R Z7786 u64 64) u94 94),Z2878,Z2878⟩,(R Z4408 u87 87)⟩,⟨⟨Z991,(R Z5657 u106 106),Z991,Z991⟩,⟨Z2050,(R Z6974 u70 70),Z2050,Z2050⟩,(R (R Z3184 u46 46) u64 64),(R (R Z4632 u102 102) u112 112)⟩,⟨⟨Z1151,(R Z5748 u126 126),Z1151,Z1151⟩,⟨(R u113 Z2507 113),Z7411,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3575,(R (R Z5004 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5282 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1517 u77 77) u94 94) u125 125),Z6007,(R (R (R Z1517 u77 77) u94 94) u125 125),(R (R (R Z1517 u77 77) u94 94) u125 125)⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R Z7652 u94 94),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,Z3910⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5523 u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u107 Z1819 107),Z6874,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2946,(R Z7822 u64 64),Z2946,Z2946⟩,(R Z4513 u96 96)⟩,⟨⟨Z1007,(R Z5675 u112 112),Z1007,Z1007⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7001 u70 70) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3317,(R (R Z4701 u112 112) u126 126)⟩,⟨⟨(R u22 Z1212 22),(R (R Z5764 u96 96) u102 102),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u49 Z2528 49),(R Z7444 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633,(R Z5022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5312 u79 79) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1583,(R Z6784 u94 94),Z1583,Z1583⟩,⟨Z2816,Z7673,Z2816,Z2816⟩,(R Z4120 u76 76)⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5543 u87 87) u96 96) u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1885,(R (R Z6913 u70 70) u74 74),Z1885,Z1885⟩,(R u43 Z3018 43),(R (R Z4557 u96 96) u102 102)⟩,⟨⟨Z1033,Z5702,Z1033,Z1033⟩,⟨(R u107 Z2238 107),(R Z7027 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3375,(R (R Z4928 u76 76) u79 79)⟩,⟨⟨(R u90 Z1348 90),(R (R Z5784 u96 96) u126 126),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u49 Z2588 49),(R Z7485 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3716,(R (R (R Z5049 u76 76) u112 112) u126 126)⟩⟩,⟨⟨⟨Z194,Z5360,Z194,Z194⟩,⟨Z1626,(R Z6817 u64 64),Z1626,Z1626⟩,⟨Z2852,Z7750,Z2852,Z2852⟩,(R (R Z4248 u79 79) u126 126)⟩,⟨⟨(R Z907 u26 26),(R (R (R Z5560 u87 87) u102 102) u106 106),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1996,(R Z6953 u70 70),Z1996,Z1996⟩,Z3089,(R Z4592 u102 102)⟩,⟨⟨(R u22 Z1101 22),(R Z5723 u126 126),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u45 Z2308 45),Z7163,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3464,(R (R (R Z4974 u76 76) u87 87) u112 112)⟩,⟨⟨Z1391,(R (R Z5809 u112 112) u126 126),Z1391,Z1391⟩,⟨Z2659,(R Z7569 u94 94),Z2659,Z2659⟩,Z3799,(R (R Z5226 u79 79) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5266 u79 79) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1443 90),(R (R Z5845 u112 112) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2734,Z7612,Z2734,Z2734⟩,Z3873⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R Z5395 u102 102) u126 126),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1756,Z6856,Z1756,Z1756⟩,⟨Z2882,(R Z7791 u94 94),Z2882,Z2882⟩,(R Z4420 u87 87)⟩,⟨⟨Z995,(R Z5663 u96 96),Z995,Z995⟩,⟨Z2057,(R Z6978 u70 70),Z2057,Z2057⟩,(R Z3235 u64 64),(R Z4648 u102 102)⟩,⟨⟨Z1158,(R Z5752 u126 126),Z1158,Z1158⟩,⟨(R u113 Z2513 113),Z7417,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3589,(R (R Z5010 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5287 u79 79) u102 102) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1534 22),(R Z6721 u70 70),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨Z2794,(R Z7656 u94 94),Z2794,Z2794⟩,(R Z4078 u76 76)⟩,⟨⟨Z512,(R Z5528 u87 87),Z512,Z512⟩,⟨Z1849,(R Z6887 u70 70),Z1849,Z1849⟩,⟨Z2963,Z7833,Z2963,Z2963⟩,(R Z4533 u112 112)⟩,⟨⟨Z1016,(R (R Z5682 u102 102) u112 112),Z1016,Z1016⟩,⟨(R Z2178 u46 46),(R (R Z7005 u70 70) u94 94),(R Z2178 u46 46),(R Z2178 u46 46)⟩,Z3321,(R Z4708 u112 112)⟩,⟨⟨(R u72 Z1246 72),(R (R Z5768 u96 96) u106 106),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u113 Z2549 113),(R Z7453 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3654,(R (R Z5027 u76 76) u126 126)⟩⟩,⟨⟨⟨Z161,(R (R Z5332 u87 87) u102 102),Z161,Z161⟩,⟨Z1587,Z6789,Z1587,Z1587⟩,⟨Z2827,Z7679,Z2827,Z2827⟩,(R Z4208 u79 79)⟩,⟨⟨(R Z747 u16 16),(R (R Z5547 u87 87) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1889,(R Z6936 u70 70),Z1889,Z1889⟩,(R u107 Z3033 107),(R (R Z4568 u96 96) u106 106)⟩,⟨⟨(R u22 Z1044 22),(R Z5710 u96 96),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2242,(R (R Z7033 u64 64) u70 70),Z2242,Z2242⟩,Z3388,(R (R Z4938 u76 76) u87 87)⟩,⟨⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R Z5791 u102 102) u112 112),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u113 Z2614 113),(R Z7522 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758,(R (R Z5194 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5365 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1647 u64 64),Z6822,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R Z2861 u64 64),(R Z7765 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4267⟩,⟨⟨Z941,(R (R Z5565 u87 87) u102 102),Z941,Z941⟩,⟨Z2017,(R Z6961 u70 70),Z2017,Z2017⟩,Z3100,(R Z4599 u106 106)⟩,⟨⟨(R u22 Z1105 22),(R Z5729 u102 102),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z7226 u64 64) u74 74),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3495,(R Z4991 u76 76)⟩,⟨⟨Z1409,Z5813,Z1409,Z1409⟩,⟨Z2669,Z7573,Z2669,Z2669⟩,Z3825,(R (R (R Z5233 u79 79) u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5272 u79 79) u96 96) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1466,(R (R Z5858 u106 106) u126 126),Z1466,Z1466⟩,⟨(R u22 Z2749 22),Z7619,(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3879⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5407 u106 106),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1781 u106 106),Z6863,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2886,(R (R Z7796 u64 64) u94 94),Z2886,Z2886⟩,Z4478⟩,⟨⟨Z999,(R (R Z5667 u96 96) u112 112),Z999,Z999⟩,⟨Z2066,(R Z6987 u70 70),Z2066,Z2066⟩,(R (R Z3258 u111 111) u125 125),(R Z4668 u126 126)⟩,⟨⟨Z1167,(R (R Z5756 u96 96) u112 112),Z1167,Z1167⟩,⟨(R u113 Z2519 113),Z7424,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614,(R (R Z5014 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5299 u79 79) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1575,(R Z6726 u70 70),Z1575,Z1575⟩,⟨Z2801,Z7660,Z2801,Z2801⟩,(R Z4086 u76 76)⟩,⟨⟨(R u43 Z531 43),(R Z5533 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1856,(R (R Z6892 u70 70) u94 94),Z1856,Z1856⟩,⟨(R u90 Z2976 90),(R Z7842 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩,Z4540⟩,⟨⟨Z1021,(R Z5691 u126 126),Z1021,Z1021⟩,⟨(R u43 Z2221 43),(R Z7012 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3333,(R Z4716 u126 126)⟩,⟨⟨(R Z1279 u26 26),(R (R (R Z5774 u96 96) u106 106) u112 112),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u113 Z2553 113),(R Z7457 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3680,(R (R (R Z5034 u76 76) u102 102) u126 126)⟩⟩,⟨⟨⟨Z165,(R (R Z5338 u87 87) u126 126),Z165,Z165⟩,⟨Z1591,Z6802,Z1591,Z1591⟩,⟨(R Z2839 u87 87),(R Z7701 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R Z4220 u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5552 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1955,(R Z6940 u70 70),Z1955,Z1955⟩,(R u107 Z3042 107),(R Z4575 u96 96)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5714 u96 96),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u43 Z2246 43),Z7091,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3417,(R Z4943 u76 76)⟩,⟨⟨Z1365,(R Z5797 u112 112),Z1365,Z1365⟩,⟨Z2638,(R Z7551 u64 64),Z2638,Z2638⟩,Z3762,(R Z5199 u79 79)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R Z5373 u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6833,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2868,(R (R Z7775 u64 64) u94 94),Z2868,Z2868⟩,(R Z4376 u87 87)⟩,⟨⟨Z971,(R (R Z5576 u87 87) u106 106),Z971,Z971⟩,⟨Z2022,(R Z6965 u70 70),Z2022,Z2022⟩,Z3104,Z4607⟩,⟨⟨(R u22 Z1109 22),(R Z5736 u126 126),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7257 u74 74) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3506,(R (R Z4996 u76 76) u106 106)⟩,⟨⟨Z1418,(R (R (R Z5823 u102 102) u106 106) u112 112),Z1418,Z1418⟩,⟨Z2674,(R Z7588 u94 94),Z2674,Z2674⟩,Z3842,(R Z5249 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5278 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1503,(R (R Z5868 u112 112) u126 126),Z1503,Z1503⟩,⟨(R (R Z2781 u102 102) u126 126),Z7639,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z3883⟩,⟨⟨(R u1 Z414 1),(R Z5415 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u43 Z1793 43),Z6870,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2891,Z7803,Z2891,Z2891⟩,(R Z4496 u112 112)⟩,⟨⟨Z1003,(R Z5671 u96 96),Z1003,Z1003⟩,⟨(R u72 Z2082 72),(R Z6996 u70 70),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z3295,(R (R Z4688 u106 106) u126 126)⟩,⟨⟨(R u22 Z1203 22),(R Z5760 u96 96),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u49 Z2524 49),Z7428,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618,(R (R Z5018 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5306 u79 79) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1579,Z6742,Z1579,Z1579⟩,⟨Z2807,Z7667,Z2807,Z2807⟩,(R (R Z4104 u76 76) u112 112)⟩,⟨⟨Z579,(R Z5539 u87 87),Z579,Z579⟩,⟨Z1863,(R (R Z6904 u70 70) u74 74),Z1863,Z1863⟩,(R u43 Z3009 43),(R Z4548 u126 126)⟩,⟨⟨Z1028,(R Z5698 u112 112),Z1028,Z1028⟩,⟨(R u43 Z2225 43),(R (R Z7021 u64 64) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3352,Z4728⟩,⟨⟨(R u90 Z1287 90),(R (R Z5780 u96 96) u112 112),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u113 Z2557 113),Z7474,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3690,(R (R Z5043 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5356,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z6809 u94 94),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨Z2844,Z7744,Z2844,Z2844⟩,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5556 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1964 u46 46),(R (R Z6945 u64 64) u70 70),(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R Z3075 u64 64),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨(R u22 Z1097 22),(R Z5719 u106 106),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u43 Z2250 43),Z7114,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3437,(R (R Z4968 u76 76) u87 87)⟩,⟨⟨Z1382,Z5801,Z1382,Z1382⟩,⟨Z2648,(R Z7560 u64 64),Z2648,Z2648⟩,Z3767,(R Z5207 u79 79)⟩⟩,⟨⟨⟨Z317,(R (R Z5377 u96 96) u112 112),Z317,Z317⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6844,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2874,(R (R Z7781 u64 64) u94 94),Z2874,Z2874⟩,(R Z4388 u87 87)⟩,⟨⟨Z986,(R (R Z5582 u87 87) u126 126),Z986,Z986⟩,⟨(R (R Z2046 u101 101) u111 111),(R Z6969 u70 70),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,Z3176,Z4620⟩,⟨⟨(R u22 Z1113 22),(R Z5743 u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z7402 u94 94),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3553,(R (R Z5000 u76 76) u126 126)⟩,⟨⟨Z1422,(R (R Z5827 u102 102) u106 106),Z1422,Z1422⟩,⟨Z2678,(R Z7598 u94 94),Z2678,Z2678⟩,Z3858,(R Z5257 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5263 u79 79) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1433,(R Z5832 u102 102),Z1433,Z1433⟩,⟨(R u113 Z2708 113),(R Z7603 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3864⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z5383,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1749,(R Z6852 u94 94),Z1749,Z1749⟩,⟨Z2879,(R Z7787 u94 94),Z2879,Z2879⟩,(R Z4412 u87 87)⟩,⟨⟨Z992,(R Z5658 u112 112),Z992,Z992⟩,⟨Z2051,(R Z6975 u70 70),Z2051,Z2051⟩,Z3211,(R Z4636 u102 102)⟩,⟨⟨Z1154,Z5749,Z1154,Z1154⟩,⟨(R u113 Z2509 113),Z7413,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3578,(R (R Z5006 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5283 u79 79) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z1521 22),(R Z6716 u70 70),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z7653 u94 94),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,(R Z3918 u87 87)⟩,⟨⟨(R Z483 u26 26),(R (R Z5524 u87 87) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1837,(R Z6880 u64 64),Z1837,Z1837⟩,⟨Z2947,Z7823,Z2947,Z2947⟩,(R Z4514 u96 96)⟩,⟨⟨Z1008,(R Z5678 u126 126),Z1008,Z1008⟩,⟨Z2175,(R (R Z7002 u70 70) u94 94),Z2175,Z2175⟩,Z3318,(R (R Z4702 u112 112) u126 126)⟩,⟨⟨(R u22 Z1214 22),(R (R Z5765 u96 96) u102 102),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u49 Z2530 49),Z7448,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3635,(R (R Z5023 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5328 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1584,Z6786,Z1584,Z1584⟩,⟨Z2818,Z7674,Z2818,Z2818⟩,(R Z4192 u79 79)⟩,⟨⟨(R u45 Z633 45),(R (R Z5544 u87 87) u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1886,(R Z6932 u70 70),Z1886,Z1886⟩,(R u43 Z3019 43),(R (R Z4560 u96 96) u102 102)⟩,⟨⟨Z1040,(R Z5703 u126 126),Z1040,Z1040⟩,⟨(R u107 Z2239 107),(R Z7029 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3382,(R (R (R Z4932 u76 76) u79 79) u112 112)⟩,⟨⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R Z5785 u96 96),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R u49 Z2591 49),(R Z7503 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3719,(R (R Z5050 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5361 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1627,Z6819,Z1627,Z1627⟩,⟨Z2853,Z7754,Z2853,Z2853⟩,(R Z4252 u79 79)⟩,⟨⟨(R u90 Z924 90),(R (R (R Z5561 u87 87) u102 102) u112 112),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z2006,(R Z6954 u70 70),Z2006,Z2006⟩,Z3091,Z4594⟩,⟨⟨(R u22 Z1102 22),Z5724,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u45 Z2309 45),Z7167,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3465,(R (R Z4975 u76 76) u87 87)⟩,⟨⟨Z1397,(R Z5810 u112 112),Z1397,Z1397⟩,⟨Z2662,Z7570,Z2662,Z2662⟩,Z3800,(R (R (R Z5229 u79 79) u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5267 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1448,(R Z5852 u126 126),Z1448,Z1448⟩,⟨Z2745,Z7613,Z2745,Z2745⟩,Z3874⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5399,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1778 u102 102) u106 106),Z6857,(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨Z2883,(R Z7792 u94 94),Z2883,Z2883⟩,(R Z4473 u96 96)⟩,⟨⟨Z996,(R (R Z5664 u96 96) u102 102),Z996,Z996⟩,⟨Z2060,(R Z6979 u70 70),Z2060,Z2060⟩,(R Z3236 u64 64),(R Z4652 u106 106)⟩,⟨⟨Z1160,(R (R Z5753 u96 96) u102 102),Z1160,Z1160⟩,⟨(R u113 Z2515 113),Z7419,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5288 u79 79) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1572,(R (R Z6722 u70 70) u94 94),Z1572,Z1572⟩,⟨Z2795,(R Z7657 u94 94),Z2795,Z2795⟩,(R (R Z4081 u76 76) u96 96)⟩,⟨⟨(R u43 Z519 43),(R (R Z5530 u87 87) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1850,(R Z6888 u70 70),Z1850,Z1850⟩,⟨(R Z2970 u26 26),Z7834,(R Z2970 u26 26),(R Z2970 u26 26)⟩,(R Z4534 u112 112)⟩,⟨⟨Z1017,(R Z5683 u102 102),Z1017,Z1017⟩,⟨(R u43 Z2212 43),(R (R Z7006 u70 70) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3323,Z4709⟩,⟨⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R Z5769 u96 96) u112 112),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨(R u113 Z2550 113),(R Z7454 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3660,(R Z5028 u76 76)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5333 u87 87),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1588,(R Z6792 u64 64),Z1588,Z1588⟩,⟨Z2830,Z7682,Z2830,Z2830⟩,(R Z4212 u79 79)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5549 u87 87) u96 96) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1892 45),(R (R Z6937 u70 70) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3035 107),(R (R Z4570 u96 96) u112 112)⟩,⟨⟨Z1068,(R (R Z5711 u96 96) u106 106),Z1068,Z1068⟩,⟨(R u43 Z2243 43),(R Z7073 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3390,(R Z4940 u76 76)⟩,⟨⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R Z5792 u102 102),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨(R u113 Z2616 113),(R Z7534 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759,(R Z5196 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u77 77) u101 101),(R Z5367 u106 106),(R (R (R Z244 u70 70) u77 77) u101 101),(R (R (R Z244 u70 70) u77 77) u101 101)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6823,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2864 u64 64),(R Z7769 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4280⟩,⟨⟨Z953,(R (R Z5570 u87 87) u126 126),Z953,Z953⟩,⟨Z2018,(R (R Z6962 u70 70) u94 94),Z2018,Z2018⟩,Z3101,(R Z4600 u106 106)⟩,⟨⟨(R u22 Z1106 22),(R (R Z5730 u102 102) u126 126),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7229 u74 74) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3498,(R (R Z4992 u76 76) u96 96)⟩,⟨⟨Z1410,(R Z5814 u126 126),Z1410,Z1410⟩,⟨Z2671,Z7574,Z2671,Z2671⟩,Z3829,(R (R Z5234 u79 79) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5273 u79 79) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1471,(R Z5859 u106 106),Z1471,Z1471⟩,⟨(R u22 Z2750 22),Z7623,(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3880⟩,⟨⟨(R u72 Z398 72),(R Z5409 u112 112),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R (R Z1782 u102 102) u106 106),Z6865,(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨Z2887,Z7797,Z2887,Z2887⟩,(R Z4484 u102 102)⟩,⟨⟨Z1000,(R Z5668 u96 96),Z1000,Z1000⟩,⟨(R Z2072 u8 8),(R (R Z6992 u70 70) u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R (R Z3260 u111 111) u125 125),Z4672⟩,⟨⟨Z1168,(R Z5757 u96 96),Z1168,Z1168⟩,⟨(R u113 Z2521 113),(R Z7425 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615,(R (R (R Z5015 u76 76) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5303 u79 79) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1576,(R Z6727 u70 70),Z1576,Z1576⟩,⟨Z2802,Z7663,Z2802,Z2802⟩,(R Z4088 u76 76)⟩,⟨⟨(R u107 Z554 107),(R (R Z5534 u87 87) u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1858,(R Z6896 u70 70),Z1858,Z1858⟩,⟨(R u90 Z2987 90),Z7843,(R u90 Z2987 90),(R u90 Z2987 90)⟩,(R Z4545 u126 126)⟩,⟨⟨Z1022,(R (R Z5693 u106 106) u112 112),Z1022,Z1022⟩,⟨(R u43 Z2222 43),(R Z7016 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3337,Z4719⟩,⟨⟨(R u90 Z1281 90),(R (R Z5775 u96 96) u106 106),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u113 Z2554 113),(R Z7458 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3683,(R (R Z5035 u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5339 u87 87),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1592,(R Z6805 u64 64),Z1592,Z1592⟩,⟨Z2840,(R Z7736 u94 94),Z2840,Z2840⟩,(R (R Z4224 u79 79) u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5553 u87 87) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1956,(R Z6941 u70 70),Z1956,Z1956⟩,(R u107 Z3044 107),(R Z4576 u96 96)⟩,⟨⟨(R Z1093 u86 86),(R (R Z5715 u96 96) u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u43 Z2247 43),(R Z7098 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3432,(R (R Z4947 u76 76) u112 112)⟩,⟨⟨Z1368,Z5798,Z1368,Z1368⟩,⟨Z2645,Z7552,Z2645,Z2645⟩,Z3763,(R (R Z5203 u79 79) u112 112)⟩⟩,⟨⟨⟨Z300,(R (R Z5374 u96 96) u102 102),Z300,Z300⟩,⟨Z1678,(R Z6839 u94 94),Z1678,Z1678⟩,⟨Z2870,(R Z7776 u94 94),Z2870,Z2870⟩,(R Z4380 u87 87)⟩,⟨⟨(R Z983 u87 87),(R (R Z5577 u87 87) u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2032,(R Z6966 u70 70),Z2032,Z2032⟩,(R u45 Z3108 45),Z4612⟩,⟨⟨(R u22 Z1110 22),(R Z5739 u106 106),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7261 u74 74) u94 94),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3512,(R (R Z4997 u76 76) u112 112)⟩,⟨⟨Z1419,(R (R Z5824 u102 102) u106 106),Z1419,Z1419⟩,⟨Z2675,Z7592,Z2675,Z2675⟩,Z3843,(R (R Z5253 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5279 u79 79) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1514 u94 94) u125 125),(R Z5869 u126 126),(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7643 u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3884⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u105 105),(R Z5417 u126 126),(R (R (R Z455 u74 74) u77 77) u105 105),(R (R (R Z455 u74 74) u77 77) u105 105)⟩,⟨(R u43 Z1801 43),Z6871,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2898 49),Z7804,(R u49 Z2898 49),(R u49 Z2898 49)⟩,(R Z4508 u126 126)⟩,⟨⟨Z1004,(R Z5672 u102 102),Z1004,Z1004⟩,⟨(R u72 Z2085 72),(R Z6997 u70 70),(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z4692 u106 106)⟩,⟨⟨(R u22 Z1205 22),(R (R Z5761 u96 96) u102 102),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u49 Z2525 49),Z7429,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619,(R (R (R Z5019 u76 76) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5307 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1580,(R Z6758 u74 74),Z1580,Z1580⟩,⟨Z2810,Z7668,Z2810,Z2810⟩,(R Z4108 u76 76)⟩,⟨⟨(R Z587 u16 16),(R (R Z5540 u87 87) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1876,(R (R Z6905 u70 70) u74 74),Z1876,Z1876⟩,(R u43 Z3011 43),(R Z4553 u96 96)⟩,⟨⟨Z1029,(R Z5699 u112 112),Z1029,Z1029⟩,⟨(R u107 Z2228 107),(R Z7022 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3357,(R (R Z4925 u76 76) u79 79)⟩,⟨⟨Z1306,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1306,Z1306⟩,⟨(R u113 Z2558 113),Z7475,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3694,(R (R (R Z5045 u76 76) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5357 u106 106),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R Z1621 u79 79) u96 96),Z6811,(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨Z2846,(R Z7747 u64 64),Z2846,Z2846⟩,(R Z4240 u79 79)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5557 u87 87) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1967 u46 46),(R Z6947 u70 70),(R Z1967 u46 46),(R Z1967 u46 46)⟩,(R Z3077 u64 64),(R (R Z4583 u96 96) u126 126)⟩,⟨⟨(R u22 Z1098 22),(R Z5720 u112 112),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u43 Z2251 43),(R Z7138 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3439,(R (R (R Z4969 u76 76) u87 87) u96 96)⟩,⟨⟨Z1383,(R Z5803 u106 106),Z1383,Z1383⟩,⟨Z2650,Z7561,Z2650,Z2650⟩,Z3773,(R (R Z5223 u79 79) u87 87)⟩⟩,⟨⟨⟨Z318,(R Z5378 u96 96),Z318,Z318⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6848 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2875,(R Z7782 u94 94),Z2875,Z2875⟩,(R (R Z4392 u87 87) u102 102)⟩,⟨⟨(R Z988 u87 87),(R Z5585 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z2047 u111 111),(R (R Z6970 u64 64) u70 70),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R (R Z3179 u46 46) u64 64),(R Z4624 u102 102)⟩,⟨⟨(R u22 Z1114 22),(R Z5744 u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u49 Z2496 49),Z7405,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3555,(R Z5001 u76 76)⟩,⟨⟨Z1423,(R (R Z5828 u102 102) u112 112),Z1423,Z1423⟩,⟨Z2679,(R Z7599 u94 94),Z2679,Z2679⟩,Z3859,(R (R Z5258 u79 79) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5264 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1437 u26 26),(R (R Z5835 u102 102) u126 126),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u113 Z2714 113),(R (R Z7604 u64 64) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3866⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5392 u102 102) u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1754,(R Z6853 u94 94),Z1754,Z1754⟩,⟨Z2880,(R Z7788 u94 94),Z2880,Z2880⟩,(R (R Z4414 u87 87) u126 126)⟩,⟨⟨Z993,(R Z5661 u126 126),Z993,Z993⟩,⟨Z2052,(R Z6976 u70 70),Z2052,Z2052⟩,(R Z3232 u64 64),(R Z4640 u102 102)⟩,⟨⟨Z1155,(R Z5750 u126 126),Z1155,Z1155⟩,⟨(R u113 Z2511 113),(R Z7414 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3581,(R (R Z5007 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5284 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1523,(R Z6718 u70 70),Z1523,Z1523⟩,⟨Z2787,(R Z7654 u94 94),Z2787,Z2787⟩,(R (R Z4056 u76 76) u79 79)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5526 u87 87) u106 106),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1840,(R Z6883 u64 64),Z1840,Z1840⟩,⟨Z2952,(R Z7829 u64 64),Z2952,Z2952⟩,(R Z4524 u102 102)⟩,⟨⟨Z1009,Z5679,Z1009,Z1009⟩,⟨(R Z2176 u46 46),(R (R Z7003 u70 70) u94 94),(R Z2176 u46 46),(R Z2176 u46 46)⟩,Z3319,(R (R Z4703 u112 112) u126 126)⟩,⟨⟨(R u22 Z1216 22),(R (R (R Z5766 u96 96) u102 102) u126 126),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u49 Z2531 49),Z7449,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3637,(R (R Z5024 u76 76) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5330 u87 87) u96 96),Z141,Z141⟩,⟨Z1585,Z6787,Z1585,Z1585⟩,⟨Z2819,Z7675,Z2819,Z2819⟩,(R (R Z4200 u79 79) u87 87)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5545 u87 87) u96 96) u106 106),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1887,(R Z6933 u70 70),Z1887,Z1887⟩,(R u107 Z3028 107),(R Z4564 u96 96)⟩,⟨⟨Z1041,(R Z5708 u96 96),Z1041,Z1041⟩,⟨(R u107 Z2240 107),(R (R Z7030 u64 64) u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3384,(R (R Z4933 u76 76) u79 79)⟩,⟨⟨(R (R u90 Z1355 90) u94 94),(R (R Z5786 u96 96) u126 126),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u113 Z2602 113),Z7508,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735,(R (R Z5052 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5362,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1630,(R Z6820 u94 94),Z1630,Z1630⟩,⟨Z2856,Z7755,Z2856,Z2856⟩,(R Z4260 u87 87)⟩,⟨⟨(R Z932 u86 86),(R (R Z5562 u87 87) u102 102),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2012,(R Z6956 u70 70),Z2012,Z2012⟩,Z3096,Z4596⟩,⟨⟨(R u22 Z1103 22),(R (R Z5726 u102 102) u106 106),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u45 Z2310 45),(R Z7215 u74 74),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3467,(R (R (R Z4977 u76 76) u87 87) u126 126)⟩,⟨⟨Z1407,Z5811,Z1407,Z1407⟩,⟨Z2663,Z7571,Z2663,Z2663⟩,Z3818,(R (R (R Z5230 u79 79) u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5268 u79 79) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1454 90),(R (R Z5854 u106 106) u112 112),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u22 Z2747 22),(R Z7617 u64 64),(R u22 Z2747 22),(R u22 Z2747 22)⟩,Z3875⟩,⟨⟨(R u72 Z389 72),(R Z5401 u126 126),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R (R Z1779 u102 102) u106 106),Z6858,(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨Z2884,(R (R Z7793 u64 64) u94 94),Z2884,Z2884⟩,(R Z4474 u96 96)⟩,⟨⟨Z997,(R Z5665 u96 96),Z997,Z997⟩,⟨Z2061,(R Z6980 u70 70),Z2061,Z2061⟩,Z3237,(R Z4656 u112 112)⟩,⟨⟨Z1161,(R Z5754 u96 96),Z1161,Z1161⟩,⟨(R u113 Z2516 113),Z7420,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3596,(R (R Z5012 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5290 u79 79) u102 102) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1573,(R Z6724 u70 70),Z1573,Z1573⟩,⟨Z2796,(R Z7658 u94 94),Z2796,Z2796⟩,(R (R Z4083 u76 76) u96 96)⟩,⟨⟨(R u43 Z522 43),(R Z5531 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1851,(R Z6889 u70 70),Z1851,Z1851⟩,⟨(R Z2971 u26 26),Z7837,(R Z2971 u26 26),(R Z2971 u26 26)⟩,(R Z4535 u112 112)⟩,⟨⟨Z1018,(R (R Z5685 u102 102) u126 126),Z1018,Z1018⟩,⟨(R u43 Z2213 43),(R (R Z7007 u70 70) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3324,Z4711⟩,⟨⟨Z1254,(R Z5770 u96 96),Z1254,Z1254⟩,⟨(R u113 Z2551 113),(R Z7455 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3671,(R (R (R Z5030 u76 76) u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5335 u87 87) u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1589,(R Z6797 u94 94),Z1589,Z1589⟩,⟨(R Z2835 u87 87),Z7683,(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R (R Z4216 u79 79) u96 96)⟩,⟨⟨(R Z749 u16 16),(R (R Z5550 u87 87) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u45 Z1898 45),(R Z6938 u70 70),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u107 Z3037 107),(R (R Z4572 u96 96) u112 112)⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R (R Z5712 u96 96) u112 112),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨(R u43 Z2244 43),Z7078,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3412,(R Z4941 u76 76)⟩,⟨⟨Z1360,(R (R Z5794 u102 102) u126 126),Z1360,Z1360⟩,⟨(R u113 Z2617 113),(R Z7535 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3760,(R Z5197 u79 79)⟩⟩,⟨⟨⟨(R u22 Z257 22),(R Z5368 u112 112),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6824,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2865 u64 64),(R Z7772 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4284 u102 102)⟩,⟨⟨Z959,(R (R (R Z5572 u87 87) u106 106) u112 112),Z959,Z959⟩,⟨Z2020,(R Z6963 u70 70),Z2020,Z2020⟩,Z3102,(R Z4604 u112 112)⟩,⟨⟨(R u22 Z1107 22),(R Z5733 u112 112),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7230 u74 74),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3500,(R Z4993 u76 76)⟩,⟨⟨Z1411,(R Z5816 u126 126),Z1411,Z1411⟩,⟨Z2672,Z7576,Z2672,Z2672⟩,Z3830,(R Z5247 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5275 u79 79) u96 96) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1489,(R (R Z5864 u112 112) u126 126),Z1489,Z1489⟩,⟨Z2751,(R Z7629 u64 64),Z2751,Z2751⟩,Z3881⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R (R Z5410 u112 112) u126 126),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1784,Z6866,Z1784,Z1784⟩,⟨Z2889,Z7798,Z2889,Z2889⟩,Z4488⟩,⟨⟨Z1001,(R Z5669 u96 96),Z1001,Z1001⟩,⟨(R Z2073 u8 8),(R Z6994 u70 70),(R Z2073 u8 8),(R Z2073 u8 8)⟩,(R (R Z3261 u111 111) u125 125),(R Z4680 u106 106)⟩,⟨⟨Z1201,(R Z5758 u96 96),Z1201,Z1201⟩,⟨Z2522,Z7426,Z2522,Z2522⟩,Z3616,(R (R (R Z5016 u76 76) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5304 u79 79) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1577,(R (R Z6730 u64 64) u70 70),Z1577,Z1577⟩,⟨Z2804,Z7665,Z2804,Z2804⟩,(R (R Z4092 u76 76) u102 102)⟩,⟨⟨(R u107 Z558 107),(R (R Z5536 u87 87) u106 106),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1859,(R Z6897 u70 70),Z1859,Z1859⟩,⟨(R (R Z2993 u106 106) u126 126),(R Z7845 u64 64),(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩,(R Z4546 u126 126)⟩,⟨⟨Z1026,(R (R Z5696 u106 106) u126 126),Z1026,Z1026⟩,⟨(R u43 Z2223 43),(R Z7017 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3339,Z4720⟩,⟨⟨(R u90 Z1283 90),(R (R Z5778 u96 96) u106 106),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u113 Z2555 113),(R (R Z7460 u64 64) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684,(R (R Z5037 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5353 u96 96),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1611,Z6806,Z1611,Z1611⟩,⟨Z2841,(R Z7737 u94 94),Z2841,Z2841⟩,(R Z4228 u79 79)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5554 u87 87) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1959,(R Z6942 u70 70),Z1959,Z1959⟩,Z3052,(R Z4580 u96 96)⟩,⟨⟨(R Z1094 u87 87),(R Z5716 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z2248 43),(R Z7109 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3434,(R Z4949 u76 76)⟩,⟨⟨Z1369,Z5799,Z1369,Z1369⟩,⟨Z2646,Z7553,Z2646,Z2646⟩,Z3764,(R Z5204 u79 79)⟩⟩,⟨⟨⟨Z314,(R Z5375 u96 96),Z314,Z314⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6842,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2871,(R Z7777 u94 94),Z2871,Z2871⟩,(R (R Z4384 u87 87) u96 96)⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5579 u87 87) u112 112) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z2043 u101 101) u111 111),(R Z6967 u70 70),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,(R u45 Z3115 45),Z4617⟩,⟨⟨(R u22 Z1111 22),(R (R Z5741 u106 106) u126 126),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R (R Z7264 u64 64) u74 74) u94 94),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3519,(R Z4998 u76 76)⟩,⟨⟨Z1420,(R (R Z5825 u102 102) u106 106),Z1420,Z1420⟩,⟨Z2676,Z7593,Z2676,Z2676⟩,Z3847,(R Z5254 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5280 u79 79) u112 112),Z35,Z35⟩,⟨(R (R (R Z1515 u77 77) u94 94) u125 125),Z5870,(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R (R Z1515 u77 77) u94 94) u125 125)⟩,⟨(R (R Z2783 u86 86) u102 102),Z7647,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z3885⟩,⟨⟨Z463,(R Z5521 u87 87),Z463,Z463⟩,⟨(R u107 Z1815 107),Z6872,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2902 49),(R Z7807 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4509⟩,⟨⟨Z1005,Z5673,Z1005,Z1005⟩,⟨(R u72 Z2094 72),(R Z6998 u70 70),(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z4696 u112 112)⟩,⟨⟨Z1206,(R (R (R Z5762 u96 96) u102 102) u106 106),Z1206,Z1206⟩,⟨(R u49 Z2526 49),Z7430,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620,(R (R Z5020 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5308 u79 79) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1581,Z6781,Z1581,Z1581⟩,⟨Z2813,Z7669,Z2813,Z2813⟩,(R Z4112 u76 76)⟩,⟨⟨(R Z588 u16 16),(R Z5541 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1879,(R (R (R Z6908 u70 70) u74 74) u94 94),Z1879,Z1879⟩,(R u43 Z3015 43),(R Z4555 u96 96)⟩,⟨⟨Z1030,(R (R Z5700 u112 112) u126 126),Z1030,Z1030⟩,⟨(R u107 Z2229 107),(R Z7023 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3359,(R (R Z4926 u76 76) u79 79)⟩,⟨⟨(R u90 Z1335 90),(R (R Z5782 u96 96) u112 112),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u49 Z2576 49),Z7479,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3707,(R (R Z5047 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5358 u112 112),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),Z6812,(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨Z2847,Z7748,Z2847,Z2847⟩,(R Z4244 u79 79)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5558 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1968 u46 46),(R Z6949 u70 70),(R Z1968 u46 46),(R Z1968 u46 46)⟩,(R Z3078 u64 64),(R (R Z4584 u96 96) u126 126)⟩,⟨⟨(R u22 Z1099 22),Z5721,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u43 Z2252 43),(R Z7141 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3460,(R (R Z4970 u76 76) u87 87)⟩,⟨⟨Z1385,(R (R Z5805 u106 106) u126 126),Z1385,Z1385⟩,⟨Z2651,(R Z7563 u64 64),Z2651,Z2651⟩,Z3793,(R (R Z5224 u79 79) u87 87)⟩⟩,⟨⟨⟨Z320,(R Z5379 u96 96),Z320,Z320⟩,⟨Z1731,(R Z6849 u94 94),Z1731,Z1731⟩,⟨Z2876,(R Z7783 u94 94),Z2876,Z2876⟩,(R Z4396 u87 87)⟩,⟨⟨Z989,(R (R Z5586 u87 87) u126 126),Z989,Z989⟩,⟨(R (R Z2048 u101 101) u111 111),(R Z6972 u70 70),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,(R (R Z3181 u46 46) u64 64),(R (R Z4629 u102 102) u112 112)⟩,⟨⟨(R u22 Z1115 22),(R (R Z5745 u112 112) u126 126),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R u49 Z2505 49),Z7407,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3560,(R (R Z5002 u76 76) u96 96)⟩,⟨⟨Z1430,(R (R Z5829 u102 102) u112 112),Z1430,Z1430⟩,⟨Z2680,(R Z7600 u94 94),Z2680,Z2680⟩,Z3860,(R Z5259 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5265 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1441 90),(R (R Z5837 u102 102) u126 126),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u113 Z2720 113),Z7608,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3868⟩,⟨⟨(R u72 Z385 72),(R Z5393 u102 102),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1755,(R (R Z6855 u64 64) u94 94),Z1755,Z1755⟩,⟨Z2881,(R (R Z7790 u64 64) u94 94),Z2881,Z2881⟩,(R (R Z4416 u87 87) u126 126)⟩,⟨⟨Z994,Z5662,Z994,Z994⟩,⟨Z2054,(R Z6977 u70 70),Z2054,Z2054⟩,(R Z3234 u64 64),(R (R Z4644 u102 102) u126 126)⟩,⟨⟨Z1156,Z5751,Z1156,Z1156⟩,⟨(R u113 Z2512 113),Z7415,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3582,(R Z5009 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5286 u79 79) u102 102) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 Z1528 22),(R Z6719 u70 70),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨Z2791,(R Z7655 u94 94),Z2791,Z2791⟩,(R (R Z4068 u76 76) u87 87)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5527 u87 87) u112 112),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1847,(R Z6886 u70 70),Z1847,Z1847⟩,⟨Z2958,(R Z7832 u64 64),Z2958,Z2958⟩,Z4528⟩,⟨⟨Z1010,(R (R Z5681 u102 102) u106 106),Z1010,Z1010⟩,⟨(R Z2177 u46 46),(R (R Z7004 u70 70) u94 94),(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3320,(R (R Z4704 u112 112) u126 126)⟩,⟨⟨Z1219,(R (R Z5767 u96 96) u102 102),Z1219,Z1219⟩,⟨(R u49 Z2532 49),(R Z7452 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3641,(R Z5026 u76 76)⟩⟩,⟨⟨⟨Z156,(R Z5331 u87 87),Z156,Z156⟩,⟨Z1586,Z6788,Z1586,Z1586⟩,⟨Z2821,Z7678,Z2821,Z2821⟩,(R Z4206 u79 79)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5546 u87 87) u96 96) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1888,(R Z6934 u70 70),Z1888,Z1888⟩,(R u107 Z3031 107),(R (R Z4565 u96 96) u106 106)⟩,⟨⟨Z1042,(R (R Z5709 u96 96) u102 102),Z1042,Z1042⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z7032 u70 70),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3385,(R (R (R Z4935 u76 76) u79 79) u126 126)⟩,⟨⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R Z5788 u96 96) u126 126),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨(R u113 Z2605 113),(R Z7511 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756,(R (R Z5056 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5363 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1636,Z6821,Z1636,Z1636⟩,⟨Z2859,(R Z7758 u64 64),Z2859,Z2859⟩,Z4265⟩,⟨⟨Z936,(R (R (R Z5564 u87 87) u102 102) u126 126),Z936,Z936⟩,⟨Z2015,(R Z6959 u70 70),Z2015,Z2015⟩,Z3099,(R Z4597 u106 106)⟩,⟨⟨(R u22 Z1104 22),(R Z5728 u102 102),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u45 Z2311 45),(R (R Z7218 u74 74) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3489,(R (R Z4978 u76 76) u87 87)⟩,⟨⟨Z1408,(R Z5812 u126 126),Z1408,Z1408⟩,⟨Z2665,Z7572,Z2665,Z2665⟩,Z3823,(R (R Z5231 u79 79) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5269 u79 79) u96 96) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R (R Z5855 u106 106) u112 112) u126 126),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨Z2748,Z7618,Z2748,Z2748⟩,Z3878⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z5404 u106 106),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R Z1780 u102 102),Z6859,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2885,(R (R Z7795 u64 64) u94 94),Z2885,Z2885⟩,(R Z4475 u96 96)⟩,⟨⟨Z998,(R (R Z5666 u96 96) u106 106),Z998,Z998⟩,⟨Z2063,(R (R Z6981 u64 64) u70 70),Z2063,Z2063⟩,Z3246,Z4664⟩,⟨⟨Z1165,(R (R Z5755 u96 96) u106 106),Z1165,Z1165⟩,⟨(R u113 Z2518 113),(R Z7422 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613,(R (R (R Z5013 u76 76) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5298 u79 79) u106 106) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1574,(R Z6725 u70 70),Z1574,Z1574⟩,⟨Z2797,(R (R Z7659 u64 64) u94 94),Z2797,Z2797⟩,(R (R Z4084 u76 76) u96 96)⟩,⟨⟨(R u43 Z525 43),(R (R Z5532 u87 87) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1853,(R Z6891 u70 70),Z1853,Z1853⟩,⟨(R Z2972 u26 26),(R Z7839 u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩,(R Z4536 u112 112)⟩,⟨⟨Z1019,(R Z5688 u112 112),Z1019,Z1019⟩,⟨(R u43 Z2214 43),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3325,Z4712⟩,⟨⟨(R Z1278 u26 26),(R Z5773 u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u113 Z2552 113),(R Z7456 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3672,(R (R (R Z5031 u76 76) u102 102) u112 112)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5336 u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1590,Z6800,Z1590,Z1590⟩,⟨(R Z2836 u87 87),(R Z7684 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z4218 u79 79)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5551 u87 87) u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1949,(R Z6939 u70 70),Z1949,Z1949⟩,(R u107 Z3041 107),(R Z4573 u96 96)⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R Z5713 u96 96),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u43 Z2245 43),Z7089,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3413,(R (R Z4942 u76 76) u96 96)⟩,⟨⟨Z1362,(R Z5795 u102 102),Z1362,Z1362⟩,⟨Z2628,(R (R Z7538 u64 64) u94 94),Z2628,Z2628⟩,Z3761,(R (R Z5198 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u22 Z266 22),(R Z5371 u126 126),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6825,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2866 u64 64),(R Z7774 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4312⟩,⟨⟨Z960,(R (R (R Z5575 u87 87) u106 106) u126 126),Z960,Z960⟩,⟨Z2021,(R Z6964 u70 70),Z2021,Z2021⟩,Z3103,Z4605⟩,⟨⟨(R u22 Z1108 22),Z5735,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7234 u74 74),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3505,(R (R Z4994 u76 76) u102 102)⟩,⟨⟨Z1413,(R (R Z5817 u102 102) u106 106),Z1413,Z1413⟩,⟨Z2673,(R Z7577 u64 64),Z2673,Z2673⟩,Z3831,(R (R Z5248 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5276 u79 79) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1490,(R (R Z5866 u112 112) u126 126),Z1490,Z1490⟩,⟨(R u22 Z2754 22),(R Z7632 u64 64),(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3882⟩,⟨⟨(R u72 (R Z402 u70 70) 72),Z5412,(R u72 (R Z402 u70 70) 72),(R u72 (R Z402 u70 70) 72)⟩,⟨(R u43 Z1789 43),Z6869,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2890,Z7799,Z2890,Z2890⟩,(R Z4494 u112 112)⟩,⟨⟨Z1002,(R (R Z5670 u96 96) u126 126),Z1002,Z1002⟩,⟨Z2081,(R Z6995 u70 70),Z2081,Z2081⟩,(R (R Z3263 u111 111) u125 125),(R Z4684 u106 106)⟩,⟨⟨(R u22 Z1202 22),(R (R Z5759 u96 96) u126 126),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u49 Z2523 49),Z7427,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617,(R (R Z5017 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5305 u79 79) u112 112) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1578,(R Z6739 u94 94),Z1578,Z1578⟩,⟨Z2805,(R Z7666 u64 64),Z2805,Z2805⟩,(R Z4096 u76 76)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5537 u87 87) u112 112),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1862,(R Z6898 u70 70),Z1862,Z1862⟩,⟨(R u43 Z3005 43),(R Z7851 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4547 u126 126)⟩,⟨⟨Z1027,(R Z5697 u106 106),Z1027,Z1027⟩,⟨(R u43 Z2224 43),(R Z7018 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3351,(R Z4724 u126 126)⟩,⟨⟨(R u90 Z1284 90),(R (R Z5779 u96 96) u112 112),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u113 Z2556 113),Z7464,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3686,(R (R Z5040 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5355 u102 102),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),Z6808,(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨Z2843,(R (R Z7740 u64 64) u94 94),Z2843,Z2843⟩,(R (R Z4232 u79 79) u106 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5555 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1962,(R Z6943 u70 70),Z1962,Z1962⟩,Z3067,(R (R Z4581 u96 96) u126 126)⟩,⟨⟨(R u22 Z1096 22),Z5718,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u43 Z2249 43),Z7112,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3436,(R (R Z4967 u76 76) u87 87)⟩,⟨⟨Z1381,(R Z5800 u126 126),Z1381,Z1381⟩,⟨Z2647,Z7557,Z2647,Z2647⟩,Z3765,(R (R Z5206 u79 79) u126 126)⟩⟩,⟨⟨⟨Z315,(R (R Z5376 u96 96) u106 106),Z315,Z315⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6843,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2873,(R Z7778 u94 94),Z2873,Z2873⟩,(R Z4387 u87 87)⟩,⟨⟨(R Z985 u87 87),(R (R Z5580 u87 87) u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z2044 u101 101) u111 111),(R Z6968 u70 70),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,(R u45 Z3121 45),Z4619⟩,⟨⟨(R u22 Z1112 22),(R Z5742 u106 106),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z7401,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3531,(R Z4999 u76 76)⟩,⟨⟨Z1421,(R (R (R Z5826 u102 102) u106 106) u126 126),Z1421,Z1421⟩,⟨Z2677,(R Z7597 u94 94),Z2677,Z2677⟩,Z3854,(R (R Z5256 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5281 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1516 u77 77) u94 94) u125 125),Z6005,(R (R (R Z1516 u77 77) u94 94) u125 125),(R (R (R Z1516 u77 77) u94 94) u125 125)⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z7648,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,Z3886⟩,⟨⟨Z474,(R (R Z5522 u87 87) u96 96),Z474,Z474⟩,⟨(R u107 Z1818 107),(R Z6873 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2942 u105 105) u125 125),Z7819,(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩,Z4511⟩,⟨⟨Z1006,(R Z5674 u106 106),Z1006,Z1006⟩,⟨(R (R Z2096 u102 102) u112 112),(R (R Z7000 u64 64) u70 70),(R (R Z2096 u102 102) u112 112),(R (R Z2096 u102 102) u112 112)⟩,(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z4700 u112 112)⟩,⟨⟨Z1210,(R (R (R Z5763 u96 96) u102 102) u112 112),Z1210,Z1210⟩,⟨(R u49 Z2527 49),(R Z7433 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632,(R (R Z5021 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5309 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1582,Z6783,Z1582,Z1582⟩,⟨Z2815,Z7671,Z2815,Z2815⟩,(R (R Z4116 u76 76) u126 126)⟩,⟨⟨(R Z590 u16 16),(R (R Z5542 u87 87) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1884,(R (R Z6912 u70 70) u74 74),Z1884,Z1884⟩,(R u43 Z3016 43),(R Z4556 u96 96)⟩,⟨⟨Z1031,(R Z5701 u112 112),Z1031,Z1031⟩,⟨(R u107 Z2230 107),(R (R Z7026 u64 64) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3373,(R (R (R Z4927 u76 76) u79 79) u96 96)⟩,⟨⟨(R u90 Z1342 90),(R Z5783 u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u49 Z2579 49),(R Z7482 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708,(R (R Z5048 u76 76) u112 112)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z5359,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),Z6813,(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨Z2850,Z7749,Z2850,Z2850⟩,(R (R Z4246 u79 79) u126 126)⟩,⟨⟨Z883,(R (R Z5559 u87 87) u102 102),Z883,Z883⟩,⟨(R Z1969 u46 46),(R (R Z6950 u70 70) u94 94),(R Z1969 u46 46),(R Z1969 u46 46)⟩,Z3079,(R Z4588 u96 96)⟩,⟨⟨(R u22 Z1100 22),Z5722,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u107 Z2276 107),(R (R Z7144 u64 64) u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3462,(R (R (R Z4973 u76 76) u87 87) u106 106)⟩,⟨⟨Z1388,(R Z5806 u106 106),Z1388,Z1388⟩,⟨Z2652,Z7568,Z2652,Z2652⟩,Z3794,(R (R (R Z5225 u79 79) u87 87) u96 96)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5381 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1742,(R Z6850 u94 94),Z1742,Z1742⟩,⟨Z2877,(R Z7784 u94 94),Z2877,Z2877⟩,(R (R Z4404 u87 87) u112 112)⟩,⟨⟨Z990,(R Z5653 u96 96),Z990,Z990⟩,⟨Z2049,(R (R Z6973 u70 70) u94 94),Z2049,Z2049⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4631 u102 102) u112 112)⟩,⟨⟨(R u22 Z1121 22),(R Z5746 u112 112),(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨(R u113 Z2506 113),(R Z7410 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3572,(R Z5003 u76 76)⟩,⟨⟨Z1431,(R (R (R Z5830 u102 102) u112 112) u126 126),Z1431,Z1431⟩,⟨Z2681,(R Z7601 u94 94),Z2681,Z2681⟩,Z3861,(R (R Z5260 u79 79) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19259 ok19259)
