import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s26064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83566373658648) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 954846689523826712) (lf 1466531) (lf 1466531)) (node (lf 44535388872717) (lf 1008906378532192310) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 97860561813552) (lf 2007157) (lf 2007157))) (node (node (lf 84122371432581) (lf 1116988376039227438) (lf 84122371432581) (lf 84122371432581)) (node (lf 34637904994347) (lf 1116988373152940060) (lf 34637904994347) (lf 34637904994347)) (node (lf 729111) (lf 720652915320127496) (lf 729111) (lf 729111)) (lf 25770836088)) (node (node (lf 44533509398541) (lf 1144050657881211000) (lf 44533509398541) (lf 44533509398541)) (node (lf 11437512784544503480342) (lf 1116979577059967006) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241755165) (lf 855760899175481356) (lf 6241755165) (lf 6241755165)) (lf 3309873)) (node (node (lf 1261056275853246472) (lf 8264961079325340647440) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 9371806279240076607646) (lf 6863008546213539004462) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16577847527) (lf 7674701299961603538964) (lf 16577847527) (lf 16577847527)) (lf 3408225))) (node (node (node (lf 1597579) (lf 1144021517937393688) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553314) (lf 8264979098121896673304) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8781650092566125297862) (lf 954865381221695546) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130791) (lf 1071961172301299772) (lf 16712130791) (lf 16712130791))) (node (node (lf 80396297311661228071944203) (lf 123151745310772) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 1116992771199516700) (lf 96218744414351) (lf 96218744414351)) (node (lf 5973385289) (lf 738665108900970504) (lf 5973385289) (lf 5973385289)) (lf 3293449)) (node (node (lf 936836693155233928) (lf 837748699420655632) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 136351657033880) (lf 7822320294045380313118) (lf 136351657033880) (lf 136351657033880)) (node (lf 1013431976714764496) (lf 87970460172302) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3506491)) (node (node (lf 3959676955) (lf 9371873810140984098832) (lf 3959676955) (lf 3959676955)) (node (lf 1026937276696404162) (lf 8265069182209072152622) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108474212521) (lf 855777398426681386) (lf 128108474212521) (lf 128108474212521)) (lf 3211631))) (node (node (node (lf 13221568645) (lf 136350381572124) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 9372062965723380514840) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573321) (lf 1008922871206674508) (lf 123709085573321) (lf 123709085573321)) (lf 16712114393)) (node (node (lf 25839664226311) (lf 1116999922186387510) (lf 25839664226311) (lf 25839664226311)) (node (lf 167129056083984) (lf 136347495530524) (lf 167129056083984) (lf 167129056083984)) (node (lf 16711885001) (lf 855758700152324104) (lf 16711885001) (lf 16711885001)) (lf 3473689)) (node (node (lf 46732801122309) (lf 756683905725431824) (lf 46732801122309) (lf 46732801122309)) (node (lf 1126002723126591642) (lf 7379481348182792060968) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 936826793187835918) (lf 1925351) (lf 1925351)) (lf 3408201)) (node (node (lf 10551960982613777399830) (lf 1008889885857382424) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120453701) (lf 1008908577555300404) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639370194860933196) (lf 747687701318516772) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3359103))) (node (node (node (lf 13355835527) (lf 1116999920575774750) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380318601250) (lf 837761893560287260) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728659) (lf 855760900584882188) (lf 1728659) (lf 1728659)) (lf 2048220)) (node (node (lf 113810124955783) (lf 113262784528460) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412517) (lf 8264898036627138740254) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810635) (lf 7010402336126691033100) (lf 1810635) (lf 1810635)) (lf 3227941)) (node (node (lf 10268893331) (lf 9150368766067990708240) (lf 10268893331) (lf 10268893331)) (node (lf 12819325087) (lf 9150422822457658785832) (lf 12819325087) (lf 12819325087)) (node (lf 7852564517) (lf 6567779561946705330196) (lf 7852564517) (lf 7852564517)) (lf 3473749)) (node (node (lf 123705863954585) (lf 7822176175558769311768) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107668971721) (lf 1008922871206674484) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040714415) (lf 1044926379994775590) (lf 16040714415) (lf 16040714415)) (lf 107212047810576)))) (node (node (node (node (lf 155655) (lf 878301993096364056) (lf 155655) (lf 155655)) (node (lf 10773348927599102173218) (lf 6863008534118911098904) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 100344237589254090412032012) (lf 8265069186607118663734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13724918087124272316468) (lf 107756703416368) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 110512261177481) (lf 100066497314868) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941189316623) (lf 109955995041820) (lf 26941189316623) (lf 26941189316623)) (node (lf 974871) (lf 639585917903945736) (lf 974871) (lf 974871)) (lf 3187075)) (node (node (lf 10035389090457605750796) (lf 684626311687372816) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12282290327) (lf 819741998700740638) (lf 12282290327) (lf 12282290327)) (node (lf 794719) (lf 1044912086343712780) (lf 794719) (lf 794719)) (lf 3309875)) (node (node (lf 10805780629) (lf 7600896307069098344464) (lf 10805780629) (lf 10805780629)) (node (lf 581699) (lf 9371765740242601426990) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 9003083046053221351444) (lf 15503777959) (lf 15503777959)) (lf 3514795))) (node (node (node (lf 1089541) (lf 10939170844) (lf 1089541) (lf 1089541)) (node (lf 127005338427527) (lf 8265042148516679974936) (lf 127005338427527) (lf 127005338427527)) (node (lf 8781650092016033906830) (lf 8265096210403906191418) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114783975) (lf 114356457701436) (lf 17114783975) (lf 17114783975))) (node (node (lf 13624500363) (lf 136347495456820) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 954865381221548060) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120967257) (lf 747672308155727880) (lf 8120967257) (lf 8120967257)) (lf 3195149)) (node (node (lf 12013707411) (lf 954842291477118992) (lf 12013707411) (lf 12013707411)) (node (lf 67624193466427) (lf 1116979577060163614) (lf 67624193466427) (lf 67624193466427)) (node (lf 843877) (lf 738668408241160206) (lf 843877) (lf 843877)) (lf 3244349)) (node (node (lf 12550627475) (lf 9150593946049359642640) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 9371900848231422787630) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 114359947362352) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277173))) (node (node (node (lf 11074183301) (lf 89620801290270) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 819741997224149020) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085573265) (lf 9150539936938691559502) (lf 123709085573265) (lf 123709085573265)) (lf 8523833459)) (node (node (lf 43433863553039) (lf 927848738104918074) (lf 43433863553039) (lf 43433863553039)) (node (lf 92487031319405306755432466) (lf 1117005965339246620) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 761931) (lf 74774038937608) (lf 761931) (lf 761931)) (lf 3391773)) (node (node (lf 954846693886673028) (lf 7822176171160722800656) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576148527) (lf 819747494782468136) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990891) (lf 7674701296663068655630) (lf 1990891) (lf 1990891)) (lf 3391821)) (node (node (lf 88521357615247) (lf 6715326495137909162008) (lf 88521357615247) (lf 88521357615247)) (node (lf 44535120453641) (lf 1008916274136809524) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538450182190) (lf 1044925280483147812) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3473791))) (node (node (node (lf 1122313) (lf 1116999921246863400) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 954855485616750620) (lf 11745452171) (lf 11745452171)) (node (lf 102762089264516544363790356) (lf 122606285127700) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523833455)) (node (node (lf 7600842263877932630150) (lf 136352529055820) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299797) (lf 6715398556030482104350) (lf 64325524299797) (lf 64325524299797)) (node (lf 2056403) (lf 666609714691473420) (lf 2056403) (lf 2056403)) (lf 3211559)) (node (node (lf 10671546515) (lf 900799095143563280) (lf 10671546515) (lf 10671546515)) (node (lf 17114325175) (lf 1116985074618302504) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 6567806583544469602324) (lf 15638241445) (lf 15638241445)) (lf 3408215)) (node (node (lf 10805780625) (lf 6715398552731947221016) (lf 10805780625) (lf 10805780625)) (node (lf 7969930299079227113608) (lf 1144037459110920244) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9372022478413690945710) (lf 9002812839971183280166) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 900827137522073616)))) (node (node (node (node (lf 1204357) (lf 107212584878104) (lf 1204357) (lf 1204357)) (node (lf 11342749829) (lf 7822239225953552613400) (lf 11342749829) (lf 11342749829)) (node (lf 100949364644900102929465414) (lf 9150539923744552026166) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712114389) (lf 130849266171952) (lf 16712114389) (lf 16712114389))) (node (node (lf 7379454317793297612932) (lf 13086851124) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026184060943) (lf 123151745187868) (lf 61026184060943) (lf 61026184060943)) (node (lf 1777815) (lf 666607515668217864) (lf 1777815) (lf 1777815)) (lf 3293443)) (node (node (lf 114908697059469) (lf 7822104113566684741648) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505322675) (lf 9371765731446508404766) (lf 135802505322675) (lf 135802505322675)) (node (lf 1843423) (lf 7674701295563557027852) (lf 1843423) (lf 1843423)) (lf 3359031)) (node (node (lf 14563942553) (lf 9371783738148436525072) (lf 14563942553) (lf 14563942553)) (node (lf 1613893) (lf 7822257252446690033710) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 855774099891798052) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3228009))) (node (node (node (lf 4630585349) (lf 107214866432028) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 1116976278525280280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523155985) (lf 9371954898024021098554) (lf 44535523155985) (lf 44535523155985)) (lf 8121147497)) (node (node (lf 42333143965709) (lf 878304194132918326) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458745999) (lf 109956263641116) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120901657) (lf 765686707470549000) (lf 8120901657) (lf 8120901657)) (lf 3522833)) (node (node (lf 29139004465171) (lf 711647909451644944) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558541550665754) (lf 8265096195010743402526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 7010528438015769264142) (lf 942187) (lf 942187)) (lf 3195205)) (node (node (lf 10478020865789331144716) (lf 783709901133414424) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98531217785703672605851654) (lf 900819985864507444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960523) (lf 1098976176351641650) (lf 7449960523) (lf 7449960523)) (lf 3424633))) (node (node (node (lf 2617319431) (lf 837759151492251678) (lf 2617319431) (lf 2617319431)) (node (lf 15637749927) (lf 927828389891653660) (lf 15637749927) (lf 15637749927)) (node (lf 14027399313) (lf 9372062998708729348180) (lf 14027399313) (lf 14027399313)) (lf 2056427)) (node (node (lf 87420906365067) (lf 1116999922454822970) (lf 87420906365067) (lf 87420906365067)) (node (lf 1089973376620322978) (lf 1144030862041055260) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1007699) (lf 8781505937789120135176) (lf 1007699) (lf 1007699)) (lf 3359007)) (node (node (lf 116558434312324) (lf 783705503489703952) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823216705583) (lf 1116985074618105896) (lf 69823216705583) (lf 69823216705583)) (node (lf 8929278100447367282850) (lf 747685509006147604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408207)) (node (node (lf 105014031999119) (lf 7822131139562495524888) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729796874249) (lf 116553870311476) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718443) (lf 936838887815741476) (lf 17114718443) (lf 17114718443)) (lf 3244417))) (node (node (node (lf 40133852274697) (lf 878301994572759086) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 95661001654300) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9003002018649834406084) (lf 104464342736958) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204578824383)) (node (node (lf 1187857) (lf 1117005970372755534) (lf 1187857) (lf 1187857)) (node (lf 11363716799950764785684) (lf 9371729702649489375262) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 2056347) (lf 87970325856268) (lf 2056347) (lf 2056347)) (lf 3195179)) (node (node (lf 12282159239) (lf 1008885487811067920) (lf 12282159239) (lf 12282159239)) (node (lf 105015911309471) (lf 9371900844932887904296) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 1044916484390125588) (lf 1892455) (lf 1892455)) (lf 3539287)) (node (node (lf 1008894837821472912) (lf 8264925054926368129048) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443753096) (lf 7822257256844736544822) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15973810384) (lf 1044926379994873894) (lf 15973810384) (lf 15973810384)) (lf 1144021517400522768)))) (node (node (node (node (lf 1204359) (lf 1008913529116033048) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 7379535382582227583000) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644899552838074382) (lf 9372062982216054931510) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523817079) (lf 855781789896507442) (lf 8523817079) (lf 8523817079))) (node (node (lf 1006739467) (lf 116553870237748) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810447) (lf 900819985864507420) (lf 61026049810447) (lf 61026049810447)) (node (lf 2023575) (lf 87970057519112) (lf 2023575) (lf 2023575)) (lf 3514795)) (node (node (lf 114909770817677) (lf 756683904920027152) (lf 114909770817677) (lf 114909770817677)) (node (lf 2039991) (lf 7822257243650597011486) (lf 2039991) (lf 2039991)) (node (lf 1843297) (lf 7010429358823966933006) (lf 1843297) (lf 1843297)) (lf 3522871)) (node (node (lf 2080612379) (lf 1008885487811264528) (lf 2080612379) (lf 2080612379)) (node (lf 97926681079912863791333380) (lf 954858784151928878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 855775199403425830) (lf 15638257833) (lf 15638257833)) (lf 3195245))) (node (node (node (lf 4630814725) (lf 116559171977244) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 9150539907251877609496) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 8265096218100487585864) (lf 53331750395977) (lf 53331750395977)) (lf 16712130805)) (node (node (lf 9731940485) (lf 954863182198259747) (lf 9731940485) (lf 9731940485)) (node (lf 167129056133160) (lf 1144024264971190300) (lf 167129056133160) (lf 167129056133160)) (node (lf 14564368537) (lf 936823494652854280) (lf 14564368537) (lf 14564368537)) (lf 3277077)) (node (node (lf 29139004497941) (lf 8264852992934283558928) (lf 29139004497941) (lf 29139004497941)) (node (lf 855786745484361882) (lf 9371954882630858309662) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 1071934784022118414) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 85837127663780156267462668) (lf 900803493189877784) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15503843527) (lf 1116992771199516724) (lf 15503843527) (lf 15503843527)) (node (lf 16846250155) (lf 936853186835775550) (lf 16846250155) (lf 16846250155)) (lf 3539321))) (node (node (node (lf 4765048839) (lf 927848736225869854) (lf 4765048839) (lf 4765048839)) (node (lf 15637749897) (lf 1144001175226662940) (lf 15637749897) (lf 15637749897)) (node (lf 679955) (lf 1004417075240370184) (lf 679955) (lf 679955)) (lf 17114816699)) (node (node (lf 113809185431687) (lf 954873085252239432) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538661834789) (lf 756691602306826270) (lf 33538661834789) (lf 33538661834789)) (node (lf 1007643) (lf 8781587002582412951560) (lf 1007643) (lf 1007643)) (lf 3490079)) (node (node (lf 3691192343) (lf 783705505100316688) (lf 3691192343) (lf 3691192343)) (node (lf 69823216672799) (lf 8264961092519480180776) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852630117) (lf 87970862825492) (lf 7852630117) (lf 7852630117)) (lf 3539279)) (node (node (lf 8191210140627843072142) (lf 6420223625954293252120) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035271) (lf 954876376337989684) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911055) (lf 1098968476816998436) (lf 16040911055) (lf 16040911055)) (lf 878288798419763216))) (node (node (node (lf 79791760605869319544422404) (lf 107214061273134) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1392780) (lf 95662612267036) (lf 1392780) (lf 1392780)) (node (lf 9003002017000365523092) (lf 104459175182384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555359906676926)) (node (node (lf 26939175854089) (lf 1117009268907638868) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437260579116744491030) (lf 86866519293982) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510321741) (lf 936836692819181580) (lf 6510321741) (lf 6510321741)) (lf 3178801)) (node (node (lf 10330573011789929414664) (lf 7379517363785671557136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551866527) (lf 954858784151732270) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040927463) (lf 9002812830075578630164) (lf 16040927463) (lf 16040927463)) (lf 3490139)) (node (node (lf 417827) (lf 837753097467363352) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 7822320307239519846454) (lf 15772278987) (lf 15772278987)) (node (lf 16577896691) (lf 93462515286058) (lf 16577896691) (lf 16577896691)) (lf 878288798956634136))))) (node (node (node (node (node (lf 90117) (lf 89620398637080) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1008889885857579032) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 1116992771199696950) (lf 59928820162573) (lf 59928820162573)) (node (lf 64329148440629) (lf 1071954575231434800) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 92918464454789) (lf 1116999921649516590) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941189349391) (lf 1144009971319816220) (lf 26941189349391) (lf 26941189349391)) (node (lf 680007) (lf 630578718649188360) (lf 680007) (lf 680007)) (lf 25770836064)) (node (node (lf 44533509398537) (lf 684626310076760080) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819292339) (lf 1144001175226843166) (lf 12819292339) (lf 12819292339)) (node (lf 15101305045) (lf 855760899175579660) (lf 15101305045) (lf 15101305045)) (lf 3162419)) (node (node (lf 10268893333) (lf 9150404794865009737744) (lf 10268893333) (lf 10268893333)) (node (lf 1564833) (lf 7822239238048180518958) (lf 1564833) (lf 1564833)) (node (lf 16040911047) (lf 8781505944386189901844) (lf 16040911047) (lf 16040911047)) (lf 3440993))) (node (node (node (lf 1335443) (lf 107212987154460) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 9150422813661565763608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8191291231262545068174) (lf 1116994970222952506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130743) (lf 936856480001851452) (lf 16712130743) (lf 16712130743))) (node (node (lf 9597722763) (lf 123158389325876) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 1144014369366392860) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120901717) (lf 738665109706276872) (lf 8120901717) (lf 8120901717)) (lf 3326217)) (node (node (lf 936836693155217544) (lf 900799095143366672) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1531963) (lf 9150485867354883948574) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764448) (lf 855771899660582926) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522875)) (node (node (lf 10671579283) (lf 8265096187314162008080) (lf 10671579283) (lf 10671579283)) (node (lf 954873085387358340) (lf 9150512897748741242926) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16712016073) (lf 10737909808) (lf 16712016073) (lf 16712016073)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 136352529055772) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 756691601501437980) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448521) (lf 1117009263874179148) (lf 14027448521) (lf 14027448521)) (lf 16712016089)) (node (node (lf 43431850270727) (lf 1144021519950659638) (lf 43431850270727) (lf 43431850270727)) (node (lf 1466419) (lf 139646433067036) (lf 1466419) (lf 1466419)) (node (lf 14564270233) (lf 882780298319200264) (lf 14564270233) (lf 14564270233)) (lf 3490073)) (node (node (lf 83418980840616371454885892) (lf 6862945479326081286160) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 783718699239850024) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990887) (lf 1044913185855340558) (lf 1990887) (lf 1990887)) (lf 3424585)) (node (node (lf 10551960982613777399822) (lf 1116976278524887064) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259987013) (lf 1116994970222805044) (lf 57729259987013) (lf 57729259987013)) (node (lf 200118431940684) (lf 747687702123823140) (lf 200118431940684) (lf 200118431940684)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 1144021518340046878) (lf 11208417415) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 900812289282998300) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1744981) (lf 855762000096509966) (lf 1744981) (lf 1744981)) (lf 16779215068)) (node (node (lf 113811198828687) (lf 116559171977292) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987412501) (lf 9150341752166807830558) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056413) (lf 7674485122781442850828) (lf 2056413) (lf 2056413)) (lf 3309861)) (node (node (lf 10671562903) (lf 9371729694952907980816) (lf 10671562903) (lf 10671562903)) (node (lf 17114325179) (lf 9371783751342576058408) (lf 17114325179) (lf 17114325179)) (node (lf 6778560549) (lf 738671706776043540) (lf 6778560549) (lf 6778560549)) (lf 3490133)) (node (node (lf 10805829777) (lf 9150341748868272947224) (lf 10805829777) (lf 10805829777)) (node (lf 128107132035209) (lf 1117009263874179124) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773485231) (lf 1071947978161651750) (lf 140203773485231) (lf 140203773485231)) (lf 878301992559493136)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837759151089598488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 7379517368183718068248) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695823) (lf 9150512902146787754038) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 114354578489392) (lf 16712114419) (lf 16712114419))) (node (node (lf 6198790635083801870468) (lf 107214597963828) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026184060967) (lf 5100699676) (lf 61026184060967) (lf 61026184060967)) (node (lf 103367511432038938879508502) (lf 7674485120582419595272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3227907)) (node (node (lf 10035389090457605750792) (lf 6715299469142098378768) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16577388711) (lf 7822239229252087496734) (lf 16577388711) (lf 16577388711)) (node (lf 778319) (lf 76973062193164) (lf 778319) (lf 778319)) (lf 3424565)) (node (node (lf 10268876937) (lf 7822257235954015617040) (lf 10268876937) (lf 10268876937)) (node (lf 1614019) (lf 7379535394676855488558) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 90170691289124) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539297))) (node (node (node (lf 872488965) (lf 13086654492) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 9150485864056349065240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1712209) (lf 9150539925943575281722) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 127550597431356) (lf 17114783927) (lf 17114783927))) (node (node (lf 1155085) (lf 136352529055796) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 1008908577555300380) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510288921) (lf 747672308961034248) (lf 6510288921) (lf 6510288921)) (lf 3375377)) (node (node (lf 7748434236364146507923) (lf 1008885487810871312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 1144001175227039774) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 747675607495917582) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 12550627467) (lf 9372062961325334003728) (lf 12550627467) (lf 12550627467)) (node (lf 5302198343) (lf 9150593962542034059310) (lf 5302198343) (lf 5302198343)) (node (lf 1925227) (lf 127554087092272) (lf 1925227) (lf 1925227)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 107212987334686) (lf 13221666949) (lf 13221666949)) (node (lf 11342766245) (lf 837756396002066460) (lf 11342766245) (lf 11342766245)) (node (lf 14027448465) (lf 9371900865823608832078) (lf 14027448465) (lf 14027448465)) (lf 8523833403)) (node (node (lf 25840603750411) (lf 954870335869190202) (lf 25840603750411) (lf 25840603750411)) (node (lf 133603213631667) (lf 1144027563506122780) (lf 133603213631667) (lf 133603213631667)) (node (lf 1007709) (lf 1071931485487333384) (lf 1007709) (lf 1007709)) (lf 3440925)) (node (node (lf 116558434312338) (lf 8264898028930557345808) (lf 116558434312338) (lf 116558434312338)) (node (lf 34638576148511) (lf 837761893560385576) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925315) (lf 8781505941087655018510) (lf 1925315) (lf 1925315)) (lf 3440973)) (node (node (lf 88521357582479) (lf 6862900447727854010392) (lf 88521357582479) (lf 88521357582479)) (node (lf 57729259986953) (lf 1117002666804314164) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 801730897652367396) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 1144021519011135528) (lf 13745036271623) (lf 13745036271623)) (node (lf 15772016811) (lf 1008898681950502940) (lf 15772016811) (lf 15772016811)) (node (lf 102762974726248130400632852) (lf 81369430982676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523800687)) (node (node (lf 7600842271574581174410) (lf 139651063988300) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64324987297813) (lf 6862972508620426952734) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 7010429357724455305228) (lf 1728667) (lf 1728667)) (lf 3227943)) (node (node (lf 12282159251) (lf 79169937899536) (lf 12282159251) (lf 12282159251)) (node (lf 12819226783) (lf 1144006672785178664) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 801722100888240148) (lf 16443547845) (lf 16443547845)) (lf 3424599)) (node (node (lf 123705863905425) (lf 6862972505321892069400) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560226109437932765320) (lf 1144050653250650164) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040927441) (lf 855775192826740774) (lf 16040927441) (lf 16040927441)) (lf 107212048007184)))) (node (node (node (node (lf 1335429) (lf 927848735823216664) (lf 1335429) (lf 1335429)) (node (lf 15369314469) (lf 8264961083723387158552) (lf 15369314469) (lf 15369314469)) (node (lf 100948774286038799349235726) (lf 9371900852629469298742) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443547861) (lf 134148203708464) (lf 16443547861) (lf 16443547861))) (node (node (lf 7379454317793767399558) (lf 113262784528436) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 25841409253391) (lf 136347495333916) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728663) (lf 7010429355525432049672) (lf 1728663) (lf 1728663)) (lf 3326211)) (node (node (lf 114909770817679) (lf 9150269686876188377104) (lf 114909770817679) (lf 114909770817679)) (node (lf 9076653868811560468630) (lf 7379535385880762466334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 7674728317161321299980) (lf 1827023) (lf 1827023)) (lf 3408183)) (node (node (lf 14563877001) (lf 7822320286348798918672) (lf 14563877001) (lf 14563877001)) (node (lf 46734412161093) (lf 8264979110216524578862) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282128667113555558440) (lf 1098968479770247204) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309929))) (node (node (node (lf 4630618117) (lf 109964249595932) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1143997876692156440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750412361) (lf 9372062984415078187066) (lf 53331750412361) (lf 53331750412361)) (lf 8121131113)) (node (node (lf 9887797105876965343236) (lf 900827140072210486) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664260750) (lf 954873077803057180) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101272277) (lf 7674611221371986198536) (lf 15101272277) (lf 15101272277)) (lf 3391763)) (node (node (lf 46731190509587) (lf 6715326490739862650896) (lf 46731190509587) (lf 46731190509587)) (node (lf 94905178124558541550600218) (lf 9150539910550412492830) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942115) (lf 8781415869095107444750) (lf 942115) (lf 942115)) (lf 3227973)) (node (node (lf 10478164980977407000588) (lf 83566373601304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 927841584031383604) (lf 13893181639) (lf 13893181639)) (node (lf 7449960491) (lf 114359947362364) (lf 7449960491) (lf 7449960491)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 878304192522305566) (lf 4764803079) (lf 4764803079)) (node (lf 11342749833) (lf 954849988058529820) (lf 11342749833) (lf 11342749833)) (node (lf 15101206673) (lf 9372063005305799114848) (lf 15101206673) (lf 15101206673)) (lf 2056379)) (node (node (lf 96216999387275) (lf 1144021520219095098) (lf 96216999387275) (lf 96216999387275)) (node (lf 1089971177395601554) (lf 1117015860944044060) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 679963) (lf 7674728314962298044424) (lf 679963) (lf 679963)) (lf 3408159)) (node (node (lf 1237015) (lf 6715398548333900709904) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 1144006672784982056) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 765699907515662356) (lf 1876069) (lf 1876069)) (lf 3440975)) (node (node (lf 8191075032088930599054) (lf 8264852997332330070040) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485877828) (lf 123151745384500) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943823) (lf 1044925280483246116) (lf 16040943823) (lf 16040943823)) (lf 3277185))) (node (node (node (lf 40134926016521) (lf 837765199141748782) (lf 40134926016521) (lf 40134926016521)) (node (lf 11476967565) (lf 819750793317302300) (lf 11476967565) (lf 11476967565)) (node (lf 8117540287063797563540) (lf 104464342835262) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204310388927)) (node (node (lf 9346855575561) (lf 1144027568137027662) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716796102272647188) (lf 819741997224329246) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956932425629850) (lf 801728703997820940) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244331)) (node (node (lf 6715326495144419672198) (lf 1116971880478572560) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551866551) (lf 9150593959243499175976) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047274567) (lf 1098959680723877908) (lf 7047274567) (lf 7047274567)) (lf 3359067)) (node (node (lf 303139) (lf 9150368770466037219352) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 8264979114614571089974) (lf 1663051) (lf 1663051)) (node (lf 1900752) (lf 91266713354278) (lf 1900752) (lf 1900752)) (lf 83565232750616)))) (node (node (node (node (lf 1597575) (lf 1116976278524944408) (lf 1597575) (lf 1597575)) (node (lf 30239724199943) (lf 837753098675372056) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405666967751) (lf 7822320309438543102010) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121147447) (lf 1098976173398392882) (lf 8121147447) (lf 8121147447))) (node (node (lf 2885787659) (lf 116561319460916) (lf 2885787659) (lf 2885787659)) (node (lf 61027123585063) (lf 100060658843676) (lf 61027123585063) (lf 61027123585063)) (node (lf 9076798002143725928598) (lf 855771899257929736) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3547567)) (node (node (lf 114909770817673) (lf 783705503086903312) (lf 114909770817673) (lf 114909770817673)) (node (lf 1384601) (lf 8264979101420431556638) (lf 1384601) (lf 1384601)) (node (lf 12986944728738600517712) (lf 747685508603494414) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359035)) (node (node (lf 3959660571) (lf 1116971880478769168) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943859833552900) (lf 1008901980485681198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108608430249) (lf 936839992696242214) (lf 128108608430249) (lf 128108608430249)) (lf 3244397))) (node (node (node (lf 9463472261) (lf 116561319460892) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 9371900836136794882072) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388905489) (lf 9150539933640156676168) (lf 44535388905489) (lf 44535388905489)) (lf 16712130793)) (node (node (lf 79174300680324) (lf 954863182198366262) (lf 79174300680324) (lf 79174300680324)) (node (lf 1369121227842846736) (lf 113254932774940) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101272265) (lf 1044909887320358920) (lf 15101272265) (lf 15101272265)) (lf 3375385)) (node (node (lf 46731190542357) (lf 9150296708473952649232) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078634) (lf 9372062969021915398174) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 8781451897892126474254) (lf 1990885) (lf 1990885)) (lf 3162439)) (node (node (lf 10478164998020038557708) (lf 83567984214040) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 13893165191) (lf 1144014369366392884) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 1044939577892864062) (lf 15772246187) (lf 15772246187)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 954852741804097566) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 783718697226534940) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1745107) (lf 87970326142988) (lf 1745107) (lf 1745107)) (lf 16779215068)) (node (node (lf 96217938927759) (lf 1008916280780783688) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538661834773) (lf 6715371534432717832222) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608356753915930) (lf 9002947931467330224136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522847)) (node (node (lf 3691175955) (lf 7600842263873569800208) (lf 3691175955) (lf 3691175955)) (node (lf 69823216607263) (lf 9371765736944066543656) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315693637) (lf 855771900063236116) (lf 7315693637) (lf 7315693637)) (lf 3375445)) (node (node (lf 8191210140077751713934) (lf 756688303771942936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119311039013061) (lf 1008919572671742004) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911023) (lf 765703200144965670) (lf 16040911023) (lf 16040911023)) (lf 878294295977984016))) (node (node (node (lf 84122371432583) (lf 954870335063883822) (lf 84122371432583) (lf 84122371432583)) (node (lf 1343628) (lf 927837185984806940) (lf 1343628) (lf 1343628)) (node (lf 778329) (lf 104459980488752) (lf 778329) (lf 778329)) (lf 1148553160883421374)) (node (node (lf 44533509398543) (lf 1144030866671910996) (lf 44533509398543) (lf 44533509398543)) (node (lf 11437512784544503578662) (lf 927828389891833886) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321693) (lf 747674507984289804) (lf 6510321693) (lf 6510321693)) (lf 3211569)) (node (node (lf 1261056275853262868) (lf 819734302119346192) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015642808479) (lf 1008901980485484590) (lf 105015642808479) (lf 105015642808479)) (node (lf 16577798375) (lf 855765297222090772) (lf 16577798375) (lf 16577798375)) (lf 3539291)) (node (node (lf 1351843) (lf 900803493190074392) (lf 1351843) (lf 1351843)) (node (lf 13893197963) (lf 8265042165009354391606) (lf 13893197963) (lf 13893197963)) (node (lf 16443662515) (lf 1044928579018129450) (lf 16443662515) (lf 16443662515)) (lf 878294296514854936))))) (node (node (node (node (node (lf 155653) (lf 83567380430872) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 1116976278525083672) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132458639373) (lf 1144014369366573110) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528305913909) (lf 1098976173398310960) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 110512261111941) (lf 1144009973803499566) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026184060971) (lf 100059182432284) (lf 61026184060971) (lf 61026184060971)) (node (lf 679959) (lf 7674476113383164837896) (lf 679959) (lf 679959)) (lf 25770786912)) (node (node (lf 10035244958226898321416) (lf 5829855753602429288464) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12282388647) (lf 6863008537417445982238) (lf 12282388647) (lf 12282388647)) (node (lf 1843421) (lf 882782497342455820) (lf 1843421) (lf 1843421)) (lf 3227955)) (node (node (lf 10805780631) (lf 9371765723749927010320) (lf 10805780631) (lf 10805780631)) (node (lf 1556640) (lf 8264961095818015064110) (lf 1556640) (lf 1556640)) (node (lf 16040911015) (lf 9002866873271107174420) (lf 16040911015) (lf 16040911015)) (lf 3473761))) (node (node (node (lf 1597587) (lf 107213658325020) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 9371783742546483036184) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092566125297806) (lf 1144016568389828666) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114783987) (lf 1044942872669356092) (lf 17114783987) (lf 17114783987))) (node (node (lf 11476770955) (lf 136347495333923) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 900822184887795740) (lf 105015105904783) (lf 105015105904783)) (node (lf 5973385241) (lf 7674584199774221926408) (lf 5973385241) (lf 5973385241)) (lf 3457291)) (node (node (lf 3422724115) (lf 79169937702928) (lf 3422724115) (lf 3422724115)) (node (lf 34638710399027) (lf 954849988058906654) (lf 34638710399027) (lf 34638710399027)) (node (lf 1013431976714698912) (lf 936836692953399310) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178813)) (node (node (lf 10671579275) (lf 9150539902853831098384) (lf 10671579275) (lf 10671579275)) (node (lf 1026930679425286276) (lf 8265096203806836424750) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016041) (lf 104464342564912) (lf 16712016041) (lf 16712016041)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 139651063988252) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 783713199668314140) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858284177) (lf 1144030862041055308) (lf 114912858284177) (lf 114912858284177)) (lf 1121531563521933528)) (node (node (lf 25840603766799) (lf 900827140340645946) (lf 25840603766799) (lf 25840603766799)) (node (lf 32439284441139) (lf 954876376337989660) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711884953) (lf 936823494652952584) (lf 16711884953) (lf 16711884953)) (lf 3522841)) (node (node (lf 117108257235091) (lf 756683907336044560) (lf 117108257235091) (lf 117108257235091)) (node (lf 173726931304500) (lf 8264925063722461151272) (lf 173726931304500) (lf 173726931304500)) (node (lf 1892547) (lf 78072573820942) (lf 1892547) (lf 1892547)) (lf 3457353)) (node (node (lf 10551960982613777367054) (lf 1143997876691763224) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 40136939708425) (lf 1144016568389681204) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 8560036937906308562980) (lf 1957999) (lf 1957999)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 107213658423336) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 92364077334556) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327135043605) (lf 87970863013908) (lf 64327135043605) (lf 64327135043605)) (lf 1999068)) (node (node (lf 6420178585566483398790) (lf 116561319460940) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661720085) (lf 9371702681051725103134) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810587) (lf 8781289767206029213708) (lf 1810587) (lf 1810587)) (lf 3326245)) (node (node (lf 10268893319) (lf 819734300642934800) (lf 10268893319) (lf 10268893319)) (node (lf 12819292335) (lf 7822320299542938452008) (lf 12819292335) (lf 12819292335)) (node (lf 16443580645) (lf 9002749779680795328532) (lf 16443580645) (lf 16443580645)) (lf 3539285)) (node (node (lf 123705863954577) (lf 9371702677753190219800) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107668906121) (lf 1144030862041055284) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203773452463) (lf 801731997163995174) (lf 140203773452463) (lf 140203773452463)) (lf 837759150552727568)))) (node (node (node (node (lf 1106053) (lf 878304192119652376) (lf 1106053) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 819738700165857304) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 61028197556295) (lf 9371873831031705026614) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662549) (lf 127550328635440) (lf 16443662549) (lf 16443662549))) (node (node (lf 7379382255801213173892) (lf 107214866432052) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34637904994319) (lf 113254932578332) (lf 34637904994319) (lf 34637904994319)) (node (lf 1777863) (lf 720657313366704136) (lf 1777863) (lf 1777863)) (lf 3252619)) (node (node (lf 10035389090457605734408) (lf 6862873421732043227152) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015642841255) (lf 8264961087021922041886) (lf 105015642841255) (lf 105015642841255)) (node (lf 1040479) (lf 1071933684510588940) (lf 1040479) (lf 1040479)) (lf 3506485)) (node (node (lf 14563877013) (lf 8264979093723850162192) (lf 14563877013) (lf 14563877013)) (node (lf 1630403) (lf 837765193303277614) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 801730904363253796) (lf 1908841) (lf 1908841)) (lf 3309923))) (node (node (node (lf 1409359877) (lf 100066497314844) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 954846689524023320) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535523156041) (lf 9371900854828492554298) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372063017957968363702) (lf 1099005860212703292) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15944059559947) (lf 139648916504628) (lf 15944059559947) (lf 15944059559947)) (node (lf 131404458746023) (lf 1116994970222805020) (lf 131404458746023) (lf 131404458746023)) (node (lf 8120901705) (lf 7674593206973476683784) (lf 8120901705) (lf 8120901705)) (lf 3440913)) (node (node (lf 1220629) (lf 1116971880478375952) (lf 1220629) (lf 1220629)) (node (lf 33539064487963) (lf 7822347315643144585246) (lf 33539064487963) (lf 33539064487963)) (node (lf 942181) (lf 8781397854696597929998) (lf 942181) (lf 942181)) (lf 3547567)) (node (node (lf 837756402512576650) (lf 711652306021744664) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 6912860231) (lf 9371954891426951331886) (lf 6912860231) (lf 6912860231)) (node (lf 7449976939) (lf 130852622024752) (lf 7449976939) (lf 7449976939)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 819744752982736926) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 900806791724777500) (lf 128104447402149) (lf 128104447402149)) (node (lf 15101206729) (lf 9150593983432754987092) (lf 15101206729) (lf 15101206729)) (lf 2089211)) (node (node (lf 25840603750407) (lf 1008913531397734458) (lf 25840603750407) (lf 25840603750407)) (node (lf 133603213598867) (lf 1008922871206674460) (lf 133603213598867) (lf 133603213598867)) (node (lf 761883) (lf 1098953083654209544) (lf 761883) (lf 761883)) (lf 3490077)) (node (node (lf 954846693886673028) (lf 9150341744470226436112) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705591) (lf 954855485616848936) (lf 69823216705591) (lf 69823216705591)) (node (lf 1990851) (lf 7674728318260832927758) (lf 1990851) (lf 1990851)) (lf 3457357)) (node (node (lf 105014166282383) (lf 7379409281792660979736) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535120437257) (lf 1144024264971190324) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538449985582) (lf 9002812838871671652388) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3539327))) (node (node (node (lf 13745036271621) (lf 95668450787374) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550758539) (lf 1116985074618007580) (lf 12550758539) (lf 12550758539)) (node (lf 102762974708232082422267924) (lf 10738098224) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8523735103)) (node (node (lf 7600842271574581174406) (lf 954876383787122766) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11363464594523139899412) (lf 8264925058224903012382) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 2056395) (lf 7674512144379207122956) (lf 2056395) (lf 2056395)) (lf 3326247)) (node (node (lf 10671546503) (lf 927820693310439440) (lf 10671546503) (lf 10671546503)) (node (lf 17114325167) (lf 8265096200508301541416) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 81367887380500) (lf 16443547813) (lf 16443547813)) (lf 3473751)) (node (node (lf 15100813465) (lf 7379481339386699038744) (lf 15100813465) (lf 15100813465)) (node (lf 8560262138234951729288) (lf 7379535399074901999670) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1949928) (lf 882796790993616934) (lf 1949928) (lf 1949928)) (lf 1008913528579162128)))) (node (node (node (node (lf 1597573) (lf 954852741401444376) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 9150404799263056248856) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100949364644900102929465358) (lf 9150593966940080570422) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117027414004498644) (lf 936853181466918960) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7379454317793767399556) (lf 116553870114851) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026049810471) (lf 139646432870428) (lf 61026049810471) (lf 61026049810471)) (node (lf 2023623) (lf 7674512142180183867400) (lf 2023623) (lf 2023623)) (lf 3350935)) (node (node (lf 88520417976457) (lf 9371630615761105649680) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499305) (lf 837756397210255390) (lf 1499305) (lf 1499305)) (node (lf 2089183) (lf 8781587004781436207116) (lf 2089183) (lf 2089183)) (lf 3424567)) (node (node (lf 7969714099905612644488) (lf 9150485859658302554128) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 42336097181701) (lf 9150422825756193669166) (lf 42336097181701) (lf 42336097181701)) (node (lf 16712016103) (lf 91270202916902) (lf 16712016103) (lf 16712016103)) (lf 3342697))) (node (node (node (lf 2483200005) (lf 13086851100) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 7822347312344609701912) (lf 1384489) (lf 1384489)) (node (lf 44535523123217) (lf 954873077803089992) (lf 44535523123217) (lf 44535523123217)) (lf 13872496543863466164312)) (node (node (lf 9887797112474035109892) (lf 107214598144054) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1071961176664227982) (lf 1008916274136809500) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564368585) (lf 74770817613832) (lf 14564368585) (lf 14564368585)) (lf 3178773)) (node (node (lf 46732801122323) (lf 6862900443329807499280) (lf 46732801122323) (lf 46732801122323)) (node (lf 94905178124557991190806554) (lf 9371900839435329765406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 106994141370981130044981282) (lf 78069352497166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260741)) (node (node (lf 10478164998020038606868) (lf 819738698689249304) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15503794375) (lf 954863182198259764) (lf 15503794375) (lf 15503794375)) (node (lf 16846282987) (lf 130852622024764) (lf 16846282987) (lf 16846282987)) (lf 3473785))) (node (node (node (lf 2617368583) (lf 900827138461597726) (lf 2617368583) (lf 2617368583)) (node (lf 15637749925) (lf 1008893184392282140) (lf 15637749925) (lf 15637749925)) (node (lf 1008921229322158224) (lf 855758701561626632) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114816755)) (node (node (lf 87420906365063) (lf 109964249628744) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376418857106) (lf 1144037459110920220) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1007691) (lf 8560226073697495678984) (lf 1007691) (lf 1007691)) (lf 3440927)) (node (node (lf 1677910035) (lf 6862972500923845558288) (lf 1677910035) (lf 1677910035)) (node (lf 34638307647519) (lf 6863008542915004121128) (lf 34638307647519) (lf 34638307647519)) (node (lf 7315726437) (lf 87970862727188) (lf 7315726437) (lf 7315726437)) (lf 3457359)) (node (node (lf 8191210140627843104918) (lf 9150296712871999160344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135164195684672269221896) (lf 136347495530548) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943791) (lf 90167201726500) (lf 16040943791) (lf 16040943791)) (lf 878285499884830736))) (node (node (node (lf 40134926082057) (lf 878304193596047406) (lf 40134926082057) (lf 40134926082057)) (node (lf 11409850508) (lf 837765192095219740) (lf 11409850508) (lf 11409850508)) (node (lf 9003002018649834406036) (lf 14160461872) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1148555360443678942)) (node (node (lf 26939175854093) (lf 1008922877850550356) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 837756396002246686) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 87970325954572) (lf 1810525) (lf 1810525)) (lf 3260715)) (node (node (lf 1253401) (lf 1143993478645448720) (lf 1253401) (lf 1253401)) (node (lf 105015911243935) (lf 819750793317351470) (lf 105015911243935) (lf 105015911243935)) (node (lf 7047274535) (lf 801722101559345172) (lf 7047274535) (lf 7047274535)) (lf 3391835)) (node (node (lf 319523) (lf 9371729699350954491928) (lf 319523) (lf 319523)) (node (lf 5302231115) (lf 9150422830154240180278) (lf 5302231115) (lf 5302231115)) (node (lf 1990771) (lf 1071947978161750054) (lf 1990771) (lf 1990771)) (lf 83567380234264)))) (node (node (node (node (lf 1204363) (lf 1116976278525206552) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 7600896311467144855576) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967695) (lf 8265042167208377647162) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523800631) (lf 936853181466918972) (lf 8523800631) (lf 8523800631))) (node (node (lf 5033271307) (lf 123151745187875) (lf 5033271307) (lf 5033271307)) (node (lf 61026049777679) (lf 954863182198259740) (lf 61026049777679) (lf 61026049777679)) (node (lf 1777753) (lf 882793497022201864) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 720655664502898824) (lf 79168327090192) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 2039977) (lf 9150422816960100646942) (lf 2039977) (lf 2039977)) (node (lf 123709890896033) (lf 765699907113009166) (lf 123709890896033) (lf 123709890896033)) (lf 3391803)) (node (node (lf 2080595987) (lf 1143993478645645328) (lf 2080595987) (lf 2080595987)) (node (lf 125908377215173) (lf 1116988373153185838) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241481) (lf 1071947981517602854) (lf 15638241481) (lf 15638241481)) (lf 3342701))) (node (node (node (lf 10000343173) (lf 123156241842204) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 9150593950447406153752) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395921) (lf 9371900862525073948744) (lf 53331750395921) (lf 53331750395921)) (lf 136905641238745)) (node (node (lf 1171471) (lf 954870335600754742) (lf 1171471) (lf 1171471)) (node (lf 167129056133136) (lf 116553870311452) (lf 167129056133136) (lf 167129056133136)) (node (lf 16711950553) (lf 801715504489578504) (lf 16711950553) (lf 16711950553)) (lf 3408153)) (node (node (lf 46732801155093) (lf 9371657637358869921808) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078618) (lf 6715398561528040243240) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 855761998687207438) (lf 1876163) (lf 1876163)) (lf 3342663)) (node (node (lf 1302559) (lf 927825091356753944) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 927843783054671924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 200118431989860) (lf 1071961175657136190) (lf 200118431989860) (lf 200118431989860)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 954870333990141982) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 92362466721820) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 122606285062156) (lf 1728707) (lf 1728707)) (lf 2048244)) (node (node (lf 113810124972175) (lf 1117002671837872200) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325524299827) (lf 6862945487022662680606) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827037) (lf 720654015100207116) (lf 1827037) (lf 1827037)) (lf 3178789)) (node (node (lf 3691241495) (lf 7822203192758487072784) (lf 3691241495) (lf 3691241495)) (node (lf 12819325111) (lf 837761894768394280) (lf 12819325111) (lf 12819325111)) (node (lf 7315693605) (lf 882793497827508244) (lf 7315693605) (lf 7315693605)) (lf 3391829)) (node (node (lf 88521357598865) (lf 6715371531134182948888) (lf 88521357598865) (lf 88521357598865)) (node (lf 128107132035269) (lf 1117005965339246644) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114718415) (lf 91263492030502) (lf 17114718415) (lf 17114718415)) (lf 878297594512916496))) (node (node (node (lf 110511187370119) (lf 1008901984982138926) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 954858784151683100) (lf 1433647) (lf 1433647)) (node (lf 729159) (lf 855781791305809970) (lf 729159) (lf 729159)) (lf 9408965512754617893054)) (node (node (lf 26939175837705) (lf 1117015865977405536) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437512784544503578646) (lf 954849988058710046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820749) (lf 7010510422517748121612) (lf 6241820749) (lf 6241820749)) (lf 3244337)) (node (node (lf 10330573011789929414664) (lf 7600878292670588829712) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551833775) (lf 1116988373152989230) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638257863) (lf 1044916484390223892) (lf 15638257863) (lf 15638257863)) (lf 3318163)) (node (node (lf 1368227) (lf 83567984410648) (lf 1368227) (lf 1368227)) (node (lf 42336231399437) (lf 9150485880549023481910) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 1071950177185005610) (lf 16577880243) (lf 16577880243)) (lf 783715955561054232))))) (node (node (node (node (node (lf 90119) (lf 107212584681496) (lf 90119) (lf 90119)) (node (lf 10773132748219717271556) (lf 1143997876691959832) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59928551661581) (lf 7822347328837284118582) (lf 59928551661581) (lf 59928551661581)) (node (lf 64328208916533) (lf 104457765879856) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 110511187435657) (lf 1144021519413788718) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637904994343) (lf 102258474123292) (lf 34637904994343) (lf 34637904994343)) (node (lf 581655) (lf 720654014831771656) (lf 581655) (lf 581655)) (lf 3162371)) (node (node (lf 10035389073414974177288) (lf 6420151563962208682000) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819292327) (lf 7379517371482252951582) (lf 12819292327) (lf 12819292327)) (node (lf 1810645) (lf 936825693676208140) (lf 1810645) (lf 1810645)) (lf 3277107)) (node (node (lf 10268893321) (lf 7379535378184181071888) (lf 10268893321) (lf 10268893321)) (node (lf 565315) (lf 9150404811357684154414) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 7674728321559367811092) (lf 16577781927) (lf 16577781927)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 107214061027356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 7822320290746845429784) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125265038) (lf 7822347331036307374138) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880247) (lf 107759387836476) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476787339) (lf 136350381572148) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746027) (lf 927843783054671900) (lf 131404458746027) (lf 131404458746027)) (node (lf 6510288969) (lf 8560027915313891016712) (lf 6510288969) (lf 6510288969)) (lf 3178765)) (node (node (lf 82814444134824463330082835) (lf 927820693310242832) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638710399019) (lf 1008893184392658974) (lf 34638710399019) (lf 34638710399019)) (node (lf 1013431976446263456) (lf 1071944681774759950) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195197)) (node (node (lf 12550660251) (lf 9371900831738748370960) (lf 12550660251) (lf 12550660251)) (node (lf 1026937276495052932) (lf 9150539919346505515054) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638012073) (lf 107762877497392) (lf 15638012073) (lf 15638012073)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 878297595452440606) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 86864908501020) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101206735) (lf 8265096221399022469198) (lf 15101206735) (lf 15101206735)) (lf 2056315)) (node (node (lf 43432789811215) (lf 107214866579514) (lf 43432789811215) (lf 43432789811215)) (node (lf 92484965266054652776169490) (lf 1008919572671741980) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 778333) (lf 1044909887320457224) (lf 778333) (lf 778333)) (lf 3375389)) (node (node (lf 83572884127876) (lf 7600815242275805528080) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 9371729708147047514152) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 1071934784022216718) (lf 1892515) (lf 1892515)) (lf 3375437)) (node (node (lf 86441664369572064459407374) (lf 711652307498156056) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874311) (lf 954873077803057204) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826438094895) (lf 90163980402724) (lf 69826438094895) (lf 69826438094895)) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 927848736896958504) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550791339) (lf 927833887449874460) (lf 12550791339) (lf 12550791339)) (node (lf 102762974726248130400632900) (lf 87970863112212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2089087)) (node (node (lf 7600770206283894702214) (lf 123158389325900) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64325524299813) (lf 783713200071098398) (lf 64325524299813) (lf 64325524299813)) (node (lf 2056415) (lf 720657313635139596) (lf 2056415) (lf 2056415)) (lf 3162407)) (node (node (lf 12282175639) (lf 837748699420852240) (lf 12282175639) (lf 12282175639)) (node (lf 12819292319) (lf 1008898681950797864) (lf 12819292319) (lf 12819292319)) (node (lf 15638241477) (lf 6567788569145960087572) (lf 15638241477) (lf 15638241477)) (lf 3359063)) (node (node (lf 15100813471) (lf 783709901536215064) (lf 15100813471) (lf 15100813471)) (node (lf 8560262142083443769540) (lf 1117015860944044084) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773255855) (lf 8781451911086266007590) (lf 140203773255855) (lf 140203773255855)) (lf 878304191582781456)))) (node (node (node (node (lf 1138821) (lf 900827138058944536) (lf 1138821) (lf 1138821)) (node (lf 10773348927598900822020) (lf 7600878297068635340824) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 61028197523471) (lf 8265096208204882935862) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712114405) (lf 7248248880) (lf 16712114405) (lf 16712114405))) (node (node (lf 7379454313395251101828) (lf 109964249595956) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61027123601455) (lf 116553870114844) (lf 61027123601455) (lf 61027123601455)) (node (lf 2023641) (lf 666607514862911496) (lf 2023641) (lf 2023641)) (lf 3260675)) (node (node (lf 88520417992845) (lf 7600743184681767469072) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015642841239) (lf 9150404802561591132190) (lf 105015642841239) (lf 105015642841239)) (node (lf 778271) (lf 1098955282677465100) (lf 778271) (lf 778271)) (lf 3522869)) (node (node (lf 10805780617) (lf 9150422809263519252496) (lf 10805780617) (lf 10805780617)) (node (lf 1663171) (lf 7600896323561772761134) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 90170691387428) (lf 66527500509225) (lf 66527500509225)) (lf 3211625))) (node (node (node (lf 2483101701) (lf 107214597963804) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 1008889885857775640) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412365) (lf 9150593969139103825978) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 130849266565180) (lf 2039929) (lf 2039929))) (node (node (lf 15944059559941) (lf 139651063988276) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384938639) (lf 1144016568389681180) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973286937) (lf 8560036922513145774088) (lf 5973286937) (lf 5973286937)) (lf 3457297)) (node (node (lf 15944596496403) (lf 1143993478645252112) (lf 15944596496403) (lf 15944596496403)) (node (lf 67624059232307) (lf 8265069173412979130398) (lf 67624059232307) (lf 67624059232307)) (node (lf 876647) (lf 765690006005432334) (lf 876647) (lf 876647)) (lf 3178821)) (node (node (lf 33537050976269) (lf 756688302966538264) (lf 33537050976269) (lf 33537050976269)) (node (lf 5302181895) (lf 9372062977818008420398) (lf 5302181895) (lf 5302181895)) (node (lf 7315742763) (lf 97867272781874) (lf 7315742763) (lf 7315742763)) (lf 3408249))) (node (node (node (lf 1006706695) (lf 878301993499017246) (lf 1006706695) (lf 1006706695)) (node (lf 11342766217) (lf 86866519113756) (lf 11342766217) (lf 11342766217)) (node (lf 123709085524113) (lf 9371954912317672259668) (lf 123709085524113) (lf 123709085524113)) (lf 2056435)) (node (node (lf 43433863667727) (lf 1116994973108994106) (lf 43433863667727) (lf 43433863667727)) (node (lf 837769598262853778) (lf 1117009263874179100) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 680011) (lf 7674701293364533772296) (lf 680011) (lf 680011)) (lf 3522845)) (node (node (lf 116558232961156) (lf 9371702673355143708688) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576082975) (lf 1008898681950601256) (lf 34638576082975) (lf 34638576082975)) (node (lf 1597603) (lf 738678309751390228) (lf 1597603) (lf 1597603)) (lf 3359055)) (node (node (lf 105014032031887) (lf 711652309108768792) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729259970569) (lf 113254932774964) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538181550126) (lf 882795691481989156) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3178881))) (node (node (node (lf 22541666230281) (lf 107214061076526) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772115115) (lf 1144006672784883740) (lf 15772115115) (lf 15772115115)) (node (lf 134704470204565) (lf 10738196528) (lf 134704470204565) (lf 134704470204565)) (lf 115457101795695841518534718)) (node (node (lf 7600842271574514024582) (lf 1008919579315667022) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11363716799950764785700) (lf 9150368773764572102686) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1663131) (lf 9002677717688710758412) (lf 1663131) (lf 1663131)) (lf 3162411)) (node (node (lf 12282224791) (lf 954842291477315600) (lf 12282224791) (lf 12282224791)) (node (lf 17114325151) (lf 9150539916047970631720) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 855765297221992468) (lf 15369543845) (lf 15369543845)) (lf 3490135)) (node (node (lf 15100813457) (lf 7822203197156533583896) (lf 15100813457) (lf 15100813457)) (node (lf 8560262142083443769480) (lf 837769591349788726) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1949904) (lf 936839987327369254) (lf 1949904) (lf 1949904)) (lf 1116999919636250640)))) (node (node (node (node (lf 1138823) (lf 954870333587488792) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 9371765728147973521432) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 9371954895824997842998) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 1071961172301299760) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 116559171977268) (lf 1138699) (lf 1138699)) (node (lf 34637770743823) (lf 837769590141796380) (lf 34637770743823) (lf 34637770743823)) (node (lf 1630359) (lf 87970057420808) (lf 1630359) (lf 1630359)) (lf 3482023)) (node (node (lf 114908697043081) (lf 711647907975233552) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499289) (lf 7600896314765679738910) (lf 1499289) (lf 1499289)) (node (lf 1826975) (lf 6567707501054132387854) (lf 1826975) (lf 1826975)) (lf 3506487)) (node (node (lf 1269787) (lf 954842291477512208) (lf 1269787) (lf 1269787)) (node (lf 46734143692805) (lf 9371783754641110941742) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257865) (lf 91270203015206) (lf 15638257865) (lf 15638257865)) (lf 3178861))) (node (node (node (lf 4630683653) (lf 113262784528412) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 8265096191712208519192) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412305) (lf 7822347338732888768584) (lf 53331750412305) (lf 53331750412305)) (lf 136905775554793)) (node (node (lf 9731940491) (lf 927848737836482614) (lf 9731940491) (lf 9731940491)) (node (lf 26941189333009) (lf 1117002666804314140) (lf 26941189333009) (lf 26941189333009)) (node (lf 16711885013) (lf 855758700152225800) (lf 16711885013) (lf 16711885013)) (lf 3195157)) (node (node (lf 15944596496389) (lf 7822131135164449013776) (lf 15944596496389) (lf 15944596496389)) (node (lf 105015911276715) (lf 9150593953745941037086) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892581) (lf 855761998687109134) (lf 1892581) (lf 1892581)) (lf 3293509)) (node (node (lf 10478164998020038606860) (lf 837753097467166744) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13490512007) (lf 1008906378532012084) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 134151156957244) (lf 16040943787) (lf 16040943787)) (lf 3506553))) (node (node (node (lf 4764852231) (lf 107212987531294) (lf 4764852231) (lf 4764852231)) (node (lf 128104447385737) (lf 1116979577059786780) (lf 128104447385737) (lf 128104447385737)) (node (lf 696403) (lf 950373879711924232) (lf 696403) (lf 696403)) (lf 17114816747)) (node (node (lf 96216999387271) (lf 927851487487967304) (lf 96216999387271) (lf 96216999387271)) (node (lf 8929061901273685835922) (lf 1144050653250650140) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 614427) (lf 936823496532164616) (lf 614427) (lf 614427)) (lf 3473695)) (node (node (lf 2080579607) (lf 7379481334988652527632) (lf 2080579607) (lf 2080579607)) (node (lf 69823216672815) (lf 7822239234749645635624) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047258149) (lf 801728704534691860) (lf 7047258149) (lf 7047258149)) (lf 3490127)) (node (node (lf 8191210140627843104910) (lf 9371657641756916432920) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877768) (lf 139646433067060) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114718439) (lf 1071946878650122276) (lf 17114718439) (lf 17114718439)) (lf 107212047613968))) (node (node (node (lf 79791760605864921497911300) (lf 900827139535339566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1392804) (lf 900815587817930780) (lf 1392804) (lf 1392804)) (node (lf 9002984002601856041108) (lf 14965768240) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1148555360443547838)) (node (node (lf 44531361898509) (lf 1117009266760155220) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638307680295) (lf 900806791724957726) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321749) (lf 855771899526365196) (lf 6510321749) (lf 6510321749)) (lf 3326251)) (node (node (lf 1261021641035644936) (lf 6863008529720864587792) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200551866543) (lf 927837185984856110) (lf 140200551866543) (lf 140200551866543)) (node (lf 7449927719) (lf 7010564470111323176980) (lf 7449927719) (lf 7449927719)) (lf 3440987)) (node (node (lf 352291) (lf 819738698689445912) (lf 352291) (lf 352291)) (node (lf 5302214667) (lf 9371783759039157452854) (lf 5302214667) (lf 5302214667)) (node (lf 7852679219) (lf 8781505954281794551846) (lf 7852679219) (lf 7852679219)) (lf 107212584484888)))) (node (node (node (node (lf 1335435) (lf 1116999920173121560) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 7822257240352062128152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405532717199) (lf 9150485882748046737466) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114800375) (lf 104460852903996) (lf 17114800375) (lf 17114800375))) (node (node (lf 2885804043) (lf 123156241842228) (lf 2885804043) (lf 2885804043)) (node (lf 105015105904807) (lf 1008906378532012060) (lf 105015105904807) (lf 105015105904807)) (node (lf 6510288981) (lf 6125057697579801018376) (lf 6510288981) (lf 6510288981)) (lf 3227913)) (node (node (lf 936828446616682632) (lf 819734300642738192) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 2039961) (lf 9371783745845017919518) (lf 2039961) (lf 2039961)) (node (lf 123709622460577) (lf 87970460073998) (lf 123709622460577) (lf 123709622460577)) (lf 3440955)) (node (node (lf 2080595979) (lf 7822347307946563190800) (lf 2080595979) (lf 2080595979)) (node (lf 117111478853765) (lf 1144009971320061998) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241449) (lf 93469226172458) (lf 15638241449) (lf 15638241449)) (lf 3162479))) (node (node (node (lf 11074084997) (lf 123158389325852) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128487) (lf 9371954879332323426328) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750363153) (lf 954876376337989708) (lf 53331750363153) (lf 53331750363153)) (lf 16712114409)) (node (node (lf 43431850270731) (lf 1008913531129298998) (lf 43431850270731) (lf 43431850270731)) (node (lf 1369121227842846736) (lf 123151745384476) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101272217) (lf 7674647250169005228040) (lf 15101272217) (lf 15101272217)) (lf 3424537)) (node (node (lf 46732801187861) (lf 6420223621556246741008) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998013082) (lf 6862972514117985091624) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 882783596854083598) (lf 1876131) (lf 1876131)) (lf 3375433)) (node (node (lf 10551960965571011592206) (lf 954846689523630104) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1646665) (lf 954865381221548084) (lf 1646665) (lf 1646665)) (node (lf 1639370194860933196) (lf 936856485370658884) (lf 1639370194860933196) (lf 1639370194860933196)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 1008913529518686238) (lf 11208351879) (lf 11208351879)) (node (lf 10994520702000933650442) (lf 819747494782369820) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1990867) (lf 116007872462860) (lf 1990867) (lf 1990867)) (lf 16779215068)) (node (node (lf 113810124955787) (lf 1144024269602144328) (lf 113810124955787) (lf 113810124955787)) (node (lf 29140480991253) (lf 7822176178857304195102) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810643) (lf 639588116927201292) (lf 1810643) (lf 1810643)) (lf 3195173)) (node (node (lf 3691175943) (lf 8264925050528321617936) (lf 3691175943) (lf 3691175943)) (node (lf 12819325103) (lf 8264979106917989695528) (lf 12819325103) (lf 12819325103)) (node (lf 7852564549) (lf 1044923084413141012) (lf 7852564549) (lf 7852564549)) (lf 3424597)) (node (node (lf 10805829785) (lf 6862945483724127797272) (lf 10805829785) (lf 10805829785)) (node (lf 114912455598217) (lf 1144027563506122804) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718383) (lf 855775192826642470) (lf 17114718383) (lf 17114718383)) (lf 89619861766160))) (node (node (node (lf 110512261111943) (lf 1008913530592428078) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189349415) (lf 1008901980485435420) (lf 26941189349415) (lf 26941189349415)) (node (lf 974937) (lf 104459175182396) (lf 974937) (lf 974937)) (lf 8523817057)) (node (node (lf 44531361882121) (lf 1144037463741677664) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512780695877238806) (lf 1008893184392462366) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820701) (lf 76969840869388) (lf 6241820701) (lf 6241820701)) (lf 3260721)) (node (node (lf 1261056275853262856) (lf 7822239221555506102288) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 140200551768223) (lf 1144009971319865390) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638257831) (lf 1098959680723976212) (lf 15638257831) (lf 15638257831)) (lf 3375457)) (node (node (lf 1400995) (lf 927825091356950552) (lf 1400995) (lf 1400995)) (node (lf 59928820162629) (lf 954863182198439990) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846315699) (lf 8781505956480817807402) (lf 16846315699) (lf 16846315699)) (lf 878297595049787416))))))
set_option maxRecDepth 524288 in
private def p26064 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26c65281f30e6e32cc66b855d0b5e11bc16f82e1192a336c2d982c50dd61eac37982630006001c105825f043d1bae0f986e10dd6082c000821e8b67026c652855d03e63ab43dd86dd041600a401c8e9488df1cdc659809b194a00d423786dd19161eec15885b319b11cde0328cbf054e33642bb8b430dce1eec36e8065197e026c65286f1806a082616c8cc4806b026c65281f3040e08240148039006a15846698c951cce336a132c2650dbd16ce2d987368a53336464582998b660a6404f826288df015414981f30de2088c294852f041211bc62b46f183e61b9c37487bb0f7a1b7437882090a56315a28fc48d091e147a62bc09f0526098a39bc2950aee3a72332c50308e914ee1c38407073511be74286dc866f0034072428f840217ec169428d8efa1cda12fc2810db908862bd8550831b0edc01340659972026c652818d046e32b411a83050402091466a857f0462018c032801918ae3164169853b0bfa126c3218321098616a20c6ccb9044239bc0c6827d0cc9063619183050402026c652818d04be08ac11982510b0a335466c8557051a32cc19b8cc5199e0a3c237428d8402026c65281f3050a16cc13086f30f561b8410580351c6a325212fc30504020064169418d86460c141008c5718b2150c16685fd0bf608cc66d800d00ca018c02f849b191606346598337198a333c146846e831b026c652856103e60a0c04f825f0de61eac370820905d632540c681469cdf32e411083051cde1996662846f9d5211ba193c09b194a07cc1318ea70b660c9c3328cd89cdf080413e8e6f002e0074119854305ad39be13e82011cde08cc00c805f05ae322c2a482831d4939be13e85410b0a09c466c82851965088665c8201195a088413e82891cde0a2c1438c8b19b2333c05385b7066e09c2110c2210f761b74662846f813632940f98eab19b6335c2ae8209041639d40148039025211bc6694eab83e615841738208844332b465c82211d553ac666b8cd91d5f16b42de42218dce026c65281f305ea088410f852900023aa41054eab84023aac16782d30bf6336c04d8ca50ac20c8c0f98cc505ce1ca41044ead8dde1b9c130825f0a5e001c1114eab997204a404d8ca5192a00d40f98e75040e3aa636f87bd0df60ae2394c6e10f561ca41a24ea783e6097a752c2711965088604d8ca503e60bd41828cad046e0882751c4b5093511be237814e9d4301941184e9f8096399a3c8c7ab0f2106ae0d581a9004d16ae2d582c89d3b07dc37386ef0446001c13146a98f7a1aa2749c7c30f5939ee3798e971cf51a1e343800a9d170a3c15c409b9d26026a5a1c1f504fa088411182f700aa333c1528c8a8f531eac3cd46c58f761c0a34dc69b0d891e5e2b485f28ccb0ab4667409b8136197632e84e30cc90e9e1c583a68d2b019424d468d8f461ea2344c5bd057209943cc409b81363312181c05f045d09963de86fa813702d4139856d03f608546428cd7013601340248cd3192a101c0d78a8a816b15b40fd8279008a085204dce9304ca026c0fd80b5196633141958cbf06460c9c667830305a20b3c2fd812919b60ba464a45ab865633122acc6950f390a063dd86e684cb07d4656824b03ee32cc05ac5ab0d1a336a04dce931d36334c1c381fb19ae16ac66d855916861a346598281042a00a40228049190a325404d8407016a3a1413242819d2616ac66d868d1966335c2ac81fb0a76331416e82e9197e32547208e350f2e0a0434486ef1d153a6e0fd804d0ade08522e0c4070b812d0e2d58cdb19ae16bc659868d99ae32e40fd8273198a321416e82e9197e32540248129042a14ec2b4856f1c6a0b5466a8cd3060a0c0c1338407195a2d0c66745ab99ae32e40fd856d042a004400a8029008a01340248c8519a63254203868d0b5616b42d78cd91966331416d8cbf0bf63a041698551066e099c1828579199e32b466a8b43847e0a1c5a1468d99ae156c20383870ada16fc3cd868d0e660e6c2318cc505b632fc73b863f0be53a6637386890f2e16f274bc68d0dd53a567338cd29d2709542f94281996632e47378281061a333a748c2b91d1f1b9c3dd86f89d1b1be415d4e8b84c216bc66b4e898f7a1bc2743c38b009a15bc1d24e858f761bba741c7ab0e653a062fd82d49cff1e6c73ec7ab0dc11a9e2ae8035041d02d6353872f016a04fc1cd4e7b83ee015414982229cf31f0c36840ed89161b543d9876a81d703ac00b80ec9cef17ec30a4e75994a33141728c949ce725cc502807117951a6602885750445147e288851f0cea13b421046978f6a1edc34b86990e8a1b0c1eb848702f939c63d387449cdf32b465c827f1965329e11f8237194d39b628884bd0a4539ae2898e509cd338fc0ed83f1834a009a1f5c3f1091a0faa733c38b08de15ac1d34e658f02398e3df875c9cc313fc23481b31cbf1d7c72ec7b30d95396e27d81b30a36396636487bf0f01395e1fa84088eaf1a643ab4e558ca6394e133833e9ca30ecc2134e4f8cb219e2726c6530cc5392e65a8cab050e3302724c5b704e1391e0bf8e458da21f0c35d4e438db21e243e5433b83360d0c1984339867613c419c4e418b5e16f271fc1690346076a71ec1a703a938ee16282fc9c73056409e817c898f22ac453855088f7115c23d84c708d538de0ae81c09c6b04a41694e3383e6082a718c0430175) (q (ReplayFast.packedGroup 6 0x8aa23cc45b08f111ce22d847288ef116c23b43a387160e8a1d2c38b0749108e28984228a4f144429343bd871a0ef2138c1ff04e1109628984248843144c21044278a26109a214c513085119f628a867c8ceb145433a46798a2a19e216ac20105a90b5e10082d685a7080416942d184020b420ecc51703b1074e28b81d29c7b145c71e41d58a2e07520ebc51703ad19de28a86768cf7145433d437186e23af271fc5171c7d3c1e0b0819483b7145c0ed4f0589ee14a2781c3b509353c060df84d708253bfe00c814c9dfb0564032c4ab0a1205fc3af80648caf055c32b4efb8b4619121cec45b0c260e7277cc13d1db93bde2bd85a89deb144c1d9849a9de739bc36946c38a2e1b0a3d4c1590a511cce1a3833c8b7f16fc3d487328e8b1d143d386c102ed1d763ae87bf0d7a05da296c3ab1cae0f5429687489d3b3a7431a4ef181a203540134c9582c63252777c70502ed3bb60f085869dd7143c0ab81c09dd310cc76a4ee78ca2193c2a847438f661d0a176c23705d91b3e39686ce83cb14140f24e518bc23942772c50519a50dfe326837f1d7d1c7675d81390d961d040bb452b8a561c72771c64b069a0cea652c0b119f1079628881e51949394628b80e31ca111a622b84689dc302c40db4edf827213fc76ec6050a513b6e27f8ed9827614a276bc7430f661ab276ac3ab07ad3ae62808eb888eb12dc23a42c7827e0b1a769c13f03693b4617182dd03693b3e36a871506011c26384869180161df434843778ca60dda766c15702f53b2e043845102410dde1bb8ebe9d9301bc0bf4e378a1e0d6471b47638a1e0d5471b472787661c9a3a7c7890ec51ac639686b083031f0c3a74177830212040bb4ec786ae39aa75fc5151d7d11d622d84749d8b115c251813f0c0a13fc2354ec3816210c40844ec18b1e12b403983ab086a0f5a238c6210b2a19121cec39d08e13afe2ef867888eb184423a4cb9894a32e2735c219060139762218e6a8e071c0c0bd46bf8a0202c435f8e5d03653af628b816f034e076a75dc19b068604e40da4eb9816206ca75bc6010cb93ad63098eb38c1a1542758c13f09fe18141634ead89fe04ec755c1570a513aa631586f09d4f138c272833c8b0f145c2c34e358a2238d2752c41d01d51b2627284dd0d913a862888ca49d3b398c3d74081810201ec0134e958a2a193431583690ced3a4e17e8331866239d63898e6f8f7e1c72733c4570726119a388c7c30e2138d625f852299b705b4051802699b33a4c3884cd787561d9e3e187670915335631286290aa1334e288844d09761482667c7c90eab1e9c3aa4cbf80e205fa65cc13b02f5083e288820e9967186c71d4cad86c60e12652c4530a490cee162833a992b145c1bc8e3c99170e4c6df4b438a2e2d0a62cc4a7087e146a5a1c3611c7911d628384748ccb116c33246db8e5a1b6a3e0c4f10cbd1e7636a82fd0e2b1ecc38a478782f61d7e3c187418f661afa39bc48b0d761f0c3b3472985ba1f0c38882fc8e4f177421047258a2a0dbc0ea84f10ced1b9e0ac834b0cad1b8628481a10a361dfc3e18157069e1b82368c6e70da1195e255850903421bdc0e046558cae19542a8471988b611d2383c45b08e10b3e3c48786825304a41674705836a1c0e10f86bc841706640ab820b03811bde722817a812b14541bf85df0cf5024e049800d01291bbe30f85150c16183c32686ee858f115c16346f58c3e1bc628a86f08de7187c28a836f0de3193433b46ef8cea1bae2e885d70aa11b9e3e1877e8dc31b440e046d98a2e0d9c364c16f03a91b0e0d280d103a514a625284570a511a9e39687188b671f0c3e045ab8b4617ca2c4c0f30365161e1b8816f1c790c9628883248ac302c40388c808a631d74296c7bf0e8114ae3df87c48a5311ac0bd846f8eba1efc35e43458cb2187c28a83630ced0c9e3ae87bf0da50c9625e820e858f11ac3af87b30d9606d2156c60b0c1e154214cc7890db1098672c81b4843f1efc364420f8a0a148a105c1b504131b443e186c680cb12ac28d40398072082a003c5890b0e126a002c1fd0b123a82001c209043e331414c8065197e026c65282c7192a000c00283450e4a1eec3778260800b07cc29585310009000e104821f198a001c656827d013632940f987070f461bd4130852b041e000c1938cb3054633642d68cd684c308240038cad055a03c414c8cb904fa026c65281f304c232cc1508c8b01ea321402182f7814a02ea163c209043e026c65281f30d4e335a10fc209198a0a6439440358f6e00263c486c2800f32e404d8ca5046e019465f8007199e0bdc14c827d03e600d436e87bb0dce1c0c10f8009058d0016107800505910ab614c8209198a0ab437d87bd0e4e0d12104c065197e026c1048ca4855b32e413e82bc8533001c14c42ab857a1bec3de87990b790a666678065197e0c9466242058dc21eac3cd85bc800f001c1028cb2800f001c04d8ca5053e32e411b8cac840b001c04d8ca503e608143d586f3197208dc65682ad055614a2102c205000e026c65281f3197208dc65682ad0556336464582990dee1cac3ce8eb0840b1c140038065197e026c65281f30a5a08142378c95024a16aa237c09b194a158466d85631d3e334a003c065197e026c65281f3000e32b414f82ad055632cc66c8c8b05321bcc3d586e10de1001e13e8065197e) (ReplayFast.packedGroup 6 0x3fce33f8a249fe3284c7f7c67f142d3fae586867f16213e3e5f9867f17ed11ee0ab86f71dd5012e02583a688db314c7f58c32878b115c23d846d078a05f435d869b0ece1ee47c743c5878a0f3c3b387ad0c693cde0388f369fdb05740ac89d49fd72cec3738a409fd3128c2588a369fcf13f423543d987c20f6424d4fe58afa15ec24d4fe389ee11aa7f0ca39095631327efc56d0c293f2e7e38ee68caf2fd4587865714293f1e2b2865c9b27364c7e382dd1f953f7627e87a89b6f145c28a83809b6305640bd4d939b6e364c6d84fdb872611a27ecc35906b62e0a7ebc6190c36304a7eac6190c36305a7e9c0c7190d3f4622581229f9f18143d44fcd82ae2c3a6c9c2d91b253f2e1738d8c9f8f3f1c6d74fc9888e148a7e3c2e11b1d394e1af8e529f8b1d3c3864fc3869a32ca7e0c1591f7f0b141a6861d1ceb3b8c73a82fc9d133a2437d4fbd940a1e9c5dc4c8799ba321c07e8d1e9f770ecc22183ee8f1312a43c44fb9827205ea7dbc79f0cdd1e8e0ab87a31e753ed63688f8a82a301bc0bb414b82a200440a54fb3887a02c43c44fb19cf23dca3d1c7a30da93ebe26085a307cd1c0632686608b13055c0cc84a5027613fc380846b0eb61d9473c86cf0b1206fa7d6c72b0d8d3eae0e0832708d53ea605880ad07321ce40054fa781c610a27d2c4470bc217c27d1cf2b082d3e8622384209f3f169c2f94f9d858a05ec7cdc2fd0e221aea7ccc42b0be53e5e1c784f29f2b033c0df4f938bbe14927c8c4671f1f0f0c31a4f8d8eea002a7c5c4f70a353e262ee84209f0f39e47a34f8586aa03140e24f838caa19d27c0c34f03853dfe1c186f48b43055c09e817b0a521aec2668e791c6d166e2cd85a10aa13df6349800a9ef701bc0324f45818e3d1420a4f79818e041a7bbc0c7037d3cee0d08f3a9dfb01bc77e4f758c3618d27b9c1991c6d3dc60cc81c0877b0ef424d4f6f818e05c23a6c4fd1cae1d342334f6d8e561d1a7b5c6c71cf206047a5cf4b037d3da62d3844d07dd3d9e0638d248cfb196433e41b5833206d27b2c5dd0ce93d8e1fa872a9ec3011c1d14f5f818e070a7aec3ab0f651e661d587989eb71b4428d4f598c9a187c33a4f578726344e0588d128adf15bc1d34f55887a146a7a9c7550f093d3e7a7846a9ea311a47a7ce631e9b1e0428d4f4b890e104a7a4c42f0f653d1e1a581a11d793d1626b81be9e8714140614f41843e06ca79fc07102ed3cf632986609e4f02c479347878f0e146a79dc3531dd53ce602383a49e6f055c06381791e6b1d047904f3389320752348c3ab018e1a44790470188de11aa348c74307ad030e25d8520817f041c08680c3017e032415c86910e011e6606387989e5b0de47964f31811a3cbe00c81469e5b196433b4f2b8eaa1b5a794c13d0a513c9e280821f0e9206cc26b84089e4b069c0ed4f23803a051a790c6d50ea61e6278fccd50ce93c762388f1b9dce197a78cc15902fd05c61d5841282d705c40b54f17897a144a78ac157033206fa789c77f1e2339e40df4f0f999e10423a6c74d0ec13c3610b825a9e1712cc1074f098f061d04255817a9e0305a40134ec78ad60e92734c3931b0d398628285229cb738cc13282c09c73135c20945318a620f52653ce7d1c650cbe197872a98b3193433c47ab8a0204ec3d545358d2214d262bc62b0ced1f4e2b383a48f87169c1f5446f88de05e23dfc5030966144a3dec6870d691eee32686748f670fd420847b189f63a823d5c39308d21d9434d8cb88f4f056465c47a589fe3a843c187a38e8232e23cfc5c50bd9010601e804108e505ae0b580268f33142c78042c789fe0b1a105c50f04151a5e25786968f2b145c734478d88ae39823c4c5091cb51df630e8ec68dc312ac370477b894a38e2393c4430e4d158e2848c588073158c01c472d83ea315a29dc55b0a751a6611e8ca68593090434c41c38a1e070a131c1f90591088e0fa822283ef07dc1314399870e0e621cdc387073511b622b846c8827142c209446b88ae11aa233c45708cd071e28781c6837f143c0df41c58a1e0712337c50d0cdd10662858418882f142c20b44118a16104220ac50b082908360f9820c840f07cc10347238e5a1c8a387c72d0e1d1db63c4876c8d671e2435946cd8f121b32345c7ab0d151a7e3d5869e8e631ef439846b78f7a1ada36fc7bd0dbd1de63de879881431e9c050474d8f4e1d32357c7a70d5d1cee3d9873a8ed71ecc3d8470b8f661c2a3b4c7bf0ed1049e3df81268e931efc3a4472b8f861daa38dc7c30e351a4e39586928eef1cac3d247758e561e5239cc72b0e711a863be86a08ee71e8c3e946b98f461ae21d8c7bb07611a1e3dd86868ee31eec3cf45358f1a14d226dc77b09b51dbe3bb84da8edb1de426d476b8ee6136a3b4c77509b5122e3b6848a8e7b1dc4245473b8ed6122a359c76f09151a963b4848a87631cec1d846938e7a0ec2093c6b3024d028635280a080171a4c005468f8d1e002a345c68b00153af60ae81c18a1e0702750c4ab0a37142428d439d8a0e0e72728c4431ca13a063268ebe9cef07bc7504129840204a2181c1fd0605393e2b68e769c93080474045258a2a393a230c1ff1c9108560fd821487430e2c1d0412b88c204aa118c1fd046108ce0fe82328a47144429245218a22148a289c5110a4108be0fe822e845b07f4116422b83fa))) (q (q (ReplayFast.packedGroup 6 0x113e18a831b063a3ffc05f809d089e22644d2444f97c604e428c82350a0a030c61d8071202e323412782531aa2353c2ba85570d0a16443c887d085e30c5418d831d1ffe02fc04e82f1182205645f181391886140422789a5016235542d88b3302aa31443018fbf1855180e1b083848b6306640d986c70d9639e43a081bf01f205da227ce61027211242278c491876142c1d584af0b6231440aa8b3303321bdc63383470c2e1bc22d8cc490a161874633453581b6075a178c31506360c747ff80bf013a04ec30085051c9a0bc45fa839717710bc63008505018612940ac82f117961eac5ea42f18a0a22ec726813b05e230cc1cbc3431ab10bc610784910a0a39340dc82f1068e1f040ea42f182b2030c252815f183e1eac611415f8c3a057a0dcc61d02b23c140ad8b1d02bf0b1473a415b827612940cc86f6813b28e44e18a15013a2fb44e18a05147204fc27f8505041e1c04248849d14822d0c23589d51f621d6a04eca05142a288c1628343033604fc27f84571036207417886010c06181c282820f0186127451588bb1482143430e8ee30c960d34391871f0e421db43e687650e2a1b34337846905f60bf40dc85770b620e5c0ad815f013a14d2178ca23058a0d0c09f84ff05e21c343a7846b093a083a05fc31b062a225405f896913423194282813f09fe128c3028ec50eca1b3c387874d03360d0c0dc82f1058a39dc50680b112151d36291842b0186286473b8fc91436243450e839301621d32632ca1f142214146328701147531960cd850d0c963b8c38f87210e2a3f247e18a2d146a12145fcc5011db92fb630089bb8a0a39324d0c5051e7925a605f889506360c544df89b508ae128c302861b1e8626e44dd84fd0726119c3ad8e630e2216cc3d786350b1a25a44db897b135a143c0ae8767075626f44bec5051f9125ee5a189798922083a4b4c61b1f9e26b40aa89c5069a192c7db48bb8c9a197a45cc15902ae2922392c0c309ea14a2318c61b0c322a8a298c36b01b607620aac1550a42123c2488724878b0b141a182f082ab1394271836f1e6614b205fc895062a0f1405f8ec50eca1a6c3d381548a5b0dbc33b43958a1a142c4d041559d8a1d94367869b0ec239c43ad81810c0a12c47a18505041e148c73b8fc9092210ac0aa897912f625f41c983ab07ea0f4c208858d0f3d055627f81390b1205dc75d807117da2d0c58340bf912a0f1409c8f4309623ffc18a82350a622fe45ff88bb1172140428285231cee3f24215897f180e01c4058850b075605dc63290170a5a1aec3608631072a1d9c3578155017d14c630d8895078a04e47a184b11ffe14142918e771f9210ac2988969133e142c1d58c6782b204e47dc8c650e6d25a60ac861b0962403c0388c6718ca1aec35e90170ece0f0c1d58f27187d14c60ac8c350a023ee435e821f1d7619843298c1a878b0c541e28a9d0a0a3d0c5598abd0962148c2908e771f9210ac2488929158a01c41d583f50a62104c3a987411e3114c605e80c9018e29f4529836b03b10f167a18895062a181409e83c515323f7455843c5912a04f430284b1062a14142918e771f9210ac298896900e205f435e8e631fce0f1430d8a9a92d312c448f89270c36142c7fc4531890e056454d891f07263f9c0388530912b0c6c18a889508ae128c7a1896915162a144d98a890726186c0ac85051e862a242918e771f9210ac48e8a8d00e2142c1d587670e7e0f524b4cf43112a3ffc18a84ff203204ec282896919ae01c45d88d5f82b23adc2944cd7894605dc64686bd04b2398c80a8d5e92d33d0c73b89690946115c73b8cd712d61d6c7ed4cd79e8639dc7e4896512d225b430d81590a16335a80cc8950636141480c501b8bbe17b280ccf4313f627f41c984ff0946148c73b8fc9085624244ff80b107561d2e72b874d0e961d0c31983d2a02f357c12c8c8ca02b18cc2354e9d89463a74235501189fe3b660ac8ed8912b40443a986d5112a2efc18a8bb5063628040ac8f43178e14141c285231cee3f241b0842b12de2f643cc8afca027066477548998a0a39da44ac31b14022a3c80886cb0d5a1d2c44a8f43178d22560cd8899112a08d4730842b088e114c5ec896f17a20fd403880b10a0210240d98037025e02fa808c31b14020c545da87410a0a4042807c4b1201d40462588e77018625bc5e3900f80e23c627e7c15d1f9d403614c8716a00b2c045028fed1ce6391c7a34fa39f46071a800cd5905b2353a7ffc31b02953f3e1a58cb28def057437b8ebc9e6f0eac79b4fc59f8a0bc276ec3f50ed90fae2d3845107d5195e248852088db3b742368657182911b62368f05869a0d6458e4edd9dba3c1433f834d06b22c6a782cedd2002401427b8f0516063f3c4eb4f05869605745128bc50c0a3c1276ecfff1826285c5888bbb182e13dc0ab8edca00340046184fff9ffe3e3a805cb930cfe2e5a77fc00d1dfd2ba6574835b06a22c12574cae906a62e02804d007069a0d645754aef95de2fd460c8351170d2bbe8038b9506962bba803c35506920d5c58f465797ea306458783530cad3aae27b8eaaa00b304c6168b350dce28ea801cc0f0c0a2eda800c34b16713ffe1a98fea9fd312a47f44ffd98523fee33f8c2c9ff3115c1e2875b0eca398c3b3869b0f5e05f41e586349e0b3c146184ff793ae19fc4e94ff59442) (ReplayFast.packedGroup 6 0xb1438f8e6f1ada1c543e282fb051619ba40ec31b063a027451e8a3905e20f144898a310e9b127c27f843d0a361e047318eb708d51c3e74089f2878b078c1c240af815e3ea2101c31b013a3fa418a8203078a1c3c1b783630e9a2cc458c8b0b02b21c0a3a6c4ff1d8a1d9434d86cf1d761e9c582470f862a0c6c04e8203078a0e0c7f48fff0e9a0d8440e84ff1d8a1c3c3b2869b0d9e3aec3d38bf2903b2254607881d1851225609c8d5906863fea3a6c09d0e9a2cd433f8b308e9b0c5418d809d04060f141c18ec50eca1a6c38787a716191c3e76287650d361e9c44a43c592d20f141b08ff6878b1d343028ec5027e3fc43b28ff50e1e0f124b4c36f06c627444e489cb0f271814762813f06860b147e246a18b2601dc350879291770b042ae8ca70df9225676287650d9e04fc27f86050b623aec33f81531f1e2d0c588481d82b21c0c7df8c4e8e0704e427d87031d751e1e21e87868407080c1c2881b863a0c54179c7010de2139431486250c9a19e42e8865d0c2a167c2b685f305e609ec13b825b02321f4605287a9807602ea3bdc42f07e70fd420a42f384ee09ec15180a5046609c400c82d30679080e18a831b013a0fcc7ff877b1fe20c7476287650d9e1a6c387813f09fe181411a81770b623aec034815309123e3c74e8feb0ca6069c2c6833d03b60b0c17982030aae00bc12d8e331caa017c36f82330df614dc2a185850c2a36246b98e8b1b091dee607874f8cfe304a1f9c31b013a0c541c28fe907e605647dc86bb0d7a1d04388871b1cc61e0c762874f166a313c0f187b1134e10f4622474f8c3619fc7718b311852194c0d3833d05860bf41ab8e5317490fce1f9874d946e19fc51d43f39fd23b1473187811fee078c1f98a3f122a3e2c21e8a3287e73b143b2870f0eb61c6c302813f0cfe3b8c5108653034e0cf419f82c305e6080c13d826d037302ec32e8011051d02767ff831d06360c5404e838303ce07bc0dc83f30e9a1d3c28286850ef61ea44e889d71d8a1d6c38d8ee31e7a272a3d4c4b102b23ee435d86bd0e22398c7628b351f863cf458c477b93922c2c49981391d8a1d9434d81771dca01c4583474f8d0a06640dc81ef0e9e1dec2588157027205ec35d86bd0d3639e473187b91dd606fc7628c1312fe3f5c2828f3b1fb2031c5f88c071c9a180431a858d1f491dee50884a30c0a0b1c1a185051e7a28223a7c1b90e9e1ca40cc81ef0ef63dcc3698e631d8a268450f477b9476245427f8ec5027e1d9436781b3016228ca3a7c72902ba06642588fb902721bdc35e83591cc63b144d08c2c8e9b0fcc18a831b063a3ffc04e83830372079c342874d135a294c45c8605027a14a427e8a4e8e9b1d3454e89b50c0a04f445c852909fa2a6a3a6c7290e9e1d344d089b68e9f180430289bb15511d36258815d0e9a04f42d0852909fa2b0a3a6c5050e523cf455447299f9e1c968068f468c2f084c66a43f3862a0c6c18e8fff013a0e0c0dc81ef03ce0fcc54289b3148e22e448e8a8f08ae185c386c4b10c361c3454a83590e4a3e140e28a71018e1784546472589621b543a0817f00e23b94544470d8a1e17742ef8a8d14e23e1436a87410e7605fc1d483ab00d22a2425d8f688c2f0ff462c8a9487fb12c430d83591dca2a240388f190d7639e43888f471dd60bf454381970586194c19e43f3862a0c6c18e8fff013a0e0c0dc81ef03ce0ff450089f7138e242422b84a30c36185c1f946cb82ba3d1c7c281bf13f2279c06385250bce27fa30bc15d0c2e3d1c7c289f91f26279a30bc50f0daa1b5c39d86af0752185c4ff80c7075627ec25d8f6913fa01a40588431020d185e22385dd084213b433c43f382ba0664287861b09fe128c22b8a0706b23dcc36986d50db6398c3b587150e761f3417e83a90586185c4fc864b0cde1da42e283f3081a3e844ff461789463a9c66989fb1c9a18047c843fd862a0c6c18e8fff013a0e0c0dc81ef03ce181c1fe8bb515fa25bc30b86d50e82403c7728bc68d0b1414380461783323dcc7a38f85037e2f945df8b79018e14942f38bd88c0f05640ab8af287fb04ec27f8457062a0c6c18e8fff013a0e0c0dc84b103ce05ec29486bb0d7a180473c821f1cc611a430385051c9a1c0432f8af51606191c0cd850d0e5606cc1fe8af88c0f0c5418d831d1ffe02741c181b903de06640df81b30c0e25947b985050e0225d2303c0f301ea323c31982591ae106e60f781e7037228145f18a931f7a2c044b984ff02761af40cc821f036602c45ea41b983de079c17885050e0206e45678aa113862b5c52b88b9094a18741ac817b0b4235ec224c7290d7506e6224844f0cc2194c30384ff19721af410f8ebb17ea06e46194607982231445998c2b06b2057a2d8c4ff0a51113e0ac8fcc889328e450a89d5122613fc0cc8a411ee61b4c10f81b3016228c2178c2f1159e04f44e142f1827204fc51c40bf82da3c0204ec31506360c7405f809d05e22b3c5498aa108ae12940ac844f0c021414726852301862ab455b88bb058a2b5c286861d069a0bf438b80090d661dec1d5807115921124496444f889e1644496444f82b22b3c549813d094a113c55b807102fa1af47318fe71581113e5678a93027a1c92178c31506360c7405f809d05e2113c2c88f43094a04ec27f846b0eca1a6c3d48bfd1e7e260a2c8c4531cc1)) (q (ReplayFast.packedGroup 6 0x4d418e831502b62ee45f1815915262f5425584f7027632e435e8e6308d20e443d58787179605044b9415b826a056c547815b026a19fc5f2815f15fa19743008315176a186c25584fb04062efc7a386d51cf21dac3bf870f0c69057e32e8315026a056c5da861b112e226c2558a8f0cfe2f94101837f0c9a0dbc2968bbf16f219e431283490dd6167c2b685f305e210ac3c187b082b73adc0ad40d987760364211415b85e6057c30d815b027604d433f8397152a12ac09a864d0de219e4414882b0c4a177454586eb0cba2a347e3856d085e0bc41f5c7831f150e5e09a8a950c9a19e42ef820314e20d2454342f382b604ec179867f026a2a52179c38302be056430d815b027613dc22b84ab0a1204d41b78cad072e163431a87ad0f5e1edc73c87671cc60b3c17984671f160f042d38af6872f12ac1f5877f1cf2291c179cf47150d0bc60ac87410e2a05fc18080691e19057e0ad813b026a0c54542415b89ee12ac3f9413585e2057c1cb81350c0a04f427b852905e2057c18d809d1fd20e5c09a8605027a13dc2a441358fea04d40af82f102b60c7418d83150cfe0bcc4e247f5870a04d61cb831b013a0bc47f4815f02b60c543fa813506c6225209ac4f71fd214245448b3706da04d259bcfef0cfe3fdc3948a2495130dbc44ac67f13891fd627b8605027a1fce294854988d6122444a43eb9f323e2a1e1c5490c29050604483ea826b181422b89b7135a1fcc3fa89b513623f3c236815d0c361c4c38b8711019a033c0658e630d661eb423584671eea050409a83c30ae63df21cbc2f102be056c18a839707062a7459b8aa9195a2a2259bc72914a60dbc5444b239646400416f82db1b1d2c8e6ab8daf05ca36321cbc2f102be056c1cb8a898cfe2b421cbc15b062a0c6c04e815f05e22a744df8159107220ec7f4864d0de219e431282031d021bac5548a7d0b3e0d242f98cb308561c5c167870109ea146a178c15b063a2b3c0af815b063a0c6c178839682d3068c0b481d4872f0c7418d89c3062a2a840ac84f7093e05ec35e87411512398c3c1892d08d2146c560839108560e4c1cb8ab695132b043c3c4f7093e1e1a0afc15b013a0c740af8ad28bff114409145b185a217fc2fd865e88db0d2c0ae8fcf03421c5c14c81c688930d840eb432782d22d0a0afc15b013a0c6c4e0815b013a0c6c18a815f159a181409e8653153e056429484f50cc1057e566813d1fd2057c193817b0d761c4454f8ad51f862aaa193c159153d057e302813d153e056429484f50e01056e04e831b062a057c0cc815b1fd20c9c54485b108da0574224813902f61bdc35e83591cc63b14627444982ba28fc51b84ff027e1122544c46d02ba1ca45108edf185116c61b1832702b6057c04e831b062a1c042728fe9033211b42d88a371d8a1d6c73c87631caa27c22d8c15d033204e40bd86f70d7a0d547318ec51caa2e92236ca13181e400c0ab81390b610c9e18d809d02b63fa40af8199062a11b433f83271422285c30282c706862824101c36304050c9e0ad867f08da057c0cc831b02ba1ca4193834703821b4c7318ec514760d8c50f43278636056c236867f1d6e186c27d809d1fd20c9c51d8ec5027e22567318e9d0f021c3e2c68f990a350c9e0af815b0e5211b40cc831b1d02080c50f89eb1d8a0c9c3b1446d82be13ec18d809d02b63fa40cc81bd02ae04e4381817b0cfe1aec35e87411cf2087c7318783038206cc76287b1015610ac3878763068e027418e831b062a22542368e811721225644a8ba912d3099c13c48958ca60c5437886790e0218942728ea7067e080416985b7004a335440dcfc70be51c3e0af815703320c6c04e815b1fd204e40bd86bb1cf207041a386bd1cc63b1418a8bf11826080e40d8cac82b7057c0cc831d06360c54178815b09f6080c50a8c1102ae12ac0bd86bd0e82087c7318783036611a43d884011805080e18d831d02be056c178819904061c3c25586f7103b0d1c1c2470f84060c6c18e815f037a3fb40ad84fb05e2066451c849f0892290438787c314611c3e18e831b1e8e32b4511420386360c740af81bd1fda056c27d82f103320e0c1018a39093e11245208a310f861d8c38747c3893e13ec3698e79043e398c3bf81b308d2100428d4449833218741ac8f730da61b5410f8e630e2a11ac76882fc840702740af81bd063607c418e8fed02b613ec1788199095605ec35d86bd0e8239e410f8783037e06cc3d880bd015610ac08f825304f5056e18d831d02be027418a8c15147a31340ad834706b20d546298e811755057e40e831b063a080c178809d062a057c59b8b33089e13ec2558cb90d7a1d04731878308d21ec41c8842b16521eac3a68b2312760e5e04487c282bf207418e809d04060c6c17883970892078c44a815909563ee43a087830f621c0c18a8fff02be0c744b48c2b131e1d34611496988560c740d38653067a19742f985fb0b3e185244ac159189a3adc2d84449862a0c747ff809d04060c6c178881d02be0e121cbc315063a3ffc04e820306360bc440e815f182a30441c281e313061d34601415f868e0e0c1b7836102be0e5c5fa415f82b2057c6288c5318661294381415f82b218740af8c2b0b6232e42248d58903b0c6c18e820305e23ffc18a8a1513aa20741a3836b06de0d844f98a4114461874771864b0686) (ReplayFast.packedGroup 6 0x1a45e48525059a12d41d98ef50c5a15ec1f743a1952225c45ed83a1003a028c0a383c91c3a36040d78d1087432f6c548897101d2006402d814707420f2470e81af017634421e5c70f08290f262188bd2874336046b7810319250bc62e28517176e186c25888a3113e116c06f80e1083e009c06587c70a0e13cc323864d0cde2fa2131cbb702b212c422d817b201e04b45e4812b096a3bd42fe82d0819705643a0871502f60bf409682c30255028632984f280af014c13e8315176e0d541ab834915fe2fa45e081a70cb20cf419f85250a5a126431281db05a6029c00c85dd01d1014e18a8bb71146227c3f980a100a60d5457f81e306fd014e05080530fe60c6c5018315176e056418e8be70c3612c445088a3113e08d4065837f1b4a31c46398aff04c60c046cc87170496094412782990d6636446dd8c9b038a015c0178557041a15cc1e580cf0d261b92131c28b051236f469181c5083a1b5c5ed875507e1032e0ac81e30232044c5488aff03321bdc75e83270daa1c5418082890fe90286029831b14060c5418e8be7013a032c050813717d1086e6d1827f0665034632380cd8a0e1982050caff0a1e0d1c13e8bb702b2186c25886670702028426c84d11d7a1b542838e4d0ed61d0439d860102fe18d422883cb1791028633380a10f960a647b98a9081970d1c029842b062a2edc18e8be70c360dbc1b08be91782192c5e9845108962f243c38bda81432fa430d83a10cdd014e3f9831b14060c545db8159063a2f9c30d84b1013a0334029834701422bfc1b7836117d22f0432580cb01ba2f6c2e3866f0f8e1d040bd812d01aa073c0e880d106c2228c44f80270a0e16c409540cb97d2186c258812104a6096417887c70cde17141cb40a180a60d1c06680cb063a2f9c18a8bb70c360c6c50184b1013a0284090825304b20bc436a9013152102861a3827d176e056430d84b11142227405e81c50daa1b5c36d87410e2a1f340bd817f06020bf4016806904360a2c13f8125024602ac1e4832306c62fa433784d909aa1924050870904c50f260de8381026f141c380412f8a0e3cf2029c0cd0fe60c545db88a3113e0dfc57f835501960c6c5018315176e056418e8be70c3612c4029817b0d7639e438881c505120c02029c31b14060c545db831d17ce12c430d80cb019a02745488c7318e236e4078827d02b2228c44f8235033204bc09b8ebd0daa1d0438a873b02fe0c0417e83a900a60f24034828b04fe2f2403b8121024636f46d084b507de1a7405184610b6e166c36283230bea098a066c0cb0636280c18a8bb702b20c745f3861b096202741c181e315222bfc287835503321bdc75e86d50e821c540bf8301051203340d783d1021e318c6a4873b07923e7c5e440cd80d231fc0668e1c87a301a46308d11019b1cec1d483c91792169c25a83ee81970c6c501831d17ce12c418a8bb7019603340f18a9115fe0d540cc86f707060c9e68081af1c0d033609180cd1b51032e3f98315176e228c44f80cb068e0d541a48aff1782078c1938b4319b6035a065c7f30636280c18a8bb7063a2f9c30d84b1013a08d4065838318de31b46d480cd0242325c05183d1179212d440083a9100b169c1f74801817a0564451889f0e761cf436a869b0d4e07140bd82fd15fe04b416180d503a2073c095802687a30efc1e683d11b4e1f4c6d540cd98da31bc0ac861b096201a412c80891e3236ac5e486bb078e1d9a065c0f102b2228444e8c791c2a369463d81e3022a043c5488aff196e34dc0cc80cd01961bdc75e8137025e1b54343873b0d3a0f2403b47f599c206bc69e47f38172084413d47af85123672041c36b01b614c40eb8083092213943d5c043008e11ca3c3c5c707560fd4787866e87e30fc4387c3f517a50fc62158413075611445e4437f82d20dfa1d7cee70cc10eb605f81d28743171c2258bda872f048412c85f086ff3bc406b42038a0e11ca06bc16903b2075c0b683f0810705a429880db02da075c08e81a50106009a069c0d301ae009a0adc31d02b62f2c21c8bd482b70c742d3813517ba10bc5ea4135888617742f84133841a164c3ba86e4813b0c6c09a815b13660c74502831513ee186c04e8a0314023fa411a83a11212080c30184f7100e200c40288010c9a0dbc296837f0cf218944f385c50bba1bac32e89ff0aa6180421b80c91f161dfc3c087830302398c3b58415082e119c235863507ee0eac1d683af006e04cc7c6859284070c6c09a809d02b6280c1d08a01063a28147f4831513ee271c101839713f1080e18d813502b6027418e8a050406280a1d0c31b026a056c04e8a03063a28141d089f90407080c301c67f140d0fae0f1860287430c6c09a815b013a0c745028fe9062a27dc5008a0306461c3c4e389fd07420fac3a589fb08720f4c4ff844b0be51d2e22885f287d7078c055827b0bda09e41f5825302390fae06d80d108c10f4e1c983ab09ee1d2a1d0c31b026a056c18e8a05013a280c500831513ee3fa438789c713fa16342cf85a713f60e8421c83930f0e112c4ff83ab07a61d0c1f5478783c636fa387c67f1e8e281c73c877f1f1627f4215842f087227fc4fd85dd0a93169c2f8439792123d1c73c877f1f1610f44fe415b826a02740ad8a91013a04d40ad8be1027613fc18a8d5f176d0bce0d381d682bf124424b83ec82b7)))) (q (q (ReplayFast.packedGroup 6 0x140428580e0815b1efc2868619015a24c452389c71dca111c0ac84b115ee2be457d817b01621404070c3ab0d761af43b3821f09a606ca056c0ad121226cc0cc8f7313fa037e36980b10a023d0206bc42b13ee2bcc4b284b10c0e334c223817b17622ecc3a083ab018e3c82056c35902ba12c437b819907fa247202bc4b102f5014e785809c80170274283800b1e7a2f02005c053070a027402b805300162dec18d8315176e0c745f38e8117d22a441a6864b0a1a141c0788a030c36228c44f819b03e202b435d85b30cde17142f680d18cc216642cf8ee6815b0564258817b02fe403c0968bc9096a39442398bdb07222f4c1e480b10a020fd472b874703021cac2418c7901f2104a041c1a703e1016627184e5067d015e04e889f1146002c5bd805312e2016457f8315176e015c35d8e790a0e2a447b9870117d101660f1805880af0c6c5018315176e056418e8be7096205fc034817b025a25c4029800b16f6186c451889f013a015c0308be90a1a020c2ea85db0bc22f6c068808517820d34325866f0f8e1f2c39d829918e23d1c05640d187520eac5e484b508a22012042c5071d6a3932041c09d113e228c0058b7b00a60c6c5018315176e056418e8be7096205ec096806117d2186c28380851522123424780d11782393430980830b3208942c540d1869a192c6de866f03c61f2c57f82991ee5021604e831b14060c545db8159063a2f9c258817b025a141c0428472815b078c57f4085813a002c5bd831b14060c545db8159063a2f9c258817b025a05fc03487190ad6020c2cc822504b617c42288e868107227c45183ae80c3177c03040578636280c18a8bb702b20c745f384b102f604b402988a3113e02742e2805717d2018633d8679091e18a427184730e3215ac32a405981060dfa02bca91063a2f9c336831b14060c545db8159096205fc0bd80530016186c11a80570b8a25c45bd81e315fe3dcc36a87150602085c0288577056a088c08782811d1a0c9a02bc38500a7002c5bd831b14060c545db8159063a2f9c30d84b1013a118c11a834707060dac1b6835f15fe2fa45e0864b1e8e068436a86db0dee1d0438a87cd02fe0c0417e866f005a01442bb81250b8a088c37482810dbe1adc37c814300a60afc6d1832b035e367c1038cf104e6362a029c0711792169c2f6400b8636280c18a8bb702b20c745f3861b0962027402989710016015c5e484b500b2169c04286bb02fe01a40308fbb17b502161a38e790e2216cc7c2830115fe0a2c042406181920d1c1e48bd307ea01843e5871706020a2c1e587590db63e1457f808586de2fa4068866e80c3032414c87571f0a105457f85c706de2fa202cc09d00ae2f2425a80530636280c18a8bb702b20c745f3861b096201643d686ab0d7605ec0bf812d00d22f4c030858d0c6a1804283871880c325c47dd8bdb01923b0c54840598016015c5e4834700a625c418d8a03062a2edc0ac831d17ce186c04e8e790b663e1457f836f17d203442d38fb680af002c1c1834700a625c418d8a03062a2edc0ac831d17ce186c258809d00e23c6435d86c11cf21c442d986af1f0a0c0457f836f17d20344286866f05160a746368c9702161d9c12c83c71b55002e02989710636280c18a8bb702b20c745f3861b0962015c0308c7118e6002c5e480711e32326c35d824f04b21d9c6d28d991b760eac1458289078e2f6c6de8d23083a36e2005c06100ae014c4b8831b14060c545db831d17ce186c25888a3113e0274005805901ae348c0428c9b01f2369202cc061013a0c6c5018315176e0c745f384b10c36014c02b800b02d2228c44f80591936093c042807f1b4a3664013827f014e368202cc3bf00ae01846398c7100a625c418d8a03062a2edc0ac831d17ce186c258823500da01641808d990e2e092c12886b31b2236ec2b9855702650166029806100ae085c0348a9112e22f4c0588cf7014602ec6d2804502060a2c12d8db90bd636f2005c3bf18e631c44b8827d02b2228444e846315fe03147c28d230daa03ac3a087150e76102c0bd817f06020bf402c812500da08741d886930d6a002c0a18097015a039467b800d01750186029831b03e2015c029897104fa0c545db831b14060c745f3809d08b6145c5488061001a037c5e484b5073e021410885a704b6057c003823281bf056430d8071201e1aec36087110d5e0c0406f8cb7007a00ec1938d6e81bf0a245e980b10876041a030ca9112e2280c5db815917ce186c06f842b00c2110c5e48071201e1aec36087110d5e0c045e980b1021a0a24083406188562a444b8827d0c36280c5ed80c901c20694074805f00c2016c0e48bc9096a169c1f68bd301760e4428080b119fa395c680828b0e8e06041e541c98a16056430d84b1075601c48078c550e6d069605180a704f103864b880c91522280c0ac88a3113e38fc69b8d3d028e34640d78ce101c2076c0b68027014a34c4142827f07960c04353875881c3069405d40df92e2228c44f80df01c22f6c06483c91a91038671f80e103b61e5427783bb0845038624b816d08460fec01340df92e209f45018bb702b22f9c30d84b11146227c0e581c90742037c07082f1004e098c095812d02f61aec38883010a922f240468071196e0a2c6684263976e05645f3861b0962116c16182fd0e2e00240bf900f04c6) (q (ReplayFast.packedGroup 6 0x1dd437643fd928e10bc4a242fb8b0a0c0a17cc2fb09120be21fdc02f1c650f7e1ef8e8687e301542ba828905763a3c11143d186d60f421f3c3ab0866104a1e9c8e511c6009a1e8c1e30a690f2e25b85070c221c1a1e4c5d9077210821e3c4311ef10f162358e5f1d710eee23e84870a361b440e043b18c36163c31a43a984e2029413d424f8dea19343788625074a093c330865d0a0e14f430a43a583fe07ec13b43a18ad619721cfc43907a5073e0e78245047e092464f41cf839e091c11d8ca8849f193408786790de2189409b83a1049e19720e7c1cf1941093e326809d070a1bc424a848f0cf21bd474a856b0d0a093c190818f073d0cde19b80ba87433f1c375439f87da177422a85f2872f141c04e4389847608fc6e3437f893e3d3a193cfdf0cb90c06358878a83ab077c0ea42ff854608b2178c49f1f690b1e1a182c6859b07b4107426382761d32127c38503d2089604e8320843b002c190421b97860d2c58042079eb606fa0e8c21f1e99073e1208dc083972a4c55682c5154106ee5508bf5089e067a0d8c159033f12ac381419d803a053a0b4c4fb02723bba0afc4a31d6101b63028e9c80a706c426681ba805b0f9c12c83e880170274029800b063a0c6c0368a05005a271c403880302d2057c087860282d30dbc301406d805a014c005809d063a01b4580867f026e2c0a065c5070c26196a036c0530016027418e831b019601b40128015071622ac33f88af06de1bc4283848f0217051c23940cb80a6002c18e88a70cfe0334456406d862a0c7404e8053001605a40ac84ab063601b406583c512e6042c54984fb0f6201943c087831ce61d243a0817b025a2f5405884b517aa141c1ce871908e618341c88e5717ba19843288ee70b3617642f640cb80da0c74029800b06de2fac1b08bc30c960c5404e81690c3a0dac5be83470956032c4b9810b0a0e198432e86510c9e184c26385990bda17142ec866f17ba1f243e580c90eaa0b3c0bfc41501ab132428d40cb863a01b41b08bc306de2fac3258315013a014c00581690c3a0dac5be8383068e2a4c065866f0b8a171c5ee80dd08960e5a065c4fb068e056425587c70f961d04167817f0a3601a42158123024202e405b81d1039e0354065802680db0c5418e809d00a6002c0b481590956186c33f806d068e0e0c1b5836106de2dfc5e285070cc2197432386510c9e180430985510b3217cc2f6842b0b8a17645ef8a9509f6066c3d880650efe1e043c187110e3606043a4876b0e820c0431a817b043606bc0ce897508a22f5c5e683cf1cad0676064819e80db02742838661013a014c005819d02be19fc773859900a6002c2f985ed085617142ec85db17be2dfc1c281e312ea2a5403680c90efe06040cfc3f317ad06760ce819f0bda19e42cc8654833f17442eb8cd50caa14b20cec15f013905a65dc888b111219fc5dd836f021e057e309865c82b7133c39d4143808e04ce05180ba821b17cc20e85ec80c301240268472805b0334016805300160184044c67f17ad01b627d87b10ac610ac7cf8bcc805b014c00580610636180c029800b09f2027403084a9005a146c33f843d085e10e44ba8bdf179a12d42d380891f7500b6029800b013a141c086815d00c2186c254850908c61dfc3c18e790e221d047a3806d00ae05fc01683591e7a2f12016c02d1dd607142698199033e0674027873b02860e243de40cd8c9a033404e410f8c9a1bc433c85d119a9043618a806100a6002c04e867f026e2eea056c36d1d0101b60fa81f905fd0186030838300da014c005831d063628142558315037a113c05683471dd61b543a0817f00d2027473c877f021e10ac090815b0a0e043479e8380821b0ac42f74061863a0c6c50280ad00c23bac73c86db0efe1f34549831d010a2f0c18a8bb906362814029800b0f6210ac0ad8beb0c3a192c33785c50bdd0216097809c80c30c7404e805300160c6c5028315177202b4042812d114e22ac1ac835517d601845be40858956229c45586e70dee2f0c1a3835906aa2fac5be85250bc6179404240ad863a0664549406d80a6002c18e831b140a12ac18a81bd089e22944548bb9013a118c4b9810b015a04cc08684cd033e067428d80650f0601b403587410d1e05ec35c8142826739e43bf810f9d4213e45ea410d9e8e3e1471b8ebd037e2f0c5be8beb068e031c086410b887a2f52056c1bd00a60c6c0f88199001613ec18e8a0509560c545dc851b0efe39e440e8ebc80a7027418e831b062a140c25980530706079c0f787bf085602b45028bb915262c0422789730332043c220810b17aa2f741c880c708e606fc09680de821f25cc5808a05179639cc257817f200a1aec5e18e7903023e1471b879916fa2fac086c10d17b9042e0cc842b08822f545ee80b10a020fd420480c71e221d1a056c09d0a0612cc056812d08e61c642b58cd31d0e0e94070c04704f5035e36b87550daa143c06b40ad813a014c0f781e707060c6c18a80ac81af031c1d5873b099e104a056c7bf0a06035c05680e10216281c48489b3033227f406f86ca82170574258817b0d7639e47a3810b09a6066454a891d150e1c34292410b9e8e05743b181bf0216031c4ba89671f262542086c5e70a49042e2238bdf177a3e4c5bb40e18c3624c452389c719a6111c0ac84b115ee2be457d817b0162) (ReplayFast.packedGroup 6 0x2ce2038099813202ca003c0070779353e2ea85ec841704e41054cb7830239e465b4d498a1613e47b14ccf887a3d6c39344d78c3631ba268c483081a1da220cc4d3038d03b626c84d101da071a0e2c1c50386121c24484d709b21064667866e8cb3196433a42c783360b1a66cc13b08f532be09d820a88fb060473c8cd8882f1b5c657875508fa105a1d8c4ad076134de1b68ebe92c3127c7f14467893e119a2ddc4a112c101f6261807c815316ec05443c589fe0f1206bc43501ad1e1e21687868b4312942d04a8d8c3e2a323cac3530342031c21b879507760352698c5c50cdd107e21b8d23083d319e215837e882b031c63384149a4710dc68844cd819e13325b2c13d06fd25264a4807116c9346600d8021071a03942114d11830239e406381c50386121c71c4cfd82ae07124b6c42f12d916762ce85970aa1338622e8f9699b714f42a6861488cf13dc23344d5830239e426c84d51e9533660638f45090e105a654c1a11951035636b8e790eaa1dfc06a8412899b19d433b85c5068e32bc0e184cd09ae146c7a9841499af10dc27c851b0efe39e40c08cba99a306041f3467b89f23d52315c62b06d219ea65dc3f5196f031c7a54cb38b1a235a657c6d71cf21d543bf817e995303147c04ca7823217ca650c13d1d55327e1aa81991d79326e72181c6992704ec2354c79815631e2647c0130046051a23cc71908f212d47434c7f8eee1bb23d0c4731d8e1c623bcc7790f4131ee165855098f3047409180bd0856104a639c199027211ea2b9c23d0ae5080610081ff06711e16738878487ab0eac21683d498df05741aa8e6a98db05741aa876304323b3a633c7590db606fa1f9c42f019e0fca632c1571c8e06fa631c45107d131860d0879498b32acc2168ac487df0e4c1f787608a3f1eac05d44958a3e177422384e109c6108424a86748ec310b47ae467d818e0fd47b581b687df1d841f7444587260fbe25184fd08cd0dce31583730cf90ece1d9844507dd10962f084470849315e22387be98ab10c472b4c1f9c46101c6834c0788760fd47b7418d871a06325fec4b30f56199228fc5dd088e3f2428f851297db143c1fa80c708622ba40df84830ed21b4a37bc1570dee3af43cec2db0f391d863aa87608f670fd40c0872b09061eca5efc045084d2f662a2854d0c5a20725ebc05b01c917fe04385fe97a7278403989108adf01342b7476f87ea0eac39d876e912f012410a422d845608b403180068ccb12cc3328ec70d1d05f6258815702f902a60548270876f0edc44b427583f607fc13a47d387ba1f4a03fc3b700fe0fb233cc67906a60d644bb4bcd86d2315a5e3c56b008e0e9a188c1571eed0c3e188830f09352ef61ad8b84976718ac33d4bb184da0cfa213c56d04290d3e1a7835306b62e4a1a7cc31069e2eb209ac5dd02690fe636a874111c107ce2f08426826b07cc09a84ed07f2167478f452586c614925a1ce95134d14e621e842f133d0f0e29c83c2966f33646594af3801a003c0724ae987ea031c0df8f2b08252b6e27e8ef886fb0df4754481d871a117424d47f3816e02e401341458972051478345418a7215042d4406782ca019a2b3c087103a1fca1f7c3ef07d2159c1d34a8d8c9a177c33a4a8b88ae13f43b4484f907220ec013482d905e20b4013484d909a213c013407d82ca01f40ca4a8986ea0bca543c3751c79195e0eb81d909ca195a1bdc16f06f607624b0c4fd1fb50fc611f83f0928f140477048e382b23ee2470c4b11d91235e2588f74845307f4114437f89ee0dfa456cfe91fc11c9e0ae8f8488b32ba43339008836b13ec0da412788b2049a17fc58505fd07560b181d48a63078c29841f38a2a1c9a01cc1f3007114ee019853a91531d6c73c8eea914f127c27b8f50913b058c44e468f89661a3a166c4bf059905560f38154914b141478b439d896a0e72450cf7f0649227e0f68f0a913b077c5a1489788b63a8a208c43307561042444c1a703a520a61fa83e6903b151429e86f10b51201625985030e0d200627886608feb19fc41046f188a21c3234cc1cf0de21a646e28243195d1fce1c5838d09860fb23dec3a904ed1ae627f86b88f33145422e838d02cf18ac0b3479586a63d7a3a3c38b11560f2c44d473788561bac387c70f085e10e446b470f91c210cc46a470d87160e3404384c307d11c262258703871e0e347c446f1839e32ec6e482391bc11bae1c5838d1f5d1316262845d071a188c0b3c16709351b9e1b7824e8da31ec472c8eba8d97055c0cf46c5827a04e441d42f185e2070235cc13f03323eaa35bc38b07951ad61628dae8d670d7c1c246a79ad6358411b8d668d3b23ac46f839311f51a4e2c685ec8d1f140c23945b58af216d42a845d58bb617542a8467993220d2c4c24341840207fc1a042c983ea0b22183c3070cab15fc116464983423baa1cfc4ad073d18a654e8aa9069a2b4201ac0350c69181e33f8aa28c072afc560867f158517f649685f5925e19fc49542298a8a08a401345e78afe08c20fbc5af03ed17963a18ed48bc71614116405f80be08aa2d8c57f045d167e2bc822e8b3719fc535458b9c8619ba197c4e709ba1982196c32d065d15ce02884ee8a93015414e84ee8a6b0d341a98ada89df15dc11144cf8cfe2582247c0a708c111060cc84fb0365107e3bf841d893e3e2a204c2230b26))) (q (q (ReplayFast.packedGroup 6 0x2a1a033c43100cd14ce0ab80ec87ab0f540348532878f04ec27f84ad0e8a3b5431983c681af031c06b448389a61cea20ac501033214341fa843115d23ddc20a84830da619a43b444458ece1d6c2224caf818e10d41d581571e6a0582656ce4502c11a560588cdc8d2312bc0388690800f1a540034c95804a00540a38664992704fc1bf41c1833206d410481c088830664058861d1ee605741ac86d30daa087c38a8441128e0b6c17e452b8c3a192c771852b0cdd31e60ac877c807b00f47984c6b86a6082a631c4f9199d315627d81991eb61d8a5e9c01b004a05cc40e4bb1837e1dfc240851a9687377469a82931bf12a260cc84a519b1289e7238f3a8bef0d6430e81590c960b142fb49a78956238a4d2c4ab0ebb056476447278eba14c21d0c3cb0c22141c1d08f1c89e331bc8068726812b0dbc69b809509e23cca198c33105f11c960ae872505f90a6614c8f4683af07640eb849909e214b20d6c021004a06b467049a386863ac24cfcee303360d0c39086cd0b9501b609f806c932f10f477e46978d2e18d24c9c06f1ddd01b627f806c931705847228f3a92ff054c298471d89f61c7239ac06f0e670684632472f89fe32ba37bc5010cf917de0d085f688f7066423d45678a16159a23fc47f1d251a3627b8f288d0f1d7c6d8460989f2146a2fbc6f71d25102604e83831e15015611d857500aa10222afc5fb0e650dee06d837a817f02fc24d453387560fd463c8e5681af057430e835901ad049e1c3855f07321cbc39a868d0c1214cc2fb81270d0d11a609d846892df07bc736475d82a6067a355c4ff19250f1e3ae8c92878b04ec25283c480cf02c403386ab078d257601d808d1293005c05d493789fe04ec0d9492980d212d41f4491183ce083a444c501016231523f9c50709e51ebe0b181dd11111d661df8393087633e47b08dbe8ea303141ad81c2835306a4147473d89be126a289c5050a2519f60cc80b1086219f2396cca9087a3d6a367c13d08f5198e06d8a888bff0d442e3864b0cdd0ef62b6889686f30de437a41c78872107206bc0d7038d0e9e67880f3192d059e28a816683571d8425384f9074d061e2528199027e11ea013c02703562ec2043c3ab086a031c7d1407b80f6021c0c383bc8b9713fc76942e983ba32520c8c1e105d106160c88185093515ae14585ca8893079c2244567875612c439e869b02c114e61d98539134e14fe1b1824e8a73148c4d283b30cfe26844d145278a0a1982291c96f0a460c7c4884523863225fc0ac83b3068a269c30e850f134612ac32989971252238c35d87411cf21c443c18f730f6224dc21c853906c2069c4c9833d1ca20b0c4ae835705f9143e4d083b2892f111c2f7441986d60e121f2c383049d0ed60f3832487670ecc18c83b3134a0f944d185051d2a269c66983b5126e262c1a982cd12de0274180809308260d9466083431251104e28286610cba19443278fdf0f790f9633f8b42876b0ecc4c583b50832268a1dac96f12520d0c0cd836702aa079c32b89a70d9202f4286864b01a6030c29189110296264c2158fc90272265c4cf850107ea0eac209875118d61da21d9c3b3076a24dc1f289a508320b344d144198dce19fc4d343e5863e0eca1dac97f13160ecc4b78729063e26921d9c97f12de262c4888159076624dc494819f1f821ca44d189a7114226921d9c97f122225bc4c5892902b2067c7e089a302aa269a1bac1a706e90e9e7a9851a81db143c1d580cf01da1e1a1cec50f0ea61d6439d86db08310dd61ba8e548083140c0208664861339ec3964303854215fc18143018602252403a806f13250c065e98a2685d70ffc1e6839885d312fc29342e589220c2417242e78afe15a4118800d04290b96002823100c6126a14ec29d1b5a1ebc693429d85ca0a4414e8d9485cb347c1458d1a811f005c007808e85c719fc54842e19b122d4216cc2e305ca0b8417382d91af10b8e17582e91bb20b8c6e542e985b60ba46e642eb9ac2358c16e8d6485c30b946ba82e11afd0b9617582e505be386a134c9d70cfe27520d1c017001e022a095c1a3025508a60c983e50125063600b8269045d05962ee8cd51f0505862578cbe828b13e421e8ea081bb037422586ce81a707b471a4067830239e40cc8cba80970ed41f640498ad63ce200cc019003a03a2011c067013a008c0f48567009205840b287f30bfd01260f480870986065402580b9009209ea025c74b1f8e07a404384c3032a019c02580d3076a165c1f640d3842a09dc0f4808709860654033814f003a0ecc2288ecb0bde0e142db82b10bd232b4138402380ce07a404384c30a7e004c01183a701a6053c0ca40d3810e130c24b8c6280cf0e94033831b0acd01f6418882f0696208a033c1e9010e05142618d8f017202dc3f9818d00fa0c6c6cc839d0a0e0c0474f806704ee198c726865104e1019e04387f3017202dc0c680d300ce08a478d4d999d3608542b483ec9b23029c1384207833212a427d820683a312a427d81d10369363e0f485fe8603021c2618c6282130c040844d8d894612a45f04d8b8c32186c5dd4d8996a619fc5a74d858e3236062fd82d08d9f058c36181d30242068c040465b834205741a581c68197141c0658eb30cb5014e762813f0eca1b3c0294d73801e03a26b8c0db06e135be2ee8f589aab00fc6a8c5690429) (ReplayFast.packedGroup 6 0x23c400a85450a7a006c231860519b6053445b82c5013a219c11882151bd2373411b8e04829b00942a682d505f2118c66d8015004a14f404e8317042a053416c42f985f20c6445b439584ae355217cc2f9063e204a17cc6b711da0e544778837097a0bd444984a511c61aec4888e7910b20f5417c8186872b00942a682f505a6224c35b88ed002a0e54479834511920b1418f8813029a04f41f28d56872b1adc449848b102623b428c8737072a1dfc73c8837133e3dcc42c889d1191122e476849f0a3204f40ac817b0e821e0c39b839488df188c23744758d1e227c0a3446f8a2e05bc40e43d5868a3a544648f47116d0e8e215870d0e1d037e0cc80df1ee10e56476841d11dd0be64798359116d0bbe27484e709350bb62538ee8845b16b42ae85bd1cfe0fea084c1090a35085e27288008317194c0c541e58b9a14bc2e7419589f61b420c8cfcb0cc1062e7538660825301846a8412782ae1a42040c253084d01ae035812680b70374204812901ba02041b0836b167e062c02d89ea831702041b0836b0252255406e81e71e862e2c0398f0b17222e341b38b8102b2062c250846f0b75062e09d8a74825303740f3897d01ba10240f3808106d6016c1b3812909ca39b4190416981ea3202094c0dd03ce04a44bc81d2829f109c322412981ba10240f38f4301020dac02d80931e160d9c1b78129031605a400780a30746053a0b4c16901d1062e00c8eff1ae605220b4cf0b001a0e8c0498eff017604a40a7cc9d1902326464681af14ee29e41c98a7c825304a41808907094a05a202dc1e71e163d0c0b1819101a612fc22384e503a6006402d8195029e00346b9405b80b6023c074416992a6258c48d89070a72255c4ac839512b60564325861d0336115c27f876e8257066c2578393016204ec3c64129825227640388b40825301bc03989ec81bb0e0c1b0836b06de05a406e81e502d20d841b3836b06de04a45d68bab14fe0d1c5c2812b174a12e42838b7b1dc60b141a18fbf0e3e1204385876b0e2a0be410b822d0c021c6418d818b168908b61778f7504760c6c5a2412b8f262dea094c36106ce0dac1b7812b17122a0c5d78b7f0f260b141a18ba91b5e141c25c81291b0904ae176812b0cba3604334822c85db1b0c54041e582d20d841b3836b06de0f540f289f51712220454141e583ca0d1c095867f05da2a0409c8b7c87ab2e146678bac85db0564255861d0cfe3e745be41e58cfe27ca0b4c36b06de05a40f283d505da2a0a1eac1e506c20dac53a42ed863e07941b589b106d602040f2891b06d60d9c0f2831d14e60dac30e82ed134a296a176c36b068e1aec38886b514e10796176836706d60dbc1ea831f03ca323c0a582fd8d6e0bf20f2c4fb1ab211d41a181e516ea357c5bc43d585da0d9c1b5836f063e04b423a81e5027604e45bc41e583ca27a2176c08106c20dac4aa887510e60bf45c883d502760bb21eac87510e60bf45c8874d17190bb618f89ea83cb27d44f3899f13dd05a61b58169063e27c20b4c36106d62e4c1b38b8516f60dbc65d8bac810305a41b5836f010207945d6408182d20d841b581e5172602041b38cbf17090b7621683ab08ae13f41c986a50ece122c3a4873f0eaa0f52040c16901020dac0f289f082d305a4040836106d60dbc1a382dd13d627d44f382c50eda3b8c1a1871f0cfe1c2c38a89f313ce1ff43ff82fd063a052c4f789d905f204fc1768d6c8edb02041b589b105bb05a404081e306c20dac1b7834710fa1db4440861d063a0b74436886f05fa2de41d0ceb720210bf625b83a085bb056425588e3033e1aec35e87111cc60bf416182dd0796184474d8d9285bb04e40a58b911ab20b74355488182b22e5c0cf8b7e90fb05a41b0836b06de0d1c5388a8314ea187433f864b0d6a2a0438a87c70cde171432e863f0bd91db60ac85190eda067c06e476d96fe08b633f8b7c82d3078c1b3836b06de2e2433f8b8706c22e040408b75063a2cf44f48a730686066c27d81691b461b44034823d0856048402f8d9681bb402c5ca4081863e0d841b5836f01022e5c5ca867f059a2e4a040c36706d60dbc0408b89170e0b3433f8b84810308b41b5887d16fa0dac5408081110213dc1b7836b175e192c286888308ae078c0cd8ee30e4203743b68ba307ea2e72440c36f06d602040f18cd9150121f61b5887d11020b345bd488190fa0dac1b7867f16fd21f6040836b06de1e4c54180810f260dac361c67f059a29fa116c36b06de221418f888081030d9c1b5836f10fa0c7c116808111022212116cb89025719fc5c3408186de0c7c1b5836110fa02045cb867f172902065d0831b06d60d9c1b7836103c621f418f8b9b08b6145c25c822d02c62f643618507174e2dfc5a382c50686062c0ca871901023604095418b831604a465e8e01047a37925d3cba1033621f427d851702c60dbc1b3831f06d6078c5cd84b917b21424325867f16fa03747718fbf17462e74391848507ea136a5d0c36f063e0dac43e8a830cfe2a025cdcba90cfe2e9a43ec1e306c20d9c1b5836f059a2eb45c2887d10fe2e4c286864b14fe066c5bd8ee31f7e1c8424280dd17362fe45d04cd98f26267c5d783251759333e4f88cbf96f632ee7e08a7e950f328c11e8dc29103220433f81e510f91d162d285f28d6b056471d466986861ad2319c16303ba)) (q (ReplayFast.packedGroup 6 0x3ba1e9c3d3102119de33f885e8a5b032442342038716080a23ac38b002a0e3400d84bb005a113423a44f7896a042e1c58015004a141c08544e382c62f620b3c45d071a12e40b344d1917e1ca4451447581160fa215ec4b10e690a4e25f81eb041d098630c8786810f3db4444402d87160e3425d844d005901ae15e861f0a2a0a4c18f806b029a1bd47ac83470b8a098440c8e950de622fc42f8bd302b20684260808711b50af60a6806b063e0a4c15e82611032228c41f8fc106570c6445f4261829a0a4c21b831f07160f2c1958807102e13dc3fb819b027e0d0c130432b829a0a4c035850f086e0e2c1e5832b1d421e0410f84751056066c09d8eb9112111d621b8015004a008400d86d10d8a11d40ac8319105911d67848ea08657005401280210036213c368889a857b208447f8437057a2112188c1a106210af627d836885270c7c035814d0526143c15e88210fe223fc422832b06d31b44457432b8866188c46f42bd89a220ac18f832b06320af2195c015004a051c1b442bd89a20c7c40384d1057a04ec44d42bd80d60c7c23a8015004a0524191854d05ae0cac6ab81e30a96005418f802502920a4c31783230042006c3408d6b0ee61bfc15e827d04e203bc6b482831a2d0cae035831f08ea134400a80250292228c191854b004202b4138886f11160d240ac832b0382212c1b781e31ab50cae19583e51aa51346035831f064600542a6802505aa051c1b4831909c61b1426888bf107e0b141a18d7489c70094191854d05aa00540a383690632152c01085450036202440b87f7058a04fc546827104661ffc6b58d6904fe359a268c025063e00540a3836906321b1426880250646153416a80150042151429e801b105a0b1418e8231104a085435343698c3e14541c584b708e6138c33b852d06d22f4a268c06b0a1e1cdc36844758dce1f543f687d70fb21b2c3f0440d8efe1822149c4d10d22103423a82930d860054012802100361b6c385c31910991b6e00a80250042006c18c8871105a1c9c44546c386321f8a130c2610839134623a8691081a0a4c26887d71f821f82268c4d11046209c0f1841889a301ac0a6864b095618741a6850f02b2142c0cd87371d421dfc3c085b30cde13443b384570a3a078c02d8c708d23103423a829300d61fb442f887f06f620fc45f8fc11145103623a806b029a0c6436186910a1e18740ab83530342192c28585cf08ae129479d86d30daa1b6c3b4873b0f9a1034337469186a6068403586908d870d4c0d0806b117e1a462558eeb1cf2143c3bf87370a3511d6149831f0faa1ffc34887f908ea0c6440446918a620dec0a987f710123efc4034645863a08c223ac34d063e01ac40c81a102ba0e2c39b83cb05e2205a1bdc1e306f50a4e333831f029a152c2a2827d0bd211d414983190b8e09f4191854d004a151400d82d7101208cc34886451bcd1a4610c831d0ff519161628806861b34cc696827f1a710a4e33385450a9609f42f48323004209c40a685c706a201ac00d864501de1a441498d4b1a66351c69c832b04fe34ec1868d2c8527152c191802104fa09c40678823052637f41a1884a85270a4c1418e171bc60c34708832b1c051a462a5802104fa09c42a2801b04660e046a58df7052637fa322c5c706a2078c3488645090e12240ac85ff117e1f243aa8f4911691a461b38dbc8c8b0054012802100360c7432288bf1116067c416464586a218742ff87c70e2a1ad43be886488eb191423a87d88c8b01ac3f6831f0faa0d440d081570c8911d618f86670a8a152c13e85e9029a171c1a886910a2e1f5400a802502de0d9c23a87d70a72052409d8d828d2301ac3f6831f0faa05343f1861d0bfe1f2c16786910fad1a961a5834d10c51a567ad8f708a3b0e2c352450f8a1e20fc27f85ce8a1f13ec27b85cc897b06840cd882280d70c7c0354469818e1a52035c4bd00d61484234891110b911a60a6806b08d2143c1fa80150a4200940a485110646142c010845709fa0c940f381ef104602ec3ec819b027610c40588eb919da1b1c28e872b0c8e06b2287c4bd12221fe2234c06b097a244442b406b829a01ac192850507160f2c0d081bd0a220c8c0f781ad0c8e19341e983f70b9a143c280817887ef0fd40d0850b09fa2a2c0bc86d31e761fc21e9c3f50342142c40b87d510422a2c3698c6082f3055c5f6406b864a01ac0f787ea80d72294215850507160f2c0d081bd0a2218bc191814d0a1600540128021003620441e9815708ae12947bb81ad106a1b4c36a864709fe162409d821f1cc61d0475d876908d23cdc0bc83f7006201aa35bc50503591a961e5885c8d231cdc3d8464587160f2c29c873705e1182621786088c47114437545cf87160f2c47a45cd87160054012802100360f2c42745218716005401281470d1d122e0cc87051d990be632982f888eb12dc311881c85f3145c0d38ce0829b0be4478814d0a7e23cc29082f911e2053429f88f308ea122c409447585f223c40a6853f11e605d423a85bb8ca60e2c00a854d004a14f432f81470d1e1852290c50508e9122e16684758cfe23ba1eac15505b319340d6414d912623241c58015004a053447682d908ea23ba16cc2d9116e0be474a88f30cfe23c216cc2f911e2141c39488590dce23cc33f88ef0966079c290414d804a153416a88c905f2) (ReplayFast.packedGroup 6 0x23f40d083230a9615342a2853d069605747a382f10da623e47378507108602342638ee31201037603e806b029a2184373890104060b34421831711820d3410a80dd0b8e14ac4554215842e0752101c07d00d6053440f820311820d9c10a86c90463200436c42159086079c0f188fd0fde13ec21b86d11155080e035807d10861b9c4808fc11155075e05d846883a312ac21786090dc21dfc4418e7906fa3d1c460412b83de3c2a085c43708661fbc04ac6f111b9023628a812a810f141428883d480fb021c04a88e7012a021c08587ed107e066c03e881906460534285801500420fd428080b1086202ec04681d109ee23fc47a864b08ae3eb449b408d8fda206400a801b011a115446d80711909042e03e8087012a2064191814d11ce074447f81d710be042c1a68351117e0dec43f410b83c60c8c40c81d111fe186432583f5107e066c2858015004a042c0a488f502762a2c6ad87c50bfe016a085c10b09ee124446d85310f0e21fa0ebc095010e0c8c03e881903a223fc41f85011e761b4c10f8ebb1145074641f85150dce093c326885f068e06b42838a8911e9025603e8323029a12a404a81d704061454373824f1d2a19341a381ad0a0e074432486d51cf21d043bf8609116a1e9c47241d18dce12a442b81d10ebe1822101c1d709f619fc475842f06d1075e0cd84a9102218243bf8e790fea1b9c0568e950ff21ffc3b1880883a30054012802100361b9c74a885d0f4e2132095c6e705b1048e2d485ec812b025427c8834812b053403e80950fae1fdc21b8ea10efe39e418881d11045025600a80250042006c04a861b0c32048a04ac095104e19fc0568844812b1fdc1c5809510660504412812b03a31b9c0eb415b885e20d2095c015004a008400d84bd104619fc6368123908a3a544164095886619fc42286e7015a208c370882680fb053404a81230256075c378883309520054012802100360c5c416861b0dce00540128021003620b41918545104601f40ad80bd019e209c2ef836d056a0c6c118415b82ba0eac285865b073a1b540ad83e68257048c04a814d0256074427d84a90de20c5c33f886311be230c7a384331eb5074618b809502c614c428b814d00d6048c09586f117b2006c2a28233002a14f418d81930b52085434c867f10d504ae18b86e703d21bc4191854d004a0b5c09581d10cd2212a0e8c4fb09523d1c3948e79111e1dfc219851a8257066c2548015004a008400d884d1166222c21983431d62074445e812d0972080a091c095010e053418b812309a2217a091c31702c614c443f86e7117e0d2430d86f111b623fc325878711cd025604380950246239a04ac123029a04ac04a8295068e093c14a86a50cfe0c5c4614295886e12a441a84fb0a361dfc688885683af19fc42241678cfe23aa04ac12b03be02540b381df064605342a580210a8a006c02d836706d60324119827101d217a468d8d1d052a349a0b3c1df02c6008400d83d303b104ae09187ea812b008400d80948247021c0a681670986048c0d0812b095219fc66b86090fe21dfc3cc84e2825720fc3f685010cfa0d0c451412382ce130c091812b0fb1048e0b384c3010e048c095885e8247075c0b384c3002a008405d814d07ea01ac285854d08ba00941c6801b095213e4304877f0f02087c18788230a2e0ca404881971516048c427409181220dbc0ea43298c961b9c422430f8646066c058894718ba316c196872b19e60ca416b830f19ed075e0a6808703be208c42f84a90c121e040918e6310ba3b144254167810e0534010801b08aa059c0ef84bd01ce075c41187d910aa217c058839f024621720ebc015004202ec1fa838b03ae10c40638cb719c635343bf8405016220cc2b1883e83af0fd43f687e9095219fc30487f10efe39e40c08f4708221f8c2e2862a82cf021c22a814d0716008400d816703ae06f407383f70fda1fa42178c8a83af059c231808708aa0f1c0eb882310aa02c43ac41d78042006c0b181d707a7106407441d7842e074a04ac36f012a03a40eb43c78fb21fb433f86e70fe1059e0438455029a0f1c1e9814d0042006c0de80e707ee1f5c3f684fb095210bc33f851b0fe21dfc0b384e39cf23d1c3f143f788623d9a1e9c14d010e115409183c7802a008405d88f5107614e42178ca48247021c0a6838b0972141c239812d02561f642188122825701ac28b81630dce0c5c5ec4123897a208c42f80b10f11021e166808681231b642714087913202440a6850b08ea048c3fb87f91022203c3ea819b0a0205540f383f510423c2c325881708ae0e4c043412388ea005401080bb0122053409183b303ce208c3ec88550256325442e43b3802a006c046838b004a00847858149076620cc42787d7072601c464e43b3876614e42b088d887670e2c09d8d5d19ce0e4c05887e8824720d442b88d50fd6079c03884351e160f1c47240918a220c8c0a681bd012207bc23a8c950d6e191c32683d302460fdc41d853911b201c40334123906a23ac3d188e482430fdc29c8c0711b102460908015004a3c2c0a48f43037a0c8c0a6838b0042006c04880e7011a3f4c3eb87d50fd61fa41d9839302763572048c1211e863c2c00a801b08a6048c04e8090824300547858f43037a008405d845300d6005401085450a7a006c04e83850b5202442f881210562))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac46680690a2e12fc0f0862f012213940694095812a01f20a3c437085e1faa050c50705f10256034867f00d6025437388d2812b01a433f889d0dce211441083eb05f223ac3f8850704c623ea03ec06900fa01ac42986770a7e218a03ec06b10a601a4317838b00fa26ec66d868f0312148203ec0a1032e208c107859110ae12cc25f87d900fa21741e287f880fb0e2c300880510ba1814425402d89760e2c00a838d00363d0c016844d07d207bc0f6808a80d301ac03e809500d2051c429885710460c9416685050142393428e81ef0ff2065c30083c50fb1051e03485051e7a01f40348511012a01ac0a6883103320b344068521119613fc282896f035a1f9c3238179118d0286288838f08ba1414050412d8332070a034c06900fa01ac466812d068a23fa0a0c3590c3a162c7b9412d80d2025403e85cf063e217c41f88191512217c1ac832a8217141417c409580fa0ed4034806b119a06d403e406980fa05341c580150a9600942a280690216145c09684f9085e05040d5862306f2237c25381d10bd202542c3846f06e2131425b88af028e044c410869d0d8a361a04ac4f9085e0de431188df094e07442a2801b118608cc0eb81dd0a36208404a884483af0de427c842f0c46237c25381d1110e146c3bf8181105202f414e41d18c6635c441088c3108a3a8404ac0950d0d06ae035814d11a606ac31188c4835710bc0d585c51eb105060a6807d00d2042c096806b0282142c1c5862303c60f2c46288cb094e03742e3866b10ea25fc16e414180d20fac085412d80d6231c096837911d504b603588c7034e05342a585450cce0f442f488790b8e069c0f1836107a2161c6de887906ae22d2085c06900fa053400a80250042006c311810b10ae215425386090f061d04385831f0ff2212c4d3882282170534035807d00d2188c38781d10c460504253812d118e18243c18741063e2034418810b111904b625381d70c121dfc3c181810e8220a405e80cf040604b418f87fe8407080c096c35f056a151400d812c8407209c085886e83af129c0eb414191aa13e40a041d18c461c3c0a685c503a2215c0d5885483a3188c0e888d5094e1c3c0ebc519063e143c41a88111122146c3c18741021507462e286230e1e053427c81ab02830c7c407888f1d421e0c3a0810b10650376253876103021032034c07d03a2006c01080e702821464035814d07160e340eb84550982168c1f680690406031c06e8853002a008405d8968840710dc10188570a3a13e424f88230a3602c410ac78b0d62041a101c38b079610dc10185cd00ce2392101c41d0efe1e7c23e41d7886e1bac0eb80c71a4a14640f5c31f03e1075e1c580150042215c28e8855072602ec689882283a301f40da806b07160f2c46588c702820c7c406888d027a1d3441841c589820fb20a0c06b0fce05040dac1a706c215340128653067a0c6416941418fd60534217838b028239e43bf841d0796148a0a0c06b0fce0d143f887d906321f8c7b987d6825b0c643224121819e171c1ad841703890376063852c812b04e4457407d80fa01ac46880dd024218cc4308095025a053406e812111d201ac468837711fa240425383ab0a1618243bf87831cf20c5c460815d0c3a120c71b412d81ba0a4c03e412181ba23a403e806b11a2053409688fd0a2212fc37888dd085a048443081631dda0ba45ec412180fa07ac0a6806b11a2220c0908021003606f407784531a4904b6421806b11a2037444e88610332053403588d100fa23a406e8883113a21841d1812107ea07a418b88830a8a006c46082330ec63cac0a04121817a033c3d7886081bb053447483f500fa01ac46885450036207c06e88fd085e210c3d8877f1cf20604090812d110606d44308587118208cc0a080bd06c20bca0a0c38b07ce237422881411b36086443441b582ae06647ca412d91d210bc42187b10f061d0433188611156042e255810a8243207c474814d00fa037447e842f10861ec43c187410956152c2a685450a7a078c43084c7021704e476640dd908623a406e842d02150376095845301ba042e77288dc81bb207c1c58015004a23e40a4813b1cd1021e05d83b280fb021c00d802100fa039c03588d101ab079c4bd407d829a01ac46887ef010e037403e881f108603544308157033206fc36b87550fde11d44748c0711b9037605e80c710c203560d38448810f021c430806b11a2008400d80d506ea03a206ac06b11a2021c430837111821fbc03e881f11fa053421b88430f6213ec3c18efd0e8221a44d3800a810f1fbc03e881f11fa053421b80c702ae210c0cc8f130f6101f603588d1029a01f404388610fde23f421b80c71086066404685c501aa23f404685c50a4a240420a88e881ab1204243815d01aa23040e183730cda2402046c4fb033210dc063841708fa2ec2043c14d00fa218400d802101ce07b442187ef002a00840eb88e880fb01ac44e88d080d701f4035814d01ba042c40f80871202192c79d86d71cf21d543bf808d11fa14842828ee51cee0484474408d8956182447440878216207c1918087011a23a447e84f503a1042e16688fd0216080c4608e951202210c1a9864b0216068409688f908ae10743bf8d4911d104b627d838b0a9615342a2853d0a0e12e42638473068604b40da81c1043e12047a64203859a) (q (ReplayFast.packedGroup 6 0x404c0cc86d3043e24dc0d9813917c1046e1ea834f15da0d4459c40d3987a2cd4622843906f501a60778069194e02e4114406981de046c32e856d0c0207ec0f78e9504f20c54213800f002200541fb842b02261144225840d031610442f685c508c20a8c6a783650c9e189c305860d0cc20c4c17c84f502a6034c03482d31e52270c1638a2285a7312461d8c4d01ba310a034c2f900d23ca47fe82e30c960e8433f819b1d7631041698c4685c7313c0ca8ad080d30b8c30c83b5143e286450e806914350ed633f8a37058e2702171c3c71389034e17180d3076a281a171cbdd17aa2f9c06e8bca81a7030c2948edb05c6034a208c18b04f217ac1c183190b5215042bf82b504e1062e1ae818a881b392479e83190a0e393a1fbc5f30bde047c2bc85b706ba31ec0c5411b82360e542f9411f823e01f42f743c989da0f2477340ef81de0fdc18a865d0102109c05c811c880b0a246ed41a596c219fc5b140ef870a0d941b383f70cba0c540d28081084e003405c8fd101dd0fde1c2835d06ca0cbc10b865d04ee0c643de83c3015219441f7c45b0fe50fb61d08ad087d3112c21143e7827201aa1eac34f16350f4e5bc8a710276279a1e5cbb7177619fc5dc43b387662f121e3ca3b055e28921e2c3530e5d0ed633f8a02876719fc5e143ab9fca16a20cec00f03390e8e2ca82ac87432b3c33f8acc873f19fc53f439d8cfe2aaa1cdc3930872229a1ccc67f13210dee0ab84ab02150de60ae813f01bd0dde33f8b6e86e7187436a87150d6906fe2768671085103de27d81990d761af43a08e79043e1e0c0df81b301ee146a0a3c1471ee50da621084230b8a02f464d866e866304ec35f8cb8865b0cb416684b312221efc09589eb15d6255462b844d171e32bc5c5432d826e402a194c6ef06510cae09f874c8653130430f8efa8623156c0198398861f30545508bb9142a06545fa40a7814e03a2186c557048e38ca183c65d0cc218dc31e873c85f703e414180911d120aea17cc8ad1fd2127c2528a3c85e730440d88c4c85d7003479742e98272264a172c34904320cc216ec7210d9a251a16cc00f1e45006e1c6802d02ce006c2ee842885af0c544d7429986960a6419d415b833614040ad86c71d750b4e0ad86c6855f066c4d1429d95a604e451e429985321c8214ac29105750a4e2d685c0850b0a1c15c426381ea0fc211dc7770b9108a612a8d5084430c6430a420f8aae08ec105c5750b25080e145857283ef19fc55741e188be116c2b2863f0c29013e02780f900ed039674383bd0e0d006e00d802101c907762508e66812b00e404a8e26829b189c110406583ba0784441814d10fe1b9c03241dd83c2220c0a6887f005a0774225838f071a008400d80e50852177403241ed870a0c5c0f841e1829a21fc0ee842b07160f2c43d802d088621dc43c8393114e0c7c0fb41dd83c207740a6887f071621e40f6888307961bac43d8877072636fc45381e903ef1ffc09d882683db053443f818900c907860c48887029a21fc43c843910ee1bac33f888283bb1f740c48887029a21fc1c580150042209c33f888307961bac43c80bb10f621dc21e8f56829b0774282802d088e39dc0f3814c83bb25f401641d789320b920e8c4b11b61070627c8996808312cc02041b58ab60baa0a1c111028506b625286aa83570964114419784a20c1a0a6c38f0299020601f808083131c0c01641678e1200b2057c387015d056e28587b2829b346401641498a062ff20a3c209128d042e27d869481cf05740e040d3940e04ec54a40c397ca19fc5f040a184aa109a04fc2af05f502562ae8e3281230a0c04f81f6811b15741fd40878ab616fc1cd407d8552123a035c343058a0d2c0d0815d041611ec265847e80d3128c22b850b07561112016c02d00fa01a40a6806b010e20fc29f808d108a056c090408780d600b43298069029a152c2a280870a7e024447388ff0cc2085c32e85071ca6180447a85e910fe17bc2e3845107de236a048c02d029a01a403e853f012210bc0b3409189f612a429f81990a361dfc04680cf0242081c26a88eb090a3522046c53f0ca6085c7298064810f01f40cc802d00d2053400a80210a7e02ec04384a909f6051c28d877f011a335c69188eb06b625a443c408d828e14fc3f8812112d21f72043c015004200b405d853f003601f40de80e700d605342a5854511ce1fb447f80c7016225a42f4887f0b8e3392035c02d00d2141431782cd0b75019633f8886805b01f4034806b029a00b446680650fce20c40638437011a081c2e2815d116218ac33f88d280cb01ac01688cd00fa01a40a6808703d220c4406815700ca23142198091040d01960ab845100ca10bc463406589f60e2c1c687a500ca24a4465408780d600b4466814d118e10bc034806b005a2334254807d037a05342a580210a8a006c33f808711a603bc43a8271049e3a5432680cf099a347433982331a3e0a141864091819e21d4043c67f015a234a016c899005a01f4035814d059a23143f38caf101901f6035807d012a024405088cd03ce14140618015101a00842c88087118d028603480950122034c40c807d002a00940508149107e23d409d810b074222fa085c0a111ea239c41f862f002a1534010853d0b0e078c45186150fda02ec30280b119dd034e085807c812301f444e807d012a) (ReplayFast.packedGroup 6 0xab432e4069960205745498bcb17ce2c04253810a8047009418f831703d20e1432e80230be617b4225802d00d2028426e84df0a0e0f0c05b80b900f6047415885e906c6364413c40b98ce617e431640b78cba00940f4831f0142141c1e18385062e008c2f9844b005a01a42f6831b17be09dc153819f0a7e17a2050c02503d20e1418b831f004617cc225802d00d217b432e831b0cc21c0427484e70c9e19442f4862d056201ec08e8bdf004617b401281e9070a17cc22586610ca20c5c18f802d00d21c042f482a704ed01ee0c9807a80d317b432e85370a86151c2ed85d70c2a141c25c8f3d0cc20e040b1812080471974012831f0636008c7e38ef70b52046c2be8507097204a433082ef03061e8407084728047009418f8023004b009413c82770cba02e405b80690142329a077cadb027a122474e40b7804a09e405c865d04ee3cf4283809d084d01a601282770cba15b40fd8279017202dc10b8069070a059c213809d0142044c0f185ed058e03bc1d6838083c704442f941dd80a215d435041ad83ee2ab2090cee70bda160c2c082ee81df0e3c077411b8a86165430a40ed813a29a206ecc430cfe311206ccb0b15fa06c458c40d3813a18fc2d4402583fe01a432e86010236194c1f589a10a7e3cf4137826709c213d428380ed0242009406c80d320222cd4592885d0cfe2ccc1d185f30bda1d2c22585c51642037459640d3895619743008ead01a619fc7b983590daa0dec3a0842b11c617cc5f187470745034e0cc84ab17520d5462a876301a610ac36a85ab0e961dac6598c5081b3197430080d918263ab458840d98cba180406c8b0b161204ec1bf839b0cfe10ac58385ab161d036632e86011d5a3f6445e837b0cfe10ac60883a30be5009632e81210c0201a40128aa3153a20bc33f8aa107462a142f9842b16c9009632e81210c0200945688a5919422a52012c06911721974300832f004a294c7948a46804b197433f8069117206b42f785f3024617a406c81dd071a00944218173060d077630083a3069e168454941ad86b219fc30e84ab0a1210ac225851b005a1dfc73c85b31c6e33f426984d90ece19bc2e2840f0bda0e8c5644121835a26c44e287f7135a19fc4e183a30be610ac2258121137906b603481ad13d2285c40489c903ba17cc1d1867f14290776215844b0242283a0d6c1ad147627bc4e888170cfe28e41d185f30856112c0908a34835b180424f81ad13ea275c1aa815d0d72281a0d6c601035a273c4e3813f06fe0e6c33f842b139a16ac4ea41ad8c3a127c22b85090c0219fc0ae8f7303320d6435c86d30daa0bc4731873b0856119c2f983c1140a04ae2d189fa81db1804034812b01da284c51b89c113a628bc4f883571ee6057436986d51cc61c540ee8a2908a216ac3a582f9147a169c35c84d7169d03b630080ed16622c348088a5481db18040768a9f159a168454840ed82ae078c36986d51cc61dac38a81ad174a303c62081b318f218745b681ef08a2112c61c8c47095e03b20f7c5f30e8a163446b8c4c83c7066471b8bbd1ee104ae60b8bad1672313c51f8ad503320d5445481ac823f13f40ee411b823e085c32e832f0236078c1e880a90256027422d850709e619440cfc7bd1b2209cc040811c825701a4110411f863a067a08dc1ff02ce04ac1a3838503de19740348225064208740898613044e09cc0408255023e17b421582c708b22bbc08d8269142e2a8c0ca8bf684d3401c196872915e1089e28386610ca21974309811303fe09ec1d48119058e17ba0b3c65d00d2059c3778137044904ae034812b013a0886190819f8cba07fc31f860b0c1e17b42db82c702b61ef40c5c00f084d056e0ff82c708c104ae32e860103fe01a4283812b0c22044c3098661043a0b44323816b0b1a17cc2f6874b0856112c2e282c708c20e0400782d90f4212740ad822704420c3c0cf80dd0315067e5868a13182e30245c28fd50a65056e0cf83f704d20b140ad829d1aed09a65558b1b028230c20adc729164e2cbc0ad8a54833f067c1348a2313aa0a644e142699fe61ca4134419f82b20f1c0cf81f7021606ee33f8b1e833f0564394819f05a505ae0dd83e9056a12ac0ac83c702d60f521e3c4ab078e2ab46398b1c878f0564255819f078d0ad615a8a231fda270c7df8a40856b12a433f82b514490fa61f483f7947a0fdc51043e982b20fa46178ad31f7e314a1f4c159096205ac55583e9163506ee0dd8b0d14262a7c60a84b118e506ee20684ab082219fc0dd4411954631cc588440d9fde28521fbc72913a50fa60ac8f7108f61b5409c876b11ae2f9a1eac8d70f5a19fc73c8aaf20262c7a1e3cad7036217dc52b42b59eea1eb433f8e791e8e275a113ca9b161230041bd8a0c84432a645fd8a0b06f62c1a0c5cc09181a19fc605416b966e3dd2091c5ef0af217ca089c5070c9e183432f40ef871a0fa40164069862a03bc1c1816b0632141c034865d0cc2184c30686530ca209dc0ff83a9058e17bc0898451056a089c091416b80d203bc13d8277016e05ac32e8ca702323f1c2f7846103160b2c11040c381862f8a1dac67f14710d3e33f8ace85c72cd433f8b3285a719fc52c416b86320d9413d8277016e02e432e8ca7023207fc1358cdb1f8e05342f7816b0c2a0a8c2fd8312858f178401685d483672e941ad8c4e82a7))) (q (q (ReplayFast.packedGroup 6 0x10f41dd80d502ba2ba408584a9094e23dc47c8c49026a30ea06acc11170612a4396406b9d2a000c1668c0f063e07dc626406781c6311a012c31f1665000e035800301aa019c035800303ce3d0c559815515a20164554864b004a29f41a8832512fa2b3c1308ac4804b019c554806b0006079c7a18ab302aa2b444df805906d6039432b8ac518b2027405e80db07ea29a429c81710ea61d0c38a8ec1159e0c6454e8629151e187435a400380ce01ac00189a11551000e0338a53004a14e402c806b1dca2acc21d89bf00e220e441d800314fa32a406286d70eaa1abc6038107158a02ac223852704f61e5c1e4400380ce294c012853900b201ac7728ab3087626fc0388caf00062b12082ca7d015a2b42033c06b1342019a076c00d129103660f3841880cf019c03581e7064a1064209406780d60164772802501b2205440b89d100ce047451a40d980b2009429c80b100d63b9405b80d901da2c646138c1b092a10ec0388c2d00062e4406281050ea1000e22385131f4a06ac00140ed81b201ac076885b10ba2cb408ec4470a4e206c1e440ed81b2009429c806b1dca1a1407688a5088e07bc61b40ed80d6036434281571dca14140768c37187a30ec22386190a2612340f984ed0cc103b6035802501b21a140ab853900b202c4772843b00e204744c5806b0a32312c3418ba9088e1f3c3b880ec823b32a406281058dae1abc08340ed84fa178400181e512ba345206cc02500d63b9402c80d900ce2c6206cc059004a14e403580b701b2140404e8adf15fa0d0c17440e583ce0dac071865680cf14e4033809d06010366282850102f2191c33040b9868631aa05bc19903362c62035c05900d62b344df84ab02ce009429c81450f061d0418c809d153a1d74534406b80d60c8c02c80b9146e14fc3298025016e04f429c80b101b2069c1b0833d067e02744f08319142203941ba89ef06ae0adc68040d9817228dc035853f027a009429c8323016e01644e883191402110450840b980d6016429f80250a7202c4076843d028a1e0c3c587410d6202e406c809d020a04e44d3815116ad04165da81c11699036629c8371062a02f4083806f16e20c641bb40b980b2009429c80ed028a1e0c3a0877f1cf210f4255806b0a7e07c4359810501b202e47ec837a820b01ac1ae838481db009429c8059016201ac329853f189e03b40d38361067a0cfc0828c0f01ca052c5f0813919d60d5c08e410586e20c5405e8be116da04e403781770d821abc08282b7023b0dd45d240ed80d614fc012853900b202c42808b3103e21acc0d9815281cb02940dc40d9966a304c64f8ba880d7016403580d9159a26fc012853906322a740e080ec81b301ac02c819301b2287c0128539028a1e0c3a08bbf134e0c645f840d9832601ac02c819b01b2039437380250a720c645088a01023a0d0c16e40e580b227440728a3b0c960c645088299140103964e88f591d2a02b42e28a1113de3d1c36b875507e6177451a40d9832601ac02c80d90dce0c640128539087a051409081950efe07045f285b3169a192c1a6861d0b4a3eda06cc193095601ac02c831901b203941a381e30696093c609419380d628dc614822103d628da035c05905f2059c0358c29185619fc61680251d2a1b9c056853917e22c646318b9082cf0be402c8acd07422b4474a86e7015a009454e8a5314fa318c29c406b85f201640f4806b02ce1b9c127834701ca064c50840e581b2055c085843d01c901ae0f48a37181e2f8409c8fc100d6313c3738b3083d3066c17c805903d23a5409e80c3004a04e47d9853883d3066c02c8501146e009429c8be106860ba40f441f78e522f820f5cb3103ee07aa110c3190dce303c6278fc117c107de74a8c0f07ce2f820f9c1a10c960d4c1b441ef895e01c40ab8caf184e289c62541eb989e2f847e08319181d07a604e8b6c83c70d341a98b0a83ab0c7c56741bd801e09c20cfc2e3033e3d1c3a7419f98223d1c5994193940228e4373872913a1059e28c813d01860bcc0d8874e827b0ed451d4121833613ec5088bb506860ba404e8b56823b28ec7718a0081ef0c7c33f8c2a81c30c7c615867f0dce30b206ec429005902e658588e315f902de51d853f143d016605c80b71882037408e80b9016e310406e8abd01c2016461080b9188a3f045e84059817202dc62080dd17a2016405c8c45157a03dc5928361113a161c516814b17fe04e46ad83570d662e6207bcabd004614e45e8811d016e31042558157027203dc766405980b202e405b8c410632037202cc0b9188a02dc6208bff0c3a01645cc8357157a048459281a706c2075451681590ca60cf41618bd11f36269a090c023016e310405c8c450cfe310c0de81ea80b3099c1af80590672194c32f81a91ca902e605c853f1841047618f8a2c81733a545ff80b7188202e45168abd03622f4205cc0b901cb008c29c40b981721b9c59280ad1732031474a8bff08da2f4205cc31f188502de05c8b25004614e47728c35059a28b407280b7188a0b3451680b9164a008c29c8ee5186a2af40ab84470a26123465681991e2a1d4405e81f3173103966578c3e81c30c645ff40b997a2141416681e704622ffc06a8c21145a02dc6228fc1157902de3738b250a7e30844508c431d2a2ffc3948bd080c30184072842708f102860228d5080f7) (ReplayFast.packedGroup 6 0x1154288868f1fbe07a46418cc91996330c6488ccd0b5a021e203803308ca021a0d5c207190633246658cc3195616b42ad81ab0ef20a4a14fc94d129e19fc4a5429d990633246658cc3032616b4203855b0b7d0a66347832683d303f462f8d0519ea33a4687818503d102d60878675016a196415281e48523095402e4101990633242038cc28137320c080809a840f03f46868d0b040e33ea140c249190603d4644424981f203f466f42298bda017402282288487109c32e4205849208f46f8418f820636ca08ac0f9193102466588cc90122322204acdfb198e38ac17d8d4280bb025411a82050486045402e8ddd071238342f783e3031e024a08ac243040a045413d405d8486017413d803b040a025411a808b031f063c6d14243840a32d4102827b0486368c08c85ee8487081470882771b8e025411c8ddd048e38340cb8e070cda08d463b857f033e31d413d80a50bde02ec00685e706162ecc1ec892f00e62ae2102c27704f6029412182050bdd090e04a82811bae090c66542818bde0a0413d85ed02e20a646ea8ca31b9e34a42d6855b01f20a44155429984f617b404a81f7046a09dc0528243032e330433682990176046464c42998afe003402185e7045e32441be8305197a0b7c54a4281812a07dc11a8277060617b20fbca87048608dc6554115822a368a04ac5ef03ee09dc13d80a5012a332c102c03b022e02ea04ac1f704f6025408c8117193102560fb827704f6029405d80290076011c6518cc9012a16b42ae820484d30a2c1488d2a832f0a7c0cb42319bda08c46f541f783ee17b2132c3bf079e012470441f784f607dc2f7426187fe3822113c10301f235020fbc1f7044d08ee336823a840f16b410341f780a205c413b808d1b8e384401780950dba0a042a484ef1a6a0a6c70382691b45023612f8261011a351c6eb8289053a00bc1328094811b080c37482810dbe1be404681f71a51097e7178dd5040600bc12f809484c309846e78dd70ab616b474c820284c309dc01780950dba1b7c14086fb04060a1471082691b69089e1308295044e08b66ee8dc31be637d4695808d04ca07da113c17104ee089c13e829f045a371c6ea8dcf1bae16b42ad8688845b09f40178299012a1b7c37d822d053b03e415d422d9c1e08b470842999a7e34d46a38d3d046300e41328e8a844f089c6e38dd71a520a4452d422784ee00bc14e855307f608c43728559044e0a6214ec57f045e0034052829d01ca16a214ec45101750a667078eaf1c210a5613b83031bba370c6f98df5011a1b7c37d8e8b1bd6365c134c2a5022202940e6833684c309446e18df3045a37d2118cd47045a3512113c0f91cb5088e2b682c684430f747434001844600047194207840631fc0d541f781f20a520f9ca791576033c52741ef924a29940398ab083d7100c07f892483d3119418040b58bba02d20f2c5b91b21078e48380cf121d076648c89af14ce32bc53140c7818a031c53d41d795860e4c55c41d584ce029a0e0c09d037f009432e41b983ce0e120dbcfd518d906d665a80f381e634d2057c22318fe1722020c3cf015d00f601e8040829312cc28187ab01760b640a441b389f21cb20d5c5770ad501ae329806a823714dc08d419f8926075a07bc38d01ed0656017830c8327101c1884179806206d20b8c0470fa505a67ac85d10bae35bc01682ac82cf129436740558aae0152093c435024d055664383a701f205a20a9c503096609ec13b80a50a3d035e25680d681ef14f42a680f681bb0e341c780dc82a30a8c2f441478162320a00cc0191c7d04f630885071c9904862858f62823b13943e041058c0218fc63385f281ef0b1c1c78fa70059039631f865c816f118c05b40e18bca1ab206dc32b165103561958c228187169c3a540b7827e0f4a05ac1bf0ce9023e01d808f017501ae10b834080b3062c2304025816a09da00dc38f0035001e1ec80068007000c18f80250006016452982cd0dce0fb202cc003063e009402c853f15a2000c16683a080b300940018aa903aa009400182cd159a008c29c805909f212a433f872d02090096001831f016e01ac0018025113a14fc171406b80060c7c0358059016e008c29c843d004a14fc28c80c301b6314460984a902ba318c0858b9b068e035206dc67f0882304206ac43d0332314460984a902ba335c1038c4b017a178413382b2816f000c012889d00b20b34011853f166214e4627819917c201ac607815d028e3dcc1ac861d0f3a037a033c2f704ed0096001802500ce0b340708c2880cf000c18f8059004614e4033843d0006009418b80b10dce0b340cd850101860d0c0db821f0f02146c24084a918a23efc60840678006009418b80590dce0b346278c0f069a192c286819b03be058c280809d16da2f841a18fbf058a0cec24282e50e46136c02d8ba507ea019c0ec406b862e000a012c059000602dc1668025163230a403580f7185901ae0118539087a140474a824f015a2fc41a38b9102ba0eec062820715d230ac6b78c26804b02dc0358003004a0164011853900060b34598843d0a0212a428d8781043e251c1a18afc80d70164001806b01aa0c5c166831f004614e405b819f0da6087c4a383430185035618b82cd004614e405b8c0f189e051c1a18be080d7000c0118539016e016474a824f015a01ac1a3831f0a02)) (q (ReplayFast.packedGroup 6 0x190c44b8e9b1c2611dc6b68e09007311940014037806e019470783a500ba197401180cb037e16dc01c818917be109c74d8cff002a00fc704807b196a101c05381ee807309ec01c80150585032e18e80368073032c706865d0c2209dc17285850bb237741c48038819715e42d282e5037d03061c18da2812f08e465a403780ca017401b80970182177c32e80230bfa06fc2138bdf055200fc063c1b519fd030604b803700ba03042e8865d0a7e03ea060c097006e019402e82dd0cba02d413c85b7018217a40a885791bba38341208220818300dc04b80b504f2019467f8e0f018e382c2018602816b2f7c32e4097806e019402e827704f6371c05280970bbe0a8c16e8ddd004608e43d48cb4812f09dc13d80a500ca371c01b805d057614fc16e80230176003401d8cb5048e08e4706859f1bb900de02e81c1012e019470783a500ba00dc2ee80230dce04dc075856f1a6a382413481f3016a09542f980c10496033a060c2730182092c5a140c18bba00b4752836f0426043a01bc09700ca383c02e82df004617f401b8cff04f216dc06085f3018e17a42b88e0d0aaa08d422a83bf0b261e3c39881931c120f7c1ed8cb500fe03ca063c05d0b6e19742b680651c1e0e942ec8443056a3a1c2838e090006101c0eb8ac10cfe2afa060c05d0046019470785eb04ae382c0f58cb4806f008c03283a500ba01141398037017637e400b80a31a6a2d0c14b80c7019216141198e0706ce294201bc045058619742b68e0f0bb2174c7738551019600dc2fd8e00812f017413b8097013a197430982e2812f0b4c02e403783f215bc704855b070e011413980bb1bf2025c051819d1c8234d46b6879b018200dc092868a8073383c13d8dc7178e157470480390dca15643ba85c30b7a0ffc2978e0b0bd638342c983bf079e115408b8cb4819f09cc0888b4280cb0194067865d0c22183c28286610c9e194c02e8245013a06fc213800f02b5033e03285050cc2193c067865d00ba17cc7728453088e06f416682110446036415981d88423019477281bd00ba197428286610c9e194c15d8e87077a1a3c7ef41bd80ca033c2f9844708a63b9428286610c9e193432e805d01ea15b416681bd04f2052430a41bd859a1414330864f0cba15b4772865302b6084416c86650c2903d613b827b02a202943d4825a819b0f0c0de406581ea06fc011865d019a184407a83a50c1e017430582c70006019406785f30856180417285850bb20c7c22a80a7046e29ac52e8b65135d03d618e80cd8cba017407a85d10bbe033429f82bb01f7109c0de8024819b033407ac0cf0cba017401185fd01f6070416e802505460aa411b827301e9070632e83a5038208a207dc0230bfa0b7c07d82b705b903ee32e80fb0383184c04e40fb85be008c02e80fb04ee09e40e0858505550ba64e2807115710706011827904ee011416183a51dce198428381c08587008405d40fb804617f402e82d3072e197479e808101f50ad63308f3d1dce008413840cf80460e940678fc700ba0b1c32786610a0a197430585df0bfa0b0c16e82b505650b0e02e80cf1f8e0b0c171c1ff04530b1c089809c831315e40508d5104f2005417240cf8046033a07dc07d04e60a02067c05d0af217ac11485d10dce14fc74a85dd03120aec07581fb00f60e5407d892d1236249c48e89171242247c067846c84533f1c02e85790cba08a41718065004a0b960ff85b700f5019641287d7056e0192171c5a91dca17f416e82b705bf2a041cf8a8285bb29b42cd8a6e84533f1c02e85790b4a0b0c0ff82dd0fae08a42fe42dd8bd60b4c12b827301350b4e04282ba8587095413b42bb84ee16dc3de41d983b2290a15ac5eb01420e5404d42b384ee09ec15180a505631ea40fb42ab808a09cc05d80a3050508ee74a8320813708ec04d424584ee09ec052815a846f091411b823f1ba509166e182451be1088e0fd822285330bec6ed40a789820a64026804b8982012c01f829880ff16dc15480a7054a17a40b6807f0a2e16041db856e853b0a7471242a585523a9214ecd3f07e237b205fc517017d0a662138470852300b40fd8617051703ac796807c81eb0a4407a828a8523342411f8cfa8517350c11f8d2a85070a0c697827f1a550a0e14184048477040c07e8d06844f0d7419040fb844e331407d8c88822b045469041518b6e16140a84221810232d205ac40719fd021e20384031c120884705405d80ba02d411d8e0f1c2216b42f785ed0b4a088470485690c7e225c0508e131ada021c67f4269948a031c48d423b8bda17bc05a8e0f00ba08ec1108e09014233fc2038269157e114c22681ef072a32d2134cac10cfe2b0c3dd81370cba18947ef423b80ba09542f642298a0a0eba057c577015d02d605a85ec80ef00ac03b40b5816a0174103c0810cb902d601180b483d309a46fa82891a8d02d602e82911d360a4405a83bf045209e414e820303d2039402e856903f617bc22684430bfa00b408741e9832e07a2101c28101fa0c0c6868d0b19ea33ec2d6828b040615dc1c186ed0476340a05ac0e5016907a61038918816b01742b48291112e3a1c114827903f616a477b85ef0a8615142be857f03d202d414c8454816b111c05a829f040e320c6648cc3080e0a4e4cc899b0cfe2672103c23d19f637cc6f68407124907a674381ab0816) (ReplayFast.packedGroup 6 0x18c0ed84eb017d00be2bf81fd0cba3f1c0c88507065e09ac2a884df01a6067c2fc83d8805b03b4119402b8b0a03b4117402981da16c2000c001005e09ec1298029000200bc01f8df31bba33ec13d8279046a32ac07e809d05821bf437d869f0d5200ac69585ed055200b2015c02b01fa026402783bf006100be000802f007600cc2f9811704a6019a017c0291be637740008235195600bc12d85f3007204446958273053100e602282731bb60bec0998d2a805f00a400082551956377411a8dc3008603c407c8103063634ac6cb8def03e2050c0e685eb005d00c62038e871bd900be1188df4805b141c330812f03c900a6011802904f201042f685b70be609ec000802d021a0aa422a8291013a12d403f402d808200a413d800104a608d401c8031005a3a1c1df82c10dfa1e4434f802f00ba337c1f88d088063383c65a8e0d19fe00c42aa802b1d0e0efc0ee40418052010201cc281018d00be6648cc70aaa082a014c001005e00a408b82590be500a6000802f04a600a2019c259000100be0008235006617cc12d8273005e03c406181111d0e00e401882bf012a1bf437c8e971d0a0b24048402f84e6011405d80a3005d00ce000825500460e9413b80a5013a02ec283801501a100b6016829d058200cc37e86fb0d3e1aa4023805d079e38ac0598d42808f331c1318c88805b34246858c83005a3412020c001007f095413d402f808a00bc01c803f009a025201fce0f00aa15d4706402f996a32c413f82b90df23a1409980908003008c0008077005d00e61418b42806f00fc213402f84f600a63e88276800300bc01480010be606fc011803704863a6c00a82e50bb2012c22a40378046197430885f304f6029405d8bc7002a0b942ec8583009100c67078cb51c1a3824016c555079e00c40ee400180461974017802900720004655802d0ada0204213402d9bba09ec13b80430b6e03e4695810d0552364407681d4800300bc32e80290002011c0008039005200bc01b865d053e109c0068045037e0a0403e810d03a9000601780290002406c29f82ba800309dc0168039005e09ec0558029006e17cc14f8041000203e40288f3d0a0e000c1708053027e2dcc3a68b6880a309dc15d807d04fa350c026ce91059100066648ca3198e15742ba83831c960ae437e8e7d1d2e0002020c115070a0a941b0807c806f00b432e8e0f196a38342aa80370082011e80d853f00b206fa020c3bd1ada01440fa829f084e013402282e11c1233fc0988040806f197413d8dc7032a1b943ba8265041d00be2f68029805237746558039005e17ac6f781030086062401c80291956377401785eb1bde040c01b40439bba37cc0458dc2806f15e41d28fc70b52008c4a587db053e04d41fe402f807200a46ee8cab0bde00dc0218023005d010e01c8029195617bc01b8023010d00de13d8295045900be2f7842b0b4600b432e86110c022f7c74d800308aa102c0d5894b19262502014c0e5004600bc014856900720e940218279006e17ac2db809b053e1f6c2ee85df19aa043c49f828b07060a246904037808600a4017803904f21974213808f04060a7c127836f06da2bcc01b4043816a00a201bc24903d20a7c1b6893e805f008c65a8029007200bc2f58e0b04860134022803719fe03fc4a2402f80a2383c70880930182381a014c0230072010c13d8029005e01942f58e29008e040c70f829f050e177c49f40658bde05c412f402f811a01942f58047070a0f9414f802f02063742023c2770b6e0e0c153818f07520d8c14f402f805e15741fd8e5b0dbe040c37d82851c3900a601c804304f609dc0528cc91946157405d80291c661b7c37d828519820e0c64c4043996a008c7078dc70aba00bc028827b005a023402380431c1235b40608e07012638442f58e0b02f20f3414687390dc61a8c106813900f1024e2d6866d053602ba046c06704f5022e01788ba80cb17bc13d8047011900e601180650072022c1038caa811700e46ee8065040a0394043c569048602066ee8df3074a005402680451bda33ec07e84071b2e0e0c0878292807301940438097007e029c11f8081063e3a6c6a880930116389471684c105d600e46be40a7812e00fc040831f1c263a6c049808b1c12130417580ca812f025c11f823d198e15a4321863f112e3a6c6668c910072330a04bccb5048238342b480a6810f021c1038064810f019405a8087047e08f4663808f8ad2320c664865d1d36330c080855b0b861e6c74181930a760efc231811b0b51021e05a8cb519fe09047068569112e35b4707802d1d36021c704855b0b861e6c74181930a7601cc09f896a80ef00fc121406584f609dc052806505623772032c27b04ee02943d481f7012e371a02ec05100ed00de01b8e27006e10046854049838a115201bcc1f08060ffc682402d806e1414330864f0c9a194c32e80651c1e0e9402e8ee501b217cc2298447005a01242b682231d0e3b9c70485710b0a3774047804500aa08d4213408f9c1e33fc13c840700fa033a02ac04504e602ec6fc80a30b5e0c2469a40499c1a09dc13d8dc7057603d40a882a9009209f40478ddd1a6a382465a83cf00a9036602e8065006e1414330864f1c1e0e942f58fc70b6a382c1c582611069033e55d8a79124a032469a406189660182065cd6d007311dc01c40a78c7e)))) (q (q (q (ReplayFast.packedGroup 6 0x2be402687bd0cf62bdc2b6877f026a33540c08afb0f7603242e2877a80bb2c0c1578b1e80b300b401580490005012e5ce832b16f9012600280db160100b618f800300e600b428c8005005603c40f886b30632000c033849f000a04ec05b89c713fa318c4fb402d863e000c024813f0a32001401580f103e2052c634802d0632027432e80250c1e182c32086390c7e07fc5e98d4e805b0014024802d00363d6404e85d10bae197401281ff0559012618f802b0006016409d804b151a012202cc02b063a000c3a6805913f9012e24f8005027602dc4fc89c7036627f201cc9d71396267c4e4402d800604fc01580f1000a14640f8814b06320e040008d5b068611645cb900717ed00ae001849f09f600ac01180610a7e194c0168199009604fc032865d042e1804729846b00721d6c73c876300b90196015802300c2001428c81f1013a089c1c2404b8056008c030853f009500b6002802c80c3008c015800300c20194039c13f00cf041432e4065868a25d44b5831f0332001428c890903e204ec0ab86b30f863dc41ad895080c3008c0018005126204fc32e86010632258449987650d36269c18f8904805b24ec33f853f127900ae001849f005600b4030864d179a019c011824f131e259c4bb834700c9019e00280610c9a34dc00d8bcd000600ac016849f0c3e3d9401187e512aa25dc4c48c5508660ca44c3406180560184001802b005a008c4b38067030e0c7c4864067863219e2030c02300c100b60028023126900ae001849f005a019c011802b1d2a093c1a38073055e3a54056802312a2259462a842b0bde25ac2ee896c80e725cc4c1813f0686039a015c02303360014025834302be26ac015899f1226017618b805c80cf00b4001849f000a008c49882af127500b618f802c809b071c732811e805b019c001804d151a3d6437a85dd068e008c0398343030e078c016407380461f7c029c1690cb90136033800300460c6433c8053030e0132029c0531211019e18f800500ce19345e68023120a24c40d8893280cf001418c8023120a24c449e8fc1126501960ae86050d710016002889d03be058c28b831f06361064031c65d042e009402881d280c30e644c7405d930619fc4c24039899e258a00cc6211e0500163738023000a00e40d383610ca60cf41ba865d1e7a0a3c28382250c7e38fc08680188073001401c84ab09f6146402e8061000219741a1860100c6056447187410d363ca43c187b900063a8428386110c2610ac33085f3024616347ba88d1119e3b9a031c65d0a3200041a18bf70cfe2fd4308800306562fba030c05d000a00e401184fb0a32000432e83430c0226444bb867f02b2263c79486110005017e2e283570cdd0176002821d004600e400280530016016632e86010c22009400181ff02760dfc215843f0bde16ac09185b7111e0ab2029c4fb0fbe259402582fd0cba000c3008ed8800b00e41b38053000a069c329833d06320b2c32e8f3d0c02141c001861516ca3f1c7cc40058072014c09c816f06ce12ac01185170a320c5400082170cba0c641a181db0c02009402881ff00fa09ac01f85ef0bda10ac2c68fc703c205341ec87b10f061dac3a0817702f6122431a800516c1014e01c80230a32002c0298371063202f4170804b00de01540a280b1087a085202ac08917a9014e1b3800b02de00e425580230a2e13ec28c831905c2012c037865d042e180401281db03fe01f42f785ed00a209ac215858d1f8e078401f87b11ef605343c1848709120f643b587430c6a0f5c5e5405183ca02a46c883ef0785012e4ba867f12e500e601c8375009500e6373804b06c2069c3298201067e014401c826f0cc219742838601000604fc195837f14662044215867f024601ec518403980a2012c1b08a0713ce19fc502813d013a0c644ed803913ee086415b83571bbd01460258361034e194c19f82010046245448487d50cfe244c09e826f0cba000c03d8601027e319c091404b8dce012c0288a25101619fc17e8a228097012c011800300a224341958a1a80a3012c28c804f86860002026c915133e242a025c6e70096000c4018a070cfe0bf4502404b804624243738049893e27e44038803140e19fc502804913fe197430089fd0cf61e040258e630bda047c095404b8bb2174c03d4049940e13ec3258457033610dc20e877f024227f2023c7c71a61010e2f186550bd900ee27e803a8083140c030403f8a9e03da01dc60501dd00e602f822b02da3c92019c43305da1e1475040318e0a0742017c2cf0eae05fa016c1990b960824096402b925a26ac49d83c5131d00a656b8aad06a6295a003c16115310016002806f00e628aa002c99500ea244a000c0230002001c1258001000a161404f802904f20a8c17f822f002e018c230835d1e4a07b2014c0b5000f0004002858504f609dc1518007062a00b2003c2a30055001600085ed0bde15fc014824d0ad2001c00284510b520c641734007849a0c0c0174005800217b42f780290ad209342bf81fd01ba00c40c68197070a00142d48e5d07c219740c88507065e137c7ef819f0bf2001a018c5ed00520004126802f814209e2014c5ef0bda000413d8277005204640cb8384805317b400082510bda000413d80290bda000413b830301ba00bc2f7400583fa0c6431d831f0c8600142f381f1001a) (ReplayFast.packedGroup 6 0x1bc02a4017a016005c254867f00960ecc6398a24806f00dc501403b846a0034197865d042e009401d81df02c6074c20c80508077007c00482cd0cba180411a802500260c5c01d819b00020d0c1e58d8b008a192c33f8aff11463dcc63681410daa2dec2e2876b04d617b41d8858d179218d42ce81131b19011632e8be9160622bc00d84a902ba0d2c283861302161984773842b024500ee32e8601046a009400982cd062e007c006803b0c3219fc58d8bf3119a2f040cc8f7318da1b4c36a900b1cc61dac1358ec50762000c60e81130c2616746a7403b862e003432e8d81065e0b3411a8b1f178a30c45fb88d30332006c30d8c6d08b6141c25c81130c26402c3308ee71a9e15ec2be8fe5025206140c18b22806b00041a18afe806700041a189708013007c11a800d008a0c840198505003a002456b8aad125a295c4e181571e761b543a0816119a62ada004c235008a0c84019801d003e00342938ee50cba009432384ed0c02097401a80090092186402684b1006e291c526858f0c6a1ed47388ec114a2315c001803b149d013630c89ad13720d4c256858f0c6a1eb43da85b31ce219bc76085c5092e26f2024c9c514b22ae415e858f024e02f40628acb084a2a0a004c91d120624bc48b8923096218640d083530b1e01d431a87ad0f6e1c6c0048333066a0b6c0be4035936e2abc4908a4b154a12c430c81570b1e00d44704033846a0114190800d0092145c1b3816f009a210c420892d15a6270c037865d042e00940ed807d00a209ac05e80e30bde17b4564858d03c23f1c0a683d9156e00cc17684c919a21cfa026c235008a0c840248367003e05bc28b800d0026197410b802503b601f402880bd01c617bc2f6803f04d60a84215858d03c23f1c0a6831307b217ec16a83ab0022127402c80ab009a24ac4e08ac7156a01bc0708026809b19fc49789c515962ae417480271dae0bb2024c235008a0c840f8838506ca01244968a57138601345404049803e01140f88235064201241c2836500a619fc52a892b006e2702029c235125e271452c804d1505012600f800d0091011600f8235001a0c5c166804503be012432e802504ba017452a8a9f00a62b4a02ec0610052018a02dc05d152901161668317003e08d4006804504fa0e141a3805b00921974012825d00c6295454f8ad315222b540d08fcf058a192c3898e6f0669018e0308ad703962a8452b864b034238dc779833480c319fc54a8aa300bb1ca452c40538e522a42024caaf073a2ab2022c317003e08d400683851b6e0e040b18062803f007c0098052803f04dc0068235015a197401280cd0059004e00f8013017609d2021c447154a32bc55340379e76055c1fc402b86a60d34524401d86ce06e200ac01514e60d445514017846a288458d804d1319005600a834906ae2aba00aca75069a2a0a006c0230ca600541ae800d1caa1394330400d934200541ae83850cba194c00b8319062e02140f8808306e20cf42fd8661005a141c006861501d23f1c08640158ca600541af8e550056047200cc0450f521a6200ac653010a198432e802d00220a3c7538361010a1974016801500220034012826f0ca6198426f806b065e268400e831f00f618fc320863902e6048c00c85ed0936106c22a401d810a19740168af30ca619842838003134214fc02e8ea7068e007416e801b15c22d644a58b4f06f22d9a016c4270119007632986610cba141c02e8ea707060214012826d006e000c3008043134214fc00e801b005a055449c89a912be26040cc81b6805b02d471881cf164601245f3401d803a00b40aa85f4805b18c405a8e31164600b2024cfd5009100de3d4803704f501761478e4f0022023202cc65d084e09ea026c06f009901565bf8beb018a12c4632404d856e031464b8d1f03462f5a013c06f020d0086537867f14d9007656b8aa1125a295c540861d09e1005e0108017001e00740134049894618d43d68711009201b457f8b7b18de2eda024ca9f14aa135c53f402d950a291c48e84f114e100ae1338e5303520ce2013c201004d006e28c80030056006c0568001042e0164026867f005a0cac1a18c24805b006c10b8059009a19fc0158003005a02b4024865d0c02162424f851907660154503867b062e1dfc7c383ca80b3194c729404d8a32000400d80ad005a00ac0018059009a2faa02cc32b0686308a026c02b000600b400d80ad009219743008589093e14641d98055140a0d4c21e8317021605741e54049800a0122025c1bb1639006e016802b0006127c27d85190036013429f80010096031432e8cdb0786016409f81af00aa10f4631810907960adc18a82e080b3180410b806b0ca60dfc4b0842b0eb617cc0918e791f8e15442af812c8097012c33f8b7f06562e7a026c01b033200b40158003093e13ec28c80010cba180466d83c30f7a07ec2b686150a8601341278165068e107c02c80c503861b4c73c8e630efe11ac33d813f179d01665c7834316ed013624f804d00b219fc02e83b30656309202ec1b30686015202cc49f00b203541d9405983660d0c5ea404d8a32012c805867f06862dfa00dc02d0056000c002801b0a7e0126024867f16060cac595401b8056000c002801b15ea0cac58a401b800a000c24f802b00b219fc02e801b005a1464000865d068618041e18ae71092)) (q (ReplayFast.packedGroup 5 0xbc009865d006e0c7404e800b0a0e044c30981390e0219840008647068630bc4668c310c36074477386bb0b3216cc6a785ed00be402a01bc0090066005417a8175006900be01d801580660564004800d002a29ac555883f107a0c7404e800b15a6186c01b85070dce19743308ad50c26191c773834d1f86166401740158066003401f831d013a002c28380130226197438086610c26191c0d6801510862b5c773834d0c3a166435a802f8bda1c54023401585ea12ac30d867f108a24bc77385990246353c2f6842b150600542e285d90d6a2b2c38b80c9005d00fe019815900120034530865d0c0200fc3738a6f0cfe29b400c868d14b900fe48c8a431e8e39e43bf814514c900ce004800d006600fc18a800b063626d40278a08807f00b4013804f0073276c18b8b48804f009c52f40338012003401c803b0056002c18d803280771974300801305ea003400d80050a0e0bf408986130e0200ec005831b03e20e141a3838102d60b1c349403b8036141c380801305fa002400682e100020d0c0d24039801200e4535831b138100e60068039063a027418d89c30a0e1c0444a4039935e298418f8a5d14da19fc53786e70e52290a01bc72914a900d600683210022006c015c02b16bd00ce0278a20805b2d5418b89de8057013c5a74027862e0b5a00fc343027e00e41a98d7a801f00ac4d989b5135a187416287248013002411a800d0026197431f86410c72183c30580250bda16dc0ad82c70f7a003c0a7401980060046308865c801308d400680190022002400f80130cba009c0168317006600041a18be7140a25cc4558005003613ec255806f1602141c30987950e6619847738bdd017a13b41dc85d9085100ce5f58a4118a626ac037871c805b002400f8011001a004c013819b0cba00b4000834317ce22ac5dc80050036086c30e8b010a0e044c3098c6d0cc23b9c5be81231a9e10ac2cb8068805b013c5f54027801a19746198bc3131e2344617801b09f600142838613163a198477381230856009c51181571ef5009e0028b1d062e2fd42208c22802308d400680110033149c32e80250ca2193c00b8fdf0c2a00b413d83a91f8e003c00c82a30bd9005e772804102a5004611a803b0642002400f800d002e145c1b3800502de0004009865d042e009430081db017a01f402880e3054217bc2f6803f04d610ac2c68fc703c2053418983d91c920eac008849d00b202ac01a83430066280c5ed8bc9004e3b5c7604035944226345e08c31183a01bc09c86190d2d005e11a803b0642002400f800d03e20e141a383650002005c0cd8343008a19fc01a8037006501165038b0312ea) (ReplayFast.packedGroup 4 0x2c7c02b81990d7a087c75c8c24802324345118a25139606647728c571432035c50e400f929e0cc45b54007801e000416682f5000a0024006832100220c94001814b07ca0e0c0f38015027612940038b5315b20d3423d401593b6007c4f2400f801a002400080050a0a1c045b182cd13be0bd45a5832102720044192800303ce129456e835908f5001e7e083e715c90016000800d000a027418a831b081212cc007891f152e26d412789111546292445c8f3b0daa1d047728006801f0004002809d0f7e12cc204831b00160c5418e800d049e244408982d1002a0b1400781590032186c394805b122e0d34772844718fa29342b38a508033295c0148ad706e63d1a007c00f1389005649089b714963b940214005800200240068a61000a009c52f8a5d1d2a29bc00e8a4303420d4c0b38013802e000a002c0090002003453082cd135e0bd452e83210032228419284a514de079c2fb8a42800300240068013002a000400283150016013c5f94005801a00aa000c015002600cc0ba8009001a12ac00d80050a0e07c432e8661070a19441a3800100420c54005834318e62c12010c00d006a00941b2827103160ea200ac013001200545358315153d00560098015063a027418a8aa1026e181a00ac0130012297c18c8e950041004e019800d002a))) (q (q (ReplayFast.packedGroup 3 0x2b641a1815e801f003c0ab8ae4802b0b341f283250475004e00280110336000416680070012277401c83190686278c0af8012802300040038005001200344a18b55005a2d2c18c801d02722d8456e84b103323b3435e821f1d722d72003c0050002003417a8007063a0274005831b081212cc3df824f1222044c168801103360d0c1628e19069a0d2c4eb8b3b027200c42808b2a802300440ac8139002a00644c78b1d06b2037c61140198c3a0564089852108560bd425880570d761af434d8e790f723dcc42889350032180430986350b1a3b9462b8d4f007a2c4c58b84590391006640283911e4e2c5200ac9911866) (ReplayFast.packedGroup 2 0x3e48589c918ae283c37b8a0c801328245fa8977160a04e425881991d9a1af410f8eb917dd000e0008017000200540098011059a001c00280090006052c09d800f06320c945ad8b490706079c29a83431af5003e00284ff00020054009801103360b340048321003a003c00c8b5101722b8a00cc19b0f46)) (q (ReplayFast.packedGroup 1 0x241a1800f027200444c18c19161e113c1a980df180500461a184b1002224cc772803d160e05245848071028d004609c8343091631cc28083531809) (ReplayFast.packedGroup 0 0x11800d000200140038003063a027418a800b06361024259824f1222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26064 : (runProg 6 (evenMask 217) (s26064,get4 s26064 0) p26064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h64 h78 h86 h88 h90 h92 h96 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u126 (R u96 (R u86 Z1560 86) 96) 126)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u120 (R u86 Z2775 86) 120) 126)
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4069 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4985 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1956,(R Z5682 u102 102),Z1956,Z1956⟩,⟨Z2946,(R (R Z7634 u88 88) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z178,Z4410,Z178,Z178⟩,⟨Z1150,(R Z5112 u78 78),Z1150,Z1150⟩,⟨(R u43 Z2214 43),(R Z6715 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩,⟨⟨Z369,Z4728,Z369,Z369⟩,⟨(R Z1385 u28 28),(R Z5244 u90 90),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2338 45),(R Z6974 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3550⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4844,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1624,Z5521,Z1624,Z1624⟩,⟨(R u113 Z2612 113),Z7266,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4120,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z958,Z5007,Z958,Z958⟩,⟨Z2043,(R Z5726 u102 102),Z2043,Z2043⟩,⟨(R u107 Z3033 107),(R Z7773 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z218,(R Z4451 u90 90),Z218,Z218⟩,⟨Z1186,(R Z5135 u78 78),Z1186,Z1186⟩,⟨(R u43 Z2244 43),(R Z6781 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3357⟩,⟨⟨(R Z404 u88 88),(R Z4757 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u92 (R Z1463 u90 90) 92),Z5279,(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R Z2482 u128 128),(R (R Z7059 u16 16) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3595⟩,⟨⟨(R u45 Z634 45),Z4888,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1778 u102 102),Z5567,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2670,(R Z7324 u16 16),Z2670,Z2670⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4178 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,Z5055,Z999,Z999⟩,⟨Z2080,(R Z5823 u102 102),Z2080,Z2080⟩,(R u92 Z3094 92)⟩,⟨⟨Z306,Z4504,Z306,Z306⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R Z5169 u78 78) u102 102),(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨(R u107 Z2276 107),(R Z6848 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3436⟩,⟨⟨Z479,(R Z4786 u90 90),Z479,Z479⟩,⟨(R Z1517 u94 94),Z5331,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2511 113),(R Z7139 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3653⟩,⟨⟨(R Z747 u16 16),(R Z4916 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1838,(R Z5603 u90 90),Z1838,Z1838⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7399 u88 88),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4244,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1064 u22 22),(R Z5077 u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6069,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u126 (R (R Z3208 u94 94) u118 118) 126) u128 128)⟩,⟨⟨Z344,(R Z4624 u102 102),Z344,Z344⟩,⟨Z1316,Z5203,Z1316,Z1316⟩,⟨(R u109 Z2315 109),Z6893,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3491⟩,⟨⟨(R u107 Z542 107),Z4823,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u96 Z1601 96),Z5370,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u49 Z2531 49),Z7191,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3712⟩,⟨⟨Z810,Z4946,Z810,Z810⟩,⟨Z1880,(R Z5638 u90 90),Z1880,Z1880⟩,⟨(R u120 Z2823 120),(R Z7507 u88 88),(R u120 Z2823 120),(R u120 Z2823 120)⟩,(R Z4000 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4076,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z905 u22 22),Z4991,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1965,Z5688,Z1965,Z1965⟩,⟨(R Z2968 u62 62),(R (R Z7653 u88 88) u94 94),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z186,(R Z4422 u90 90),Z186,Z186⟩,⟨Z1154,(R (R Z5118 u78 78) u90 90),Z1154,Z1154⟩,⟨(R u43 Z2224 43),(R Z6739 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3318⟩,⟨⟨(R Z377 u16 16),(R Z4738 u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 Z1394 92),(R Z5250 u102 102),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7004 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3560⟩,⟨⟨(R u92 Z603 92),Z4852,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5531,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2617 113),Z7290,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩⟩,⟨⟨⟨Z35,(R (R Z4138 u78 78) u90 90),Z35,Z35⟩,⟨Z981,Z5024,Z981,Z981⟩,⟨Z2048,Z5738,Z2048,Z2048⟩,⟨(R u107 Z3042 107),(R (R Z7783 u94 94) u118 118),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4459 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1190,(R Z5142 u78 78),Z1190,Z1190⟩,⟨(R u43 Z2248 43),(R Z6794 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3373⟩,⟨⟨(R u65 Z440 65),(R Z4762 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1470,(R Z5289 u102 102),Z1470,Z1470⟩,⟨(R u49 Z2490 49),(R Z7073 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3601⟩,⟨⟨(R u109 Z663 109),Z4895,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1784,Z5576,Z1784,Z1784⟩,⟨Z2678,(R (R Z7337 u16 16) u88 88),Z2678,Z2678⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4202 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1008,(R Z5061 u78 78),Z1008,Z1008⟩,⟨Z2084,Z5840,Z2084,Z2084⟩,(R u45 Z3117 45)⟩,⟨⟨Z310,Z4528,Z310,Z310⟩,⟨Z1279,(R Z5175 u78 78),Z1279,Z1279⟩,⟨(R u45 Z2299 45),(R (R Z6852 u94 94) u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3452⟩,⟨⟨(R Z507 u78 78),Z4793,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1583,(R Z5340 u90 90),Z1583,Z1583⟩,⟨(R u113 Z2515 113),Z7146,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3672⟩,⟨⟨Z752,Z4925,Z752,Z752⟩,⟨Z1844,(R Z5620 u90 90),Z1844,Z1844⟩,⟨(R Z2809 u56 56),(R Z7429 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3884⟩⟩,⟨⟨⟨Z141,Z4304,Z141,Z141⟩,⟨(R u86 Z1071 86),(R Z5082 u78 78),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z2177,(R Z6172 u16 16),Z2177,Z2177⟩,(R u64 Z3213 64)⟩,⟨⟨Z349,(R Z4640 u102 102),Z349,Z349⟩,⟨Z1326,Z5223,Z1326,Z1326⟩,⟨(R u109 Z2323 109),(R Z6908 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3500⟩,⟨⟨(R u107 Z551 107),(R Z4829 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1605 96),(R Z5394 u102 102),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2552 113),Z7216,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3718⟩,⟨⟨(R u96 Z820 96),Z4967,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨Z1885,(R Z5646 u90 90),Z1885,Z1885⟩,⟨Z2839,Z7520,Z2839,Z2839⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4092 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z921 86),Z4996,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z2017,Z5695,Z2017,Z2017⟩,⟨(R u126 Z2984 126),(R (R Z7657 u88 88) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z191,(R (R Z4440 u90 90) u102 102),Z191,Z191⟩,⟨Z1158,(R (R Z5122 u78 78) u90 90),Z1158,Z1158⟩,⟨(R u107 Z2230 107),(R Z6755 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3325⟩,⟨⟨Z383,Z4745,Z383,Z383⟩,⟨Z1399,Z5257,Z1399,Z1399⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7010,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3572⟩,⟨⟨(R u92 Z610 92),Z4858,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1731,Z5536,Z1731,Z1731⟩,⟨(R Z2650 u56 56),(R Z7299 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4148 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,(R Z5033 u102 102),Z986,Z986⟩,⟨Z2053,Z5746,Z2053,Z2053⟩,(R u64 Z3057 64)⟩,⟨⟨Z262,Z4472,Z262,Z262⟩,⟨Z1194,(R (R Z5157 u78 78) u102 102),Z1194,Z1194⟩,⟨(R u43 Z2252 43),(R Z6809 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3399⟩,⟨⟨Z465,(R Z4771 u90 90),Z465,Z465⟩,⟨Z1489,Z5298,Z1489,Z1489⟩,⟨(R u49 Z2499 49),Z7099,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3633⟩,⟨⟨(R Z692 u16 16),(R Z4907 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1807,(R Z5589 u90 90),Z1807,Z1807⟩,⟨(R u49 Z2693 49),(R Z7351 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4210,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1024 92),(R Z5066 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u120 Z2094 120),Z5861,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z328,Z4544,Z328,Z328⟩,⟨(R Z1302 u90 90),(R Z5182 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 Z2307 45),Z6860,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3460⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4813 u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1587,(R Z5349 u90 90),Z1587,Z1587⟩,⟨(R u113 Z2521 113),(R Z7174 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3682⟩,⟨⟨Z767,Z4931,Z767,Z767⟩,⟨Z1856,(R (R Z5626 u90 90) u102 102),Z1856,Z1856⟩,⟨(R u120 Z2815 120),(R Z7455 u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3889⟩⟩,⟨⟨⟨Z159,Z4376,Z159,Z159⟩,⟨Z1094,(R (R Z5102 u78 78) u90 90),Z1094,Z1094⟩,⟨Z2202,(R Z6261 u16 16),Z2202,Z2202⟩,Z3252⟩,⟨⟨Z353,Z4664,Z353,Z353⟩,⟨(R Z1330 u28 28),Z5234,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2327 109),(R (R Z6920 u16 16) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3519⟩,⟨⟨(R u107 Z558 107),(R Z4833 u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1610,Z5407,Z1610,Z1610⟩,⟨Z2575,(R Z7233 u88 88),Z2575,Z2575⟩,Z3724⟩,⟨⟨(R Z825 u78 78),Z4974,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1889,Z5657,Z1889,Z1889⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7534 u94 94),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z5003,Z941,Z941⟩,⟨Z2022,Z5706,Z2022,Z2022⟩,⟨(R u43 Z3005 43),(R Z7697 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4447 u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1164,(R Z5129 u78 78),Z1164,Z1164⟩,⟨(R u107 Z2240 107),(R (R Z6770 u16 16) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3337⟩,⟨⟨Z394,(R Z4752 u78 78),Z394,Z394⟩,⟨(R u96 (R u92 Z1446 92) 96),Z5262,(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,⟨Z2435,Z7045,Z2435,Z2435⟩,Z3579⟩,⟨⟨(R u45 Z622 45),(R Z4878 u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1754,(R Z5560 u102 102),Z1754,Z1754⟩,⟨(R u120 Z2661 120),(R Z7312 u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4166 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z5044,Z992,Z992⟩,⟨Z2060,Z5802,Z2060,Z2060⟩,(R u92 Z3082 92)⟩,⟨⟨(R u86 Z285 86),Z4489,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R (R Z1223 u22 22) u32 32) u56 56),(R Z5164 u78 78),(R (R (R Z1223 u22 22) u32 32) u56 56),(R (R (R Z1223 u22 22) u32 32) u56 56)⟩,⟨(R u107 Z2272 107),(R Z6823 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3417⟩,⟨⟨Z471,Z4779,Z471,Z471⟩,⟨(R Z1513 u94 94),Z5306,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2507 113),(R Z7115 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨Z696,(R Z4912 u78 78),Z696,Z696⟩,⟨(R u107 Z1827 107),(R Z5595 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2725 113),(R Z7371 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4228,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1035 92),(R Z5072 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6008,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z333,Z4600,Z333,Z333⟩,⟨Z1312,(R Z5195 u90 90),Z1312,Z1312⟩,⟨(R u45 Z2311 45),Z6871,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3465⟩,⟨⟨(R u43 Z522 43),(R Z4818 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1591,Z5358,Z1591,Z1591⟩,⟨(R u49 Z2527 49),(R (R Z7179 u16 16) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3688⟩,⟨⟨Z775,Z4938,Z775,Z775⟩,⟨Z1869,(R Z5632 u90 90),Z1869,Z1869⟩,⟨(R u120 Z2819 120),(R Z7459 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩,Z3984⟩⟩,⟨⟨⟨Z165,(R Z4392 u102 102),Z165,Z165⟩,⟨(R (R (R (R u86 Z1145 86) u88 88) u94 94) u118 118),(R (R Z5107 u78 78) u102 102),(R (R (R (R u86 Z1145 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1145 86) u88 88) u94 94) u118 118)⟩,⟨Z2206,(R Z6461 u88 88),Z2206,Z2206⟩,(R Z3261 u128 128)⟩,⟨⟨Z359,Z4684,Z359,Z359⟩,⟨(R Z1381 u28 28),(R (R Z5239 u90 90) u102 102),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2331 45),(R Z6926 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3545⟩,⟨⟨(R Z587 u16 16),Z4840,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1614,(R Z5515 u90 90),Z1614,Z1614⟩,⟨(R u113 Z2602 113),Z7246,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4980 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1930 109),Z5674,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2921 113),(R (R Z7569 u88 88) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4070 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,(R Z4986 u90 90),Z883,Z883⟩,⟨Z1959,(R Z5684 u102 102),Z1959,Z1959⟩,⟨Z2956,(R Z7640 u88 88),Z2956,Z2956⟩⟩,⟨⟨Z179,Z4412,Z179,Z179⟩,⟨Z1151,(R Z5114 u78 78),Z1151,Z1151⟩,⟨(R u43 Z2216 43),(R Z6722 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 (R (R (R Z3288 u32 32) u56 56) u62 62) 64)⟩,⟨⟨Z372,(R Z4733 u78 78),Z372,Z372⟩,⟨(R u92 Z1387 92),(R Z5246 u90 90),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2356 109),(R Z7001 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3553⟩,⟨⟨(R u92 Z594 92),Z4846,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u96 (R u92 Z1657 92) 96),Z5526,(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨(R u113 Z2613 113),Z7269,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4124 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z959,Z5009,Z959,Z959⟩,⟨Z2044,(R Z5729 u102 102),Z2044,Z2044⟩,⟨(R u107 Z3035 107),(R Z7776 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4452 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,(R Z5137 u78 78),Z1187,Z1187⟩,⟨(R u43 Z2245 43),(R Z6784 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3359⟩,⟨⟨(R Z405 u88 88),(R Z4759 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1466,Z5282,Z1466,Z1466⟩,⟨(R Z2484 u128 128),(R Z7060 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3596⟩,⟨⟨(R u109 Z657 109),Z4889,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1779 u102 102),Z5569,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2671 120),(R (R (R Z7334 u16 16) u88 88) u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4180 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1001,(R Z5057 u78 78),Z1001,Z1001⟩,⟨(R u120 Z2081 120),(R Z5825 u102 102),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u92 Z3098 92)⟩,⟨⟨Z307,Z4512,Z307,Z307⟩,⟨Z1254,(R (R Z5171 u78 78) u102 102),Z1254,Z1254⟩,⟨(R u107 Z2277 107),(R Z6849 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3437⟩,⟨⟨Z484,Z4788,Z484,Z484⟩,⟨Z1525,(R Z5332 u102 102),Z1525,Z1525⟩,⟨(R u113 Z2512 113),(R Z7140 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3654⟩,⟨⟨(R Z748 u16 16),(R Z4918 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1840,(R Z5605 u90 90),Z1840,Z1840⟩,⟨(R (R (R Z2760 u22 22) u56 56) u62 62),(R Z7402 u94 94),(R (R (R Z2760 u22 22) u56 56) u62 62),(R (R (R Z2760 u22 22) u56 56) u62 62)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4252,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1065 u22 22),(R Z5079 u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2155,Z6137,Z2155,Z2155⟩,(R u126 (R (R Z3209 u94 94) u118 118) 126)⟩,⟨⟨Z346,(R Z4626 u102 102),Z346,Z346⟩,⟨Z1317,Z5205,Z1317,Z1317⟩,⟨(R u109 Z2316 109),Z6895,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3495⟩,⟨⟨(R u107 Z545 107),Z4825,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u96 Z1602 96),Z5372,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2532 49),(R Z7193 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3713⟩,⟨⟨(R u96 Z811 96),Z4949,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1882,(R Z5640 u90 90),Z1882,Z1882⟩,⟨Z2828,(R Z7509 u88 88),Z2828,Z2828⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4078,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z906 u22 22),Z4993,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1996,Z5690,Z1996,Z1996⟩,⟨(R u126 Z2973 126),(R (R Z7654 u88 88) u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z188,(R Z4424 u90 90),Z188,Z188⟩,⟨Z1155,(R (R (R Z5119 u78 78) u90 90) u102 102),Z1155,Z1155⟩,⟨(R u43 Z2225 43),Z6742,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3321⟩,⟨⟨(R Z378 u16 16),Z4739,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 Z1395 92),Z5252,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7005 u94 94) u118 118),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3566⟩,⟨⟨(R u92 Z605 92),Z4853,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5533,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,(R (R Z7295 u16 16) u88 88),Z2626,Z2626⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4140 u78 78) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z983,Z5026,Z983,Z983⟩,⟨Z2049,Z5740,Z2049,Z2049⟩,⟨(R u107 Z3044 107),(R (R Z7787 u94 94) u118 118),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z247,(R Z4460 u90 90),Z247,Z247⟩,⟨Z1191,(R Z5143 u78 78),Z1191,Z1191⟩,⟨(R u43 Z2249 43),(R Z6797 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3392⟩,⟨⟨Z455,(R Z4763 u78 78),Z455,Z455⟩,⟨Z1471,(R Z5291 u102 102),Z1471,Z1471⟩,⟨(R u49 Z2491 49),(R Z7086 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3613⟩,⟨⟨(R u109 Z664 109),Z4902,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u43 Z1789 43),Z5578,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2681,(R (R Z7338 u16 16) u88 88),Z2681,Z2681⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4204 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1017 92),(R Z5062 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u120 Z2085 120),Z5842,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u45 Z3121 45)⟩,⟨⟨Z314,Z4532,Z314,Z314⟩,⟨Z1293,(R Z5177 u78 78),Z1293,Z1293⟩,⟨(R u45 Z2300 45),(R Z6853 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3454⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4794,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1584,(R Z5341 u90 90),Z1584,Z1584⟩,⟨(R u113 Z2516 113),Z7149,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3674⟩,⟨⟨Z755,Z4926,Z755,Z755⟩,⟨Z1847,(R Z5622 u90 90),Z1847,Z1847⟩,⟨(R Z2810 u56 56),(R Z7435 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3885⟩⟩,⟨⟨⟨Z146,Z4312,Z146,Z146⟩,⟨(R u86 Z1072 86),(R Z5083 u78 78),(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z2178,(R Z6197 u94 94),Z2178,Z2178⟩,(R u64 Z3216 64)⟩,⟨⟨Z350,(R Z4648 u102 102),Z350,Z350⟩,⟨Z1327,Z5224,Z1327,Z1327⟩,⟨(R u109 Z2324 109),Z6909,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3501⟩,⟨⟨(R u107 Z554 107),(R (R Z4830 u90 90) u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 Z1606 96),(R Z5396 u102 102),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2556 113),(R Z7227 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩,⟨⟨Z821,Z4968,Z821,Z821⟩,⟨Z1886,(R Z5651 u90 90),Z1886,Z1886⟩,⟨(R u120 Z2872 120),(R Z7531 u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R Z4020 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4096,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z922 86),Z4997,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z2018,Z5697,Z2018,Z2018⟩,⟨(R u126 Z2989 126),(R (R Z7658 u88 88) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z192,(R Z4444 u90 90),Z192,Z192⟩,⟨Z1160,(R (R Z5124 u78 78) u90 90),Z1160,Z1160⟩,⟨(R u107 Z2234 107),Z6756,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3327⟩,⟨⟨Z388,Z4748,Z388,Z388⟩,⟨Z1412,Z5259,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7016,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3574⟩,⟨⟨(R u92 Z611 92),Z4870,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1742,Z5537,Z1742,Z1742⟩,⟨(R Z2651 u56 56),(R Z7305 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4156 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z988,(R Z5035 u102 102),Z988,Z988⟩,⟨Z2054,Z5751,Z2054,Z2054⟩,(R u64 Z3063 64)⟩,⟨⟨(R Z270 u22 22),Z4480,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1198 u88 88),(R Z5159 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u107 Z2269 107),Z6812,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3403⟩,⟨⟨Z466,Z4772,Z466,Z466⟩,⟨Z1490,Z5300,Z1490,Z1490⟩,⟨(R u49 Z2503 49),Z7104,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3635⟩,⟨⟨(R Z693 u16 16),(R (R Z4908 u78 78) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5591 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2694 49),(R (R Z7364 u16 16) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4212,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1029 92),(R Z5067 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u120 Z2095 120),Z5867,(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z329,Z4552,Z329,Z329⟩,⟨(R Z1304 u90 90),(R Z5184 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2308 45),Z6863,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3462⟩,⟨⟨Z512,Z4814,Z512,Z512⟩,⟨Z1588,(R Z5351 u90 90),Z1588,Z1588⟩,⟨Z2522,(R Z7175 u16 16),Z2522,Z2522⟩,Z3683⟩,⟨⟨Z772,Z4932,Z772,Z772⟩,⟨Z1858,(R (R Z5627 u90 90) u102 102),Z1858,Z1858⟩,⟨(R u120 Z2816 120),(R Z7456 u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩,Z3890⟩⟩,⟨⟨⟨Z160,Z4378,Z160,Z160⟩,⟨(R u86 Z1127 86),(R Z5103 u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2203,(R Z6263 u16 16),Z2203,Z2203⟩,Z3255⟩,⟨⟨Z354,Z4672,Z354,Z354⟩,⟨(R Z1331 u28 28),(R Z5235 u90 90),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u109 Z2328 109),(R Z6921 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3521⟩,⟨⟨Z559,(R Z4835 u90 90),Z559,Z559⟩,⟨Z1611,Z5409,Z1611,Z1611⟩,⟨(R u49 Z2578 49),(R Z7236 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4976,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1890,Z5658,Z1890,Z1890⟩,⟨(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128),(R (R Z7535 u94 94) u118 118),(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u118 118) 120) u128 128)⟩,(R Z4049 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4109,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z953,(R Z5004 u102 102),Z953,Z953⟩,⟨Z2028,Z5719,Z2028,Z2028⟩,⟨(R u43 Z3009 43),(R Z7703 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4448 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1166,(R (R Z5130 u78 78) u102 102),Z1166,Z1166⟩,⟨(R u107 Z2241 107),(R Z6771 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3339⟩,⟨⟨Z397,(R Z4754 u78 78),Z397,Z397⟩,⟨(R u96 (R u92 Z1456 92) 96),Z5263,(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R Z2457 u16 16),(R Z7054 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3589⟩,⟨⟨(R u45 Z628 45),(R Z4880 u102 102),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1756,(R Z5561 u102 102),Z1756,Z1756⟩,⟨Z2664,(R Z7314 u16 16),Z2664,Z2664⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4168 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z5046,Z993,Z993⟩,⟨Z2062,Z5804,Z2062,Z2062⟩,(R u92 Z3087 92)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4491,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R Z5165 u78 78) u102 102),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R u107 Z2273 107),(R Z6824 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3432⟩,⟨⟨Z472,Z4781,Z472,Z472⟩,⟨(R Z1514 u94 94),Z5311,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2508 113),Z7125,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩,⟨⟨(R Z697 u16 16),(R (R Z4913 u78 78) u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u107 Z1828 107),(R Z5597 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2726 113),(R Z7372 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4230,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),(R Z5074 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6037 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u126 (R Z3205 u118 118) 126) u128 128)⟩,⟨⟨Z334,Z4604,Z334,Z334⟩,⟨Z1313,Z5196,Z1313,Z1313⟩,⟨(R u45 Z2312 45),Z6872,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3467⟩,⟨⟨(R u43 Z528 43),Z4819,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1592,Z5362,Z1592,Z1592⟩,⟨(R u49 Z2528 49),(R Z7180 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3707⟩,⟨⟨Z776,(R Z4939 u90 90),Z776,Z776⟩,⟨Z1874,(R Z5633 u90 90),Z1874,Z1874⟩,⟨(R u120 Z2820 120),(R Z7492 u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3988⟩⟩,⟨⟨⟨Z172,Z4400,Z172,Z172⟩,⟨(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118),(R Z5108 u78 78),(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1147 86) u88 88) u94 94) u118 118)⟩,⟨(R u43 Z2211 43),(R Z6463 u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R Z3262 u128 128)⟩,⟨⟨Z363,Z4692,Z363,Z363⟩,⟨(R Z1382 u28 28),(R Z5240 u90 90),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2333 45),(R Z6950 u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3546⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4841 u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1615,(R Z5516 u90 90),Z1615,Z1615⟩,⟨(R u113 Z2603 113),(R Z7257 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3741⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4982 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1931 109),Z5675,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2928 113),(R Z7600 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4071 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,(R Z4988 u90 90),Z898,Z898⟩,⟨Z1961,(R Z5686 u102 102),Z1961,Z1961⟩,⟨Z2962,(R Z7641 u88 88),Z2962,Z2962⟩⟩,⟨⟨Z183,Z4418,Z183,Z183⟩,⟨Z1152,(R (R Z5115 u78 78) u90 90),Z1152,Z1152⟩,⟨(R u43 Z2218 43),Z6725,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩,⟨⟨(R Z374 u16 16),Z4734,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u92 Z1388 92),Z5247,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7002 u94 94),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3557⟩,⟨⟨(R u92 Z597 92),Z4848,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128),Z5527,(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1675 u88 88) u94 94) 96) u128 128)⟩,⟨(R u113 Z2614 113),Z7270,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4128 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5011,Z969,Z969⟩,⟨Z2046,(R Z5731 u102 102),Z2046,Z2046⟩,⟨(R u107 Z3037 107),(R Z7777 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4457 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1188,(R Z5139 u78 78),Z1188,Z1188⟩,⟨(R u43 Z2246 43),Z6787,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3366⟩,⟨⟨(R u1 Z414 1),(R (R Z4760 u78 78) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1467,(R Z5286 u102 102),Z1467,Z1467⟩,⟨(R Z2485 u128 128),(R Z7062 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3598⟩,⟨⟨(R u109 Z659 109),Z4891,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1780 u102 102),Z5572,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 Z2672 120),(R (R Z7335 u16 16) u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4188 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,(R Z5059 u78 78),Z1002,Z1002⟩,⟨Z2082,(R Z5827 u102 102),Z2082,Z2082⟩,(R Z3099 u128 128)⟩,⟨⟨Z308,Z4520,Z308,Z308⟩,⟨Z1255,(R Z5172 u78 78),Z1255,Z1255⟩,⟨(R u107 Z2278 107),(R Z6850 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3439⟩,⟨⟨Z489,(R Z4791 u102 102),Z489,Z489⟩,⟨(R (R (R Z1541 u22 22) u32 32) u62 62),Z5335,(R (R (R Z1541 u22 22) u32 32) u62 62),(R (R (R Z1541 u22 22) u32 32) u62 62)⟩,⟨(R u113 Z2513 113),(R (R Z7141 u94 94) u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3656⟩,⟨⟨(R Z749 u16 16),(R Z4920 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1841,(R Z5607 u90 90),Z1841,Z1841⟩,⟨Z2787,Z7406,Z2787,Z2787⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4264 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1067 u22 22),(R (R Z5080 u78 78) u102 102),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2175,(R Z6169 u16 16),Z2175,Z2175⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩,⟨⟨Z347,(R Z4628 u102 102),Z347,Z347⟩,⟨Z1324,Z5207,Z1324,Z1324⟩,⟨(R u109 Z2317 109),Z6898,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3496⟩,⟨⟨(R u107 Z547 107),(R Z4826 u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u96 Z1603 96),Z5384,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2550 113),Z7200,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3715⟩,⟨⟨Z812,Z4951,Z812,Z812⟩,⟨Z1883,(R Z5642 u90 90),Z1883,Z1883⟩,⟨Z2831,(R Z7513 u94 94),Z2831,Z2831⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z907,(R Z4994 u102 102),Z907,Z907⟩,⟨Z2008,Z5692,Z2008,Z2008⟩,⟨(R u126 Z2978 126),(R (R Z7655 u88 88) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z189,(R Z4428 u90 90),Z189,Z189⟩,⟨Z1156,(R (R Z5120 u78 78) u90 90),Z1156,Z1156⟩,⟨(R u107 Z2228 107),(R Z6748 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3322⟩,⟨⟨(R Z379 u16 16),Z4740,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1397,Z5253,Z1397,Z1397⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7006 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3569⟩,⟨⟨(R u92 Z607 92),Z4854,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5534 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,(R Z7296 u16 16),Z2628,Z2628⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4142 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,(R Z5030 u102 102),Z984,Z984⟩,⟨Z2050,Z5742,Z2050,Z2050⟩,⟨Z3047,(R Z7789 u94 94),Z3047,Z3047⟩⟩,⟨⟨Z249,(R Z4466 u90 90),Z249,Z249⟩,⟨Z1192,(R Z5145 u78 78),Z1192,Z1192⟩,⟨(R u43 Z2250 43),Z6800,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3394⟩,⟨⟨Z459,(R Z4765 u78 78),Z459,Z459⟩,⟨Z1472,Z5292,Z1472,Z1472⟩,⟨(R u49 Z2492 49),Z7092,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3620⟩,⟨⟨(R Z665 u78 78),(R Z4904 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u43 Z1801 43),Z5580,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2682 49),(R (R Z7340 u16 16) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4206,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,(R Z5064 u78 78),Z1019,Z1019⟩,⟨(R u120 Z2092 120),Z5854,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z317,Z4536,Z317,Z317⟩,⟨Z1299,(R Z5178 u78 78),Z1299,Z1299⟩,⟨(R u45 Z2301 45),(R Z6854 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3456⟩,⟨⟨(R Z509 u90 90),Z4796,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1585,(R Z5346 u90 90),Z1585,Z1585⟩,⟨(R u113 Z2518 113),Z7152,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3675⟩,⟨⟨Z758,Z4928,Z758,Z758⟩,⟨Z1850,(R Z5624 u90 90),Z1850,Z1850⟩,⟨(R Z2811 u56 56),Z7442,(R Z2811 u56 56),(R Z2811 u56 56)⟩,Z3886⟩⟩,⟨⟨⟨Z152,(R Z4370 u90 90),Z152,Z152⟩,⟨(R u86 Z1076 86),(R Z5085 u78 78),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z2179,(R (R Z6245 u16 16) u88 88),Z2179,Z2179⟩,(R u64 Z3220 64)⟩,⟨⟨Z351,Z4652,Z351,Z351⟩,⟨(R Z1328 u28 28),Z5230,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2325 109),Z6911,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨(R u107 Z556 107),(R Z4831 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 Z1607 96),Z5403,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2557 113),(R (R Z7229 u88 88) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3721⟩,⟨⟨(R u96 Z822 96),Z4970,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1887,Z5654,Z1887,Z1887⟩,⟨(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128),(R Z7532 u94 94),(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2888 u88 88) u118 118) 120) u128 128)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z933 u90 90),Z4999,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2020,Z5699,Z2020,Z2020⟩,⟨(R Z2996 u90 90),(R Z7661 u88 88),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z193,(R Z4445 u90 90),Z193,Z193⟩,⟨Z1161,(R (R Z5126 u78 78) u90 90),Z1161,Z1161⟩,⟨(R u107 Z2238 107),Z6758,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3328⟩,⟨⟨Z390,Z4750,Z390,Z390⟩,⟨(R u96 (R u92 Z1444 92) 96),(R Z5260 u102 102),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7024,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3575⟩,⟨⟨Z613,Z4873,Z613,Z613⟩,⟨Z1744,Z5539,Z1744,Z1744⟩,⟨(R u120 Z2659 120),(R (R Z7308 u16 16) u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4160 u78 78) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z5036,Z989,Z989⟩,⟨Z2056,(R Z5790 u102 102),Z2056,Z2056⟩,(R Z3076 u28 28)⟩,⟨⟨(R Z272 u22 22),(R Z4484 u102 102),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1199 u88 88),(R Z5160 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u107 Z2270 107),(R (R Z6820 u88 88) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3412⟩,⟨⟨Z469,Z4773,Z469,Z469⟩,⟨Z1492,Z5302,Z1492,Z1492⟩,⟨(R u49 Z2505 49),(R (R Z7109 u88 88) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3637⟩,⟨⟨(R Z694 u16 16),(R Z4909 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5592 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2718 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4220,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1030 92),(R Z5068 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R Z2097 u102 102),Z5997,(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u109 Z3143 109)⟩,⟨⟨Z331,(R Z4592 u102 102),Z331,Z331⟩,⟨(R Z1305 u90 90),(R Z5186 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2309 45),Z6869,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3463⟩,⟨⟨(R u43 Z516 43),Z4815,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1589,Z5352,Z1589,Z1589⟩,⟨(R u49 Z2523 49),(R (R Z7176 u16 16) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3684⟩,⟨⟨Z773,Z4934,Z773,Z773⟩,⟨Z1859,(R (R Z5629 u90 90) u102 102),Z1859,Z1859⟩,⟨(R u120 Z2817 120),(R (R Z7457 u94 94) u118 118),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3976⟩⟩,⟨⟨⟨Z161,Z4380,Z161,Z161⟩,⟨(R (R (R u86 Z1142 86) u88 88) u94 94),(R Z5104 u78 78),(R (R (R u86 Z1142 86) u88 88) u94 94),(R (R (R u86 Z1142 86) u88 88) u94 94)⟩,⟨Z2204,(R (R Z6458 u88 88) u94 94),Z2204,Z2204⟩,(R Z3258 u128 128)⟩,⟨⟨Z356,Z4676,Z356,Z356⟩,⟨Z1360,(R Z5236 u90 90),Z1360,Z1360⟩,⟨Z2329,(R (R Z6923 u16 16) u94 94),Z2329,Z2329⟩,Z3522⟩,⟨⟨Z565,(R Z4837 u90 90),Z565,Z565⟩,⟨Z1612,(R Z5509 u90 90),Z1612,Z1612⟩,⟨(R u49 Z2579 49),(R Z7239 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4978,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1892 45),Z5660,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2893,(R Z7536 u94 94),Z2893,Z2893⟩,(R Z4051 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4111,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z954,Z5005,Z954,Z954⟩,⟨Z2032,Z5720,Z2032,Z2032⟩,⟨(R u43 Z3018 43),(R Z7770 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4449 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,(R Z5132 u78 78),Z1167,Z1167⟩,⟨Z2242,(R Z6772 u16 16),Z2242,Z2242⟩,Z3351⟩,⟨⟨(R Z400 u88 88),(R (R Z4755 u78 78) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u96 (R u92 Z1457 92) 96),Z5265,(R u96 (R u92 Z1457 92) 96),(R u96 (R u92 Z1457 92) 96)⟩,⟨Z2476,(R Z7055 u16 16),Z2476,Z2476⟩,Z3591⟩,⟨⟨(R u45 Z631 45),(R Z4882 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1771,(R Z5563 u102 102),Z1771,Z1771⟩,⟨(R u120 Z2666 120),(R Z7317 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4170 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z995,Z5048,Z995,Z995⟩,⟨Z2064,Z5806,Z2064,Z2064⟩,Z3092⟩,⟨⟨Z300,Z4492,Z300,Z300⟩,⟨(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R Z5166 u78 78) u102 102),(R (R (R Z1225 u22 22) u32 32) u56 56),(R (R (R Z1225 u22 22) u32 32) u56 56)⟩,⟨(R u107 Z2274 107),(R Z6830 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3433⟩,⟨⟨Z475,Z4783,Z475,Z475⟩,⟨(R Z1515 u94 94),Z5328,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2509 113),(R Z7137 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3651⟩,⟨⟨Z724,(R Z4914 u78 78),Z724,Z724⟩,⟨Z1833,(R Z5601 u90 90),Z1833,Z1833⟩,⟨(R (R (R Z2756 u22 22) u56 56) u62 62),(R Z7374 u16 16),(R (R (R Z2756 u22 22) u56 56) u62 62),(R (R (R Z2756 u22 22) u56 56) u62 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4232,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,(R (R Z5075 u78 78) u90 90),Z1042,Z1042⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6040 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u126 (R (R Z3206 u94 94) u118 118) 126) u128 128)⟩,⟨⟨Z335,Z4612,Z335,Z335⟩,⟨Z1314,Z5197,Z1314,Z1314⟩,⟨(R u109 Z2313 109),(R Z6885 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3488⟩,⟨⟨(R u43 Z531 43),Z4820,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 Z1599 96),(R Z5365 u102 102),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2529 49),(R Z7181 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3708⟩,⟨⟨Z808,Z4940,Z808,Z808⟩,⟨Z1875,(R Z5635 u90 90),Z1875,Z1875⟩,⟨(R u120 Z2821 120),(R (R Z7503 u88 88) u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩,Z3996⟩⟩,⟨⟨⟨Z176,Z4402,Z176,Z176⟩,⟨Z1148,(R Z5109 u78 78),Z1148,Z1148⟩,⟨(R u43 Z2212 43),Z6501,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3263⟩,⟨⟨Z365,Z4700,Z365,Z365⟩,⟨(R Z1383 u28 28),(R Z5241 u90 90),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2334 45),Z6951,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3547⟩,⟨⟨(R Z589 u28 28),Z4842,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1616,(R Z5518 u90 90),Z1616,Z1616⟩,⟨(R u113 Z2604 113),(R Z7260 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4983 u90 90) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1950,Z5677,Z1950,Z1950⟩,⟨(R u113 Z2934 113),(R Z7602 u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4072 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z904 u22 22),(R Z4990 u90 90),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1962,Z5687,Z1962,Z1962⟩,⟨Z2966,(R (R Z7652 u88 88) u94 94),Z2966,Z2966⟩⟩,⟨⟨Z185,Z4420,Z185,Z185⟩,⟨Z1153,(R (R Z5116 u78 78) u90 90),Z1153,Z1153⟩,⟨(R u43 Z2223 43),(R Z6732 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3317⟩,⟨⟨(R Z375 u16 16),Z4737,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1391 92),Z5249,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7003 u94 94),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3559⟩,⟨⟨(R u92 Z599 92),Z4850,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5529,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),Z7272,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4136 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,Z5023,Z980,Z980⟩,⟨Z2047,Z5732,Z2047,Z2047⟩,⟨(R u107 Z3041 107),(R (R Z7778 u94 94) u118 118),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4458 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1189,(R Z5141 u78 78),Z1189,Z1189⟩,⟨(R u43 Z2247 43),Z6788,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3372⟩,⟨⟨Z429,(R Z4761 u78 78),Z429,Z429⟩,⟨Z1468,(R Z5287 u102 102),Z1468,Z1468⟩,⟨(R Z2486 u128 128),(R Z7065 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3599⟩,⟨⟨(R u109 Z660 109),Z4893,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1782 u102 102),Z5574,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2673 120),(R (R Z7336 u16 16) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4200,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,(R (R Z5060 u78 78) u90 90),Z1005,Z1005⟩,⟨(R u120 Z2083 120),Z5838,(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z3105⟩,⟨⟨Z309,(R Z4524 u102 102),Z309,Z309⟩,⟨Z1275,(R Z5173 u78 78),Z1275,Z1275⟩,⟨(R u45 Z2297 45),(R Z6851 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3451⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4792,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1572,Z5339,Z1572,Z1572⟩,⟨(R u113 Z2514 113),(R Z7142 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3671⟩,⟨⟨Z750,(R Z4924 u90 90),Z750,Z750⟩,⟨Z1843,(R Z5619 u90 90),Z1843,Z1843⟩,⟨Z2807,(R (R Z7425 u88 88) u94 94),Z2807,Z2807⟩,Z3883⟩⟩,⟨⟨⟨Z139,Z4288,Z139,Z139⟩,⟨(R u86 Z1070 86),(R Z5081 u78 78),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z2176,(R Z6171 u16 16),Z2176,Z2176⟩,Z3211⟩,⟨⟨Z348,(R Z4632 u102 102),Z348,Z348⟩,⟨Z1325,(R Z5222 u90 90),Z1325,Z1325⟩,⟨(R u109 Z2320 109),(R Z6901 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3498⟩,⟨⟨(R u107 Z548 107),(R Z4827 u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u96 Z1604 96),(R Z5392 u102 102),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2551 113),Z7204,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3716⟩,⟨⟨(R u96 Z813 96),(R Z4966 u90 90),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨Z1884,(R Z5644 u90 90),Z1884,Z1884⟩,⟨Z2833,Z7519,Z2833,Z2833⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4088,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z908 u22 22),Z4995,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z2015,Z5693,Z2015,Z2015⟩,⟨(R u126 Z2983 126),(R (R (R Z7656 u88 88) u94 94) u118 118),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z190,(R Z4436 u90 90),Z190,Z190⟩,⟨Z1157,(R (R Z5121 u78 78) u90 90),Z1157,Z1157⟩,⟨(R u107 Z2229 107),(R Z6752 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3323⟩,⟨⟨Z381,Z4744,Z381,Z381⟩,⟨Z1398,Z5255,Z1398,Z1398⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7007 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3570⟩,⟨⟨(R u92 Z608 92),Z4856,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5535,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2648,(R (R Z7298 u16 16) u94 94),Z2648,Z2648⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4144 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,(R Z5031 u102 102),Z985,Z985⟩,⟨Z2051,Z5744,Z2051,Z2051⟩,⟨Z3052,(R (R Z7791 u94 94) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z258,(R Z4468 u90 90),Z258,Z258⟩,⟨Z1193,(R Z5147 u78 78),Z1193,Z1193⟩,⟨(R u43 Z2251 43),Z6801,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3395⟩,⟨⟨Z460,(R Z4767 u78 78),Z460,Z460⟩,⟨Z1473,Z5293,Z1473,Z1473⟩,⟨(R u49 Z2495 49),(R Z7098 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3632⟩,⟨⟨Z688,(R Z4905 u78 78),Z688,Z688⟩,⟨(R u43 Z1802 43),Z5585,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2688 49),(R (R Z7344 u16 16) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4208,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1023 92),(R (R Z5065 u78 78) u102 102),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2093,Z5856,Z2093,Z2093⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z320,Z4542,Z320,Z320⟩,⟨(R Z1301 u90 90),(R Z5180 u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 Z2306 45),Z6857,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3458⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4798,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1586,(R Z5347 u90 90),Z1586,Z1586⟩,⟨(R u113 Z2520 113),(R Z7173 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3680⟩,⟨⟨Z764,(R Z4929 u102 102),Z764,Z764⟩,⟨Z1853,(R (R Z5625 u90 90) u102 102),Z1853,Z1853⟩,⟨(R Z2812 u56 56),(R Z7454 u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩,Z3887⟩⟩,⟨⟨⟨Z158,(R Z4372 u90 90),Z158,Z158⟩,⟨(R u86 Z1077 86),(R Z5087 u78 78),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z2201,(R (R Z6247 u16 16) u88 88),Z2201,Z2201⟩,Z3237⟩,⟨⟨Z352,Z4656,Z352,Z352⟩,⟨(R Z1329 u28 28),Z5232,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2326 109),Z6915,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3517⟩,⟨⟨(R u107 Z557 107),(R Z4832 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u96 Z1608 96),Z5405,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2558 113),(R Z7230 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3722⟩,⟨⟨(R u96 Z823 96),Z4973,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨Z1888,(R Z5655 u102 102),Z1888,Z1888⟩,⟨(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128),(R Z7533 u94 94),(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u118 118) 120) u128 128)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z5001,Z936,Z936⟩,⟨Z2021,Z5701,Z2021,Z2021⟩,⟨Z2999,(R Z7664 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z194,(R Z4446 u90 90),Z194,Z194⟩,⟨Z1162,(R Z5127 u78 78),Z1162,Z1162⟩,⟨(R u107 Z2239 107),(R (R Z6767 u16 16) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3335⟩,⟨⟨Z392,(R Z4751 u78 78),Z392,Z392⟩,⟨(R u96 (R u92 Z1445 92) 96),Z5261,(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7042,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3578⟩,⟨⟨Z618,(R Z4877 u102 102),Z618,Z618⟩,⟨Z1746,Z5541,Z1746,Z1746⟩,⟨(R u120 Z2660 120),(R (R Z7311 u16 16) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4164 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,Z5042,Z990,Z990⟩,⟨Z2058,Z5796,Z2058,Z2058⟩,Z3080⟩,⟨⟨(R u86 Z276 86),Z4488,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1207,(R Z5162 u78 78),Z1207,Z1207⟩,⟨(R u107 Z2271 107),(R Z6821 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3413⟩,⟨⟨Z470,Z4778,Z470,Z470⟩,⟨Z1503,Z5304,Z1503,Z1503⟩,⟨(R u113 Z2506 113),(R Z7110 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3639⟩,⟨⟨(R Z695 u16 16),(R Z4910 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5593 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2720 113),(R (R Z7368 u16 16) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4224 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1031,(R Z5070 u78 78),Z1031,Z1031⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6006,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z332,Z4596,Z332,Z332⟩,⟨Z1306,(R Z5191 u78 78),Z1306,Z1306⟩,⟨(R u45 Z2310 45),(R Z6870 u118 118),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3464⟩,⟨⟨(R u43 Z519 43),Z4817,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1590,Z5357,Z1590,Z1590⟩,⟨(R u49 Z2526 49),(R Z7177 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3686⟩,⟨⟨Z774,Z4936,Z774,Z774⟩,⟨Z1862,(R (R Z5631 u90 90) u102 102),Z1862,Z1862⟩,⟨(R u120 Z2818 120),(R Z7458 u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨Z164,Z4388,Z164,Z164⟩,⟨(R (R (R (R u86 Z1143 86) u88 88) u94 94) u118 118),(R Z5106 u78 78),(R (R (R (R u86 Z1143 86) u88 88) u94 94) u118 118),(R (R (R (R u86 Z1143 86) u88 88) u94 94) u118 118)⟩,⟨Z2205,(R (R Z6460 u88 88) u94 94),Z2205,Z2205⟩,(R Z3260 u128 128)⟩,⟨⟨Z357,Z4682,Z357,Z357⟩,⟨Z1371,(R Z5238 u90 90),Z1371,Z1371⟩,⟨(R u45 Z2330 45),(R Z6924 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3525⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4838,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1613,(R Z5514 u90 90),Z1613,Z1613⟩,⟨(R u49 Z2588 49),Z7240,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3737⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4979 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1905 45),Z5662,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2902 49),Z7543,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4112,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z957,Z5006,Z957,Z957⟩,⟨Z2038,Z5722,Z2038,Z2038⟩,⟨(R u107 Z3031 107),(R (R Z7772 u94 94) u118 118),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4450 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1185,(R Z5133 u78 78),Z1185,Z1185⟩,⟨(R u43 Z2243 43),Z6779,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3353⟩,⟨⟨(R Z402 u88 88),(R Z4756 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u96 (R u92 Z1458 92) 96),Z5267,(R u96 (R u92 Z1458 92) 96),(R u96 (R u92 Z1458 92) 96)⟩,⟨Z2479,(R (R Z7056 u16 16) u88 88),Z2479,Z2479⟩,Z3593⟩,⟨⟨(R u45 Z633 45),Z4883,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1772,(R Z5565 u102 102),Z1772,Z1772⟩,⟨(R u120 Z2667 120),(R (R Z7320 u16 16) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4172 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z996,Z5050,Z996,Z996⟩,⟨Z2067,(R Z5817 u102 102),Z2067,Z2067⟩,(R u92 Z3093 92)⟩,⟨⟨Z304,Z4496,Z304,Z304⟩,⟨(R (R Z1226 u32 32) u56 56),(R (R Z5167 u78 78) u102 102),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R u107 Z2275 107),Z6833,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3434⟩,⟨⟨Z478,Z4785,Z478,Z478⟩,⟨(R Z1516 u94 94),Z5329,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2510 113),(R Z7138 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3652⟩,⟨⟨(R Z746 u16 16),(R Z4915 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,(R Z5602 u90 90),Z1837,Z1837⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z7377 u16 16),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4236,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1063 u22 22),(R Z5076 u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6066 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩,⟨⟨Z341,Z4620,Z341,Z341⟩,⟨Z1315,Z5202,Z1315,Z1315⟩,⟨(R u109 Z2314 109),(R Z6892 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3489⟩,⟨⟨(R u43 Z532 43),Z4821,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u96 Z1600 96),Z5368,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2530 49),(R Z7183 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3710⟩,⟨⟨(R u96 Z809 96),Z4941,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1876,(R Z5637 u90 90),Z1876,Z1876⟩,⟨(R u120 Z2822 120),(R Z7504 u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R Z3998 u90 90)⟩⟩,⟨⟨⟨Z177,Z4404,Z177,Z177⟩,⟨Z1149,(R Z5110 u78 78),Z1149,Z1149⟩,⟨(R u43 Z2213 43),(R Z6569 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u64 Z3270 64)⟩,⟨⟨Z366,Z4708,Z366,Z366⟩,⟨(R Z1384 u28 28),(R Z5242 u90 90),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2336 45),(R (R Z6973 u88 88) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3548⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4843,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1618,(R Z5520 u90 90),Z1618,Z1618⟩,⟨(R u113 Z2605 113),(R Z7263 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4984 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1955,(R Z5681 u102 102),Z1955,Z1955⟩,⟨(R u113 Z2937 113),Z7609,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26064 ok26064)
