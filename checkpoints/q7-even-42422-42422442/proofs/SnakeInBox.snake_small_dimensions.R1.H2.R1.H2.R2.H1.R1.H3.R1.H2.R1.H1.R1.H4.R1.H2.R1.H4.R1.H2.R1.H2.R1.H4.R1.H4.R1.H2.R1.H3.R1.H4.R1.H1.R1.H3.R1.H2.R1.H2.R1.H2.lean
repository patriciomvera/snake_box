import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s38246 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 128104447385737) (lf 9371765723749927010320) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 7379562420672666271798) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 127553281785876) (lf 15906726091) (lf 15906726091))) (node (node (lf 110510650499205) (lf 774708756306296856) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071961176664260774) (lf 8855220865286147522584) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5436465229) (lf 950349691261059092) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132323242064) (lf 9445561718239270469668) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 44531361882121) (lf 864786796906020910) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825541145) (lf 7084369466302363254814) (lf 3825541145) (lf 3825541145)) (node (lf 2023647) (lf 8707529810309797806088) (lf 2023647) (lf 2023647)) (node (lf 1153055660596461752) (lf 9445795908718429044778) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 4228112399) (lf 1144046257687216240) (lf 4228112399) (lf 4228112399)) (node (lf 9371810785588483047582) (lf 9371864816135868874792) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990819) (lf 11945787404) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 8707800049377184710706) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 8855355968876922372112) (lf 11745452171) (lf 11745452171)) (node (lf 15772278987) (lf 7600959383852160712768) (lf 15772278987) (lf 15772278987)) (node (lf 132507057873069) (lf 7674692292762348781588) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2885787659) (lf 89620399226904) (lf 2885787659) (lf 2885787659)) (node (lf 7852236851) (lf 864774699660869656) (lf 7852236851) (lf 7852236851)) (node (lf 132505178595533) (lf 1153037514090479652) (lf 132505178595533) (lf 132505178595533)) (node (lf 1153054011731804368) (lf 9003074047650059616292) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5704458261) (lf 927848737836482614) (lf 5704458261) (lf 5704458261)) (node (lf 16845873323) (lf 7600959365160463040542) (lf 16845873323) (lf 16845873323)) (node (lf 14564270233) (lf 114358336749576) (lf 14564270233) (lf 14564270233)) (node (lf 114852565098911132447113276) (lf 130854232637496) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 319523) (lf 9371630615761105649680) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 7822239236948668891180) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 1044938474622779404) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 9003074058645175894072) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884139) (lf 7379409281792660979736) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306155323589) (lf 9371900858127027437632) (lf 130306155323589) (lf 130306155323589)) (node (lf 110621361578709332567834670) (lf 93469494558756) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 43433863553039) (lf 927848736225869854) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 8855392002071987912728) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 15571083368) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 6936804525309719674918) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 954870336271843392) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 1080950780309930014) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 9002857859474782650376) (lf 1810525) (lf 1810525)) (node (lf 9445881518900173848766) (lf 114362363281476) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1026915284114751620) (lf 7379454313390888255504) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 7600977387255553949740) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 8707610878401625505806) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 9445831947411052724284) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7305658333200028598407) (lf 819744752043212816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 9371702677753190219800) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920480632667160590) (lf 9372026965513663807564) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9372026984762366017742) (lf 140748495257636) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113810124955783) (lf 783720904101576748) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642742935) (lf 7084324430306089467934) (lf 105015642742935) (lf 105015642742935)) (node (lf 729159) (lf 1153037515432656952) (lf 729159) (lf 729159)) (node (lf 16577798329) (lf 9445804913718660546598) (lf 16577798329) (lf 16577798329))) (node (node (lf 119309428007049) (lf 954875282128011340) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691372719) (lf 783718702461075496) (lf 106115691372719) (lf 106115691372719)) (node (lf 843877) (lf 747687700647411724) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 140753327095916) (lf 17248952513) (lf 17248952513))) (node (node (lf 57727112241189) (lf 9371720687753653223440) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 7527091332868290822190) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 7231862348601457147924) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440975) (lf 9445831973799331790956) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 1044928033423917192) (lf 7822284257551779889168) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 8855301946572114755638) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 140747421515796) (lf 16040943787) (lf 16040943787))) (node (node (lf 92919001391241) (lf 819744752580083736) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466419) (lf 7379517368183718068248) (lf 1466419) (lf 1466419)) (node (lf 62127843434569) (lf 14161313828) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363565) (lf 8781496945983028166692) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9731948680) (lf 954858789453594670) (lf 9731948680) (lf 9731948680)) (node (lf 12416639145) (lf 7822239229252087496734) (lf 12416639145) (lf 12416639145)) (node (lf 2023575) (lf 9002749773083725561864) (lf 2023575) (lf 2023575)) (node (lf 17114816747) (lf 114361155321906) (lf 17114816747) (lf 17114816747))) (node (node (lf 122058542669966) (lf 5829855753602429288464) (lf 122058542669966) (lf 122058542669966)) (node (lf 8657575999) (lf 1144006672785571880) (lf 8657575999) (lf 8657575999)) (node (lf 7852597349) (lf 13153894412) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 9445804920315730313266) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 33538124898341) (lf 927820696397660176) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 9371846814931498893376) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 9445588731040941719572) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 111062084075659) (lf 756694358199435294) (lf 111062084075659) (lf 111062084075659)) (node (lf 4094107685) (lf 7822320290746845429784) (lf 4094107685) (lf 4094107685)) (node (lf 132505178595473) (lf 14966669354) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846332147) (lf 93469628776486) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295441557) (lf 100066497888310) (lf 14295441557) (lf 14295441557)) (node (lf 137451705696434) (lf 9371846796239801221150) (lf 137451705696434) (lf 137451705696434)) (node (lf 1007699) (lf 134149546344456) (lf 1007699) (lf 1007699)) (node (lf 14093889002893577470014) (lf 107764756545596) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1368227) (lf 6715326490739862650896) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7527136367765052981292) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 1062953972912341004) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473717) (lf 7674728343549600366652) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 129753983303844) (lf 711652312329994264) (lf 129753983303844) (lf 129753983303844)) (node (lf 990906280989769924) (lf 7600977402648716738632) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203907735783) (lf 7674611236765148987428) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96216999387275) (lf 1080971123556745246) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855654) (lf 9372026936926361485336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 17181696128) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023655) (lf 9445561719338782097446) (lf 2023655) (lf 2023655))) (node (node (lf 6715326495144419672198) (lf 107215269625920) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956087) (lf 6715389554328785485864) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 9445615746041636225032) (lf 6241820749) (lf 6241820749)) (node (lf 8658083965) (lf 134153572876356) (lf 8658083965) (lf 8658083965))) (node (node (lf 88859811120682653817520134) (lf 8855193839290336739344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 9371864818334892130348) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129453998121) (lf 107761669537806) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195205) (lf 8707800059272789360708) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926016521) (lf 900827137522073616) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594819598) (lf 7379472332187444281368) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912858267791) (lf 1080980467123880020) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762097385646) (lf 7674647265562168016932) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7600770206283894702214) (lf 878307491996762156) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076626847213796245654) (lf 7822194193255813709854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 1153055659186454644) (lf 581655) (lf 581655)) (node (lf 16443580633) (lf 103365502009386) (lf 16443580633) (lf 16443580633))) (node (node (lf 7969822186296669536392) (lf 1144026466477916236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 140200686117039) (lf 7379562412976084877352) (lf 140200686117039) (lf 140200686117039)) (node (lf 1925349) (lf 855774093314916364) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 7674674294856513683506) (lf 3195139) (lf 3195139))) (node (node (lf 31338833158153) (lf 7527055287578597376016) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 7600923345159537033262) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241481) (lf 9445471637450629873684) (lf 15638241481) (lf 15638241481)) (lf 3375445)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 25841543503883) (lf 7527172381168909221904) (lf 25841543503883) (lf 25841543503883)) (node (lf 8560262138234951729288) (lf 7822338321638029361206) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930637) (lf 9002812830075578630164) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6198790635083801870468) (lf 900827138058944536) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16308920467) (lf 8855256894083166552088) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 950360687451242532) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347177) (lf 8707718976887310499876) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114358941237384) (lf 107214061666350) (lf 114358941237384) (lf 114358941237384)) (node (lf 12953526425) (lf 7379562407478526738462) (lf 12953526425) (lf 12953526425)) (node (lf 5973385241) (lf 6936723444023752441864) (lf 5973385241) (lf 5973385241)) (node (lf 70926889558125) (lf 134152364916786) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4362330129) (lf 6715299469142098378768) (lf 4362330129) (lf 4362330129)) (node (lf 8657575993) (lf 7600842279266732589100) (lf 8657575993) (lf 8657575993)) (node (lf 7852564549) (lf 15972810764) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 8781496956978144444472) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723179) (lf 1080943083728535568) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 918839885421969472) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 9445795896623801139220) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9887797105876965343236) (lf 783715955963707422) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7852204069) (lf 7822338305145354944536) (lf 7852204069) (lf 7852204069)) (node (lf 132505178546321) (lf 14966784056) (lf 132505178546321) (lf 132505178546321)) (node (lf 9224480056519836713138) (lf 104464745218086) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080579607) (lf 900825489529700416) (lf 2080579607) (lf 2080579607)) (node (lf 1548349) (lf 9371864810638310735902) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 9002812823478508863496) (lf 1810635) (lf 1810635)) (node (lf 141304358985967) (lf 130854501072956) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 3020234789) (lf 7600770206279531741200) (lf 3020234789) (lf 3020234789)) (node (lf 1613893) (lf 864785694777147436) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1153051255569743884) (lf 7449927719) (lf 7449927719)) (node (lf 3408183) (lf 9445615774628938547260) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134560903) (lf 734170311808974864) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 6715371531134182948888) (lf 1433647) (lf 1433647)) (node (lf 1062970472298815684) (lf 1144024264971616328) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 140203907735727) (lf 101166076067876) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113809185431687) (lf 1144021518340046878) (lf 113809185431687) (lf 113809185431687)) (node (lf 101717107957927) (lf 6715371534432717832222) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771141) (lf 1062972119552196658) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783975) (lf 9445579733737291612198) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410057) (lf 927851485340483656) (lf 3825410057) (lf 3825410057)) (node (lf 34638307647519) (lf 7600833269868454576168) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810645) (lf 9445777875628221857800) (lf 1810645) (lf 1810645)) (node (lf 8658083905) (lf 130855843250256) (lf 8658083905) (lf 8658083905))) (node (node (lf 6715398561535624495238) (lf 6715389541134645952528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670170696942895236) (lf 9371873825534146887724) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 140747018862606) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408201) (lf 9445795923012080205892) (lf 3408201) (lf 3408201)))) (node (node (node (lf 84122371432583) (lf 954870333050617872) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015105904783) (lf 8855211858086892765208) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 14966390792) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084202605) (lf 9445534696641506197540) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7600842271574514024582) (lf 1080958479508570156) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362543159) (lf 6715398556030482104350) (lf 4362543159) (lf 4362543159)) (node (lf 1827033) (lf 936823494652559368) (lf 1827033) (lf 1827033)) (node (lf 17248886969) (lf 127554758180906) (lf 17248886969) (lf 17248886969))) (node (node (lf 1540244) (lf 113262784905294) (lf 1540244) (lf 1540244)) (node (lf 17114325175) (lf 8855301938875533361192) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 11140382732) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 7231970451485188653106) (lf 3178761) (lf 3178761))) (node (node (lf 101716168335525) (lf 9371729694952907980816) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877828) (lf 9371810776238875213870) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 9002758786880050085908) (lf 132506789159081) (lf 132506789159081)) (lf 3490133)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 96218878664843) (lf 900799098633388048) (lf 96218878664843) (lf 96218878664843)) (node (lf 5302231115) (lf 1080963974449463350) (lf 5302231115) (lf 5302231115)) (node (lf 110016824881924623630630988) (lf 8707691946493453205524) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7379454317793767399558) (lf 927848735823216664) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3825623061) (lf 7527136356769936703512) (lf 3825623061) (lf 3825623061)) (node (lf 7583965257) (lf 1004417077119418404) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464107210014928) (lf 8707800041680603316260) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10134659219) (lf 878307492667850806) (lf 10134659219) (lf 10134659219)) (node (lf 12819341483) (lf 8855301933377975222302) (lf 12819341483) (lf 12819341483)) (node (lf 14564368585) (lf 101164197019656) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419804) (lf 107764488110136) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 204817) (lf 7600743184681767469072) (lf 204817) (lf 204817)) (node (lf 141300197744825) (lf 7084369473998944649260) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 1098976173398310924) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 9002893914660080746552) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 6346391613663047041048) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 927847084676726848) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574799) (lf 7231871364596804927524) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9887797121270329483268) (lf 864780749256523806) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7852236821) (lf 7822347312344609701912) (lf 7852236821) (lf 7852236821)) (node (lf 1080978823360086160) (lf 14161576004) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8389566549) (lf 129753513033766) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671562903) (lf 918841539252813888) (lf 10671562903) (lf 10671562903)) (node (lf 8389107757) (lf 9371873817837565493278) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 7231970428395444469768) (lf 1728715) (lf 1728715)) (node (lf 140204310388927) (lf 127556100358206) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 774711505958748292) (lf 9371657637358869921808) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115941660810297348) (lf 7822320301741961707564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 7231862345302922264590) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 9445777904215524180028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 756694357259911184) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585067) (lf 7600815246673852039192) (lf 61027123585067) (lf 61027123585067)) (node (lf 12322920481182758551622) (lf 8855392030659290234956) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 131407411798191) (lf 114360215797796) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 96217938911371) (lf 927848736896958504) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015777091735) (lf 756691607138664478) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 1153044112099770418) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896681) (lf 9002947947960004640806) (lf 16577896681) (lf 16577896681))) (node (node (lf 101715094462601) (lf 109964250021960) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575607) (lf 9371720700947792756776) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 9529573388) (lf 1826975) (lf 1826975)) (node (lf 8657969217) (lf 130857453863016) (lf 8657969217) (lf 8657969217))) (node (node (lf 8486322024707295297670) (lf 7600833256674315042832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893181639) (lf 1080958476891324460) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404873) (lf 90169885884436) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457357) (lf 9003074071839315427408) (lf 3457357) (lf 3457357)))) (node (node (node (lf 110511187370119) (lf 1144003925214478352) (lf 110511187370119) (lf 110511187370119)) (node (lf 131404458746023) (lf 7084333434206809341976) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125265038) (lf 140752454680588) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084186217) (lf 7674674287159932289060) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 44531361898509) (lf 1144008874291871788) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558553) (lf 7822203200455068467230) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728711) (lf 7674485120582419595272) (lf 1728711) (lf 1728711)) (node (lf 1153056760913526968) (lf 8707709972986590625834) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14765490324) (lf 1144030864524427348) (lf 14765490324) (lf 14765490324)) (node (lf 105015642808479) (lf 7822320299542938452008) (lf 105015642808479) (lf 105015642808479)) (node (lf 1990891) (lf 882798990016725004) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 9445579740334361378866) (lf 3195149) (lf 3195149))) (node (node (lf 128105521160359) (lf 7600878292670588829712) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 8855392014166615818286) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 101165002326036) (lf 7315742763) (lf 7315742763)) (lf 3473751))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 90119) (lf 90119)) (node (lf 128105521160329) (lf 7379562399781945344016) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455598217) (lf 7527136373262611120182) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 129752305074196) (lf 15906726059) (lf 15906726059))) (node (node (lf 92919001325701) (lf 878296495538143256) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071952929991475342) (lf 783709906368053272) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62127843434573) (lf 950357387842568212) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132323209296) (lf 7231970443788607258660) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5435957261) (lf 878307492130979886) (lf 5435957261) (lf 5435957261)) (node (lf 106115288719513) (lf 7379517371482252951582) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826967) (lf 9002677715489687502856) (lf 1826967) (lf 1826967)) (node (lf 2056315) (lf 101167015591986) (lf 2056315) (lf 2056315))) (node (node (lf 105014031999119) (lf 1144046259834699888) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581121) (lf 927833890537193512) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 12348489740) (lf 1597603) (lf 1597603)) (node (lf 3408153) (lf 9445669812326908952626) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 918813497142902800) (lf 15772016811) (lf 15772016811)) (node (lf 13893197963) (lf 7822320312737077985344) (lf 13893197963) (lf 13893197963)) (node (lf 132507057823949) (lf 8560136008302017871892) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 107212585271320) (lf 11476787339) (lf 11476787339)) (node (lf 3422855189) (lf 9371810764144247308312) (lf 3422855189) (lf 3422855189)) (node (lf 114912858316945) (lf 1153044111160246308) (lf 114912858316945) (lf 114912858316945)) (node (lf 1153054011597586640) (lf 9445795905419894161444) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10268876947) (lf 954863187500105782) (lf 10268876947) (lf 10268876947)) (node (lf 12819259563) (lf 7822320294045380313118) (lf 12819259563) (lf 12819259563)) (node (lf 1777817) (lf 127552476479496) (lf 1777817) (lf 1777817)) (node (lf 114852675792886373586534460) (lf 134152767569976) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 352291) (lf 6198817656675055681552) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 8855256905078282829868) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 1062952873400696844) (lf 16443547845) (lf 16443547845)) (node (lf 3408175) (lf 9445831945212029468728) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 7526983234382605828120) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960662733) (lf 1080969472007602240) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203907735787) (lf 6567806592340562624548) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 43433863667727) (lf 954852741804097566) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772796967) (lf 954846692208443416) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 15839420524) (lf 1990867) (lf 1990867)) (node (lf 8523800631) (lf 7674674288259443916838) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546503) (lf 1080969474624847936) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 9372026940224896368670) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 9445579717244617195528) (lf 761941) (lf 761941)) (node (lf 9408965512754617893054) (lf 127556503011396) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 30239724216359) (lf 7527028265980833103888) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377215173) (lf 7822338316140471222316) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 9445480641351349747726) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 7674728344649111994430) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 1122313) (lf 1122313)) (node (lf 61027123585039) (lf 6420241640352802766872) (lf 61027123585039) (lf 61027123585039)) (node (lf 131405666967755) (lf 1144026463994871884) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762366017710) (lf 6789203550022498926628) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 113811198697607) (lf 878297596391964716) (lf 113811198697607) (lf 113811198697607)) (node (lf 7010591510958326464662) (lf 7379472335485979164702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974937) (lf 1153044112502423608) (lf 974937) (lf 974937)) (node (lf 17248985321) (lf 9445831935316424818726) (lf 17248985321) (lf 17248985321))) (node (node (lf 828746454143238280) (lf 954875284275494988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691372703) (lf 9371729708147047514152) (lf 106115691372703) (lf 106115691372703)) (node (lf 876645) (lf 765702099425329164) (lf 876645) (lf 876645)) (node (lf 141304291786944) (lf 140753461313646) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 31338833174537) (lf 6715398548333900709904) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503777927) (lf 7822239238048180518958) (lf 15503777927) (lf 15503777927)) (node (lf 16175145189) (lf 7674584206371291693076) (lf 16175145189) (lf 16175145189)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 1044936279962468488) (lf 8855301925681393827856) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262142083443769540) (lf 864791192335286326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846250155) (lf 6789203541226405904404) (lf 16846250155) (lf 16846250155))) (node (node (lf 110511187435657) (lf 878301993096364056) (lf 110511187435657) (lf 110511187435657)) (node (lf 7717969971) (lf 7527091320773662916632) (lf 7717969971) (lf 7717969971)) (node (lf 7583965263) (lf 14966620196) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107217) (lf 9002857874867945439268) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114358941237384) (lf 1080959579020197934) (lf 114358941237384) (lf 114358941237384)) (node (lf 12416639129) (lf 8855256897381701435422) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002143725928598) (lf 9445471630853560107016) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089211) (lf 127555295051826) (lf 2089211) (lf 2089211))) (node (node (lf 999903581552427150) (lf 6198790635077291409424) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575929) (lf 6715398563727063498796) (lf 4362575929) (lf 4362575929)) (node (lf 7047258181) (lf 13959299084) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 9445831941913494585394) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 8855391997673941401616) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 7600977398250670227520) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152652) (lf 8707745989688981749780) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 42332338626571) (lf 878294296917508126) (lf 42332338626571) (lf 42332338626571)) (node (lf 4094107669) (lf 900803496679899160) (lf 4094107669) (lf 4094107669)) (node (lf 132505178579145) (lf 1153044111562899498) (lf 132505178579145) (lf 132505178579145)) (node (lf 16443662515) (lf 97867675353126) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 107214598537270) (lf 14295408773) (lf 14295408773)) (node (lf 137451705696426) (lf 7822338308443889827870) (lf 137451705696426) (lf 137451705696426)) (node (lf 1007691) (lf 140746616209416) (lf 1007691) (lf 1007691)) (node (lf 14093889002893577404478) (lf 114361826410556) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 1400995) (lf 7084261372214724771856) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 7600923344060025405484) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1153029265336860684) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 8560172059089269456956) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 129754989961386) (lf 9371657641756916432920) (lf 129754989961386) (lf 129754989961386)) (node (lf 1062963875027697860) (lf 7822338331533634011208) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192058063) (lf 8707628904894762926116) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113809185431691) (lf 89620801880094) (lf 113809185431691) (lf 113809185431691)) (node (lf 93696104730989123407855638) (lf 1143997876692549656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 950360688390766642) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023607) (lf 7231970444888118886438) (lf 2023607) (lf 2023607))) (node (node (lf 1253401) (lf 1144019869408149568) (lf 1253401) (lf 1253401)) (node (lf 35738356146207) (lf 7084324435803647606824) (lf 35738356146207) (lf 35738356146207)) (node (lf 8389369941) (lf 8560226073697495678984) (lf 8389369941) (lf 8389369941)) (node (lf 70927023841345) (lf 140750642741316) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 100617059377319) (lf 756683910557270032) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172896167502018) (lf 7822347323339725979692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960349040712) (lf 114358739402766) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227973) (lf 9002947964452679057476) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40134926082057) (lf 918841536031588368) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015105904807) (lf 7527046284777389129752) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967695) (lf 9372026969911710318676) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372022478413690945710) (lf 8707664933691781955620) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7600842263877932630150) (lf 918841537910636588) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 8855211861385427648542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 1153055659991761012) (lf 974871) (lf 974871)) (node (lf 16443580601) (lf 104465013653546) (lf 16443580601) (lf 16443580601))) (node (node (lf 972878684850667656) (lf 1144026468625399884) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140200686117023) (lf 7527136365566029725736) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990885) (lf 936838887815544844) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 8781478939281100046386) (lf 3293443) (lf 3293443))) (node (node (lf 57728185999397) (lf 7822203192758487072784) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 7822284274044454305838) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241449) (lf 91269397528596) (lf 15638241449) (lf 15638241449)) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 58827026571307) (lf 7600959357463881646096) (lf 58827026571307) (lf 58827026571307)) (node (lf 8560262142083443769480) (lf 8855355989767643299894) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68727060930605) (lf 9445534687845413175316) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7379382255801213173892) (lf 918817891967852568) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1089971177395601554) (lf 819738703387082776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7583965261) (lf 1004403882979688484) (lf 7583965261) (lf 7583965261)) (node (lf 132507057856721) (lf 9445588739837034741796) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13959831688) (lf 1144009973803499566) (lf 13959831688) (lf 13959831688)) (node (lf 12416524441) (lf 7527136360068471586846) (lf 12416524441) (lf 12416524441)) (node (lf 729161) (lf 9445480638052814864392) (lf 729161) (lf 729161)) (node (lf 70926889558077) (lf 140749434781746) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 253969) (lf 7084234350616960499728) (lf 253969) (lf 253969)) (node (lf 11806492703664705601592) (lf 7822203208151649861676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778560549) (lf 16375513100) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 9002857885863061717048) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964941) (lf 9372026932528314974224) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 9371864829330008408128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 9445831925420820168724) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81000834017446539126980612) (lf 878297595452440606) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852204053) (lf 8855355973274968883224) (lf 7852204053) (lf 7852204053)) (node (lf 1080978823360118984) (lf 14161510460) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2007157) (lf 107763280150566) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 900827140743299136) (lf 3691192343) (lf 3691192343)) (node (lf 4362575917) (lf 7822347315643144585246) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 7231952413996934955016) (lf 2056413) (lf 2056413)) (node (lf 141304358985919) (lf 134153036005436) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 88255274378863047984037892) (lf 7822131135164449013776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 9371810775139363586092) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 1153055653616320524) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 8560226102284798001212) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 878285499884830736) (lf 11208302727) (lf 11208302727)) (node (lf 34637770743847) (lf 7084306412609045069848) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 7822347340931912024140) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 103365099356196) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 96217938927759) (lf 774711505823563816) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107957911) (lf 7084306415907579953182) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 1098994319501459506) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783927) (lf 8781505954281794551846) (lf 17114783927) (lf 17114783927))) (node (node (lf 84628054252196339615170568) (lf 927851487487967304) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 69823216672815) (lf 7822194198753371848744) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810637) (lf 9003074032256896827400) (lf 1810637) (lf 1810637)) (node (lf 8658067569) (lf 134154378182736) (lf 8658067569) (lf 8658067569))) (node (node (lf 8486322024707362447522) (lf 7084324422609508073488) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670172895966150788) (lf 8855392013067104190508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960348811304) (lf 7674728318260832927758) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424585) (lf 8707908152260916215888) (lf 3424585) (lf 3424585)))) (node (node (node (lf 92918464454791) (lf 1080971122617221136) (lf 92918464454791) (lf 92918464454791)) (node (lf 131404458746027) (lf 774702707113295896) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092566125297862) (lf 1004400582565707784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946257) (lf 6936804524210208047140) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187857) (lf 1080971124496269356) (lf 1187857) (lf 1187857)) (node (lf 3825655849) (lf 7084333437505344225310) (lf 3825655849) (lf 3825655849)) (node (lf 1777863) (lf 1152996279987568648) (lf 1777863) (lf 1777863)) (node (lf 17248755897) (lf 129753781469226) (lf 17248755897) (lf 17248755897))) (node (node (lf 1802388) (lf 1144027565989544014) (lf 1802388) (lf 1802388)) (node (lf 12819226783) (lf 864783495753891880) (lf 12819226783) (lf 12819226783)) (node (lf 1990887) (lf 11408850956) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 7674692309255023198258) (lf 3211529) (lf 3211529))) (node (node (lf 92919941079177) (lf 7084369458605781860368) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 9371846805035894243374) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638012073) (lf 93468420816916) (lf 15638012073) (lf 15638012073)) (lf 3539285)))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 1335435) (lf 1335435)) (node (lf 129204361732267) (lf 9371846788543219826704) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893214411) (lf 9372026953419035902006) (lf 13893214411) (lf 13893214411)) (node (lf 110016824881924623630434348) (lf 9002839851673342902292) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7379454317793767399556) (lf 954852741401444376) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7852204083) (lf 7600923333064909127704) (lf 7852204083) (lf 7852204083)) (node (lf 5436416017) (lf 1062972118612672548) (lf 5436416017) (lf 5436416017)) (node (lf 1153054011731837160) (lf 9002947946860493013028) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013707411) (lf 900819991971561526) (lf 12013707411) (lf 12013707411)) (node (lf 16845889725) (lf 864777998195752990) (lf 16845889725) (lf 16845889725)) (node (lf 1777877) (lf 103363220307976) (lf 1777877) (lf 1777877)) (node (lf 114852675792889672658419772) (lf 114361557975096) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 532505) (lf 7822104113566684741648) (lf 532505) (lf 532505)) (node (lf 141300197728441) (lf 7379517379178834346028) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 846777889042399244) (lf 15638241445) (lf 15638241445)) (node (lf 3162411) (lf 9445615772429915291704) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723149) (lf 6420178589958019465240) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724082885) (lf 9371873836529263165504) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574767) (lf 7674593222366639472676) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 7852040213) (lf 8855364980474223640600) (lf 7852040213) (lf 7852040213)) (node (lf 1080978823225868432) (lf 14966882372) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16443662549) (lf 130853024677926) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268893319) (lf 927847087293972544) (lf 10268893319) (lf 10268893319)) (node (lf 12953559213) (lf 8855392005370522796062) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 7674692286165279014920) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 129755123646526) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1026915284316102818) (lf 6346436645261274316816) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681115943859833552900) (lf 8855337969871575646252) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 91268994875406) (lf 16577847527) (lf 16577847527)) (node (lf 3375425) (lf 9003074060844199149628) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 878294295977984016) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810447) (lf 7822176175558769311768) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322785372643846045710) (lf 954875279510765644) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140203773452495) (lf 127554355527716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113810124955787) (lf 107213659013160) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505339063) (lf 9371702681051725103134) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 1004417078461595704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896633) (lf 9445777892120896274470) (lf 16577896633) (lf 16577896633))) (node (node (lf 101715094446217) (lf 1144024267454660680) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 6715398561528040243240) (lf 12953575599) (lf 12953575599)) (node (lf 1056861) (lf 846754799297871884) (lf 1056861) (lf 1056861)) (node (lf 17249067249) (lf 140753058660456) (lf 17249067249) (lf 17249067249))) (node (node (lf 1384489) (lf 7822194185559232315408) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 9372026947921477763116) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404841) (lf 6567779561946705330196) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490125) (lf 9445795929609149972560) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110512261111943) (lf 1144021517400522768) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384938639) (lf 7379481339386699038744) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 14966439950) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 8707691955289546227748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973577) (lf 1144021519279570988) (lf 1140973577) (lf 1140973577)) (node (lf 31339772715033) (lf 8855220868584682405918) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023635) (lf 6051198663690790535176) (lf 2023635) (lf 2023635)) (node (lf 1153056760913395896) (lf 9445579735936314867754) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14765490324) (lf 1144030866671910996) (lf 14765490324) (lf 14765490324)) (node (lf 140200551833775) (lf 900812292772921384) (lf 140200551833775) (lf 140200551833775)) (node (lf 1925315) (lf 936842186350477324) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 9445588747533616136242) (lf 3244301) (lf 3244301))) (node (node (lf 128104447402121) (lf 7822239221555506102288) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 9371900848231422787630) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960491) (lf 103364025614356) (lf 7449960491) (lf 7449960491)) (lf 3490135))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828755251310133384) (lf 7527136352371890192400) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119310502109321) (lf 7600923349557583544374) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846282987) (lf 130851816718356) (lf 16846282987) (lf 16846282987))) (node (node (lf 110511187370117) (lf 783715955561054232) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071961176664260750) (lf 9371729699350954491928) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523155985) (lf 1004417076045676564) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577380161132188991568) (lf 7674692301558441803812) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5435957257) (lf 900827139535339566) (lf 5435957257) (lf 5435957257)) (node (lf 12953526455) (lf 7527091324072197799966) (lf 12953526455) (lf 12953526455)) (node (lf 2023623) (lf 90169080578056) (lf 2023623) (lf 2023623)) (node (lf 8523849851) (lf 103366038880306) (lf 8523849851) (lf 8523849851))) (node (node (lf 122056462221454) (lf 139648916504700) (lf 122056462221454) (lf 122056462221454)) (node (lf 4362592317) (lf 1080956277868068904) (lf 4362592317) (lf 4362592317)) (node (lf 8929278100447367282850) (lf 12616957964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 9003074055346641010738) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 9371864802941729341456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772246155) (lf 8855337980866691924032) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823917) (lf 9002857866071852417044) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624270987) (lf 1144003925751349272) (lf 13624270987) (lf 13624270987)) (node (lf 7852154917) (lf 7527172385566955733016) (lf 7852154917) (lf 7852154917)) (node (lf 132505178595529) (lf 14966636582) (lf 132505178595529) (lf 132505178595529)) (node (lf 1990771) (lf 9445804912619148918820) (lf 1990771) (lf 1990771))) (node (node (lf 14295408787) (lf 1080963977066709046) (lf 14295408787) (lf 14295408787)) (node (lf 16845889707) (lf 8855337962174994251806) (lf 16845889707) (lf 16845889707)) (node (lf 761931) (lf 129751499767816) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 140749837434936) (lf 2089087) (lf 2089087))) (node (node (lf 417827) (lf 6346391609265000529936) (lf 417827) (lf 417827)) (node (lf 140750441922744) (lf 819749698503360556) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 1098981670956531724) (lf 16443547813) (lf 16443547813)) (node (lf 3440943) (lf 8707718990081450033212) (lf 3440943) (lf 3440943)))) (node (node (node (lf 882795696851320965) (lf 3383707) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 103365704237220) (lf 7822131139562495524888) (lf 103365704237220) (lf 103365704237220)) (node (lf 130306960629957) (lf 9372026958916594040896) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507192090831) (lf 6936741473815424745508) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81605370723237347941498886) (lf 954870333990141982) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34638307680295) (lf 9371900836136794882072) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 15973736558) (lf 1728659) (lf 1728659)) (node (lf 2023667) (lf 8707691956389057855526) (lf 2023667) (lf 2023667))) (node (node (lf 12282224791) (lf 1080971125838446656) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211759) (lf 1144001175227432990) (lf 35738356211759) (lf 35738356211759)) (node (lf 761933) (lf 7674728314962298044424) (lf 761933) (lf 761933)) (node (lf 2105473) (lf 129755526299716) (lf 2105473) (lf 2105473))) (node (node (lf 30239724199943) (lf 7600815242275805528080) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111478853765) (lf 8855355984270085161004) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266164902) (lf 101164599672846) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 9445804926912800079934) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 864780748316999696) (lf 22541666230281) (lf 22541666230281)) (node (lf 11142112669538808283150) (lf 6715389545532692463640) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912858300559) (lf 8855392031758801862734) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 6936777502612443775012) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 113811198828687) (lf 819749701120606252) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653869361651925158) (lf 7527046288075924013086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729111) (lf 1071979319612260414) (lf 729111) (lf 729111)) (node (lf 17248985305) (lf 97867943788586) (lf 17248985305) (lf 17248985305))) (node (node (lf 972861642219094152) (lf 1080976073842098252) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200686117047) (lf 7084369471799921393704) (lf 140200686117047) (lf 140200686117047)) (node (lf 106994141370981130044981282) (lf 11006148620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 140753863966836) (lf 3162371) (lf 3162371))) (node (node (lf 57728185999399) (lf 7084333429808762830864) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486430125394151096454) (lf 7379562416274619760686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 8560027921910960783380) (lf 132506789388489) (lf 132506789388489)) (lf 3490127)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 1044936279962452104) (lf 864770301614358544) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7969930299079227113608) (lf 9371810780636921724982) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 6936777493816350752788) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261177481) (lf 864780748853870616) (lf 110512261177481) (lf 110512261177481)) (node (lf 12282388627) (lf 7600878297068635340824) (lf 12282388627) (lf 12282388627)) (node (lf 5436465169) (lf 950357388916310052) (lf 5436465169) (lf 5436465169)) (node (lf 132507192074449) (lf 9445579732637779984420) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114358941237384) (lf 1080971124630487086) (lf 114358941237384) (lf 114358941237384)) (node (lf 106115288604825) (lf 819742001921966110) (lf 106115288604825) (lf 106115288604825)) (node (lf 729173) (lf 91268592222216) (lf 729173) (lf 729173)) (node (lf 2056435) (lf 129754318340146) (lf 2056435) (lf 2056435))) (node (node (lf 2080579601) (lf 6346364587667236257808) (lf 2080579601) (lf 2080579601)) (node (lf 70922862567481) (lf 7084333445201925619756) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047258149) (lf 15570108428) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 7231970454783723536440) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964965) (lf 954842294161932304) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 7822338327135587500096) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 9445669795834234535956) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 42334217707533) (lf 774708756708950046) (lf 42334217707533) (lf 42334217707533)) (node (lf 7852236857) (lf 9371846792941266337816) (lf 7852236857) (lf 7852236857)) (node (lf 114912724066449) (lf 14966734898) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880243) (lf 101166210285606) (lf 16577880243) (lf 16577880243))) (node (node (lf 954846693886673028) (lf 1144014371850010678) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 137451571396778) (lf 8855355976573503766558) (lf 137451571396778) (lf 137451571396778)) (node (lf 1827037) (lf 6789203534629336137736) (lf 1827037) (lf 1827037)) (node (lf 14093889002893308969022) (lf 127555966140476) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 1466531) (lf 7379409277394614468624) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 7822284272944942678060) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1062963868517138444) (lf 7449944167) (lf 7449944167)) (node (lf 3522869) (lf 8781532987974186729532) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763674276) (lf 6346436649659320827928) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472298815690) (lf 8855355999663247949896) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507192058031) (lf 9445498667844487168036) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87420906365063) (lf 107212987924510) (lf 87420906365063) (lf 87420906365063)) (node (lf 93696104730989123407757334) (lf 6346436652957855711262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762089264516544363790356) (lf 1004403883919212594) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783987) (lf 8560136018197622521894) (lf 17114783987) (lf 17114783987))) (node (node (lf 1677893641) (lf 1144021520621748288) (lf 1677893641) (lf 1677893641)) (node (lf 69823350956079) (lf 7379472340983537303592) (lf 69823350956079) (lf 69823350956079)) (node (lf 8389369933) (lf 8707800026287440527368) (lf 8389369933) (lf 8389369933)) (node (lf 8658083953) (lf 127557308317776) (lf 8658083953) (lf 8658083953))) (node (node (lf 127005338443943) (lf 9371702673355143708688) (lf 127005338443943) (lf 127005338443943)) (node (lf 7822338331541218279556) (lf 8855364991469339918380) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282160193960349040680) (lf 129751902421006) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342661) (lf 9445669822222513602628) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605864921497911300) (lf 927848735286345744) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218744414351) (lf 7600833261072361553944) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 1144030862041382996) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 8781451909986754379812) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581174410) (lf 954857689941966892) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 9076653868811560468630) (lf 774706005648179230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557378146326) (lf 9126903816) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16443449529) (lf 107763548586026) (lf 16443449529) (lf 16443449529))) (node (node (lf 972878684850651272) (lf 954876383787122766) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12819292335) (lf 7600923341861002149928) (lf 12819292335) (lf 12819292335)) (node (lf 1876163) (lf 1062939679260966924) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 9002839868166017318962) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 8855220860888101011472) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 8855301942174068244526) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 6936723450620822208532) (lf 16175145161) (lf 16175145161)) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 7822320286348798918672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443753096) (lf 8855364996966898057270) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 6936804515414115024916) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7379454313395251101828) (lf 918841536568459288) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094107699) (lf 9371765728147973521432) (lf 4094107699) (lf 4094107699)) (node (lf 5436448785) (lf 1004410480049553444) (lf 5436448785) (lf 5436448785)) (node (lf 141303419347153) (lf 9445615761434799013924) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1204243) (lf 1144021519413788718) (lf 1204243) (lf 1204243)) (node (lf 864792845495894168) (lf 7600923336363444011038) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 729113) (lf 93467615510536) (lf 729113) (lf 729113)) (node (lf 70926889492541) (lf 103366441533496) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 532511) (lf 7379382255796850196496) (lf 532511) (lf 532511)) (node (lf 106115691421881) (lf 8855220876281263800364) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906709733) (lf 17180917772) (lf 15906709733) (lf 15906709733)) (node (lf 3211559) (lf 9445579743632896262200) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 33538124849165) (lf 1143993478646038544) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827885064449117683724) (lf 7822347334334842257472) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080994217999302828) (lf 91270471270436) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9887797121270329483274) (lf 819744752982736926) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 4093943829) (lf 918817895189413912) (lf 4093943829) (lf 4093943829)) (node (lf 941365585509941392) (lf 14966816828) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727329415253) (lf 114360350015526) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3691241495) (lf 918839882200645667) (lf 3691241495) (lf 3691241495)) (node (lf 8389140541) (lf 8855364983772758523934) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 8560117987306438590472) (lf 1827019) (lf 1827019)) (node (lf 141304358887615) (lf 140750105870396) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 95119098552453) (lf 8855148803294062952464) (lf 95119098552453) (lf 95119098552453)) (node (lf 42336097181701) (lf 7527172396562072010796) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577798375) (lf 6051198666989325418510) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 9002947960054632546364) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 734173610343907344) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 7379454317788934766616) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806791) (lf 8855365009061525962828) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203773485263) (lf 104464611000356) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124972175) (lf 878296496611885096) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802102669491) (lf 7822176178857304195102) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 1099000916571226162) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 9002893904764476096550) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 1080973874818842696) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216672799) (lf 8855211866882985787432) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827023) (lf 9445795890026731372552) (lf 1827023) (lf 1827023)) (node (lf 70926889525313) (lf 140751448047696) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 8486285992611741450374) (lf 7379472327789397770256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 954857687324721196) (lf 1630279) (lf 1630279)) (node (lf 13282160193960214593576) (lf 8707800029585975410702) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3375437) (lf 9003056057440805912656) (lf 3375437) (lf 3375437)))) (node (node (node (lf 110510650499207) (lf 89619862355984) (lf 110510650499207) (lf 110510650499207)) (node (lf 131403384971407) (lf 9371720692151699734552) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 1728524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926084202601) (lf 7010591500505180471332) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 9346855575561) (lf 94568939749420) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655833) (lf 7379481342685233922078) (lf 3825655833) (lf 3825655833)) (node (lf 2023641) (lf 78074452492296) (lf 2023641) (lf 2023641)) (node (lf 15638143161) (lf 134151828045866) (lf 15638143161) (lf 15638143161))) (node (node (lf 14765490324) (lf 1144027568137027662) (lf 14765490324) (lf 14765490324)) (node (lf 17114325167) (lf 9371810772940340330536) (lf 17114325167) (lf 17114325167)) (node (lf 1892547) (lf 846770192460890124) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 8781496953679609561138) (lf 3293449) (lf 3293449))) (node (node (lf 128104447402149) (lf 7379517363785671557136) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 7822338317239982850094) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8855486620552901755048) (lf 8707628896098669903892) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359063)))) (node (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 7600977371862391160848) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 1144014369366966326) (lf 15772262603) (lf 15772262603)) (node (lf 110016824881924623227781164) (lf 9445561709443177447444) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1138699) (lf 1080953530968047640) (lf 1138699) (lf 1138699)) (node (lf 4094058533) (lf 7822284261949826400280) (lf 4094058533) (lf 4094058533)) (node (lf 7583965201) (lf 1098994318561935396) (lf 7583965201) (lf 7583965201)) (node (lf 1085498367919587536) (lf 9445669804630327558180) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 945853788350218387) (lf 918841538581725238) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12685041835) (lf 9371810767442782191646) (lf 12685041835) (lf 12685041835)) (node (lf 14564368537) (lf 104462731952136) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 127555697705016) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 532497) (lf 8855121781696298680336) (lf 532497) (lf 532497)) (node (lf 106115624304824) (lf 7527091331768779194412) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 1098979471933243404) (lf 16443613413) (lf 16443613413)) (node (lf 3195179) (lf 9002947957855609290808) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 13221568645) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 6715326495137909162008) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306155323595) (lf 8855392024062220468288) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856700463) (lf 9002758795676143108132) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 25840603766799) (lf 900827138461597726) (lf 25840603766799) (lf 25840603766799)) (node (lf 11363716799950966112276) (lf 927825094444171288) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 696403) (lf 14161674320) (lf 696403) (lf 696403)) (node (lf 16443547861) (lf 134151559610406) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282175639) (lf 927848738507571264) (lf 12282175639) (lf 12282175639)) (node (lf 1581245) (lf 954849990743326750) (lf 1581245) (lf 1581245)) (node (lf 2056395) (lf 8560136001704948105224) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 130854635290686) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412490009117514285188) (lf 6420223621556246741008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 900814491796176940) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 6936723447322287325198) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 9445795918614033694780) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 878296495001272336) (lf 11208417415) (lf 11208417415)) (node (lf 34637770711055) (lf 8855193843688383250456) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758551566) (lf 9371900864724097204300) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140203773452463) (lf 129753378816036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113811198697611) (lf 1144006675268616232) (lf 113811198697611) (lf 113811198697611)) (node (lf 101717107859607) (lf 6420241643651337650206) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 1098994319904112696) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249001705) (lf 8781713119864653971494) (lf 17249001705) (lf 17249001705))) (node (node (lf 119307280490633) (lf 1144024269602144328) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575583) (lf 7084333443002902364200) (lf 12953575583) (lf 12953575583)) (node (lf 1056849) (lf 1062927584632881164) (lf 1056849) (lf 1056849)) (node (lf 17249067201) (lf 130857722298476) (lf 17249067201) (lf 17249067201))) (node (node (lf 31338833174565) (lf 8855211853688846254096) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 1144008871808827436) (lf 13490512007) (lf 13490512007)) (node (lf 15638257865) (lf 6789140490831622602772) (lf 15638257865) (lf 15638257865)) (node (lf 3359055) (lf 9445804936808404729936) (lf 3359055) (lf 3359055)))) (node (node (node (lf 84122371432581) (lf 734173610880778264) (lf 84122371432581) (lf 84122371432581)) (node (lf 131404458745999) (lf 7527055291976643887128) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 1062972117136277518) (lf 1712209) (lf 1712209)) (node (lf 70926084186193) (lf 8781478931584518651940) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 44531361898505) (lf 819750800632234030) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362543145) (lf 783713204902936606) (lf 4362543145) (lf 4362543145)) (node (lf 1728663) (lf 81372987424776) (lf 1728663) (lf 1728663)) (node (lf 1108019664322756792) (lf 8707718980185845383210) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1302559) (lf 131952335093872) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 9371846801737359360040) (lf 140200551833759) (lf 140200551833759)) (node (lf 1925283) (lf 1062942977795899404) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 8707746006181656166450) (lf 3293453) (lf 3293453))) (node (node (lf 101716168319113) (lf 8855256889685120040976) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 1080959576402952238) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 107762072190996) (lf 16040960235) (lf 16040960235)) (lf 3318163))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468516) (lf 7600923328666862616592) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595131529) (lf 7822284278442500816950) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 134150351650836) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261111941) (lf 878297595049787416) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176664227982) (lf 7084369463003828371480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465225) (lf 1153044110086504468) (lf 5436465225) (lf 5436465225)) (node (lf 132507192107241) (lf 8707709969688055742500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114908697059465) (lf 918841538044854318) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107875993) (lf 7600878300367170224158) (lf 101717107875993) (lf 101717107875993)) (node (lf 1630359) (lf 6789140484234552836104) (lf 1630359) (lf 1630359)) (node (lf 17114816755) (lf 107764085456946) (lf 17114816755) (lf 17114816755))) (node (node (lf 122058542669974) (lf 139651063988348) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362592313) (lf 9372026945722454507560) (lf 4362592313) (lf 4362592313)) (node (lf 7315726437) (lf 12751192076) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 9445795913116475555890) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 8855364976076177129488) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 900825486912454720) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057627309) (lf 9445579723841686962196) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624500363) (lf 1144021517937393688) (lf 13624500363) (lf 13624500363)) (node (lf 7852154901) (lf 7600959361861928157208) (lf 7852154901) (lf 7852154901)) (node (lf 114912858284177) (lf 14161362986) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577896691) (lf 9445831934216913190948) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268876933) (lf 1080971125167358006) (lf 10268876933) (lf 10268876933)) (node (lf 104466222563498) (lf 900806795214782494) (lf 104466222563498) (lf 104466222563498)) (node (lf 1007709) (lf 130851011411976) (lf 1007709) (lf 1007709)) (node (lf 14093889002893577470062) (lf 104466221613116) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 1351843) (lf 6420178585559972954128) (lf 1351843) (lf 1351843)) (node (lf 140750441906360) (lf 7379562415175108132908) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 1153024867290284044) (lf 15369543845) (lf 15369543845)) (node (lf 3522863) (lf 9445588753031174275132) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674276) (lf 8855148807692109463576) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898132676) (lf 1144019866925105216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090799) (lf 7010528450110397169700) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87420906365067) (lf 1080953531370700830) (lf 87420906365067) (lf 87420906365067)) (node (lf 93694038668630720082395158) (lf 1080947481775046680) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 16376389748) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 8781478932684030279718) (lf 2089207) (lf 2089207))) (node (node (lf 12282159239) (lf 105564056027200) (lf 12282159239) (lf 12282159239)) (node (lf 35738356211743) (lf 6420241649148895789096) (lf 35738356211743) (lf 35738356211743)) (node (lf 1024093) (lf 9002893888271801679880) (lf 1024093) (lf 1024093)) (node (lf 70927023841393) (lf 130855037943876) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88859811084653856798556166) (lf 7822176171160722800656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 918828890305691692) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 103363622961166) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 9445831948510564352062) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40133852274697) (lf 878307490117713936) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594852390) (lf 7084324427007554584600) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405666967751) (lf 9371900865823608832078) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762365821102) (lf 7231925407792333471780) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6420178585566483398790) (lf 864785697394393132) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651925142) (lf 7600833264370896437278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 1099008066416705644) (lf 974919) (lf 974919)) (node (lf 17248985273) (lf 101166478721066) (lf 17248985273) (lf 17248985273))) (node (node (lf 972878684850667668) (lf 112163273277516) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115691307167) (lf 9371765736944066543656) (lf 106115691307167) (lf 106115691307167)) (node (lf 1892581) (lf 846766893925957644) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 6936804531906789441586) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241161) (lf 7379481334988652527632) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 7527136368864564609070) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 9002749779680795328532) (lf 132506789388457) (lf 132506789388457)) (lf 3539279)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 9371810759746200797200) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 8855337975369133785142) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 7674647256766074994708) (lf 1941613) (lf 1941613))) (node (node (lf 110512261243017) (lf 878307490654584856) (lf 110512261243017) (lf 110512261243017)) (node (lf 16308953267) (lf 7822239225953552613400) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 1004400584444756004) (lf 5436448841) (lf 5436448841)) (node (lf 141303419363537) (lf 7231979450987862016036) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13959831694) (lf 95668451377198) (lf 13959831694) (lf 13959831694)) (node (lf 12953526441) (lf 9371765731446508404766) (lf 12953526441) (lf 12953526441)) (node (lf 5973385289) (lf 6789149491433807593480) (lf 5973385289) (lf 5973385289)) (node (lf 2056427) (lf 130853829984306) (lf 2056427) (lf 2056427))) (node (node (lf 253977) (lf 6420151563962208682000) (lf 253977) (lf 253977)) (node (lf 8657575997) (lf 7379481350381815316524) (lf 8657575997) (lf 8657575997)) (node (lf 7315693637) (lf 15838576652) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 8707709980683172020280) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 9371900831738748370960) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162573) (lf 8855355995265201438784) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 9003074038853966594068) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9887652990688889487364) (lf 878296495940796446) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825508373) (lf 7600977376260437671960) (lf 3825508373) (lf 3825508373)) (node (lf 132505178579089) (lf 14161477688) (lf 132505178579089) (lf 132505178579089)) (node (lf 16846315699) (lf 103365233573926) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 1144021519950659638) (lf 1237015) (lf 1237015)) (node (lf 137451705614506) (lf 918821193724297246) (lf 137451705614506) (lf 137451705614506)) (node (lf 1810643) (lf 8707664918298619166728) (lf 1810643) (lf 1810643)) (node (lf 141304358985975) (lf 129754989428796) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1351717) (lf 7526983229984559317008) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 8855301941074556616748) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1153035862406725644) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 9002893916859104002108) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 129754989961380) (lf 6420223625954293252120) (lf 129754989961380) (lf 129754989961380)) (node (lf 1062970472097464516) (lf 8855365006862502707272) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735759) (lf 97867541135396) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 96216999387271) (lf 1144003926154002462) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015777091763) (lf 6420223629252828135454) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632852) (lf 1004417078058942514) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 9002857875967457067046) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 918844288233209928) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823350956063) (lf 7527046293573482151976) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 9445669789237164769288) (lf 14832804045) (lf 14832804045)) (node (lf 70927023743041) (lf 129756331606096) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 127005875364007) (lf 6420241635954756255760) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 927836089560449068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807456308923179341512744) (lf 134149948997646) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375433) (lf 9003074065242245660740) (lf 3375433) (lf 3375433)))) (node (node (node (lf 79791760605869319544422404) (lf 954852740864573456) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384971431) (lf 7822194189957278826520) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717199) (lf 1144046255204171888) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 9002812838871671652388) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600842271574581174406) (lf 954870334929666092) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1515577) (lf 9371720695450234617886) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 846751500762972168) (lf 1777875) (lf 1777875)) (node (lf 17248887001) (lf 114360618450986) (lf 17248887001) (lf 17248887001))) (node (node (lf 14832607381) (lf 113260637421646) (lf 14832607381) (lf 14832607381)) (node (lf 12819292319) (lf 7822284270745919422504) (lf 12819292319) (lf 12819292319)) (node (lf 1876131) (lf 1153011673150554124) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 9445561725935851864114) (lf 3547567) (lf 3547567))) (node (node (lf 57728185999369) (lf 783705508321542160) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 864786794288775214) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145129) (lf 7674593213570546450452) (lf 16175145129) (lf 16175145129)) (lf 3473749)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 8855337954478412857360) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 8855392018564662329398) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 7674674278363839266836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7379454317793297612932) (lf 927831143637172248) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825623077) (lf 7379562404179991855128) (lf 3825623077) (lf 3825623077)) (node (lf 62127843418129) (lf 950373881590972452) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419314385) (lf 8560226089090658467876) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422724115) (lf 864791194952532022) (lf 3422724115) (lf 3422724115)) (node (lf 12819341491) (lf 7822284265248361283614) (lf 12819341491) (lf 12819341491)) (node (lf 5973286937) (lf 97865662087176) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366077) (lf 104465953177656) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4362280977) (lf 7526956208386795044880) (lf 4362280977) (lf 4362280977)) (node (lf 141300197744829) (lf 783720901484331052) (lf 141300197744829) (lf 141300197744829)) (node (lf 16443580645) (lf 936846584397053964) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 9445588750832151019576) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 6198817661073102192664) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947084) (lf 8855365002464456196160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 6789149506826970382372) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 878301993499017246) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7852236837) (lf 9371864807339775852568) (lf 7852236837) (lf 7852236837)) (node (lf 1080978823360118928) (lf 14966833214) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 68727329300565) (lf 127554489745446) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10268893331) (lf 918839888039215168) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311917) (lf 927828392979054622) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056415) (lf 9445561702846107680776) (lf 2056415) (lf 2056415)) (node (lf 140204578824383) (lf 114361960628286) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 125905692598437) (lf 711647914283483152) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 7600959372857044434988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 81373390077966) (lf 15638257863) (lf 15638257863)) (node (lf 3522871) (lf 9445669817824467091516) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134610055) (lf 878288798419763216) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810471) (lf 7527028270378879615000) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 9371873843126332932172) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485231) (lf 107763145932836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 113811198713999) (lf 864783498371137576) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015777091751) (lf 8855193846986918133790) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 1153037515030003762) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001717) (lf 8707800042780114944038) (lf 17249001717) (lf 17249001717))) (node (node (lf 101715094462613) (lf 109962102538312) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216607263) (lf 774711503206318120) (lf 69823216607263) (lf 69823216607263)) (node (lf 2089183) (lf 9445831918823750402056) (lf 2089183) (lf 2089183)) (node (lf 8658067521) (lf 129757942218856) (lf 8658067521) (lf 8658067521))) (node (node (lf 8486322021408760414342) (lf 7527046280379342618640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 9371900847131911159852) (lf 5302198343) (lf 5302198343)) (node (lf 16175145191) (lf 8781713106670514438158) (lf 16175145191) (lf 16175145191)) (node (lf 3391821) (lf 8781713142954398154832) (lf 3391821) (lf 3391821)))) (node (node (node (lf 92919001325703) (lf 107212048400400) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015105872015) (lf 6715398552731947221016) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297806) (lf 1826828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913489) (lf 7231952429390097743908) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1140973581) (lf 107213927448620) (lf 1140973581) (lf 1140973581)) (node (lf 35737953558569) (lf 7527055295275178770462) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777815) (lf 6936615357632695353352) (lf 1777815) (lf 1777815)) (node (lf 1153056760913527000) (lf 140748897910826) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1802428) (lf 1080980471888609364) (lf 1802428) (lf 1802428)) (node (lf 17114325151) (lf 7527172394363048755240) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 855777391849848844) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 9002857882564526833714) (lf 3178765) (lf 3178765))) (node (node (lf 101716168335497) (lf 7527091316375616405520) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485861384) (lf 7822347324439237607470) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976939) (lf 97866467393556) (lf 7449976939) (lf 7449976939)) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 7822338300747308433424) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 7527172407557188288576) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 7231970434992514236436) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1006739467) (lf 1080971123154092056) (lf 1006739467) (lf 1006739467)) (node (lf 4094058517) (lf 8855301930079440338968) (lf 4094058517) (lf 4094058517)) (node (lf 114912858317001) (lf 1099000915631702052) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153054011731837136) (lf 9445777891021384646692) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1220629) (lf 927841589735833654) (lf 1220629) (lf 1220629)) (node (lf 16845873331) (lf 7527172388865490616350) (lf 16845873331) (lf 16845873331)) (node (lf 1777865) (lf 107761266884616) (lf 1777865) (lf 1777865)) (node (lf 114852675792889672121417788) (lf 129754720993336) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 303139) (lf 684626316519211024) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 7600878308063751618604) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 882808885621522444) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 9445669815625443835960) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 7084261376612771282968) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 954868682440998976) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438094895) (lf 9445480653445977653284) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43432789811215) (lf 918841536971112478) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950965997588) (lf 9371873814539030609944) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1745107) (lf 14966980688) (lf 1745107) (lf 1745107)) (node (lf 134706416615636) (lf 140748629475366) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10671546515) (lf 954868685058244672) (lf 10671546515) (lf 10671546515)) (node (lf 1548461) (lf 9371900839435329765406) (lf 1548461) (lf 1548461)) (node (lf 1126021967398977738) (lf 8707709954294892953608) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9445881521099197104318) (lf 140750240088126) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1026913085091496068) (lf 7084306408210998558736) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125907840344261) (lf 9371846803936382615596) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 7674593210272011567118) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 9445804925813288452156) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 878297594512916496) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585063) (lf 756688308603781144) (lf 61027123585063) (lf 61027123585063)) (node (lf 12322920481182758518798) (lf 1080976069077368908) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140203773255855) (lf 134151425392676) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 96217938911367) (lf 1144021519011135528) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669479) (lf 6715389548831227346974) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 1099000916973879352) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249001657) (lf 9003074048749571244070) (lf 17249001657) (lf 17249001657))) (node (node (lf 119309428007061) (lf 927853686511222860) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114341567) (lf 7379481348182792060968) (lf 17114341567) (lf 17114341567)) (node (lf 1585337443753328720) (lf 9932275724) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 141304358904001) (lf 134156257230956) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 22542605918217) (lf 774698309066784784) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 7084369475098456277038) (lf 15503843527) (lf 15503843527)) (node (lf 15638257833) (lf 6936714443421567451156) (lf 15638257833) (lf 15638257833)) (node (lf 3408207) (lf 9445831958406169002064) (lf 3408207) (lf 3408207)))) (node (node (node (lf 92918464454789) (lf 878288798956634136) (lf 92918464454789) (lf 92918464454789)) (node (lf 855780147877691534) (lf 7822203197156533583896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523156041) (lf 1071979316391034894) (lf 44535523156041) (lf 44535523156041)) (node (lf 70926084153425) (lf 9002839860469435924516) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1140957193) (lf 878301994572759086) (lf 1140957193) (lf 1140957193)) (node (lf 4362543129) (lf 9371729702649489375262) (lf 4362543129) (lf 4362543129)) (node (lf 1827015) (lf 6936642379230459625480) (lf 1827015) (lf 1827015)) (node (lf 1153056760108089528) (lf 8707800044979138199594) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 2080563215) (lf 131954482577520) (lf 2080563215) (lf 2080563215)) (node (lf 140200551768223) (lf 918826691282436136) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990851) (lf 1153014971685486604) (lf 1990851) (lf 1990851)) (node (lf 3211535) (lf 9002893911361545863218) (lf 3211535) (lf 3211535))) (node (node (lf 128105521160357) (lf 819734305340571664) (lf 128105521160357) (lf 128105521160357)) (node (lf 119311039013061) (lf 1144009971320455214) (lf 119311039013061) (lf 119311039013061)) (node (lf 16846266603) (lf 114359142055956) (lf 16846266603) (lf 16846266603)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p38246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63c5668b570e0a2d2409986c305de1ca4424882f0f660b2c1ae833d1f4e0a847e3510f856e39c2886d0ef16b21d245ab510b859643ce41787b2a1e320bc3c250cb8d921b142c250c5824a008a5a5c4ed0f0221143fa48d59696432c5a590f311a9427684e884291ab2d2c8788b4b11a62354862819d137543162ac8139030a061c68180c72186059403e8023218a05c2884c6b916a543be87790a91695441e2ab836b030d441638487070b09440e26187070d61408e25f902284b7096c79851018aae1c2c1bb8742a1ff035423a44db897e153c26d50fd897e136a26bc3bd09ad43ee2a984a30836112287cc5950c5943de25f84d6a1eb202440350f38a4643c60cd8a4ca1df155c0ca819b159a293409c90ed86ee061a875c55706fe19443a0409b87ba142a04cc099000e026a851c5e3214541462d9859520a143a608f812916a612f428684cea18f195c32e85848fd743a456687eb218e2d2a3f5c7eb21522d62863c7eb16b2155c86388d311aa066c0ce8a4d137604e46818185018e430c0b850e98fd62d64863819516961d740c78a4d21cf0c441d350e58c8619242c250e38a46059a867c63b0e550d8e2ac83632165428629190a09a07050c681506b818e06123f5c7eb169641ac86550c1a156133a3dbc7c50f6d426619a9098a15b147c2f686fe8fd7433c5a9850d097a431c35990c102e2047c26790e3215a1faa871d06b159a063c5268311218e2d5c382874921a22d241ac839ca1c3180c11250df8ffe43764228842a1b717b435150d98d860d24394506ba0d62d5a86bc559030e0ca409f8145052541ae8638177219e2d4c86090c70e9212f4359850d20d6200441c87eb099e435608f8170a0d714342998705097a1acc2af906b21aa210c42287e9106a154c265871908562d3a835c55911a6061c194813f028a41aa86ac34306de1ca43618b48a19f154486750d3825205d2868c6c306aa1ca2867d0c702ed43362f686a0a197065456650c98d860d2485850c791a6235419e8b4b033606540ce8a4d159a26ec29181390ab2340c0c38185018e430c0b2807d0046431626283170239430e0938123004543062a58b56a17f0f642094837907220da3f6c7ed0e3a20bc41d50bd87ee42ee3f588390fa142e62918311214d42de41787eca16b0dbc859c145030d42c6382874b21321ca4857c837215b20e442350ab8fd620e43c150a98e161b1c2ab875d06be1cf2853c13902cd42962d9873a8fcb1f9441b50a38d8e155c2eb85850e12190c39d50a1827a059a84fc4bf0d7a18142c2509d908a1eea84dc13d0da60b9a84cc74b212f1c1438e50958272061a849c51b0df506ce01b81b2a12314642a884d88f27153c1de84d88ee301b43c988310ee1423e3048662a11b1c2c369873ca09f06a42e1904ea0eb06a484682df0a16170c83a508d8352074c805c6c92015422e2be857100a607523c3c8090f0d4226113862ca10316e484050878b3a18ca80fc5bf0c12407c0ec50858aa61122841c5790c59420602c81d8a0ff04f47fb507d8a1205a283dc5230d8e1bf283cc0e700ae142a83bc5b30cc541d602f81d4a0e704b4838c55102ed41be1d48431077541b60d6906b8d560a4a834c1ad0d5e0a4a833c5950c55419681a878aa0c714c40bb5061835a15ac149505f8ad615e4319505d8b6a161282dc3dd00450ee61d484c9077141660d680130525415e336862aa0ab146428550538b2e17d2828c6870be9413e02f81d6a017170c285482d8082402a380c33f04951be637c84f50e0120564168814a09b17f4316477990661de2825c3650cc51d963b28004a09309b402c82250ae207623b4c7690009411e2d0862ca08b060c073481b905a206a7f3c1a71fcd1e26222843f0a7d1dbe3b78788a08714f422641bf834e166c0df50418b4240fe0d381be87a70eac1e9503d80be142a81dc5b30be940e602c81d4a06f16940ddc1a7037540d64188792a067069c02185a7037d1d9e3b38792a0630eb402d84710b7a0f92817c62b205b17fc300853ea05705bc29f47678ece20442e6479d8f2a20cc3ce41c1834e0702814c3ab0086169c1e750278756010c2d383d0a04b069c2cd81baa047154426f479b90621e6a810c6030c5d407e008822488a313dc175444b88a214c4225501d883e113280dc01307ba04b42908412903b20743bec7fd0ef9406628c90178aa2136a693c77b0f1b20b43e541b9834e06e231ac1a70086169c0de4631905a1e32077c6310ad218d2076c0ed002203ba68ec04b0b5e071a12ccd151a3a0964693501589e213bc809c0a70a7d3426052853e9a0703340c24cfb99f6340c1518d0899f70a9c1528cfaa0031554800501184de403e30486648c17182c112500d865a1056387870d0b09103e20a84f3081d402e1d584d50b460f4a804c1a70b4e0702302c6070c0a14fa803c52102d14016290816a8bab20042e9c8390fd515862ea85610ba51f9641c88008edb1db43f250038aaa0f6420d849f08e940061ec84789fff1c2c39f4ffd8836111a7fdc35b06be2bfa7fcc5550aae2ce2334cd0d1a32079469146678cd215c43334ff786163fd6291816a9fe70894305816d8c1a14fa0b1c16d09ee058a7f8c13f03153fbe13d81d89fdb04cc09081529fd7141427a808f08213fa62be85691fcf00fc0e04fe582360a4a7f1c19f0365) (ReplayFast.packedGroup 6 0x13dc0c280d3171a07440e18ec3020e343a3d7cbb10e8a14543a4906b17662eb436384bd0df61acc7f681212181061e0c48a67031e2b840cc89d30f660c040c347858a3e17b437e41878ab2340c53387b3030e1e148568ba700d61eba3c2c5591a061ecc47385090d961b240c28b9903ae034c76481c31719061e2ac85150eb62ec45d985470e0a201c5cc86cb028a061c0c2834306f203545c68bab0c7e1cac42188450ffe20d42af8487174e147c8b38784900f1d6c5d98bb10e0a151c28a813322f221143c087ff106a157c4038ba700d6123c8c348078eb62ecc28a85ed22ce201c03181531a6f047c0b948078a3e11f45d88547082614143c2d15d066205da0c4cbaf03121d4c5d8418994ce1ecc1808a670332274c0c78ae10f66465c5cc8189174e01ac3c247af9a6e025c01c803d22c6460c89f8f9a8313063c570819913a6465c5cc8133175e44f428a87b30a3e451c7cf84ad175215142af87ff100e211440487af105606245d986c70dfe171c8c98bb0a28f063c570819913a6465c5cc91470f09465e5d7855922ca05140c3818506f203545c68667175618f47904785831e2b840cc89d302662ec45d7913d0a2a151c2af8803105e1e140a9811f23062ea407786111e3d451e0cc89d3031e2b845d7913d0a2a018c8ca8ba90a8a157c4008807107220243eb882b228e2ec20c4c5590d8644dc5c680d306e606228a3c063232a2ea42a2851f175e44f43b191470a0e45f42e39192a32b12b40895193975e2ea43088684a32305141bc818b8ab2062a8c7c7450a3e17b437f86c7231b2ecc3a48bb0a3170f6c2855189895212bc5d58ba907ae0ecc1f951879752054c08f9182a30b299c0c78ae1216a0c528bcc8430f5e156409986c30e5244dc1a191791719460e2a98172a3032ebc5d88e2d095a2ea407786111c6145fe24986111fb545f68a28bab0826104425683b122fa2ea28a2c3d9094e104a89ec48b228a44f28bec61122f71064219517981a606228bbc039012e45d6009812ca2e7106c2265171831e2b828b7c5ed0ded45b6069916b86e645a62ac8188a2cb155c8b251678a62154c87f8ba909022eaa8b2c14506fa061a852c6d12149458e2a8812b02e545862848166a2bf15541ec850aa2bb1d1439287050ec61c742f686b30df9456e0b381630a12018c37e85c707ed456615982bb1ce541ae28d88e711d21d243a98bb3175e1b1c37d86ff0d76428a40dc55920d50ff61fe850a8f97206c3e551578eb62eca3edc8090fb545563f8883e82d304f40b45153a1760fc2066c0c7019a008a8a8c4b1011605942838412a29f42741c947d3905e1f4a8a6c139011605928a5c84510861ca265eccbd1d6a413c28551498d960c2c37f50ff8ab20f6425390fea28f2ebc2ac88e70f66061c0c2837d06fe1cd406680d517322e340e88bab0c7a070c75d514581aa2eaa8a1c7dd0f9d133625e84cca2831b1c37d513f97520ecc5d6513d892612642458ba9174e400c5d5476b8d8e2eca002c0050ffa1daa89dc5950b0942362ab908ca273141c0b247f190121fc23eec8450fb943860d590e0a26f0d4c8905135a1ba208a899c6f72206428a898c4e509c60b3226bc4bf09ad1e4e25f8792a25f0efc22548279052209a896c4f70a121bea895c6c90bae1bda894c50b0dee17b41f2509586ee155c84a51278ab24252892c559030d448e5ab87fe8cd33adc0f786688f4f1f143d3512183860b3288fc8370f7944262ac81450315441e20d853e85cb0fec28542e385c6142417250ef825204f428e8166a1db14cc19450b58ab242d2846c371211943a623580eca16714b485950d38116401280cc07d00e2008a80bc4bf20313fde25e83b309952d6638290d096af21143d74b558aa2434a5a9c65716992d3e1eb87f5908a1fd42764b4d8d9a1b442c24b498aae441c1b585090e792d1e25f90168f871f143e147e390521f8a566c505082129362ac90ec93770d5c86748d586b21fae19e839c8f671fac46a8b570a8e1d845aa87450f662d1c5a48363159a063c0c98a4d137604f47fb90a1011604a45a68b5316a21ae440190b721d12d1e3f588d516ae151c8778b590e0a1d845aa874522122b345a38b4f1086147c4228b4d0ffe2d42884c7eb11aa2d5c2a390ef16b21c143b08b550e8a1ecc0c7819321a229344dd8843108a1fa43ff8b51169a022c884816296a3144c24c855e969f1fac46a8b570a8e43bc5ac87050ec22d543a28b47108621143f487ff223e293428a81990abe26ec245849909262d445a68b4f01aa400a88fcb570a8e1ecc09c8167221304a488490e8a21b130c29f48d381b2008a3f5d11f159a44343d987eb11a6063c0c98a4d1376148c37d85090d961b24362816702d62d2409480711fca2d4c0eb8b570d723e8c77182c31f15447e46a87b30fd6447c37d84f72229447e88b88d4a23b04e488a511b895211e288cc6cb0df52d1e2ac86c30e521c9c1a183530c722d1c5a880e5031144562ac9114a22f1404284911586ba061a3d9d0ef16b223541888305149a2d243d987450ec20e645aa8b570e0a151c28a86c30332063c4dd8acd0ab2062406980d5168e2d441a9848b22271ca4888d0df0abd1ece46a830516920c4452690ef16b206640c789bb159a15643d9834306a606240698b468f6743bc5ac87eb11aa0c148868311149a)) (q (ReplayFast.packedGroup 6 0x14840b285070bda104a8f1c13111ce23a425585530a42460c2f68123024e104c2078fed004613e427f83db077e107c8f0c4150a7d45f68be8baca3b3064c4e9517d975e45f44e9849d0a8614345d887530abe20042e98837232e460c5d4861123b2477e391833102e1477609d855aa3b70f6425b51d98d722ec28ebd0dd0fba1c1431c872709ce117a8bec131011645f48eac47d022545f65d78bb10ea604c404585210a8614342af88010fae174c8cb818902ca058c5d480ef0a0e18448be86eb0de21ae47f05197823e465a0c4c4ad031142f6282847a94cf0ecc2a490bd099904c609889d30332299a8e9c13305ea054a8e8d1550e31457635c8718a2af42b48ae9156a39f03840c251cd894a464a1fac7d307e9472e0208172a393152c0909196a38f14f422751c58d961bfa8e1c03d012547062f985eb079d46fe0278092a37b0ddc8ddc70b0e79026e02b809aa3731c1439351b7882246d628286fea36714ac39351b18842191423951a18072024a8cfd0bb09951e2e3b2878a8c0b18142378426a3270f6423a513d87aa0f6489e518d883e11228c4c3d708b51fe62e687f9102544f68cf8baa9ff700f41e64e2f8b3a18b20c3c41d0a7d051e0a38ffa826304c423e818714ce44f45d4848f09022e9c5d5808d1c5e044289ec187227a04c423e88e711d246245d3848717564316089807300fe43128c4c1870262461e23e9171811a044a8a5c5d5099544f65338131175e44f48b850c58836154c87d844d021e05cc31180cb218a0f42717c0d522e13866046851f0be645123c0c3b3099a10cc3ec87ee8263299c0c78ae1232638640838185028a2e648b4813100c646845d883430a2a0bd41bb815317661e0438287490d86452a70cd1a114ce063c5708d030a2a464c0c388e711d22ec48d88e191c5e2eb409581250046031c0844e2f9752151c8d98bab083238bc5d48bab0832151c5d784b30ea6147c2f9855f0ffe20043ee87d722fa141c1ea918d030938665339193031e2b848d091b117522ec42a38515030e466c5d691b3175638640a891b5096246245d387d10766461a8dacba917622ebc07786111a0146ce2a384a709522e9c5d783b30ea646068d784cc9c332ea45d8854708a6106470c8e2f8bde12c45d383b307ae13343f487ef0ba61f743ec880108b210cc2af86370c1e1d1434d4e1997522ec45d780ef096618443a991811c321b9c35c8e2ea3632ec42a3851511ce23a42578baf0ea6157c40085d32362465c5d651b18aa605dc8c18d030ab212fc09581250046107c063853f063645a28d0ca67023e466c8d051af8ba6454e400855e905715241d9915309991db63b6882aa35b04fc01147298e0a1ca28d5c6110d0146a628f85f322a345442085189896246245d34131825e04c40c28ae0a34f168c1e751a5883611ca8d1c63d08bd46860908baca33f106422d519d8b1a3f8a8c9ca67031e2b8468188e711d2464c5d691632336049401180c7021d466e2a88172a33304fc08e519394ce063c5708d03030e239c4749193022601fc0468ba7021e03540638bab00460f5c09f84bd1762151c28a90b5149a1ae45cc8bb3099e04cc36187f50fd1465e35c84cea3270484533518f8c0a19928c6c0bb08b5461e2e984cca30b00142b251798b320f3a8b3c1cb05d540260219008a2b3106422c51518a0a1bf28a6c52b0e3d452602083cea28f106c23a513f8c760d4c3965137887a14fa88dc7051375440e36586fca1830f6420550a5812e00e401e84dca14700e401e84d8a143051c84fc0550a1541be1e390f6a09316742cf86f7203f1414205501b807e13727fdc14100451f5621984590fba1f527f9c52322b532f665f8cbc9fdf1aec84f4fed800e406a68ec1ab1fe520e6290915090671b0c89b48318eb6428a417c5111fd920a615c91589043155488d41b38b2606ca40fc1ab209120662c7906e901f06ac80f480983ce34723e2c35d1ff508560d48fee838f06840e341a3834608521dbc3a9076d0eee1d483ba899f12f426744cb897a132a3d6c7c50f591fee40487fa8ff320cc3fc476990661da23e4c8330f911f6641487d88f4320a43d047f7905e1fda3ebc8390fad1e7e41c879e8f731ee441047fd8f7220623e6c7b90f991dd63fe87748ecb20c43b2480d9062207a2b2c80f0ac91fe6406856489db1fe427647f78fee13b23fdc7fb09d942462d781c98342072226bc5190a9e135a840c557214941ae2919148a07314848a65011861642827ffc4bf21213fe60d490809fe306a481c4d038ab2340a7f2c5bf2021182e0d5860a9f37155c7ff43cb87560f2a1e8c3ab07a11ac626186b0823b131408e41bd834e06f20ebc1a903ad07660d481d883ab06a40ea41d38352074a0e8c1a903a1137e25f84de89b312fc26c44dd897e1372213c3af084d0f361d583cc879f0eac1e744758aaa11d21f2c3ad07c908960d5822488ef155423b44738aaa11ca23cc55508f111ee2aa847a8e87155c3a1473b8aae1cea39fc5570e7d0a4e0d682929a1f06b47f241858ab2061239ec5570e791d062ab8740908b0dbc88448438d9a440a403c5591ff11ebe2ac8ff08ab7008c861813702c906260458112830f299c3d99185031e066457089d30312061c2ae855b100e2e6417d87ae900f45948c647af8f66463c5d3806b0ab2340c4738b990f5e) (q (ReplayFast.packedGroup 6 0x2aca975c99d0926265a974c40b04061032973c73f0e821b4488252e58a8a157a971c5450926157a970c545091e157a96fc0e101b6008a96ec6a308d61a6a96dc1a9034e082296cc03f0086136296bc5750af6199296ac5690cc94b4e0ec86d10b7e1d0a968c07f02254b3e2a890f6a59b193c25486a0a597154493e4f3d8c763cf2964c52b08b14b1e01c820891a74a748cd912522d204ac0a188d2a58b14cc19552c3839a1712960c4b120514afe1ec846b08254af680581d8a57712e43c984b6a573141c0a18475256f108c01152b58a0e062a3c9c5190f254ace3008426a563089430486030d3d05ee2a8812b02f5033694e80cca55f165410440cd819a45a2956cb4d0e814aae06480cf00454aa603f807300454a9e8828b538e7a2d4c39f52a5867a0e8a3c8c7fd0f214a8e1ae83a2a54313dc2838410a53f12c459350658b1a3f8c83281c6a4eb023493a529d827e449294dc2a105954a662588112a52f04fc88a5295842e092a949c2391c054a462e7806d251f1dd440b528d8fba1204945c41908b94a260db8b4ca50f14f439f51ad828646b2942c35d06760e8a633c0d322d12fee633863d17f54a0e2998b48a50303948b4527f8186371a93ec33d02e949ee0cc89b68f571c243a142bd899e1eac15e52799b2608ac77a4f839fbe3e0c1528e9c8c6318c43bd52778c2e1c7a93ac5f10962103a939d27324ea3ba411a8d72a4eb08a41158d84a4e7394c6b2822f1c8149c608c8148a2eb001c8ba526f807e49b62d281c0a4d7002400c812ca4d309cc34d526780820f4a932c6c32223444439645b78a92133a2dac5b70b6a142a931c543099d49461148ef6a21f4944931910f1ef1498e15082a51d19494675392511f8149862499112a4bf046c096525d876613328aad155212d496e0c78b0ea4b31ab468752578d56343a92ac3290c160c9a929c0090449494614e8f8aa49f0d6c926c2170655492e2a98176a493087c2c247b78f6e213a3d5c7f10f55491e361910ba21621227ffc3d9094a104a1e2c3c502563ffa922c6510e81490e18286cb244d49068ec845ea47f147c2f6840aa47b16e40ec523b895e043291cc28f0d7d48de0048092a46b0d841cf5119860a44623c0c50f0f0148ce31d872ca463028c011481f8146207a917c475201d48b6304826f0449411e3019046a45711f435152298ca23e6a913c761215948963278472a44716cc88252218a12062a90fd1050e7548760e58206a437167490cc5fd0b09485e0e5820aa42b1d748a052058da6196c90252138e160ca2908c55302f1483e13d8664a41b349c1db520b8be61bfa904c2230655481e2a9853ea40b0d94882873c8f9b1f343c852038bde1be2900c65b0caa16128f3c59f079d2ece06d818497630f942854baf8b460f2a5d6c41f089d0b3609d809482630b340988bab8252466a5d4c70b0e852e9e1ec8472971b04f40b54ae184ea403a4e9c08b02c50b361668bb091d312bc22648e78d8a1ac2166cba9023e479c3a28baf059a2e9c5d685430a1a1d245d986c70d72133c3f487dd0e161cec32788e7090e2eaa473c13111ce23a431b864f0ca22eac5c683d708be030c0608ae122ae274a8ffc4f50a1205928fec523062645848f551f98b460f425d4d1e70e8a2ebc1668ba7175a150c2868bb10e922ecc36386b923062ea424783b309961fa43ee91f923f71c2c39d51f98c6e193c5d591f787ae45628f5c5230bde0c4c37f51e7859a479c8f58bb0a3eb150c286848f076646028f9c0d1004547c62f783130df147ae08f8ba7175a150c286813123d6133c2e988010abe11f424d8487091e274c5d58ba9024e47be2a990fb083647b61e8859f089947ae35c8baca3d3036406f8022842b016410a51e7859a2e9c5d685430a1a2ec48c18ba9227b123c1d9855f1002174c89e4ffd89423ff28f2c75b0d8e1bfa8cbc3e907da34828bec3130112058a8abc1391036340c8614fed8d8e1cea5d7c2cd174e2ebc5d88753175a150c5a888010ba6143489e83b31fda2ea289ec6b909953fb65d685430a1a2ec48cb9182997b0a3c3584b998d861ca23b5c5eb0b091c862d383d289d304e40c242cd91ce23a4098917d1fda01e404589d3175a150c2868bb1059a056c8cb90c30ba642dc35c88011076150c28684e9175212542af87450e921dac85644e98aa612ac20f8177089a0cc430791570e4213ec28087030a7d0b368be81311fda022c4e98bad23062ea424a8bb1010a01e404787b30a42150c28685ed20222e6465e84a5175610640c98ae10272449c0c2816701760bbc16687ff0abe1d2484a8bb2859b0d0c5ab87dd08b613a427382cd03860dcc5c64cbd826240444e98ba9092a1ecc2908bad197a102c31a83d30ace168c0eb86b91faa3a6c0f08ed8997b04c48088b9913a612543d985210a861434283850503262b848938185017644f43ee87ff0abe1d245d9837f171a070c65e5157826214848ab51e38a1205aa8ecc7e3100944a609c816a9fdb04c42908bad0a8614345d891e3175247648cb87e90ba61f7440085ed1fda11f4258855f13a61d143a4819317662b843638139030a1bdc05d882d227a10427f6cba9026214845d685430a1a23a42f68413081e3fb4283850509f213fc1ec83db105a2eac89484810e8a157a8ecc1310a42059409c8ae123ca12c48ec51e58262) (ReplayFast.packedGroup 6 0x12bc22447ed8d721fb426751a986220e724a7c54d23bd23ce28d92ce861b4ffc475834102e2047c12783ab001e15b47c093fd207e0c34044839d074e0d0c3a2907f235205dc2a088f312ca25ac48e894f0e0a1b0c98448f38c2225dc8fa895491d723ac308861711e523ae4b2861311d54ffe2a993eea7fb003c2b68341049e40fc18693fb86be0e727c0c5511f014fe642393f7906e425a90ac3110a4648529f8c50d27e14fd62bd856d0c56154c31693f3868205da9f8c6b923a14fbe1d583af089d4fb62568448a7d74bc470d82971bcd4fa6331847aa7cf063c0c98852a7cb18f431c8914a7c712c49ea53e187560eb42908410a7bf4a8480253dd8bde082a9edc1af1ace08dc11453d9845a3c7a4afc30f074d254e4af8481091e254a4afc95f090e253a7c0c51d1f014f5e3ec8804a7ab0eac1d6808b0a4210329e9c4a927a14c662909318a7a30ebc1d69224a797003c00b8097250712c40484e4b9c96348c72d81df1d6d48fe1d583ad247d05263a687590ea616143a289492796261c0a4928302e505262ab83ab0d8e05247bac51b0aa213620a4c8cd0d7e0524291818f114505267ba8148a79f146c26c4149898200841d680170a161bec1888148a7971d343a9866d0e8a4f2a9e6c52309820eb4365813d0a154f2e2c2800f0042261c36393cb0252228c0cc818f10ee23341b5874122d24cb406a92d6a7971afc09683110a4645027c8c31121c53dd618286fa9ed7064c4334e89831e22ea73ec6cb0e8139b67368e891cfa0a747c84e89852e0a547444e6d9cda3dac1548f74a7930d6c1d153c792720ecc4a053c58196108c23a53c38eb63fb29e0d31f0c5617fc39d53bf8a1a157a8e8c54b23a2133a8d5c49723554ef625290c0a77718dc2e3869aa773072c1b682eaa76f13541e853b58e9643623b5c37523751c8e2ef876a8e371c6c2938722a767184c340532f8146182499753b1831e29ca9d7cb7515a60d545b253ad8326264a9d5c64d0c8e16129d4ccc111754e9e0c78a9aa74b064c0c789a098ff060463f53a3800e0024078490f921e24442c253a19636063c550539f831e294a9cec1ad03560cb29cdc6b10b0920260d08808a733014c04853978a0613c40b253958ae208929c9c7910b9928de0cd8a369957066c51c4c79995608ac63c539185ae4e3e2dc81d2a71b31dc645823519694e2e3a88bdca713166c100803b03794df60fd937c901b203440853878eea1e3a637c75118dd4e162df81d6a7070d841ce4cc1831e223a638cc8b18e207b466053818b72075a9bfc053009e0a0a658cb1707662c42652ccb119160774652537d8b724dee02981d6a6f32fbc623863f18714dde0c98b1aa6eb16fc0e9537380b207429b8cbe9017e27929b7c34f06aa2f7a9b6c74917e14dae01c8094a6ab16e49aa5365991632c40ee81e903b60b24652936518e14da602981d4a6cf014c0e8536580a64d8e2dc81d4998b322c66081e1194932fe65f869519912d9e6628adb06a22d9a662c35706a62b4265bc3e70965097e662825f196d4d862898c22a6bf18c4057535583aa005c2c2534584da4d1263dc04b26a9097e128826304be31ec9a28ca4a6bb16fc0ea535b8aaa15649acc04f01e14d5e2d985550aae17f43438660a6ab16c40e353538cda4c7a9a8cb6d09022daa9a7c5cf0ffa1e629a6c04f01d14d2e24089c2a6934d2451b819913454d260c7819313154d1e2df8ff0a68b15542ac80a32687016407842c9859232c29a0c5230dfd13ae15582af1d150b2666081eb19150b1e16484eb058d4cfe0f68d18a67b147c2918096a67705549385339814609b4112533780660edc69380b0a41f17f42df868b08d6483a99ac0311fc54cce81483cf007a0832998c40320514cbe13a82249c174cbc70582b51cc54cbe14f829d1bb94cb61b38c66a65718fc395532987ae121c22d53278c7a122c22e5325831e065454e53218a121cec39e85bf04f20b840ec4e17a642385c73c82a31ed1313e6278c4d090e3152991c2af0532393a990d3211c1e0abc7345321852e0a646f14c498926122c24c8c48989f12042478c4ea63f17f4315517f8ea645fa98ec05102aa35b2223c64b07be11ca1e3c54f0836128431183c7088d4c6e2038599007a0f428a8c51f22a14c66045883902ca179428383d308194c5e2ca859d0ded4c5628984870abd4c4e28993118a8e157a987ca9709ae2a62986c48b0c724c2c39384e309ce157c8ec8458a617212c42687e321ea1164270855ea613144c24c9112a60f361472982391e5d4c162f586fca60700f42cc8407079d4c0630185a1047e18ba97fc19314794bd611f92ec9f0304a426c4ef9904e2012725ce4b03da07846864e4ba5ea3412722ce61046a36526d1ce5f046a364a6becf2d1b1a08d472d4d758c9e12d43514d6d8072025a6b3cd6d1afa35d41168d669afb08cc7224d6d9b463a1c1158ef8845308a411782351c9508a66be82291ad9365e7b98d9704763e0297ec1e11ca5297652e818f15ad4bee13781d29c8b08e472252f99e263c9414d8299052e3d94704926f1cc14bde1528e329f2f3e5c14b8e929e733adc1628f38a5eb079c71a52f39dca3c341168e4ea5e34bc49798e6f0566376a979c2b1055e3842978cf6d1c160aec73152ef9b0208ac72752ed8b4206ea10ac5bf04294bae9758495093a)))) (q (q (ReplayFast.packedGroup 6 0x8aa85c521095a104aa84c4af0225541e5168a190766288a8f6d1ed089148f6044816b041a081409d923caa0b12bc22555038ada008aa80c4af021d53fe20d84a30899253e41b894e9747185c3088ba2a9fb184c38d54fb80b2039a8fbc47f23ed53e61de8f80a9ef45d48d054f589f214faa79c3bd0a32416c03a840ca9e30ef420754ef8c263d7aa68c65129a1119e233850aa9db197ca6854eb8a9a1c7c2958432a9d312c435154db8832536a6e8cd951a5603d46e854e7867e05e2a72c6d306e22ea2a71c59f0795538619f8170a4ef0f64253940a9d27153419b92769c533dec71482a31d25537e3298476a9af40a4a6b83cea9bb183421354db890a116a914c375245153662739158a0b70eb482d54d78b3e091aa1cc33728715356307871a8edb125c3b654d38b3e165420547738ef21dcaa68c6d306f61d0aa67c6d306f64912a66c6110e31532e369873aa99304843f65013a02634723b8c80900961dc2a63c53302f150b625390008907120c061942ca98b1f8c3f754c39d4e38cc1518f8aa983044c2358108a97f3e4c15a8e7e9c17382c7398f6705463852a5ed2a102c952ee80581d6a93b159ca4e4ff9840a3fe410653e98aea0eb42bd83af27d152e602780e686d30da4922529981164a62643cca3190e0a8c66c54b794b601a44cd54b588061004106872180861c82a59c3cd008205c2a58c3cd079640a401e8599041952be345873aa95b00fc81f54ab807e5202a54c3e10a15529e0e881d300ba402aa52c615015a363a292c3dd1efd10e60d381ab048910d621a8525087145e62009178a9471c2c19554a18b3e1804315549f8c0618aaa4ec5710c55526e01f812ca93313d427b82e6a92f0f7403d8410a92b013c0485493958a0ecc556549189e214faa47c56b0af218aaa46c419090218fca45d30b0e59522631f80c12515521e02780c9285152160cc89a8a907120497254818b420702a3fc30f041547ce06591f2a8fb035c087547b843a0caaa3cc61706721c6aa3bd033081d51d601f8567207d51ce2d2903ea86f1a540875017a02e50daa38c5510a7d51be32980d708ed51b62aa83d91efd1d7e1b2875f074551ae10b8280a8d3123c555435f86be0e8aa33c48f092a2652a32c35f1f35518e41a90dd16b151861a08170a8bf064c4cf545d8c4216126bacd750d35516e0cc89b8a8a7064ca2954598d66452aa2bc48f092a27d2a2ac199134d514e0c78990a8a30d7c8dd44378c2e02b421b5403894a500aa27d157207151362408c36a89703540c25449833227f28edc41123b6103aa23c1cf0b895116382911299cb15142478ce4a887167c93353c587b24f12a20c0d7050d452e24783b32296157aa1fc47708f60f6425d543d8b3a1eae98f87ab0c5550ee2ab870b20260caaa1cc6170e3550de81484de942f123c50b54358d664ed628e93b499cb0fb421c4c7f98fe3392a19c33f02ed50c641387bea23f0e4c88f871a8edb18f4a16876d0d0150be24b863d285a1db48d5542d8c7a4a2aa15c0070012039aa14c1250256008aa13c4311e81176e2ed85e7220950961ba870b28470cfc9265421875a1304285541f83662822a0ec6150d01506e7c0851d234e4ed28eec4f723b9506672f8f5f045a3bd2a0bcd930992357a776cf4504663bb208ec1370239458627a916080c304ec03054158a6605caa09c1ad03520ba2a08c10f0d1e0a12a07cf291e6613246fd513989e644e2a06cf2507163cd278bcf1707160e1c7934f179e2e0e1478a540b88261034a04c59907a5501e0ca9405833a26da8cfc19d032a26ca1f8d19f07e1500e3298ba6a80324bc49690c2a7eb04f404493dd860e05aa8b3c37b0da604f41839166a77f22d445b8022a76f04ec03c8164a76b04a45a3536f86e644928c9c0d7094e464a366c6d30d9a0a4a1bcc14506f2449292ec54924b94d560a1811900454cfe2bb81a9035615f43308280a67706540ce8988819f033c0398108a65306a49aa530d8e9a4c328ebc74723ad1816298860494cf143c533482b8a1e20aa824c59520914c8618793dc989f0d5c9b74c499892313a97dc1eb267d44fe361913ea59304fc0c244eb856613aa927c33b249d446e3a3911a91d3154c474482f85ea20ba6cec5571b394ade2a193bea393168c9db518d8e0a4ed282ac5bf25f53eee02e93209f43014499d48198aa646320d9c5112391067e0cf81b2901f00cc40c46af84de203a356c6ad0af215cc33286af0e853e6631c92c90e553e3e23c847707c24ada7c2cb510932201441386848e7f1b44366910521ca1cfa7bfc4bf20a93a1e24383d708b139ee29f8605814a18123eac4190fa9369620c93289b3b13041d685230d8e142a6cccf8f1b3610c47c6430d867a0c34673c761074d0c3619e924b061a0eac7c0800f0ada40fc2bf86bf0af618ac12788eb19a3334467382ad056e39ea673cf8f1f760ac4743430d867a0eac7c0857f0ada1afc010808920fe0e9c149876102ee154c9fa8ce71b3a3c1414d8f8f1b360c347c64ce787563e042bf856d0d7e339c6cc82ad1e05339e150829519cd36761d58faf1b4a0c347dd4d9987563dfc6cc830d1f09339e1d58f810afe15b435f8fa11f323674186c30d0862259a475c8eb11ee259c30a897e99a33e8475082a91f75326e6688c9b054a339a9fec0890be9477e1d583af0aa6) (q (ReplayFast.packedGroup 6 0x8c46b15387805a4e1c0365635838e000c0d154f3895a0f143c983bd10320494a799428a3571d1c8d5528186ce4a027ccd0dd0fba18e4af381811f31584e2e99612ac67013c9b542cd82ce0b340b152cb82524b2ab18ca05032a26bab17d62f055e0a8c7b7562f9c3a0a5c70953ad83be3afa99dd33b275a28fa7bccf792c5e37a414f8e70ac5f0ad414e8e129ef33a3471382a31ef158b66a183ed1f6158ae1ed8410ac53147c25d562780260064075562580125892860c35b2181589605195a4a70f4e1c0cf56238c763aaab10c20d040e014c0ec561f86ee46ec7cd8509265e062ab0ed041049606e2b0dc83f2c3343d495b5503834e540c81f5617807606fab0acf5b0cee3d52b09cd3724b958462a983beac1f012401380f500d957d62c58809076e1f243ca4237846e57d2b06ce7b24413db6b068e6f1eee0aa47b6560dac1a3a2c14b8f92ac1b0a5414e8e7eac172c3c0c98a00ac1305ac27e85030a7d581e0c989dcac0b064c4645603ab16335ab00c12702e1579e3ee90dd2bcd57fe8938175072a429a134c1c304d14f1686e87dd0c7e4f1439355fd80220752afdc5230df557e69e786be805f00bc05755f7813e02ca983cddd054e39fa11bc2371b1e08d49834237846e08e46c255f59cba359411d9306abe7402c5d855f1802e0054009800701c64aac25a55efa7561a6a860c33b0739127e24f90c0abdb1b0c3a89112a927524c55b55eb897e57aaa36d15f28da57ae26186beabd30cf40bb46d38da61d0aaf3c45f08ba139c8d955e5851a0b4401181b50411577628381849da70c0c8694eab86a6070c7694deb856a0adc14e8deb1d7a495c755476985ae5772055c3a90f2a1e5c3e487690eea0edc055806cabc7009c2c384312bc30fb41db55df847e5202aeec27703e20742aedc05700b6142c0af851b22e9385670a8e1b056e3772aecc3112681575e363875b23d557562a595d38d721fb427190b0aba3183411255cf831e298aae6c1950261572e06a8b90ab932fbc3a98becab8f30243a98c0aab8b245ca09c13d0d96504aab1c7491815504e185941298db558c3a8875718d9558e61f87491881314662887490eae30a2a92c05724e141be35e851b20dd412628f9048a4c7143493154a18a1a558a65ec6cf197910fe21f94a0a4bb143c92e53b78a424eda862c4a321894c263a69308a57304fc95c50d7aa6a435a228c4510dfd1126a92844886d31b1c3ae8368a17b42f43a055c38d42110434d55c18d561afa8dac4f3236948d61829234ab7f56fc3a88759146556fe507874d141556f6194832d04e20e02addd31b007a0f442d186fcab731ffc98a55b7867e4842380c627042e1c02adacc690eb230faad9c1b119153146613875118a156c617f82f5181556be1ba8ba8ab5b19449e155ab89164ecaad4c5a50d7d569e18486fc9f0b17247c255a584964104122557d867255f2ad1c6c90dfd568635c94fcab3f151c28687eca7ef4fdc400559d8042003c096559b8236526a5bcc9c700ce2de2accc59b1fcd565e0e6820aab2b177437f5593862e0baaac8c59d0d7d563e38c82ad0e3d5636382871e88b318dc22c558b898a130c1495589807649b223bc65f08ed44be256912e9f331cb42738f98ab0f17bc18a55858eb6423290bc5ef242d560e11080a8ab0356046238753188956063a687491885553e3a48aa085f70bec4195545aa9e5514612554f8932553aabfc4a3021955f6309871e89b7146c26d557b8bda103a65cccb90a7d1ade35a86b70ac955e61ab932aa9eb1c3c32294d98aaa106c25094f523494f1624094d88bcb129c9e245d98bca1762a68c70b29a155de27b82ec8bb317642c25575845e3bdaab9c487155555c62a3871eaadf12346105569aad2280c24e8c24aadb113c225841b097155ae7268ea3046635baa57c695295d55a624d84991415559e2a39096a7730c1c9dc55658b46113a23bc0d70946106c23b55638a86132aab0c41b094211321e3c4bf0aaa106c25083c6a20f155488343c987921362a01c41b28053ff62aa841b0942111c7fe86230c3e4432aafc7c9102555760338d20aab71554223910ca39314f422684ab0a7a47240bc51b19032039a1dfc4a10836111c2aa83d92362443431183bf1ff944362c2841522190d9636983650e81489620d84a1244955662549224aaaf0f64a98554589325512aaad1d92629554e9558108aaa30324861554f89163082aa6c3df0a1552362a2948caa9704a40b1544d89265132aa4c84321c9478e27a91e28e7f1cfc39e55478932124c60f5545890e30daaa1c48f17c955062cf83d2aa7f063c54b44df837240cc09584dea393113c8d3c04123911ee63dc8798a1fb13648d390fcaa7b00fc0dc51ef894647baa9dd2770196400aa9cc109022602ec23e845aaa6f3be43415535835a06ac1935533807e51caa98c0d70ca62082a97c627049d47862aa841b078f0f1c22391e0aa5b1b4c1b88ba905da3f94197552b87ae11fc1f9552980b2075a890c13506a24482a93c59f0b3a43daa92c59f0c59451e2519146aa470d5c5f2528b8902030c9455521831e2a62a8fc5710c5954760448112aa370cf492555198a961fb2a8bc3650749545687a9314aa27360c1198ee6a3470f5c8d154fd867253f2a64c54b2991544625683bd0891543e2408a9aaa1b043c08980c9009e) (ReplayFast.packedGroup 6 0x4e2c09856c382b620b420856c1831e2992b55c3112d5629d43a48a72ad575b04b5596c10e925acab60c7452d7f0d7495243c78a9e0f1ab5ec33d27915aee2a895e8ad730d9c46956b782be055c28556b5a6e645a2855d0ab02a5137e81b84dead67063c57656b18eae1d645ec538b8eae4e2ab57c12118315ab6243848117695aae0c78aeead534c5c319534f8b2a1a1c316528f80920fb4036928f0ac1172eaaf85ca80df2fb43ab8bfc8053053c014806e8773079c2d783ed005a163cafa88090c2a4d3a01ac0350771072602585af03ce0722b53c05102b202423e5c4032d2a024a30cc7cb0c311d9e2d78766ad4b00f48f356a38af2167435f855120595a8628286f6ad3f1bdc36586c505255a76aaf856089a33f9c93686bf2bf2134496c569b87ce024ab4cc0892d115a5e309911ea77304f49dc5695a8360f328dbc51f236d482e28f86cb0612482a3e6c7cd033d306660c925ca323034c8c85693a35a142ab48c6cb0a4641ac82986faad13148cb44553987ae1064a9c4435815a185c21a568f81120422b46c7df0fc2174c8799131a262133ab45c1391b3910de20c8436acab595495b44618a561182b44c31302d544ce36391328fcf148c363875b10621bda3d3c7a70fcd57fe39484951092444c8799130a893174ca5052878aa204a428e95fea3671b2c1745153a62a18fc3ff87dd21ba42f68d98e8698331fa43ee91f6982f1b1c8dd4c138dee1bec3918314981f1b1c8de4c09a50e42f2585c5f32cf12a4624d911293fb1aec35e90c6924f1d441a6948c924b249460c47ed8a96143c3f646078c0e109a492d44922a6302449289270a8e06540cd819d16162a444fe944f2cf62eac6078c13182e144c89e5449a2a61d5c6045153a2a62a445a4818f1615306e28f86fe982b166437b4b49a2a62a44492892706ba30543a28c190e92306c5a48f9b0e0e1c24a2491250a1213dc8b4932d019a03548b186652d0f159c2d986bf0ded30568a98a9128920cf41ae916922a62a4428a924b01aa41c46098c15182e1514240855f18325a1640096838ba606cab3ec51f22bd595e2a284812cad454e88e8b0b22a6064c4fe53f38aa64fca8a9d51b0622148caf485511832305c35c967d182e143460985452296303c04590d313a6141c08f81270b6e502c2e9847d22a55a0609b90e2acff47740b5567d98321d248548c1aacf7154c8ab8172acf3147c209567788d6199ab3ac553286559ce9628176ac6b06b40d482e2abc3162caf04fbf8e160ddc1954dd38b6217ec12b96348ecf1d9c0e34cf999f20fb46e9469990621a6277dcfbf1df6095c76852b586fe03943a1853d256a11eab38c749141d59be365830b0a4641ac37d85972b8153ae8f482712539473e09d91ce9fe70ecc28785490abe47d4401811f0fa63fca3f7c54d0a1e0ecc26587ef216e05c43ec883b066253aa9b5c05326d559b608f9518acd7049c0b95669866a184488f5667814a03aa05bcd27016d597e07d80f719d9591e1f69336ac7304ec84f551f83ae056480554bf88624cdaa3bc2331c814d562b3951ea473142c890c3fb00aa0f9288cccf501fe356288bc63b0c7e2f3283acf951d1a077476850138a1e474270ac5b30bfa0522414ce15105252fa731c2b71cc53d9e1508f6c9ce739cc14d82b11cc939ce73982a51ecd33461ac8d0e8c8b19145d34a2f896217b4a3b8e4a945b01c40458159176128ae29183132415287e3468830942b0c848094a09a94e0b7483a49fb8fba43748ac84e70e4d27ae30b861117a5276e09e82e6938f0c0c46a43a1ac8e28248548a2f2cbe0e824cdc6cb06b20c4409e82e70a464464835859724710e86b238a09067a05c4b238a09143e266c18888d5074126ce2b385b910df1afc37e43a1ac8e282450f899b067a44744d98311215228bc4fd86c306aa28b45cc884921e621bc1d0835b13d621c44af89c690e30bcc890486f93f6591c50490a9145e0cf450f899b145a44744d983551732211c41b85470e0a1b0c188887110de1d8451593092afa28544ed9005218608740bb85330aa60cb4125948f1a1d287eb238a0910e221bc0a596672cd259ac9358a2d031e26cc2ac835d2bd2449494b91170a5e154c87693550526287c836803f007215ccb3687611456523c3088cd1061e1bc4b1c8e4b138d59b6b2392a3141159ae0b89669ac8e0cf45045667831e42d44d9566586ce0e8ab31c367073959861b083a4acbf1d2451650cf8e0a433ab2bc63f08324c2c995558983964874ac4820aac8f597cb238a2f233e42d4b2b565fa33e066c4cd965d82724dbab23c19513664254b23446189ce1182b2dc1870b09596602f81d4906320c438393c2acaf27ec4f583450ea2594c5165655abce1ffab29cb992ca3213c3e1964f866a59361788392ac970dbc893564986e60ca2802c13b00f24012b23c19b133548869108742ac8b188c2c25643a14643f2b20c5950df158fe38287470e4d58f60a29124a96f0d6c1124b79a96e2de40358065142952dea5b8aa8ac7716641e8563989ee0b7474556378ae217d27bbc62708953a2e82781d700ba142a737c15b02e138467378f772c6e0adc14e8e109cdf58e47378e8b054e3992737c29f057239bab1ccddb1bbe0a846f356379eee38341528e249eef0aec15a82a31eed358e0088009012108a66b382290476))) (q (ReplayFast.packedGroup 6 0x219c28a90a906ba21ec8b4833d0e9202ec07596652bda21cc2af91d70ffd481e9ff886d003a005c246819303320674b86887f111e481cb3a835d067a228c453888322d21d2405d80eb2cca227c31c91d710464ecab32c7612cc95c369ff801d002e5c34b7c88baae1b59d41d58f81240e154c88e927d11a22314457811f119a1d2438283392b3d42f636190bc8ed71b1c3ad876aadab02fcb6a570b8c721b0c393523f895648fa85ec63921795c2646c890ca79f153c9e757078d8e1daab82c8cd0eae22ea495c92b0e9224bab81c6c72dfa4b5c8805701ae021d443ab8986ae0325243a4894cadfb1b1c3ad91bca7ff15ec2b691df27fe59d431652078e16155c1d784c1240d5bee00e80172df313a4b2e80eaade32004a4156e792ce595c4c356d5818222cab59c19b2b3959860cd8894abdb12342458872ab3b067442955398336227a9f6c8eb1ec13c067518db104563c029f5d1df11294f860ca819d10ad4f6e06984e8a60f065445f4f77895e3dda978c343224d4426060845c86fb0df48845217832623325a4c3631691452e286914aa1d706644514df19be24bc414d82a5260d42161d583af0aa64fb2775c3052cc139fe243965484534f6c1144e639dd6395270dcf6d1c36398c7394e1b9eda0ab47394d9d811e17cc9f049758ec247aa4b8c6b9219125b617b8392927b06741d0492181d6061246cc4b1247d2306184921691331b1c3ad90ea90db21b444c88d9033624f2436c8d9127a21b44ba8d9d02722302436c9710a46236449e886d12421b2cb5988c090db1c141d58f8112da150c28688d9127a0ebc1a495ed033a11f443690852a7123060ca88c09be34bc49f58299054639fa46cc8d912420c14b5d8df12b3a0c341b18e1a9be323644908df120222262b11c2012c2d37c62b6857f2d761afc4b689710d72003c0908df11bce51840e04e1bac4623026f8c8d912420c14b5d896d12e21ae42b6857f0d7e048470d82a9067a389246cd6bb12da003c2bf80210aea15b400b82c12daa226409681210a220bd44b886bf0d7206cc70d87f3061e1dbc46c81d7207e474c6f881df1bcd5b56188801d002e0c34b6a88c10272449c0c2836701d55b560c7819311320c3443656b58d965ace2ac8145284159ce08f9010ac47064c436553b86220c32a9cc47d27aa254aa2ec53b0a6e142a2dac52d0a5e16d2a2cc08102253bae6c3822b1dd54ec63019338a4ab0cf41935241987618f45f85215836239428a1c56d0af618aa88ac62528b942ae2d295c09fe707f4a394ebb81de17f431685670b3e43ec3324eb183320e825eec50f215649725afd4730ded116e1eb83b3083254ac8a1845a94f729ec527806716bd29ee032806914f52f663b090e6979f1ae493147cf8d720af2276c3d7097a0ecc3fa84ed0f9e1f8ca9c48e38272512a470c50d2225114e1ae845311c245b447180cd00124a74160833d179e2f5692a82250af20a4a5e7c33d2ce5114e3d982c104a20d74b5a845303863ac2478c6ad0525114eb5f875d2d7e0d4c3d9835d05820944b5a81c322d203543b08bd104a2114c3338eba91c31ecc47891150a12287c8b691bd06ba238447c83531e7d23c62be81a90aee1d843ae88f111f245b41ae88e10cc6588a5e3c1392d312ef698a83d724812e9624586392ca92e5e1a9948c95db077478e4a738d9617bc18486fe93bf12b408748f593be2e9447a8a73172e2bb40cd836302612e5e47a93b093bf23d453996b311ea29cc0cd81990262277c5cb90a917b92e5e9968b970d860d4c9968b97143e546c1ae9169178e0354a468bce91eb2ef457696f111ea06744ef4bbd91ea5b9a4cdc761133523d647a8bbd2daa04c450f831117562f5447b951b178d23de2a18513091e51647f948f5adaa04c41888a1f2daa04c4290808b2df6047c47a8bab17aa5bf4b7c8aed11ee478cb3f953b179e489c5ec848b256e1ffc40085d324c61acc90a8f9917b95bfe1818b8cadf7022cb6a96fb02615bf604596d50262049cb7dc31102c55be6b6a8131027223dc47a91571f215b5647b88f52daa2f740ca8aed027245b4b3d964b28962e5c5e38ba5179e1b0c49356d5a12a5b52b7bc51b168d45ae0479688a22f0dfc6334bdb81ca45aa229c453222e18f45ed5539aa56018ca9c55f3a5b249b27ddcfbb207b40f4af956f587223c521f8c50f076611fc1eb83f0ade71b2c285416d82da0cbab78d11d02615b8e2a596e2addf04ec0b556ed8d92175c37f436186c24da2b75c6c90d8a5142803cf1b1cb2077475a4feb8a123fac047882d200d5146351921b0d414e2e1ae83a485f704cc17d4a1f943e4e2c09894510e8a5ba619e83a6adaf0ecc78c56d38332273ab58c18f14dd287eb6b8745215204c436394512d6242b45de88f511ee5b4c50f88310bde193c3d98bcf05fa121c78d56d3adae42a409887450d8e51449a096d2adcf064c4ef55e1805a5782915c60f24555b9628d86feadc7143c26756e183860bcc75656df8ba6498ab6ecbab0d7d5b6e256844ca4471b1c7cd92230e795b663638831268109567578dc704aa3ba2b6bc7572d995b462ab9375294e5aae29d8feca8a35aac36387452da251441bb81310eae5b560ca8aecada7066c53956d1ad565b3e3a28c16ad9b42a409856cb8a6605dab64c27926e95b1e01c812cad8b01041e656abad56) (q (ReplayFast.packedGroup 6 0x13b44c1894d029244741ae932d22d2229c48a80bb0a2a4c9c8ec92e289db45b4b8144e7adfa25341ae876125490e96392885b017e05fc219886d09ce13b41d290b5125513b63a4863f22da24421d2c2c10e9215ec2ba87450e4a005c8b6866b03b22444b80835d1d56236c18783a489cf12042a284190a4e1f44361948b0d86149c27384810a8a18e43ef85150266157c88987ff0a521fd41eb916d09d91f7e29384e70fbe144c1eb84810a8a157c88987ff100614a43ee8da50fee02ec09784e903160dcc44347df8fbe597444f88d911211f7e443890d27c624123e8c4e7216a45b447f45278686139c240854522da45a48938887017614542af87ff0fba579c6d2863909db5c2448244e78902151431f89fb0e0a117ca46915306860d4c8b480bb2bce1ffc4ac94830a3e1454b5a91271115117e240854509c6139c2af91d922b110ce43684ed216a45b448e9703120e25ac31f83530d86149c219872d109621343f190f50abe138428a845f112a02ec27445278e92259a276c86d0916254c46c89648867149c2a396e682ff02fc42d817f08661f440c7819509d91f462b6857b10b602fc0bf886b0fa21b1c4368433215218ac45595af0c6e23343ef86110afe160c2b6857b0aea052424083ab032a3e044a092b7100a209c34048cda1522332455d0a910da007400b80f125ae22ac466c195129122ae30881951206030c31e8dd690d71f4421990a9032a25123e8c4330fa206544a2818f2a76227a434c35b0fd51f462bd857510da120421983ab0afe160c2b681490fa2063c0ca888f129a3e047cc8941107b1ffc95b47df832a33023e8c4330fa2063c87547d190da21740c7883c886721b445f88c90866232445f886d11761f7c43488d10d8e1f44ad7863d116521a68eb88c88fa31f7c010800f002e00743e893bf10da22fc24088c90af615d42b686c72b5e18ac9dc88b303b23f5c76e84b30336070c43f8d9d11551f7e2bf85830ada15ec2ba88c9029221b445f8481075618dc33086650e160dd4466819b10fe3e04a1188c5115e4adc77c95aa8fa315ec2ba88c910da22fc3e888bb10d219842ab87de90d3539490347dfa79a066c43f47d1919221b4219d0a9240d05fe05f885b10da23644a984330fbe05fc45f87d911a218fc45988d9117a003c010801d002e1f449df886911761d84b5e48698d86144c2a287510692444c38288cc8fa3236445e83ab10d622ec0cd875110fe0c2c7c088f7118905fe436885b017e23644a984330fbe0eac0c7819509da21a4289817f10d6223c9e68f8120fe14b44a093c700c6584c3e8952a90d71d841828359074905fe0ca818f0fb205fc875894c82ff23640c7819510d213b431f817e90d3485c49944ed927254ec44a417f8a260f5c0c784ed0ec221a443587ff0fba36940bf8d5d2d7a23fa6aed0dd0d86434429487f489db144c0ca818f0756223c48c8f81026a1b0c27689408fbf23643ec87df032a357449989390a2647dc3ee87ff2e02520a6aec18f21d6357490bd53b112143aea9d88a69abb063c434886b0ffe1f7486e95e71d0e0604295872a90d7144c972931312cd21a63a4883daa76228a3efc8d9117e22f4468854523ee1f743ff87df262910ce46c886d0c6e10cc45f88bd0a8a47dc3ee87ff262a5c1485488d10fbf1d2446644338866065441e8938886723642a2886d083218dc4a983ab031e065441e8933111e144c8fb8f810fbe1f744a093c70fae174c3ff84332942157c3888948907b15ec2ba876121525af433540bf90b621b400e801710d221ac07490eb017e20f48548193249d20f631b886d091a064c45f88cd11a21d2438289fa817f485c05f819311a21f66363875b23f502fe05f81930e0a1d24246857b0ada22fc4fd863f11664f1445786330c2e02b46ae40bf891a02fcb6a88bf119a1dac2a288d10e921c1498689fb0c6e4f1445784370c2e02b43ec8db1107a1d8474988ba93f7151420c930b13f61c9c3ff84e30abd4c3605f88cd0e925b54246857b0ada18cc98693c5842e0a141ad924ea61b1a2c3448f54a1d743ac25b8017003a03a44368869091a15ec2b6862b261a3754b028193277322fc30888cca61b02fc927c19d117543ae25b8017003a03a44368869215243ac05f88bf1192481e46891d790ba2332875c48d1b9521ae42d886910d6475c88e90eaa3af216c435894910b606744344c7f8a3e102a435c86b10d221b4b7d8199033a227c44a888f10ba42a4453486b90d2007400b886b03320674b7c888e90e7147c208486b803a005c1ae833d22d259940754869ad6621ac434887318fe42a443d876110da12041d5885727ce21dc19e8f810e921c149e483a1256e217c9e287fe98ff219cb5993e090d321b4435887710ba21ec854886723ae4f8242ec54508321c14986485ba40e4ffc43b93ff2e1a216c9f0886690b7151c9ff970d10ae21b4854887b0e921c14af6886306b221a43ff880121ba20dcabc885f27ce04f49e683ad0d96148ca2e90a910f61c14007856d2772493c42d903f10ba55f40d888730ec2328a434d3ff10f6005c00e970d01d2215c436857b0aea4c540c7886910a648fc9e6866110e618e463f55ed8e92151c1d58b59109a43d40c7931510a621a491f8f812bda4adc1d0570da7fe5ace43b91d7803a005cb7c854710da007400b96b310a6) (ReplayFast.packedGroup 6 0x365283bc5fd0d0e41da748ce9128ef58bc11c9476ac5f35941168d72a96358bca588de8ae33023c2f9820ca6474c8cb8c8df905463c0ab8cc2af052e37da991ce5126463762b8bc29b1919377609083011bb95c5601d81b8a7b308b47014ee7a7b23b9ab89c4190f015c46187820c8da3197436895ae98371b1c60d570f893a1a12b86d00b26d15c26a9996230df15c1640085d321aa498ab81c9c9138618444e55069864e41a41954b678d8e1cf25adc75317112b3e5b38acf16b55bee03e8162adf33c740f48e5aadcf460c09391eeadab0f3c26e56b58a424512b59d163019958362e996f0aafb151c3a9957caa77146c881533b8272059277ec70b065d3a4672e8ef30456363a723c29705363a9a6bbd33b033254ea6b4ce911aee391c1198d689aef08e41168d769d2336a4748822b1df9581627d960cabcf579cafad5f51e220a5c72f55f585620a6c72755ed9b020a6c6c955e79e4639441528f02a2df147c363875b22dd574617e8392ab931d8490196eb0dfd55e618787230df1559e30887550e3554ee99d819b031e26aaa96c377242554ae2c78033076d544e05180eaa0bb0c548564bf397e60d341a78af497e72fcc1a58b288ee716340f68fe2816702cc3b9905caa23079c12b8770a9e7065459254dd8aae15543334771804e1dc2a5ad5eb0ded4e6e0d5832327354ab628d850aa08b16cc2fe86630e6e4d5c2cc8789263d36be02b90449a9f36bc07f8d4ea54f147c2064bfdab921d5c3ac8bfc9dff3bfc6d6822b1d31359e05f8665254e1982121c5a104863f9a123c2471ace287a6a0c26d02111c263838709218e4ab269fcd411a861c4469f50e58e0e1c2487292aca9633a0414c8e70a7a354cc9e84f67875a02fc6ae8f670c9e11eaa48c7e50e31522e27b941722590fd61fa8802a8e314143a0542f80160252769c13d1da520362c385f70b9a20343205421848a49cc50f54178b2e1bfa9f4c5a522094f9e80c8164a7cb27f43738e7ca7c716f41f253d38a220af29e8d0330b4a57e29e4c03f037d4abe2d092ae88931124077509b8616426a9e2cd1b03ce3cb29dcd14f17312b3e5b18355159d44ee0d584c30982180c89d539185ae09dc9b9534f8b7e09e40ec521b8986130490d534783e64da298cc4c3097e56a2986d55f0b9d4b5e0ff81bea56b169437e523d807a5502910c58d03c216bc2e752198b2a1a4c2fa52058b66481290bc4bf098a481e0ad96c690db0fb44365205898613042ca9218a3bf17f433251d78a5e05ca8a9c5a32bd5452e2978176a27b13bca4850eba1d644f46b982311b0944f611d82331dd143ae6c78ef3045e3cba86dd5131e3d4316814953321ed3fde28891d09fbf1674af54fd18ace15a43314c4d893612746264f6d897e51c27b3c017003a039a739c50f1fed36c62a991ec8e73141439c84729b5736c46d58fcd085e3f42236c55509f211b429f4e259f3e3edc1568fde9b6338947ed842d1b61389621584311b5d20a605180e689d720a486284eb1bbe0ac47124e1b9c3639cc7b64e1b9ece386a867d56d0975431641484eb05520ab46f34c7b87ce479a3cec6cb0d8e0e020d1c5fb04ae028463d879d03454216192853ea0bb009c080806c8d9f1b3c82e4c15a82e36225d7cd831ca208ac773490392063d6433c8f5c920719c433a8f56910f0f2c5d78c1490bf217c8428887120522ce08f91f4910f02fc0cd8195110e238c4595085a10a22cc42f818f2a76221a842c85f0fee02fa42fc85f210a06640c98887223a22ca842c85f033a240a294c3130a5121b601695f4820b041443644378a9a10da1f8c54907e141be3b0895ea08f4214a794ff38a8a452a1ddc59307753f5e11f90468c8b17f49a744218842191201ac59100693e1e0fc93909dc34fa405f46058a72181276ec03b1fe53b1e05394dc9d57029cae84dd78a9e41ba6ced3d1017d35769e980be99834fd491e4cbd89624c62604d1df21892bb6385952c944f0304a174365a40a0d924c3c75527651db6060876c930752d4a5847818a921e024b8c7492acd25ae2a79510877700dc1dd43618b7207ec1b0937c92cf1b242dc934092bb159c2b986c90bbe2566b7286be92a71d8486d492f839e0baa495c70d197924766f9822b1abd24562a9855107a5244613d9346921b0a8c1538ea68793153c1e446699d6a39640f08f4c83cb07943348ead03cb079468c81e71e3907960f281e31a45241e48689071ca2079472d490d9c6a3ab40f58eb6920f078457649058ab214fc27e912491ff180c84348f78902289a46fc5790ad21afa46dc0a322d123367518e3105463e1a30cc58f0c320eea21bc485086d22ae290808502c9227e6af82a31b0121b607f8d8a84c33ae47ae82611b9921ae4e687491395216e1f383e48fef0d743efc0d522d11f463aa834d219d1cbe1bf865f01ca302495a872f244114a629191288a4f18fc1a6872c89db44042848a4c874b152c1d244e78ec20e8a219c76127910e9619a897082ff02b46d640bf90b602fc0bf8433074a139c27696fd11b2257428983830a8a0eac0cd88a71f0225ecb80913d130d13b621984ed09ce21b42bd8575130619848b693e5122a15fc2c1856d0af615d40a48559002e42d449781d90336229c2918139178e508446f82f703863b1c36f8ee089cf21b420c857b0afe160c2ba856d09ce))))) (q (q (q (ReplayFast.packedGroup 6 0x56aab61c15f2d855b663ad96d88d335ccc34c51c98a664722899c75b2265285619f8a149c2b165470a44d18b4a1342a75c1ab29d5532628894c8af0b107c886578386fe1c229f3d19927cd4076257901caa9b155436a954cadab11a42855555aaaa36929f3c13910364f9a7f5d1050e852d4e1d683af15611c263848b5295ff0ef422544db89b65b520b6c41502da16121a5cfeb06962bfaaaec49b2ab95e063498112a14b02fc2549732a14312fc85090a4aee31d443ab8b4498d317b4bb84c1da032554a1a3c347183927ae63489eb11e95dfe137866aaefb589c3d751898fba4622baec5592eb909a631f8268aef71d643ab8a309087210c86357798c9e4f0abaec6cb2eb9596e20a965aa9e312aca7841878d92432c20a8186924f18fc22f8926aeef1d643ab8c5eaeeb11d405f501ba012406a496c61125692376011891311ba24b2a78c5ed29e123760e188dcaee740b4316445b8a1e11fc22d52ab817e4aaabb8c08b096259e2bb7d1152bdd0b9e18c831d05cd5db617495eb2cb15d6e36486c522293fae1a6975a982314142f78c111fd5244e489885f00455dae3758e4aacab18fcb2a4e7f8c7e39fabb4c4f70a121bdabb3c4b108155d962f6851f2779149e184920288c30d3431f852708c24caabb0c7512ec15d8e3ab8a34aec31d5c60e575f8eae2b2abaec84508da142a84ec393213a149a756c1c3195f32bca538eac8e9f0d343a7913f05e2453a1a5c34b068a2c3abadc3830692313c57849db8d96276abacc13b00e205aababd1ad03095966285900b2cb149361b9924ca0a71bec82986fea2631eec3de8b570ba644c2baad155099d31be3ac8c6eaea71b2c09e830b2cde0b9a637c75718dd5c862f894e898b317241fb45e78ace179cb10482b87ae11fc415448989123162b5ac225001206f2b22c04f2a25587e3d78292ab6b0dfc397929d017e5c8212dcdc704b63ba2ac1c377065d09a606082689ecf0ebc7b348538336214a33ec67d1e55518e2b99462a18f197c05f90c6aa5f44147f65517811604326ddc1c31b7551be28f86f6a8c715e4332514781aa451aa1fc7590eae2d029fec75912491a0e2498682a56b124c34052778cbe56ba8a6cbb301c2008a412c37722d111763408823104a1f7441b914d08b931ae290808b24ed319630890c497f712a4a374bf987b619aa5fbcbfb17f2319431d8bf698d327ac30a8c6897f72fec6354bf98c7e18e45fc51a380760912885c6c721cb4c5c9e04b978d862e5a7cfd43f096d3dde37c86c50d7d3baea3190968e7f439439f4e9d860a1d74a8b497b86161b2cafd497992f625e40114e2d895e189c7bb931b0d45317604593fc98b71d8477541dd83ba241a62cc0c32345314e3a6913e8193107c0649582989718dc4c34c2d8c3e5912608c4ab011e2c2a5fac59b25692f0e30485bd0cd52cae7bb90332a5d2ac623d80be87830f04950499b861e0e724b1d61f1f7d2586ada87570ea630f23a5c961185a24f40ca8b2b2d6a31748b68bf50e96316a4b0c9610742258c595911d03322ac24b1c96103260e824b0d6b518ba0cf44b08b2b06ba447485a91252bd24cb43fb8ab1182204bc8768c5b17ea314c36182f506a60a24382874922164caa4b0d753067a5ad462e896312c2148c188960110d205dc5fa8c5b0a821c143a4899b108e213441b90f519ce31645a8957d18962f0c045967f0212044cb1289830be64f7a4cdd6b518ba316c3a48b59223630444cd8c589c4b38947db8f9f05520aac74e95331c595d4e0c78ab0ad6b5ad45958195215230b2b5ad6b5212a2ac2b5ad0a9033630b2b02c70b2c09599e7a583ed1a5557262f795c8ac0b15641bb91bd2c0a3e6a410c08b2d691d2e3a586370c7618fc62c882118a51d2e3a5870512c625842a3819b156204e4978944f28961cac6258c532a2b5454426558f84ee3fc296cc24f048a549ca4f529b9d8e4212862c7050d8604d41aa90d1108e212441b90f30e321c7cac7929aa02f0c84763853e8f9b4b648629473202d11b602d84f90a7e11b4b3343bb8f9a0eea088c111021a00ecb0e4111834e0442ba8c90703ca5d3e01d9040ae9b00ecad24111a5520442528d74d05fe0bc4528574d96ca0bd4529554faa9e2a8aba5c74916e95d261538f02ae8f17bc103574583362292ba1c0d50952043a410c0d52bba20826d1cda31e65590e6ec82b91cbd28b628e815b2c8505860b08a2c9c8f391c7b78e7105623e2aba0c2bb1e21391e7238e81054a3e8a977d2ef1dc95cfe9b9936702115cf61198f0d054e3d7ab9dd71b1be54a4602585af25214a3e016928eae4b0ebcb9257398a6202a2325c64d0c9603c2b9bc1f50b7254a20f4d3ab0501077673081e926fa3c940ee8ebeae6b39840f4cd2b03d23c92928cf3524a23982b99c3ad075e11cc05f57319e2a360c11d8f1eae5f4eac350572b875a0ebc05f84a92e555cb60fe83a6ae575cac23956a189e65a82b95d32f0ca63aac23a56ad8d361abc1034e738a9239ca5dbd6ad1782123c5db5725875a5c9405f4e459c8a3cd29d5c653017e4eaab94cced1ae2079c6c65727837200ec0845725895211d21b0c36105d15c8e01d9480ae4347a48b44ee79dce3942b8fc74d25c55c7601d938924da1be26fccdf71c0e0a6c6fc571b9abe08cc70155f3a902436a87bd5f321ed58be7308ef70456) (q (ReplayFast.packedGroup 6 0x4a42014c66d03b63cb41f38561102e1dd490585bf03e607c40ec8d1b1e2a480c8db8047105a00a46fd583ba49602e2037cb8500de070c49257dbafb610acbbb583983be346ac1bc0f51a3552fe78a8eaf05863c1294dcf2f1e5a161c79a82470c3235d41f394bf1e52169c3908551253560d613782751d5e371c3b3c04d0ecd60ce07e8dc6848f069c0d58246b0631ba4285582f8cbe02fc0d582732445424e35d9092af9f069cbe756db8aae154c7558225089e5b6c38580090b4e3db41e8543fa87e2c62b43c5730b765a1a882c5a7238d3a162a9841b0cb6480488284c31d09585e01d961728e61be2bfdc1fd2ff560b6bbd8a0a9ee70c4c6bb4e85a10a1cf2710cf731d0a0a8c710582b92be31bac14c6510aa659d47559009089d609e304866b0ace5ad4a5695b6b04b257437c582393e21d244f75821a8e645bac0bc64f0d8e19442ab80a302e2303c0bb953301e214bcaed86f8989b18240838c4ca1d3147cc0b804321d1557e30483a30952557cbf2562b93421d244cf54979e6a5f4c2f785e32fc943a628f962b0076605a292c60904ea544c874866b0286525c2ac85bb0a4a1c82c0fcc51076631b2874c27521d1607661d87491871606eaeb8d76b0333b7437b56938ab25a4ac0bd473225560568d6818ab027064c5695671ace22832c08d1691aed603e2dd866ab01b5afc87457ef802641cabf5c0a3030603c2b02d60521d1313605f8557034e4cbc0518c4d02e205dc60781b7041614bc0788b4d2bb54a6e32780bf0aae5e1c39f84c325355f8684686ae9f77193c05f86490c86155cbc38b4d220a130c7dd5289817e069c99792892eff46f4076555f84e65192631cc632fc551962b3866aa38b09f41d14c6384e60e8a630c2070b7e588262fc6090b7e5dfa30cd24b0c3119c618491c48c333cd4aaf86191e5e3cc4bf78c6320663ca4a32867118c21d24bf08c5e98c33184bf0c4311b094e6601d939898c7257cbf74b8596e21d5c5c2497f928a1d5c4bf4a21828e0ba2388c431085e3ca45108f2a8c33492c34d85ef2abe1a7c7978f310bee3cd43388a211e52318c2cd86eb295a3ccc6fd8d850e221862631c3a70d3e1a6c5108f2919663cbc0d38d852fc610c405c88311fda3e6c1d78ab10a665f8405f40b998c65faa05ac1ff074d000605a80010171602eb6d91a6b0131b2c18a580794661d24518580583fe5f92c01d175267960068ba8090970f2e1c5c257ff9fda1b1c38397faaffb009c03657fb8dfe1be428d95a8aff30dec73e57f789e613d4bfac5c5243d5fce63797f18e163fb2a7dc0a329f55fbe63797edad963fb2a63d4ad298d318e3ab875118c55fae618874918651f3628d85510f995fa69e48170afcf54bc6374daf814609c46d757e5a95a05c230cc4310066132430c57e3849643ac50f57e18aaa119484249598df23fb4363870712b15f7e04a80990a4658e2beec4f30ded2dee0338b7a9ba71d24530479b8f36374a9b6d36d17dd2e1e3a48b86af7716e437a97baafb7282c24a8c2eaabf5f4c79a522184d60e8a2c9c1f7074d0ede2c98037076e557c91057d985a241b2558c3ad15615f5e1f383cea9f709b4a7d57d588563ca2be9c237049e287abe8c2270c895f3e2d293aaaf9b089c0dc57cb82b635b2b4ed69d2bc15f2613c8d66989b16fc304846b042a4234335402b80564d7c3b94a21880240a216fc2df0a1528465088495189923de47b8a20af8f089c80457c58b42180c11f8632af87027cbe1520da41a02e2be1c0f9266d02de01980b7076d5f0601f8170af7f089ca404a178d7223d2508ca110926285a99bc3e9085a162c99b56478b0e10c4b2357bd844e03ba0bdd4e302f6479a508ca2109322842bddc6e11d155ee63088ae4aa472c44a918c28af6f0f9c25a57b5a0e20e82bd9d53d02e15ec632787d8af5f11ac570578b896245c2b16d62d1f71369e7d8978b1b4d5eb6069810ea6e3264c54b806914a5279e4f3806b137902f6bd69371017a030c50357ad93562c540608af2ac53048428885b6a1cb1b1cb1490e4af571534ac657a99626184458d57a78b0e1d9a841c56b21054f666ec93d91be532c66588b12af4b549cbb954c98e0a5322bd1d715037200fc0b150afa6ca59625facbf51fcd40861139020925f42bc5cc46d58daa24babd0c35317315e7ebcf8ac70c2e2acabcfc6130c2a2ad2bced79d0c261854618579d9886185c617579b984a0ecc6175021846e49cca939020af331b0c89f87b710e15bfe226810b083e4062165c2a705660b2a1b0c311027a1b2cb7f97532cde0d848355797af2e26fc0358a02af2f019c0328b6897d35e5c31d863917d15e5e61b863f17d95e5642490f310655e4e3b0839ea7f34fe45cc579184723d82bc7c3ef1e551ee69b4810c8bcf06dc2f346419a363cac1f58f288bf73c4c1518e608b6302fc06a97251dc1071e2fd804b0b62095c0e387b90c815e368f3824eab070024ac1578b88623ef20f4c1cd03d15e262d0931eab07107c8f6558180ce01a453049fb890227ea34cc75b0d31472631391c89f1f5ccc7c74c6f98de5602a95c70b2b051dce0158772a91710c4a9548ff8a12522a120c24111fd1da602c87688843129421046058a6a1812bc3c6490c86193c05f8584abcb4b6caf240ab804e02aa4d9c573136528be0ed8a2ea17b1d3485e55ab8eb2) (ReplayFast.packedGroup 6 0x3cb20e3ceaf1dd23cc468d8f2d278a19d40e357e3a84200a4beec5a12fc9078e0f18eaeafb7346c6c281011e555f569768028afa71884bbbcb4d2d961ceaba5c1070d415c862d08fe702e1487e239873907be487ab6dcb4d2fe95a764f2875713dd176e5a685daac8f0c3c10356418ea628d2b07c00d003e04b2b02d7dd0b89439e140835d21ce4d22afec59d2c81578e0b895c780726002adbc19914694dfe027937f04aa2ff212bceaf1dd2095c798555f9d5e4bf697e8f2c9ab7356c75754978ea628320f7cf2d1e2a07bc68d548b9ca6346c0f68f2ca8eb0d6435741f983f20e9a9fec35903b14a3e68d8dc71e524a3c79653ef9e520fb47965395a72a346a847d08d0429415682a908e92cf16fcafe922c8c3b4cf45af461ba0d6259c0ec45638c36158c30e43bb9ca60eec79453e9a96e0e8a2edc5db0e754ab69568d1aa72b60cc795539387ce12ea9b6c097268f014484f5335807651ca956c0ff1b094a2636c86e907fa5f7a929c11d2031078e68d81e31e29356ec1c8e52902b012cbfe40fb902a356c07d8cee837306ec0dc856924a5471e28d851f204d410e2999042a17f14cc8e34e7d97ce070c6014b878aae00ecc1097de96b72d6c5c34e659cfa39925c2d28917092d8e5b0874916c52fe628f9679217e2fe25adc74d16b54a6e9fe95c6a5131d643a98b72a403154ca7f51dbaa661be282ad08d20a9472637f851f013140ee2cd903aa36f43b40bb4e858d8e537430481ab0b6617ac7428664a20b064c52350c78afe0ebc8638ab0a0f33dd435f4fe5ad2641e273ec7590ea6251a732c97d0eae250a706c0592a2537ee7cd8654961746d45854ddf87da5a723c8c1a70f2129ee2ac8d76913322646bb49e794f6279c4c74d3d9a7a3eac1f78d389a7b0fa41f58d3c8d1b17342d7868d19dd374e0ad93408cab19543ab974a99ef318c73282991bbd318e14b82af1c19313608c81570259205607b80ff19ed20460e981d10ace001c0de47cd8df249bc0b847918d8e3fb437c91b50b8a4fa23b9c52306291d962d6868c8b9b16bc2c685cd0f224cd23a0c1d103a600449ca47119ba6297a384d6ed03b11a362c681ed27261dca33ed7571aed195e36582d70dfd19565c4875116e518669b687570ea22ffa2e5c4bf25591586b5585571cfa1d0427a94a687ff11ec43984b4848f0f7c25a40b784e61c22023c25104de3abc97e87668053011c0148f3518c61862023c0b700523cd430c97d31e5e091c1ff8f2d0cf231bc363865d0cbe195c2b08d852fc6011c13985530e7a44146b345619e5a3cbc2c386790ca910ee0ed8f2d07ce147c2b086ff102207c40fe90351d5e202468d43ff816e00a479a86192fa6166c637982f2fc502de0148f350c325f4c797866d0ca20ffc87394971e5a1a8c33e85871b0a5f8caaf826f04ea3abc6e385af206602dc79483e70b96522a1ffc0290c323cd432897d31e5e10ec33e8d8524960ffa33ecf2f1e5a161c336865584a2076cc1a97e28a4b4a3c68d443bafa63cbc34685ef30763cac81997d4805310ec85480291e6a1864be98fd12fca257c21dc0291e6a1864be98f2f18de1b1c21d85251e5a19e46c297e30c12011c2a986550a3e1c44a7f96db201e51d4adb46558dee54ccadb9036808f011c33e45259e6a1864be9802918de1b1c29245ab8caa48040a4897e88773cd430c97d3005231bc3638f2f048e076c6c297e30c12149479686790b0e25fc21d84290aa61d9407994ff2db6403c11385ab0002173440a877a8ecb3cb43048d8503b61b1c65a871107ce147c2b086ff0dee205c76e85a50eea346c742960f2512371a388c5532ada409c28d90090dee1354adb443b9e5a161c33c81db087603cc33e8431085e3ca4795902926620f9c70c8d1b1fca009c9488eae8cfb5ddc617443b9e5a19e4363843b305a0f9c28f85610dfe1bdc40b8edd0b4a1dd468d91db2c1e040402189151b8e58147954525afc636147978cb5048e16cc2cd900f0a4a1c44bbb8c2f0ea630c2292c55327de3a1221dc43b097619f221dd02909763ca4bed8f2a805300a4854802921ce525c3518f2d1e6a1864be98f2f08763614bf186092abe60346e380b721d2129433540b7a066026479480b71a3510ee8378028816f027c07a96468053492c21d8f350c32525cbf18d8500521b1c324864f0d463cb4be98cb31e5e32d405b80f30962605c81987cd1b8e3ca404f83a9086200ccb2380b11a361ddc9b4803b1d5e05c40d0804d2a661d9437c811502c204b205bc6190c9e1b1c7978f2d0b0e35d4bbf83e722de60846e390370086027c1138f29086202da21dcf350c32525cbf180292fa660a40ed8f350c32525cbf18d85005219243278f2f1e5a161c351866d2fa610ec0799721189a40a46e38f29013e10c4019928f0162346c3bd9347102a3abc2d785cc88773cd430c94972fc6361401486c70c9e190cbe992891aea371c8b790ad013e3b74c1b929a80535f8c6c286a32fa63cbc01483ff0942609a1ffc0b9008f10c48198f2880535f8c3048d851e5e3cb42c386a30cda5f4c65a81db00521284255866b0ae616ac2dd85cd10261f24023843b204e146c804912b23923db2023cd851e5a3cbc79495e32ff6346a014c1db1e5e3cb42c386a30cda02e42188f2920524cc41ff83e729d212940148d1b0a4a3abc0138dc701ea))) (q (ReplayFast.packedGroup 6 0x7f485693330b79111e0288029016a1a341db8d63009e189c05c86052e021894113868b0d0e19b42fe955f0caa091421c80a32eb6111c03f808d255240c4b5284c50b9a607c28d90e72d26192c2c245cd9b3e3b2c74185cd1f55111e02780b92e0200a4a8984470b0a439c91e85bc9ac7189c05c868b0d0e17f49e28bf90caa082481485bc876f014401480b5265e0eda67fc0ad1b091a360288029016a1a1c13e82750ca602fc346862519fe013c6b181a72be24eacbad81fd21ce1be485583269ac7014405a8275284133fe014868d0c4e02e431280b50ca602fc3458687278a195410481b525b64eacbad90e707a616f2346c0b500a209d401483b7876e5c8ca1043b7816a00a43458687076e4024207864118a116f6bfa8d84876f00a405a8687278a082432a4051805202d434586870bfa3d9c02881a70b420edc11f862704aa02e486586192756439c390867d0a3e42b4c0c840e876f00a402880b50bfa0edc30c8255044a0024a4043b780520144b9180b500521a1c02881a70bfa1a2c7b385a121964eac8738c6d04a218cc21493c50caa47ac8048fe701f648ecb1581211bda388c67f886d1c3d014601480b50d163d9c3438d63040e082418992370c3209540d583b70c4a189cbad868d021e16f4028468d817200a405a868b0d0e17f4335858521ce31b491e8f290766314428f83d925d116f6296817680a300a42de81ab0d163d9cbad868d0aa2172ca738051043a50a2346d6870a3e53dc0b843b7805202d4345810f005202d491b861904aa1a342148687143e35f42fe82251ac6081c18982090cda2d8c7578e5307ce147c80183b70cd63ca41de9686a46f02d4a10827300521a1c3458d63021e081c18998108d1b00a405a868b0bfa02e4319859f0b3a412434650ed8e92251a873c51b0d761bda7b3c3ad075e5dd26b1c0b500521a1caaf86549ab7068c60dc0092bbd02d6bf680b48bb716542ed4b818c0606ac5a691fa848f1a4c08741a3a452438206ecdc701f23caa05ac02901ba02d40d18fd6816b091c05a9647016a557c0d18b5a848f31bc0d1c0b50d42037401481a3047e16843018633088608fc2d08fe702f1068e05a802901ba091c3118627143e1a8425784ab094210f4221938d1966068c1048207017e180c0d590cb06262d8c8709085050e4d34886936f0a0e17125b1c011246d068e01482470c4e02d435084a1017e12ac257955f0c46037430181ab0caa21ac86595d90132068a123c247044e02d43e6c66d0a4f3614aaf8eaf1ca617347964247816a091c10386a10052037430186330b3e167429384b1061e02e4346c8f30cfb607c79445278052037430186330b3a15b42b580b5048e08240d585272af247c430186330b3a167c2b6856b035619f405190e104e205c40bb8d0f21d919f60b888f3007249ac33e4247816a557c350866d0caa1f341238bd909621a341d39461156300e4bf797ca8d1b02d4113868c848f00a43e6862501ba089c05a955f0caa1a84336860303561a341d3831127960264bad851f048e1bdc2c286bb2bc51a36aaf8eaf1ca61a3479647cd816a557c32a802901ba180c319859f0b3a57f418883a302e223cc93594b6848f17141fd82468f2300746b190cb2bb111962328ec6838f26fc3a889cc816b037401481c70f2231bc05a92f48f2300a4318c5ef25e9071e925802901ba071c2ca949e89bb394cbfa8dc71e5200c40cf86312bed071e06e81ab0052180c34997330b2a071c2eb858521960e9c37583a3064a0c8c358425797021d245bf41c798de071c01480dd0d263cac12b8627260602e4794842d1b090dae0878171009e35b212bc0290c0616549258632838f095c0e3830f0409071e0e38d5b16b5095e63781c79ab600a42f786932fb6044c43541a38746180ca5b80a301f50376a1081a301ba5cb4bf141a383461c9412b81c68347068c06e8257278a51fc5ad425781ba257cbf4942083c71d34b2041a381ba00a4a1085a1034e4c840d18f9b1fda0da41b585330bfe1c1c7b3858510625ff20d1c0292842037426e822703c64f147578ee91e62346c0d18d8483c700a4bc080dd2642078c9e290e704ae2d8a26ed32125d9078e014942101ba4c842d086932fb621ac0f194ad0dd61bd481984dd281e0e8206ec0292842168406e879118de4dfcb1186c70c3a07f44ac461d807618723c8d42101ba00ec01485a1034e1f343638ab1214a20c4bfb879103fa2d7a558cfed0a7a1b1cb55803b170e08040fe95d70f22306c8df8ab08f9b508406e8029301a1f3408396230d411f3602797010076069caa995f103fa1f34bad90ad23d646fa3e6c03b009e554c0fe87ccabe300ec2d081a7037a4cf4bad8b5eaaa717bc2f6809481bb00a4a1080dd0b4231bc363843ba4964f0206ed7ed02e26034b80942100525fec9e298012e4206d41058309034e037412b86192aa6034c08d96cb2b79037606e82570c310376c0680292e4250840d397012eb65fec9e29801036a189c35085a104a210ec25a95f108d2037401185c50236403221dc0292e4250840d397012eb65fec9e298010cda10eac06c25505061862b90c0292e425082c00c5a10caa531c7f657fdafee4f4489557fb805250842d081a70bde1a4c2f685d72e6654bc62892ed0c4e40a432053c5a78a3ababfacf29085a3caabf2cf310cea) (q (ReplayFast.packedGroup 6 0x14401480b50d1636742fe81a70b425e1c5a684c3170e00a405a804700a204540d3868b1b3a1684203825503fa17f45a686870649101e02880b5008e069c01485a12f0e130c2fe868b1b3a2d3412a8115170e00a405a80470d16037402885a104aa00ec08a865103fa0e9c20381c084ab04540238051005202d43458d9d0c9e194434385fd2fb64f1412a82092842216421e977f265e18945a6443d80a202d40238651022a26f432789c500521a2c21e896324fe268a21ec62726963caa12ac029016a011c34580510ca2069c2fe8d9d0b422d3408a864f2efe095212bd07302e1095601485a1016a011c34393c50d165f6c08a80510ca217f412b89bd04aa08fcb5a425780a202d402380290d165f6c08a865104ae101cb4e8d5b04a9101e11f82552d39095e9908046822b095c02880b5008e193c3288115009e101c21e9420880f095c203974f0051101e02880b5008e193c32880290d0e04542038209284201cc21ec0a3181e03c2203c64b0052095c046807f03fa520405a8029008e1a1c2d0862726665bd402881a72f0e1a2c6ce85fd169a479490190e709ee42ac17494bf0b7a300a1ddd54317cd095e0238029016a067e3458112822b011c01480b502231a2c0874047822202d4014804720a217f42d985950c96095c0598e6500a20eec08a866508d616ac2bf819f24450eee06e840901f5095e12b81118c96011c0888b8484af02d4014804720a217f483384ad0b66014412b8665232a101c87d42578b2a0454c17810d2c4650820d0c09f0055067e08a86c70bfa16cc82892050cca147c238915f208a4a9c6d78183284250acb539616816760b4bbd9496808f014432586c7016a00a4023819f022a02cc2c481a1305a5f6c19281fd2842028c67f41a1833e02cc2c48047016a0684a10932f038b089c29341a1833e02cc3258029016a014402381150bfa1684316862b036a06843328257304906863638e650cb616ac20d8e1921ce36c2059c029016a014402381150c961b1c73285570bfa16542d992050be6199481885ab0afe1c1c91181a1016650846d79831273502ce0d080b50052191411385fd20ce10a432585f3033e39940ed8fd7040207fcbed80b33059068602880290b2a192c73280b50b6617f402381150cca16ac2bf906718fe0804a6041158cbe04520cfc04700a200a405a85fd08d60454332949d088605da08ac65d04fa09d42239420808f01443638029016a17f408a819f143e19143168e2f0b12159c2d093172842011c2798eab245d067e08a80dd00a2192c3638e6503b600a405a85fd044e0684c1685891c2a16cc833819f17fa199412a841b047e137422281c4833f00a405a85fd022a192c06e81a1305a162483380511ece165473285f31c2a1b1c0cf982f2f0650840ff81b5212658ec6bb968902c604ec40c90c283430454087419f8b2a0804c179420822b014401480b50bfa04540cf81a10c5a38bc2d092af2bfa1734a10831309722d8c32f90e08343045401480510c964394220843d088610a436381db016a17f4113862903422ff412a823f038a1e2c25c86650a3e5a1c26383ba8f17399432d85aa838b130c3838b5b0e79068608a80510c961b1c05a865f016e09fc25c837f145635da0cfc02900a2192c872843d088639942ab80b50b2a16cc90285f30972197c2d58bfd0afe09548429222822b014401480b50bfa0454077862d0946159cb838664822b59d4084807f01120234113864b03b6014401480b50bfa18ac25996a50b4257f432f830917fa4a6c0b89073022a3abc0d081c51b0a371c7948e53013e0ea401b878b033d02de32f80bf035602da67fd1bd297131fe742942089bb13746c240b380a21b1c05a80291c2a424c7578ee91a36361479590270142009c025864101652d6e2ab90848f9b5f2c0b847918b4218aa325d0a900a11736363946e888f17f40d385a11acd0c9610386ff268200ec28f91be80a301444af832483c7078cc034051805217342d083b7005202d40288447064a192c9e28b5a8b9b0c942238051016a00a432585cc8d1b3ecc69d83ed1f51192e8e29076888f01442238b5a8b133cac33f8f2c8223044401444478052192c2d08589088d192e2c480510b9b557c5ad458980a200a405a85fd0b2a16cc8288661200618aa1b5c099292a147c01e840a864b01446374111afba557a028c05120de044212bc1fd0225037606e8d84822300a412b862700a202d43458687022216245ec81130b9a589408983a304fa4d6c027860500524a1419280f108e2044c7b6836b247a31fa2c4c029016a095c088862500a21a2c3439625088e21acbed85890b9b5d34a104589809e09d4073d6bf01cd111eaaf93c5076f00ec81f41118052095c31280b50d161a1c7b383b7047e40fc004800b007604449e280fb10d50ede0148257044e02d434387cc84af00a41db972300a2111c12b40479afa49cc6d18589008e371a12bc029016a1a2c50f9273265e043c05a80290d0e557c50f927303560edc02885fd10d6095c311879127d1095eaaf8a1f19fe095a223c029016a1a1cb2343b780a24c8401480b50bfa0edc2d086330d161a1cbed93c52a1221aa1dbc029016a1a1c9e28a1f0d16082493997db265e04344354051805202d4345868700a21a341db86250c4e5c0405c8d63009e111c0d395f12eb6) (ReplayFast.packedGroup 6 0x89c11f8dc71a36361479681a11ca5071607d8051008e00a42fe895f016619b434381f9048e287cbf092730b42402431984290389091e07d805112be02cc0fc86c700521a2c7b38687008e16fc2fe81a90c4a189c88a873f21ce091ca10820d06460c24aa4934f0dda001c02f940b1f75091e01480510166189c7b38047035207c439081c71e5a3ca48cb95070eae280a0fcc0290d161a1c2fe802717f2314468d978f1e59071668d8f2d03b6377c794417985ba0b7a013c027008e07e40bc81c5196a091c192c05320d6148c0eb85672dda44acaf58588848f011c02881f902f2014c12341c7abfa432c85641c5808e014401381f902f2071c0e28c6e838f071c0298f9b0d8e09ac30e9420848f024401c8170838f014c137938520d64e64a1041c5808e05e402981f9004e48d40eb85c10c3a18a20bcc325038a07e4013804702f2522ca10826b1bf505e601381f9038a091c19286a100a2011c01485a102f2531cad6417981f6071c0f792ed0b4252b4313823f20660a1416b904f02f214c41ff432583f2091c1b4802700a200a407d886b2fba522a123c0c501f6071401397e503f2014401489c9291607bc18892f5133a0a141b3818f136907160fc802700a2011c0d480290bfa16fc0e2868b0ca23d9c9ca8247038e522c2d094ad0b0a432c873921101721c842de4247808e00a491a81d7000e4104a45886a838b011c13780290bfa014407d94210b4207140f141f98052011c0d4805103f2091c1928b5303ee164cafe81f32842180c13590cb23d66042192c1f30649091e02381f903ee00a40e681a908ae091c5a9840718dd091eafe824688af011c2c981f9808e0144238895f039603ec0fc8f9b08ad07e607d8029008e009c0fc84710d422d4c33681db04d650840f886f909ba49bc94781790882134c4c144dd808e07c433681db035200a4313975b036a42b4a6b928e88e307e44af804703960144014868b0ca209e49ca8457ace25d8479383492ec507e64af80c580a203ec0594027805211c43438b5303f2165402385b900a206a42f6802700a602649be9553061625ec01d94210c0609ac2c286ab13b5009e23880290d264e543438b53008e06a426e88310bda31440fc859504a217346e38f311a3619047958d85013e115c02480270c6a0314a10877f0c061de431984290161173601484710d26011c0d4868716a620c426e85ed18a207e42dc8627222a5d6c26185cd196a191437586f505a20b74358903d0a7a537a322d09329c619022e6cc512702001c8f386408317062c6bb44dd83f2011c01492352702001c2ca84dd037a32cca108cb504d65eec1cf44dd83f211c402381a900521a1c5a992352702001c2dc911509861374a108cb504d65eecbc944dda08200a2238c029008e16e42ca81a909ba11c45a997e689bb011c0d480290b2a16e40fc92352702005c26e952f26fa01442d5c0fb03c513769c080170b7216542fa851f035217f4902935721963a2a0fcc5ef03f213745a9804703f600a42ca85b900a206a4a9780fb2b7d13760fc8047005211c62ca82478bfa16aa0fcc1f9008d068e18295fc80a3173426e8051008e00a40d186450d4212bc12384710c96508484687408c97168440886330bfe532a0d1c5cd09ba2d4c0288047035200a412394cf08e2068c39f826b284206f4003803b03ae48ec293c5710c65068e2b385a103ae508400881a288e3173426e8047005218945a981a92fa6091e29385cd09ba0144023802908e2091c32e86a109621954976867c848f11c429385cd09ba014402380290caa091c35084b10c9619f6a4580530f99192e014804700a213745a985cd048e06a4bad810900a61872238c5cd09ba0144014864b0cba1a8425797d52842180c238465d8b9a091c014464b8a4e173426e8b5300a2011c0d480290c4e195405c975b215a192c0f786ff2d4a146c33e464b80521734293862701721a4c08693030b7919162dc86930f7118a691094208b9b1374bf8852718dd162602985232a3d149e29383a700a2162402345b38c0608fc2d096b48b130c14b9f4527808e488402897e28a4b5f74a1044dd80a2011c01485bf09ba1a2c086936904de5d3ca1044dd808e014429280290bfa50842d084dd0a4e16242d5c1c518dd16262df866526d255fa293c5252f125082292c5bf04de415226ec04700a200a42fe83a30b7e5b2413c904a888b41c4c0f443d8a4a371a088cfad1d063eac3b28d3880a30444028804684ab123c2408c208223111450f811104aa011c014843d03e607ec93986a10c0612bc238d5fd0c6510f601482550cda076c079810d247610f2222c11104aa5c9402381a9005218943108627088a07ec04696a5074e3ca4bbb84478c4e02e4bad96e5303d111612a80290c4e19b40ed80f3021a10f634984b1041a40a4947411184aa04440144255808e014412a8b533056011c0d480292bfa101c2dc8958880f57f4a974255b056011c014805104a90d7e0f89420864b09bca1042558b7e17f4afe931f038a1994251841b021a11d40fd91b4838b16fc0d4865f2f910456bcd8c3c816b13cc282931680a307dc0844047822a014405a80470c9e194412a83252842591401480b5008e0c94343955f022a014434580dd087a07144b1835f3035071605a8029008e1a1c192866d03890c9612a8115008e)))) (q (q (ReplayFast.packedGroup 6 0x19bc40649839fbe5a8a4bfc30b2d21258e36489b284d30d4c134495f86263042236c4ff08d925660ed97508ee3079c3b8492d81ca02fc8f4470f8e1e4822488c481157521663a9892c902327fc51a8c5313dd009e3a280268fdf123c50147d5831e2c323dcc55329b11876258861d2a191e2e254947c8eff0d0c633477981aa57748a34765832a32aa3afc19d14351d1e73097911b291d060cd818f16391ce66bf82391c991c2624696548c3b12c4a2c46058c0a066c30e46058c0a2a82367c0d728591ac629190a68d1b380c7a284c91ebd19f628693608cbb064c4324657835a06aca95464b8ea6192a2e0c41b0b81192e95b8ef92765191628d86f68c83154c883918e8c5304e48cc88ab229918760cc8a0c8c37066c5244605833a267a2e6cb1b032628322e1c49b092a307a21bd3d7086d170632785c10e7247ea2e0c64f28e248922d5cd950b563d822c4c3b30a9216222dec8452c3d098e3a382628a1f153428745b39a9233cc2188d548b5710c47a5459383c2344a2c4c3d70fa9143e1d9850f0d72455426545718d9604f418582e88343152c0d0425f8d72097c22b45618c26185c596452780a6025a292c2391ca9137663a822b19110c1e09e830702cd134eaf98bae88e300e492f44578a9a49743c090b70a5620ec38f444785e6302a222d5b1154110f6551843b85ea3032203c54b0d724f4a1ffd65f22310e7e135826d22d10df65f4924086d3028c136934286cf1ae472f436596360d54605435f897e5e921a7cd1901fe360a16fc4ed06ee54ac16ed32f22d105a6185816884c71844bd5425f823e1fba12dc3751df909661a4834f1619091e27c91a482ff125c30a817e842b1c2c1bb84ed120a18148b441ef820a34840818cec838b04f49ee41a18a9a1d2a0bdc54b2ea904060808d5882232c5458e863f15e50316ac08b7c80a3124c5024047804e3cd2014c4951381009e023802700b200a40288911022205ec7f8937326c6422c2b38575018a5d3c0d086a1020e5084706906b094a02620d0c91118de18b45c082448223011c013805112220164088817b26c60684a4586550fb22e120d0c047004e0144488805902f64d8c9b981a10ac20b5cbff41a1834200a4023802704b6014402c817b26c63fc408889110c32195487481ef18a21da412c903327dd06860288047004e01640bd9363022224445c28c6f03de1da42b0417b808e009c028802904da1492088c047004e0144062c3a727220e8a028c029008e009c062811103ee016402881c50a36147c27a85ef0c3607cc1d394212762189c91e817b234253ec8de81f91f1a3a0c1578e1e82f7009c023802928424ec40d481070d42423c7949701088d044606285ef00a2011c4af81a103e20c240bd8047004e0854350805903b217042e185750ace19b40d4802928421f6470693b1268a12842528227017204448a48170822350840518111303e12fc28d8fe5285201120bdc029008e009c02880c50bde06840f88309042a1a8402c81d90ae2159c4af866d095e12c431982270fb202e40bd8445022107165398708834303142f781c5034208344af92ad2dea5ffcb3841c5834203142f7820d12be009c0238029241e0854bed8b0b14e607148e381a39a7a1a320d0c029008e009c06285ef2bfa257c02880590352068435090a5095e12c49998f290346091c319851b0ae229cc0ec425b847e4ec2123d5fd034618cc2b8840703f3607c05c41a3abfa17bc4ac84468343011c01381a1005103160288047005203140fb83a718de068cbf840c580a2011c013805900520314187830903b2159c2e0843b18dd031606283a7255a02ca062c051004e07e47fc908d018907e61d3804703ea0314c128029008e009c0d481a12fca25fc20341a1a41e044a062c3a718dd0146013804704da0684023802704da0d7c023802704f609dc7cd8051018a4ab478b967080a3011c0288026818b011c013826d018a06860f99420818b011c013827704f63e6c02881a1018a083463786a1095e12c405c9029088a3ca20d0c047004e09b41af40c5839609b4b9b942080a309dc1d1402783f2011c062802703424da42e085c30b7e014c9b1936700a241ac30e80990a3e508484686570dfe186412f8cb302f107e602380c5004e068402893690b82014c9b19367060a186c8e441a1818a011c0f994210052011c0288027018a06840fc8b53048e014c0fb81fb0c3657f40d48603038e432c8e18b630dfe438428d91fb0c4e31b462880b907663ca2123c1f7073e014c0fb81fb304a4ff20fcc02903421a2c02380c503f6009c0f981f718c246d4a10908d18be418c23a41a18052011c01380c503460684bf941a383ee07cc0fd85fd0b7e31848468662834303142c9804681f7159c29340c583460314023802900a2009c0d087d901f62d4c0d4886b3046096c30185b3196a522c2dc859526c64e3c994913b0d9e0174b2c86e91255031602880c5215216aa0d1c047004e06849ba80510052068c343868b20d64e5412381f906fa35da123c75f060a07bc43541a3804e068402385bf03aa005c9ba80290bfa06a43328663018a068c1b241c594061d5c50c41a1838a5fc40e280fb03b6009c028802903c6608c33685ef04b606848708eab196a32cc6e38f311e5a10f400482631e523c9c2cf89152109068607d81e30bde) (q (ReplayFast.packedGroup 6 0x1514247851319ce078c7118a308f6b59d42a387b5134258ac4ca89970d861c141aa851328ce444a3dac34105f64b2c67390930742078c5088343256e1ffc35c90dd173228947f98a1a83a70d048a387610e8a074c89a96750f6a267c4088a3114464b2c42684932c320e823dad6750ec21d142a387b51342265c632899c8f6b151cb3a87610e8a0bec96587b50be631fc047872127bd1ed64e697032189074e0be913505f6076c3da903d03a627a41a082fb19ce3ee24f4c17d13d258ac179907693d3076c1a082fb1df2339c0f1907505e63b2474081c3053a412c4f847b582fa44d43a287611f7227a44d0898f2f321ed24f4c1db05f640140e885470e8a0becb3a96e113e227b463289e8a28f0bec1d3513585f60d049fd511986820becb3150fb8c2252449714fbf9f7e2c32876c20712c65882437c5730bbe1b2443750e98bbe568a7bbcf770dfd439e1558e32a1cb0eb41d5840aa18f01dcb7750558d725b8a6f5cb810d7a5dba4d3cdeb134e0d4c82a509385f60e72847c2fb2181422e24d931295ff12ac57f50598df2079499a89069aff147c6bf503d8d92147caca4feba26a46aa5ffc35106aa2ffa7dcc1e3136e28d44f7979914613be62918ef90df21bec71ed62323c537ae1aa90549ac313cc283816a96f715142a1874a8f0f070c3c34af186221dbe3fd876f133d29f624a8af094ef009c7dc4a5b8e2a354a040c0810212044c25393a294af010469e4a5583a64e3ca5385670d9252d2519c6931c9528be69593ad1cc1254e7d0850a8fab2d348dd47b5924a26744f68a310f6e28ca3d8d1a32b491e1e6f58e348e23074c0e8857320b10cee5bd89ca85f70c1417d835b0676085c962925528461c34687927c85f70becb5f835d06761d8438896cb21ad1c469f9830f067615ac4a9817085f70c1438887b10faa1ec428a8711061e0bbc09990a9031e2bf456c8b4505f61ed487987871092066462989b71682518408f815300c601ac94f81128ff7063c93d47b18e221ec41888a928f631c448548a2f14aa50cc2a8854128c2047c19d924b061e0bbc09a83111506297c5658ab515861b0c41984bd0a1a1ec43da87fb0ba643d41ea925d099a5c7c55583b1158e147c2f69766945f1c445178a5586222922517c31128bd254ea568fea8edf064c5244711867642a4388876f210a492ca309433023e15444a9874924b5254e28a818f161e2c1458487050d7247d48e88b030c1e184452a89248edf1c4428a90a9061e0cec4a9924b28c250ccb9f811f0aa2295c3a4818f1f5a2b6c59f81b30fe61dbc8e9806300d628bc5944a578a2a063c4fd870514ae0d4c3db8b9915aa5a0c4234a5795ee2be435c91f523a22bd4307861115f629563b08d6693f714542a38b3f03661fcc2e9876f1002474c2af806323a9254e18790a906221c444a98749031e516a4a9d349031e516c3db94548e230c448548711147a2a54b3a87050e922a2c4fd945328c250cc08f8551151e143435c91f523a22a243078611094e254c4924711acea0c448548547061e0bbc845946128665cfc08f852d0a6615448ba92711ac229f452b871114c2296c86291f514ee183c3088a5d14aa12a44a94d61949640f45228749150b2e6453fc6b92dbe211a53ec31122ea047c19d914b2cea42a418782ef14fa1d1401387490e261c541d18ab7150a2b14931834303861fa45ab8871058e1b04144829d065a29fc37586ed2a6620b4725850b1ac238e46b683fb085a19a253fcedf047e38f253eca7f0a1a423c5ac9045108e29f42e986b90b6d423e2868547156e2a148fa86b9155a133c28f87e90ba62d5c400887129061b048af8abea1174d242a3908b1476292c4c4903d1486070c38287490d8657fa845d0770e924e9283bd3a5032641da842c18f290929fe5228ac514b6411453f5077931e41144c4505593c60d5c4d4504b826a0d549238b588f6f0bec1a987b71731411609a979516b140f651e835314750a360408075028e008c14682eca04f0a4c70d4feb848a093c10f862a9f5302fc06b8fa89f7f064c4ff4fbb802650ba578c49d16591cae3958b990c762bc27d6cf27168a1d345a04fab82b6044a7d4c56d218d3c9e3a9874916853be6a99933502c53ba64b181d49d0b4a343ff4e838c7658fa726c5750af6198cb994c5980d23162711c63b2221257e515895f23e1387e24793128847148c2f68fff010a01e401180db08464732415cc19277620aa70cc4b30225014624e80509c2b123461b4e0d8de2392a1fec6dd07f937ee5a884990b9254da6f6d2b71b6317549314daf8cde3d426ced373030920464088a309aff1b248c548f1aefa23c2488cd7f092624426bfcab309162aba6b3c5ed29d11f3e28687ce97ab2f548344d638e9230326add0ed12953526402882710b134f6814978c9a770ddc16e4d13891a2e0a53bca4f14ae2e5c52c49fb94ee2a34545863f13f507360e6826f1fd50b7627682dd1f7d0df6336837c8f9700f43e54cff8bbe60924d9c4fb136520362d6880c99e73d9c95c4ba58e9a2e9263fc3132e31162623f858898c70aa46314c1180ae5faa4b3c26f12cd2e1e36290e693b70c2c4ed4b818d8a424a5bec1452eb9061e27d818696c7089c97c4b5b80365e125a9c37b27c92c2e36c96ea8d071d6434149c9861e57224dec1e7252126ce27794b4901b) (ReplayFast.packedGroup 6 0x27625d2c5e5172627445d28bd383262b7a5d2cb570a86287c5a887ff21ba2e4c2f288f51742273c5e59169250202ec5d28b9e9743287c89f8ba113a244740cc8a64939f287c5c589cf16b22b7488e819914c52f2e50f834306ba0d6c5cc8ba117152ee64d28543143e2d44402882710061f4c24c866d07ce14342e48c592e1e0ec41d9860f15ca154cab64b938bca23d42a18a1f16ae2d4440085d30ffe43743ee8b9317422ee45ac8add10d20c440d98a389773150c50f8b510ffe43745d08b8b143e546c4348b9d062247d40908a649743287c88d913f15bd2e4e50f8b93227e546c3fb8b9d10ba2e7a5c9d32d17160d7485e95cb22d12d5e5d08b571726287c3b0833d2a364a8c5728a39024247d25d0cb570ec25af45ab8b932b9e0e8e3b088f5143e0cf41d18ce720de0d6417787b3208a5b025c9cb5716f70cf45ec4b5796ae047c50f91f52a362f125abc50d0a86287c8c18bc5091e0ecc7f9855f0d66200c3e98b5715d6063c53885230622456a5abc543143e14348c18bc5091e157c3ff90dd097a2d2485c86c311ea29c4bd08133172a2d3c9408bcc95fb4a74496916895d359b40ba4a6f98fe0422516c3a511e923be7068a2e91db0bc447a8335277117961ac83050fd50f162a3944483a30f1482d8f7e825f04bc09885e503a204be0978ae9223a29bc758812f15d21f8e1ae9169067a4a5c1b1916d018e2f522f2c19b14dd0746098893d025e2ba427480bb11de23b450f944f2cf603545dc874b16f655545e5412f83a22f5c50f85e51742063c537819502620c4419e88f516b2212c3f181930742546c434812f19ce1d2c5c98bcb17ee4a2a2f2d6b1138e57320e8c1952d9904be47788ed0bca2ee451690111f2204bc0e88869172528b647688ef0bca2ee428996e70e96287c24792e50ffe4374291915715d221a45c98a2d1d3a2f5c47a836122361d845e945e5a00a274c2f290c2945b2e8409a81d184a223bc1f396e70e962e844768a1f0a465d642898b7b091e157c3ff8b57145a1ecc0e882f303863b24419875d17ad28b68be968f0196430a202c3f9080a142a2e0c4a10b8114760ce819510a9136628e84bf198a392c2858a2d02b60fe426c4af7835649220efcd5103be3b6a53fd6151ec519ce5258f4d1eae19cc7ac4a4b949619ec33b8f5c949736bc7a74a3d98f2328a51dc23b1ec127ee72a8e4104a638d24d3c2af1cbd23568049504900f08cc77b47b1a01243da171c31d12ce0b8a395c6131f0917567538fe1047236ca062c0c513990d060ea82ea83a7201c1a081d285f707749b3973483a70bec4d381d2861b145498841d383a60bec1ce8343074e1d743a288692866546c46a830d0a8215442ea8515031e2d145978b4115fa2c34249863b24c9175655a8acb158e2a0c54987b11585074e2a381d305f60e741a19461023e0e9c3ae874510d250cca8d88d50aa20c342ea8a3b0a2a27ec51e872b16762a14492472b8e0a1cac9714a3d95ee2c14596874b14fe314a4fdc9fb161d28ee5218a4b147a28ec5238a450f631b0c31d84930a1a44422ead461023e063c2ea8be119e224943d88ac099e3151c3088cf1218a2a3a678c70527e12f86545874b0f6329fc5ac45d5958a2adc564850d179e1754971430d83a650cc2a885312a360bec4348439074e1d74a3096010a460c3409197590f62430c5f0962501961ed42594a218016008408d8a2098ff035c95547b1887239340898023011208743d84be19dc22f84011472ba1be1caa1fac5c916a212641fa4c65817e129cb9944698212044c23480f098c703dc67845df8bbe565a155ce0b18c60aac14a8dda97ff34b414e8d0697c70a847814be1843a02a256dd41310a1074e0e982fb11a9289e86a925c8f8b18ec42c41d3944e074c3e28fbe8ff71ae40908ff68f8b423c0e987c5210a201c3828749124a1fec97f849d0e0a1d242a392cb2cea2b6c5f18be10d724adc308949095b712743a4863b03262c245828d49256d1fee1a089a91322278c4dd884d21ea2d5492583a113ee124c95b47c583a644d4b0541d386820bec3fd8ce722324fcc0e985150f8a44d4adb81990d8627bc51881e314460d4c31d8545092644423fdc1d30f8a1fea0e9c1d3144f0d0451349e9893a388a0e9c7c503a644d41a082fb168a29244db8ce716823eb424e86c305f64b2cb3a90c1167a2dec57e850d0c760d4c88848118742047cacf47c586820bec67387c5033227a43e281d305f6430438286c30e9214542a3834105f659d44d3881093d344d40e987c503320d0417d89b9134f0d741ce47c583a60d0417d87c519ce0bec860834120e21c143a48547134e0d04b3a89e9144f0d7484949eda56e20042e98bce93d31b0c3a48a7d13d22be459d874b06a618ec7f5923293d31c1436187490a8e143495b911310020d4c41b8af715f61ae4a6649a787421434b3a86c3102244744c792eb06a6444a408c9a7136a49844d747c583a644d417d96bb211e201c3e2874527163c9a403c34105f6339a3e2d13503a659d4408834105f6151c1ce835d0f8a2cc45258b43167e12542918a270c22143435c855f100e3fcc4008b290ba620dc3da85b70e362b6c1558eac902326e488e89a083a7423c0c7819303a51ed62f9916b18fe023c39092a083a744d40e9834105f659d43da8bff146a27bc5118a190d86))) (q (ReplayFast.packedGroup 6 0x5c040ce89411292152c28683c513d2126c24a8945126648fc49c47b7833a25323d9c23702611de6291907d26811d96875824b849604c2250c0bf0942194cb9946399c9e397c1538dd88bcb0e3c01344cf874221ec43b8863074a219a1d1c00f0042160c49684e885430a8479142df9e060e2c782424d817e3b842508f6682cf0934114813185be04bc098819d0bca059c4f09095074504be2f28167099e0b7c4f0819914ea4a1c097850d0a8604e427488f911f6287c85c811f0246049c8a68a1717a2498c24691ae899f133c2f2c2df02ce17944d28aef033a5b322f2c2df02ce06540c981312152278216fc2df1756179431c8765026118e6b5d82de8bcb0b7c2a885e52bd204c22f2c2df02ce066c53a888311020ddcb5942df91ea151c097850d0d721794098819b032a0cd431c87791472459453282df023e460c5358a1f06ee13b48b48637017603545368e8529050b7e1788195033628e428682bd05120b7a3bcc779025e23d435c85e50262065419a850d143e022c3d988af115a1edc8c18553095a047c09181270216498ca8c80bb18fe47cc3f490b70a562b7457387dd10764c9c38d8aeb0c1e407482d8c688f6f04bc35c87b3032a143450f8ae50f6e047c093926318d6174cb788ae68f6f06542a386b90f66022c0cd8639066a143450f913902e614c43db855f100220dcab38c6915d51ede249848115d6556457347b38336065484a86388ef304bc47a86b90bca04c40cd81950c721de4571909514d11de609788f50d721794098819b032a18e419a8a1f1fe61ecc51c8a6b2306047c93187ed09da1de43f4852b0c6e29b43ee8e868f67287c47a812f0d723fcc2f281310336065431c85470f66154c84a91832cd6047c8f7926315ce174c40093148f674254572463982ce287c47d88f914ea2bbcb3d944f17923fcc5df45e591ea04bc35c85e52152059c097850d143e0cf4a8d8bc91fe62efc0b88b57023e2f44b0692628bcb42a40b38a75031e1f8c57744cf867a34ea229c5511fde2d1a181d281017e5ae20b3c3030262059cb5d812e8607059c097819b032a133c1818452899f133c85a8a38899f059c5d5812e88a72eac5324303943e0d24476416782ce04c42298303216a066c5168a648607114c1818167195604c2229c8f508a60c0c38281670262287c19a83a52b3e59cc56f445391ea114c85a816702620e940ce89d088a7449c1a1965d216a059c09888f50e0a0e9439285b109d2035450f88e517162e7cb3d965717390e8e098819b033a2632181d5cd02cf059c2f28303099e29a2181c9c70745059e1d192430c720e8c1818521027a059c08f8ed308a623d438296070a1a287c35c95190d9e064c198924b13ad18e61d186cb060a489c2678a710c72047c47a8a1f0e0a1ae43678a6b0aa649f2367c50d0a8643ea31cca710a1a287c47a87050d724744308951b14d5133e0c7845387460d8c2f2850d0a86287c5718453134a18e4575849d0abe20042e987b70a1a150c181813d0a42133c0b346398bca0e8c1b1924315c5114e47a83a306c61794571850d08a618e49218aea8c730d8c50f863b2a362b942f8cd4925c5114e38283a306c617945718ed31472287c22989cf2a365ee43fd445387460d8c62d8adc8747287c19e86cf0d860e8c3ff90dd08a617c447a8b5917325e848dc83430c6e1ecc4cd863909ce273e575932d1729266e573932d17211ece3fb942d01ae2b722f8c3a30ffe43743678a1f0be21ecc1d187ff21ba1b3c19e8a1f134a23d45cc8343033246a451c47b7833228e23d9c8f5223a0e8c3ff90dd0d9e1b0c19e8a1f2f4246e43d98a63250229b431c966514e11ece36786c3143e0e8c3ff90dd23725e8419e96d3250206644ec96650c722772229c5e508a627540c98ae3223a0664534445387461ffc86e86cf0bca287c2298ae30be32d6447a4453943e4cb447a97a1171d0e8e2f28a1f256e0e8c0c781992a36114c57189d50fee2eda229ca1f074606640c7833d0a1a114c4d289d7252e0d748b4948313b24a0406d8bd488a7287c1d1818f256e143422985f125c6122c57287f7178117c650f8aeb178a1fdc5cd44538d9e0e8c0c7833d0a1a17c43d9835d1336114a3d9ca1f15ca2b74a41955715cd17c647a84c7143e1edc2f887b28747287c95b85e5139e0e8c5d18b9317412e8e50f92b70a1a4b8c2458ba32a362ed25d1c33d098e492c4eb8b5717812e8619e850d098e287c5dd89dd2a362d5c5e28b9ba9062f325c9cb7b07452d5eb008c6a8747179450f92b7139e14344c68a692a3629ac249948314e229b4aab87f714c60e8c51c49cf8326127424a848d139e4474441888114d229ac536961114e1273e57388ad15c622bc575961115c91b3e36789d1139e299488e8bd2939f1b3c0cc89d08d9f17945cd86cf124a4a6447a8a652d0a546c5ce850d143e520c0c78b9f0fee2b7a367c9cf2a362e742f28b9b0a1a287c97187ff21ba23d450f885d23723a0c5cf86370d9e2e2a4e7d51b173a17945cd850d0a86287c36088f50e0a273c4928ba325c6200441b915c939f147c25887610bda359c35085fd2d5117c693a85f1011a5c448ca8720899f047c50b84ce8bcb17945c98543143e2d5c5a887ff21ba1f7433683e7067a23d45e58ba1139e266c3d98ba516b242f45dc911d2502026425c8a6d2aba) (q (ReplayFast.packedGroup 6 0x1a0c13f8335035606b433188c7121654ac2bf876310ae0d3485a93b91249198e3178683066a06ac00f800d003606b400a819b0cc654ac2bd8efd10fa0cfc1a1837102624efc30982f1223e1acc35c93b51185198e0ce819b075a18bc341827f066a151c2be81ab003e003400d81a90aee00543b186630f9a233c4528879122613a44718efb017625cc19f848b0c7a04c4309845c8f9b066c317868304fe0cd42a388570f9a22c485a88fd074a4324359885e8f9b0d348a787d084ff09fc433819d10f206548b688ce84ff1a0c0ca87cd066a151c00f800d003600540ce885504fe0db49df819b074a432443e9435118509fe433827e8f9b0dcc8938c6703361f3242bc62f0b02069c2b781ad05de0bfc1788e4729621afc26a81951f02215c43e46838c5e0eb4431868290cf06ac0d6825a90c725f42c0857d0356069c2bb856f035a54ac2c1876310c6243c331834d0c763e247528fc5053a0dbc3a7892890c70dcc8938c671142066443a485f910a4ed44844857835206b4444814523651f8e0cd887c8f9b0674428462f8c5e1d5c341c195119518be3a887570b0516c60cd88888b0706ac0d6952b130915fe0d581ad2a5626022bdc70b273912860d381ad0942382a2bac90d25ee37a22b6c1ab034e06b431744c19ef21b9c70844a1834e06b4155c2ab19ed10e617e9214875f06ac0d3843924e604c213fc1ab035209fa1d6c33d075908c61188e6a84ff4cfc06b827e875b074c09781ab034e49ca1d5d42302610e362b392d4849b50940984229823e00720a4c00f06260224291917d218e554408440e7801e06ac918406187c2034403040bfa5da1d92010c33f02610076a708130802f130479a400f8942039c9ff83ad017e15541d5800f0af615fc0108583003a15d42b68017049a251449c81490452223c9e68f81052631ac4a08933278e47d47f9811f05760a9c8be95031ccd08a62ba85830afe15b42bd83ad094209344a2814901ce4ffc49c851525c6200441b85d30a8a08a419f894911d606cc3f18940849b09343e6824d0452218c0cd85450aea160c2bf856d0af605241c68b5110161f0c19880e7017e065443f944b01aa45a40a283432c9a222a1c6c5750b0615fc2b6857b0292039c05f83af0b624b8c28a8195071a22422d8c805104e16c40cd88908b63039c05f851f094e319487286370b8e1a0a126c5b12d160eb443388570aea160c2bf856d0af605242d88229004202fc2aa93cd05260074126885f067e089477e485f8d8e08a407393ff075a15b439a833f27824fb2126c22901ce4ffc1d6800f0af615b4315885f067e0c64126813090bf16c43fdc6c7175116c607380bf0aaa4f3442b885f09420eb42bd85750cc616c41c087fb069a3cf4433c1951191218e07393ff2cc1215e2c180e71f5208a425093ff075a15ec2b6833f0c56215a114c22901ce0eb49ff91428453039c4318869017e0ebc0ca819b0452129c9ea838da1fe21fa114c0e710c621a49ff8195033621dc11487cd112a1844451422990ce039c1148171023e093c9ff800f0042007400b941b071a540c5e388bf23ea231243bc0e7017e22f4471889090d3128407393ff075a251449c86111291218e43380e702e2047c25080bf075e214c4318933094e4f5487f93a890c7039c9ff84a1127215142ba85830afe15b42bd83ad128a05245a891f51002250441b886290cf08a40b8824f001e00842b694ad062641ca431c7e3129108a625080e727fe0eb42bd8583003a08a41128fa910af23ac3b18c6f1ec108a6098800f0ada08a2429cf2f07163c7a3e6c4a1075a54e44a2438d8942039c9ff83ad075615ec2bf85830aea15b40a48027128a25944aa8977071a5b5a317d3d925e60a9ca0c44a1875a039c9ff857b0ada074c31780bf001e0ebc0108583003a005c2508225232631fc434833d02120c3c3e647b787da3d121d6c8530f6e0eb405f80e72a6235742d88e8901ce4ffc2bd856d03a65cac31984a090a71edc0738d5d10a6229c5bd894c90a7214c3db83ad017e039ca98885f1aba16c4254855507564ffc42b93cd1f022dec1c0891912724f1c2478fc306a222ea42bc0e727fe214c3db80bf095215ec2b693eb111e123c0e9812f0ec218cc45187490c2e3f6a429c7b7075a02fc07395311aba16c446c8933117a2dec0c788908f6f039c1d680bf2a6235742d888d90f6e065445e47b7875a02fc07395311aba16c43db87fb832a23423dbc0e70f6e0eb405f95311aba16c49ff93068f6f066c1d680bf01ce54c442f834d0ea2144c85286371aba16c42aa8545091e0654888887f0d864f3445b43a38a264b82073c7b70746039cace888e8fc702fc2aa83ab075e23cc35987190e063db23dbc0e7074606644298866899f0d7496240e783a6003c2b680e7067a07043d944a183a604bc007856d049b07047484229838208a2073c1d3017e15ec1d6801d0ada005c319862d244a12843b080e704991306aba8d94874715b41d181d3001e07041d58f810622148c2bd80170f6e13047bb9553099d13060e9857b0ada1d8431684c08f6f15b42bf83ab1f021afc0e9800f03820c44291857b02d6478c89686fd0ec2133e87c84c1867a1eca1d1c3a30982493c42b44c19ed64f841d1c3ab1f02148c05f8555279a13041d681392d160e8c892850b10be0d0c26786c10f6e) (ReplayFast.packedGroup 6 0xc52334c00f0af20034ac894290b8119761ca83970bde33fc1ac96208ac3003c9aa862d0afa17f4a9744c9a1b63b9411995ec87eb15841fa43ad8cba3bd41d684c91be519761198c148caf195c77282991be5195eb8d8233053236020a7ce09029e34aa317ceed1e763ae46928f5704a603fc2eac3ed0ee1160e2c190da8b8315e483c45839e1a0a6c7af4581ae3637d22b7c51b20350fe628d8f7521fa0fe42e542af99b60abc642456da526357a28ecd9304723d7a26dc52d02e51366645902a8983325c64c853e894314fc89e84fb282e57aa1facb410c2a2cba1f8c3f104723d7c1528f0c87e3364c1528d80879f0fc41e7848d11ee0fc62458493093a28721e7c8f7092a31521d7c983210d0eb67768d7884ff3ae47a2886d1ead06a693c8e5e812b472c225401b801e00346094015801e340c40d9428801b06b40d583ad04fe005445c800d2a56356a006c3ad04fe003444683af075a09fc006888d002a22e404a81a921ba006c4a341a9928e1fa40d9919b127d025613f83ad002a22e4006888d0a2a251c2a3960f033221941e79743127602543ff8835262a520c498893709ae492c57f86b30662535200dd0b5122e06a400d43cf928e066443283cf0ffe025604a90b5122d0f3e4a18515128e151c1868b5125c6122c49889371276106c4b54095812a06a61a18c6712020d4c1fa4095a1ba006e5cc83f4802b09fc1d6800d031e2232006c01b001a0eb413f80152f62356a00ac3ad04fe251c04a801b002a148cae28547034e06b40d488b9079e1284a5883310eb63bac4a543cf875a09fc4a38095003600542c081a70ade06b408f8129127e1afc2868e1b1c8e0cc43ad817b129506a689390a70cae0d0c08f812912962a1449f401b802a0eb413f8523128e250c73281a9079e219445c849d0036429a04ac6b301290f3e1d6827f0cba06a6006857d0ade06a4b3a862d240106a61d6827f002a16040d3856f035a0fc4b6e8df0801b0eb413f8947002a24ec0d48943091639942c081a7001a15bc0d6801b1be2385c35f92bb1eea274c8c183ce8037047c00d43f58cae252a0d4c27f075a24ec1d6827f2b8a00540d581a70352147446b82f3120e17b44988487200e1a4c773824887e3047c7328943128e24dc249801b825227b449f401584fe0eb418988d7128e151c2c081a7035215bc00a89431cca23bc031815b02b2006c36d86eb0d7e33142e583d507e224c428983f487e3022c3c983fb00a219a200dc1a9034e0c4c46b88ef02b6006c04ac6b9276a24fa00dc1a7035a3c4472f82a31c0d005613f83ad0626235c2918947034e00340d4856f035a130437886eb0bda00546ad894b145e443c382815b06621f4426d893e802b09fc1d684c10bda1bac37885c70626148c4a3801b002a0254094893f07e2195c45c819310ca1dac2e080f12a010fc635c8931001a15bc49b83cf0cae136445c409584fe0eb44988947001a15bc26d893f07a21ae404a9183126e0fc426c893b2e8622e204ac93111ae069c00681ad002a219404a806919f634c226cc3f1091e0ecc0c9893b1f9612a443244c184fe0eb418988d70a4657142c081a7035215bc7258cc502b605642c188b9098213646ad86c70dee1afc2e5856d107251b41fd886512761234334456d8aee0054bd883e489b30eb413f95c50352069c18988d71c96056c2c188b90982056429189470b0215bc0c98865107224c4289856d12961b1c37b86bf2306154426c456d8a8e1b0c862835524560f12260c9470a8e069c0d687450eb61b9c260894b218a183c19f856d0261160e1d6827f0a4657144a38581034e15bc0d6919b224e24fc35f83430d72384419885830e8a1d6c4a585b1925e25c22c1c6f70d061b1c6ad451d86265d1a1d7c19910c909fe2d885d50fc6147408f8583075e0cc431787cd0a1a1ae40bd833f04fd1f8e1788583075e0cc4317833f10be16c413f85d5832a1f8a13fc1310a3a16c42c1827f0c5e16040d3856f02521afc0ca88cf1186148c3ad86c722de575c3ec86b90baa414437b45b18b060ebc198862f035606b4a9585b105e22154ba2885f86924ee242ac5b105e206b40d5952b0a3a047c2c18547075e0cc43179127025259741a1819d2772003c17882c1003e003400d801510f225e45e386b911ba44c41c945b1835a06aca95851d023e160c1d783310c5e006c00a85b10f9a592c28686b902f650022d8d0b50b611f360a5812910aa248a341c1a7035a530a28ec3af032a1f340cd827f0c5e069c0d4885f0a3a233c43e917d0eb6504c45488b50ed60cfc45886830261217e0d581ad2a561f340ce819b0b0618bc00f800d003600544528879233640e48c1897912b625a442bc6b91fe51f363e6919b0b061c140ce819b032a151c13f862f10aa1ae484c883528262b6c86e887d2e8646440a29125112e22141a1932a90ab504c44d47d18d72567c4868f8a8f9b160c2a383af066218bc0d581a70f9a43248c686b3108e20dcac6860f0ada092612481308f9b06740cd819504fe18bc00f800d0036005443093bf11125d0c9ed903909d2466c48f88fd123602ec73f89228b07066c45083af066209fc31785810afa15dc2b78195033a232c43a8583224e42d4b2e9743068624a4487896f05e21b0c84e4683838606c471f4663a76a0e822bfd675026109fe0ca83ad0c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7a269c22709a5259e11389668373089c0dc4a2f844e51d2516c2272f65289e1139082921324240984a1f844e5dca50ed24d0261285e11390e093d7089c4f549fd844e5c524f0cb2b0261277611396ac93b338b409849d7844e5c9a4eac2272b312746113971c939f089c87c48ed91da04c24e4c2271d75271e113953c934b089c812499b844e4ec2268c22709a1263611390869303089c81b497d844e52da4bcc2272b11230e461813092ef51ac0984973844e3aaa4b7c22724d925ae1138e2e92d34a5409847018e0204c24b2d4e70261255611394aa918f089c9c4481f844e4ce23f5c227265d1f3e113922c8f7b089c97647b5844e4ac23d6c22724dd1abe113881e8c6b089c7f34633844e1aba313c2270c69182e113860a8c4b089c7f441b5836a04c20e0c227038108fe11f81308437086c098421f843e04c210cc219026106ee11381ba837b089c0de46218c4204c2292c6270261128e1138632844b089c112424f849e04c20dbc1b7026111363128130848b09140984449844e347210bc2170261087610e81308707408496c813086f7009c7ca42478aa64804251841b048e17fc22442478aa6480425191071d76091a17bd5eb1fbe5592077c745181e31ba04dcbab025e1d140a487630326282c62186c70aae00342918c3d01de460c2a986b9023e048c5e785d3216e200441d924b256e0cc423e871b0c1e45cc226890f2a8a14e4052809b114d03be0978c43187a1ae428687450292064c5058c2f1fe63094077811f024e2f3c63585d32de230da077c12f188630f435c81490e8a064c5058c2f1fe63094045852322fa274c0b294e116e21b9c378813101de4a84bce81b10e423a82097c12f046f0cf40b8412f825e0d6c11b42c39b0e149479d423786221faa097c3110fd60c441d381d3025e0e5c09481270a460bdc492924b01de5cc411b8765128a49b47f38323218e1ed42b384bb142207646cb829b05863b6217bc5230d96492c0778bf5046d05260a4911d05d705240d7d0950ec505260a48b190eba052458c81d3025e2d043a28339168606bc2a982eb25962cea175c70503a604bc19c959f023e49f20d7cb41074e26d40e9812f067a2cb453e83f52f5620fc5aa90f5256e2cea0a4c383212a1d145a081af05d624940a486c705ee2eac59d42f796820cd435c850d168249dca128b3502620bdc40088370e36460c1fa42f7a90625920a4c8c7023e04a459d833505e21ae45e787f3033a1eb44da9425057e052409881b115ad0bae2a3837b22ce404484d8ad7023e04a414482fd066a1f3c59d41af870642543638523035e04f4185819d136a0dc4a7293f52eb24d7417541af8706425457d8b410a46155c3a28925068a06bc0ce89b522fa2b5c0e182f712aa1b9c9da8b3b066a574435c850d0f7a1f0488f85d321ea5284988842b12cb460c5964955a2fa32ba0d7cafb068a047c0948b3b066a0bc435c8bcf033a1fcc4da87c30f5a574415f8ad7035e0c4c660438387061d8a4a6c00d114d252e38283352ba9252647c86fc928f503c346823b1829222e9c2888a8f3740d43cd42578032095a4a2c1b9017d25061518f0d0472360249fc6cb028e0baa480d509095e54040279183074e146c82389011ad9003e00796b288a7003c229493b801e2bda49cc00f1bd524de00793e69267003c96f47d5801e1f52211c00f08450a36007828c8c3b003c30e41cd801e0732314c00f0c51176e00785da925f003cb6d41c7801e071a494c00f243d248e0078fe4923f003c973491b801e5a4a48cc00f2ead245e00798149227003ca97490f801e5bfa486c00f2cb505b6007816c9217003c60e4909801e5d6a0c3c00f030d240600789c891fb003caa448fb801e30b247cc00f21951cfe007873e91ef003c5a948f5801e2c2a476c00f222923ae00792a891cb003c91148e3801e514246ec00f2db12366007967e91af003c8f948d3801e27f2468c00f2cf5233e00791ac9193003ca7547e7801e1f9a462c00f226520c600788309187003caf248bf801e57ba2ecc00f0bb122f60078ffc877f003c1df48bb801e443245cc00f2ab50f1e00783c6916f003ca4348b5801e4772458c00f2851051e00781468e47003c39140cd801e0332457c00f11a522b600791568ab7003c2ad48a9801e4062453c00f218522960078fee9147003c5a64415801e1052450c00f2019161600785848047003c011454f801e12bc2a784bf23c11ce6780956b045a1ce244dc5d3144d0e9e188833d02e20cf41d381232c02546c0e9812f0ec2148c0779759046e1d94bd180e72d1d225e0e997b2912b3d5c796823b1b19224639a8fd08a3b147472f488f98e23a2a446d6431ca5222e9c0869a9113076c9768a32910b003c0ad925291073c5479182b71ca11ece12787b29103294417982fd06022a1a43fc00f0aa62d6a2fac3e70be921f6007850309fa015c684802290f70ce41998b72867f0cfc2b048798b3a570243bce611e4a0a5c789486990d2324466e82a5199521a64349717193921a614b82b119a5219e6718ca3052e3362431d4992205218629186fc8fc71f8c6fc485fa53a42d4149952a90ab2ebc0d495e705660ac46878dd890374584afd462daa4e0d7c316860314791f8e15997488fa313c428086fa8f9b03ec18d87888ee32fcca914683a53a0c5c8cc439b8736) (ReplayFast.packedGroup 6 0x33b207ac0fd01e904060808dca93472e8c4d14aaf8a5a142a2edc6870d22176a31cc19b0c722a942438aae8c73123c2408aa6854718e41518df7054a381a151c2a32e812ee69af8fe28e230b443884bb79cc2382415d8f64976b016495e4b9f973e580a5d2ce611eca0a947894ba3832a26fa5d0c4ef1fbe1bda5cfcca1054a33a25cec4b311ae04225cdd6f903da39425cac127114e58e446c4b93903222c2233c55508cd2e4666c8ca3054a33aa221c443226d2e3e16882cf05010abe1578c988bf717ec7044b8b82ba3dda5bdc039250635b25adc8a323f52d5e20a832e96a7333c14b8cda969b3c241518dfe9697056c6bb4b49821e35da5a1cadf287d2cee37386ed22150b5e16b8314966b04247cf4a6b832a4e7a2bac5751ce229ac7c54b2d9ed239e41528f9c94d70aec70940df925a246206cc4e901be036453547ef892a1fba595c4950926282a57dcafb1c2a282a592d7f918dd2c2e45195ae95ff2bfc24e849b16492bfe4d68499136926c657d8195093a122c4d84afb893a122c5034af795ee51342458c2a95ef51346174aefaa8a06545778b25090e2cd2577c49909162c823acc1950eb250fa575d19f0742064c58b434b832a0d2a573ca97033a2652572c93d15392b8e198819b03320e84b3894c9141d2b7e0c7830295bb066c5224adbaf3a06541fa4ad78f5a05ca534c75b14d12b26348876285d3564c1744ac7a05a167c2514ac182b629ba55dcbab233d2ae606788b095671d54b4b4a9f8c2e3972542c75b16cd2a060d881c31c690a0e1418319050d1806254865317f61a8434f86010bc6128a202c5a32b7657ac2024a7dafa23a4253ac27707fd21be2b3886e94e32eacac84a6d8a96425a288c5110a92116c1d98da5029a5314266483d8e9a122c7cc883c94d7229c0b94a698c9e20c49664a6588321e04307882a9223123431f9108879304ac1e4447786ee319c488422788ee089a31ec3450c7a0e4ca188986948f194ca2049d98b0e16bc0f385ce81eb372c07a8d8a937b1684844499d8b4a1b9c371820b00760702470cf3b1d72094c77948d58c120892468c9d50df122e677a8f5f0466364a44ecee51e1a08cc6c043ad875a1a3242ac8f90b951ed62f7869c8b8b17142c2465d8c1219aa2ddc58b07da26f2269ce091e260a9c7b24015801a003c2a883971a065d0c2ac8173002a13dc269831b1ed9134e00688b11d8e10942a88021083a1ec4748441daa4e128a1cbcd03001a15648c183971162031c20f80a906423db21cbd183001a234425797430ab249aca80811301a600e4066812d119e13141cb844b11d24c6c20e869d0d461cd433585670b7610141e84397a306003446884af022600e4066925f2a02034c93597430a4a187c31197bf142e4bbc1cb808d0cba42d4a9584d30f6a17bc350866b0ae61afc42a81a8905f1b0c0998b4b105d21562ae82a51cb1134e2928a172f7e1a4426986e7035221540cd82a51cb2227435c95731579227655c8487155121561528e590fee121c61186b9184d1fde61c86b91869134ebdf962121da15cc3728854872f14948c184af022600e400688d124d654040698a17019a1fdc1cb90b5062a220426947f7a306003446884af0226340c6b686230aa6156419e90b5030e41723dac4af13b21ed4b17895511a9115644e800d0fee115445c84af001a23843f944558fee227422a833d0fe71fcc0c7819515411fce524819b163511562a984af074e2eaca8e8d370662115458d8b45161a2cf456c834924c61fcc480c7c312d911560ca8c471872302c61f86c306aa04d425e850d24c61fa42e990dd0fea20043968455256d23865d58553027a41fc185901121a601c4ac188a6917324042a984af2a12490c62d9501009e560c078489d89da5d0c3fbcb2f032a30c41d3818f156913b6254800d0836154c900861f086f188c45c430389da14cc21b889d148e0c0c564824d06ee0084a9687f721ae45a406a86ac8fef10dc3fb44ed91c213b23fbc1d30fed238621b857e89db22745238303042a2b220e8c8cf03a110de4708437067a2a7a21bc3031592227452384ed222e10da276c303159222745238377086e13b4488d1690fd6035477e86ad10bd238616e924b2f7a5e7c79742dd913a291c1818ac9066223845638337153e0d7416e48e1958e074c19a8a9e913b22740ca8a9e913b0c0c8548ac886070c0c54f889d032a291a44ec303153e1d4444e90b5124a45b41a48a81158e5944bd0489d86061fde54f8437833a2672181cac72a360c0c5a48a47124a0cf4182938315020d5c0e997bd2f3e0d6419c8fa486070c0c3a481d32f3e151c21b90c5148d10de21b87f7122110de361874903a65e7c19e85470e0a10dc523932d20e22a04560835311c110de3a4854721890c0e4ce910525d62acc0e9899d015a5ef4bcf874906ba0c0c54083531b510c0e0e9889d06064a045608abb086e4ada123c1cf0b09089e1138246928b089c4a247cd844e1f32444c2271111298e1138d3a94af089c826493b844e417a2b0c2270ac102fe11380be8adf089c2b743af844e0eba316c2270c590b8e11382e289bf089c26f4131927604c246ac22711a91ec611387b094a3295c09845e78bce04c249cc939026128f6a3d813083a7074c0984a399a7a04c207dc22701f528ce1138bd485bb089c16e435f844e)) (q (ReplayFast.packedGroup 6 0x2524273c1d309ce5ef23f1c2370c0625ac0e94237867a074c109823685331f8c6fc8f1105323c8a115cca9191608ac63b4ab19b063c5411a8e50920b3cac11a8e5889d713ac08d8e1a8e6313ac6688e1a883744942838553083646943988904952b229c29190c695274a74499916894b74014453460b92e6236c30589049477449446d88ce945f11f41e7900114212886301908893a35f040de499da68e02424c6c5a1007e06f24bec60312d7168425149498c06161a49fc93b052524a629196ec924f5f340dd800b20c1247eafe88f891eb306c50b48a3808e28ec6ca485f92aa05c2404c0bf04891e5e34987b2899f12048bd4363a52e0d8c0e995e906ba133c46d8a328d331d4449344738146285a21dc1e9082900968b994f5004902d6bbc853d0eb6193c34c8473016a10ea3c9c4b121991de636496048ecf58d449f46cf867a2b6a352c00d129102562a980948cf31d4c36745f18ea617c22e0c5690b8119a61bb885e878b1d241e245bb803228822bbd61d048907a62bb81e8805b00b42dd447f88fe5c4a32bc08b2a150ebe1d780208c83316c4e8406180e201822fcca2f03a5177e1388c1084933a4412445d592d600822e7c98d0041161e4be81d2848b49cc12242d585aa4962147c36d2a6a1054194870f051e16120d6c1ad0d5616122b2c8ad0272449449b831702e113460ad8ab0888b076c857443da9ba190221dc929123d061e2808186886f1b5c47a43bd8a660cb217fc705066a574a145c00d09d249ac48c41e98ae6159c0f4424f877a2e4c3c942138eca255493941cd8a4a112a0e5d79726e1069669f81a514b6355a0d2c7130e2e355207ccd831b8a03e478d4101809e039a07ec1b5049d03d607a8d2101fa33d207ac0f50201009620d84368013165425140058f5a25bc4c097c7007600240d295a9000a076c70186a5127619b42f78429029d00160d295a92156002400289812f8e1eb414c802503b63c3478386a5127619b42f784291bbe3c2a012c025034b5f1c3d68f74804b00942d295eb001225bc01d90ab2b5234bc63986a90cd214fa0a7ce0119fa377c6fe40258a622b5a004c1a5004a25bc00497c70f5a16940a785c10449053e3d6896f00120c74307800505de1f3c4c081f517f600ec2d281a70d6609442ef81cb0446161458586bb0c1e0bbc19e814f0e8a1d8c34e847d02c60732108cc0d032a2c3a0e6c331039a084c1788445087a084454e421386622a3c54a8a930423150c9fb92b6839b0bd417f95b108765324603414f8c1e0bbc3bc869b17fa053c18141a58c1e00143d686570f5a1aacbe3827e804b0cf44b78009063a260401d800505de082cbe387ad0b4a1704112860f05de1b8cb838c6b16c500164c081db12de00ec01280092f8e1eb42d28c5918d207340f881ff09a2170413f86ab000a0c6411281a504a23dd43739707061208441458f5b1a56084c7a5428b98de31b4336869b0fd60a2c02597a71c023c2c79c81212ec22a1a145cd2319ea161c3b34211839a5f1c4c081f1000a1b9c4b781a503fe31640ed803b04223afc75b8eb30cf210c46ef8d0c800b1eb4be3827f0d5607343738004834b25bc00485a50f5a5f1c2e0822504a2069213fcf752b51084e40487990ffa1e5c3ba85af0096162c1f6886d0b9e529403641a5930207340ff81f118b225bc01d97c7042234947a281179d723d5c13f80ad0ba902ae65d8cb8800b26040e681ff03e231640ed896f00765f1c108889d1dda00141198ea90b1e10c477b8ef11a2a16bcaf0867907da4c32002cc592f8e084477683a9034a26040e681ff03e2076c4b7803b004a1eb42c08ef31a4a3ae47ab811701420fb402585af0b1617e400280ab0516202410985648fab13d4abb44d193020c3c0e6c33d12de002462c90db18d2260401d97c70f5a16943ea85c1044a07343b185ef0416207c86d839f09a107364b780090b4a1eb4be385c1044a0c644c081a7114607344ce47d598b2436cbe387ad0b4a069c63c83190b821f5263ccc591e4a25bc00490db00762604635cc6f0bde082c3e7869a98d325bc01d87ad02c60c4c4c04669af8e25bc00480070b4a19a2632c99113420e944cf4c59af8e25bc00480070b4a19a456b46a5af7a289c9e795908cd3154c33484a28c5f18bc77945f99302076c4b7803b2f8e08446928f451d723d5c02590910b160fb405544d1821235da108c96f007633b43d68d5f004a00244c097c71b120ea46c7858f09a215e435286ab1b02069414c81171b0607fc0f88d8d1ae2316402585af04a208946b985f904224612268c4d10aa256a262dc1fd13f9316676e97c719da0ee46c44c558d962182231c4630c0d30de2eb8584985b30b4158829719a930b664f829b191d307666f82a519253056190902a982741b492b968097fb31bcb838bfc97f72fec78f8f0d0532380a5fdcbfb18260a64702866f1c01304e78e866f1e412fee787866f1e152fde36388d32b5d2fd6341906c97e70c4c43047738df21dcc37b4be185fa0c04aa74bd9811a35da5ebc3a114060ecc5024bd582ae057c8054bd3828a0dbc1764bd183b6241c725815b06292f36818891a9797268c07683fe9793331c1528cac978f35b498e909e949f066c5274bc59aca39040508bc19cae396c6b28103266d2efe1048e4b0ca92eee6b18c0a97471d2458e40fd81f2) (q (ReplayFast.packedGroup 6 0x2e5c3aed24b1409192e09390108b4735dc0f185a30c9628142a9817302560e8450681b30d7242dcb7e883b0afe282c05994fc8c97078c6bb8a0d0b46192c0b8919b074206cc35c90b71076303c010874528f1192e2d1851502560e840d985d31002303cb7e874525c6282a2d1c5150e9e283cb38924b140a05c4506811f025600e40208705074206cc35c91f50ba619e4501880114164b9423e957a8a7b1c2c1bb8a4d10fa45a2227d21114090b8ea99800d0d8e14f43a186370e7a1d7437186e70dca2a14a7f855708ee212c2b485a30d7a44bc1c6844f15de032429c8b9522ea2f1c9f188410a1649c41718ee71ad20e1c52e93a10c962dba425d533001a14f43a185572bd614fc20f8b9504921fac4ef8bc7021121061248907103e042229ec53d0a66602c85f4815891e00a2062d2a10faa2b341764065818a205450d80651559205e0d88798805300a45bb4815818a560403581e2902713d427994469023148c4e389fd02c90d961b28c46901b13ac81343b9804e0ee23fec1ab04462c2a1dccfbd14ee3ec476883b91a851f8e0ce819b01c11f263318a0c888f0ccc19c844710f51f0610890ef2ea51eee24d848d092a3144c0e940301711ee60c98b1c8f333a7c71f81e71a150846ab182108f2b1bdcc0486f88edf126cab7474f82a6283a3a4cb1d07922c5a397c1531371137e2a884de8d8347fc3b94629941e06640c98aa3224e2c7230ace49046635aa2e8c7990ffa1e543e483ed2bc218544ec40ad8b5e17441f68813102e1f243ba95e1015a2052155c2ab1c1516c62d88c83056a32322d8c29f053a3202219d6231dba1bfa1b1c9031ec63d844068f5a83c70c140f189a106c622644cf830513261d5c0f189a106c621441818d770e5e0dfc4cc88af09160e8495b8805104e09343fd86372b550c160f190a91341078e29d899303a6267c19c853b1326074c0a98363133e078c30984330605078e2d8883521ba14ec4c9899f0e0a054c0f1836306b618a44cc839d17b60c144c890d1131118a61b1853b13260d6c2d8883521ba14ec4c9899f0e0a054c0f18363073a0c144c8970b21a20c0cb3289888b63267c38281e32ae114ee070899e87931ae45364363933e0f244d0836301c2264a230c6171f790d8e1e489a103c6267c4c7836313120d5c23085b10a7620d41ac90dd16b226422d8c461079226844c7836313120d5c29d835913220f244d081e3133e0d8c4c48b59109243cc36181d30e0a054c4c7957d10e20c0c837898a8a77074c0a981e3133e0ce47d34461879226840f1899f0e0a263c1b1898903a6054c3b083030c7626ec42588272766492c9754363879226840a9836287931b1c230898f133e42a44c996fd22020c0c31b83c907421ae428685f1132e14ec8b289908a770cd41a282f1156615fa1e4c99f08c2151c36391010c6e42a44c996fd060603bc3858557131e214425f85510a363db45be8991068a593c3df87c1104e43d442c8b51132e26541e4843d083e233c6bf446188c242a44c94461832a26221c9d1651aed038619a839301c2054c3928c652f6903861c9815301c2492c4cb40e182a60e4c8a5819513120de44c78145030a1b2c42881e30d3226645d980e12cfa265428783a10aa222c40ba439387261c140f1833506c10e4e0ca8547072626a48c68847106e198c84c439382a62d541d0850d224e0d0c09c85590a8e1c140f183350cc60e945748971216214bc2a98523107e1b044fb90f50a164b94a41945707b227e20a9c153216a0e4c19e8d7682a70cf41c9815313e6066c4c8415388c20e4c19881e30a76264c50694c90742466c0f1839313260cc450694c90742008438282f50266003408f812b02a62e64bd08343078f2bf44f241538a8e14544238849109a20dc87890f52ae255f40a986171416018c50283c729e2281c98a8a028a770e4c0f1819b0692594c4cf446188c20e4c4d5819b131111861c98195031e264a1c9c00d0662078c29d85b10e9226dcb258139224e13a44ff936f06860c5c18d80bb0d860bc44f783930e9e1eec3e08a310fba437487a84610e5a28a431b91cf1766229c3148a1907461ee451147498662078c38283610662198c4b888410f8620d486e87dd0b62151c864853b001a078c4d485230272449c274936f068602ec4f18461072627e417791cf1766229c85345b18a760cf419881e313562834b2591270cc627cc1a185b08a770cf419881e3032a28343318971106a14ec86e8b5913e5198e35986b90cc514ee19e8195141a1c1419881e306c30c2c80890ef1021078e3a8872503c659c2166c6090d35078e19e81e303a61d1401383392d7a0d8c3b741e38e8a1c9429181e3059a0d843a2872503c60b3418881d30a7625d48f885ef20de1b1400295910e632774124453b8e8a0c4439281e3125221ac29d85ed200a075c82c453b8e8a1c94435853b0622074c39891e322c24dac32081b105e638dc0e196bd30451cc63a2886b0622148c0e986fb130206c41798e508a771d244ff42cd8622148c0948f812a9645848fe803d244e0b32273c4bf098a526a1ccc53b09861314195832d06de0a4a11bc33d073208dc30181d31276128c2d0859d0e620e721ccc30f03a61f8c11b8603094616746d197bd02e2252400880a309ce0e641ae8e45004e1c4c57883a702122dec0874949846e) (ReplayFast.packedGroup 6 0x216408b40adaf8e3bb400288b9075a08cc4078df30f8e0a9c15990351dca436c62d88511a2a3aa405689a5124e3bc416081c8815b316c68a97c71dda16440ed81ff015a3bc2129c00511725f1c1d68d8f1ae6357c6c489eb054e0acc6c090db062e316c4288d8719da35c4129886d1b1a21660ff89a490a30b440f8892690830aec48e47cf863a1f3c40bc319182d1f3e3b18c6f0ae91856bde81cf0b3a175450f8603045513fe4c185d489b31d8c6378738845b3bfc11682390c2902b61f680ac87830034072912515fa12e41e084b6845b35ac6d6822d1af50dfe1818adf03362c621b1c0a304910bde002876481571b9c17b8c6f015609c413a8f9a85ef1bac373869b04ea092437386eb0d3616943268647035a5f3c354869b04ea0a12055c6e718de13fc29986a905ee02ac18993d104910bde00688d32b520922055c6e718de1c9412886eb2ff23e6c18a837f03b602aa143d5db17610a0e0a082832d9656b2141c14102ee492c2998b3b0eca1b9c5b382731fd90a0664484d88483232496441e98f1a203a0e7c53905ed050619e8052819f0c843f584430d41014e37586e70db61bb4006824100a60c4c0ad8123024e41fc0ab953314de033c0a09245177e18b432a904f049231c47ef850a828331bc5c280b31f362f4413d83fe819f014c0ad800d024e048c53783132a6641fc09482410dd61b9c36d86ed019e2e140598a7517a1033e06792690491033e0108fdf2b221dac2b98319177e08ac745405382de1bac3738281242e3b740298249004216741158a1f205a07a41d740538632014a055c3631685014e18e8241050200e402992170dce1b6c376800d15fa05041848fa10156155c7cd93470a16197c5ec93e281570a0401c800d15fa0904029831d02820c2437586e70db61bb46bb8c6f0072003457e8fa102de033cbc58a47234e073c93582830c8e09d49f1950128ba109c0fc80aa85075d2c14341cf8d761af445b93ab0505050601c86db001a0c5417681412d4e4c74096861d11ee31ba029cedd0dce00340fb852700a60c5404882d7039e0b4431c826f0f262c9231cc2490b3a2d5a140c24102de1bac373825100421eb4b838bfd177e18b4115824904b640b42ce84a303d30a040f486a10636110a316c39f04da168e08483ff0a231d3c0ca872e89ff3fb413e8b668483090401044dd86f2036418a424182de1bac37386ed001a1eb4b17874719920c84110831904823f7c26e84430d4209d432687cf22d254044528f7309fe056cae344ff902e37444d144dd8b3a289c31686be854b051c176428584fa0cba140c33d04861a24010962f04561a2c343859d1fbe191c32881e906e609f413c810f16962efa0f4c00d03d219340d68b5683d300341408285065e10540f481cf17aa0c52142cb8f24ad096e26e8ca681f700844aa8019098a048c092811b256603ec010893b2b2225540b782372f7a13fc115825b25de06a481582a50636396473186950d1612c4b178285017231b41c48c512a9e02ec28887f689ff0084bde83210b46405c89e875d0e8a32fa07dc0192566048c262816f22da08dc23e80fb0642168c80b913d09fe534c31c40fb804224ec09295910016550400c92b30236131407d800d04564bbc0d4902b054a10542ca8bc48c7318e412a87ee907b090418e80210c06128c2d0852d0a6214bc60a82a28fdf5484589475d8a024c5a2d1c603094600822b8c523062643a21f1c00d0d761af442a83e30b09017e001938680bb017c02e96f3294d132e26582ad05363c12265cbe31e29113e0d381ab02cd10865ba8b7316de2da438286b920250f1e36f91e28787229c09d80772d110d864828d8a80a301446bb81fb06ee014443296fd0b4628ec5498afd11e254aa05ed6ed0b0901463e48a0d00a22d541d080bd2e0a02cc5058b5507421434971875c817b07ec84a870b0d8e27cc3ad876b2ef2575c3ec8a8513ca02f407689bf2d92070c6de8dc30e2a15746e094af1b7d014601081fb0d8e1f24506909506c2282c05994fd107e43d43f88051023e04a45e783a080a3282c0fd909523360e842869311294211f4028956915f60ec49db92772362400a1b0c1fb0e16148c4f985570eb61dacbbc95d713ca295405e80ed1b76268a0fdc1fb216a0f0a0fdc74f1aee07ec5aa83a083f707ec1b043c3889e168c2b883730b4615c450789f3078e078c28a86c310ca210441e8183126628342628a0f0b460f1c0f185150d861d3c43284cb078a211c2e9924b140a2cac3f784212eca59f447c83c3283d20f6432818519e611f41e28a0c8ae3219457e8a9310810f1e432834306a60f1a265ca0f0e0a59c443290d12f422e644d589e5068659742d18afc889f283c4f986c32ce21d3c8938b5506860e842a1850d141a1f243828b99078a211c2e98837179e132c38c811f0856113a1b0c74f06c2212c1d0436193e6283c4d596710e9e28345ac88470ba605c408f8bce83f759c450786cb03f642d450687051aee04f418583610672438c286811f179e174c2bf8801140a4adca4187ef140e1e14416976483f715c41d090b503f515c62b88129216a35da2b8c74f02e107ee2638a0b1356283c0fd883d140d07ee2aa8d770ec6148c09e830b171a25ec83597532cde165c1b685712bd607ecb86484b96aa35da420c9e5140e27cc3a78a0f2ce2)))) (q (q (ReplayFast.packedGroup 6 0x26c2ab86c70e16184c2118b17086a048c0938455044e30d422c865709f2416c20f902a88b3122c2a3867d18464c441eb87ff10021f7441b84890e3e2fac29584592b5d115604d86130ec6151c37187450e965ef422a867d18464b8c400883729fa1acc4948f8516dd115604581572d3220445b781b11cb9055e0ab92a1105a41ea21ac52322fa460c5b797bd03623e14611808b02ca4a843138e5c88471ae4ad0883f21ea1fc495b9263023e460caa3882115ed0fe6010800d00f22eac291856505961b8c19887450eb60b9c21186b907f21c6c4b894790c1e30cc2a99183095e23a480e81230a7214d445388a9121e5d641e395da8847151c006856506621d146208b17180e1c145ac90c5108e21343078617106e43d43a5871d0aa655843fb9299262a308a173c00d1756148c09e830b0d964fd4808864b05ce0ba4bac81231dd231fc1b6941087f320fc3f8883521ba1ae493194a1023e40448c1883919620fe45ac8c291fe630ca1fccc011fe6300a042c879049101e616586e306621d1403c8085224e2eac1a183f90eb61d3c21a90b5224e0d0c5d585470846115461493f91801115624d93131fe620042e9883724c625c408f91831865108e33e8547084510d633e85470d661ae411984239882301c61187050d862a421fcc1af01090efe5268762810b0b2c04286b30d7225aa042c7450596151c03c80850eb6026cab483bf08460fe4400442396a2064c50143f9810a1d6c3a282cb066220dc30e871a877f151c588879f16a22c5c40093b5106e1acc157d4fd0041021603c82cb0a8e0cc43a2874f010a4ed4359845516222c7424d93f7262502163a7819306622c443a4849b0fca4c4a03cc2cb0a461b8c19887450906108c1df89ab160204f4119830b0d9641fc03c8085011e51cc21a8763131604a42a88f8129f20fe43e58b13092a0aba21ac08505961d142ab875b05d612743cf8b1702521544a7c83f8877f42545d5842305960cc43a287630e9e0efcb258c07181a586c1e443bf801a1254246964b18060efc602442389060b2c2a38523001a1b8c1988745058201444c48763086a449c09c8bab068645ac2728495091a1f6c3828b99108e20dc38e87f70846048c34147db801a30cc61d83bf8aa60efa272d127068604e419887db09ca1ffc40090dd0ba62e6462086b924c61c6c08f860f00420c6445597cd049113962a392b70abe31045b784e517320bcc42490f3106659745f547db906a20fc86e90f517324adc62044358a8e0cc458e898b276a3e04a7c86b307622c4c84b8495107e1f6c21a802093172c5c3a486b9107e43d43f892b7294212341d893bd16292626160805109060b2c3a2875b05d612743cf8bab212a2c5a3cfd2b70e13200441b862fab420082241c483058218ba241c17d0a4600343718483032658c40fd89f30aa653e42ab875b0d8e04f4119830b20fe404446f840514b617545d6461d8596026c3098020890718bc0be82cb0dc60cc43a282330d6611543ad809b1656184438d883f21ea4adc5d58aea88ab064c3a742cb8e1217342418c470ec611543848b1b0dc61d1441c8bab2022309c61f8c0b06aa04d4361918318623fcc8fa83a322460b2a241c6e30eb6026c241861d0916126461c8821184d18763a28483175630fc95b8805104e20043cf854308aa45f45b9875b01361c2419880210362460c61886cf2f7a50747c2823d0c6e309c10787fb13a60c5c373889c89071c242e644558e122c6c371874508aa1d6c04d85cd025230fc28681270246047c006861d18624b8c8fa87ff184e1f7404588211872120c5378bee8c3b06240948c3f0a86049c091811f001a309c8f78b5118721ffc40087dd0ba612249318bef0d662b0483d4455825230fc2a1850d097a048c0b7811f0e122c6c00686e30e8a1d8c62385cd08aa302c09a86c30c3a30c4257802518724a646138b4f2b7118768fa8c2710421874428cc39172e2fba22ac129187e173409e823306161acc86984551fe6309a384cbab187e00342918565141a04e48938745212a311c38490e3103b05943738021062e316c151470989d202ec006816f0246049c06c893317de1c2461c462f832601422e8cd3525f6341a2c1c4311bf9158e40e856284670c2c62a41e785825f1c62d82cf10a2160c31782331dda3aa47788d1503ce1742317cd712e5236346c48ced0ba3012c2e890908b075f1c31744c98992160a317c62f1b1d25d63f5869c8993132486d829b1171227645c889d054e5cea4b5d3b515d52526575963117ae47d40ca89ac925302241e38bf2924f3f3c71582a71ef9241656e8b1691ef354c68082a71a5d23865358a3715a5234e29f80a70e7122967cb8f7a9133046c18b86cd0e7921f609396fa90db24cc48c481d903a00023e3d5f52ada1f1a371c02110da1b8c42c800510e3275414c46e38de221b437195e690db0cf4010886d0de20c7418b87fb2fa209244ea81c890db2b2418e80210ec6178c2f781bb0491210e16a91fe8ffb210c3fe41c9800a072486d486b985a307466647c7897628445964591807e4b5c32286f702be04b22c0cf191e3a0fb468c43ad875a383c15a8e68875b0a7c14e8de284a739f45b541c991720accb9d41179ebe380c1538f0c815b5f1c00288b904a63bb405685811de65cf415983171e3e316c4288d2511c2) (q (ReplayFast.packedGroup 6 0x137cbe689d7015a044c25493a2813b271c010405d804201e4007805d11c206c404e8321063a0a8c4b98280813b1b8c03c800f00ba09fc1cd86df0de623846bb800d04b608ac1758e4b268e02748c180391ada135c4ef926b028e457c078409d80f21b8c007805d04fe1b7c379839b04b608ac47082eb1c964d1c12481b11aee5ef434a8e59021e08b404e816f205a1074563926b277a03c204ec249001a0a8c5a38317247a0a3404e8bc0845b08ac12d81a903622f1c85082a3062e27ec1a4822d1bb109fe470802105962ebc21c81b106d60c0455083671539017603c800f11c21b8c373827f00ba10e4010405d80f2003c47086e70dc609fc9b28907078229e451f86e50dae00840d883bf1912220402e844526ba0b84a728e5506ae2a8a13fd33504fe07921e0c0790dce003c470830100420efe002921484ff40cca99947304fe001c2b981d486d754ec44042cb863a21ac165434995f206545f542eb8de62822165c321063a25cc6f88869205508b609086b928d22ad2113d325120908562af92b70a2a4c9452241af8fde06540cd8a42831345d4935892082af06640ce8a5281b3211418e8223103e2f4a00ac4f909861712007d0b501b2003c03c86e30e8a06bc00a8189188e055c62081b30d722b8c85b8021072e20eca3c8c3282af03640d787450dc601e40078157002906263a286e300f2003c06c81af002a055c0c48c0b0c0a0e5cba1916d10a230c20c4c3312992301c0cc874f072e5d0c8b6874b186a2e5c5f5401586622a1c5508aa3002a2a7435c83c9106a20fc86e90f50fe22e64bd092b729420d0c53c847d076244946338bdb09ee141c3a7840b0edd00565518aa1150e003419880150e9e06245cc8847109a20dc87a908b0042151c4b8958d0d66185c98741af81b2003c03c8745035e066c5658215158a00540ce81e2842b143435c819d03c60e5cba18ab7157e520c400883728f200820d7c19b035e18141cb9743156a2af434c916d150506be3828215106a437486c81ae842b1c1419883c9042a2b941cb874b1d2600820d7c1af151e085600a87e2835f0cc428683c90fc620fc1cb974321ea2a2ca418a8c83130d0c1a988af14f1055e00a81990e9d042e3c48ac681b31d6c007c763104a0efc0c18143028a13dc3b186c700f2003437180d9001e445c06a80cd0e161d0c08592d3071a518c08386bf0dfa0c541048477036903660c480d9077e060c09f814509ee1d8c03c86e300421b1c3a18559001a1faca95906d0dfa0c540d78a9308de11ac7b68156835f54ac00688f12b6a22bc0ab83c1010e12e20abc669144e025410a816f015a08b206cc3bf030604fc0a2850709ee1d8c3638079001a1b8c23e815703121d0c06c83cf0042154c3f5853d0cd2289c04a40d988fa0034371841b1526284406c92be83131c2c3b1415788fa0354385810b801a033488b800f0d8e1d0ca31838d0d7e1bf4968831481b3021c1b5407980f20654371874503120364085876305d61b1c0ab81af0a86501c8be901115b2089c95b8b5109162c9c4108b36844f06545868331101620143e1882712da0d0c0108ba9230618dc59783f5256906be0ab8523032a1ae40d78227059620fc31742cba1ea1fc495b94a113622bfc1d8849e844f1c24286819d25c658c20d7c6b90a46460c0d7808b2272089cb3c85d308fa200495b41af8a1a152c3848b5125c62c7a0abc11f02ae2f3c85b883b0c5d055e0ca8331035e2c9c165830b02ae5012165c1950a8614343638331161a06744db808b1042055c59b831309162b6495b8801101620142e987c3104e13344b683b10686103c5d48021095a18dc1fa8680835f150c3638b511002202c2e987c324c61acc1198bf3161a2b646fd896d0c6e0d0c3fd410b832a062426380d90a4600343a2875b059606bc08f816f0246049c0ce872f05ce2c9c8fa8b2f095e560c8f688a9114e14e429a810b078e576c46c42e786621ae42a5850d24c605ec2e98b2907f220042769315167106be0ca81af032a0cc48be901123060fe41738b2715b22c3459783490746240440543f9968a2ca442b8b3085cf152c0ca8331074a0f24581883f0a1e43d4582931509da2c1a165d299032a03643ad81af833a1cba06cc523001a1564893813909d215940d782e702de048c09380d912660b2c00680212f7e11cc12d831b0a7e11b405292b30a16188c0c342e78a4604e4893881d0d610b2e89382af80420c5c18c82490f5a271c18984c8831306243b19095032a062417587630dc61d141658abb1756107c17386b30dce055c5919313100220dc15742e78dc606545d5841f0a460b9c2a386c70e8a08cc584843516a24c44591842307f110d640588050f86209cb2783430042312c5d444238a8e0cc427084232c9e0d0c0108ba90c2618dc340845d104602ec3ee951722b212b43a54423832a0cc43df88270042261c31e86372b5e2be220fc49909162c8c1fcc82116650b9e17e82f115aa4fd458442cb832a0b9a0c4c19503120b2c173cbab16790b2e291800d0aca0b2a0c4c18905972eac49e41898eb6148c0ca800d0dc60cc43a2856517562cfc2a3870505ce2c241a490d92192213c35987c3125225b456a41578116274c869818902ad089e93194a1023e0ec4a5e4079801a01e45d585230aca0b2c37183310e8a00842a383f90ec6) (ReplayFast.packedGroup 6 0x20603c81470076074c463800f011e492c0e08761001e0e9c1ce81af09762244339812e80f3003c0d787b303a6003c03c830f145901e6007807902a20e740e9822702120d7405185870ad207d41388187010217cc0de41f583a6082c4e84187830e054408987610966003c1ce810906b20d741d386dd0dde05c48a595250189054611783ff001e074c0d7815103c6058c4ea81f482a35cc40a882151a3508be113822f03ea003c1ce81af089e028c1ae942b01da20a42aa83e122961b743778922845f003c1ce822704e20ffc0e981af2e6207d42cd8247042a08bc0f1421582a20854135c23b19d9091e0fa800f073a074c113827107fe06bcb98859b045e0c140a88d1a845f18d40b141f580f2003c1ce820b06b6074c007894480f3074c00780790b3607d44e84079801e492c113800f073a08bc08481d3035e5cc42fc82470ce61a745178d21025e01e2123c227001e0e7411781d304d625cc2fc8761166908be0e983590d5d089e00781af0ec9085669281511e3d0726777822f1b15051e0a381af846e061e007924a828f003c3d94105800a0a6418e81c8801f0cf40074095812a0acc1588dd8812b269c7034079820a05440f1400f801e008202ec00d173a044a007c079001e1fcc6bb805d001a1b8c3a28147012a12fc8cd85510342411c0c382e1049208ac0d7902d107e43d428d8dd706be12bc60495010eb6044c02788b701e221fc40c87cd1cc61dc42a39315274e2c520d7c079001e1fcc198874528ee1c6c28d800f00f21544115824928ee12fc3f983310e8a1acc967810b0e0655c20c3c7450dc601e4007805d028e068404a919b024a35dc8b184bf030d068604a919b024a15446bb9163097e1fcc00681af0c2e08540d094790d66146c47987b123ce092418e82cb1936305210ac00d059106866bb91632336049410a847d107e43d40d04215907e43d40068113021e023446b825503430c3470f8a96812b1fcc6bb822d012a460c0d781a128f220fc87a87f1044e085470f847d22e2091a04acd770662047c11390b7107653f438d837f0c1e0254a3c81ae812b5e2c935800d095e3024a80809520861a74056925f0509089e9318226850b1fac142414780f2003c3f98d7700ba1b8c1988745032a09dc08f816f051a051c935822d120a2f3c85b883b2b421c6c1bf860f2f1612bcab082e70d3a19440564147828e0b86be3800511e5051e170874500f2003c02e819504ee1b8c146816f1aee00340a382490352185426a84af0a9e540440c8113009e22dc07842e18e8a01e4007805d032a09dc0958125097e1b8c1468d77030f00341658c150aae1d8c25795010202044a0a3c4bf0e8a01e4007805d032a09dc6bb800d0d66051c18e82cb05c22f2460a41478dc60174359800f00f21d140ca827702de0a340068dd7030e051c479851b097e35dc124822b06be1104085875b2a02044c18d88b70696398a170c4bf001a0b2c6458c14859725cc0538ab8851b065413b816f0fe635dc00681af0c2e0b2c359822d024a04ac28d88f30f620a348f38249063a0fc472e42cb8fe606bc0ca827702de047c6bb800d28f220fc87a87f1179e2414092812b0336387c52082c98a321ec4146c08d2f161464084914514de0824bde8363268509de3f98d77230609dc8cd81af28f20684482883f21ea1fc473996291482461c10a427f832a186a13bc6b32dee08b2123cc2302422a5a116c1e7032a241435c861a83cf4e8435c8226829b00ecbdf41478a36569a07dc0a7182903162aa96d4815b044c9ac810e813b0424890810e80bb003c03c809d11c235dc02e86e30042271c06286d1015a03eca68869517a254a408740fb8da20dd43858557001e01e401081b11aee1fecbde8a570cbe375c64484430226043c2388ae1050902b6062870b015a027403c8021138e017400686e304920c7411087fd2bce16a41cd876b008253b40a38aec818b027400780790042271c47081b11aee017437187630f160314124832105023b1c25789752a01031602e8079001e35dc3b1878b015a027400686e30d2a044c08788b7007211c40278c7f267a03ec08c86230c3e23e4352839b12560db412382ec815b027400780790042271c47081b102de35dc02e800d0dc61b9c48382c90dca02b43b1878b018a0ebc34a95010226266c13b88b708e2258c31c40c5991209241b49501202d02b636b809d001e01e401089c711c206c40b78d7700ba00343ad870b24ee0dd45fb95af0c2a0a04171926b0c0d027604e80790dce003c47086e3230606bc0108005036210e416493a1075e2a7a04ed6f700f2003c6bb9183035e238401081b100ba027405697bd0d2a1e2c062814d03ce4c9435c8de71d360484a8741e7920a28fc35c81211bcd05360d8819506ce2412062c1b1274206544828a4902423762056c079001e460c0d788e1004206c46ec8e5d0c2e4e840ca89050242292204ec079001e35dc8c181af0042238402e86e30e8a40cc3de89fd13ae50540b981130a8211f404e831d063209b413a82992e520e6c36980c5015a05349d08617022d05368c181af032a24142c1868c815b00840568195120a1a340908617149102b68c1802106624e8410a8617100223dc4938837029a5eaca49409d8f7a01e437181c9113a079c1cd405d801e01e46bb805d013a00840dc87bd13fa))) (q (ReplayFast.packedGroup 6 0x73c12d8cc32d860abc3a3860b0d9e35d45df41638ab215546388bca823b032418880ab02de056c022814100ba01f437586db0616148c0078a55142a392cb178bbf170a46f48fd864f179502ae0648311008a017408e80ab02b3460c1d740ab81560324188805d0616148c00785fb18de2ff494d8b852e0e5b4454040ab81920c4402e807d008a1bac1858523001e02ac0b2933b0276222c72589a3033a604a055c04501921bac00786a30d361b6c2918159015504760078557190e56cc32a40fb85ca5f7a055c00f09b605cc8cd852f2d0e119c91c407d808a032437586db0622148c006800f01f624dc03e9707023a00848c18bab11be173c0b186010d36193426d8173015614bc0b04163801e1b3c63788cc8157003c0558746823b0114053c05d014d02ae055810880fb011402e807d014f16940dd802080fb01f4291800d01f624dc02280c906160c44007802123062eac9cb83af282a04740538c16823b237c1c0832f044a028c084407d801a0324038807d110a03ec08e805d06164d9c0ac808b008a4cd429189370db60c44007802123062eacb4a88df09b650540b985cf0a5e142c0b18c1723f60c64818973882c7003c1c0832f01ce058c0d88655159e38a20b1c381001e058c7148e951ade3a8c71f834b0862094a0b1c61903f23a3c71c825d1b7103ee02280c9001a148c2b2815b02820174a9986eb06160c4407d8381001e5cfc5e88bbf159e3cfa07dc02102b6011402e9533001e155c60b870b0632044c124825b08860eba064c1630192003c3639341001a01142cb88e5063247ec02e887d004251cc53e40c982c60174291800f2eb20324365906b027a0ba40fa93628193011400681631756237c01085232eb2017443e94730aca0e9c0d788a701f60e0418c80c90b9e09220d7c87d28e62eac1d3800f2962274c8c1865523f207e40d881511ced03ee10a8045001a058c5d588df0042148cbac805d10fa51cc2b283a7001e05bc07d8867035e07bcb7681d7044e0e1c0ee93ae844f003c7648f6f1d020b140d88b65032a2b4207dc02102c621f40068523008a0174a398565074e003c63786552dda06c40a88c93192203ec31c42158042011402e816310fa51cc00685230aca0e9c00782150caa06c473a839105e61f0210ac00f114907be0078c6f0baa1ce419088d282c7003c02e8ef926460cf40f78523001e058cb768045001a049c0b78215225205ac46c85110a0623fc1ff8363014a260c45d4215804205540948127042a0554094816f024e0cf40f78523001e058cb76804500ba0c6419089db26f6089c2508539251241647bb86552bfa1d1a113c00f10ce329432a4215808a01744c08523001e096c124822b0b3a4a247bb41f586da276a0f7c1630a464794006800f008a165c47288dd0d0e0084022805d1302029a0b1c33d001e058c0108c6f16c5058e007805d1df2058c022800f23c64d042cb81f503de09220fac00f067d07be00791e3268200340228597063223920d7c00f1942335c14b8ce082c70084022805d266a003c19e932316c605bc30a8147014f0c641244045867a003c4bd805d004201144e380a718b62164360404580424ed4007897b00ba148c0228123035e0c7c687831d062e5a7c44c86c5224e1bec0ad8249144e1a4cb17811302c506be010800f03de1d1c0fa80450042017432a81b1035e14d429b8280835f008402e81f50caa06c464481ef0a46003c10a912b008a049c091816f276a00340d786f902b6092418c8a15147629bc0b141af801a178c2f6963b082a239c48681ae83df148c0078215225607d4022812700424ed402e82270caa06c411781ef09f62e8489d825a845f003c895800d0a0214dc37b88e70bda58ec47d81f9192907be9da81f5044e31b402e8655042a0114093812302de0084007897b0a4608bcaf381a902b61ae41238a551112044c0f7815382a628d2123c16f001a1374537812f0b9908be01093b5001a0c6450a82211476242c0b14227801e2e9210ac1f5001e31bc5d242118e8e00820fac0210a46003c60b86c723f60c6453e86f6808b0a8c18b9127001e305c01093b500ba01145db81638caa31b40d88e551cbe0e2435c85cc808b148c007805d00420c5c60b912702c60c749da9183030e06f4005807d2d3e47fc02285ed110d06f632a81b1197a0f340d7c1f91cad061e007962e82c7003c63791832f7a1b3c7518fe1057638c20a8c2fd05e60842053c00f2bf638f437c405d801e0c4c02e881b00ba0c4c0b1800f0042190402e83130a460c1c609932280bb047c1898523001a003c0b78123024e04a454a80a72d12478c47f912d23d628ac1e89129001e237c35f85d50d522eb4b04805d067a12ec50880a507fe02cc4a48fcc814f00341898a950252048c0b7800f0a460224047815123d6374c37d95bb086617acaf595c111be1afc2ea86a904922eb486780a7142214fc5a984c082a31b1436582930d8a140427d808f0112003c2b88313001a05440c3853f014e109448f824882a356a40a841878d8a00340c385ef26361b6439185ff0f8d061e36586c5001e1be4b109591044209220a8c313001e57ec37c820123c5051eb678c6e825f0654bb8408183320c0a03cc079001e06bc44b87b280f30c3c007839d06b602041138079028e00ec007839d03a607042b482570b0d) (q (ReplayFast.packedGroup 6 0x10f47f6405d8042011400d8249175e08ac02e932300fa025202ec01b0456096c124816f205a070402e90888383006c124800f2bf9017600d824904b608ac0b7902d175e0cf402e800d001e128c10a81c10bde33fc85a921d082a21fc6bb9107088602b210ac00d001e423491485db18c22d6a02ec173001e01748468880838305cc0b682f5044d054e0b996710eae054a0d0c1970edd061e1f391488303006c1244173804208540b98243030105ce0b9800f1c1105ce0108173000a08520b9c187047a047c010801b001e58bc11181c1001605cc85a8553127d061e11e811f008a008419e81870036003cb1787bd02e6154c13b8d772f7a06540898693034108f60c080208473003c131422fa3b20e8a111c00f09a501f64c1859d00fa13fa10ac01b001e58bc010407d80fa5702108c0450629061e01082110036061a0f4c6a3089636ac61740018002158c3bd86b903d1084601d802103835efc0c041b983fa0eda0c0c01b001e05467b088071b29006e00d8020822f1b2c22840d9842a3d6a067c031177102f62f186eb2b825db2029c1d31691006e00d80d9017a0cf4067831d000a083c007804502a2014c0c0811710ed054600d80d902a2180c2e780bd067a05bc18c84730c1654046bb4181803603640a885ef008a180c2e7859d017a0014006800f038e0834103807d103e5404a7b4117808a183c08f86b30662195402e81b1057e1ea43d0823c81b3033c00d8005067a003c3a38c6f008a036437585ef0caa017490a40d9819e0cf4007801b000a1d1c0228319058602f41c48c6f01b205bc34d86a30fd645a46bb93a1095212bc5d180b9202e060430b8c7c81b3330c644823918e902f605e80cf801e205a05ec01b000a003c18e85fb003602f42ce833d0c06173c2a983211fbe136c3c495f90886175406c831d001e1aec0c58117036219546fe8b4d0bde380406797c31b6d045e00d80bd067a167430185cf0aa60c847ef84db0f1257e435d8c6d031601140b685d5000a045c37585ef1bba195208bc4db017a006c7ef83210c06173c22180051bc61e246f085d501b2003c6f280cf2f8636d205ec4db063a006c002833d001e1d1c99180bd1bb2045c0c5c04518da04840b6d54f0ea25d7a08bc321001e006c0028747067a003437586bd0d763db463788bf12e5036600d80051aca0c7444f40bd928215b200dc33d003501f6006800f1702146c05e401b863a0c640078c170042045c0b686f900fa036400d8c6f0d960c2434d86f712ce1f5206cc07d001e045c108407d801e05b437c81170632008460b804506420c74006818b18de1f3c51097bd172205bc6eb926b142e01f45cf8315220e110c8248f8315de0e7c9638a3a80fb003c0b686f9022e008402286cb0612036403e418b8c06045c0108045063a06e42cf88f30316089493582a283170c640dc859f11e6188c0b681170042003c60b804506420c7441e818b0dee1d7428484fb0d9614fc80b801b0c025d9432985750d424494a7b84650b45062e0b683190042003c022832109de13c427b913d202e180432986a108ca062a0dcc60302da008418e832111ce003400784a311f2154c37b8ba1202a13c422484432e5d05b6010831d0642239c006816d0c06165461b89ce82db045c18c8021063a0c84473800f182e00341f88e4f0e8e147463782a70bc6175c6ec85850c1a0a0208bc021063a05b408b81ff10e1045e00781172ed20c64892416d822e0084022800f0372269437c822f062a13d406c4117863a0c844738021022e003400786030b421ef44de88f50c625a840974117863200840078641182e0c740b681b90b46028c11285690c4a07048c1811728564e8c36784a925a105b618c8021001e190418e832111ce305c022822302da269437c822f062a18b43ea416daf8e23cc0078641008a0034391800f0b461fac34d8c6f045a3d9200dc31d00360a8a097d3ab11f24b0c2c2401b8632051c18e832111ce0034007816f025e006c2f185d70fa221a40b6412f8632003c0978263aed24492097c00f0632305c09780450fe6553c12bc18f1745006e12b802106420c740078b9f0aea2e4400d89732055006e190831d001e088c02288e70dea1b8400d42578632094e0078045182e561c6374247825a481c0208872845f01140078794844f5d845dd42159ec219bc7b141ef84c61f94b8f41dd807e4b5a0ebcc471542309c61c8c3f1816019c28b83d7097a20ba0e7c3390666310a0dec333067230e4618882b184d06ee1998339187d06be166876482cb17bc7bb85a52405058e312822482a31674510411d868e2d12064cfa305723872053c51b300501f600788e1045a06c4753405d97c21952022c07d001e029c022805d00fa41b40059473001e0c5c60b81370026562c064852300420cf40b1865502a206c47288c8b29765dac022805d00fa0cf401085230192003c18b8c17023a058c836800b28e619540a881b11ca21b6c6458c6f026e562c355800d1f7617b407d8d7f11c5058e010906d001651cc18e8186823b0cf4010906d001651cc18e92570d562eacac89183001e13640de87388193011403e80c924ae2fd2064c07d001e029e5d5966e80fb0114053807d004102ae6b780ff1a1501f602e80c9062201f402286eb0db60c2c291800f015605040ad816f02c6295408e84f91742) (ReplayFast.packedGroup 6 0x5f6a00bc005002d0e9e0029730873f00146d14383800a0e0a1cec0051c490e6e0029068872f00142bb4395800a54b21c8c00522950e260028d98870f0014ade436b800a25a21b3c0052a690d8e002939c86c30014a59424b800a092a1afc00528750d76002940c86b7001478b4359800a4e321a5c0051cd90d260028d7c868f0014962433f800a41c219ec00524250cee00290d686630014839432f800a2282196c0051b410cae0028ecc864f00147674321800a3eba18fc0051b3d0c760028f8c863700147d84319800a34e218bc0051e510c460028f70861f00147654307800a3cc2182c0051d190bf60028cb285eb001465a42ed800a389a0bbc00502ed0bae0028f0485d300147d942e7800a3cb2172c0051e650b8e0028f9285c3001475742cd800a394a165c0051e550b260028cee858b001476042c3800a344215fc0051b090aee0028d1a8563001419642af800a0c9a155c0051e290a9e0028d9a854700146e34299800a3eda146c0051da10a160028f94850300146a14277800a3f02135c0051e69074e00281d306b60c3c4a2426384d6349212dc0051e5608ec6c5425792060362129c0051129093e00282ab02a6386a122c005065504de09b8022847300141224231852a0aa41188e42808f00140234009800a494430182390011090e0028e44847b180c2514239800a39142924171800a05c40bb852f2d6d08b600288a2844700143ad8046842b001497e4211800a113c34f869b0bb212d2101c377122d06a60028a391b4d0686018919c82cf00142df97af02cd065e00290d4831700142cd98048313165c0d64183832a066c0a48302830300144294175800a3cba0b9c00514c505be00283350d723ed20acc03b0945054e002859d0f5a0914301924b0945053e0028360802b13ec00a4141800a0eb47104133800a009c2f2809880532054014849b13850416637870b000a1ecc0828627138e251c8118960820b03bc0a38c6f0d8e1cec139832311ce235400c86091cca04143918644820b00143d98c6f0d8e009c73287232f8e1be42c88947037503be0028764815b00142f2940c814f54fc58840a5800a0ce4230409986724e8204bc00502e90246506849b184d019e00285e480bb0cec52f4045808258ea01dc0052495009600287b280430014be0401b800a05c2007c00518da228a002c1730036001419e8c6e800b0cf4010800f004a0014be3801b02e603bc3ac804511e62d0c9d0822d29dd003e00d8025001e00842d0856080370cf402e8025003600843de81db2f7e00ec00297c712aa19b40b9800f0ade17bcb50818b10e6019cc0f814e80cf009401097c712aa37f202ec0250036008400285a1001a003c39f831711fa1f6200dc021004a001402e8859003608e40228067007e0244007869b2f8e5da44798185025a4b7413e962680cf009442c800500cd024600d8559008a003c012805d10b21a6c3518c5b000a12a4257810901a6031c048806780ce08e2048c0250c6a18940b784e70ace088c385866a8037009400d833d008a001445c97c7012d019e012800500360c5c44e405d804a001400788d1020a009619e8021004a02940b9801b2336062c48e8dd8804b0cf4010801b00ba096c012405d80420c6c0b980a5008a05b402e801b1cc61fcc1c48256804b008400d822b02e602940228181004205bc6378025205a14fc08580910b9e23cc935842700ce12a4089409183020094221811300cf01146bb805d8302183c08f80a500ba05cc2ac816f01220e54022836f06e60c6c63782110bde029c29f806709ee146c28f8c6d18a2026488383970311026620b81730172123c3c0406780ba0e541b7821102e6029463785ef014e0dcc03380990309029e00784fb1741026602e821102e6029463785ef0ab200945da8bbe80cf01741ca836f042205cc0528c6f0bde01140b6831b0ab20084012800d001e13f428381832ed2042c1d788bd082254042218c5102a6019c0d08d4b18c633e2048c33d001e449427b85090302017498b855902de13f481691272c7a008405281730036094c0b68c6f044e128cbb483970282054c30c8e63032e0d4c31440738072029a012c159014a0cf40b7809100ba485c0ad811f00c605cc00d800d001e00840b68c6f004a080c0468073061209241158c51044e40b428b91d30f06174c04c83970c4612bc60487f31f421a8482a93e310aa31b204cc17300ba05640ad80a5067a05b40128309044e04cc048808d18a2006c010822b049205bc90b811f00c60bbc05c83af158e2f744798c6c804b0cf40b980a518de00840ac816f0122017490b815b0036084436590b5049208ac01283af158e06a404bc8f3045900960b7803902b6003400784af2a020094027933d012e093c2f6926b0dee0504056409180ba08540e98159242e006c0b7822b049208dc816803902b60c3c04c80912b8e5a9c1f184d6842b056402e815b014a05cc0b6819902a5056610a801b049200841158158842b085400d8249230608da10ac021003608544208dd9014a05ccb7b818a842b006c0d48020814b155c02e81730036003c02286c72d9e0e54010870b1fda08540c0816f04b614fc60797071aee2724bbc94af015a029408742238a7e39ec231810e842b006c124855702b205ccb678317054507066a284311a9902565cd85d080fb))))) (q (q (q (ReplayFast.packedGroup 6 0x57f467f810b0aa2146c5c389390f6204bc3018238821717bc34d8085240657f443c88df02b202760bb82170779024e11f82b0810b17bc34d8313013a0214376800d09e64b0c04988ed02ee14cc4738217052208e42c8801a817f0adc15a8e32815b3a9c18282b91bd1024e01d80790125027603c800d0d8a1b2448488fb0127024c0138339026601e41b98c670c09024e00b897d048502162f7869b001a1bdc98b8085012602661b982170876108a049c5ef0d36054c00d4085810a024c2f7869b0dee054c98b89b3007624ec25195910b82180c2a887b10456042a049c093036a025a049c5ef0d361bdc19f95910ae64c5cae089b30d42024c0f88097842e08e2049c00d0126577c197409386260c242f7820902ee14b49a3801b1f42142c89083fb0952024a042c5ef0d361bdc354833f2b210076363875b013200742f786f70dfe0214ad68283282902163ad80990d8e00742f786f70ce2155c3ec86490c9e5bf438591bb010a0ac404b83690bbe028c9ac80f10412016c98c850a812f155c3638099003a575c2f7875b0ce21f64324864f2dfa08dc1c88109013a254c00d4085801a495c2298084803b01e43ad83a9003a423418a401d81321d6c363800d003a1f9c37b88c50bc61a1c05f88e4803b0ea43ad86eb003a4f0c34d870714e1007603c841f07521bacac2800d0ca24dd400e8bd1004a1b1c3ad86eb1ba604a408f864f0c92155c30781530d16486c29281132d6e20b4abd903107fe0e844e089c508fe270a00ec0790ca256149ba864f0c86192420f83a90dd602643ad86c70aae009498b81ad0bf6009c04b816110f6007204bc75b083e192432180990d8e0ea43758025262e06b42fd80270d16050400697870c9e56142228097059a154c056441f87521bac04c875b0d8e00845af43a9801a02648f288310d0e009404c91e5071b4f2400d40bf8646092405f824a86f7044c34580ee82c301e47258bd10b620582042c323010902b603c9351066a118204cd6fd00f202643ad80ad0ed61bb403385230a3600346bb8a69003649ac8ba80f1021201cc0fe920702362e92111c07911020c541bd40998a3e148c28d875b0d8e5bf438591fb2ef218dc04c8079007600743f7811f014e088c03c8a9b18322a72111c079031e2c54b578b16814f01e4053409980f25bf42918099044506be31081ae85df24240d788f885d701e444042e58892044a166c4c30ae6223c72542aba432043a14bc2eb0556117414b82e52a660b32058c07905de03cc11d8025096240a402383170d2e1a3c1d4858f0066094c183801b0b5a17dc3d682e5071a24d460f8c3107da0aec08382a3013e02c43bd877d0f1a1adc407438d804a12c481480470d2e006c3d682e504a61a3c18385ad062e0ea4336800d071a340c456833f0e96066c55a8893154a1ad41f687f90576076c6b6438d808e009400d819b032a1eb45218929138d0bbe0128429085e1194960825b84b63d3a123c07926f1051e94e860b2166236c20f406180760182037c119048d0186033807900de0184637846d028d099e2998176846f01e46bb40b380f24dda030c07900c202cc637814706ee4ddc037c75300dd018603c874518de1b1c8fd97070a462eacb43806122824d0446f859718ba5304332406f80f231bc363874500de08dc133970728c60e345d586bf00c257ea133c07918de11bc0a3423780f231bc363874523f501be03c8c6f0d8e1d148fd807918de051c39b855d00f2051c1bb837f00f21d147f6908d028e0ddc58c819301663994291910b00de0c4c044917d22825d6492b88a70212028c158406f80f2148c32d865f004e310c38a86c70e8a4dd40378ed7094e018482941d380f24e82030c07906164a6c1898b850e8a2ff40e186c723f618dc03081470e161acc1a182ef1756258408281d305620216855808483a701e4185929b06262e143a28bfd0386051c1a1820f04cd041601387a30f4a174c87982c7053e498a030c079046e051c03085f3020a0dc418a410580f208dc37a80610be6051c3a28e650bd2177448986c70aae0dd401d910b020a00740b893c907b2403c1244061804e0e3c0e9847100f208dc0e9831308c6009c1c786c7028e39943a283750e16303c8fd8f8721021734828903b0cca0184082801d04920874453447180f20c4c1858237004e051c3a9871306720dd42bf8bab1f0e01bc1b081151da911be1bb837e88db0ddc9d042378e8a1b1c37b852303a701e4013838f0e8a303c5a18753274101e603c92a52dd2546c11b81d300491196218823b062d118e2b4963688c3344c4e542318e723b9c118802683470ef40bb4005800a068a0d7c005035d0dee002837a877300141dc445d800a132a22cc0052c911156002880c88a30014275444f800a2ac21ccc0050731112e002884a865300141944449800a1e5a07ec00501f911160028e6e834b00140d2428f800a0a3a109c00504250ef600283bc887b00148db4439800a217a21ac0051011109e002962c884b00144a34423800a287220fc0051465107600289e0883700144a24417800a15ea20ac005113502fe00280be87f3001457443f1800a22321f1c00511050b7e00282de87af001483143d1800a528a1e4c00514a10f060028a3c877f00143874027800a009a06ec00501b90ede002948a875f001426843ad800a) (q (ReplayFast.packedGroup 6 0x1a6c307844d295a09f416b87110879067e0d7819f004a1a8ca5684a928c9024e28f85ed01250756004801d11be09e42929591288615cc13d81d52eca19ac3c941d5aa6645d4ac8857303aa1494a2188790c1e047c8bb8281033e09f2140c6eb026621da13ec079014e2efc72586a1084e1084254833517122dfc5b08699170509ee13c859d044509e6a998024844701e4ae3953311be00248ba800d023e1afcae088f90ae61c3419481d5068605dc2a0855324ce088c5e98d76844701e418a822311022ffc03c801d215a04cc5bc806503960bfc3024275aa2a4caa054c023043a02a2137c08b014d0856286918084070cdc0ba41ef8a5a05da0f3c40f014d023e04780a683af121c5de41bd974e029a0d9d437004906c621386950009059e1bb8367179a080a0acc0ef0f2208e20a0d20f02cd029e0ac8141014e53cc00e821482b3075c053815906ee256c1378aad0a4615943af41618a661c0c1fc415983ae029c89381610e1605620b0d1270282075c1378aad150a0c0a0a0c0a7033601e40a08161042a0ddc8938ae682c306f40a0c21502c209340a081b30cda029c1158af500ce0d141378a4103de15fc58f8b2705e21ae4b34416182c2079c0d982150e16029c3368b270362184c19b81752f7a154c17e910683cf425410a416182c205cc10a4161814e06cc0b041bd814e06cc0de4141836608540f3866d16060504115d1170e160ddc1ca87df0d5a0cea0a0c1e7028227d210ac1d7014e1d7c0eb895b014e06cc594801b115a05620f3d0b5014e079c0eb8214840f01e43368763008d079e05381b322ca0dc40f3835a83df2eac59141d783ae08ac10380a703360cfc1818aa90076143419a81ef154908ae10380a7045609bc0eb8a89074a0cfc55441d7840e029c5d581d684df066c0534207840e029a128c8a7003506ce0ca80a682830674053c1b3003a01e41288c01014e309c2a381b31852314438286c304de280c19f803b0cfa307cba1814104aa2e5c889877f17c909be03c8251180230a436180a7184e066454b8bab224e19f41a183c50076170a128d0b5014f01e461381b312622c440538193003a280c6148c5117561c14611867d0d7200ec60f8229180241fc8088071023e567c8e883390c1e229c125c21d049508a635c854716b20d5436190c5108e0f142159448836701e4613817700f2154c60f8061184a154433e92e31002174c611822903662a5a114c079184e01e461280611756308c12888010d72174c41b8bcf29fa08a2128c079184a018461192b72a8a55a4b7395468483049c00d41d780f2148c00681950e4a1f8c1208565027a075c0bb93f503621d8c297954d12fd090600685230aca2c8c1d28b02840f06540cd8b271556255c2918565040d08ae115964b048206545934241ac9606540eb422b8336065485a8a40842b06545944207833a28620f3c30b02c1075e3ab8bab003a2c8c8088b290a1a0cd435c811f02f506f60ce89ac836305040d88b23175605820d8c1b100762c7a0d8c50d0eae520c40085d3106e1ae42db9439045105860cd8a4082b3066c556414180f230840a08b2112a2066c553819d0a461594509414180f20654610412f8d221a4c0b040df886202fe1f6832c815b0c6421882c88123085417040858482037a029c1ad065d003e05f80ac801301e400e80530282002481989c71302137c3de8425001d00260a080530012021421a80250c06167409740858486009c1cf82b707e1002603c814100a606f404285e30bae00940048693004e0ce4199828f088e113c0a783151f560242042c141010a054c0124085804a01e4029800d02b2188c30f88f90ee624ac14793ab0109056603c81410486014c0de801d03621bdc3b986450a4601cca718158836301e412181bd003a13d404993b50caa0d840fc81b11cad06f600685ed0a3e00940a986f701265a8489586c5276a23eca2186f902b621ca0a0c09700a602740a0836b089a00344848053037a4eac04288ec837b01e4029800d06d624240a0892b0ee5058618d828107d60a620acc0790caa05b462881f900d6019c6a3837903cd0506029838d012d04ce03c865502da31440fc806b060234ca064c0c9055a439a085c397004208e204ec02128e5024e03c8794810b01e489588130ee5014e00e800d0bde0214326809306120c4c04e868b026623b45c3810b03fa08e400d8275043200e448c8052821705040858208828301e4099800d047e06d41bd801b1aee0a2c13e8afc8267191c09981410b422554097414180f2090c104802704f209ec3198339066609141578e630e1a16f41b241338d1605341218079004e0ccc09097ad00a21eec0a7412180f204ca04ec025012607f42f786a3001a02143238653013a04840db88f90dee147c0a087010969050612582750211048603c85ef013a5a8404981f103fa1a8c04283130612194c128801d2f8e23cc1dc887306720ccc0dd8aa103ae04840fd84af03790276042864d0c8e1694be781ad0d520dac17b82730651024e04285ef01260274103826f04910276042864d001a480c2f78093028224e4855809c8283480c32985ef003a25e439882f70c82317c1054093801a02143268647240617bc34595fd11c606b4354809302a604be8c184a28127024c103810b84de08e2042c085001a17bc34d91b52406) (ReplayFast.packedGroup 6 0x5dc2a8852f0a5a006c37482e50d222e541114095898204cc18d8329065a1c1428691d080030424085800704e2034c00d81770aa61544191811f004a0084a9981bf206640fc8a886f90ace025405387452b1e19b40f28001065a47d421a4001804a54cc16f8001052a0a5a000c181069e0a84153831d05c60e2400040d3883611cc0124095804a40cca9991510df2029c17b907b06e20bac2c040078212003400d810b0146001c01283271162229c1c940078216025400d80d3000e04ac01d86031fae5ef4a4e948f0c56419cac895fd05ee1b1c37e84f72bce343c10b834081a7042c08480a3001a006c1938023023610f204ac0950212003400d810b0146045c45888a701a60bac0109533037e566c4314117800e016402b87671fea0baa069c1090216028c04a800d0036229c175963d046e009408481130952112434a8369022d0256084800d00360d3c0288113064e0cfc04a835f06d622b406980cd028e00840cf8695004902560858095071a0094301803b20cd0256030834f00a20034193833f022611f41ad81090036047c05188a7073e3f5c04a832905f60cb435c8db106190e7e00d800d064e042405188a7067e00941c9d59b08790dae254835f014603c40048695074e0daa1afc0ef04721a5434991da864f042402b8ff50026001c198801a82130424193432b9a8209b4193c3ff00a10c3e121898d045909462d781e120c9055e0ab805083a309440e842f98bda175c37786dd07ca246a162c3190c220c1204dc18301350b0e0cd84c6857b1bc47fa428d87da0c5a144c19d099906c616582e707d20c5a097c12f036109460cd827f0c2e036a0e8c4c70c2e074a0b0c66f05cd0386161830f07da0caa002c40f000a029a06dca43032a0c6205ac4b1014d01ae039899c80a30144035814b046d01ae05a805101b601ac0708195137101ae05a8195003a036c0e8805100d60e840b0883f0fe207ee0cb8bce83c70094a4f823883a30fe405a4167803a018203dc07b014d058605a805101b626d419a86b92b42559c2bf89ae816b00ec22581fb083e058423e84a1090202d41cf416180a2107426c816109aa4044211416189aa108c0fd811f003a01840b08129099237b41d04161872607ea028c2510582014400d8161072a046c08f83770ff6094484a81e305f20a2416080db2b161b3419a8167080e0e820b3c3950236105c1bb85590aa204ac28d835f03a2059a0b0c25101b60fe40cd87e303c6058401d8a2482c32eac1d0850d0a8e058419a82f10cc6065c15e416185122eac1d0850d02720b0419a82f10cc605847f98459014e27c48b589cd1b3a070c14682c50dce0c9a1fcc75701b5094606d90b50846066c3f181e3212a280206dc4dd008a21d427089ef09be28d41fc803b14461a6451491cf09d2036c12844e1acba011226fc4df03c60fe484a940689bf066c1fc44dda80e0fe226dc3d9014d13660c781e289af59f405342038c26080a26ac2c100a11286250841f093a109a269c69d0fd603ba03cc0790b85045603c8114844f01e411341e980f207a21b2c07906c9055e03c8156839f01e40e741bb80f206ea268c0791209133603c9812884301e421044cb80f21ee21bfc07906fd132603c87c8898f01e43f741fb80f207ea1c9c0790725014603c8050898701e42e644c180f22efa25dc079303912e603c9586896b01e45d144a380f25482250c0791655127e03c8aea891b01e453d448980f2356a243c0790e810df603c837c822301e408841f980f207e2241c0790ca9095603c8254877701e41dd447f80f25ea223bc0790c3102e603c80b888e301e4bce446f80f22fa2236c07918d905b603c816c88cb01e43ce438780f20e1a230c079189d117603c930e88a701e4992444f80f2250a225c07910c90c5603c8314888f01e4605443b80f230ca21ac07916d510be03c8c2a885701e4589442980f2300a213c079185d108e03c89f2883f01e4502441d80f226aa1fcc07914190fc603c8c34879301e461d43bd80f22a6a1dcc07916d90e9603c8b14873f01e4503439780f231021c0c07915390dee03c8c0686f301e461c436780f2310a1b0c079187d0d3603c8c30868b01e45b8432d80f22dba194c07916e50c6e03c8b74863301e454c430580f22a82180c079150d0bfe03c8aa285f701e452942f780f21d8a170c079188d0b5e03c8bee859b01e45f342c980f22d72157c07917d50ab603c8bec853301e45ef429180f229e2147c07916310a0e03c8b00850301e458b427d80f22bca13dc079163509e603c8b1c83ab01e451f41cd80f20e020e5c079187906be03c8bf0834b01e4622413383b63fc47254093af8e0092035c0790895019608f806523ea0e8456188ad167901965118ab5115a2cba02ec027084d011603c8604805301e4004801d023e07540499177033e00a402e80450a4a0694302405d80f22de403289e7039601ac1a6865512960172022c0792d8a029c0228133004e07e430287131a8d04ce21385b31aae113415b94ad1a15011603c80b90e96355c35c8c31033a288a014c19f03aa024c8bb8009003a175c02293c908920734014406b80f2029c03281cb00d201ac29d402980f2003401288ed12560c5409982fb00520e720cfc1d5012645dc0cf93c905c9067e03c841d03aa024c1e491770012007408f86f9033e))) (q (ReplayFast.packedGroup 6 0x1843a286cb028a0cfc0718051033205b4291897b20d647ac05e40e38126034c19f846d004e0e3c03087452e8600ec25d80e10171024e06c80610e8a063c0b685231756024c4bd906b02ee1b2c09e8a730a5a02f2049c18f02da064c0288bab07ce0184120803b03f25a5405c846d02fa009c1c780d90e8a089c0e680931f8612a425d80e1832e2992069d77101a5037624487510eae261206dc19900a1036603087450011034e25a827a817f114c14040b1831e0ef2049c35108c206ba03cc01b00720cc203ac873014d01ce7ac83ed1e8d01c67a083ed1e990176473872280ab0bdc02340298822029a009c2c301b5001602a800502ea0aec014805d014e004c013822d00e254140588697017e0c7a038c00502ea00ec238801b000a009c116802500aa1eb40388523138e18d41e3892903fe4c12038c00502ea00ec0cd979e80bb0154089800502ea015425684b1008e01740c1847080bb00140ba80ef02121fac03885f3000a00940ba80ef02121fac4d280708053024c002c005087208e2002c07300520174002859f144101760148fd70052011c02e82fd06b20bdc385844280bb5ef4014c07300aa00a403a84b100ba029c0138243205204ba03ac10d0fd61a82014c07300aa1a54002803b005101ce02a81130c061a4c4e7405d88821a4c34a84ab00ba029a038c161060d01be15d828d05cd00b60098695004a00b402ac051057603fc15f402d8cda03cc25784b12052029c07082bb05ce00b418b40138226004a014c10d09a6167c11e4013875a0142000c05b0036000401c802900e20e44039801305ee155c363936d00760cc4037811907fa1bf2009c07100b6006c00080390026271c19880250236093a009c01300521d6c000801b00e201cc02a810b00b600e4006833f22ee04b42f684b10232046c03a802508a22424344844d28da0d2c10b807901a6036431f8a4e81b3066c52c40d38336298203cc31b059218fc1dc4075aa6640cc80f86fc802700a43ad8001003601c4039839100aa042c02d803902ee0cc429685510026046408d917716f610f42f68d7f021e09c4ac780d3120e256410f953320661a7437e9765301d01c602a80290216006c0008039001a01c409180e7004601d40d989c7043901d600080550076022c014805b00360bdc363806f10c20e342319067004901bea99806b804a16740f140558052042c02d801b000200e40288055024605540ae810100d601bc17b855702ee00ec29797df07fa03ecb3e86fd01ba03e41e7953305523962037c0290eb601ac000801b00b601540ae8155021600e400681770a5a14bc5ca80fb0a165f7c1fe821d04420f645e1878502a61a72035c001003600e4085805b00520154091810102aa061436b86cb0d8a0a4c22a89c7042e051a02ac01b067e571a014c10b0052016c00d800100720034b8480250c0657f447c805500de12341c8806a80df5c2401295fd001a180c47c803902aa57ec9a095eb19924a2202ac05b0002006cb8480252bfa0034085860311f200e402a808b00e205dc091815502ba4d0407385b50555015619f805b0002006cb8480252bfa042c3018029061e067c01d862a8053099c1eb80550ab23db403087450036000401c810b05160404464812301a600a202ac0610e8a006c000803900aa05dc2a8810b0202048c090802880ab006c000874500b65c24085807500c2043c258806f0e8a016c00d8001001a00942248603089a01540948b8a80ab0184345874500722dec293805512b224bc241407580de0184013805b0036000401c800d00a2042c11b838f051204a40aa815d0986127c35c871502ee085c10e857f0a5a14bcb868a5b00f201d401289070d26401a03ad53320823d7a037c06f004e0ce419984c280df05dc2a8803b00c2009c3a2801b023e043c254847d0962029c19c81bb06660d34532837880b70004222801b00720034085831507221b2c03983af216a01bc03a805b01ce028c08c811b2cfa4d641b48271054901be0f7899c80b711141c8801b021e0fec204833f00de2abc0bb4001801a006c084805b0ab205dc01d852f0002042c05180d9062a048c093815f224e229c49689330646576c06983950d8a1b2436f821f0cba04c4071856500a1038e07980e300c212dc1e78d4e81c7113410840d9a16a016e000805b0aaa042400d80e30216028c138832302ee055c2978551062a45d416d82d9105211a428581130952530437a86f30dda01841bf80d91fae2e92071c05b0212003400d810b0146045c06b80e3114e08da08bc1090216028c02d85550036047c0ab8315072205dc21e82d305a21b2cb3e85512b3645d4012882908d2183c08984a92982142c03087fb0de623bc0238421066a025202dc0010212006c08b8123024e042c073805b02ae09c400d8177087a14b416a817082af042400d8123024e042c073805b02ee14b40b88843028f119421e41338d2a0bda08bc2370226042400d81770aa2154c085917524d603c410b89c7004a5ef434a8008812b09fc0e940078522063c13e4001800e0424085827102ee0c8c2a8855301a6000411f8095291e5644af340958212042c003827101a6000411f860f003605dc2a8852f0a5a0c8c051811f001a579c1d489090d6656442b9958f022e1304099809506ba1a543728113172a055a08bc44d1212) (q (ReplayFast.packedGroup 6 0x104c05341478816029a099c40d014d04c625280a6825f100405341298806029a090c4a7014d045e1fd80a6822b17b4053408d811a029a043c087014d04362f080a68217177405341058bd2029a080c409014d03ee1ee80a681f30f6c05340e38a3e029a070c74d13d1037e0ca80d9851e060c06c40dd866e001206dc0db01ba06541b340dd81b60bdc0ca81a5031e06540228303011641fc0238bab124a073c0e5857f0a1a08a4213408b808a064c028808b175600ec05381cb10ae109a06dc2f701b30a3c5a08335008d03561e882b106e2343a069c79903be07b42c940cd8be6029a044c08900a1031e24294888183043402840bd81de039c08440b99d2e0adc7ea40ad83920b2a038c40f014e02b405c80711a4102e61f483ef1a3d02b620780ad014d015618b80551b1102b67a68d2307d63d0a054c2630009024e22984d080cb0c5c6c4823b1e89017610d823880ab08d472b402d808a00b2013c055003a009a02ac22b004f45b4013402d848625f4116402780ba006c016803f00025e2c053974300aa05dc2a88541008a0a2c05d8027048e075c1bc402d80ba0004bc580a700365d0c02a811f02ee15442a080450076009430790b501561434032802d0d72474412a87050875019612383790b120d3202ec05502ee1544022801b00760bdc03280d50cce017400081e3004a02f42ca9443011a041c6248a7f022a3f3202ec06501aa199c06382f700aa006c08f81770aa215042978045007615640d3803f0e4222b406688cf2b36017496b87690126237cad48edd0db61bb43c8857317a60a1c12b80ab081e02b41b34093834e006c01f80cd00ca01743b480c725ae00ec02282f7012605dc2a888ad2b360354333826711ce1de485a81a3026206dc18a405d8036069c0bb8551115a566c13382b10076006c02282f700ca031c68181a7012605dc2a888ad2b361c8406a866700aa099c9808001043e42d402e895d03b202a41058257020e07a2054c2010be6386202ec2f700ba1be2049d7bd02c60542032c1770aa2006c060826706c64b2417b801b008a0f5c681803b012602a401c810880ab0f5c01d805528960354ba187df0a0e11ec17b80651fa202e2060c03f051502e6022803b000204241ae81fd03c50196139865902b101568b68045007601540008113011a019417b8c491ea90196006801b00aa044c01c810f01720094063800111d6046c4678d03011a05dc2a8852f008a00ec2ac80f300ca0d745d29591086e1bb42b9828680cb00340538ffb007205f417c8065066a06c205cc01b001a044c000808d014e05dc2a8803b02fa03cc05c4093af7a1d1a02ac01b0126029c2588001011a02f401f804505ee0d7400692d7115a05dc2a8959b00aa199c0d18fd704ae066c16e40bd8002340c01d802503c6527495790b503b1024e00d803b07ce12cc00681770aa205f407980930173009c032c19b00c902ce199800480cb01140324093816600040bb8551003600ec1f396c5008a340c0128449026642d404940b382ee154400d8039020e0a2a049ce61041204bc0ec82b70ae656447b240278002024c1338363115a05dc2a8926b0a8214bc8b690b51a0600ec08f803f2b36233c14580cd072a068ca2583432bbe02cc19a80268167011405580ad02260234053802d0776095421d842f0e0a09d2056c04508fa00b425882f72cee3d8c1be846f034902ae3a5839706f60fc45cb82ae805b029c28691af20a9009e05d8721004e02ac089805508fa12c4053802d0e961ae428690550fda05ec3f4852b2312315a016c0a700aa05d446780270ab206a405682f9005a037c5da81f1063a0c44372829b064102ae390808d2c46041c0d880a68127099c1b188ad02ee1544935916d0672001401c80790516046c0d18473044a18940124069833a02ca033c523116a52a42ad4061808a3744239823f01563c4c14e804680b71484053404582ce009e06c80610e8a037403480a70bda009c6b38793096217f45fc81c7011a016a013c06700a2018403480a70bda147c06c8477004e1d140228555094a3ffc9de8093044e00ec05c8495033205b44af8483064a40cc17981c31c763b0c15a815b1bdd024e01e851f0d96482c83586f722a62672022c05100c201a405385ed0e8a12ec022822720d6024a022c04508da2eac06d816c808b0144022819902da036423b819301a615642a182c10182018403480a70a3e037401387450272449c4af8d9d0686120c01d82f3038602e420c80bd05c21c54389810504ca083c1cc80e129b60f5428589091dbe1b6c76240e18fc25a34879829f058d02f613487a71221011602880d908ee064c06982c100c201a405380270e8a0ce4022813912be3674241841b0f0d024e0cc816c80d301a424780f880d3009c0308745071e024c06980692e8600ec19f84bb017203842364069817a024c0698027071e144c06e80610e8a01440cc816d175613a423680bb01c647c424180690036049c09189330976116c07cc03b0171038e06c84e90a46089c030874511be038c8f591fd06261a9c47c8a951a1e0594ac885e7014608c2071c6b3224e0d0c27480bb08da04e4028855907ce036423b848300d2070c179810504ca083c1cc80e30db64584b1991e281c711b429183e70a1600ec1ea80b903f20fcc85d8e72817b024c069855901b2) (ReplayFast.packedGroup 6 0x47c061410f80020c24013801d04ce006c028810f00fe056c1c3414d8076007c00883350002077c1ae814d03020cfc0e181b0829b04bc0f48175062e10c415f40b180a2022404a40118022009c03e80948023004404580270129004600d8001001a009c00883c3012900b61178da4803f00b40a68239003600040588027003e085c0bb855122ea077c00e81cd087a046c687812d0ae601fc0ec81c6829b00b40a680ef0162009c00f80210036085c198811b087a00740e6414d8076008405897c500cb099c00d82b102360cc2016c02d000a02c4013833903a500b6032801780760114016801680cb00ec0588027029a02d40f4802500264cc4032817707661544049414d807602c4013800100fe02340e9833903a205d40d5814d00aa03ce01d8c7a816302c403ec03b008a2eac000801b0112049c1098051005a02d40f4815100f902c600680010036022c00883c2811700040448051025e02d400d8123024e011405e81e9039203ca00fc01b01161b2c00081df061208b490e8039003d022e04580b1004e001a12bc339000902c601d8027016210ac04584a281630074058401f803602240fe81f3003e0cc2058c2570162006a12bc0b50303060400040b1823e022c0588555004e099c1eb8f6d008a030e8fa80928117022c00040b1808a009c06183a50162063c1de8bab202222cc1f840b182f602c2061c045004e030c12b848702f60bfa12bc4810a8a106431f845f261646e4a46835704f504460468000818701141178da523ee030c08842558076131a0a7c0d11161034e07180d2815b00ec056814f2f8a096a129c7350351093e0c9819903a9091e071814684873d9413587171ec109062ab81a88153033407d802880fb02a403e41c3838601f20a2c66d028908fe33685f482bf19b40af423d8cda32da089c66d022501ae336806a83c719b40f141598cda056211dc2ef00f90026004807c8133026403e42378cda1e420a0c66d028108d63da807c846319b48ef422d918201f2115c90900f908a633697bc844f19b41fa42258cda11c2111c66d08dd08863368382843719b4a1e42198cda40ba10ac66d1fad08463369066841f19b4a4e420b8cda1eaa102c66d087d07ee336948e83f319b433341ef8c4201f20f4c69500f90796328807c83bf17bc03e41d78cda19920e7c66d0cc1072e226807c83931a4c03e41ab8d2201f20d4c66d05ed04de37882bd218e04da02bca4d104a015c07541a3819209da09dc219004503d633a9666815302a4032822d07da1a5c12940f39e9634ac1f68f5a80ab053c02a83e90691029607180a480bb0f840688474807b4d1c0794015834625dc0d1833f0086017407a8043047206ac097813b007a4c6c1e98133002a1494099804503520bdc2ab87330f1103d60218239025e09c407a41a3808604bc0e481a2833f16e40cf41c9807a08e413680f581ea03020d1c12f034604ee2cf8599026504761b28259023904c611c832b038d04be0d981bf025e04c4220859f0086078a097c1bf025204ec0e4844102261a540978043039608e405180eb00b2071a0e5c0451ba1072610b8043047104ee0df81210252010c01381c9027608e20e4c1bf025e04a402181c7841200020c3c043004a25942cf81868387010c0a9844d004906fe0d9859f08825f5c8b181528367010c012404f8146013c07541a9ab8629fc03e41a585260ac2021c5a70086068e48a8176828b1be483d82f6828704c403e4119a2d206940d191250286051408c912701ce039401d826700f200fc19d857303b206a40008ff9097208220d4c56b03c5068e0d181a5847200fc8928119224e0cc20d1c03b224a050c0a28119224e009c8b480a301ce01e4075803f0656009400086030412081425c9066821b03e4086802882770da408440db8276036a0cfc0f9014d066e12b869b00f9060e27b8507028d0606046805082f7057483f415b8236056c19841338ce61a7403e411589b60484099410b822a01f2052c10b0149059608f806302c905c628980451fe60ecc35983f70b8e08ca069c07d022a034a0b6c49502d34adc40085d303f5059e26d812108f1007600e807c816b02d403e41658a4605a20a4c65300f9037e2a3872a81b703ec28540d9811e5a22069c13109b6051a052c0f9028d022e184852301122e3203ec08b033a01f204ec0e309b6029a04dd1cf129902060539409026501f6045807d216a0202045c02700f90206492807d0102303c0d286c3034a01f402281990606449c5d5834303960d9c2a5850d0e0a444c24a803b084d020603e817d0292020203ec0df06fe01f4189834502ca249404d80db0d8e0d9c02280d92e0e47ec5d582ad26ea072c0e186b91dc6022c375809d01a501f60b2837f0a46026c06d86c701be0d9c22780450aae57ec37f8c130b2e57ac47283750e1647ec84082b100fa4c7c21380a5043a2e5400d416586fe037c1b380d9011641fa0b1c4db08e903ce079969a82c303ccbdb415f81e64e4a089c0f3096d03a607980e881d703cc07540ed81e603b2028c11300a1043e08780508243048402840b5816a0142046c08d00a105761378050820f041c028407f80fe014206bc0d700a1034606880508197032c0284027804e014208ec11d05c1055e2a1821482ab1514267401f803e16ea0a9c3e7079505461f383cc814f)))) (q (q (ReplayFast.packedGroup 6 0xa8c08382ca811700cc04582b71b9d022e08382b71ea500ce06c80330116180c07e81bd1e96395c047c317056e0aa47a486e71e31022e019808f03663d12019c08f08fa022c01981d70fd63734be18d8e8067162c1f480330116023c6c7408b87d2162c04581ef006607e46c84033820610b4019920c83f307bc2e383b108fa0fa40a6821703f2136c12341bd8b3e02b209fc59f027e043c0de421187163c6a03ac113025e136c03a400584a60012107c241000903d607a8004828b0514002415f847e001201dc03b02be0012105c005007608f2089c0050076044a06fc0df0009054601d815082a700ec0a9408180760202035c005007601aa055c03b0155004e01d801283c7001401d81e2840f00ec162800482b300ec0ac8004840b081c0024203891600120fdc005007608da0a0c141000907e6118800483df00ec114800483d300ec113800483cb19e400241df8be200120ebca4b00090386070800483a31f1400241cfae1e00120e5cf85000905fe0bf800483930df400241c3807611fc00241b7af3200120d8c005007608920d6c223000906ae002803b044106a66298004833f001401d821a830f21740024185800a00ec10c4183ae1600120b9c03b288505c601d872082db00ec108800482cb58fc00241619f3200120add4fd00090536002803b041d05263b68004828f00ec8bc4143800a00ec105413f840a001209dc03b03f6001209cd309000904a68bf8004821f001401d935281fb085400240fba236001207cc03b238103ce5a8800481cf00ec41640dd83f2001206cc67f0009034e31d8004818f184c00240b38c220012056c03b20ae0012054c03b0875029e01d842e814b00ec3a5409b807610aa04cc03b0851025e2488004811f19ec002408b8cee0012043c4930009020e24b800480ff1274002407983ae001203bc1cf000901862e4800480af126400240538eaa001201ec03b0699008e01d8318803b06a400240198d0a001200ac03b0599004601d8b2e801300ec00282290405001600881990002005400c85290012077c00e8005007a083410483090046014c07180a7033e0762029c03b038615440c3402383be006400a85290012008a01ec019002a14a400481df0086008e04b81e6803b006400680150a52001403f401980120054011800d00fe0054008801d003208e402b84e9062601dc04186b10246039a00cc01d0012008c00681df002a156402181fd003200f4274852300ee1ac41e180a302720e44437801701de216c115850a807b025c00ec009004600340ef801d0e4a038c030803d008606dc0fe8147014a141437e805301de2f0c11a4053807607bcbe28052807b0054004806103be004411c8025009e00f40c18184807b00ec01e40618076034c0218025007b0cfc91e40238076004405684950936023c045401782722ecc04d4009802e002400a800d004604e4041801b1766048c43640238012025c0a14019801a004425f8f810aa2146c47990a3007a1af436b823a802f00240a18015002214a402b4009802a002400b8139000a005400b8139027e01e200bc03b002a00440b080d90012038c2ac8005010e04a408b80190046005c08c81250131005e36280451eea005c4b786d72b221d1a00bcf750d96005c0f486df074e10941c082f1151d008e03c80048033142c2e584c5025a475a004c03b0022058407181df025e006406c800909f2131425f91d72d8e00a200cc12f01c6077c00a8507027e04e403c8028801300ec00c800d03be00440b080a7004600240f480fd027603ba011c03b003200340ef801102c2029c07180150ab2008c03080a301de07bc0e5822b03d2142cb5080f900a5018600a85590496003407181df008a00440f7822b03d2018428596a108663742011c03b001a00440b08045004603ac07e808703d2374200cc03b002a00440b0800d03be029c03f8019002203ac0c24061801a038c0ef8011004a08e40e5822b03d2142cb50800901f2045c0d68060814f038c03d80fb015204bc0534099833a00ec1a1801d002a004418c83050702125428683c506de1b0c18040058166001419c8304812f004402bc19d0076011418c830510ae0cfc1c0401d812e015c00e82fe812f015c04b801d05c1025e01d80451756015c00e8397002205b421d407f813206dc04b401580fe015c00a407d85660bb200ac011032609ec5d582810076043c40187d30ffe43743ee80110856125400a827d008a007413c80c72f420e94141807d23ea05940b8407d8a46050c03e4015807603cc215801504f6007413c810f01ba2002087c03b002210ac24a8045256e042e5d58280802b00ec022801101e610ac24a80151f020a0495b87ff21ba093413c80b506860db41418b9904f502d610b834702ed005601d8011085612542a28045016a00541d2863703ca106422f930b04f21c9c396870306860eaa079c1930021037641b80450e0a185c19c9570818700ec2a38545069902d60a480148117067418c407f8022015c0c981d480fb04f426d85550216034c04e86cb0616440c2e5840480af0674008405582e60ddc38583c100ad007e92b82b080230114000801100fa148c18990c70115004601d800103be0044013801f016a037419b801703a201fc046817503d203cc21c8054816b0cfc01d80270026053408780b50036) (q (ReplayFast.packedGroup 6 0xf60208045000e151401e82d7088e1b0c1a980e1175614341b0403d800e15140598705007a0a640248847109a20dc87a8719256e1acc9da82ae80931b0c5ac872925e209f201ec03d000d01060038011060a0a4401ec0d303a2077c41184e321ba0592017c0070e4a011400e80871ea900a601496a100be46d2011c00701061c9408981ad01ba3f72010c119003500460088199004d0046022801102960254003818f030e0e92008c7250022001c13d801d010e14549728801033200cc00984150055004e00380e30242045409f8128802300440cc8121030100460c680070e4a007401b80070296025404b8725003a00cc0008109001657f405681e30c0600840244007800e00f40ce8027000e06540084007800e014c00480130016005400e835c802b1b1c2ab801b0a46003413381770a5e2e5410e80d50af20562009c013033a001a009c0270025001e00d8007005e008a003c007023e00545d58127008a02944f6847d00ae038c0ae8d61010100be00a80270296004a00ac015003a064c04d9095005d00d637e86f90d8e007200ac00700fe011400a86b30d72012c37c80a5025623cc07c81470739005600a850d0a2a02945d58022802b01fc02293110ffe200486e883702b600d404c81930136303c054870503522e640c180150686029c10b80e50f5e0e6a01ac1990046592c039402f8332008a005c00b0dbe00bc379805f11e6010c2a881aa805f002c379800b000e002401780350de2083c1c8803b022601b426d850b003600e462640358082002c0038009005e1bcc00d8027066a083c3a2839124d645d400e8001061249c4285806f0212093401a406f823e11f408b81fd004a024c009860f08ad00d606280f0805f001c017802700be01040c0803502de024a01ac097002500be0ce8007867e002c3a2801d000e066403b802f00c60e02017c05f00161d1400e86f1000e066403b80b3006a01fc0378801262601f4017807880df002c189805f0e8a00743788007033201dc059803500fe030c3eb8063065a072c03e8079076201bc0aa83f080fb11140364079888a079a03bc023212a01ce0c9809a800f009c00586f10e8a017c0038073013601f4052818f0046057412b8077025e01e203ed3b5031e117203cc0270136063c0cb802313da0574101809d014d01de013809b11e602940c78197004627b40ae847d03cd01ce0138073067e0a040c78041070100be0b8802f02e6006a017c175005e0ce4097407380161d14031c6b90166021c95b89ed1002047c4a7400780161d140bb8551000e029402b8168800f006c003804186260002003c00b041e007437986df02ee14bc2a880b30082082c003811f012e009c8ba8001061249c4062810900c607f411c80930006299a003c1750672001c0108024800f0934626850b018a119c1f083df29ca07640848027088a09840034041801605dc2a88041012e02cc01386f100be01cc03b8fd91f9236b47e986b907da0704222809280ef01dc82081fd00a101de02f807580ea000c11c407581720ba2039c03900a10106020815080df05c4017859f02a604fa017c1751fb20adc74c400f83de031c017400b808a003c005803583de00be19c81748017002c02f826b1eca0adc730400b80163d6c02f80430486168407e810f0372599c7b28d951ec634ac07f8ef71b2a00bca8894ad03e23afa007c05f0c1e090a005c18b001602cc307805f0492006c1338ba505aa0c8c08c873d001e09dc35c80a5276a004a007c0b3018e1c5c19a8fc7042e070c00a83570151002e02f800f1fc209dc0a6813b02da165430185ff0015003e02f8035029a04ec0b685950c0617fc023800b801a0cbc12282cf1a1e0a4c007800b03fe40fa01ac175056e0ae475181dd1c6100be6ca8ef71c123d2c05080351a4e00ba02fc0450dce017c664859d02765644af585510309017e012801b1dba169437386eb0dda039ca99807100be03ba036c03b00e9017e0cd805f08d6042202fc6090416043403b80b700f101362ce80ac809703240d1807d050901260d380cb00360f0c0324037804a010c2d54033804e000400d808d0112047c0bb8551006602fc1d982548067055c049402b867e0a02001c1ef01fa00cc2e380031cb204bc72b802b1a0a0fb40908109006303f4048402b83de000c07e80331cb204bc72b8c8b02220004044802704ce0f5c7b680130766024a001c1ef000600cc6c5802b19da041c6ac812f1b1200dc15f8001006207dc6b8804d04a209746c38323053a3602018c2bf0552360a015c1ef000600cc6c5812f1b120fb40f68121270e012c0248d7100de3562001c6030b8e022c00181bd00e1000e045858d01fa07bc2e3812f00be000c2c685c70056033c72592fb056a0a7415b8cfd1a2e34a408d97d88007171c0f780fd011604bc0188003013e040c0d080d90f1e372468f877500da0004104814100e6023c07a410381fa171c0ed81ed00c2392c67a812104da4dcc85a836881b3027c00185c703de03f42c6808b025e017c06c83ed00d60adc69440d983de03f4090938719ea0246000820900df009c1b4405f876e0aec037831700be033a045c0fd00d6163407e81ef0066171c045809f019e076c03081e103d605741f1831501c6024415b829d1d7a0b44788409185ea0bf41658091022e05e2045c0330116) (ReplayFast.packedGroup 5 0x15440198173072e47d40718029019a0002008c00f0996001c00a860f008a003c013811906e606bc0a480110791005600780150046006c00c802b0023005c0084019803600641bb81188033006400a402b801e132a00cc007008a064c00c4023800e005402280870226064c0cc802d1fb60074003817f1b5a093407b805501da375200cc06900c600ba00ac007002a011404392b71002174c286801b023e16dc00780190d720b8200cc007002a011401380190046018c0e940238d8e05dc297852d0036038c0ae812301b6049c05e4015800e009c00781770aa20e5c1b080930166002c0ba81bb0029006600c80070a8a011407984151001006600c80450076009c011833f0056063c1c083610112002c19680df002900ae013802a8077001c2a2804501e620040438193007606640168fdb082a0074017802186ee0082017c10b049d00660038545008a03cc402882710021f5c0438019032600ec0cc802d039e353407f8ce4805b001c00780b30386081c84a82e08033001c2a2804501e620042e980270046105c00c802d000e009c0bb83d7003603042a8805d023e032c453925d012500b600c80c1000e151402280f31002174c05d802d02ee006c2a8811f24ba0fc200cc0270032008e0038545008a03cc400800f082a0e5c2438bab05fd006600386c7082e082c2aa80270a8a011407988010ba600640bb801b01de00942978551023e00fc10e925d00ce024a00cc1b1000e151402280f3100a209c0df8007008a021c69287b70031004e00394271e9d00460cc82fe801f008c007965d002200bc009827a805f003c00880232cba01a2009c00f0e4a008c00e802f000e1c940228011001e021c5d58361256e1ffc28684bd0046597422386c3026a1fd41ea811d02c20de406b8007008a021c95b88010a1a1524888863702ce11ec29896128023001c011800f0e4a00740178bab0e0a1534b2e801105020dec0c381930d860d541f881390025004600387050d720792007c007004600440228305040e00f42a681d5001e4314180403d80462f6c01e400f86da003c05a402f827a0db418581f512f641ac1df86d50311004e0ae80128047001c3928023012e00bc0138045003a00cc020907f039a0124189800b06520b5c13d81b7088d01265d5852323c605ac37d88ff2b8210f2020c007008a0044182829103aa0e8c86f80fa805f001c01180970e4a011400e803b1ea9008e0038725005e03740e48023004e011400e803d175605ec05581cd1f8a018c08e403d800e004418281870779008e3928045003a008a017c725003a00bc23e8121008200f409e906b12f61b2c08295eb09ad))) (q (ReplayFast.packedGroup 4 0x3d0477783b50766028456a80af03e61ddc3cd8eb4805b000c087402b800e005c04b807480071684001402983de07a47a74023801a466c092812b1f1e032c0a74017800e003c0228097002d008606580d10036229c04a401f87ae058a00bc2cb1eaa1bc41084003800e025c01282390c06000c0b68f4c802b001c04b80611e99004e004801302fa02c400040138322003a005c0131b15002600380170012021c165400980220004003800f0166005c0ba801f015a180c0a6800b002a042411c80470dde15f400481b5019a082c065813700c9005608082390402057a005c015000e02cc00b8175003e02b400580e3006a0cfc46f4015801e001c00d811f0166005c0ba801f015a11f4029801508ae0cfc04988df0016051200fc00f000e11f4059801702ea014c00a859d0b2a002c0a2803501c6146c12f809280330e140074017866a003a00ac00f066a00841024011833a003e00a81ef001e1c2c363801b0022005c1b8833d07a2050c1e0811b01fa16542cf823311e645d409680390002230c1064017802a003c00d813b029a07bc12684170e16005c0fd816d01aa343c10e839500020f0cb10800b03a5005e00a813b003607bc007870b043e0352008c70b03de01340cf821f06e2007a007c01b000e0054008811f008a021c0078177003a) (q (ReplayFast.packedGroup 3 0x48c0d24005802a011408982cb1eaa0064002801d06ee3cda006c00102120044046400b801a000c00a80a3003e03f4021801b0002002c01383c30011002e089800a803f0094051800d0006180c0b6801b0002007c046807b009e00e404280e8803f028c0e3813100620164075400980120252003c415000d005e2a28006802b021c003400f832a003a009c0091679000e00180110241001600480688007004400480270026232c010801f00a2001c0098027008a000c01b8025002e04cc00a800f00122b6400281fd06b5000e00b8013004e000c016802302a601c4014806b005500a60038015012e00a407e8f511b16) (ReplayFast.packedGroup 1 0x11004e003c00b8045000203cc40080091756001c0094001800600140138009001a002c001800501de000409d8181020e099c00d805b038a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38246 : (runProg 6 (evenMask 217) (s38246,get4 s38246 0) p38246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h48 h70 h78 h88 h90 h93 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38246 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,Z4848,Z1031,Z1031⟩,⟨Z1875,Z5663,Z1875,Z1875⟩,⟨(R u113 Z2713 113),(R (R Z7233 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z180,Z4062,Z180,Z180⟩,⟨(R Z1196 u88 88),Z4975,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u48 Z2051 48),Z6174,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨(R Z2864 u24 24),Z7452,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z366,Z4382,Z366,Z366⟩,⟨(R u26 Z1427 26),Z5248,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2236 107),Z6760,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3104 124),Z7629,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u16 Z732 16),Z4718,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1623,Z5396,Z1623,Z1623⟩,⟨(R u113 Z2519 113),(R (R (R Z6971 u24 24) u70 70) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3432,Z7719,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),Z4879,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1930 109),Z5754,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2764,Z7259,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z200 1),(R Z4114 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1314 26),(R Z5019 u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2078,Z6346,Z2078,Z2078⟩,⟨(R Z2891 u88 88),Z7484,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u26 Z475 26),Z4488,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u93 Z1501 93),Z5278,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u107 Z2277 107),(R (R Z6823 u24 24) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3183,(R (R Z7649 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4750,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1674 u80 80),Z5448,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2555 113),(R Z7004 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3531,Z7764,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1130,Z4928,Z1130,Z1130⟩,⟨Z1981,Z5778,Z1981,Z1981⟩,⟨Z2809,(R (R Z7411 u24 24) u88 88),Z2809,Z2809⟩⟩,⟨⟨Z310,Z4228,Z310,Z310⟩,⟨Z1360,Z5043,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6476 u24 24) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,Z7522,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z554 107),Z4568,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u78 Z1559 78),(R Z5308 u126 126),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2329,Z6854,Z2329,Z2329⟩,⟨Z3262,(R (R Z7667 u24 24) u88 88),Z3262,Z3262⟩⟩,⟨⟨(R Z934 u90 90),Z4790,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1770,Z5481,Z1770,Z1770⟩,⟨(R u113 Z2616 113),Z7091,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3618,Z7796,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,⟨Z1167,Z4951,Z1167,Z1167⟩,⟨(R Z2022 u47 47),Z5834,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2834,(R (R Z7433 u24 24) u88 88),Z2834,Z2834⟩⟩,⟨⟨Z344,Z4314,Z344,Z344⟩,⟨Z1403,Z5212,Z1403,Z1403⟩,⟨(R u43 Z2212 43),Z6566,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3087 124),Z7565,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z611,Z4626,Z611,Z611⟩,⟨Z1603,(R Z5338 u126 126),Z1603,Z1603⟩,⟨(R u49 Z2490 49),(R Z6932 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u124 Z3308 124),(R (R Z7684 u24 24) u88 88),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z993,Z4812,Z993,Z993⟩,⟨(R u107 Z1828 107),Z5524,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,Z7195,Z2664,Z2664⟩,⟨Z3683,Z7851,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1038 u88 88),Z4862,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1882,Z5668,Z1882,Z1882⟩,⟨(R u113 Z2720 113),(R (R Z7237 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z184,Z4074,Z184,Z184⟩,⟨Z1254,Z4993,Z1254,Z1254⟩,⟨Z2055,(R (R Z6302 u24 24) u88 88),Z2055,Z2055⟩,⟨Z2868,Z7458,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4398,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u124 Z1448 124),Z5252,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2240 107),Z6791,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3145 109),(R (R Z7637 u24 24) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4734,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u16 Z1635 16),(R Z5417 u126 126),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2524 49),(R (R (R Z6975 u24 24) u70 70) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,Z7731,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1100,(R Z4887 u126 126),Z1100,Z1100⟩,⟨Z1943,Z5760,Z1943,Z1943⟩,⟨Z2779,Z7271,Z2779,Z2779⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z4190,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨(R u26 Z1318 26),Z5023,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2085,(R (R Z6404 u24 24) u88 88),Z2085,Z2085⟩,⟨(R u113 Z2924 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z498 78),(R Z4506 u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u93 (R Z1515 u77 77) 93),Z5284,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u45 Z2307 45),(R (R Z6827 u24 24) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3234 u47 47),(R (R Z7653 u24 24) u88 88),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4772,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5465,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2574,(R Z7012 u70 70),Z2574,Z2574⟩,⟨Z3568,Z7776,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z4935 u126 126),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R Z1991 u70 70),Z5789,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2818,Z7417,Z2818,Z2818⟩⟩,⟨⟨Z329,Z4240,Z329,Z329⟩,⟨Z1382,Z5053,Z1382,Z1382⟩,⟨Z2175,(R (R Z6492 u24 24) u88 88),Z2175,Z2175⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7530,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z559,(R Z4584 u126 126),Z559,Z559⟩,⟨Z1579,Z5315,Z1579,Z1579⟩,⟨(R u45 Z2334 45),Z6868,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u48 Z3267 48),(R (R Z7671 u24 24) u88 88),(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩,⟨⟨Z960,Z4795,Z960,Z960⟩,⟨Z1775,Z5487,Z1775,Z1775⟩,⟨Z2647,(R (R Z7111 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3633,Z7819,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z160,Z4016,Z160,Z160⟩,⟨(R Z1173 u24 24),Z4957,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2029,(R Z5858 u126 126),Z2029,Z2029⟩,⟨Z2838,Z7438,Z2838,Z2838⟩⟩,⟨⟨Z348,Z4332,Z348,Z348⟩,⟨Z1410,Z5216,Z1410,Z1410⟩,⟨(R u43 Z2223 43),Z6710,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3092 124),(R (R Z7569 u24 24) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z615,Z4646,Z615,Z615⟩,⟨Z1607,Z5373,Z1607,Z1607⟩,⟨(R u113 Z2507 113),(R Z6938 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3319,Z7691,Z3319,Z3319⟩⟩,⟨⟨Z1003,Z4818,Z1003,Z1003⟩,⟨Z1849,Z5544,Z1849,Z1849⟩,⟨(R u124 Z2668 124),Z7201,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1045,Z4868,Z1045,Z1045⟩,⟨Z1887,Z5681,Z1887,Z1887⟩,⟨Z2748,Z7246,Z2748,Z2748⟩⟩,⟨⟨Z188,Z4088,Z188,Z188⟩,⟨(R u93 Z1299 93),Z4998,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2061,Z6310,Z2061,Z2061⟩,⟨Z2877,Z7464,Z2877,Z2877⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4416 u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u124 Z1458 124),Z5268,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u43 Z2246 43),Z6797,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3169,(R (R Z7641 u24 24) u88 88),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z785 16),Z4739,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u16 Z1644 16),Z5424,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2530 49),(R (R (R Z6979 u24 24) u70 70) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3496,Z7738,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1104,(R Z4899 u126 126),Z1104,Z1104⟩,⟨Z1962,(R Z5766 u126 126),Z1962,Z1962⟩,⟨(R Z2784 u126 126),Z7289,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z269 u14 14),Z4198,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u26 Z1322 26),Z5030,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2094,(R (R Z6456 u24 24) u88 88),Z2094,Z2094⟩,⟨Z2942,(R (R Z7504 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z519 43),Z4554,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1519,Z5291,Z1519,Z1519⟩,⟨(R u109 Z2315 109),Z6837,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3239,(R (R Z7657 u24 24) u88 88),Z3239,Z3239⟩⟩,⟨⟨(R u26 Z894 26),Z4777,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1731,(R Z5471 u126 126),Z1731,Z1731⟩,⟨(R u49 Z2588 49),(R Z7033 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3574,Z7781,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3974,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z4940,Z1148,Z1148⟩,⟨(R Z1995 u70 70),(R Z5816 u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2822,(R (R Z7424 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z333,Z4252,Z333,Z333⟩,⟨Z1388,Z5196,Z1388,Z1388⟩,⟨Z2195,Z6520,Z2195,Z2195⟩,⟨(R u107 Z3042 107),Z7538,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z582 16),Z4594,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1589,Z5320,Z1589,Z1589⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6877,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u48 Z3274 48),(R (R Z7675 u24 24) u88 88),(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩,⟨⟨Z983,Z4801,Z983,Z983⟩,⟨Z1781,Z5493,Z1781,Z1781⟩,⟨(R Z2652 u60 60),(R (R Z7117 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3653,Z7829,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z172,Z4028,Z172,Z172⟩,⟨Z1188,Z4962,Z1188,Z1188⟩,⟨Z2041,(R (R Z5984 u24 24) u88 88),Z2041,Z2041⟩,⟨Z2842,Z7443,Z2842,Z2842⟩⟩,⟨⟨Z352,Z4354,Z352,Z352⟩,⟨(R u26 Z1414 26),Z5223,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2227 107),(R Z6725 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3096 124),(R (R Z7573 u24 24) u88 88),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R Z4668 u126 126),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 Z1611 93),Z5378,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3351,Z7698,Z3351,Z3351⟩⟩,⟨⟨Z1017,Z4825,Z1017,Z1017⟩,⟨Z1858,Z5550,Z1858,Z1858⟩,⟨Z2673,Z7213,Z2673,Z2673⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1071,(R Z4874 u126 126),Z1071,Z1071⟩,⟨(R u45 Z1892 45),(R Z5703 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2755,Z7253,Z2755,Z2755⟩⟩,⟨⟨Z192,Z4096,Z192,Z192⟩,⟨(R u26 Z1310 26),Z5013,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u48 Z2066 48),Z6328,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z2887,Z7475,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z434 65),Z4476,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1494 93),Z5273,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2270 107),(R (R Z6819 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3179,(R (R Z7645 u24 24) u88 88),Z3179,Z3179⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z4744,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1658,Z5444,Z1658,Z1658⟩,⟨(R u113 Z2551 113),(R Z6990 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,Z7752,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z4922,Z1114,Z1114⟩,⟨Z1969,(R Z5772 u126 126),Z1969,Z1969⟩,⟨Z2795,Z7404,Z2795,Z2795⟩⟩,⟨⟨(R Z273 u14 14),Z4214,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u26 Z1326 26),Z5036,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2100 u112 112),(R (R Z6466 u24 24) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u26 Z2965 26),(R (R Z7508 u24 24) u88 88),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u107 Z545 107),Z4560,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1537 26),Z5297,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2322 109),Z6849,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3255,(R (R Z7662 u24 24) u88 88),Z3255,Z3255⟩⟩,⟨⟨(R Z930 u90 90),Z4783,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1755,Z5475,Z1755,Z1755⟩,⟨(R u113 Z2605 113),Z7075,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3613,Z7790,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3986,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1163,Z4945,Z1163,Z1163⟩,⟨(R Z2017 u47 47),Z5824,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2829,(R (R Z7428 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨Z340,Z4288,Z340,Z340⟩,⟨Z1392,(R Z5206 u126 126),Z1392,Z1392⟩,⟨Z2203,Z6532,Z2203,Z2203⟩,⟨(R u124 Z3080 124),Z7555,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z599,(R Z4616 u126 126),Z599,Z599⟩,⟨(R u93 Z1599 93),Z5326,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6889 u24 24) u70 70) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u48 Z3284 48),(R (R Z7679 u24 24) u88 88),(R u48 Z3284 48),(R u48 Z3284 48)⟩⟩,⟨⟨Z988,Z4806,Z988,Z988⟩,⟨(R u107 Z1815 107),(R Z5504 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2660,(R (R Z7190 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3675,Z7838,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z176,Z4046,Z176,Z176⟩,⟨Z1192,Z4969,Z1192,Z1192⟩,⟨Z2047,(R Z6100 u70 70),Z2047,Z2047⟩,⟨Z2851,Z7447,Z2851,Z2851⟩⟩,⟨⟨Z357,Z4366,Z357,Z357⟩,⟨Z1419,Z5229,Z1419,Z1419⟩,⟨(R u107 Z2232 107),Z6742,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3100 124),Z7601,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4690,(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1615,Z5384,Z1615,Z1615⟩,⟨(R u113 Z2515 113),(R Z6964 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3373,Z7704,Z3373,Z3373⟩⟩,⟨⟨Z1024,Z4842,Z1024,Z1024⟩,⟨Z1867,Z5573,Z1867,Z1867⟩,⟨(R u49 Z2688 49),(R (R Z7228 u24 24) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1035,Z4859,Z1035,Z1035⟩,⟨Z1876,Z5664,Z1876,Z1876⟩,⟨(R u113 Z2714 113),(R (R Z7234 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z181,Z4064,Z181,Z181⟩,⟨(R Z1197 u88 88),(R Z4977 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2052,Z6190,Z2052,Z2052⟩,⟨(R Z2865 u24 24),Z7454,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u16 Z368 16),Z4384,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1445,Z5249,Z1445,Z1445⟩,⟨(R u107 Z2237 107),Z6762,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3105,(R (R Z7633 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z767,Z4720,Z767,Z767⟩,⟨Z1625,(R Z5401 u126 126),Z1625,Z1625⟩,⟨(R u113 Z2520 113),(R (R (R Z6972 u24 24) u70 70) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3433,Z7722,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R Z4881 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1931 109),Z5755,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2772,Z7260,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z232 65),(R Z4116 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1315 26),Z5020,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2079,Z6348,Z2079,Z2079⟩,⟨(R Z2892 u88 88),Z7485,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u78 Z486 78),Z4490,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u93 Z1503 93),Z5279,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z6824 u24 24) u88 88),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3184,(R (R Z7650 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4768,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1675 u80 80) u88 88),Z5450,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z7005 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3538,Z7768,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,Z4929,Z1139,Z1139⟩,⟨Z1983,(R Z5784 u126 126),Z1983,Z1983⟩,⟨Z2815,Z7412,Z2815,Z2815⟩⟩,⟨⟨Z320,Z4230,Z320,Z320⟩,⟨Z1362,(R Z5045 u126 126),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6478 u24 24) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3018 43),Z7525,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z556 107),Z4574,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,Z5309,Z1572,Z1572⟩,⟨(R u48 (R u45 Z2330 45) 48),Z6855,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z3263,(R (R Z7668 u24 24) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z941,Z4791,Z941,Z941⟩,⟨Z1771,Z5482,Z1771,Z1771⟩,⟨(R u113 Z2617 113),Z7094,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3619,Z7797,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,⟨Z1168,Z4952,Z1168,Z1168⟩,⟨Z2025,(R Z5837 u126 126),Z2025,Z2025⟩,⟨Z2835,Z7434,Z2835,Z2835⟩⟩,⟨⟨Z345,Z4316,Z345,Z345⟩,⟨Z1407,Z5213,Z1407,Z1407⟩,⟨(R u43 Z2213 43),Z6568,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3089 124),Z7566,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4628,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1604,Z5339,Z1604,Z1604⟩,⟨(R u49 Z2491 49),(R Z6933 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3314 u112 112) u126 126),(R (R Z7686 u24 24) u88 88),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z997,Z4814,Z997,Z997⟩,⟨(R u107 Z1830 107),Z5526,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u124 Z2665 124),Z7196,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u88 88),Z4864,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1884,(R Z5670 u126 126),Z1884,Z1884⟩,⟨(R u113 Z2725 113),Z7238,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z185,Z4076,Z185,Z185⟩,⟨(R u26 Z1258 26),Z4994,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u48 Z2057 48),(R (R Z6304 u24 24) u88 88),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z2869,Z7459,Z2869,Z2869⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4406,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u124 Z1449 124),Z5254,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2241 107),Z6792,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7638 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z776 u77 77),Z4735,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u16 Z1637 16),Z5419,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2525 49),(R (R (R Z6976 u24 24) u70 70) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,Z7732,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1101,Z4890,Z1101,Z1101⟩,⟨Z1955,Z5761,Z1955,Z1955⟩,⟨(R Z2781 u126 126),Z7274,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z251,Z4192,Z251,Z251⟩,⟨(R u26 Z1319 26),(R Z5027 u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2087,Z6448,Z2087,Z2087⟩,⟨(R u113 Z2928 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4508 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 (R Z1516 u77 77) 93),Z5286,(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u45 Z2309 45),(R (R Z6828 u24 24) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3235 u47 47),(R (R Z7654 u24 24) u88 88),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4774,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5466,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,(R Z7021 u70 70),Z2575,Z2575⟩,⟨Z3569,Z7777,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4936,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R Z1992 u70 70),Z5790,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2819,Z7419,Z2819,Z2819⟩⟩,⟨⟨Z330,(R Z4246 u126 126),Z330,Z330⟩,⟨Z1383,(R Z5056 u126 126),Z1383,Z1383⟩,⟨Z2176,Z6494,Z2176,Z2176⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7532,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z565,Z4586,Z565,Z565⟩,⟨Z1580,Z5317,Z1580,Z1580⟩,⟨(R u45 Z2335 45),Z6869,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3268,(R (R Z7672 u24 24) u88 88),Z3268,Z3268⟩⟩,⟨⟨Z967,(R Z4797 u126 126),Z967,Z967⟩,⟨Z1778,Z5488,Z1778,Z1778⟩,⟨(R Z2649 u60 60),(R (R Z7112 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3635,Z7821,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z161,Z4020,Z161,Z161⟩,⟨Z1185,Z4958,Z1185,Z1185⟩,⟨Z2032,Z5859,Z2032,Z2032⟩,⟨Z2839,Z7440,Z2839,Z2839⟩⟩,⟨⟨Z349,Z4340,Z349,Z349⟩,⟨Z1411,Z5218,Z1411,Z1411⟩,⟨(R u43 Z2224 43),Z6712,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3093 124),(R (R Z7570 u24 24) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4648,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1608,Z5374,Z1608,Z1608⟩,⟨(R u113 Z2508 113),(R Z6940 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3325,Z7694,Z3325,Z3325⟩⟩,⟨⟨Z1004,Z4820,Z1004,Z1004⟩,⟨Z1850,Z5545,Z1850,Z1850⟩,⟨(R u124 Z2669 124),(R (R Z7203 u24 24) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,Z4869,Z1046,Z1046⟩,⟨Z1888,Z5683,Z1888,Z1888⟩,⟨Z2749,Z7247,Z2749,Z2749⟩⟩,⟨⟨Z189,Z4089,Z189,Z189⟩,⟨(R Z1304 u90 90),(R Z5000 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u48 Z2063 48),Z6312,(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2878,Z7467,Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4418,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u124 Z1459 124),Z5269,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u48 (R u43 Z2247 43) 48),Z6805,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨Z3171,(R (R Z7642 u24 24) u88 88),Z3171,Z3171⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4741,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨(R Z1647 u24 24),Z5425,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u49 Z2532 49),(R (R (R Z6980 u24 24) u70 70) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,Z7739,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z4900,Z1105,Z1105⟩,⟨Z1964,Z5767,Z1964,Z1964⟩,⟨(R Z2785 u126 126),Z7292,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z270,Z4200,Z270,Z270⟩,⟨(R u26 Z1323 26),Z5032,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R Z2096 u112 112),(R (R Z6458 u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2946,(R (R Z7505 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),Z4556,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1530 26),Z5292,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2316 109),Z6841,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3241,(R (R Z7658 u24 24) u88 88),Z3241,Z3241⟩⟩,⟨⟨Z906,Z4778,Z906,Z906⟩,⟨Z1742,Z5472,Z1742,Z1742⟩,⟨(R u113 Z2602 113),(R Z7036 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3575,Z7782,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3976,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1159,Z4942,Z1159,Z1159⟩,⟨Z1996,Z5817,Z1996,Z1996⟩,⟨Z2823,(R (R Z7425 u24 24) u88 88),Z2823,Z2823⟩⟩,⟨⟨Z334,Z4254,Z334,Z334⟩,⟨Z1389,Z5198,Z1389,Z1389⟩,⟨Z2198,Z6526,Z2198,Z2198⟩,⟨(R u107 Z3044 107),Z7543,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z589,Z4596,Z589,Z589⟩,⟨Z1590,Z5321,Z1590,Z1590⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6879,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u48 Z3278 48),(R (R Z7676 u24 24) u88 88),(R u48 Z3278 48),(R u48 Z3278 48)⟩⟩,⟨⟨Z984,Z4803,Z984,Z984⟩,⟨Z1782,Z5495,Z1782,Z1782⟩,⟨(R Z2653 u60 60),Z7152,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3654,Z7833,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z173,Z4036,Z173,Z173⟩,⟨Z1189,(R Z4964 u126 126),Z1189,Z1189⟩,⟨Z2043,Z5988,Z2043,Z2043⟩,⟨Z2843,Z7444,Z2843,Z2843⟩⟩,⟨⟨Z353,Z4356,Z353,Z353⟩,⟨(R u26 Z1415 26),Z5225,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2228 107),(R Z6730 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3097 124),(R (R Z7574 u24 24) u88 88),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),Z4670,(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 Z1612 93),(R Z5380 u126 126),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z6959 u24 24) u70 70) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3352,Z7699,Z3352,Z3352⟩⟩,⟨⟨Z1018,Z4839,Z1018,Z1018⟩,⟨Z1859,Z5558,Z1859,Z1859⟩,⟨(R u124 Z2674 124),(R (R Z7215 u24 24) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,Z4875,Z1072,Z1072⟩,⟨(R u109 Z1918 109),Z5704,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2758,Z7255,Z2758,Z2758⟩⟩,⟨⟨Z193,Z4098,Z193,Z193⟩,⟨(R u26 Z1311 26),Z5014,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u48 Z2067 48),Z6336,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨(R Z2888 u88 88),Z7477,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4478,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),(R Z5275 u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6820 u24 24) u88 88),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3180,(R (R Z7646 u24 24) u88 88),Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z4745,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1664,Z5445,Z1664,Z1664⟩,⟨(R u113 Z2552 113),(R Z6992 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3517,Z7753,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,Z4923,Z1115,Z1115⟩,⟨Z1970,Z5773,Z1970,Z1970⟩,⟨Z2796,Z7405,Z2796,Z2796⟩⟩,⟨⟨Z300,Z4216,Z300,Z300⟩,⟨(R u26 Z1327 26),Z5038,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2101 u112 112),(R (R Z6468 u24 24) u88 88),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u124 Z2975 124),(R (R Z7509 u24 24) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4562,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1547 93),Z5299,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2323 109),Z6850,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,(R (R Z7663 u24 24) u88 88),Z3258,Z3258⟩⟩,⟨⟨(R Z931 u90 90),Z4784,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1756,Z5477,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3614,Z7792,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3988,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1164,Z4946,Z1164,Z1164⟩,⟨(R Z2018 u47 47),(R Z5826 u126 126),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2830,(R (R Z7429 u24 24) u88 88),Z2830,Z2830⟩⟩,⟨⟨Z341,(R Z4308 u126 126),Z341,Z341⟩,⟨Z1393,Z5207,Z1393,Z1393⟩,⟨Z2204,Z6548,Z2204,Z2204⟩,⟨(R u124 Z3082 124),Z7560,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z605,Z4618,Z605,Z605⟩,⟨(R u93 Z1600 93),Z5328,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u48 (R u16 Z2451 16) 48),(R Z6892 u70 70),(R u48 (R u16 Z2451 16) 48),(R u48 (R u16 Z2451 16) 48)⟩,⟨(R u124 Z3295 124),(R (R Z7681 u24 24) u88 88),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z989,Z4807,Z989,Z989⟩,⟨(R u107 Z1818 107),Z5505,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2661,Z7191,Z2661,Z2661⟩,⟨Z3677,Z7839,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z177,Z4048,Z177,Z177⟩,⟨Z1193,Z4970,Z1193,Z1193⟩,⟨Z2048,(R (R Z6124 u24 24) u88 88),Z2048,Z2048⟩,⟨Z2852,Z7449,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z358 16),Z4368,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1421,Z5231,Z1421,Z1421⟩,⟨(R u107 Z2233 107),Z6749,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3101 124),Z7604,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4692,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1616,(R Z5388 u126 126),Z1616,Z1616⟩,⟨(R u113 Z2516 113),(R Z6965 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3375,Z7711,Z3375,Z3375⟩⟩,⟨⟨Z1025,Z4843,Z1025,Z1025⟩,⟨Z1870,Z5576,Z1870,Z1870⟩,⟨(R u49 Z2694 49),(R (R Z7229 u24 24) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1036 u88 88),Z4860,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1878,Z5665,Z1878,Z1878⟩,⟨(R u113 Z2718 113),(R (R Z7235 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z182,Z4066,Z182,Z182⟩,⟨(R Z1198 u88 88),Z4978,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2053,Z6212,Z2053,Z2053⟩,⟨(R Z2866 u24 24),Z7455,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u16 Z371 16),Z4388,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u124 Z1446 124),Z5250,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u107 Z2238 107),(R (R Z6781 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3108 45),(R (R Z7634 u24 24) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4730 u126 126),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u16 Z1628 16),(R Z5413 u126 126),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2521 113),(R (R (R Z6973 u24 24) u70 70) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,Z7728,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,⟨Z1091,Z4882,Z1091,Z1091⟩,⟨(R u109 Z1936 109),Z5757,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2773,Z7263,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z233 65),Z4118,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1316 26),Z5021,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2081,(R (R Z6356 u24 24) u88 88),Z2081,Z2081⟩,⟨Z2893,Z7487,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z492 78),Z4498,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1507 93),Z5281,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2299 45),(R (R Z6825 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,(R (R Z7651 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4769,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z5452 u126 126),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z7007 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3539,Z7772,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3881,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4931,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1986,Z5785,Z1986,Z1986⟩,⟨Z2816,Z7414,Z2816,Z2816⟩⟩,⟨⟨Z323,Z4232,Z323,Z323⟩,⟨Z1371,Z5046,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6484 u24 24) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7527,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z557 107),Z4576,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1577,(R Z5312 u126 126),Z1577,Z1577⟩,⟨(R u48 (R u45 Z2331 45) 48),Z6863,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z3264,(R (R Z7669 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z953,Z4792,Z953,Z953⟩,⟨Z1772,Z5484,Z1772,Z1772⟩,⟨Z2626,(R (R Z7108 u24 24) u88 88),Z2626,Z2626⟩,⟨Z3620,Z7816,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z158,Z4010,Z158,Z158⟩,⟨(R Z1169 u24 24),Z4954,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2026,Z5839,Z2026,Z2026⟩,⟨Z2836,Z7435,Z2836,Z2836⟩⟩,⟨⟨Z346,Z4322,Z346,Z346⟩,⟨Z1408,Z5214,Z1408,Z1408⟩,⟨(R u43 Z2214 43),Z6620,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3090 124),(R (R Z7567 u24 24) u88 88),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4636,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1605,Z5353,Z1605,Z1605⟩,⟨(R u49 Z2505 49),(R (R (R Z6934 u24 24) u70 70) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,(R (R Z7687 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z998,Z4816,Z998,Z998⟩,⟨Z1833,Z5542,Z1833,Z1833⟩,⟨Z2666,Z7197,Z2666,Z2666⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1041 u88 88),(R Z4866 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1885,Z5671,Z1885,Z1885⟩,⟨(R u113 Z2726 113),Z7239,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z186,Z4082,Z186,Z186⟩,⟨(R u93 Z1292 93),Z4995,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u48 Z2058 48),Z6306,(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨Z2872,Z7460,Z2872,Z2872⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4408,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1456,(R Z5256 u126 126),Z1456,Z1456⟩,⟨(R u48 (R u43 Z2243 43) 48),(R (R Z6794 u24 24) u88 88),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7639 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z782 16),Z4736,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1638,Z5421,Z1638,Z1638⟩,⟨(R u49 Z2526 49),(R (R (R Z6977 u24 24) u70 70) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3491,Z7734,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1102,(R Z4892 u126 126),Z1102,Z1102⟩,⟨Z1956,Z5762,Z1956,Z1956⟩,⟨(R Z2782 u126 126),Z7282,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z263,Z4194,Z263,Z263⟩,⟨(R u26 Z1320 26),Z5028,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2088,(R (R Z6452 u24 24) u88 88),Z2088,Z2088⟩,⟨(R u113 Z2934 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4510,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5288,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u109 Z2313 109),Z6829,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3236 u47 47),(R (R Z7655 u24 24) u88 88),(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4775,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5467,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7023 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3570,Z7779,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1146 u70 70),Z4937,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1993 u70 70),Z5792,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2820,Z7422,Z2820,Z2820⟩⟩,⟨⟨Z331,(R Z4248 u126 126),Z331,Z331⟩,⟨Z1385,Z5193,Z1385,Z1385⟩,⟨Z2177,Z6496,Z2177,Z2177⟩,⟨(R u107 Z3037 107),Z7534,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z576 16),Z4588,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1581,Z5318,Z1581,Z1581⟩,⟨(R u45 Z2337 45),Z6870,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u48 Z3272 48),(R (R Z7673 u24 24) u88 88),(R u48 Z3272 48),(R u48 Z3272 48)⟩⟩,⟨⟨Z969,Z4798,Z969,Z969⟩,⟨Z1779,Z5490,Z1779,Z1779⟩,⟨(R Z2650 u60 60),(R (R Z7114 u24 24) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3641,Z7822,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z164,Z4024,Z164,Z164⟩,⟨Z1186,Z4959,Z1186,Z1186⟩,⟨Z2035,(R Z5862 u126 126),Z2035,Z2035⟩,⟨Z2840,Z7441,Z2840,Z2840⟩⟩,⟨⟨Z350,Z4346,Z350,Z350⟩,⟨Z1412,(R Z5220 u126 126),Z1412,Z1412⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R (R Z6719 u24 24) u70 70) u88 88),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u124 Z3094 124),(R (R Z7571 u24 24) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4652,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1609 93),Z5375,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u113 Z2509 113),(R Z6942 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3337,Z7695,Z3337,Z3337⟩⟩,⟨⟨Z1005,Z4822,Z1005,Z1005⟩,⟨Z1853,Z5547,Z1853,Z1853⟩,⟨(R u124 Z2671 124),Z7206,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1065,Z4870,Z1065,Z1065⟩,⟨Z1889,Z5689,Z1889,Z1889⟩,⟨Z2750,Z7248,Z2750,Z2750⟩⟩,⟨⟨Z190,Z4092,Z190,Z190⟩,⟨(R u26 Z1308 26),Z5001,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u48 Z2064 48),Z6324,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨Z2880,Z7473,Z2880,Z2880⟩⟩,⟨⟨Z406,Z4420,Z406,Z406⟩,⟨(R Z1460 u90 90),Z5270,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u48 (R u43 Z2249 43) 48),(R (R Z6806 u24 24) u88 88),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨Z3173,(R (R Z7643 u24 24) u88 88),Z3173,Z3173⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4742,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1652,Z5427,Z1652,Z1652⟩,⟨(R u113 Z2549 113),(R (R (R Z6981 u24 24) u70 70) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3500,Z7740,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,(R Z4903 u126 126),Z1112,Z1112⟩,⟨Z1966,Z5768,Z1966,Z1966⟩,⟨(R Z2786 u126 126),(R (R Z7399 u24 24) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z271 u14 14),Z4206,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u26 Z1324 26),(R Z5034 u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2097 u112 112),(R (R Z6460 u24 24) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2952,(R (R Z7506 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u43 Z531 43),Z4557,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1532 26),Z5294,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2319 109),Z6843,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3246,(R (R Z7659 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨Z921,Z4780,Z921,Z921⟩,⟨Z1744,Z5473,Z1744,Z1744⟩,⟨(R u113 Z2603 113),Z7038,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3578,Z7785,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1160,Z4943,Z1160,Z1160⟩,⟨Z2002,Z5819,Z2002,Z2002⟩,⟨Z2827,(R (R Z7426 u24 24) u88 88),Z2827,Z2827⟩⟩,⟨⟨Z335,Z4256,Z335,Z335⟩,⟨Z1390,Z5202,Z1390,Z1390⟩,⟨Z2201,Z6528,Z2201,Z2201⟩,⟨(R u107 Z3045 107),Z7550,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z593,Z4608,Z593,Z593⟩,⟨Z1591,Z5323,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6880,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3279,(R (R Z7677 u24 24) u88 88),Z3279,Z3279⟩⟩,⟨⟨Z985,Z4804,Z985,Z985⟩,⟨Z1784,(R Z5497 u126 126),Z1784,Z1784⟩,⟨(R Z2654 u60 60),Z7159,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3671,Z7835,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z174,(R Z4042 u126 126),Z174,Z174⟩,⟨Z1190,Z4965,Z1190,Z1190⟩,⟨Z2044,(R (R (R Z6054 u24 24) u70 70) u88 88),Z2044,Z2044⟩,⟨Z2845,Z7445,Z2845,Z2845⟩⟩,⟨⟨Z354,(R Z4362 u126 126),Z354,Z354⟩,⟨(R u26 Z1416 26),Z5226,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2229 107),(R (R Z6736 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3098 124),(R (R Z7576 u24 24) u88 88),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4672,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1613 93),Z5381,(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u113 Z2513 113),(R Z6962 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3357,Z7702,Z3357,Z3357⟩⟩,⟨⟨Z1019,Z4840,Z1019,Z1019⟩,⟨Z1862,Z5560,Z1862,Z1862⟩,⟨Z2677,Z7223,Z2677,Z2677⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),Z4876,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1924 109),(R Z5707 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2760,Z7256,Z2760,Z2760⟩⟩,⟨⟨Z194,Z4106,Z194,Z194⟩,⟨(R u26 Z1312 26),Z5015,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u48 Z2069 48),Z6342,(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨(R Z2889 u88 88),Z7478,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z455 u77 77),Z4484,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1497 93),Z5276,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2272 107),(R (R Z6821 u24 24) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3181,(R (R Z7647 u24 24) u88 88),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u16 Z797 16) 48),Z4747,(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨(R (R Z1672 u80 80) u88 88),Z5446,(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R Z6999 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3519,Z7757,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1117 u24 24),Z4925,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1972,Z5775,Z1972,Z1972⟩,⟨Z2797,Z7409,Z2797,Z2797⟩⟩,⟨⟨Z308,Z4220,Z308,Z308⟩,⟨(R u26 Z1330 26),(R Z5040 u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6470 u24 24) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2986 124),(R (R Z7510 u24 24) u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z548 107),Z4564,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 (R u78 Z1548 78) 93),(R Z5301 u126 126),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u109 Z2325 109),Z6851,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,(R (R Z7664 u24 24) u88 88),Z3260,Z3260⟩⟩,⟨⟨Z932,Z4785,Z932,Z932⟩,⟨Z1768,(R Z5479 u126 126),Z1768,Z1768⟩,⟨(R u113 Z2613 113),Z7086,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3615,Z7793,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3992,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1165,Z4948,Z1165,Z1165⟩,⟨(R Z2020 u47 47),Z5827,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2831,(R (R Z7430 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨Z342,Z4310,Z342,Z342⟩,⟨Z1394,Z5208,Z1394,Z1394⟩,⟨Z2205,Z6562,Z2205,Z2205⟩,⟨(R u124 Z3083 124),Z7561,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z606,Z4620,Z606,Z606⟩,⟨(R u93 Z1601 93),Z5330,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u48 (R u16 Z2455 16) 48),(R Z6897 u70 70),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨(R u124 Z3297 124),(R (R Z7682 u24 24) u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z991,Z4809,Z991,Z991⟩,⟨(R u107 Z1819 107),(R Z5508 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u124 Z2662 124),Z7192,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3680,Z7841,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z178,Z4054,Z178,Z178⟩,⟨Z1194,Z4971,Z1194,Z1194⟩,⟨Z2049,Z6156,Z2049,Z2049⟩,⟨Z2854,Z7450,Z2854,Z2854⟩⟩,⟨⟨Z360,Z4374,Z360,Z360⟩,⟨(R u26 Z1424 26),(R Z5233 u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2234 107),(R (R Z6752 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3102 124),Z7608,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z724,(R Z4714 u126 126),Z724,Z724⟩,⟨Z1617,Z5389,Z1617,Z1617⟩,⟨(R u113 Z2517 113),(R Z6967 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3378,Z7714,Z3378,Z3378⟩⟩,⟨⟨Z1029,Z4845,Z1029,Z1029⟩,⟨Z1873,(R Z5582 u126 126),Z1873,Z1873⟩,⟨(R u113 Z2708 113),(R (R Z7231 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u88 88),Z4861,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1879,Z5666,Z1879,Z1879⟩,⟨(R u113 Z2719 113),(R (R Z7236 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z183,Z4068,Z183,Z183⟩,⟨(R Z1199 u88 88),Z4992,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u48 Z2054 48),Z6232,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2867,Z7457,Z2867,Z2867⟩⟩,⟨⟨Z386,Z4392,Z386,Z386⟩,⟨Z1447,Z5251,Z1447,Z1447⟩,⟨(R u107 Z2239 107),Z6783,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3143 109),(R (R Z7636 u24 24) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4732 u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u16 Z1631 16),Z5414,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2523 49),(R (R (R Z6974 u24 24) u70 70) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3437,Z7729,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z4885,Z1095,Z1095⟩,⟨Z1939,(R Z5759 u126 126),Z1939,Z1939⟩,⟨Z2776,Z7264,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z239 65),Z4120,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1317 26),Z5022,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2082,(R (R Z6402 u24 24) u88 88),Z2082,Z2082⟩,⟨(R u113 Z2921 113),Z7488,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z496 78),Z4500,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u93 (R Z1513 u77 77) 93),(R Z5283 u126 126),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u45 Z2300 45),(R (R Z6826 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3232 u47 47),(R (R Z7652 u24 24) u88 88),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4770,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1677 u80 80) u88 88),Z5464,(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R Z7008 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3543,Z7775,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨(R Z1143 u88 88),Z4933,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1990,(R Z5788 u126 126),Z1990,Z1990⟩,⟨Z2817,Z7415,Z2817,Z2817⟩⟩,⟨⟨Z328,Z4238,Z328,Z328⟩,⟨Z1381,(R Z5052 u126 126),Z1381,Z1381⟩,⟨Z2155,(R (R Z6488 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7528,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4582 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1578,Z5313,Z1578,Z1578⟩,⟨(R u48 (R u45 Z2332 45) 48),Z6867,(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨Z3266,(R (R Z7670 u24 24) u88 88),Z3266,Z3266⟩⟩,⟨⟨Z959,Z4793,Z959,Z959⟩,⟨Z1774,(R Z5486 u126 126),Z1774,Z1774⟩,⟨Z2628,(R (R Z7109 u24 24) u88 88),Z2628,Z2628⟩,⟨Z3632,Z7817,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,⟨(R Z1170 u24 24),Z4956,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2028,Z5842,Z2028,Z2028⟩,⟨Z2837,Z7437,Z2837,Z2837⟩⟩,⟨⟨Z347,Z4330,Z347,Z347⟩,⟨Z1409,Z5215,Z1409,Z1409⟩,⟨(R u43 Z2222 43),Z6696,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3091 124),(R (R Z7568 u24 24) u88 88),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4644 u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1606,Z5362,Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R Z6937 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3318,Z7688,Z3318,Z3318⟩⟩,⟨⟨Z999,Z4817,Z999,Z999⟩,⟨Z1837,Z5543,Z1837,Z1837⟩,⟨Z2667,Z7200,Z2667,Z2667⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z4867,Z1042,Z1042⟩,⟨Z1886,Z5676,Z1886,Z1886⟩,⟨Z2734,Z7242,Z2734,Z2734⟩⟩,⟨⟨Z187,Z4084,Z187,Z187⟩,⟨(R u93 Z1293 93),Z4996,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u48 Z2060 48),Z6308,(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2874,Z7461,Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4414 u126 126),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u124 Z1457 124),Z5257,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 Z2244 43),Z6796,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7640 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4737,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨(R u16 Z1641 16),Z5422,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2528 49),(R (R (R Z6978 u24 24) u70 70) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,Z7737,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,Z4893,Z1103,Z1103⟩,⟨Z1959,Z5764,Z1959,Z1959⟩,⟨Z2783,Z7288,Z2783,Z2783⟩⟩,⟨⟨(R Z268 u14 14),Z4196,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u26 Z1321 26),Z5029,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2091,(R (R Z6454 u24 24) u88 88),Z2091,Z2091⟩,⟨(R u113 Z2937 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z512,Z4512,Z512,Z512⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z5290 u126 126),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u109 Z2314 109),Z6835,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3238,(R (R Z7656 u24 24) u88 88),Z3238,Z3238⟩⟩,⟨⟨Z883,Z4776,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5469,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7026 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3572,Z7780,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4938,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z1994 u70 70),Z5798,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2821,(R (R Z7423 u24 24) u88 88),Z2821,Z2821⟩⟩,⟨⟨Z332,Z4250,Z332,Z332⟩,⟨Z1387,Z5194,Z1387,Z1387⟩,⟨Z2178,Z6512,Z2178,Z2178⟩,⟨(R u107 Z3041 107),Z7537,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z579,Z4592,Z579,Z579⟩,⟨Z1582,Z5319,Z1582,Z1582⟩,⟨(R u109 Z2360 109),Z6873,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3273,(R (R Z7674 u24 24) u88 88),Z3273,Z3273⟩⟩,⟨⟨Z980,Z4799,Z980,Z980⟩,⟨Z1780,(R Z5492 u126 126),Z1780,Z1780⟩,⟨Z2651,(R (R Z7116 u24 24) u88 88),Z2651,Z2651⟩,⟨Z3652,Z7828,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z165,Z4026,Z165,Z165⟩,⟨Z1187,Z4960,Z1187,Z1187⟩,⟨Z2038,(R Z5871 u126 126),Z2038,Z2038⟩,⟨Z2841,Z7442,Z2841,Z2841⟩⟩,⟨⟨Z351,Z4348,Z351,Z351⟩,⟨Z1413,Z5221,Z1413,Z1413⟩,⟨(R u107 Z2226 107),(R Z6722 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3095 124),(R (R Z7572 u24 24) u88 88),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4666 u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u93 Z1610 93),Z5376,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2510 113),(R Z6945 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3339,Z7696,Z3339,Z3339⟩⟩,⟨⟨Z1009,(R Z4824 u126 126),Z1009,Z1009⟩,⟨Z1856,(R Z5549 u126 126),Z1856,Z1856⟩,⟨(R u124 Z2672 124),Z7209,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z4872,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1890,Z5694,Z1890,Z1890⟩,⟨Z2754,Z7251,Z2754,Z2754⟩⟩,⟨⟨Z191,Z4094,Z191,Z191⟩,⟨(R u26 Z1309 26),Z5012,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2065,Z6326,Z2065,Z2065⟩,⟨Z2883,Z7474,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z414 1),Z4474,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1493 93),Z5271,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u43 Z2251 43),(R (R Z6818 u24 24) u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3176,(R (R Z7644 u24 24) u88 88),Z3176,Z3176⟩⟩,⟨⟨(R u16 Z794 16),Z4743,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1655,(R Z5429 u126 126),Z1655,Z1655⟩,⟨(R u113 Z2550 113),(R Z6986 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,Z7747,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,Z4921,Z1113,Z1113⟩,⟨Z1967,Z5770,Z1967,Z1967⟩,⟨Z2787,Z7401,Z2787,Z2787⟩⟩,⟨⟨(R Z272 u14 14),Z4208,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1325 26),Z5035,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R Z2099 u112 112),(R (R Z6464 u24 24) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2963,(R (R Z7507 u24 24) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z542 107),Z4558,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1534,(R Z5296 u126 126),Z1534,Z1534⟩,⟨(R u109 Z2320 109),Z6847,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3252,(R (R Z7661 u24 24) u88 88),Z3252,Z3252⟩⟩,⟨⟨Z922,(R Z4782 u126 126),Z922,Z922⟩,⟨Z1754,Z5474,Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R (R Z7041 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3579,Z7786,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1161,Z4944,Z1161,Z1161⟩,⟨Z2006,Z5822,Z2006,Z2006⟩,⟨Z2828,(R (R Z7427 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨Z336,Z4274,Z336,Z336⟩,⟨Z1391,Z5204,Z1391,Z1391⟩,⟨Z2202,Z6530,Z2202,Z2202⟩,⟨(R u124 Z3079 124),Z7553,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z594,(R Z4614 u126 126),Z594,Z594⟩,⟨Z1592,(R Z5325 u126 126),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6883,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u48 Z3280 48),(R (R Z7678 u24 24) u88 88),(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩,⟨⟨Z986,Z4805,Z986,Z986⟩,⟨(R u43 Z1789 43),Z5498,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u124 Z2659 124),Z7167,(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3672,Z7837,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z175,(R Z4044 u126 126),Z175,Z175⟩,⟨Z1191,Z4967,Z1191,Z1191⟩,⟨Z2046,(R (R (R Z6056 u24 24) u70 70) u88 88),Z2046,Z2046⟩,⟨Z2846,Z7446,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z355 16),(R Z4364 u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1418,Z5227,Z1418,Z1418⟩,⟨(R u107 Z2230 107),Z6739,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3099 124),(R (R Z7577 u24 24) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),Z4680,(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨(R u93 Z1614 93),Z5382,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2514 113),(R Z6963 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3372,Z7703,Z3372,Z3372⟩⟩,⟨⟨Z1023,Z4841,Z1023,Z1023⟩,⟨Z1863,Z5566,Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R (R Z7227 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),Z4877,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1925 109),Z5753,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2763,Z7258,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z195 1),Z4108,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1313 26),Z5017,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2076,Z6344,Z2076,Z2076⟩,⟨(R Z2890 u88 88),Z7482,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z459,Z4486,Z459,Z459⟩,⟨(R u93 Z1499 93),Z5277,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6822 u24 24) u88 88),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3182,(R (R Z7648 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4749 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1673 u88 88),Z5447,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2554 113),(R Z7002 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3528,Z7758,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z4927,Z1128,Z1128⟩,⟨Z1975,(R Z5777 u126 126),Z1975,Z1975⟩,⟨Z2807,Z7410,Z2807,Z2807⟩⟩,⟨⟨Z309,Z4224,Z309,Z309⟩,⟨(R u26 Z1333 26),Z5041,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6472 u24 24) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7511 u24 24) u88 88),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4566,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 (R u78 Z1553 78) 93),Z5302,(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6852,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3261,(R (R Z7666 u24 24) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R Z933 u90 90),Z4789,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1769,Z5480,Z1769,Z1769⟩,⟨(R u113 Z2614 113),Z7089,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3617,Z7795,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3996,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1166,(R Z4950 u126 126),Z1166,Z1166⟩,⟨(R Z2021 u47 47),(R Z5833 u126 126),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2833,(R (R Z7432 u24 24) u88 88),Z2833,Z2833⟩⟩,⟨⟨Z343,Z4312,Z343,Z343⟩,⟨Z1395,Z5210,Z1395,Z1395⟩,⟨Z2206,Z6564,Z2206,Z2206⟩,⟨(R u124 Z3085 124),Z7562,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z607,Z4624,Z607,Z607⟩,⟨(R u93 Z1602 93),Z5331,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u48 (R Z2456 u47 47) 48),(R (R (R Z6905 u24 24) u70 70) u88 88),(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨Z3299,(R (R Z7683 u24 24) u88 88),Z3299,Z3299⟩⟩,⟨⟨Z992,(R Z4811 u126 126),Z992,Z992⟩,⟨(R u107 Z1827 107),Z5522,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2663 124),Z7193,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3682,Z7842,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z179,Z4056,Z179,Z179⟩,⟨(R Z1195 u88 88),Z4973,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2050,Z6160,Z2050,Z2050⟩,⟨Z2857,Z7451,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z364 16),Z4376,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1425 26),Z5234,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2235 107),Z6755,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3103 124),Z7619,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4716 u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1618,(R Z5395 u126 126),Z1618,Z1618⟩,⟨(R u113 Z2518 113),(R Z6970 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3384,Z7716,Z3384,Z3384⟩⟩,⟨⟨Z1030,(R Z4847 u126 126),Z1030,Z1030⟩,⟨Z1874,(R Z5586 u126 126),Z1874,Z1874⟩,⟨(R u113 Z2712 113),(R (R Z7232 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38246 ok38246)
