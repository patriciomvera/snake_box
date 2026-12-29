import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s42448 : Store4 := (N (N (N (N (N (L 3589 34560669888 27963465776 3589) (L 15277240431766 14592710305827 15277240431766 15277240431766) (L 11056284949042202 8949633572697118 11056284949042202 11056284949042202) (L 25475661 15349182394404 25475661 25475661)) (N (L 52761223 199979 52761223 52761223) (L 14107824679 17347405463619 14107824679 14107824679) (L 60661447 24204306476 60661447 60661447) (L 28625477 12665894236168 28625477 28625477)) (N (L 42278541 217435 42278541 42278541) (L 31855040165 8879264022688792 31855040165 31855040165) (L 31864494733 8950599403475002 31864494733 31864494733) (L 34019333837 16239310198804 34019333837 34019333837)) (N (L 8138259 39863832 8138259 8138259) (L 15717393941 14181197181980 15717393941 15717393941) (L 45591 8881882610581582 45591 45591) (L 31255145 16244145182788 31255145 31255145))) (N (N (L 99979 198921 27965562936 99979) (L 20003 13768878753338 20003 20003) (L 98881 30106239006 98881 98881) (L 48719 15350794586154 48719 48719)) (N (L 11279883 198969 11279883 11279883) (L 31319216807 12802238986264 31319216807 31319216807) (L 5912387943877871624 8881053413451820 5912387943877871624 5912387943877871624) (L 29151847 23657996296 29151847 29151847)) (N (L 54878857 201065 54878857 54878857) (L 62743207 8881050729097240 62743207 62743207) (L 32132931271 7191381591232576 32132931271 32132931271) (L 34288293583 31714236436 34288293583 34288293583)) (N (L 9857674860046344 30107549724 9857674860046344 9857674860046344) (L 32931932837 14595931543580 32931932837 32931932837) (L 114327 15348101308424 114327 114327) (L 33355323 6486041118662692 33355323 33355323))) (N (N (L 39129733 199957 131134 39129733) (L 30781297317 51216448 30781297317 30781297317) (L 17618138390688 7190416297325608 17618138390688 17618138390688) (L 7931769028452512 29978819640 7931769028452512 7931769028452512)) (N (L 10342373899 198981 10342373899 10342373899) (L 8175442375035016 8877339877325848 8175442375035016 8175442375035016) (L 8177644761352328 8879680097648692 8177644761352328 8177644761352328) (L 27562537 5992632050796556 27562537 27562537)) (N (L 76309 213369 76309 76309) (L 40815056936 41434140 40815056936 40815056936) (L 28105874121 8881056097806400 28105874121 28105874121) (L 15733664309 12116950016038 15733664309 15733664309)) (N (L 6484940155332744 51199006 6484940155332744 6484940155332744) (L 33065886870 17488603052060 33065886870 33065886870) (L 59093717 58529804 59093717 59093717) (L 26130210416732 67192868 26130210416732 26130210416732))) (N (N (L 52236935 213279 17623379136592 52236935) (L 86695 15420594372684 86695 86695) (L 28641168005 8951009304419368 28641168005 28641168005) (L 120551 131283 120551 120551)) (N (L 73231 216399 73231 73231) (L 8245948021818506 7893139524179992 8245948021818506 8245948021818506) (L 14649955853 8952247865622580 14649955853 14649955853) (L 28087851 36731916 28087851 28087851)) (N (L 28628560531 213375 28628560531 28628560531) (L 10774259677545490 14591636559900 10774259677545490 10774259677545490) (L 109141 33875359816 109141 109141) (L 17350255036596 13493755480120 17350255036596 17350255036596)) (N (L 49100435 15419379335208 49100435 49100435) (L 50688693 7893140329486366 50688693 50688693) (L 114397 29975199786 114397 114397) (L 13449173917023294 8315629286219818 13449173917023294 13449173917023294)))) (N (N (N (L 9735 34560131264 67199024 9735) (L 42286745 15417347180084 42286745 42286745) (L 33603544234 8879677144858654 33603544234 33603544234) (L 32815701 15350793013284 32815701 32815701)) (N (L 44372613 198961 44372613 44372613) (L 14105727525 66123811 14105727525 14105727525) (L 102985 7471891813004332 102985 102985) (L 26511909 34401751048 26511909 26511909)) (N (L 46472841 213345 46472841 46472841) (L 31856089741 7894513913724952 31856089741 31856089741) (L 8318658068976836 27697650746 8318658068976836 8318658068976836) (L 34019330733 7329639273875476 34019330733 34019330733)) (N (L 40185479 17337741755928 40185479 40185479) (L 15717386773 17342305170460 15717386773 15717386773) (L 48663 8881883415887956 48663 48663) (L 25854391406648 16798732839016 25854391406648 25854391406648))) (N (N (L 68101 208137 67203128 68101) (L 85667 48842298 85667 85667) (L 42966744112 34132786206 42966744112 42966744112) (L 114383 34418283562 114383 114383)) (N (L 37558923 212283 37558923 37558923) (L 23800924809 15413589063704 23800924809 23800924809) (L 28104298121 34136456236 28104298121 28104298121) (L 64869095 8175436989231112 64869095 64869095)) (N (L 14317310777480 199021 14317310777480 14317310777480) (L 62740111 8952244107526168 62740111 62740111) (L 8389164252632262 8950600208781376 8389164252632262 8389164252632262) (L 66969295 8177087867297812 66969295 66969295)) (N (L 9857679021582344 34134096924 9857679021582344 9857679021582344) (L 16792295924900 54041628 16792295924900 16792295924900) (L 8670640303869078 14311926571016 8670640303869078 8670640303869078) (L 66451179 17615851380772 66451179 66451179))) (N (N (L 43326085 213273 31193092176 43326085) (L 30783396517 17480969944128 30783396517 30783396517) (L 102083 8879266170172456 102083 102083) (L 52837 15972897443896 52837 52837)) (N (L 9434638161548292 206149 9434638161548292 9434638161548292) (L 10492233063875594 6766964731039768 10492233063875594 10492233063875594) (L 20748875 8880229853466676 20748875 20748875) (L 31333140680 17614234470412 31333140680 31333140680)) (N (L 11422411283 219513 11422411283 11422411283) (L 50684589 13766462820380 50684589 50684589) (L 54894281 8952249476235328 54894281 54894281) (L 30722613 34403336230 30722613 30722613)) (N (L 7612490269928584 13424501221416 7612490269928584 7612490269928584) (L 94777 7189178004557854 94777 94777) (L 59093657 34418268172 59093657 59093657) (L 34560407277 6486041387098150 34560407277 34560407277))) (N (N (L 6977933276680327 198949 6977933276680327 6977933276680327) (L 85639 15421642156067 85639 85639) (L 30791797381 8951421621282856 30791797381 30791797381) (L 124651 32807643198 124651 124651)) (N (L 18564731638790 206161 18564731638790 18564731638790) (L 14642600491 6556683130660888 14642600491 14642600491) (L 14649952781 7050093540704314 14649952781 14649952781) (L 62248619 31712139276 62248619 62248619)) (N (L 28635902613 221567 28635902613 28635902613) (L 25146254995 12805997094940 25146254995 25146254995) (L 6128983214411523092 8880645391555660 6128983214411523092 6128983214411523092) (L 17350251358388 16792290388024 17350251358388 17350251358388)) (N (L 9998687764228108 51204136 9998687764228108 9998687764228108) (L 50688665 7049265148880926 50688665 50688665) (L 113307 82003 113307 113307) (L 34560931567 27961892906 34560931567 34560931567)))) (N (N (N (L 71301 201987 7331017689952306 71301) (L 59064991 47220276 59064991 59064991) (L 17205014647962 8950595645378590 17205014647962 17205014647962) (L 32815645 15347303863334 32815645 32815645)) (N (L 44380809 197939 44380809 44380809) (L 7663276553 66668158 7663276553 7663276553) (L 10890807817 25814925356 10890807817 10890807817) (L 61196965 22047377416 61196965 61196965)) (N (L 42277513 220075 42277513 42277513) (L 8315629705185420 7895063669542936 8315629705185420 8315629705185420) (L 8318657665534092 8881055292500026 8318657665534092 8318657665534092) (L 17349179197612 23929578516 17349179197612 17349179197612)) (N (L 41758343 22591328284 41758343 41758343) (L 10844765592766484 50364444 10844765592766484 10844765592766484) (L 6165082517612825622 8954176305952852 6165082517612825622 6165082517612825622) (L 25854119817272 34423783540 25854119817272 25854119817272))) (N (N (L 18092549 206093 17620151607352 18092549) (L 7125357093 13770118172736 7125357093 7125357093) (L 34544644785 6767791512250408 34544644785 34544644785) (L 12391577405141072 58548272 12391577405141072 12391577405141072)) (N (L 40705675 203071 40705675 40705675) (L 31317117577 5921852599843864 31317117577 31317117577) (L 31329718981 7894105354957876 31329718981 31329718981) (L 62770855 31711090696 62770855 62770855)) (N (L 75283 209261 75283 75283) (L 16378902432910 11840967949340 16378902432910 16378902432910) (L 8389164117101710 8880506341988416 8389164117101710 8389164117101710) (L 65923827 12116681580580 65923827 65923827)) (N (L 24872563349 12803741611038 24872563349 24872563349) (L 48588455 55617564 48588455 48588455) (L 45653 15343538936844 45653 45653) (L 66975419 7331015810904100 66975419 66975419))) (N (N (L 51726981 220441 32810002536 51726981) (L 8034429471640226 52528712 8034429471640226 8034429471640226) (L 13578312261 25813876776 13578312261 13578312261) (L 58983 58558532 58983 58983)) (N (L 9434640312965636 216393 9434640312965636 9434640312965636) (L 45438603 7892864646271000 45438603 45438603) (L 61709003 8880504731375668 61709003 61709003) (L 31333126312 22853735436 31333126312 31333126312)) (N (L 11422413333 211325 11422413333 11422413333) (L 98993 15415736553500 98993 98993) (L 59089613 27432884296 59089613 59089613) (L 34021435093 12668048011312 34021435093 34021435093)) (N (L 7616011 13766462820387 7616011 7616011) (L 7664325145 22590017566 7664325145 7664325145) (L 63069 16247764342798 63069 63069) (L 9024618900871388 24739606566 9024618900871388 9024618900871388))) (N (N (L 9291426234108932 208165 9291426234108932 9291426234108932) (L 6587436581 55658068 6587436581 6587436581) (L 8036632260609156 33866971176 8036632260609156 8036632260609156) (L 124579 16799286225004 124579 124579)) (N (L 41754247 217429 41754247 41754247) (L 6588484109 7893689279997976 6588484109 6588484109) (L 5984586549879670796 25818595386 5984586549879670796 5984586549879670796) (L 65918635 17623898183692 65918635 65918635)) (N (L 14592728181394 13425302336536 14592728181394 14592728181394) (L 63792787 14592710305820 63792787 63792787) (L 8600134121530564 30118297676 8600134121530564 8600134121530564) (L 61031 54607952 61031 61031)) (N (L 19528687036428 15419380383788 19528687036428 19528687036428) (L 24877814425 24200636446 24877814425 24877814425) (L 128723 31717382227 128723 128723) (L 17626477223134 67195946 17626477223134 17626477223134)))) (N (N (N (L 71303 206083 32795846706 71303) (L 30249665177 17478939346484 30249665177 30249665177) (L 17062196767 7895889108576286 17062196767 17062196767) (L 58043085 16247770634278 58043085 58043085)) (N (L 7048439726935172 208179 7048439726935172 7048439726935172) (L 23800925861 17488621141116 23800925861 23800925861) (L 5912387943877872708 8950872402335788 5912387943877872708 5912387943877872708) (L 64342725 6485350165793800 64342725 64342725)) (N (L 54870669 202083 54870669 54870669) (L 46487207 8950869717981208 46487207 46487207) (L 6020685853485732934 8952248670928954 6020685853485732934 6020685853485732934) (L 17349177612460 8597651068055572 17349177612460 17349177612460)) (N (L 3361483273 25812566044 3361483273 3361483273) (L 24340417173 15420031537180 24340417173 24340417173) (L 126681 34157427836 126681 126681) (L 32831083 8174203796737060 32831083 32831083))) (N (N (L 9710085 203023 60870718 9710085) (L 5263726380768838660 15419385626688 5263726380768838660 5263726380768838660) (L 34410426544 24203257896 34410426544 34410426544) (L 34553051809 15352406777904 34553051809 34553051809)) (N (L 53302923 215361 53302923 53302923) (L 6486041818646664 6766277536267288 6486041818646664 6486041818646664) (L 31329718921 7261198969503796 31329718921 31329718921) (L 119401 12116139466764 119401 119401)) (N (L 40708755 218023 40708755 40708755) (L 90673 14039999593500 90673 90673) (L 13040393801 8880643780942912 13040393801 13040393801) (L 32828019 15964972306468 32828019 32828019)) (N (L 24872563337 14589757507102 24872563337 24872563337) (L 64844455 17347405463580 64844455 64844455) (L 25473561 15347297047564 25473561 25473561) (L 129661 27960320036 129661 129661))) (N (N (L 18616839 217373 67230830 18616839) (L 20208905110534 17481633430600 20208905110534 20208905110534) (L 28642218693 8950596987555880 28642218693 28642218693) (L 120549 61980268 120549 120549)) (N (L 53811845 218445 53811845 53811845) (L 49108619 6345027140737048 49108619 49108619) (L 105037 8881054487193652 105037 105037) (L 32299627 8315625259687948 32299627 32299627)) (N (L 4973805503337735172 219517 4973805503337735172 4973805503337735172) (L 50684585 12392604915740 50684585 50684585) (L 109267 28506630216 109267 109267) (L 34021427893 46743602 34021427893 34021427893)) (N (L 15482395 14594745608232 15482395 15482395) (L 17068585 6556134180149278 17068585 17068585) (L 63051 29969382420 63051 63051) (L 17419646130396 67193894 17419646130396 17419646130396))) (N (N (L 9293627408781830 204071 9293627408781830 9293627408781830) (L 7663276583 17483252431956 7663276583 7663276583) (L 19172871 7049267027929132 19172871 19172871) (L 30724709 8172413332232200 30724709 30724709)) (N (L 54345359 214359 54345359 54345359) (L 23801976485 7190414149841944 23801976485 23801976485) (L 31864494789 7472855764734010 31864494789 31864494789) (L 16805829165 12665897381908 16805829165 16805829165)) (N (L 77335 14044985595928 77335 77335) (L 7664330261 17478939338780 7664330261 7664330261) (L 8600133718083732 34144844876 8600133718083732 8600133718083732) (L 126707 131232 126707 126707)) (N (L 10069198377858062 13218341486644 10069198377858062 10069198377858062) (L 8471209515 7471889933956126 8471209515 8471209515) (L 128667 67190867 128667 128667) (L 34560932545 12668022321200 34560932545 34560932545))))) (N (N (N (N (L 5637 17695062999232 31184703536 5637) (L 15277240431758 14594748753972 15277240431758 15277240431758) (L 11056284544029722 7472302250819614 11056284544029722 11056284544029722) (L 32817757 55396388 32817757 32817757)) (N (L 22722974343 203051 22722974343 22722974343) (L 14103629321 17347424090208 14103629321 14103629321) (L 54365831 8878854390179884 54365831 54365831) (L 28625445 42012680 28625445 28625445)) (N (L 46472845 218459 46472845 46472845) (L 31855040141 8949632767390744 31855040141 31855040141) (L 31867640517 7895343110854714 31867640517 31867640517) (L 34019333805 16789066016788 34019333805 34019333805)) (N (L 8138247 42807320 8138247 8138247) (L 7664323093 14593515615260 7664323093 7664323093) (L 42567 33876932686 42567 42567) (L 30724697 15970877886544 30724697 30724697))) (N (N (L 83603 200969 31186800696 83603) (L 22051 15418170064954 22051 22051) (L 8740696625 8881876168130590 8740696625 8740696625) (L 65119 15972893773866 65119 65119)) (N (L 19668491 201017 19668491 19668491) (L 31321313959 13764315330584 31321313959 31321313959) (L 28104298181 8951422158153772 28104298181 28104298181) (L 27577895 8174887233413128 27577895 27577895)) (N (L 54878881 202089 54878881 54878881) (L 62743183 8951419473799192 62743183 62743183) (L 32132931215 7472856570040384 32132931215 32132931215) (L 66969323 32787982356 66969323 66969323)) (N (L 9857679021583380 30115938332 9857679021583380 9857679021583380) (L 32931932821 53516316 32931932821 32931932821) (L 126663 15349175054344 126663 126663) (L 32298555 23665336356 32298555 32298555))) (N (N (L 43324037 202005 27968708676 43324037) (L 24337795717 17343120734272 24337795717 24337795717) (L 35395 7260785042027560 35395 35395) (L 9022690991124640 15350798256184 9022690991124640 9022690991124640)) (N (L 6047406597 200005 6047406597 6047406597) (L 87595 8947708622027800 87595 87595) (L 8177645701663880 8950048842350644 8177645701663880 8177645701663880) (L 12673603213496360 6203738284902412 12673603213496360 12673603213496360)) (N (L 3898878483 214393 3898878483 3898878483) (L 40818991660 17338547059740 40818991660 40818991660) (L 30253883085 8951424842508352 30253883085 30253883085) (L 32827989 12666705834022 32827989 32827989)) (N (L 7610840062175368 17338547078686 7610840062175368 7610840062175368) (L 16929734085782 6344753068134430 16929734085782 16929734085782) (L 56994505 15350786721804 56994505 56994505) (L 26130210412636 34402761764 26130210412636 26130210412636))) (N (N (L 43851399 215327 43851399 43851399) (L 44387975 53577292 44387975 44387975) (L 30788651653 7895890450753576 30788651653 30788651653) (L 124647 131167 124647 124647)) (N (L 10611334667 221519 10611334667 10611334667) (L 88621 23125317656 88621 88621) (L 14651005509 33870116916 14651005509 14651005509) (L 62773995 26343409676 62773995 62773995)) (N (L 28635900563 215423 28635900563 28635900563) (L 49113779 15416273426460 49113779 49113779) (L 15725791765 34143796296 15725791765 15725791765) (L 17350255028404 14318389207096 17350255028404 17350255028404)) (N (L 49100427 44060707 49100427 49100427) (L 48589481 23126890526 48589481 48589481) (L 113363 29976772656 113363 113363) (L 13449173914926142 23935345706 13449173914926142 13449173914926142)))) (N (N (N (L 9739 197891 17623370747952 9739) (L 25946308249 15419382480948 25946308249 25946308249) (L 33603544218 7895064474849310 33603544218 33603544218) (L 24422941 15352403632164 24422941 24422941)) (N (L 52761221 201009 52761221 52761221) (L 7661177353 66143868 7661177353 7661177353) (L 9816541705 7894104281216044 9816541705 9816541705) (L 62247653 5851894024521736 62247653 62247653)) (N (L 54861449 215393 54861449 54861449) (L 31855037069 25809682456 31855037069 31855037069) (L 7754883078391948 8880642975636538 7754883078391948 7754883078391948) (L 31869737645 22318959636 31869737645 31869737645)) (N (L 78487 17337741772312 78487 78487) (L 10840642020722708 17479744648220 10840642020722708 10840642020722708) (L 60999 8952252160589908 60999 60999) (L 25854391398456 34420637800 25854391398456 25854391398456))) (N (N (L 3412485 198925 34408004664 3412485) (L 87715 48793146 87715 87715) (L 21998972989488 8954169058195486 21998972989488 21998972989488) (L 130783 15349185540144 130783 130783)) (N (L 40704651 219451 40704651 40704651) (L 31319216805 39860248 31319216805 31319216805) (L 29180138181 8954170937243692 29180138181 29180138181) (L 61198023 17616917786632 61198023 61198023)) (N (L 14317315497100 200045 14317315497100 14317315497100) (L 62738063 33862776856 62738063 62738063) (L 7825252091006094 7473131447949376 7825252091006094 7825252091006094) (L 17486886587598 8600949602963476 17486886587598 17486886587598)) (N (L 24872563351 34142485532 24872563351 24872563351) (L 16792295924884 17344989535260 16792295924884 16792295924884) (L 111193 15972884860936 111193 111193) (L 66451131 23933772836 66451131 66451131))) (N (N (L 51714693 214297 31729965136 51714693) (L 30781295237 14595423774792 30781295237 30781295237) (L 104131 8949634914874408 104131 104131) (L 54885 34415145016 54885 54885)) (N (L 9434640309031940 209221 9434640309031940 9434640309031940) (L 5372024290913567754 7048439709847576 5372024290913567754 5372024290913567754) (L 20223499 8950598598168628 20223499 20223499) (L 31333140648 6203875723856908 31333140648 31333140648)) (N (L 3898878469 221561 3898878469 3898878469) (L 90797 14041341775900 90797 90797) (L 59089615 33873262656 59089615 59089615) (L 30714421 44646442 30714421 30714421)) (N (L 7612490269927560 13425306530856 7612490269927560 7612490269927560) (L 8739121705 7259546749259806 8739121705 8739121705) (L 56988313 15347297571854 56988313 56988313) (L 34023009005 23665860646 34023009005 34023009005))) (N (N (L 70153 199973 70153 70153) (L 118439 15421642156099 118439 118439) (L 8036632798268098 30108860456 8036632798268098 8036632798268098) (L 120515 16247778498628 120515 120515)) (N (L 18564735573510 211285 18564735573510 18564735573510) (L 6051088909 6767789364766744 6051088909 6051088909) (L 5984586550283113540 7190831030108218 5984586550283113540 5984586550283113540) (L 65920747 32785885196 65920747 65920747)) (N (L 28635900549 12391423174680 28635900549 28635900549) (L 32664021683 13218315528220 32664021683 32664021683) (L 6128982939130169364 28507678796 6128982939130169364 6128982939130169364) (L 126583 34408054840 126583 126583)) (N (L 19528687039508 17343524698152 19528687039508 19528687039508) (L 48583321 7190002638284830 48583321 48583321) (L 114379 114336 114379 114379) (L 34291445487 31183130666 34291445487 34291445487)))) (N (N (N (L 75397 203659 17616928796722 75397) (L 30249665183 51210292 30249665183 30249665183) (L 8740697631 27421874206 8740697631 8740697631) (L 59095765 15348109172774 59095765 59095765)) (N (L 52769417 202035 52769417 52769417) (L 14107828777 66684542 14107828777 14107828777) (L 11964549641 7472853885685804 11964549641 11964549641) (L 64346853 8174062599686152 64346853 64346853)) (N (L 46471817 221537 46471817 46471817) (L 16241464267916 26883428376 16241464267916 16241464267916) (L 8318658068973708 8951424037201978 8318658068973708 8318658068973708) (L 16317982808236 7330601346556948 16317982808236 16317982808236)) (N (L 81559 24201947164 81559 81559) (L 24877819557 17480549957660 24877819557 24877819557) (L 111315 33881651296 111315 111315) (L 128635 6203878945082404 128635 128635))) (N (N (L 5511685 208141 17623372845112 5511685) (L 5262036981152760836 14594341644352 5262036981152760836 5262036981152760836) (L 34544644769 7049266491058216 34544644769 34544644769) (L 24202299619416 29976722480 24202299619416 24202299619416)) (N (L 44899979 209815 44899979 44899979) (L 24876765833 6062590089247768 24876765833 24876765833) (L 31325522569 25011713076 31325522569 31325522569) (L 64868007 67178504 64868007 64868007)) (N (L 6040083 197999 6040083 6040083) (L 31990043790 12390725860380 31990043790 31990043790) (L 107089 8950875086690368 107089 107089) (L 64349875 12666437398564 64349875 64349875)) (N (L 29167530645 13425303909406 29167530645 29167530645) (L 48588439 17345794844700 48588439 48588439) (L 23374361 15344344246284 23374361 23374361) (L 65922747 8175440747327524 65922747 65922747))) (N (N (L 6907426824589445 211229 67227752 6907426824589445) (L 8033879178167428 17344184225827 8033879178167428 8033879178167428) (L 5840188786643076100 8950047231737896 5840188786643076100 5840188786643076100) (L 58987 55418960 58987 58987)) (N (L 45423243 211277 45423243 45423243) (L 61692587 22588444696 61692587 61692587) (L 53843595 27696077876 53843595 53843595) (L 31332602024 8315212942824460 31332602024 31332602024)) (N (L 7121152517 212349 7121152517 7121152517) (L 25950509737 44060700 25950509737 25950509737) (L 59089609 8950876160432200 59089609 59089609) (L 34021435061 46219312 34021435061 34021435061)) (N (L 15481371 13766486691880 15481371 15481371) (L 14969385 8878027877404702 14969385 14969385) (L 47643 29972572180 47643 47643) (L 17626208790764 8175441015762982 17626208790764 17626208790764))) (N (N (L 9293625257364484 197927 9293625257364484 9293625257364484) (L 7661178405 55617603 7661178405 7661178405) (L 8036632797480068 34135407656 8036632797480068 8036632797480068) (L 8530729332999330 5850244757067784 8530729332999330 8530729332999330)) (N (L 73351 218453 73351 73351) (L 14642600485 24199063576 14642600485 14642600485) (L 31864494795 8879680902955066 31864494795 31864494795) (L 61707947 31712663566 61707947 61707947)) (N (L 7471476828873860 13216056901656 7471476828873860 7471476828873860) (L 8527424074368146 15417347172380 8527424074368146 8527424074368146) (L 7755433910044820 8881882342146124 7755433910044820 7755433910044820) (L 33353331 60899432 33353331 33353331)) (N (L 81439 45172268 81439 81439) (L 25952604825 8878852511131678 25952604825 25952604825) (L 108187 32791128147 108187 108187) (L 17626476174558 17620147937322 17626476174558 17626476174558)))) (N (N (N (L 75399 207763 67200050 75399) (L 59081377 17480966798388 59081377 59081377) (L 21861400081438 28495620126 21861400081438 21861400081438) (L 66435797 34418281510 66435797 66435797)) (N (L 71179 212277 71179 71179) (L 24874667685 10878086297624 24874667685 24874667685) (L 5911824443228325896 27693980716 5911824443228325896 5911824443228325896) (L 64342693 22315813896 64342693 64342693)) (N (L 54878861 207203 54878861 54878861) (L 46487183 27688737816 46487183 46487183) (L 6020121941324106766 33871689786 6020121941324106766 6020121941324106766) (L 122479 38829076 122479 122479)) (N (L 7656975881 26222821404 7656975881 7656975881) (L 32930883237 52465692 32930883237 32930883237) (L 111255 15343269451784 111255 111255) (L 32831035 6204153822991396 32831035 32831035))) (N (N (L 18098693 206095 61921342 18098693) (L 5263726381305709572 50364451 5263726381305709572 5263726381305709572) (L 34410426528 8878853853308968 34410426528 34410426528) (L 34553049761 15972895346736 34553049761 34553049761)) (N (L 7118946179815563 219457 7118946179815563 7118946179815563) (L 8175442375036068 7469964983286808 8175442375036068 8175442375036068) (L 8177645701663940 7472305203609652 8177645701663940 8177645701663940) (L 27577929 42014732 27577929 27577929)) (N (L 47000211 205173 47000211 47000211) (L 8737020457 14177439071260 8737020457 8737020457) (L 13040392777 8951012525644864 13040392777 13040392777) (L 30729813 16239850215460 30729813 30729813)) (N (L 29167530633 14589757523486 29167530633 29167530633) (L 47009431 17484844941340 47009431 47009431) (L 45641 15348102357004 45641 45641) (L 16809519725 31181557796 16809519725 16809519725))) (N (N (L 10231303 218397 67233908 10231303) (L 20217226874402 17481641819208 20217226874402 20217226874402) (L 30789702341 27424495656 30789702341 30789702341) (L 124645 62504558 124645 124645)) (N (L 53828237 210255 53828237 53828237) (L 61699755 6556133374842904 61699755 61699755) (L 14651005515 8951423231895604 14651005515 14651005515) (L 28628555 23927481356 28628555 28628555)) (N (L 4974933052512019460 221565 4974933052512019460 4974933052512019460) (L 91699 13766999693340 91699 91699) (L 108227 8951425916250184 108227 108227) (L 34021419701 34406481970 34021419701 34021419701)) (N (L 41760403 15415736553507 41760403 41760403) (L 17068569 7048715393062942 17068569 17068569) (L 38427 16247765915668 38427 38427) (L 17626207213788 17620146888742 17626207213788 17626207213788))) (N (N (L 9293627408781828 207143 9293627408781828 9293627408781828) (L 6587436553 58803808 6587436553 6587436553) (L 54366919 7190004517333036 54366919 54366919) (L 27576901 19899885576 27576901 27576901)) (N (L 106127 217431 106127 106127) (L 23801976461 7471889128649752 23801976461 23801976461) (L 28105345677 7895068232945722 28105345677 28105345677) (L 12815647313021004 42018836 12815647313021004 12815647313021004)) (N (L 6565395 14594741413912 6565395 6565395) (L 15718443571 13219120837660 15718443571 15718443571) (L 45651 8954175232211020 45651 45651) (L 66973415 31180509246 66973415 66973415)) (N (L 10069198377856014 13426114986036 10069198377856014 10069198377856014) (L 11052161375425562 7894102402167838 11052161375425562 11052161375425562) (L 8811378329097370 67223200 8811378329097370 8811378329097370) (L 34560918209 8175442357940272 34560918209 34560918209))))) (N (N (N (N (L 9733 17695062999232 31721576496 9733) (L 15277240429710 15417347172387 15277240429710 15277240429710) (L 25145726619 7894514719031326 25145726619 25145726619) (L 25475613 58542116 25475613 25475613)) (N (L 27017941639 207147 27017941639 27017941639) (L 7663276581 17484854656096 7663276581 7663276581) (L 60657287 8949223134881836 60657287 60657287) (L 30722629 21510519816 30722629 30722629)) (N (L 54861453 207763 54861453 54861453) (L 23801973389 7050088977301528 23801973389 23801973389) (L 31863442061 27429214266 31863442061 31863442061) (L 31871310509 34401757204 31871310509 31871310509)) (N (L 40185491 39880216 40185491 40185491) (L 15718443557 15418152481820 15718443557 15718443557) (L 61011 34145369166 61011 61011) (L 30724665 16245755795536 30724665 30724665))) (N (N (L 99987 201993 31723673656 99987) (L 26147 15419384053818 26147 26147) (L 21998972989488 8952244912832542 21998972989488 21998972989488) (L 48671 16247771682858 48671 48671)) (N (L 11286027 205113 11286027 11286027) (L 31317118601 14039194286104 31317118601 31317118601) (L 31325523653 30109909036 31325523653 31325523653) (L 29150759 17615844040712 29150759 29150759)) (N (L 12116140038280 207209 12116140038280 12116140038280) (L 44912271 30104666136 44912271 44912271) (L 32132404935 7895069038252096 32132404935 32132404935) (L 34288291535 67184660 34288291535 34288291535)) (N (L 5047131659050690568 83484 5047131659050690568 5047131659050690568) (L 32930876053 17344721098780 32930876053 32930876053) (L 102039 58527752 102039 102039) (L 66976507 8174890991509540 66976507 66976507))) (N (N (L 51712645 206101 31726819396 51712645) (L 30783394469 17343530989632 30783394469 30783394469) (L 36419 7894103744345128 36419 36419) (L 9022690991120544 14318369022008 9022690991120544 9022690991120544)) (N (L 10346576397 202053 10346576397 10346576397) (L 10488934528992266 6344752262828056 10488934528992266 10488934528992266) (L 8177645701662856 7895067427639348 8177645701662856 8177645701662856) (L 31333388969 22048425996 31333388969 31333388969)) (N (L 7121152531 215971 7121152531 7121152531) (L 40818991656 17475986537500 40818991656 40818991656) (L 54894285 30115151936 54894285 54894285) (L 32827957 43597862 32827957 32827957)) (N (L 7612490269928596 17475986540062 7612490269928596 7612490269928596) (L 33065880726 6555859302240286 33065880726 33065880726) (L 56994457 15972885909516 56994457 56994457) (L 26130208839772 17623367602212 26130208839772 26130208839772))) (N (N (L 52240007 218399 52240007 52240007) (L 44387975 17344739735628 44387975 44387975) (L 30791801541 28498241576 30791801541 30791801541) (L 118467 131295 118467 118467)) (N (L 10611334663 201041 10611334663 10611334663) (L 6588487205 8878301950007320 6588487205 6588487205) (L 10891856397 34138553396 10891856397 10891856397) (L 65919723 27954028556 65919723 65919723)) (N (L 24333593221 217471 24333593221 24333593221) (L 47539859 45111324 47539859 47539859) (L 6128983214411523140 8954174695340104 6128983214411523140 6128983214411523140) (L 16868812368052 15967656661048 16868812368052 16868812368052)) (N (L 12803069781130 44123688 12803069781130 12803069781130) (L 48589465 8948671500015646 48589465 48589465) (L 113355 23932741170 113355 113355) (L 13449173378055230 24740655146 13449173378055230 13449173378055230)))) (N (N (N (L 4650039322884967428 199555 17623907620912 4650039322884967428) (L 30241275545 47212579 30241275545 30241275545) (L 33603540122 26885001246 33603540122 33603540122) (L 32815693 15972892200996 32815693 32815693)) (N (L 22722974341 203057 22722974341 22722974341) (L 14107824677 66123843 14107824677 14107824677) (L 14112034313 25009615916 14112034313 14112034313) (L 64344805 6203737748031496 64344805 64344805)) (N (L 46482063 217441 46482063 46482063) (L 12117892221068 8879676339552280 12117892221068 12117892221068) (L 8317833031813260 7895892866672698 8317833031813260 8317833031813260) (L 34019318445 22855832596 34019318445 34019318445)) (N (L 41758355 17343520503832 41758355 41758355) (L 10844765592773668 14044563013660 10844765592773668 10844765592773668) (L 36375 33878505556 36375 36375) (L 13237448400220216 16799269709932 13237448400220216 13237448400220216))) (N (N (L 5509637 199949 7331843128985656 5509637) (L 91811 51213370 91811 91811) (L 42966741040 23129511976 42966741040 42966741040) (L 114335 46179888 114335 114335)) (N (L 44898955 220475 44898955 44898955) (L 24874666633 17337741752344 24874666633 24874666633) (L 31327621829 6768205439726644 31327621829 31327621829) (L 61197991 27952979976 61197991 61197991)) (N (L 14317315497096 203117 14317315497096 14317315497096) (L 23666969742 34131213336 23666969742 23666969742) (L 8389164252632206 7895343916161088 8389164252632206 8389164252632206) (L 124531 17624974026772 124531 124531)) (N (L 24870465161 11566096076830 24870465161 24870465161) (L 16791892478100 17482429013020 16791892478100 16791892478100) (L 25473621 16247762769928 25473621 25473621) (L 66975475 7330603494040612 66975475 66975475))) (N (N (L 43330181 217369 67215440 43330181) (L 30783392389 52465699 30783392389 30783392389) (L 100933 7190828614189096 100933 100933) (L 58981 114238 58981 58981)) (N (L 9434640312965642 213321 9434640312965642 9434640312965642) (L 10492234942923786 7189177199251480 10492234942923786 10492234942923786) (L 20747787 7895342305548340 20747787 20747787) (L 16042568028328 8174200575511564 16042568028328 16042568028328)) (N (L 7121154581 199555 7121154581 7121154581) (L 50684585 14178781253660 50684585 50684585) (L 30253882057 34141699136 30253882057 30253882057) (L 16807930421 16240655521834 16807930421 16807930421)) (N (L 79387 13216730873896 79387 79387) (L 8739121689 7470652983365662 8739121689 8739121689) (L 15422343712920 58530830 15422343712920 15422343712920) (L 34560404205 8174891259944998 34560404205 34560404205))) (N (N (L 5509485063 202021 5509485063 5509485063) (L 60640903 15421668114516 60640903 60640903) (L 7473132551373956 8881877510307880 7473132551373956 7473132551373956) (L 120483 16248993536104 120483 120483)) (N (L 41754251 212309 41754251 41754251) (L 14641550885 7049264343574552 14641550885 14641550885) (L 5984022775292528652 7472306008916026 5984022775292528652 5984022775292528652) (L 62772939 67180556 62772939 62772939)) (N (L 12389946041476 13424497027096 12389946041476 12389946041476) (L 49112723 13768073439260 49112723 49112723) (L 32940337861 8881057708419148 32940337861 32940337861) (L 61043 81982 61043 61043)) (N (L 19528687039500 17480963652648 19528687039500 19528687039500) (L 25952610985 7471477617092638 25952610985 25952610985) (L 128735 31193907304 128735 128735) (L 9024756340350174 31720003626 9024756340350174 9024756340350174)))) (N (N (N (L 83589 204035 46693426 83589) (L 50676377 17343527843892 50676377 50676377) (L 17062723131 27690310686 17062723131 17062723131) (L 59095757 15349182918694 59095757 59095757)) (N (L 52777609 205107 52777609 52777609) (L 14105727497 17488603052067 14105727497 14105727497) (L 14112033289 26888671276 14112033289 14112033289) (L 62245573 17614233421832 62245573 62245573)) (N (L 54860425 197987 54860425 54860425) (L 16241060825228 8950594840072216 16241060825228 16241060825228) (L 106063 30113579066 106063 106063) (L 17349179185324 24734887956 17349179185324 17349179185324)) (N (L 77447 26219669532 77447 77447) (L 24877819541 14045636759580 24877819541 24877819541) (L 114393 34150087776 114393 114393) (L 33356411 6485353923890212 33356411 33356411))) (N (N (L 9705989 197903 17623909718072 9705989) (L 5263726381306497570 14594751899712 5263726381306497570 5263726381306497570) (L 34544640673 7471478959269928 34544640673 34544640673) (L 24202299619408 14526162438192 24202299619408 24202299619408)) (N (L 53288587 211265 53288587 53288587) (L 31319216777 6344065068055576 31319216777 31319216777) (L 31329723081 7050092735397940 31329723081 31329723081) (L 60657319 19900934156 60657319 60657319)) (N (L 13380115 205711 13380115 13380115) (L 31990041742 12803044293660 31990041742 31990041742) (L 10892384841 7473268886903872 10892384841 10892384841) (L 8813030826419378 43073572 8813030826419378 8813030826419378)) (N (L 24870464137 13216058474526 24870464137 24870464137) (L 64844467 17483234322460 64844467 64844467) (L 25473609 15346491738124 25473609 25473609) (L 65918651 17616925126692 65918651 65918651))) (N (N (L 3936775 212253 32811051116 3936775) (L 8034428933981316 17344184225859 8034428933981316 8034428933981316) (L 5840189336398889988 7191378370007080 5840189336398889988 5840189336398889988) (L 6381115388755739682 58564688 6381115388755739682 6381115388755739682)) (N (L 53811851 212301 53811851 53811851) (L 25144153739 8878027072098328 25144153739 25144153739) (L 61710027 7895892061366324 61710027 61710027) (L 120427 23659044876 120427 120427)) (N (L 11416119813 213919 11416119813 11416119813) (L 46488233 17339889242140 46488233 46488233) (L 15421268400328 27701320776 15421268400328 15421268400328) (L 32947153589 15966582919216 32947153589 32947153589)) (N (L 8140307 13766462834216 8140307 8140307) (L 14969369 8948396622106654 14969369 14969369) (L 63059 15347299144724 63059 63059) (L 17626208790748 17616925650982 17626208790748 17626208790748))) (N (N (L 9293627404848132 200999 9293627404848132 9293627404848132) (L 5513169417 55674452 5513169417 5513169417) (L 101959 8954170400372776 101959 101959) (L 117349 6202088480577544 117349 117349)) (N (L 54337159 221525 54337159 54337159) (L 14642600461 8878851705825304 14642600461 14642600461) (L 31863445189 8950049647657018 31863445189 31863445189) (L 8812479994762410 67181582 8812479994762410 8812479994762410)) (N (L 14592727393412 13426107645976 14592727393412 14592727393412) (L 92725 47212572 92725 92725) (L 8600134121530516 8952251086848076 8600134121530516 8600134121530516) (L 33353319 61948012 33353319 33353319)) (N (L 10069194215795726 51206188 10069194215795726 10069194215795726) (L 13219017085080 8949221255833630 13219017085080 13219017085080) (L 128715 32804520052 128715 128715) (L 17557085609182 23936918576 17557085609182 17557085609182)))) (N (N (N (L 99975 209815 48266296 99975) (L 15418974878872 13426116558906 15418974878872 15418974878872) (L 21869721845306 8881051534403614 21869721845306 21869721845306) (L 66435789 55399466 66435789 66435789)) (N (L 3938827 214325 3938827 3938827) (L 22726658697 11565283686424 22726658697 22726658697) (L 5912387942937561096 7895890987624492 5912387942937561096 5912387942937561096) (L 60132005 8174200038640648 60132005 60132005)) (N (L 46482057 209251 46482057 46482057) (L 62743211 7895888303269912 62743211 62743211) (L 6020685853485732878 34140126266 6020685853485732878 6020685853485732878) (L 25168269071462 26345506836 25168269071462 25168269071462)) (N (L 7656974857 26886311964 7656974857 7656974857) (L 32930883221 17344184225820 32930883221 32930883221) (L 114375 29972566024 114375 114375) (L 33355379 22860026916 33355379 33355379))) (N (N (L 18106885 208143 62446654 18106885) (L 24338846373 50415168 24338846373 24338846373) (L 34410422432 8949222598010920 34410422432 34410422432) (L 34553045665 34418286640 34553045665 34553045665)) (N (L 72205 220481 72205 72205) (L 8174891678910600 7892177451498520 8174891678910600 8174891678910600) (L 7614145052117128 7894517671821364 7614145052117128 7614145052117128) (L 27577897 16239308101644 27577897 27577897)) (N (L 47003283 203659 47003283 47003283) (L 20899323729960 14589757504540 20899323729960 20899323729960) (L 23100636305480 7895893671979072 23100636305480 23100636305480) (L 30729781 16789606033444 30729781 30729781)) (N (L 29173826201 15415081746462 29173826201 29173826201) (L 24742808726 66123804 24742808726 24742808726) (L 23368217 15349176102924 23368217 23368217) (L 13378667733375068 31718430756 13378667733375068 13378667733375068))) (N (N (L 37556871 220445 8177094309748804 37556871) (L 10351220159693830 14595952257100 10351220159693830 10351220159693830) (L 27567426181 8950871865464872 27567426181 27567426181) (L 117443 64077428 117443 117443)) (N (L 27560057477 213327 27560057477 27560057477) (L 61691531 7189452077160472 61691531 61691531) (L 14649955909 30112006196 14649955909 14649955909) (L 28628523 24732790796 28628523 28628523)) (N (L 4974933053048890372 210303 4974933053048890372 4974933053048890372) (L 10770410581541906 14041878648860 10770410581541906 10770410581541906) (L 124627 30117249096 124627 124627) (L 32943483573 48316472 32943483573 32943483573)) (N (L 41760395 15415754145832 41760395 41760395) (L 14963225 7189452882466846 14963225 14963225) (L 63003 28363014180 63003 63003) (L 130687 17623368126502 130687 130687))) (N (N (L 40178311 208167 40178311 40178311) (L 14105727527 58820192 14105727527 14105727527) (L 60658375 7471479496140844 60658375 60658375) (L 27576869 11291504691208 27576869 27576869)) (N (L 54345359 210267 54345359 54345359) (L 31856089771 7894101596861464 31856089771 31856089771) (L 31867642573 26892341306 31867642573 31867642573) (L 12815647313020972 21513665556 12815647313020972 12815647313020972)) (N (L 8139287 15415080173592 8139287 8139287) (L 7126927893 13768878748700 7126927893 7126927893) (L 45639 28508203086 45639 45639) (L 130807 67190846 130807 130807)) (N (L 21650814607 13768097304628 21650814607 21650814607) (L 11056284949046314 25005945886 11056284949046314 11056284949046314) (L 113245 15346766466084 113245 113245) (L 34560393921 17616928272432 34560393921 34560393921))))) (N (N (N (N (L 5639 34560655552 32795322416 5639) (L 15277104901262 15417364758580 15277104901262 15277104901262) (L 25145463962 25811255326 25145463962 25145463962) (L 24422989 29973576740 24422989 24422989)) (N (L 40178309 208171 40178309 40178309) (L 6587435529 17484863044704 6587435529 6587435529) (L 8106588688450694 7190416834196524 8106588688450694 8106588688450694) (L 30722597 15964429144072 30722597 30722597)) (N (L 42278537 211297 42278537 42278537) (L 31856089765 7190826466705432 31856089765 31856089765) (L 31867640461 8880505536682042 31867640461 31867640461) (L 34019330765 22050523156 34019330765 34019330765)) (N (L 41759383 51195928 41759383 41759383) (L 15718443541 48788508 15718443541 15718443541) (L 42519 30120394836 42519 42519) (L 25854391406680 16795511613520 25854391406680 25854391406680))) (N (N (L 6836920372497540 206089 32797419576 6836920372497540) (L 84643 48788515 84643 84643) (L 42966744120 33864349726 42966744120 42966744120) (L 115423 16797527500842 115423 115423)) (N (L 19682827 210235 19682827 19682827) (L 24876765861 14588952197144 24876765861 24876765861) (L 27030030985 33868019756 27030030985 27030030985) (L 62771943 24731742216 62771943 62771943)) (N (L 14315163293832 209257 14315163293832 14315163293832) (L 62740135 8881875362824216 62740135 62740135) (L 32132402831 26893914176 32132402831 32132402831) (L 66969319 8598475701782548 66969319 66969319)) (N (L 9857679021583368 99868 9857679021583368 9857679021583368) (L 12668723873940 17482160576540 12668723873940 12668723873940) (L 126615 29966236680 126615 126615) (L 66451187 8315628480913444 66451187 66451187))) (N (N (L 39131781 211225 67209284 39131781) (L 24338844293 17480559688768 24338844293 24338844293) (L 101059 25008567336 101059 101059) (L 9022690990071968 15352408875064 9022690990071968 9022690990071968)) (N (L 9432439138292740 204101 9432439138292740 9432439138292740) (L 10492234943190562 6555858496933912 10492234943190562 10492234943190562) (L 104011 26890768436 104011 104011) (L 31332864681 8314800625960972 31332864681 31332864681)) (N (L 11416119827 217465 11416119827 11416119827) (L 46488233 12392068042780 46488233 46488233) (L 30253883081 8881880731533376 30253883081 30253883081) (L 30722645 22322117670 30722645 30722645)) (N (L 7612489329617032 17475986556446 7612489329617032 7612489329617032) (L 33064307862 6766965536346142 33064307862 33064307862) (L 59093705 16797519636492 59093705 59093705) (L 34560407285 17623904475172 34560407285 34560407285))) (N (N (L 52252295 220447 52252295 52252295) (L 60641959 54101582 60641959 60641959) (L 28642216581 8881052876580904 28642216581 28642216581) (L 118435 29981968446 118435 118435)) (N (L 18558289187846 203089 18558289187846 18558289187846) (L 6588487181 8948670694709272 6588487181 6588487181) (L 14651005453 8954172010985524 14651005453 14651005453) (L 62248651 31175266316 62248651 62248651)) (N (L 28628560517 219519 28628560517 28628560517) (L 63793843 17477865592860 63793843 63793843) (L 6128138514200037396 27702369356 6128138514200037396 6128138514200037396) (L 8883330578753716 16242534570040 8883330578753716 8883330578753716)) (N (L 19520230533132 44074536 19520230533132 19520230533132) (L 50688681 6556683935967262 50688681 50688681) (L 128733 24738047544 128733 128733) (L 34560931575 26351274026 34560931575 34560931575)))) (N (N (N (L 69253 199939 24742752306 69253) (L 50676383 47269428 50676383 50676383) (L 17205014647962 8880226900676638 17205014647962 17205014647962) (L 24418845 34418280484 24418845 24418845)) (N (L 27017941637 207153 27017941637 27017941637) (L 14103628297 66160252 14103628297 14103628297) (L 14114132549 8879266707043372 14114132549 14114132549) (L 61196997 6485212726839304 61196997 61196997)) (N (L 54870671 218465 54870671 54870671) (L 16241464267940 7472851201331224 16241464267940 16241464267940) (L 8318658068976780 28502960186 8318658068976780 8318658068976780) (L 17349179197644 23661142036 17349179197644 17349179197644)) (N (L 77459 17480959458328 77459 77459) (L 10844765592773652 14182002491420 10844765592773652 10844765592773652) (L 60951 34146942036 60951 60951) (L 25854388252728 34421686380 25854388252728 25854388252728))) (N (N (L 9703941 203021 8177092699136056 9703941) (L 84517 13769707917376 84517 84517) (L 25952608929 6556685278144552 25952608929 25952608929) (L 115297 55402544 115297 115297)) (N (L 53287563 201023 53287563 53287563) (L 31321313957 17475181230104 31321313957 31321313957) (L 28104297097 7471892886746164 28104297097 28104297097) (L 62770887 31174217736 62770887 62770887)) (N (L 14317315496072 207213 14317315496072 14317315496072) (L 31990043814 8954168252889112 31990043814 31990043814) (L 8389164252630158 27430787136 8389164252630158 8389164252630158) (L 30729779 11429486808100 30729779 30729779)) (N (L 21649238665 13422887981086 21649238665 21649238665) (L 16792295917716 15421642156060 16792295917716 16792295917716) (L 23374409 34418266120 23374409 23374409) (L 66975467 24739082276 66975467 66975467))) (N (N (L 51718789 218393 31736256616 51718789) (L 6345029317903492 52465731 6345029317903492 6345029317903492) (L 11428729413 7894516061208616 11428729413 11428729413) (L 54887 51422788 54887 54887)) (N (L 4830535840238408708 214345 4830535840238408708 4830535840238408708) (L 49109675 7259545943953432 49109675 49109675) (L 54368971 27427641396 54368971 54368971) (L 16042568028328 6204150601765900 16042568028328 16042568028328)) (N (L 11416121877 201607 11416121877 11416121877) (L 90793 14591099686940 90793 90793) (L 54893257 8954173621598272 54893257 54893257) (L 6705727163172169780 34404384810 6705727163172169780 6705727163172169780)) (N (L 8141339 13426111840296 8141339 8141339) (L 17068597 7892865451577374 17068597 17068597) (L 47691 15352397864974 47691 47691) (L 34560400093 8315628749348902 34560400093 34560400093))) (N (N (L 9808654857 207141 9808654857 9808654857) (L 86569 55617571 86569 86569) (L 8036082504795268 8952246255009832 8036082504795268 8036082504795268) (L 124611 34420670056 124611 124611)) (N (L 73355 214357 73355 73355) (L 14641550861 7471476811786264 14641550861 14641550861) (L 5984586550283113484 7894518477127738 5984586550283113484 5984586550283113484) (L 62772907 17620140072972 62772907 62772907)) (N (L 14588969297028 12803740038168 14588969297028 14588969297028) (L 63796915 14042952394780 63796915 63796915) (L 32939281045 8951426453121100 32939281045 32939281045) (L 65143 51462212 65143 65143)) (N (L 9998687764228108 15416291016748 9998687764228108 9998687764228108) (L 25952610969 7893690085304350 25952610969 25952610969) (L 114331 31197053032 114331 114331) (L 17626477227230 32793749546 17626477227230 17626477227230)))) (N (N (N (L 99973 205711 31722100786 99973) (L 59064985 17478939338787 59064985 59064985) (L 17062723103 8880639217540126 17062723103 17062723103) (L 66437853 58543142 66437853 66437853)) (N (L 27022144137 207155 27022144137 27022144137) (L 14107824649 17488603052099 14107824649 14107824649) (L 14114132489 27425544236 14114132489 14114132489) (L 62245541 6203875186985992 62245541 62245541)) (N (L 46482061 200035 46482061 46482061) (L 16241464264844 27420301336 16241464264844 16241464264844) (L 14919441935 8881879926227002 14919441935 14919441935) (L 8882779749193900 7331013663420436 8882779749193900 8882779749193900)) (N (L 78361 25007256604 78361 78361) (L 32931932851 14595394670620 32931932851 32931932851) (L 111303 8954177916565600 111303 111303) (L 32831091 22323153956 32831091 32831091))) (N (N (L 18094597 200975 51415102 18094597) (L 5263725831013024772 15418975371328 5263725831013024772 5263725831013024772) (L 25952346272 7893691427481640 25952346272 25952346272) (L 24202299617360 15350796159024 24202299617360 24202299617360)) (N (L 44906123 213313 44906123 44906123) (L 31321313929 6555171302161432 31321313929 31321313929) (L 31327621769 7190830224801844 31327621769 31327621769) (L 8671741968485542 11291505739788 8671741968485542 8671741968485542)) (N (L 39660179 209263 39660179 39660179) (L 31988468878 13215362726940 31988468878 31988468878) (L 13040393805 27699223616 13040393805 13040393805) (L 125557 13491071125540 125557 125557)) (N (L 29165431433 13426109218846 29165431433 29165431433) (L 48582295 58769436 48582295 48582295) (L 49753 15346760174604 49753 49753) (L 8954181570909370 43023396 8954181570909370 8954181570909370))) (N (N (L 10228231 215325 67229804 10228231) (L 8034429470852228 17344202864712 8034429470852228 8034429470852228) (L 5840189336935760900 26887622696 5840189336935760900 5840189336935760900) (L 118501 60931688 118501 118501)) (N (L 45423237 216397 45423237 45423237) (L 31590275755 8948395816800280 31590275755 31590275755) (L 8247326714725514 28501387316 8247326714725514 8247326714725514) (L 29153899 8174887770284044 29153899 29153899)) (N (L 11422415381 215421 11422415381 11422415381) (L 50684589 17477328719900 50684589 50684589) (L 43603 7895894745720904 43603 43603) (L 34021427925 16241460828208 34021427925 34021427925)) (N (L 8140299 13770111881256 8140299 8140299) (L 8739115545 6345027946043422 8739115545 8739115545) (L 42523 58533908 42523 42523) (L 17626208786652 31182082086 17626208786652 17626208786652))) (N (N (L 4758337233296296964 202023 4758337233296296964 4758337233296296964) (L 14103629349 17345813477460 14103629349 14103629349) (L 20746823 6556685815015468 20746823 20746823) (L 28627557 18826139656 28627557 28627557)) (N (L 81551 210263 81551 81551) (L 14641547789 8949220450527256 14641547789 14641547789) (L 31863445133 7261749530628154 31863445133 31863445133) (L 121453 11291507836948 121453 121453)) (N (L 14592728181380 13770107686936 14592728181380 14592728181380) (L 7664330277 17341499861020 7664330277 7664330277) (L 8599858840176788 33876408396 8599858840176788 8599858840176788) (L 66973427 64045172 66973427 66973427)) (N (L 10069198377858070 17477865604652 10069198377858070 10069198377858070) (L 95803 7260783699850270 95803 95803) (L 104091 32807665780 104091 104091) (L 34560932577 24742228016 34560932577 34560932577)))) (N (N (N (L 75403 222127 26354944056 75403) (L 18979 13768878748707 18979 18979) (L 21869721580574 8951420279105566 21869721580574 21869721580574) (L 49759 58545194 49759 49759)) (N (L 11278859 219445 11278859 11278859) (L 31317118629 12389920552984 31317118629 31317118629) (L 5912387943877872648 28499290156 5912387943877872648 5912387943877872648) (L 118375 6486037360566280 118375 118375)) (N (L 54870665 199017 54870665 54870665) (L 46485135 28494047256 46485135 46485135) (L 6020685853485730830 8954172816291898 6020685853485730830 6020685853485730830) (L 25166254492750 31177363476 25166254492750 25166254492750)) (N (L 9855475836790792 26894700572 9855475836790792 9855475836790792) (L 24877812373 17481623703580 24877812373 24877812373) (L 126687 15346490689544 126687 126687) (L 33355371 8315216164049956 33355371 33355371))) (N (N (L 37032581 198933 64022590 37032581) (L 23264053893 50366016 23264053893 23264053893) (L 17618138390688 6768203829113896 17618138390688 17618138390688) (L 9022690991124688 58552376 9022690991124688 9022690991124688)) (N (L 6047406603 222127 6047406603 6047406603) (L 8175442375036040 21246262296 8175442375036040 8175442375036040) (L 8177095005538440 25817022516 8177095005538440 8177095005538440) (L 27576905 34401753100 27576905 27576905)) (N (L 7400970914441363 211321 7400970914441363 7400970914441363) (L 20899323729960 15414394371100 20899323729960 20899323729960) (L 23102650357832 28504533056 23102650357832 23102650357832) (L 16807945813 34402811940 16807945813 16807945813)) (N (L 29173822089 42810398 29173822089 29173822089) (L 33065886886 66649116 33065886886 33065886886) (L 45593 55384076 45593 45593) (L 26130210416748 32792176676 26130210416748 26130210416748))) (N (N (L 43848327 210207 8599306777960516 43848327) (L 10351220159693830 14595960645708 10351220159693830 10351220159693830) (L 30791799493 27692932136 30791799493 30791799493) (L 117411 131155 117411 117411)) (N (L 14041895736452 215375 14041895736452 14041895736452) (L 31590274699 7470927055968280 31590274699 31590274699) (L 10354461197 8881879120920628 10354461197 10354461197) (L 29152811 17616918835212 29152811 29152811)) (N (L 24333593235 211867 24333593235 24333593235) (L 10774258872239122 14179318126620 10774258872239122 10774258872239122) (L 108179 8881881805275208 108179 108179) (L 17350255036628 24738036792 17350255036628 17350255036628)) (N (L 49102491 15415736567336 49102491 49102491) (L 10981929802289176 7470927861274654 10981929802289176 10981929802289176) (L 6237280849675981850 29973626916 6237280849675981850 6237280849675981850) (L 13449173917031518 23666909226 13449173917031518 13449173917031518))) (N (N (L 44372615 197931 44372615 44372615) (L 7661178377 17347405463587 7661178377 7661178377) (L 52792967 7893691964352556 52792967 52792967) (L 30726757 12116138418184 30726757 30726757)) (N (L 37558921 212315 37558921 37558921) (L 23264578189 25004373016 23264578189 23264578189) (L 29717011085 8880230658773050 29717011085 29717011085) (L 12814616116631596 15964432289812 12814616116631596 12814616116631596)) (N (L 6565383 15419375140888 6565383 6565383) (L 15717393957 14043757704220 15717393957 15717393957) (L 61017 30118821966 61017 61017) (L 126695 14319999819844 126695 126695)) (N (L 7821947101064334 13770115026996 7821947101064334 7821947101064334) (L 11056284949046298 8879264827995166 11056284949046298 11056284949046298) (L 25475669 15348108648484 25475669 25475669) (L 34560669920 26352846896 34560669920 34560669920))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0xf6817a09263d32ac8ae18f3d22248763cb371a2898f1c3a60f563c30d1a3bf0f5a3bb8ba90918b1c39e0bea2c60fb63b783b83458ecc2fa8cc63af30b8fa98ead0be4af916a21463a73538d1636663a32c08c658e7ce463938ce58e6c64e20363970a7a2ff2aba2fd8e4cd1a3b3638f1b1880d8e2cf363e063871b188158ddcc468dd63834af920d8c0cc468c0637f316a37b0c984018ddcc6648392be8c0d0be4aea3018c1cc228c1637348890b60f5630f2d98aae8c3636f213a36b487922245d6367483a3634af92b97c0cdda7c0635f1b187818d4cc5a8d4635b135a35716d8ce58d4c326833630720ba3058d3c4d61e363270f5a32642d634b2dc8c658d1cfc24ae92be8d0d16a213633f23d89858ced2aa4a9633784e8ad18cccc4a20983b20fb632f4ab91de2b4632b479a32748892b23e0519b47692aa46651df4a291dd8c8cc168c7caae2d68ad28c6e13a83263173118f2a8b28fc28c4d2a64aa92c18c3cad20d1a30b47692aa42463073118f2a8b292a64aa90c24b0a3030fb8b1e3f062ff2b4a2fb477928a42b83d53f6cd4e3f662f73e08c66847e11e4a962f30c58389432d22243262ef84883d58bad2aa42a62e73c5a2e348792224a462df213a2db42fa2d74af91698b4c3168b3cefa1e062cb3ca8f818b1c3d642fa2c34af90a58afc30e8334e333138e318aec3ba100446f01e846d8adcc3222c8ae5439c7b62df834d35ac0ea439929a4104d6735a8d662d462b33d8a2af3be8fdd8aac08e06f62a71698ce58a8d2928a7d222427629b42890d18a5cd322b78ed18a4d11a1a1628f356a23988ccd1e88c628b3458e25002c43e1ae800a11d61db10f87f2176a1d98a1cdd20568606170628305b8bf589fcd163568542365627b116a27989bcd323b0510336fa27512ec0b610f910212e8c92327846a89ba275440c43e43990ea4a6929e434910211a8c9689d627b09d873a8676277050859189ccc262ba626f86c90d1464d20a464626b87a90d1899c1be898c9ee2838bf5897c276896c08e0b6625717d85c1894c8fe013624f04f819d892c8862b188a987bd0d687b867d891c13a06362433558d9588fcb862d4623b3458d9588dcd1a366623371b8d9988bcd1a3654ddb0278dd9491d27a491622b3718e21889c3c60f0804d416d29e416622330e8fa9887d106409a181405d016006621b130857d885c3c220562134448679407d01e006620f34b8e21882e1ce1a248e72238a0a23962072218d0a2b188ad880d08649e905d281cb862ba49eb28189ea2fd512341f90a34a6912140fd03e42861ff2fa8a1d3edcdae3508dfa32a92524a692293e9cfa62f38fb549dc88e2394e9f22188ae3a7918e49a927587ecdfa19fa1f787b9255406ce5e112918240691221af526336e844649850ff43f929a46061f3416a1ef4a79115498c13e2749261862c44e862526337f925240690fe164503b40e926187ad29a43961e704f89d28618595878c44e0288d3a12a61df3538d9543bd25237f502740990ed48eccaa40e9239293c8920328a4e357890d876cdba16361d73728dce2fd61d319fa1cf439929a44444db339804e1368ce60138efe872c32a1e261c704f85ce16261c343aa1bf4a7910144ac26a1ae502f40b912986ee1b241561b722380a234e88dd422c88e0288d3a23844b711084b540dc2b640d908986cd29a43f61af3748e25004c44a00486bd289cb361e24a1b2898bca28661ab067a1a749790634829061868d05e462d27a462619f39986e5866c44e0288d3a129619749690db49e90d9864cd0601c8475863cde605c85c1862cd3639986e600984ad48cd02648c8ca9861cdfe43f929a4944e333098b823204e2b38a8cb238c618311180b612e617f4af90bd85ecd1e364617734a8fa185cce661cd8ec9262c0ae262616f15f85723488d9185ac1722fd61673b78f1e858c8564a1928a45c4da73699819857d28e856d27246861573138b8e2a98c8100ec03a0078d322384da736097a1368cda632b8da1854cc4e2ac8b822d45d2713e84e27496107314a10571bc9622528b5171adc6e71a8b51853cf6a3d98ce5852e0e2103a1470ee804d262cd4612f497f2628b2e25f4ddb2238ade34c88e5375cdda3758bf5850cb960e3613f2e5839184ed21284dd2aa47661333058ace84bc3d284ad1de4a290ad849cc0a0f48c62848d0aa847d2aa484611b26489d9845c7e20b4838d2c4cb1e2c48fc1844cc5223d899e2a08a55843cf56842c59e206610723d8a5d2a3c8f63138a8e29561033d88fe183fcc4e2a68c2a31f60fb3d58fb183dcc563be8f623fa865220660f374b9d3e1409d4583bd0be4af908d83acc4a0ec8f420fc91cb3f090ca48892cd29fc3a61ff43973798bf50e0c3962cd8381204c9222298a7e461929e472480f2048bf220360e73508dbe38f60e30c683b610360df3468d91836c79e21360d73808e0e33960d33818e1233960cf0ef8401832cc3e2d68bfe319415f055815e2fd60c710f846d) (packedGroup 6 0x21662b32baa586648879698a8c4e8ac995198ad85a989e50a57166230a68c16987ce968c36613305829e8c347972baa6123fb879665464c7312a4c542fcc4a215916a45c92be4a290be4a183ee986cb1e3c766178ba916d1e5caea961992230b8b92616842e9818da21e58b7664a479720b839e1e587b264a990236087ca7b266132baa5c72e48c4e30b842e32159271ec8855476cd8264a47971e58ede836a34645b91722e892aa4a290aa47692860f5a5c63c78f160a08d8239ba3e6649660f305a569982c8ee24f660710ba155971cc1697162ff305a2fd980c44e1d465ff02682dd97dc2ae0f565df1d4a5de1d565770aba2fd2bacaea652650b20b8ede1ec8c4a0be8b7e95da50940cc01a4829031915cc0a0e7a42f312a42d4fac6c60d483c20f1a50d4f9ceb69154aeb961992231283e63d5985a2db87b2919921e48592224a292924258aea4038c563be8fea4f9843a97d86c6937880e1158dde393864e18e878e0bc93ea571834e141852a7a053eb61687b23c88e6e8fe8fb24fa9ee63458ce597dd85a1ec990297d95c5945c2fa0d153e73d58efa3158fea312a46648492aa47690aa2db8c0a0e7a59e4fa93e6640a5c664fa5fe3918e4e94565ff64083d6971828264fa4832ac8c3692065fb20b884d97dc2fa0a6834597ac3c62698bf56fdc82e7af4aeb648a5860f9985a6fd843a9798c4a919921e488929248492aa42a87b22db8c0a0e7a5fa97da5ea2ac8ae997ecbd230d835297a5bf79619bf68ac9efa20b99512bacb8a2ba8e6e3c58ede65465eb312a46648492aa4768b6e302a5ea20ba5a264065f70c58f561f286c63ea8e6e3c5a5f33b5878197bc17a09465eb642a5c66514aeb30d83d60a08ae9979cc568ac65e32ab82822b465df02684a5976c31684f65d70c58b51974c1262e5a5cf0c58385972c17a0f465c72ab82ae3a58ad1970cb96049825e096815206f8096023897a96fcb4a0e165974a1928a96551e748891e546dd2be46d65bb108a3510d4cf568e1433f0d48b020cf62bf313841a8af65b72ee8ba20f565b31c083d596bc34696ae41a45c65a72ab8b620ab8e963058ad18f8cab28f862b72aca2b5968cc3e919a36a83648b722d8a19967c6c6959648730fa485966c8be2b8659745c8859281cab230d8eb62816593316a58f07b840d91bcb6691b64572ac8c36915658b192878983cdf9a14ba0f1961d7c6960c1ee94d657f1439f5d95ed21e488917621665774af916a49f908e2158f1e14a834d921e48691965733cd8ede953656f0bea2dd95ac29e0f562df312a2dd959c7ca8b465633c5a4fb93e92a58b6c8260be884e8b6a331957e33a45b655b308829a912a5578ee834583dc3be83da535954cf42953c832472cc4647265072dfa505952cb7e3088aae0a78e862b4a54792a8f158d1cc468d165433caa531934caae0a7a4d194fe53a1d58eaa3ae8ce594ec2d60b1804d94dcc5a0c983be10365333a2a49994bc3a6912652b2d28b461e0652730d8fb1947cc5694765232678bf5947d0128ac651b0b0804d945ceae3a88ce5944cb6e8328e968b9650f0c587ca1de87822cca4a6134838e0b2804d918cc3e3018f2a918650b42f92ba0fb8bba3f065070d1a2a23c565030ab8c163a5a2fd93fcc4e3fda2b193ed2aa4a064f7203877f18c877b1de8b4e1df63273a2a32593cd0b648892b193bcf3693ace8a3e051cb47283ed91dcefa91d64e73689ee5938c3162e2838991dcc563fca475937cbce936cbd220564d72aba4d33a18ad1933cc222df8e868e564cb3b7882a8d164c70fba2da21564c30be839e1eda3c32df8c160a7a3c192fe2d621464bb0a083d58decbd22f0a37992dd0127bc64b330fa2ee91964af049a13d92ae1364a064a704380fa01364a33a58f15927cede8c5649b30f8b6e301a2f5454d2aa45464974a08f15924ce4692263372ab8bfe8328e968cd648f8d8927d47bd2be47b8b21922ceee3bd8ce5921e36a21564832e28ae945ed17e45e647f4b291c349c91c191ec29e3a1a30d91dcf4a3f764733ad8c363ea646f0a7834591ace8a3c5643b2ac8eb690e64672db8c0a31964633f0a366319645b3fea459917cfee916cc2e32164570b48ae98d5e14e8d564531b187558d5c81620686de8d5644f3568d99912c29a0f564471a888718c0cd2212862c30f5a2c28c064430f5a2c24ae643f316a43e02e840990fcc5a8dfa2ba0ed804d90ecc362ba6437302a34990cce3619963a345a91764af922242f921e8e883ed89ccab289c642f8d282fa48983ee433d17e433642b30a8aa232064272fc8fa9908cc0a2dca34a0d1a41f485a41b4a29095905cc2e904cf563ea62df8b783ed8b5e2d64ae60cf316a0cd903cc5a8af640b31584022fc8fdd8e0e38242f64072dc8c3e0eca3b60fb64033d78f5a33963ff02382da00f81bd8fecaba3d68e698fdc1f229563f320987fd8facab28fa63ef23a8b518facc322ba63e72ac8ae98f8c8b22b863df3458e218f6c17a0f663d7)) (q (packedGroup 6 0x4aacc5a852529f2aba1314a6cc3e849528b0eca5714a1c3b298f527b2ffa31d49ccc229125263177926149bc83283a446f344846d49acc3e9195267115a255495c44289d524f13d9d2544ac44a44a498b141898948dc446871522310fa19145fcb8a84543f331283f112cc44212c4c6f30f8c6d1b0c44a1b046bf11286bd1aec44a1ae45931118591162c44616245971118595163c446163459b1118599229c88622948ab22188a922bc88622b4ad72ab8ad511ac43e11a447710f847528dcc4228d4ad32ab8ad12b2caae2b24c6b30f8c693f0cc463f043eb31283e90fdcc4a0fd4fc73118fc53efcc463ef4a3f3108a3d28ccc4228c4a3b3108a3911cc43e11c446710f8465456d17e45651fb48891f942dd22242d502349e9021421d27a421504b49e904947fd29e47f501f4a7901d461d29e46150834a79081435d29e435522f4a7925546bd27246b502b4a2902948ad28a4a1513b4a2913947cd2aa47c51ab4aa91a944dd2aa44d51f74af91f5453d2be4535167459926d482d16649351974599195474d20a47450774829075413d20a413514b49a914932ad29a32a50174a69015481d29a499506b4a6906932ad22a32a520348d8ca947fd22e32a4bbf4808bbd47ed2062ef51f747e8bbd47cd1fe2ef4b2347d8b2140ad1f22c8401b40a8019408d02200666eb3b7a54f3d083b295366e735184bf11084bd0fbcc4a0fb66bf2dc8c6330f8c618f8cb8630ca3e13f2cc463f2659b30da5993f6cc563f6642b313a429996cb96996645f315a45d916cc4e916620701da205440c446440617334da171867c45a867618b1cda189840cc5684044af11384ad12ac44e12a48d722388d5238c88e2384e6b2ae8e6909fcabe09f44a311384a1129c44e129449f113849d322cc4e3224c873138c85320cc4e3204c7f3138c7d2bccab22bc4ae72ac8ae52bbcab22bb49af22589ad236c88e23648df22388dd295cc522954c8f3138c8d243c89224345c311585c1296cc522964a533148a51297cc522974a633148a613facc563fa4fe33158fe11b9c45a1b9440b31684090ffcc5a0ff440731684053f7cc563f74fe73158fe58fecb8e9af4eef3bba3f98a1c4568a1618f115a18d83fcb8e83f60e3316a0e19b8c30a0e1440f316840d9b7c8fa2d466db23d8a9226164070bea4059b5cf9a28666d32a78979467cc063ca8ede467659b2ac8eae9664fdb3bd8fd9987c2a29874ae33608ae19b3cc5223d8b519b2c70e1c49f5d9b1d15243066c30e283920b0a4a58aecc5a8ae521f3a6921d9afcc4e30a8a9a32066bb0c5a1419adcc2290d66b3308a3c59abce9a9ab51b348891b1487caae308921d9a8d1e64ac64370e783d58d2cd22366632f3ca8c223e062f730fa2f5487cf820aba32d468cc563d88fdd427d19a24c509730fa34a4879216488928a4a49096997509b30fa4352b8cab20378b7e1eea6a22c78b160d3909a427927248891a24a4893a3c8889a39b8ae1076c1da078804d934cb7e308a4d1997cb7e1ee80de360a65d890c97e25e8d1a89066af308a575319cc3e319519f2db919d9aacf3692666a78ef833d95cc2fa95c66a32ac8b7e1ee8d829a78f1e2c6928e4a4927248891a2427893a0cf889a0a08ae59a7cb7e1ee80de360834e8a88f1d9a1c6c61d3643b3b78f2a3088e8a46752a73b78f2a3088b623a1919f3c592824aa92a63e050ab4a08f0d2bac7ca0b4a4e11e5d0aa2ba99221e5985a1ec991a90e994a2e38b82467666b31282fa0fb6663305829e8f1643b6168796648a6862ba90aa64687b2315994a5718c2e3fba45e9988c7d42acaea9a1879642a9859467d5c664fa66a64a50ab3028c3e3d28c5664695c690e8b6e9198b3248492164aa928a42a919e8f1829e64f8fea2e18e5264a99360378d829a5ca72982643b3028c3e571a46648492aa42aa52e8f199020a0829e90e993d2bae68664887969a58b922ba99499a6d21e48891761ec88598c0c44e8c0669764887969a18aea315994a10ba45d2bad85a1ec8c566468c3e919921e488917621388265f1830e1048ae9998c4222a997c699899299a4c2828f96687648985a1eca6859a3c2820e26687648a68693299518b5e2d6212668b3608f1d9a1c7966464f533d48f4e33966832a28a1199fcbd22fc8fb199ed28a4674acf2ab829e8f1a12a2b3667703787ae9996673907833d99bd2268f190bb45f90b999ac0de999cc160a7833e8eea3c5963cc5a2f4a58d998cb7a03782fa0d3a0ee8cc665f986834d996c30e10481260e166571eca4cb3118f4293266533c7927e4aed2be31192ba3f0512749e9125993cc0a3d0a64b0e988328dde3762c08afe47266473be8c5638d8fe9990cf4a8abcc568ab663f2db8f4220ca37598ec30e104a6358fdcc5a23d8a928fd66373168ae9100cc5a10066333d2a6254f9cb8a4f96627316a2ad961c1b201362b32ab8acd2bac1ee10247971e5a5866488aea616a2b23fba626654662f2b8a3e222f8e2598ac29a96be5ae) (packedGroup 6 0xa0469c3227a2b1a6fe6a28b269bb3c5a2e38b88c61a6dcb7e48aa41a3c78b1e0d169b337ca0a9a6bc14216269ab7ac86fe79a69a71678619a68c6a618b699f2d88e86304a811a66cb8e32169973a58e8a5906563958a4eda64e1be445698f0e98c220f6698b2dba89590dcc0a90d693f302a93e49a65db04b87d697669871cc857102cc0b264f69830a6a115a5fd03a37f69730e983d98c4cf2a20ca7228c48fc1a5ac6c693740b3648843602c65533b782fa0e7a55102cc0b2571613b4a195b50bbe13a96942e30bb80260b869579f48ce556fc29e84540b35b2829e3059922652a0ca484a2ea84da5a664080b2a55a97102cd9225b295bea5aa97e652a0ca484a13696999021f0829e3058ad239ba2b23429216906a2ea4838ede2ab97c60be80b21eea115a5fe96a648a476654697b3a18f15a5dcc16a4fa0c9a5ce3c6646696ba5a96c9a5bce863e0696b571994a653a0ca84ea4d1a59c7cea3464f71f0a4f5a58c3a6933695f0a687aa845635b3aca35926fc69a88640b330f992291d834247b806224580b203a904646188a626fa43697f97ad26fcc3ea57a4365ec83a63d089bda57e4365f249bf0f489be47d695b3458fa5a55c7c294d86c61de864a20369533ca921da53ccaa460620f374a20da4ec29e305a939a52e6b2a51e12242669430a78c16426a93f484a2ea90d693b8bb9099a4dc7aa94469332258bf5a05ce8aa05692f34d8ebda4ac7da15f69272b2889a28569232ff8c61a47e3828326087227a085a46ce523f96917130a1ca1de86da013691316ca90f134804da42cb36a41cb328d769030ef835197fc6c60d487561d4827297f68ff02484ada3ecede3c568f71a6a8f31308575363cd8a3638ce5a3bc4c615c68eb18c887193dc6c693d8871a39d20246488a5a38c6c6a37cf6220568db86888a5a35ce523fa68d31a68871a33e33a3048f81a03c3b2a0368cb1439ff956fe8ca56f8b7264e68cb2d98b5a5704e4b46590e1390ce4a3908ce5a31cd2a23768c30e783eda2fc90e2d468bb0ab9e4992acaca92a8f0da2dcf3647d687f1e4a87da2cd02a4b168af3a2a0b5a2acd1a837a8a73318ec1a28cd32235515b1ff915a4ad689f2698a21a26e436a25e12231968934a4a88f8f38c65a22ce623b0688748a8f15a20cf623fa687f0358391a1ec3160e4687723d8a519aec12e1f5a6b9a1cd2129d6e2ea8cea759a1bcbb2277686b2279ec1a19c99247d686302588d9a17cb4e0e2685b0258d32238685723ba6fd9dacbfe2d68a76227a7699dbe76e2b468532388d2a287684f9fe8fb143bccaa43b684b36d91f5a11c4c603468430488381a0fcdee288683b0488391a0dc6de39a683334e9275a0bcb4e0e4521b4709219a0aca6e9bf68273718e25a08c89a39ba3d1a07cfee98c681b8ba83d1a05c7aa3c568139518ad1a03c83299a680b02588dd91fca3291f8fbda01e3a2160680384d8ad19ffcb4e10062cf0c9a2cd9fecbea28867f73be8fe99fccb163c567ef46b90b19fac0360b665e339ba5e19cdcb720a8a7359f9c7aa0d1a7e32c78f159f7c7c69c549db307a2ea46a83d22ed89d99f6e5a63a5a5459f5e0d62688a119f4cef21b38e699f3cbba3f067cb16c88192c8cb22856893d9f1c7aa3a582a294162c72e0a2c59efcb7e9ef67c33ca8c223a1a32a93467bf1eaa4399eecf2a3b78fbd9edc3be10367b300f82d99d2c31e9d267af3d0a7ab3b78fc19a4ce6e9a467a723d8a559e8cf4a403679f227a7819e6c9a628564633b7a4619e5c8ee28d67933498e219e3c15206f62570caa2559e2c1f629666d78f888b29b5612f308829e84ba4d19e1c2fa0e783e99e0cbfe3a1a0ca9dfe13a2b2677b3028c660e7a777483a17e0fa67738d98c659dbe1364848c659cdcbfe3a5a7359dae2b284d9212318509f303889e427a2b19d9c31a01367633b7a75f3ca8fc19d6e5b63e0675705e869e092675303583419d3ceb62bc674b1b2827d9d1cd32237674305e81c2093673f92a8ac93b4c99e2944ec73b48cb63b164972d98e863048ad28c3a1362c7a4959cee1ee8316737318a13a2b4519b46689359cccaf286d875d95dcc1e0a7a46e227a5759cbd03248066433fba6419cacfee979672734788dd986e41a48a8b7e986a46d9c8cc228e2630b2df829e934a30a0d0671f08381124aa671b13086699c5c4c21e261cb132a1c99c4c3c694e670f05681bd41fe52a25e5017405907d9c2cdde17067070288d3a12b67033d28fdd9bfc99228c66fb1cc853e1e166f735c85819afcc0a9af66f3130a6ef1b187799b0e3d28f982d6237663f2758bb23e1662f02788dd98ac99e29565778c2a2b195cc4c21de6467122848649d643f437906206864230a0a3e98e8c0820228ae58e5c32a0308b518c7c2822bb62c73098c7d89dc09a2bb62570c7804d879cb8a9b061c72aca62d864c79a98a614b340a1e5204c8862046133305a575849c32690f611730fa42183acc4a8b15d27305a3954afcc3e8e84e9f3428e9d))) (q (q (packedGroup 6 0x7118cfa11a90d287a86466e586426219c216e8c0b612f44bb1719ba207084ba1909c321849b6d70cebe636e9c316e8ebf2afe86466e86bfb18486466d85b8b73686126e26bf772c86126e06bf31718dee36e8642191abe5afbc81e72d85c61ba8c523158d4eaf88e56190864636aabe67129c226e58d0602d846a434abeb87a84b1af9db9a05084ba1649c324418d064368469af8cd4e3148c563718e55af7c7ca0e46bdb35284bdadfc142ae568f336fab919b9ce0a3395b9f1f1a8f1207c81e702588702da6e5207c81e17f9b81620c7c21e2481f2079b815e5c39e30283d15e4c38e10e481f1829c626f5847a314ab7e20797925e58ede49babce08c81b608098826e78a6e62157973148c56630823206d8202af698b95e4cc52316979608c81b60809792af6ca6e6e7481fadf847a3158c4e6378ede3168c4e5e78c566378bde2f6926e2076bd72db8c6da48cb5aa48481f2079889af3cbde2f6881f1b1881dadfdbd60889bd670fab7e185abcdaf4e1b28846bcf2108142171ab9236e9cb1adfc61611e84921238c4e3168bc22ca823206d843aaf387421cfa3e649d9cb26d29caa72e9ca26eb80aa271ab7daf3cb3a2d08b2a0e382d2a78897a72c9b4a72a9ca224889c662a6bcb12fabc7361abc348290f9aefc142ae4eb9219e6bbb01a8465706dc1a7249c561449c01aedcb923215c771c19f7d706dc1a71d851a6ff5c1b14285267066bb301b88a68688191aebc5caaeac05e8316ba7341ab9e8658dfda9fcd42a9f6ba304fab95a9fccfaa9fab9f01aa0c5ae6c95e86d6b9736f8682ae4e9921646b8b02dab89ae3c68287c8195ae2cd46ae1c68287384bdae0cc923278dfdadfc05a248a206adec0eaaddd1964146b7304f8591808c29a1e8a11552fcb9210ba42952ed4be52e804d7d8cb9210c83897d6c41e8df5e2f1a8842a21b5e137849e2e7d886fa8085e27331a0dd6b3eb726a88a726b35e137849e261c19f59784c6ee1bc9e11adcca6e29d9aa9adbcdc63876b6b2328a11ad9c966347808a2386b6309c81620136ac72daaac5ad7cb6a31b4fb733b8fb5ad6cb8a04382ce0e16b57302a36e3196b5376a9f4617ba009ad3c08a34789662376b4b3748d2e1808e25ad1c5fe02481bd74bc602ab65d1b34a8d323e95d17746851213e852a7455d1b746851e13b9d2dab9eb468045d1bab99d19ad1df821789dd9ad0dfd67dd85ca8016b3f7dd9dce178a005acec9122296b3730e8e0e3eb6b334769859acbc08204c5dcb7dc85d67726af7acbaaf676885da7626af7177aaf5acbddd27de85d67f66b2b34b8fa5ac9c02200f82ddac8c7daa346b1f010802e06f6b1b3ac8751ac5c3ca2fd6b1334b84a5ac3d4fa5288a765316b0b1fc9fe1ac1c4161006b032a18c7dabfc4329166afb34d84a1a56e95a3656af717b9f39abcc092127617730d8eae85da3d1abbd092abae2ea0f35f8f0e9a131764df5276485ea7e362e38b88f1d041c11a041804dab9c5067c96ae3a51a52dab7c5521276a572dcaa558dcce6e44fc71e8dc913dab6cd2e1286ad702382e9ab4cc1e06283dd0f8cc262e08c850f3c3ce2e983e1ab3cb6e3196acb3008c61405ce6e8f8488b0268af10fdc09a0288ae50ebccbe00a8ce20b68ec28f943ab016a66a0fd8bae0e783ae0ea80aa40a82ba2229015ab1cc06318681ba0690c1ab0cb7e0d16abf3498ec1aade3d2aada3e5aaee3e68f48276aadc09e0b66ab32f38bd22066aaf167861d923cf2a3c5a48e3ef6aab2fb840d8adcb868ad6aa72e18985aa8c08e0258ae5aa7c0fe0798249aa6ea6e8516a971318659851c1da0c8ea6e10284060c8a145aa4e48a3f96a8f077aa8b079804daa1c11203f804da72c092a7264939008fe33f7a4923f86a832dc8c65a9fcd8648290e198dc41e98d6a7b2cd8b4a2606a772a7897d241c2fa56f41eb24181ea2956a737ac9df61be9e699b1e6c61ff6a6f0ed831a100676f2ffa76da9ace4a2296a670bea981a98cd8603aaa5f4139249a96d2124266a570a68c0a955e55694b6a5329b8a3b2648a39a93ce6e94167db2d8a7d9a92cb629406a1b0a8aa19a91c59e2036a430a69df5a8fc29e77d67670c8a765a8acc2aa8a561f2d88b7658767ff0ab9e05902cff69ff8c862cc8b369026a3b2a598299ffcbd22f3a7fe3f765473a1a545a8dcb8e2a98c8d2c8cc4223b8b21a8cc39e99a6a2f48a8f1da8acaa232265479518ac9a89ccd23896a2326b8bf5a87ce8a9aa6a1b304a30d8cae32a2b46a171708652a84cf5e3fa6a0f436905da82cdf23e165633a2a561a81ce8a46769ff3a28e8666a69fba7eaa02a7f9fbda80c5ca1789da1a7fc5d676a69fb7d1a9efa7b9f39a7dc5ca1799fd9a7cc5da80269ef1739d89a7ac09aa79cd3612b69db2dba9d98edc2fa8eda669a78c09e49d69df2e88c65a76cb622df9639a75cc0e2b44d573558d522d4695b346a959a74c446172846da73e0b680d86fe7e069aba6a9eeda72cd2e18584ada67cedea6769c73a58c0e) (packedGroup 6 0x7159c8211a8b3e2d099225e39b9a1e2878e1c9881e19b9b4a70281fe1759b81207c58670b9c0a72c84ee2075b9b7208bde2f68586206864218f9b9a6789cb63148c567339caa69d5ccf31688326035c572cf8b42137869a7155cab28b9bd60919ca972ec7322055cb370f85da72c5caf02dab85262c4422625b4b6d29c0a13a9c2d6cec50e6ce5ca311585c2335804d723c5ca7025c8772c9c621799c09720c84271fdb667325c736d98fad402d00a7325c67024ab11715e7161f1978d4dbd36e7195c2b3489c0f02484a5700c82e20996056ffdc521759b916e5db964415b373138c5a6cd5bb336f858d6e9db826e99c096ebc51217898596e9c5e27185b7b0eca6696d3cc4e3169b4d6ddcd226dd57933138b423168b2a5e45b771589b5702184a56d3c12210e5b4703a9b4341390dd6cfcd9a61fccc2389500b2f68bc23ec900959bd06a07454bb173aba1402cc56313900911ac69611a53972f78bda84244bb168804d11ac4ba1f084ba11a84de4e59c1a6fe8d5a50e886e88e822218b543b50e94ba6ff85166d054bb148850a6cf543b7159c021439b454e5c4ba123849262084d22cf8b421e086ce1b293961cc873621c943a71884d621b846a3158c4e52e9ba63ff54bb1378c523158cd63658e566d5820e199543b11385a616885fe18084da2238bc22f58a226eb9b8272e9cb252e9ca112ec4ba6f5536f720850a70353370d8843912ec4ba1f29ce112edce211a84ba1ec9c7d12ecb3a2d08c5a2ca84ba4da936e4cd838e0af987e13481e60345337316936e4da8bde0d7a74a59b44bb11a84ba6dd9b7a718846a2cf8b424cd845a1b29c821e2850a14884d27039b4e4e587361cc987ead9946a7349bb22b19ccd4cdcb3e3158c4e2d08b2a1e184521349c2a0e382be61f933650e9492993947170acb422cf878613484522f78c563138bc22ca835e9d2987e50e949251c92862238bfe2b994696dedc6271f852672b5b77167abcd12ecbde2f6a10a3138c5a6dd84ba6cdc7ca6cd5b776dd9c2a6de5c6b168a90d70acb3e2d09ba670a87421cb8eb23a9878e11484d6339a0d2169861d70acbda3158c4e2f09c174038fa96e9cbda2cf8b422f0878a1e0845213586ce8348fb21cd8eb28a9861d6decc563139006732587f2f78bd63138b423168b2a10e966e0e382ca01385a207781a605d566f2f78bd6088987d55ccc5a59b980655c829e6e95b773158c5a50e949220c936d6dadb6a6de850a71c89ca6dd5b7b6de89ca7235b6b6da89ca7055c132ce8b3e2d08b2a7049c6a1429c85709d0d286c91016fedbfa7159bfe1399c256fee3866fe850a70a638713c84e27005263340926152ecac627494b98a6cdba16446bb1aea29a11d5c93732886a6f558832cf8b426205b57724a3866d55c9314a852272469e336b8dfd992ca2e8396387149852a6d15ce33138c5a10e5cd72f78bda8e15c23488a29a44a535f02a80e111ac46a05e9c221a4935e186847a124848e1138bda2f7a10a21085c67189c9a70f87c204f8bde2f5ab9236a9ce207781754d7d35e72653972f08b2a1cc87368f9535f16885a62f68bde708a10a1a4846a05e9cd64d7a64a18b535f708869273587c221c84562cf8c563138b4231693964d7a9e14e5d396708869273587c221c84562cf8c563138b4220c93daa78539770886922f68bde8429cd61f088721158b3e3158c4e2d09396a78c7821e286ce135a0d23ff664b1159c2212384921f09ce32cf8b42316a64aa78935e73869e32cf8c562d088324f69ce1992cb3e2d09396738c7821b286ce1365cd7708869211e87da21b9cd6192820e15c5cd711a9c221a487da11e817aa6884c215dabe219a5c237089cd61a39c9a1f184b9735cbde2f69c9a842978d712e26a37e44bb12e9c61708d8a2708846a17186ea3138c5a1a39c4a735843a0489cdb1308571735cc4e3169c4f1f88439712dbbe6f1a1eeaee5c47193878d710ea0e0635c23708abce1679c2170cd0620635c2311e978e726587f083a4a616881755e3cc56316987e3158c5a708978e20c98a5708cc56316882620a97a96eac67e4469b9740984b56e3ce5e44986bd6e2cc223cda6496e1c0aeaf65b7305085916dbc0ae12f5b673158c4e403481faf89cad12ec84671f446b1ba881e12e846a6e05b6336f859111ac46a17186816d6cd423615b3710e9bd511ac43e171911a44490da86c846e119846a001805e01c8cea3258cfa3438d066cd86061649c426ea9c4e2828adea785b376d69cd937ec0b6af644bb20786ea12e9c6217d9b36434a1ea18c86366db9b6202d84b112edc6220786ea37e84b96cdc43e171846e119846a017807233e8d0e3419b8a6d686126e19b366d99b966e34dfb1718dfa6dc90d211a8d06afd587f61f978a6edc82e6255b5b6d69bb67389cd66e5cadead95b7336fa1ea86c91021649b9a003863eaf69c2d37ec6921719b721849c4a3418dae11a90e240e8dfa3158c4e3dc900a71444bb20785c61baabee72d84ba)) (q (packedGroup 6 0x4686ca33dc8ec6b219f2126ee33a84d8c1a2d88e862b289ba03d677f29d889e9df8c61b27eb064936c9b34d8ec1b25c80e1d8865da84eb6ea848e1db23cbf6375ac8d85acc563d8a16a2066c9337c8f7db23ce5226b6c8b1ee87aa61c69c71eaa9c5b21ce863a299ad9ccc99258d4f7b9cca3e526ec9ba3de67332e1a731250cd822506c83113874d26fc7ce26f6c7f2df834e3c780d635c857db1ec5b616c84d9b1dcfb2871cb868716c73300aa81907e516907aa81b1bcdee39b8fb19c5cb322cda715b1ae3a20e164fb93e8f11576c79e1ed95d9b19c2fa9536c63213a2de45b8bba8cea4e9a71e9c62c7a61d859c82e9318b028596c5f8e78fe9b11ec467ae634320ba342b15e17e8d8ac55b16c82e8b78bba8d1686f2e8a86d8d0c7b68d0661f303a61d931cede20b8856931916a2ee92b9b15c82eb14e7aa2eea6698b5e2d6a4360ef20982fa6dea0ee4396c4f85fa3620fc8bba9ea6c4b2df87b63c76c478108c7a81467033fba701b10e4fa3de59836608e8a3a19975660d9823a59a81b0fc68e130a2561688659b0ec7c611e857181de0767f687f280b6c371708cb212b6c332248ab62d46c2f5cd8d825a96c2b3158ab230d8f4a0576c2706981ae01366e32e282c29b86467a9ea466160673f2d8a73db08e23a345987db07c6423fa6c0307984d2b006c1b18c8789b05c6d2b04c30a09f685f2cca85db03c3120346c0b11684521e15cb70c59cb60e46c077ffa00e2b19e1d96fcb2e96f6c0323f80d172cc82e20a97cd706c12672c9c19affc98625e8d1e49d64a32d8a4a103dcaae30391f103cc0f200080f5af7c316af74f133c48afe3c8673f9cf8f21a2dc3b2a2d6bfb0c581221f58391afdcefaafcc3161f5a715afbc7e2a1063173b7882e8c567a72a4a7a585dcf4a3f78fe22cca175af9cdf25f16547306889e95169c72df82a2a716be310284062cd8bd23206bcf0c98409aebcc1a3a1889e8e2a6a22b26ba707d8e52297615f8f987fa39b889a3c8a15e24c6ba32a58c822cb8b362958bee0ff69c3303a9c1aa7c69eaa76b9317baba5ae2c4faae2648f3b7a48da86ce9aa866a17059aa159e7cb6a9e7509f2d7909d620cdd26206b87173ab71ad1cd1a8776b13143abad71dc70e71d69f3172a9f1a7bea02a7b67832d6a7818c1c39e8c16b07353a239ac0cc2aac06aff0c3ab05ab7c15aad169eb021aadd587cb7e587690b1f0a90911bc43e11b63830c3a3811fecb821fe69772e4aafd902c42690269371d2a9e9966cb86966690f3d0882a9ea68ef3d5a4719abc6d63bb65d71ad8806161862591ecc2291e5f631f483167d85fd32d89fd190bc2aea5d5bfb3ca882e8dd51571ff915645490ca4b09bf95e3c6c612284865e3638710c83e18e0c416833623f2aca23d8d7ca7223b8a318cae17e3128f368cc83b22c391f588dcefa8d760870c5812e45f494f030894e2435fd39ab8bba4875dcb0ef8c5a3d58c3a2fd5d270ef83fd738c4120c383928aea4a56d3ca926d35cd73fe83e1734c6a20975c5722388923328cba2e19c55733c6a221b5cb72cc878572adcaa5018e8650a5cb33328cba3655cab3a58e8a53b5c9b3a6a329724cb82309a3d1723c8962248a9607d8a5571ec88e2258c2a2a88a11718c88e2248cca32e8b8e2a99c5725d897a713c12a3655c3f2238cde32e8b8a2b9a3d20b48ec170bc5521295b3b07080d6092524f7459b3a4939f321439d39706c88e2248b962605c137729fd1702c69221c5bfb0ec9bc720c8fc26f0cb1e0fb5bbf1ab88816e6cf563eb5b833158ab62249b6b3bea5d56d7cf562fd5b4f22388920498b9625e5b4b29aa0856cedd167519f4a13a9f996cdc55670a590f9afa12294b588317e8e25499c5e617685ee7fb9fca76e815a49957931edaac15e3c77a13284ce889a14e205543b11e87514dbcedea4d47fb3098ae51fdc7fa2ee87f53e2cb667494f7f3df8ba23e2500b2e4a45d2f0c7c221b4b3f31aa3820fc481f2e88bba90b446b2cf846a2f0881e61684c2620481f2079ba6721900a2f5dc627239c3d2f0cb3e2078bc21f09bf92f0cbd62078bc22cf943a219936d2f5c81e2f08bd54dbdbbe6ce9bc52f5dc1e6d7850e71e4bc32cf87c202f978e1378b3e207846a3158c5a7068d5a735886e088a28e2f0ab4e7048bd625b9b6a64399325ee88324db4bd788d875e0d7ab2d2f0cbd62f0823e287578f2cf881e6e99c861f0943a70681feaf89cd68a18665239c09634a88e52cfc81e7188b3e702881e11a9c826488b3e6e985ca7219c3e402dcd68a14b4303fa8ed2cfcc4e316900a6f59c4e4029bd62cf9b4e5e44b3f40287322cf8b4255cc4c21e1500b6cd846a4029572129500b34b8d36402557302680865e49bd5207dc9a720881e55c8c566a655732079c822f78bda55c86322069cce67855735e3881e7208b3e3138b423168bc22ca878a1e387ca1ca872e8f9843a55c578f2079c8220c9cd6678481f207988218c9bc221a9c51207dc922f78bda161881a) (packedGroup 6 0x5e06f17bc5ae4fb9399c5bcdc9d224c6e4fbbdaf365deaf3e6b2615f85790ae92e5acb0f8884240054ab0e78b821e7a0da8b7916e45c8b1e8ba922a3c5ae4e0f554a71e794aa529af326b26f3f3bea882394aef638c8efaa20af3a38d839e2998c262e0879e3079ac26c18b7623ba6fe46e91be8baa8220f58d820a0829a638aeb65956f3b309a155bcdc79e5dc94fe540a8866cbaf333a48b02b9a6f2f2099ed9bc9ef16bc96f2b210af2740199cebc8c82e7be6f17317a887210a51d6fbcda27c49ab236098c93a4cc1e0e7879e3b7882ea21ae6a836a34639e8e920c0830645a916e45c8f3e8d8a2ea48a8fca0f583da3c78d420a9af156fadbee6fa83163be8386a208b528e58d5e394890dbc7c7d6bc6cda2b0b9f11bc5c1829cb61332d88e9684c6f138ef9791bc3c89a25f6f070a795e5bbdeef6bc199adbc2cede20b8f2a8d16f07bc18ec63a29eedbc1db1abbdeef6bc0ce86bbfcec67bb6ef7bbd8e966716efb167aab1bbdd9c62d8977a84cc39e84c6ef3209884dbbbc8268366eeb1ec879e61d6ee72099965bb8da1e66bac86baa6edf3bead5dbb6d97e1e998a1b84ee12bb36ed7227aecd858c82e8586ed3693acc662859936648d8261caeaa623599367eaeaa9579991bb3cb623038ac9ba4ee922fd6ecb3949afd858cede9318b0285866df3bfa6ddbb1e3a20e36ec33bea881bafcd2a2356ebb0c587d60e36e87070ae85a21c82e3b7ac5a2138b02a219171886c7d68866eb71f5a841a82cc1aa826eb3306a389babceb23a98ce5baac79e0ec8826ba8aea72c0a2ddba8c8260ec879e836a2dea28917192acb6292a6e9f3b783b220c8f42b71a7aa4b092c6454922a3c386f61ff6e9b409905dba5c79e932654f3b7a90e95392c62c0a885b9ee1b6b9e88dd858e1623c5655f209a38a957884dba4cf6285a881a379cde626b4a8f0ec88268e292a285fa32a2638a8e0fc6e8f20ba761a28d22a9f85eff29a9efea289f0d278ee4a2786e8b070817a035ae8719c8249b7acb8289c6c87b7aac866716e83124861d894c8928946e7f2469029b9ecd2a1876ddb3a2add9b9dc7c69bc6e731f1a1c9b9bcb82aa8ad9db9acedeb166e674169045a08d22a99e8f22a0889318a8e2a243967cf1ed8b7e3b7882e9f36e6313087c615c6e5f46e91c68ce90ce93a8bba0fa6e5b1a399216e7c68e6e76e571a3ac39b94ca9607a6e4f0a08e6e89c4a8f0708a8db92c89a39b9c91b91ca9638c5c9b0a89c99b90c5ca7e0595b656a6ea6616e3f40083e167acf2a3cd99e9b8ecd163646e371f1847a1aa8b4103dc99203d4d6b26280ae35a6e333eca7d28346c3b130ac39b8bc6762166e2b3ac8ea68e76e274048fddb88ceae8f943ab1ed82fa2df8c4a3b7882e3ca8fc2b1492c64b3927e42390ca3c590e60d18e860ea6c5385fa362b146e1f130869e1966e1b2a4a105afac0f202babea4106e179ba9a91b84d1c24784bbf264ae0e49f8f162c58b0a28c91c22ef6e0f26491b647d8b069bf6e0bb8299de20b9a31b82c82620c9a91b81ccbeb80cce23b06dff024acf1a29ccaea296dfb1eda2d9b7dc79e1ea9611b7cdf5e80786fa78a515b456a389b7bccba3378ec1b7aec863a59b19b79ccba3328d91b78cd563646ddf1f4886db76ce8666d6dd732f8cce3656dd32d8a811b73c3161e269ffa7f9f21b72c78a1de8ef21b96833028a831b71cede3d08832994695b3f6a959b70c73eb6fc09a12a67cf3c5927e85fa3629f3a669b6ec96e3686db7026a911b6cccb232d8f6db6bc2761b96dab3bf8ef28346da732f8cda3896da386d9c91b67cb8289ca7461fe6d9b8958b51b65cf5620548ff23fa23da89ccb6a896d9337485c1b63c44e1158619b62c582363aca5136c45a1b684d9b61e3629ea6d833ad8f79b29c58215c8d5a8374c873fdaca63216d7f161ad7b1ad8805a68c47aa686727256a725b5dc4d21e36d7309d8815b5bcb629356d6b1a6886db59c7ba56c6d6334b84a9b57ce52a206d5b186ad573748e1db54cede0bea69db53cdf26546d4b2cc8b361e06d470bea505131c4c615e6d4332c8cd23b06d0fb43aabdb4fc2fa1ea8ede9416d3b3fda2adb4dc61638a6d332d88b7e58f6d2f34d860a7036cebb3a95e21e995a1b4ac4c2b49c77a1e2831e1b96d2334c809649d6d1f3be8fe5b46cb2a2fd6d17399ac99b44cd2634a8af1b43ccb63348e1db42c69221b68b7312a8b56abcb622dd9aadb41ce8ab2a6d030358259b3fca6eab2691334b84ad26dc9b647d53d711593d6a446cfb16a8819b3dcdee1896cf334d84a9b3bc79221c6ceb1ea87ba61b6ce739b86b61d56ce33d28fadb37c59e1996cdb61ba69e6626cd73b7ac657b1c34e24b9ec5b34cc5223da23db33c59e1976ccb1f3a571b31cd82303889e9cf6cc33b7a69d8b9ce8a8b96cbf2db8c023a5a77db2ee11e8e262e73b7a2e5b2dc48e18b4a272cc8a25b2cc8329eb5c6b19a9c6a1995b9f11e9b9db2bca6e69b6cab2db8c66485922a906a7e5b29cb32)))) (q (q (q (packedGroup 6 0x2e086ea89cae6e3ae874275daa1279a9eb277d818a7089ee96b6cc220e78c4a8b7884e2c3916a45b91728baa33a4a4922a0f6a7e23ddae492b5c18220995fe38c8aa67ae8efaa2086c63098b822b587460b5a8e2203a6c20f184561938cba668e2561e34ad73098b8289c8ae6b678eba3aa888e0eac02a8e741836b683aa2b58182bca54032db882e3b782fab15881e2e9d20e2e991c9060c1826b683aa6688ad62108c2a5009ade57a54036b683aa2108ad6b8f99b267387b60beac56423a46e5bb43ab6b68ad6210af42ba392ce8f39402401af4a0ea8ec6a7f43abba392ce8f3af4a50283aa57892c28baaf0a1e4a4e25b982829ad6f4b2dbaee1500ef426b68ad60608842500af4a30a9addbd2cb92ba392c28baaf0a1e483160e282829ad96ddbd1cc12b5b54036b68ad6210ae3e5008e868c1a7ce54f540350083aa5776f432b59ada6726f3f0e7ae870f683ea216817aba16a773608f116bdc8b2049aa756b6cad62109ada7a75adf400abb56b6cad6210ae3e6b79ada52f9af68d09b2284c97816bdd64284c95596b6dade2108ad6b8f879e0609ada6bd8ede928928284da5a65d25adf2108ad66b7af27400aa296b7c8422b5ae3e060879ebc2974e7f49adda49cc122aba38a4a892b2a2d91e6263a925bc8c8b22e1a2520408979bc7daa236098b56fac7b68ed4ad72b59bea6716e5f0a0a93d6facad66faae5dbc6ebf6617668f0e783ee0f582f29a3663f61995da2e2abf96fadbeaa214a872a18c816fadbea3d88e6e3bea836a208ad6060a63e66743af01183ad98fce6e509941eb21a39e6fbc8ca7245beb2b596ea0e781822b5a63e6678b762449ed23b19bea579a4ce66b5beb0e78b92afd9bea6fb82828bf663f2b5a63e8fe998d98fcad6060999d37ac9a216d8de92e9cba63194ad72b5a63dbc5cbea2f3a3e222ca88a3498a11bbdcf269266ee33018c65a86cc06a6ecb6ea6e5f0f45c922a3c44bbf3a58f112b5cbbe0608ad652f9aed2b5cbbe1e781826bba3fa2a88e323b1961e6c696566b082a2945909240fa1364a5ac867c38ad62478f112efc1823a2aeaa2efaa1a52f9a09bb7c2a29256a1b2ef8e8abaa81826828e8abaa879e57f82faa86aee27b4caa238c4bbf0608bbebb78ec6bbd8e8a1e7af167b46d773bead75bc5d7468feaf1dbbdc79ebb78bbe55597620beaa19b18ce8a1e7884e45c922a9f8ac622e9a2dd9f8cb029f86edf38c8aa22ef81825d14bbf1e781827f488f22ef8ec6bb7963d0a9c2a68b76edf3a2879e7b487d66fba3fa6b56ea73158efa0c5a8822908b51ba2ce529fd4bbf1e78e8a0e788f23088e322a8962e38c8a96309a1562a88b822ac8c563be8316a208b52ad68d5eb67890e0a080ce0f5878e42b86b644e871d060c1822efae5fbcb9965b93c7b69456e4b30691f62708f85a8bcb1ea8b663f210a4b589bc842b8959932b9a26e8f94bbf210a4b6060aef638c8aa62ef977a3a2aeaa5c34bbf060aef61e7839e3078bbe68d8826ba994a92efc79e7ae8c1e0608e8a23caeaa7bba8a68379ee666487d657f4afb27083d9060cbbe210aef6b8f8afa0608c1a98f96e62db8c66483a362ba396f198fcbbe210aef6b8f90062be81820e78c1a98f9bfa672663fbc899c12efcbbe2be96e94a4d1aa8ce9292b928f7d2efcafa060aef62efa885857c2fa0fa4bbf0e78c1a3128e322e08a662ef8e6e89c9c920a0889a0f590a642c90ba46b92b64a48f763bea88238dae0ebb799a54a4cc1a98f4bbf2e08bbe1ec87b64a4542393c83d94a4e15e5794bbf38c8aa62a58a660e78c1a3128efaa208e36b9382fa2df8bbe3c4927e4a092924a5a17e8baa29e45e941b0fa83da439ae8a2164bbf3069422663941a6698d8235f8d7623b8bbe9bf8f323cb91ba47192328ba917a44683da216818a1a06e4f38c8aa62e08c1a26ca8a23c492828ba83d60a0ad9e5798316ad668a366395e6360a15fafe98716b2c4c21fa4afb2beaef62109aca7a7d0067bc51db2dd8c262e0a8228574afb060879ebbd8efaa20a8862be839e23caf3a3948e8a1e79e9e4a08f1245b885a46e8e322998efaa208e369fc831685488ea9bf8efaa208a4e19c8e4eafd890e033865a62f859e19d91d99fcd636a1596257a7cb8230689b28ba83d60a087fa89ca1b634c8ec2399aa71529c59e1884afb3bea88238d879e38c8a662be885abce86723098b823948e4e52997522648e8a30695565cd82fa2b888ee5a98a3246eae5e8ce81c2b24ae1e16796c9529cefa3a28316afda152ad6af1a368890eb3c80c2033924e5a94afb38d8e8a1e7916a45c91b648a8e525d4a6fe2bea7f123cc39e0be8b7e95642a745c828b2c0a8a1060c842b938c5ebc9ae4e3008b6e319921699e92128ba8c5e1fbaef6210879ebc5839e968a93e0f6882e0a082a60a2829a0628182947900654b952a59799567b5859e2e283161f59e9e0e198ea16280d60499106529902229d8d8223c893dbc5ee4e3008b6e319879e489917abc5a5fa) (packedGroup 6 0xe79765572d3d654a8fba2308182210a4c60bea85259553d754a882e3b788c206086729bc95ca1e487b21ed95aa2e48aea8bc98ce5aa82820b282be305839e0f590a68d8ac4ea438fca070989238da6ee4f58665572d5ca210952a3ee8182a14c7ca9e9d0027b555cb54aa4ca9bc952a230818257282fa2dfa7ce942ac5639b908e94582825aaa46eb7a98cd572d5aa58086761b1aa4657266f354a8fba2109e9d901c1de0925b7ba148a15655cb92afe576763396aa30583d6985885154aef2e54a411b04682ca0e0552b54a87b61ec88c2060976668fae7663a576723081826de9602b9d95a954ac182210952a1f29ed64008182230a59e68d552b655976654a81821b1ae76a91a40554bcc1e54b64072309e9259598e20be885a45c922a906a46e9979b1abce9ac17a4d8e277cc67665359572309a355d9c8c25de552b230952a6cb97661ec87b6636abf65935767230952a6cba88668b88260ec8182210a2da213964e45a914e901552f06283d954ac8c206088425d98aea1f29956401952e54a9b227b58bfe83287b2483921263aa17e8ba9df20ec88268cc83f20c083061309e9212c90f65e0a3c60f682aa04e903177cc7ca9bc9a3d655c18221099560e7926a483914e77c8826901e8569598f261ad87fd77cd95649a921648a818296788c2afd98921ecae5e2ba9a221f2a2f277c83822e599fe3609eca3c4ab662b19ec1655c8c265587b2afd96a96dee59eafd9891655c1821f288c2bbca59e5c457672db88c206088425d9926a489917a6de900659787b683b9ed668f87c61b198eaa91ae2e6555b7b6dea26f23087b65955b7b2db88c22109b7a83ba51e58060ef209ab556ded26a485a41a48a920e85f9212302839e2db88420be95be845a3320fa8282070a51e0be90e63be88c206088423129a2289b8bce3c98bea6de87c6a845b7b62480de67fa2b62e1a7a6683a3e66858e6e2648f162c291f15d9c8c25d9a8865e0576783b88c290188265569766a479b79901c8c25c460ef230a0ee0a0955a5c487b6209a40583bc8c2b9288c2060a0ee1f19712bbcc8267af60ef2309712209955a5aa9b7a83ba17e037920e5ceac728ad9749baccbf2a156e4b1ed9559b89c2b68808195b84c3b24556d6f304ad033a1a3890a9c2a62136baf48a8e6e9f8512b44a903709a9035a84d0127b5692732e804da15cefab89673f0fa834e070ad019ccceba2328af19adceaa39a668f2678a8a28748c321088c292d655f5c3adfa55563171ed95fd3c8d20e484a33ab9248c38c58fba2308b9221090020f8abb62fe8f229578792bc2655fba392ce43292c28ba882e9a397618c5e55e8c588c2060a6b63a18c122e4a2f20a0ad6e47792ae8e2970d9ade55e8c588c20608aea1f297065da8826afd969e1ec9ebd957e3160e788c22e481829578b623a1a731957c8c22e481822baa2f20a0a6b68ba916e2e4abfa68798ca1ecaef18c5e316957977d8c5e3163a18b622308b92060839e9cce2fe0a0a2f31f2a2f19b1e15a42c63178c59b1e957c8c296781818c5c8c22ba8181587ec2e7b9503740d912d3c8ce868c548c3230882e3ee88424009ef9230c8c2210af263c8a55e7bfa55e5554f23957a3fa7b4961e0608f2255562a3b9d96913c8c2fa8fea42a2cd97623a18f221f1a2353c8d7361edac2e5a98f22037a2a1957ded20e7a55e9b187b68b6a4ce68766c730a9ed28fe961e9578aa230895fe58f8f363a1a9263e0817a4ac90b6a63655f060a42a2cd8b328eac6c6a20a39a1e34ad71b1a8828e687792a3eef257f48c3230884240083e259682fa5df87b691e9b1d230c8c22a39745230cad62a388c27bfc7b67b1e2da5c348c32b58a8e3bea88238d81828ea82fa1ed8c1a5d88e867bf8b7e8559736227acc6230a73ebb396a65d491ea1f18a9640f9ec5230c89eb849c21029c8c28e8aaa20fd80a58eac1821ed8e323098b822a997362b896a6471c7c67ae4ad75558a8f0e78ad62a391c69339ad557ce3aa0fb51c758b8a8f47187b61ec87922b58c22060963eb4c95a63a1a6f257faeb2aeb92a2589a32a2a3a731471cad657c839e933a2da06091c668794e253a8efa3d886c6a208e5238d9afa7089ab22a9a1562f4882216c8652193863a1e3825a045a255708ca6aa1551c70be8c2246e91be471a2ea90690ce45e90e6035af3d448c2b644886bd57ccad6308818258f8e863bea55e57fa882394963657c9c228559eff2f4a8e1708d63e589889e7bf55f33a18aa67ae96261f1acc65694ad70608ad670887921ec87b65668efa0e784c29bb878a1de95f20bc86b62098f369b1a331708cad658b8b822df9c220a08e328b6818289c8eba3aaaa11bcae39e9fd6a133098b822b9888e2a9ad9e3be802a8e7a88268269ff1309adf3be87896b6c6c6a38880e115a2252b5deda2b587b61ec8792060882657f86c61de84c25694ad738c8aa629981826b688262b58b7e7088efa0a09eba2e0a2721cb9add708e5168eea6b56b7cc26)) (q (packedGroup 6 0x8f5c12a1a78c0a8f56ed3a7f95a5ba1d2e24b7958e9fd812a1a7ae6f1308e461de857eb8dc6ce3636e032db926a8328c665538c023ada3e25524a8f489917a2a355db3d295da9fd6c038d8a17e8cc960620ba7aa2ee83ed949c8f6ae9410304096230caac01582c3aa5829622949a955b56d6f20a89769949c3de2db8f56949ac7249aa0ca31b9762b28ca66715a59a5d1934a9cfa3e1949c7b62db82fa4839212485922685fa2ea906917a0d380d694983de2db87b6485922a906a5160a0aca25d882a25ba6ca33d5a59a30d8b868f98ae639b8ea22238f163b58fea8e7ac3b116845620356230ea960a588a9574039ef19e7d26a8329769588d6220f765270e78c0aba15623588ac7249aa0ca5d1a5265d856232db87b60be9216906834e035a5160a0920e85f8f561b18efa0d4a7f6b9daa46203839a0f1a3aa18e86522cd8b4a588824a2a781beab7809623cab46260560b1eda2da58287b60bea79da33e39e3a8a3e59e7d966a60970d9cfcea2bca560b1eda2da50087b60be8b6e0f7a73e485a41a9458282281960a5c595be689673fb1c926a83296fe5c1a5273ada3e1582c7b60be960a0f764d73ada52592acc36b605af719ca3d5582cf4a516970e51495be9fd9a1e576ce463938eb6966a9550eadaba58983aa57682fa5cda98266343ab58296260be87b60ea95be5cd43ab0f79af650087b60bea4aa0e7926a845920e485828285fa41a0fa834e07080d60ea900ea3b9ab50eadab23d58eb630d8af283ea3e634a8b323fa83aa27c8a0a09343ab223a6ae0ea88dd92acf565cb933e4ce973e3ad8c3683ea6ae92aa0d63838ef6b1764ab30d8eb65caac72485a41a94582822bca1b623c5af71eda2da67e56230bea73d582cb6e2df962123cc6c61d643df0609a960f788f252f81826a283de23c94be404960a0e79af62d88e863048ac2060a0ca9e09f22484889a3b1a2ea84da33a8f6a4d60a0abee3df8dee2868a9ebcb5bf33cda8cd450d1421ef5af706088f269f83de6bd94be4048b8a060abfabcb5af72a7a2b60b382d28f89af66fc8d1ab805bf32e28c322aca2b622c8126bc582c225e8b3a894815e478c9a69bc49bb9c48af124ee2ea90d43df0609a5e26e88f22e48c1a0608316afe83de2448b766fc8e8622798a2bb48aca3608792478839285680d624e43df26e88f20f781826fca4aa400aa3669364ab2d88e862e483163069a4e8558aa6049a4ae2f38bd2af783861e48282935a13647792824ab8f1235c897e02782ea09d97229c899e289ccefaa20878e19388216fcc3de0609a7d4a4c7a690e493b2dda4aa2c589393c8e15a98248f323cad590f7c18269789ba38c8aa606083de2dd9a4d0f7c18223c89bab8f96163c897220e78e322a98a662e08aea0c5abfa3bea152ad688eab6782826938c1a3098b8265f98a2bb68d82a5ea8224a0928e42b9292856af360f74f232e08e6e3a2a27258582d265f49bb0609a8a0609a5e23cac3ab5690122db818231297220e7aee26fc8f2226e81262e5abdeb2849bb2dbaee24848c069e7a5e669f8e869df89ba3ca9a51b56c182585679f676a79e6746ca734a8d268f46c3b4049bf258281826a29a5e2dbaee23c899e2b0e997e94c8f2a9799a99b0ec18223c8aea58567ef938a7130a0a4359b1c08e0b764b71aa812ab0e49db1a5992123cc1826a58182582839e92d88f290a8b8227648f3582839e06088f2276e4ce69f48f3060948251e9a5e582839e92d8e322e08c26b8f8a662a9a7ee69399222b898a29b199e223c87921ea997e1b1a8e2b8d847a9c4874d23cc6aa2a98a666978b7e23c997e11e89da3aeaca6b56862db29caa6309822ab9b8746b2949db3098b8289c9c929b082822268d2a945862e424817a27666c72e08c2638c8aa66938ae26288a9669b88ee0e79a5e299a7ee648948251e8b7e0beaf561e487aa65fa6c69c892a285f83ea070ac3d9b1cb8239b8f0a89c9c920a0889a9aca6c624c6f570e79a5e38c8a669fb99222e08c262a99a4e2b898a21aa8a9669b88ee3088b7e23c91da65f8d7211eaf520a0ad9eb9ba3a2092857a1928619bd4e6b2bd3e3ba9456f4334a8e2192de4b60609a89a1bc98e47d67ef0628df293c952e9fba86d93ccc2293c6f3fb9d997593ccdf254ba4f23e1662b2a2a629bcbeef269364b7317a4b5b0fc696a7fac3a044ac3dbc9d5be69f4f23484a2ea0e78c4a3cd8f22a63560b0609721241d60a2419a45bc2c24a062ae59bbccda27c5ae4b36098a1b05e946a636b6736098d5a9dccc23886a136ac8a726be69df4b1922a3c3697b1e9aa75a47c5b21996887aa38249a14c8ce28567a73a1a6a9726cc1272666f32a788b228566173aaa7d1907cc0690765471f1a9fd931cb62a5e64bf2dda545230c85298583d9060c8c206099569bc626f01784715d9c82e54ae4bea43418389b88c206087c654a8fba210a7a5572e9de9ea53d70f0ac15230d52a20b88c206093d657287b21ed95aa2baa6f22e4a2f25aa8282) (packedGroup 6 0x40583de4ff933a4cf9ab65d393f94cfc3de40583aa033810e03e81221f29eba1ec93a64eba2260d4533b4cf933a5cb973e5a4a226832882e8da99254ffd3e694493fa1e787b298f53fb49a922645e94b2968a4864ff93fa6198676889a10e63c54b320b94b652c98b2889a10e21686761e565132db933e4ce973e5a4a22620b9926572d16a45da3628f395c9649d92619da10e5ad57030ea80ce03e810e40583de9678a4a5c064071e7974f1ec9865292c3163be94aaa208c563d58ab230d8b8a6e08b528898d5e2438a4a2fd40cf03383aa0c5974e953a5126ada4061e487b20e4a71661964079449ab6901abfa1f5a7156ade5a284c882e6ad6407944926a489917a485922a2db99966198ede20ba405944d72e5b6973e1e78ede944654f0ea83160338b8aafe83860e482821e4a93e2db973e5a48ede20ba54e3198ba28d1654f3b79216489922a45ea4073c7885614a9d095d3c3aa0c59016af787caa4140cf40583aa0f7a59e03397035cd96ff663a1326ac56e31189e714a6c6da0ba40cf0c58efa52a8b6e2e2a6e2ad6929a6e083921e480cd52ac45a114878d033cefaa208ab23158b5229380ce093824a299867295e8c6d033cefaa208ab23158b523578c363d5ac2a01380ce1e386de8358fb23aba39d4a6cefaa208ab20c58c562e28b5229383860a0abfa6e0ab5a30d8f5652a824e096817ab0a81be18485f63ec881a203839a4a68ea23ab845a3909acd4a6cda22db929ab0b9f0552acb8a2acaea62aa51e3092825e0708a6628d50170ea94aa40591e220983b22e581260c583866a982825db884e45a916e85fa2ea0fca3c60f381c2307817a0938a9e6b851e32e581265c28316af791e20e19aa6658ae0a68c82828368ede8d1944745ba2ea96d51e3315839e5118b9604983de0c58efaaf783866a999620a0a1326868c369b8ab5a88fa252b0a96e245ba2ea0f58c1e4789a055b8c85a19ca405405c3aa52a96fe5c08b6e2e581260c5abde92b879283ba6ce2ff8c02405aeaa9328e6e5daa3e25d350175bc96e25b7901695366cf20983b24a192bebbb96f15c0cb9604983160e18282a4f970d5bfd6fe20983b22db83aa2e581260c5a5daaf7a4ae1e4a0ee5baaeaabbba2de39b916a45c91764af8b1e453922a8f38ba23c78c6e1ff8d7229986b625fa1e2a6a56ff0f783aa2db8b9604983160e18282a33a93e5bfa3365c156ff4cb8b966e08efa0c58f4a31581262ac8c369b8ab5a88f88fe9b388ea013ac2a5c091e25bf57035c08c02319920e46da646a0a68cf0498b960c583860a0abdea4f96d172dc6469fd5aa71e4831692b59f3048abee130a98672d562b4af884d52adeda20999f92a3cba252a43ab2a383aa0f78c2e85592fa58a954f20b9ed92a3c3aa0f78c2e8558a8e990a3421ed8b7e665973e0a6a1320e7a5166ad909238ca2ea2a883d63079aa52a3c7b60be83aa0f78c2e8558a8e55392fa67ca7030e7a2dd942ceb6b7a62a31b1aa4567cd73e942a2a1553c3de30ba15620b9ac64bee45e2cca7012a3c7b62df82fa0ea83de30ba1562a392fa553839e8b6a3b668082820a7a7ce67c960b39bade9553d6fa9ba973d4bec3de99083a92a3c82620ba64268048f330783d50eac8f20ea83de2a38f56582a8ce4bf92fa578adf6554a13258ea59a553882e5948efa9fda39ea9ecea2a0d68cf58288f20ea8b7e1eda8ce8d082fa67097760a6839e864a51619c908e424a17e8ba83ea0f583ce0708c1e05e9aea2a78255a33ca8e0f7960a3d583aa9fd8e4ea3384de04a84c25889e8a74180ae12c90f641380ea01480620179ede79a888e1138d3a889a355a33c7b64b8560b23c8a8e0f7960aa555e8f13d9b85582ee765828f561b1a7f6203863a7a9560b5db86c6a9187964b5c6766354a8f23c964a1eda2da68a48f323c8a8e58283aa4b59e8e8f5d00e7be5e8f0f7882e55795ee0e78c0a49aa1321e7920e4849216591a93e85fa2ea48a8c362e182820f6a2b68f9963239b818a9f895ce0fa859e0709ebab8787e9553debe1fa84de04a84c2742abea7a352d70f78f5655387921e787b24b692d6562a7f604a869e1308e4615f877a1b78d8d553d2e2137812a1309d06afa9e894b8c7ea7ae48f32a3960a0eaa9560f78f561b1ae763bea7f6203a3aa18e86520ca88f24c39ad923cc116092808e024809623cab46a9e52df0caad752a3d60a0ea8a8e0f792de4b8a3d649a953eba5955d4b8d2e21e4879e1ec953e562926aa7f920e0bca17e8cc52e30f78f4a20983b22dba0ee54fa0daba891764af8e968f38c02553aca231b52df57492e255092de968a132a4f9c0257d8efa0a08f4a9668c362e1a8ce3fa63d748392268d8917aa43aeee57b4a8f0f7ae024839212489a17e8d8a2ea45e8a8eb009c022c7ae861e487b2bb483b2a4383f255795ae070a3d5bb4e362581958eb138fca04a869e13081c238d824a09685721988a9eab76e87700884d2a3ee02483a17e3d28a8e1e487b2ba1a3320bcaed1))) (q (q (packedGroup 6 0x3f6ae3a8378fa1263c3de990898e0f78f4a0ea839e03280ce2dd964a0be87b68b69a2a9fd8e36b9d99ba864829a19ca5164239092bb2a17e46da2ea23b83ea0f583ce0708b9e05e8a322998255263c3aa49a920e85f839e03280ce0f7898e1e4879e1ed95e62eb91da0fb4baf2098a3fb9d95fd263cefa49a922645e92128ba920e46d8c0a3d28c560e78b76244a0ee2eba132a4f885a0f6829a3fa817a4c195fe4c3963e38d8e52aa78ab230d963623b8a728d78a3e26381c22fd9af6044a2252ebe0ee49a922645e9216906922a484a2ea483a17e302839e2eb941a5794baf3d28efa3fa8c4a1f18bae35c8ad657f82fa439869e13080d615f4baf6f384de3c79eca3b88eda3538d92b8e8cea347848a7b39ec2799888610f807a11c90d232a8db636c91f10eac0ca0ea8bae655976d2ebc0ca0ea8bae1e4a8420a0879e31780ce2dd83de5ba93e65d8a0ca9da8bfe48392125d1a36284d8c3a2b48e6eafd900e5df882e9ea8f263ea4baf0ea80ca0338b762ebabfabad8b8a0a0a3365d84baf31780ca0ea81220338b760f796ea4f987e2afb97627b59d020a0a0ca2ff900e4839212485a17e84d922a8ac892a3c78b1e8cca59e5c343ab35f92fa0ea80ce555977e246c2fa2dd8c4a3b7882eb1590c649f908e2eb8bba2468f1d35dc90a03443ab03280ce0f78d7e4be8d769ca95560ea976d4e8ec2618943ab0be96ea3bea88238d934a4d38f4a315869e1308e520ea9752ad7a73623b98aa48392165d8974646da41a2ac8c368d78a3e439898e07080d62fdae1e092969220281b266852fb1e787b654f51db0bca9fd471c5ee7ab4ad73be87c62b551334af885135fc0ca47187b65554d777b19555292c57e9be8571246d0e69ea891aa2c48d787384b10a3d16643e40cb0f780ce4be949a4e898b203288d61e787921fb89123689ee635f8d763c298724f393c663993e61b198ca0a398d652f9aa6bc7428f305882e0e78c5e8dda3224038f3e3ce828e7ad923a44c86c1235c79e9679871032ca4a03298b24e8949a4be80ce2dd89120f791da63594bebc799264f986c61f298ca235a869476ca4a033891236893a252692fa0f79eca7c587ca4038c2e52f8b923208a662a598660e7987a62e98c284c8c1e23b91da63459274f393c661c98e63a498b5292c0ca52692fa6fd83dd032d8b203393a252692fa0f780ca64998e5032cc5649a922645e92128ba8c0a0e789120c58efa9679d0a2ac8b8aad68a4a2168b5203e80ca6bd5d0b61ca1326325bf740298d56edc8266ed58b352698b27b65ab70a0a3c56a9c89e7b788d786dab1a235592749a922645ea5f963ccae69d1a3e562cc82662358ab23bab5e48391b6a0a573f5cf884d619c82e7bd576b878862d5d3e88e45d573f8b7aa2e45c572f3b7972e3c78ba2a24572f3b7a6515c0c82620b97155bfc82668a561f30e81b6386a68d572c09a127558b3a5acc54bed2fa52695a54bec0ce4be949a4e8839e63990c71ed82fa2dd8c4a3b7ac5620b91ca49f908e99a8baa3c790e6b9f90c5542d5ca21352fb0f792fa54287b21ed95a5542c0ce2448da2542ab667b9550b4e8949a569949f49a922645e921690692128ba920e85f8c0a0e7941b0be9419526c0ce2448da23609ee54eae7d24e9e0d63ec53a30338912405cda25874f071e787b21ed95890eaca725d440cf0ea80ce2e4abfa03383de30b83aa8558f0662b87b230ba1565cd96fe30b8b923208a661f2ac453c1c0ce0f78c2e85583aa4f9a4060ea83de03394be4028c2e8558f06043ad9e0da9bf66b14f070ea83de4f980ce52f900a30ba1562e497360cb9ac63c193a24ea98aabcc98653c1c82e3689d0a7bda8a214aaf1e527949a8588f063a448ff6b1a4ca67e40cf0ea901603393a623fa5da5425693077815e092550b52d96925429702670a1326c5562345b8859542c3de9668c364ff84aa0499c1a588900e7be9e7e20b99c254298de118a22684387955a4c1262e594b697382826a983de5dd96e63b7882e5a4975e2d88e96928a81249f8ba2b6156939668c364ff84aa04996e65a89c1a4d09622889a10e5b1900e1189f854f5c2be4f548ff0ea80ce4e990165a4a59e0f788fe5a7db0e84c99b905ac16a09256935db93a703390160ea93a65a48b960498316b9783855a4d4b62e581260c583860a096925a7970320ba3d5572cb6e572569f2dba79e5bc976a4848bfe3a5a8015a4c3169769c1a52d81260f7a59aad684aa588900e7be9e7e20b93525bc96ae889846284396cd52dcb96049abdd52cc69616786594e9c3aa40593a603353ff2e582ce02953a72e581260f78f560c5a5daaf7a4ae0e1828223f8dd60ba808e026a93e2db93a65a3a3365a753a71e493a64fee0ca5d853a74e993af1a5a9a54e9d22645e885a19d96c9375c27209da27123fc3163be94aaa208b966e08c563d58ab29668c3688f88fead688fa8898dd689c86de33940cf0339ab94cfe2ea4cee4ba8f940cf5c083aa033812203e810e) (packedGroup 6 0xa0898e84558ab26e82fa03283de62a9926517c0ca0ea99da26ec2fa0ea80ca51789ba57592e2a5099794b8c2fa4b849bb51789ba24483de3d283aa2df82fa0e780ca3be98b21f199d269e8c160a783d642b8fea1a784c2393a41a9d4a16d517c0ca6a2945e03283aa0bea95e65f545f03283de51789055a7c17a478545f3be8f4a3fa8eb630e947a5208e4e4ea52e31eaa62126ec9060f780ca0ea89ba4b88a9e3d282fa5a7945e0b8aa3e575da7aa579975517c12a5179462426947251b98b9518c29e30582fa0e7920e484a17e8ba83ea9d083d1517d46a51998b94b8c39e692a93a69149bb0ea890603283de26e8a9e8ada3e27158eb64be969226392e14bec02a01182d926ec2fa692909aa57921265aa2ea3ad945e5188f4a30ea7f63938e469f48ce623289b9241c0ca58583de2418c2e85580ca0be995a67c95d669992fa6958ede9baa7c6675ae7665b55d703283aa0f7890630ba15667c9a4e0be95d66949a7ea71ae7665f5a532df98a269f87ba95d59f30329a5e67c89062e0995a0f78c2e85595d66948eb6724a0fa34aa6c1694c0ca38c8a9669b80ca0f78b820ea8c2e30788ee2df82fa0e78c4a6a6997e3b787aa0a6a516941908e4248e6e47ba2eaaaea5b26f255d703282fa65695d567cc9060f78c2e85599a30329a4d656e6420f758bb04a87c61a7ae6e9fd55db0329615241c0ca58583aa03282fa62e95da656890667c8b7e0be83aa03283de302909aa5799a2484a136bcf95be0a78ad21e4a9c239ba5fe65b49070ea98ba576995a0be80ca24199f36969a9269ea6eaa7199deb9d9979241c3aa62e95da65682fa0e780ca0f7909a483921285fa2ea0fa81c2668890604a900ebc99d120cea7565e559a30be909a484a2ea032a4360a79591656cb7e0be839e03283de656947251b9a5a6a48c1e9ba99de62a997a1ea829a945909267ca2ea03f81120f4a226062a10e648595b0be839e032909aa57920e484a17e8ba83ea0709a52656996eb87859e6685a530f798aa03299db6a6a64e67858ab403a8ed619c15e06f55db62e8b7e0be83aa0e780ca576986662a9a5a69e829e227a9c24a791d647a817a062a17e40f99220fa83421aa9b3962ac0ca0f78f4a42692128baa4360a79a5629da7f638d8e5262a9a69619c0ca6a282fa426920e484a2ea46da95e0f78f4a032a436619996e3bea7f6a358e367089971619d8661e48c360a0ad81619ceb630d82fa84582828f98b3695155db62e83aa03295da61999da6969a7aa718ad665e59db0be83aa032a95e2b5997d241d09a484a1360bea95e2df9a42691890665a829ea75879239ba5fd619d5da2df82fa03283de6199a5a692812a676997a1ea829a67ca515676c12a51c8b7e0be8a060a082d667c99da94559f3307839e423909285fa2ea0fa83d20709a51619d5da0be80ca0f7a95e61999f265f5a5305eaf0967cd09a484a2ea67c83dd619c2faa57996a5188c363d282fa3ada0fa61982820b5a116676c7923bea1ca6b658679ab945e518a3e6b448b32b1755db0f78f4a032986657699d2692997a04a946e51c869e1f1a7f6a7f84c2391a466b8d8779674d09a484a2ea302839e95a9a7d576c0ca61983de57680ca61982fa0e783de426920e484a17e8ba83ea07099d204a99da1e4869e130ae1e092aade15c59f3302839e92e8a05676e59a2e18c363d282fa8458282281a3e64fc93f69cf59d30e79a42518945e65a87c6b0f99a354b9921627d89eb309a91655c912403aef1649ee1667758c339ba8f962ec3aa032969e62cda8a302909662858672df82fa1ea829aa60a51669699de4248c1e8baa52d576d47251b9a4a57699795a7c2fa0ea80ca5a798a26a29a7e1ee95bd5a7c2fa0ea80ca0f798a26a29a4e1eea1168088282281997d5a4cc3a2a7812a8f888b23a8897e362a7d6363560f8f98af22e1a1b5575da9a9ba99e1564da869ba99d9527da529ba99d1526cbfe0a88e96b2a54471a79cd9506cf4a9fd9a4e39493c729c9a6d49dcd2a49d52fb6999a42626ad52583515739bad4536cda9ab3599e135fc98e56487a6575498f1ea87ba61848f31769e950eac0ca5c840cf746a809032c8f203280ce0eaabfabad8b922e28282a4f969d246e346511884d23cc0ca033869e1f899f1033c3aa03280ce24483de2638d7e24688f12a3c1b6a02491b1e787b636c879259695e630b839e28f8edea438f429ba926e4b092ca4b491560bc81c245491c245e86b62008852161867213086621e18e362cca42a320962e2998a969fc48f335f898e0ea80ca03388f22dd92fa24695e6596a1323b7a3462a3963d246c39e2dd891a8ed829a67252fb23c87c67af48f32dd882e209839e68e965ab9d99ca84c829a6c7a5162e0909290aa2ea23c9af1476e1ea12f4d7f35f87b65928d7e1e787b657980ca0ea898e35fae768c587b63f6e64e5964db320b9c02b9d95ed35fc98e0ea8d7e36c964a0e7a56d36cc82e6ca4d7f49a922645e884e20b949e5964baf)) (q (packedGroup 5 0x5e5817a09381c20fa8b1e527411b1f88119517ebde8bc810e03e82be01389a606a9b79427c942032909e2a79a4d427c9062e2abfa25099a2049a3e222ca241250c0ca697945e576890603283de2508c2e2e48c82afe8a662a5909e1ba9a7e628aeda562509f69f997e6289a6e8bc8d8223b828242749432509591517c0ca0f7945e30b9861576c0ca69783de30d89062e28316ad6989e24498f20a0abfa03289424f998aa6a28e322998a960ea839e576927e4a0928e46da2ea856aad264898ba62959271a5aaad62ecb76628aeda69b8d82b7188ee2649c2228d99e238d81c21a5acdd629c39eab499223078b766299a7636088ee264a60a035869697291e1576c3de03289065768b8aafe989e2dd98ba3b7971a62858bb62a80ca6a658b32408b5162ac3de24180ca250900a6a2589f0f780ca30d945e618e15669355db4f9997d250d5da31789410bbc2ee832571b36087a63c755db0328906317945e0f78b8aafe95da31780ca65555db30d8b8a0c58ab23158efa2d488eab929a5e2db8a763008c62485893f99e8b8aa08a87e24f55d72d2abfe0278979517d45e564c0ca6a2545f03289065178126693545f032945e69080ca2418b962dba5ce0a0971a52dcc0aa26549f65fa4a269f545f517894325080ca65f972290b9a7d517c9062e2a5ce0a08c022db80caa269721250c0ca2509a89455cb32a0b49430ea8c0a26e8b76319921699e83de24193e6032915603581226978a762dd9a7e628889e250515724187ca3028b7631992128baa7120e049bb26e99a136ce2269f2804d26ed4b6241498f3c78f0e1c383d5241d5da24183aa032898e2a88e3226e9a7e4b8997d26ec98e24189ba90a8b362cc86c636c87c61e04db303283de2638906a8a8fee30ea15669382fa6a68ede9a798a126ec0ca0f7898e241aa2a3fb8db1263c3aa0be80ca26e898e45582e2575829e4039e09455c9ba0be80ca455945e6a4989e9baae76677545f527945d455c0ca6a283aa4269156527c3de3d583aa426921284d8c0a26389ba2df890630e80ca4038faa39b9a7e518c29e2b45157485a41a26389ba0ea8b7e0be89060329592527829e2a783420359461263c9ba0ea83de24180ca62a898e4559a895a4c17a0f351572df82fa0e78c4a302909aa5790964839986618a17e46da3623b783ea070869e9c68e363ef8baa2ec91ee8d788ea98a9971263c2fa2639a4a65e9a928f887aa0a68ede455498fa57996a4fc93f68ad9692) (packedGroup 4 0x93c906032824e25094be6a2424f0db824e24180caafe8b8a29297210dbc0ca26eae4a2448da20938b760f7894230e890652f83160db8a660ea8c0a31899566f79bda4858efa24f8a4b69f82ee65f493f2dd8b8a8fb893d0dbc90603289bab928912368894252f83de655941a7c142bf1a7a885093c90625094be0329a8a241824e04880d61f283160f793e626e8b76244894230e94be03283aa3028c66485a67a6558efab0282be0db8a662a28b766289a6e360a6090dbc10e6de88962fb89a6517a4a60dba7490afcc0a31992128ba839e8f6424f24187ca0c583de26e8942032abde45583822cbac0a0af82ca576824e5278a4a26e890625094be03294720c59156b02aa8e092ac1a427804e26981762fc9956564ec1e1e2549f52f9472527424f52f94721f283820b282be0c59156b0293e62448c3a564824e6de89a6aa2559352f94721f283820b282be0c59156b02abde2cb9591576c3aa24187ca0e0828226e8b7652d559306a804e079909d562cc0aa259795527c1aa082804e427c4d2b034a4b130869e29249bb241894252f80ca6a2890666881262e583160e1828292b879226e89422a7909e0328b6e5c8839e3028c664839212485a17e8ba922a)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,2827615570072261384229),(4,21043474359815),(6,7172055114212445188),(14,16864778488455),(41,7755433907660933),(44,7470928281763884),(50,25811780127),(51,9024612715301517),(60,18151616032777),(61,7516303142908893722),(64,103047),(65,3500750622851404937),(70,12460950106757),(87,8811378329066123),(90,7154543673546376),(96,33864843807),(118,6836922119429764),(122,27971654791),(147,50413599),(159,12252775786643),(162,56536100887),(163,188199),(169,4085862264487450),(175,1792384319380956188804),(184,28501422229),(187,13041429021),(200,6836922257054852),(207,19248976242696),(212,34006198938),(224,12665898739848),(229,4511883240118245018),(234,25811762716),(235,4547383858291623576),(243,38125447180),(248,34418829984),(250,19657937923086),(251,19662099985430),(252,19662099985422),(253,15147331832453),(255,11016497343630),(256,21516596374),(257,21516596366),(258,21516594318),(259,21381065870),(281,10277415978813956),(282,58550948),(283,20075359784997),(284,10280715587439108),(285,10280715588487684),(295,12392635386500),(296,15692245061797),(297,15691170269828),(298,15692244011652),(299,15692245060228),(300,39470517766),(301,39486771239),(302,3500891980023008388),(303,20217226874374),(305,8174891678371975),(310,1144975072032581791585412),(354,20486200251914),(355,20492646373419),(356,20492642702858),(357,10492234943190538),(358,20492646372874),(368,16105367230090),(430,923383871896984757252),(431,21043474359826),(432,21043475932690),(441,16655125145234),(478,48325798),(479,24742814379),(485,8914863407519773),(509,21586252686378),(510,30254925972),(515,49112234),(516,1804823127164981764),(519,8465531026969),(546,8600133714397829),(553,11406618723912196),(554,11406619797654020),(555,11406619798702596),(557,8319276544266892),(560,1659615914115740684),(565,40946912774),(566,14595962014340),(567,15695473642116),(568,15696547383940),(569,31865277069),(572,11703814478373),(575,8950599389315640),(577,25811824671),(579,15833181032070),(582,2291984841712876052),(590,28669049059860),(595,15833180768905),(607,15970888681608),(610,39487557129),(611,1778231364581986189720090),(619,16108059989642),(621,1951464575696761484778010),(623,31189193352),(630,25816236076),(632,1569904772211902661301260),(634,4511953607518947994),(641,17414668774036),(646,16245767637132),(649,56979622),(652,11759150178276422),(653,11757088458443790),(654,11759150178277902),(655,12460947960856),(659,32130567823),(660,16383207118022),(661,14321487285390),(662,16383207117966),(663,16383207115918),(664,16383071587470),(671,11056284949046301),(673,7931631050267296),(675,15694935972493),(690,11970670340647492),(691,1660426737913969177),(692,11970670340647444),(693,34274634409),(696,7755433874051609),(697,15147331848340),(698,28635906201),(699,16796599290004),(700,16797136160916),(702,5119930605796866586),(708,26267917777943),(712,558200063828146558086152),(719,1750639123539702798),(720,12668050425991),(745,1946788561106026064526870),(747,4620675452953278664),(751,25852504207413),(752,25951559840),(757,15348110280749),(792,24202299093072),(793,47270115416),(794,47270115408),(795,47270113360),(799,17622442815696),(800,15491466895520),(801,8987506343507616),(802,17622442811552),(803,17622441762976),(810,7011619336587609122),(853,8213862748890262),(857,8142874722520726),(858,3699312250589700),(861,8139017555611783),(863,6767791535325241),(867,4367733621030212258),(872,61182120),(873,13766485398046),(876,4510438267879492740),(885,8989219889949331),(886,32936921749),(889,14183645927050),(890,8812479994763963),(894,20218434833935),(906,33885100204),(908,30254932128),(912,4602202692574348450),(914,166693),(922,17212950832818),(932,600553589499015838842397),(935,1145809833996674426884),(945,33887201460),(948,16383207119558),(955,34289608370),(961,12392094270009),(964,50496327736),(968,7659784599299199496),(980,8918925657080994),(990,4403268462850435732),(991,51035564140),(994,7982875423769),(1001,34426185964),(1005,1145755686969908156450),(1007,26267917806702),(1008,26267917806654),(1009,26267917802558),(1010,26267916753982),(1014,4581011919682157080),(1015,34426713334),(1016,9024756335608994),(1017,34426711278),(1018,34291182830),(1026,17557482717337),(1029,26887667740),(1030,22349547070994),(1031,7081983121665035268),(1032,7154040715702963204),(1033,203559),(1034,7588219999861902358),(1035,204595),(1036,7298155903778819076),(1037,5533379409930627588),(1038,208749),(1039,221977),(1042,203529),(1043,207625),(1046,201485),(1048,207629),(1050,199439),(1053,207631),(1055,3898442266412409992),(1056,201493),(1057,203541),(1058,28506688165),(1061,6678156431897),(1062,47270083097),(1064,199475),(1066,28603170476120),(1069,219933),(1070,221981),(1071,960818250154053221914),(1073,4473440509375513),(1074,219935),(1075,221983),(1077,201509),(1078,203557),(1081,19250184203272),(1083,539357039721086848620578),(1087,166699),(1088,20493313791503),(1096,1052979454771509601284),(1097,203571),(1098,1515253748641835524),(1100,1750638092752010778),(1101,213813),(1102,215861),(1103,1071570454911714079764),(1104,13655942081040408),(1106,204601),(1107,211771),(1108,213819),(1110,1155123348942694933530),(1113,208751),(1118,222017),(1119,7506732203191432),(1121,201541),(1122,203589),(1124,207685),(1125,208709),(1126,6146011623851591688),(1127,8744181219896),(1128,34426711227),(1130,213837),(1131,217933),(1132,219981),(1133,211791),(1136,217935),(1137,4257601499295926797),(1138,2292129221326943254),(1140,207697),(1142,26745577164294),(1143,215893),(1144,3083782433585699263558),(1145,219989),(1147,7444104811786046486),(1148,7516303143849202714),(1149,7444245549811274778),(1150,7732475925962986522),(1151,7083676930625537058),(1152,7281835314229838882),(1153,199535),(1154,208745),(1158,181071),(1159,4406442120735261),(1160,10281334063778325),(1162,215929),(1163,201581),(1164,7155734524663464994),(1165,20486201562637),(1166,7335878509758284834),(1169,203625),(1171,8174891275718697),(1173,10492233063878159),(1176,14647842317),(1177,4221926203455461925),(1178,92324381),(1179,8743226719758),(1180,10000958728975385),(1181,16315023723140),(1182,15594727956),(1185,8740416812575),(1186,8744166243865),(1188,4477017014948381),(1190,7471961631173252),(1191,1588262417285523468),(1193,8744173072413),(1194,3500504125684649092),(1198,28398221585470),(1199,11300861594058266),(1205,7892857121956397),(1207,66937991),(1208,5848277203481),(1214,24201998485),(1229,7894518359997589),(1230,2623840927136948959770),(1231,3850549408038634142234),(1239,9291426235683332),(1243,8740414974489),(1253,58554029),(1256,2180216798369383261318),(1257,1197068967218923353506978),(1258,1197068966796021677517474),(1259,25144150156),(1265,7261187830223424),(1269,25146241683),(1273,34013014681),(1274,8915002863207577),(1278,47300264476),(1279,15146926027397),(1280,8740409720345),(1288,26194476282892),(1294,8597655513553577),(1297,24740448392),(1304,6128983214411495961),(1318,13041429017),(1321,8316386022869132),(1322,64571030),(1324,25144151182),(1325,6677608544788),(1326,7634449879053),(1327,59087513),(1346,8740409736248),(1354,8736113980976),(1355,19526677969434),(1363,21508162079),(1372,16929734087318),(1378,3418935574931468),(1380,8989227817722518),(1391,3418732771947030),(1394,12392635386517),(1397,1996074744839826909832),(1404,2291251243922454),(1410,30254901365),(1411,8600133716494996),(1415,34011454125),(1416,55851642928),(1418,1750638092754107930),(1435,26742349370374),(1444,38154811924),(1447,3083782433303169633293),(1464,4185121700311226921),(1471,7894094072544799),(1472,8949621073919516),(1478,13237444633979433),(1483,4475575123082296),(1487,1876598144832126490),(1491,43109365848),(1497,8736113188895),(1498,4258341762712817804),(1507,3501385457141631650),(1508,19250184203284),(1509,9999031630833676),(1561,2309849960703174187652),(1567,16317580155052),(1568,16317171196587),(1569,20217629527567),(1580,4439684908055109270),(1584,25871439933496),(1596,3970782161138690180),(1603,1750639123142818329),(1609,31724493476),(1632,8881056112503360),(1636,4548158189766797460),(1658,8950049647425088),(1707,15421669425241),(1709,19536353981981),(1714,13219017084568),(1715,14183645102673),(1719,34273840278),(1741,16035439790733),(1743,4277626100917557416),(1744,150281),(1745,10313974195424260),(1746,7331829841173065),(1747,27835860633),(1749,15691170269833),(1750,12674015933009960),(1751,4565468900026316442),(1752,20493313791498),(1753,67485376),(1754,8987299652668569),(1755,20217226874377),(1756,20492642702863),(1757,31317904009),(1760,34282243737),(1761,20218434833929),(1762,4477018224475677),(1763,27297349395986),(1765,40157859879),(1766,17626205108411),(1767,31186049705),(1768,20217226874383),(1769,15348108695597),(1770,3593210587795495),(1771,6063270977096205),(1772,20493317462059),(1773,4582213068229726239),(1775,17618138389152),(1776,19669758524954),(1777,6891571704803114522),(1786,1587558317795324436),(1787,16798347274957),(1788,28672829467195),(1790,2292233335369645594),(1791,9022546551790117),(1794,34410426541),(1795,15691170269837),(1796,7330053753970733),(1797,4584576080224041152),(1798,27028967577),(1800,22967089928777),(1801,20149716407823),(1802,16034767653517),(1803,8034223312409220),(1804,14252698114462724),(1807,17346891974297),(1808,10312048440513540),(1809,16937116063382),(1810,20149715357199),(1811,16042568028809),(1816,59085507),(1817,16309645560461),(1818,2198663542442014874756),(1819,4439755275991616150),(1820,8918857741613248),(1821,16789579000341),(1822,31734471363),(1823,114368),(1824,114241),(1825,16247773284397),(1827,59088579),(1828,32808217284),(1830,4406442120735257),(1832,3356741605425482884),(1834,17345813506165),(1835,3592179123506703),(1836,3357022184479686196),(1837,34291147407),(1838,8808967901099157),(1843,50688160),(1844,14319597197448),(1845,17416282538656),(1846,12668050425992),(1848,3897948512402092690),(1861,6203878968185385),(1865,12872058743950),(1867,16310720090277),(1892,4620001646916688420),(1906,8916104796272287),(1916,8878298176447017),(1924,3753481068554002485),(1929,32947163848),(1931,50688153),(1955,20218437193225),(1956,8878304097501745),(1959,17488628777120),(1972,30254930592),(1983,12790554966041),(1984,4421845186923255876),(1987,43114352696),(2006,50675354),(2008,30249661076),(2019,4087445900257821),(2036,16799525405),(2056,3416531735425558),(2077,16241731885115),(2081,14664273842841),(2097,10280714513697284),(2098,92324437),(2099,25140739734),(2100,4566173758381447842),(2101,4566173758384342178),(2102,42966744117),(2103,32944540872),(2104,41756302),(2105,25166254218283),(2106,3241227008094740),(2107,1750497354863099421),(2108,1097289300864635915751974),(2109,66942623),(2110,17418838718651),(2111,34418825929),(2112,34426707131),(2113,16383207117454),(2114,33603541658),(2115,34006194842),(2116,27836912270),(2117,3416736282192916),(2118,5984022775561750540),(2119,195425),(2120,181021),(2121,6836922257052292),(2122,174877),(2123,4403891565769228),(2124,11422416413),(2125,213845),(2126,879949328467759876554264),(2127,7084724688596104),(2128,7084723748284552),(2129,6836922257056900),(2130,1007259509972496303117),(2131,8847113526539938),(2132,16935246204054),(2133,30256763552),(2135,19657937924622),(2136,4476395453440031),(2137,4475570819719199),(2138,8987161402356875),(2139,4150361199649049736),(2140,32939009701),(2141,9024756734330018),(2142,31333126341),(2143,211743),(2144,10351220562611727),(2145,10527631930857516),(2146,16861283309733),(2147,27295045803),(2148,1587557701602521622),(2149,187173),(2150,26486067365),(2151,16861283575442),(2152,166669),(2153,187149),(2154,6577932495658161156),(2155,16317171194027),(2156,199467),(2157,27432946341),(2158,153357),(2159,201515),(2160,153383),(2161,4403868042440053420),(2162,33065882247),(2164,20280848439336),(2165,8354875116201114),(2166,10492441774544421),(2167,32139233448),(2168,26488164517),(2169,1968079522239441349770),(2170,199463),(2171,20143409485864),(2172,156429),(2173,187185),(2174,1145665438431517628456),(2175,8847524773337740),(2176,142093),(2177,22280833894933),(2178,39611032104),(2179,17349162915493),(2180,26671759775784),(2181,33603544211),(2182,15966585303688),(2183,10527142423055887),(2184,17626208790733),(2185,6838640511356036),(2186,17349448419500),(2187,32944540840),(2188,2273154983608525869206),(2189,17548613610134),(2190,31870799016),(2191,8670639898856598),(2193,9432439138818564),(2194,5840788570236004868),(2195,4830535842255608324),(2196,7085755747341444),(2197,13353361413252),(2198,12389946041485),(2199,12393570708109),(2200,4511953607518925965),(2201,1182781566487173585507460),(2202,151333),(2203,10280715587439113),(2204,8989219897291926),(2205,8599858836490885),(2206,32932193941),(2207,31870771879),(2208,4511425704497862283),(2209,31858448013),(2210,16317984118956),(2211,31870767271),(2212,53167022636),(2213,17350243215509),(2214,20493045356042),(2215,219929),(2216,49113773),(2217,4367592538999445154),(2218,14041897835146),(2219,67239674),(2220,11969020535539732),(2221,28642218644),(2222,21516594315),(2223,30248091289),(2224,1173569246525721424916),(2225,34418830032),(2226,26130479638620),(2227,34273846431),(2228,34273846425),(2229,4472890358263856),(2230,4474699529753),(2231,2291252317664278),(2232,2129364876976496696),(2233,12428827521216565),(2234,213789),(2235,24270330934292),(2236,14867742405268),(2237,4406445881997400),(2238,23445697213460),(2239,4087445892379668),(2240,16035842445477),(2241,4477020776185373),(2242,4403891565505544),(2243,2092913038010362900),(2244,2292234781698309661),(2246,89440853),(2247,16796599289877),(2249,2256098636393100308),(2250,7444350963068204575),(2251,26130479638557),(2252,19662509981206),(2254,213885),(2255,8177645703238280),(2256,17062706713),(2257,4476814886206520),(2258,16042560671909),(2259,33078207638),(2260,49103007),(2261,8108099708470426),(2262,1197022812638132019482274),(2263,11759152459977801),(2264,211839),(2265,196449),(2267,47395929144),(2268,2261385447665980158996),(2270,58015903),(2271,42024602),(2272,25953123993),(2273,17622440968857),(2274,26130208831547),(2275,49113770),(2276,8883330580064436),(2277,8670640303837831),(2278,32127149223),(2279,8988677133927586),(2280,15147331818117),(2281,16455825723560),(2282,17556533242518),(2283,17626208790753),(2284,19662509981209),(2285,1587452352362197524),(2286,146201),(2287,19322528609300),(2288,2994523817390614),(2289,19528694905364),(2290,16455825725612),(2291,220001),(2292,16797136956100),(2295,17349179200172),(2296,32805067465),(2297,16797136956052),(2298,16796599294612),(2300,5660818100070137370),(2301,27836125855),(2302,30252831392),(2303,7190004537305741),(2304,8989294401258658),(2306,34284602015),(2307,25140739737),(2308,17626207205563),(2309,17626207208123),(2310,215833),(2311,2255218752616149524),(2312,16796599294485),(2313,17626207205531),(2314,30255717024),(2315,6677211659805),(2316,23666957423),(2317,19529358653972),(2318,4477017015740957),(2319,10314249615186436),(2320,26331915236372),(2321,67207864),(2322,9998690986243097),(2323,16042292236455),(2324,16792699366036),(2325,6674118883865),(2326,17416283325088),(2327,17557482746016),(2328,8744176234558),(2330,13237929700782133),(2331,9857472864203286),(2332,17626208774837),(2333,66976449),(2334,4403895190434326),(2335,1173570164624520418374),(2336,17418832654996),(2337,3417359194808349),(2338,8989020060222626),(2339,4477020788011064),(2340,9024753651254434),(2341,8601357791764),(2342,16809257057),(2343,8744181217342),(2345,6836921314120841),(2346,8916310815763092),(2347,13837352907414),(2348,6678144889876),(2349,27025300137),(2351,4406166838088248),(2352,5849887816217),(2353,25855331445304),(2354,17062721080),(2355,8601350714393),(2356,23381421603353),(2357,17419644021429),(2358,33612461746),(2359,58029746),(2360,14661986628244),(2361,26887667816),(2362,26130210404405),(2363,26130202523189),(2364,4406440633842202),(2365,34410428085),(2366,51167416376),(2367,34284602043),(2368,6058736368154),(2369,4159734888541204),(2370,17416282532500),(2371,3501173936037897354),(2373,9857679023157780),(2374,1968078747563299769476),(2375,17557348253883),(2376,4511425704499190426),(2377,34280152777),(2378,52261042),(2379,9998691797842457),(2380,16809247285),(2381,49102478),(2382,3843905110712587398),(2383,566865395950230019691320454),(2384,17078469173),(2385,34273055382),(2386,4406166832560665),(2388,8735300532761),(2389,435270437986733507488788),(2390,1154508745646549774870),(2391,12802240822812),(2392,2255957903610245173),(2393,34273059993),(2394,9998695281210393),(2396,48325801),(2398,47395926064),(2399,6485201987588617),(2400,95903),(2401,3699788614817092742),(2402,16929732242575),(2403,58015382),(2404,41759894),(2405,50617151536),(2406,34017225417),(2407,34274634393),(2408,6674529675805),(2409,45656336925),(2410,164633),(2411,1587557907759901716),(2412,5120212077546060314),(2413,38150093332),(2414,59078303),(2415,13696690890888),(2416,3754186338160689305),(2417,34426176153),(2419,14864921995400),(2420,27019784852),(2421,1485003022203456301069850),(2423,2254616546239352754338),(2424,11979542804607061),(2425,67239611),(2426,4511425704498656907),(2427,14317310775309),(2428,24742800503),(2429,9998695287503386),(2431,4566242403364727448),(2432,16792295924899),(2433,30256763545),(2435,19527747515417),(2436,4087235841634838),(2437,33618242229),(2438,14819778898180633),(2439,2995970557358614),(2441,34426713247),(2443,15695473642133),(2444,34426714783),(2445,50675350),(2446,81561),(2448,66976481),(2449,66974831),(2450,12885122160547343),(2451,8740408147485),(2453,17062721065),(2454,27019522708),(2455,25876123374105),(2456,19527755381273),(2457,2994733600485896),(2458,19662099985433),(2459,24270338800148),(2460,24265498044424),(2461,1533796807164049945),(2462,215881),(2463,34021169307),(2464,8318657934759108),(2465,12875285743764),(2466,13237444633980969),(2467,16247378778764),(2468,15147331807765),(2469,5912388563428479496),(2470,47395921961),(2471,8118706909718),(2472,195413),(2473,1659296984070367240),(2474,16807674427),(2475,17556279490229),(2476,19533124090388),(2477,8813030684322482),(2478,27022144148),(2479,24202295917081),(2481,14588969297037),(2482,12666426124821),(2484,7613938893686920),(2485,4638616728295019148),(2486,15971963998856),(2487,8142874722538134),(2489,2236333553466789681826),(2490,17061133846),(2491,25147042470),(2492,7755226675778188),(2493,6486041818108009),(2495,11759150178277958),(2496,2291252317665814),(2497,26488166565),(2498,16448964613770),(2499,14041903602308),(2500,19536355278365),(2501,56979625),(2502,31990043278),(2503,1792384319451423117958),(2504,26130208814621),(2505,16039743163012),(2506,34291958459),(2507,276136600307031751799606276),(2508,8072368135432852),(2510,1803695023932328452),(2511,2356526325180818359458),(2515,8916793063205524),(2518,14680488689023508),(2519,26267918593086),(2520,51304528446),(2521,6836922120737924),(2522,6677217972756),(2523,7984501533204),(2524,51430864984),(2525,24262142864398),(2526,3418935574932494),(2527,2093089445217868361),(2528,16802687556),(2529,19657938711054),(2530,31998451402),(2531,14041896262276),(2532,17350253728940),(2533,11757088458445326),(2534,7754883076790411),(2536,17694928519360),(2537,16802687547),(2539,51304496187),(2540,12389946037892),(2541,25140472974),(2542,51304528494),(2543,8744164669977),(2544,8744173058585),(2545,8120320668182),(2547,8742959857177),(2548,33618519733),(2550,8120321468957),(2551,33065095830),(2552,50496303127),(2553,6783273447034466836),(2554,12389946035844),(2555,2623281210289417371165),(2557,66974958),(2558,8847524772546700),(2559,4401152921921939997),(2561,1097622064490883093710981),(2562,15695473642125),(2563,19670831480345),(2565,13237929700780569),(2566,10104240880494604),(2567,34291958431),(2568,1018956456830841162968632376),(2569,16455824414892),(2570,11759152459979334),(2572,28507736741),(2573,17212950832827),(2574,7612491479724694),(2575,7754676515706989),(2576,12667108536980),(2577,6978139435110535),(2578,3811454250301361529882),(2579,4566244057066866828),(2580,3970676264559777925),(2581,17557355086016),(2582,16864778488461),(2583,16998448837268),(2584,14595962014349),(2585,3811453721503374023194),(2587,7447097408366879770),(2588,12428688875338260),(2589,16383207118025),(2590,14868145058440),(2592,34290130107),(2594,17351061129396),(2599,8318657663932555),(2601,33887211188),(2602,17350252662964),(2603,34423765557),(2605,7444350964144305695),(2606,17612072577565),(2607,1163827537165161588665478),(2608,19662099986966),(2609,16313948932740),(2610,4618172045046598153),(2612,34410426537),(2614,9471478259026436),(2615,34274632858),(2616,34274634394),(2617,276136600307386213720409092),(2618,17618138388135),(2620,2001853407537418250),(2621,15968870945444),(2622,25855599358008),(2623,15692245060237),(2624,34006198943),(2626,29175936693),(2627,51304497723),(2628,16310720350852),(2629,2272450906521804018820),(2630,34426711247),(2631,16380380388491),(2632,47270111824),(2633,8068373395606660),(2634,4186143499904961672),(2635,17350255028389),(2636,8811378329093786),(2637,32928516757),(2638,6677205365785),(2639,13027260948),(2640,6677205891609),(2641,38277495321),(2642,4404720226808340),(2643,5858697831980762146),(2644,4477017023343133),(2645,34150121632),(2646,9024756744049320),(2647,6672910397974),(2648,8601358580249),(2649,67207849),(2650,58029749),(2651,26130210404437),(2652,19528694905356),(2653,34016166553),(2654,25854111672873),(2655,14327544116451372),(2656,3416739504468502),(2658,74760796),(2659,19533124090380),(2660,156459),(2661,8881050727246360),(2662,17622442807968),(2663,8744173072404),(2664,8316799010820748),(2666,16791486152757),(2667,20486200251919),(2668,8601221393848877),(2669,28944873042452),(2670,4159740409061432),(2671,23450420045916),(2672,11968745252885012),(2673,11428719129),(2674,31856872077),(2675,17624981915701),(2676,10278584881795109),(2678,30120423513),(2679,26335427743832),(2680,12814753958238252),(2681,16860476164740),(2682,12393307523721),(2683,11704359477805),(2684,16241430648357),(2685,16240626391589),(2686,12117487982637),(2687,34273841814),(2688,11701114395173),(2689,8744176218165),(2690,26130210396717),(2691,150285),(2692,7473269964056657),(2693,8988944883603087),(2694,4406171004084280),(2695,16802674229),(2696,1182753896725525078029450),(2697,32677140652),(2698,34418825888),(2700,19662099986969),(2701,34418823840),(2702,15489975229470),(2704,11014994410009),(2705,49112237),(2706,11422415386),(2707,8628287582776340),(2708,11759152459979278),(2709,1749476388784845334),(2710,55860017689),(2711,185097),(2712,970295055908100901892),(2713,3416739504994841),(2714,10315903189158404),(2715,42024595),(2716,12254120585269),(2717,17349178411180),(2718,8918859089029819),(2719,2003297547340237325),(2720,47270115353),(2721,6837403558417545),(2723,13353360105092),(2724,4620674420012319906),(2725,12117489294471),(2726,13353363783300),(2728,15147331820165),(2729,8177439543233672),(2730,27287956622),(2732,58029738),(2733,4403268670215762066),(2734,4403268670215775896),(2735,17350255041204),(2736,19248976243732),(2737,24206058496073),(2738,24202298040397),(2739,92324444),(2740,9997659120350228),(2741,14592727393421),(2742,16310720352421),(2743,27425327757),(2744,3419214217230873),(2745,17615851427885),(2746,55976405004),(2747,37722793996),(2748,12392635386509),(2749,16240656586797),(2750,16860476166309),(2751,25945781401),(2752,17622441762509),(2753,32140284584),(2754,17615019603507),(2755,15420595734097),(2756,10280715185572361),(2757,1182643179879889628636298),(2759,27431622797),(2760,34410425001),(2761,28494080651),(2762,17626207210149),(2763,7048439730082438),(2764,13767024890412),(2765,17626208783053),(2766,11413562613336580),(2767,8174891000975405),(2768,8174891812573229),(2770,31863166629),(2771,31326309001),(2772,8315628489302061),(2773,3418940147003421),(2774,14658763566213),(2776,3500503850672786564),(2778,4259470416373979850),(2779,17349448419532),(2780,20492642702861),(2781,166665),(2782,11439874102266884),(2783,3908838473093135),(2784,25028546304044),(2785,20492644013581),(2786,7222133280271),(2787,1370821349982082052),(2788,3842391033268749),(2789,3908838473093130),(2790,14389802781321),(2791,10280714513697293),(2792,7931629829963406),(2793,34280152774),(2794,10280714513697289),(2795,56569917463),(2796,1804118820297644554),(2797,17622442786969),(2798,10277415978813965),(2799,1911781414990008335),(2800,185127),(2801,10386619027722280),(2802,1895107531070524934),(2803,42024590),(2804,20555726346280),(2805,92324432),(2806,20218434833926),(2808,15489841577614),(2809,6062586482432542),(2812,64574105),(2813,66933401),(2814,29035413657),(2815,1996074744839839223940),(2817,8598479468276272),(2818,33065879190),(2820,12252776573075),(2821,4404720226808332),(2823,17557085577895),(2824,16317842282664),(2825,6837678436326022),(2826,17557479561867),(2827,26887639580),(2828,16934844335766),(2829,3357023152484193412),(2830,95907),(2831,2355461149094761022606),(2832,13273114617108572),(2833,30247264312),(2834,25854388240921),(2835,28398205812238),(2836,28398205812249),(2838,4476532892384790),(2840,8598675024415),(2841,8743226719769),(2842,2033040463473044695173),(2843,17419639777901),(2844,47270107673),(2845,2338025326048359846572),(2846,1144919119064312828208260),(2847,910436179242351141154992662),(2848,12668723873428),(2849,33878534261),(2850,24203260441),(2851,1206513609408294117520522),(2852,26130208823853),(2853,16380382765226),(2854,17350255012005),(2855,2208661533271721578537),(2857,16317309628629),(2858,4088065313485332),(2859,7261187830225472),(2860,51304494623),(2861,8315973705996421),(2862,24274782959675),(2863,6677217972789),(2865,4087238671757353),(2866,50685097),(2867,16380380404390),(2868,16933634019990),(2869,17061133849),(2870,1059658015080999497511446),(2871,16380380404366),(2872,17626478008540),(2873,12668715985459),(2874,7893691442184249),(2875,34410422329),(2876,16860475116164),(2877,12117892208749),(2878,17205013329035),(2879,24202298039885),(2880,26130202536507),(2881,4404724662284820),(2882,25952344736),(2883,17350253713588),(2884,16317309627028),(2885,17350238758565),(2886,8811240487490714),(2887,67239662),(2888,16864779537037),(2889,8672010660047014),(2890,8672010660047017),(2891,16860072462989),(2892,55652441),(2893,17349171301005),(2894,34291172033),(2895,4476393836261908),(2896,33887213236),(2897,4159734890115604),(2898,56979634),(2899,8948667204819533),(2901,17349177612459),(2902,4583128694715855381),(2903,34290114235),(2904,16310719302276),(2905,3248653896730564649),(2906,25952342688),(2907,51035548219),(2908,17205008345747),(2910,11060210012279834),(2911,11060216605472282),(2914,593518626070358726422905992),(2915,23667754636),(2916,16311525660298),(2917,34006197402),(2918,1163753641890543206732932),(2919,7931148401453188),(2920,8600477313896613),(2921,31863167139),(2922,8918651709774498),(2923,16655125145237),(2924,17488635873978),(2925,16310720350869),(2926,31327604873),(2927,15692244011669),(2928,15692915100309),(2930,6556961795026066),(2931,33065880729),(2932,4159739736125460),(2933,61165731),(2934,8951423231916661),(2935,25950240921),(2936,4205392174315573398),(2937,61182147),(2938,32808217236),(2939,33887192756),(2940,6486178581737525),(2942,8739634713),(2943,16860475116173),(2945,33887185059),(2946,4583551739885551135),(2947,1951464593711159725300250),(2948,4476807368434719),(2950,31998186126),(2951,44651150),(2952,8917412483279508),(2953,203458917956781115710903300),(2954,4602590134457166498),(2955,21998971410985),(2956,1197068966796020197710498),(2958,31870799048),(2959,8954178073624736),(2960,17614210619947),(2961,30254931616),(2962,13216715674176),(2963,9857680231117332),(2964,30253356167),(2965,24338846344),(2966,13217940406316),(2967,20023885341),(2968,12461891995784),(2969,137993),(2970,8736112393750),(2972,33065095815),(2973,49113769),(2974,3681987731756766340),(2976,8319272912771754),(2978,66974927),(2979,26267918565919),(2980,1206513303092462980527770),(2981,17062721077),(2982,151309),(2983,4475573907515935),(2986,7980198947359),(2987,4566279105339288226),(2988,17557348253851),(2990,14866129954952),(2991,16315023724741),(2992,66968763),(2993,2033040465122312136837),(2994,17555603374158),(2995,23380213668420),(2997,23380213668425),(2998,13218342797369),(2999,8601357806105),(3000,47277458008),(3001,6556671455029279),(3002,8878853853315641),(3003,21998972201503),(3005,33721477217),(3006,58029741),(3007,17345809563764),(3008,8881054496651861),(3009,6343643758606869),(3011,15970888650821),(3012,1659613643419167764),(3014,4600228303182784552),(3015,14045660893772),(3016,1007786222269805644811908),(3018,8989227292394658),(3022,30254928544),(3024,17349179181740),(3025,45666839060),(3026,92338785),(3027,10033600883601940),(3028,1154508851406093693460)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s42448,get4 s42448 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s42448 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (packedGroup 6 0xa77ce869c8a6a39a8af45a56e0527e084e67ec66cb3b7a9deb2c601f82d8f0a82946ff3d2a9591aec6ba78a46f71bf86f61c29f551bfdf5e1bfa01d97ddc761aee6ca8134597155a3010d6c04e889acf903ec0fa049835aa2f4357305a5f5005c37a0d58b51002c00a441859600180161ae400b43691260026a8b34185eeae76a4f218877d2a1cc2a2a16a3f2199ea5a8bc63221b62ef0a0a2eda86c7c221c6a170c98416abf886e102a6e218f8b321e26a071a4a5d5a75c29aa524a7f3cd8a7da70cec6a2b69a70efa10d918cb6e918574f5d38851a4cd20e85f83b2209a3320bc9a518c8c41a2e4a9328c86987070abcda4ce6e2100515b3cd91599dccb6e9dca90da4bcede1eda345a49c5da7f869071eda4c9955c29a1e6a555a3bd03244268e78e898f1a35cc268e8ad9d4e8c6ca4e868cf0c9a5918f5ca6eab2a3d648368b3221a8e5887e21e49568a3b448af28f98a0a2e1a8096dccdba6dc689b271892222968972e48c8da24cda234687661cb8e663658d562e18ec9a23ca0a6204a7b28b8a79a21deda1fc9e95a1fcdba165686b3488d5a36552231c49221865e19611d67e7259a7e5712dc4a11c60331809b751c0de6a7a984e27a246fb1be9e0e7df87027d546fb1be9e221bf9e451bec7121bea03125ac96a368683739786bd01ccd0e1c4807211c5b430189b4203a682f00885a2129681343e910ea00c4be00385919fcc82e83a67e73478d9d9f7caa62e38c7d9f5c42eaed410b2e5a252013810a25e5ce30a09f610ffc30e0e49ce208583b60ff67cb10cabb52f2ca962f2679b0498b9630c88b28ad8a9e4ff897a0b0a25206aa7993a7ce5e3a742b309a82b19eadf8279286fa80d679f759892a8236753008a7519d5c2720f263370c5a3355d0cbfe3008c0a5d0633710aa3359d4c166740674b3a69f8d6d0db4211b67473078c226b962e32dba2e19d0cc0a5e5a7378ba921231a66fb3a2aa197a8cb6e9de4b3f0e78b3d79bc42285550a379b9ea1328e1ea4289b6e32886bd03cccf624a80f2add88a56e5db961626123848a6b19b8c3920e280ba020ab6112ac44ea4984a99b3c0869b0cd2212a665361c8d82663663f337802e1b982eaa17878198ac30e1058409988cb8a0b3ac69097c1b2097661f1d2adbd982c0aa97ec05603a65db33b8d4624b8d85972ccf6262a57b229918643a5e7b94eade9715de7a71565770ef978f3d88c56ba440a72e180a516fc43202c44cb5e386c6203877a1d3875213384ca94e8eba3aa85be3394de337885c195be0327df86ee813654f1189e69949ebd68d9a90d694d20e489914e45e87fe21386b669452bb3ca882e0e795f22148b1e4ae65233a1a7cd944cb7e1ed8f1592ecc228baa33a9ac960a8e264af42992a2928e6b29c8960b0a0960921dc7c221d646b3fd83e1919c742b3c641f144ab9d901c13a0655f437d09f6613e9f297a8de62799852679c5e7b79eab521789dd179ec5ee1799da9715df7a715ab5179bde6e144850a7b25e6f7aa851a7a85def79e9dee2b19e6d8fbcd66a2f63db3d28c2e3fb8fa98f5cc42300a8658ddcc363d28fa18dac2720b65ec7210824d3f1d09a489917a484a2ea483a3624538c0a2dc8f4220a83a63f18802ad588520f687ae52e4bcb07c9ec61088bca2f48a562d283fd8cdc7d292b63230c3841a10263170158cee274a24324a88a5873c2ae75a615b0a7a3b5852c42aafe613f0bea95d67cd9f21d5611f10583161f4a13e047a1257e1cc0a3195f070a7a0e97bec3b220983f17bde402bca5ecf1e6a2d97b1c422ae859d30f099d1618cb5a6185ec33bca8356abcb6e6ab5ebf2d7a9c15e3c44e5e35eb72dfa7e56fecc066fe5d1b111a149204c0622045d13bd08a15742cc06b2eaee13b3c7363998ecd6f1c3b28d8a17e3d09bc54aed2ba45a4fcb85fa3623f18fca2ee9bc1740c626b588619715c5ea7625c0302684ad6fde936b6d8fb16f7c5e66165bdb16786961895bcb225888e28844db1b784d96decf2a3e15b3b394996922dca9e22d417716c817524fe112191893d4f1d3c66935af72dca41d6b6cefa52aaf296a9c7d6a7f4ba72a0a355207c81e0be8b6e3b7ac522e95a933d2a7f6b8a8e4eb8c5a772a4a52569acd2e11e8e25275eeceb1b89d50f7cb6e0f75a671a784c2aa385721de857e19686de348ac79696cb369f75a57301a4ed694c7921e05a4b0c4838d4eac9a605d4eb34ea8ea63398eb24ea5a472ada931238e19a34ea6ba2385a433a19a2567ce92e1d359df436ab9d676e0aa7f785d280355730c587d655c59d7301a2c9674c6dab0459a3190a01565cc4d29bb596f116ac8165ac1f62a28a5b2678a59656ce1a3ec59570be979162ecf3662acc06bb898a78478f85627c79e95e58632ff8ac9576c79e91a549f1eaaa05517cc52948541b2338ae5455e2b68f88282a93509f02685712a0c4d619a4a4b461924126ece7248e4943124862d24fc99e2a0a875197ea1619743df1eaa5150dbc7aa987427f1b6827d) (packedGroup 6 0x3fe8436368ab327c55663b8c927e64a966149fd6ca24483923b79662996ae3210d99221e5a906130ae761f1869e04a97b215f882e35cac5249fac49996cede5988c2e99699223fea99ab1999021ea829ab518e6e9049919996e65a20b97c624484220e46a270a68c16af5665b59899020a6a45d370cdc2a89566359895c5139c4e67fd65c33a9ad69925cf42b845663925a976b8ca9f61e59661925e976b9b645f3b7879e246592b5f196ca64a839e431640f18f87898e6cae2616626b0a0995584bc29a90d60cf0c9aeb29645f1b3bc86de1e05f0b0b48aed7c0c7d2a1e55933be9591780eec21b187c264ce39a9bb57cb0c3841283355d73198b028cc51a764c9b850e4d7ca64a839264a97ca4698fba9818c2e400aa35469d92a5f291a69818bd25759e0259855d746999225f1a40e7c051a764899524028181277d1a62774393bcea3fa2e48aa6a8da5c204988620e495d60e05f039818c2ebceab52646993e653ae029965e030c3840154ac82a54a57cb5f29929650ce52b6f593389aaba9647c7b692557cb5b297cabce993d5f2d7ca64895c61eda3fa64b8b8e925a9c665399029178796654a4cab9d99195f2d92a5f299078df8bd285557cb5b295c6641991e5f28ff6a8d591f2e3a45a8fe839e647aa363fd8e2a64cad4e2a9af3a7c299460a7a12e3a19e022729f027c6591f2e3a45a65359072e3a45a5f182faa8daa4e9baaf3a6479942a8b92e26416a4fbce839e0bea7be9baa4ce64498faa8bc7c21b1880ea93886d98dc6c61f0aa2d5a7cb3698d519b035969d2decc162de919a8ac51d747b91d6bb56f5f30aa7c9bd6ca967c16f570fda9e5856c7b68566f470e78f89bd0c02a4bead9dbcfcd1e2568d990e5c3962086a27a3b85918eee3ba0d05d1f74f9d321389d1d888cf4e888aa25bcdccc63bf86e61e06f33998a46f8eea46d890c062890683b10aa8398ddceb68dd6f2f7e985127e46f272a78a1d0b9c0820b96f231e596c9856c39e2d9a159bc5c04201283ca691699b30ba99a10997c5ba8c76e1dca3ed9c9c4268d4655babe888a1275f0710ba8957b8cc167c15e970e782fa9565e8b0e7a3b523ce2ea998407723c807679a5d0727da725476cd1ea0240efba8a5d901dc0767a585d237b85c6ba19ede7a98d3a8669c2e137855614c9d067b99e8a35180ae08d9ee297691da48f405b0ce805a03b501b3509019ba8eea248f6f0b3518506361abc2860507b3528a2e0748e3e4599079ba4d20638f6bc72e2a3d1892c50689240777a585d223c9e6a7a98076137855215585327419ee67a2a24b351892a340901baf1898901dcdee23c9e6aba180927a585d27a985c61279c2ab4b86ea7b99eee8929df6ba49eba1c99eb209a8d02bc2901a01d6f0b24a8226741624b1749ea6b4b9eee171809270a9ee6127873e3c29eb901dc0768924ca309a8ca1af2c4ee35180b6af26ef3150a44d6dbe1ea6db6e87ba19d75bb4c8f27ba4567159836a1fa5c2f0219c2dbb3c08aa31454f1d0854eab66eb7155ac21ba9d042ba8e1ea2626e933c29eedba1deea1779e95b9fc5c638a6e6f10b824d8fbc4d28fb6e3739baab9b8cc422b616e1707692a9925c29e9256e030a0a9ddb7dc79aa605a538668aed3f2c82e3f24b134b090c23d08b128cc4e4b0e99a5122acd1222a8e4a11b6dc77a09e6213a9cfd42cd0b27af488b0288889b6fe37e2fca7f5b61c1eeaf360eb305829e209a0e9b60c7d26b7569f23b89925a7a119b5dc39e57c88522c7916a45ba3628baa5b63f06d6b3d3a7d1b58cc3a3869b998acc29e8ac490710e8905b54c82e91551af107a35142cd1d646d9c212ecc2fa0e7882e47249e342c90ba46b92b63e18f7e2ec89e1b41c6aeb3ec41e21b6a0b54b8bbaa826cef308829ab4154633059461b30c7b69f8979196ac85a96a833dabbc29aabb833db2ec2d60296cb31f6ad69b28cc160a783d1b23cffa3226c83109a459b1ecc362fd5bfb0e79bf9a30c39e20b83da429a17e8d8a8c22c7a75da35c4322e487de0b4a8d60e06c6f1248ce59a6e69a49a668b1eca689b1ac1220e36c5f1a88879b15c8ba2fb8bd22a7a2b69bca79a09ca36a06aaf2294e48bb2fb8bd22a788ba06c8a15b06ecee945684f30e8e1aa1363230c3a321987cd369876c1311684521de624333da241a00cd4a36fa801b03e1ea86ca18232792558b8c7b23608ede8b86c0330c88b22846bef07e8fea2fa8bf22988b4a10361773fba175afacc123a1a49daf7e9fa186992199ce6723196bd73a587aab746a2f9bbaa2e2036ba38638dd28a085c18dbe36e4266b770a68e8a7ad6b670a0ade9ad8c06aad7cdba04f819ead5e1ba16457d35f4889e5f66b5306097c5ad1ce8a3a598396dacc566da6a773be8b517cdc5de7cd495332baa75030c952030890d89bcd0e89b466311484561986b1b3a18e8a5f66acb3158fd2b236aaf20b839e3caa346aa7cb1e8b769f72e4842eafe5c6f71b8da1a7cea9ea7da9f27ef6a9f7d19f7a1749f39)) (q (packedGroup 6 0x724a9864d380ca0ccaf6a2239c9200b804a0b7950a4bb94ae525829e10d9e05542c88e7249c1a54255bf3358cba71e550b542951e00b888e724804a0b7ade64c382fa0a7a30a793892a795550b2239c9253a53933af8ec21fe91d71d1886d2adcb622ab8c4223b91d5263c79e54240cba618ab6263a4760329481263cab6a619ec64e48ab60cca98653e9482549934eb178ede2db839e3029f8648492168ba922aa8b86a2509886e0bb898e1f487ce53aa0be82e53932ad83324e48c2e520a45aa5da90abdb53937b1a9852adc332a61939256f8ab697983e63fb934610e94a3967af9a505a1325364ab79a195be0cca98653e95262ad839a71894a2431842e4c366874e4948156fd3920cca9860f98c5ebe395be403934e967af9a509a13253a55bf56f8332979952556fd392a618c5e3ee900e520882e8205393a61939256fa6864d3842a1a88b6e7e19216906922a484a2ea3b7930e84bac1a0a788721e487ce3c7a0ba1f0a0be501668791d952556fc43653e53933fe94fa3358cca0cca476395a9864e4842a4c3539321a88660cb82fa4e489364d3a95ea4294254e4c32e00b804a0b7934e0be9ea2a5781c256f802e32eacde9c684a69a1939156fc7ba56f94e9beacede2ec6fa71fe8746724643390c8fbdbc5e3d21d28ae5b2fc7321cd8af1b11c2da2bc6b0f7159859ab1c88e00b804a0b6adee2bb6a270a6aca99dbc29e9db69874e0a5820ccc33251669470efa591524d49253c95324d5991e4c754af52b9495a0fce863df59f31b187c267c5f1382e9f119dfc7e6a0e674fa5daf8971edc7a9d3a77d6d7c436a8d4ab731388962ad8c2e6d74b170e783f12bfca6e3008afe2c58c62486a6fd850c126850656f2da9c2246da56d9dfc88e2258aa230a8a1595ac1b63869bd9954c7de78b65273e69c55531c4360f843330cc934d21dcc0a95a43330cc94ce21d94c6bd89381727edbe1958409531cc0a2db888e225a64e7e19526484a2ea8cea4765478f369aaa98e7279c1a3e1817a94994c521dd4fa0cc934e21da976547af669df94e921dd34e0cc87ee4c3a946547af8a3fea83e53a95263b7a552a899382509842621d69474d3888ea5894ea1fe9c92a48c28239b8c6da0fcc2e313a40abea677f738a9dd9dace86536674f06d8e21727e33a8ba8c0a0e98f36a63a3d63e189d2727652730ca83d82fcb8624dcc36223802e01289362b952f322392f24bb931a4bd8a6a3a1889e82f64b33a19f1182ed4a236093d1794d2f63a19319706d4ea3a1951d52bce8652b5bf32e5abfa706590f3a190a90ccc3325209bf24d39c6249a92128ba990e9989e51816c2f28cc5e5330283a649a92128ba83d60a0930e2e58126bae9c19643d4ea30283a649a92128ba83d60a0a7722238b862b98aee2f38c3639ba6aa6435bf30cc9c6253e5aaf26494c1643e85654c4f03a51a66131bcc229ac90ba4ada38924dec468f443335339e526fc833230d888e52894fa2dd8a7224d930e31b92128ba934e302990e8f194260a0a74d24dc88e2e2934e92c8ae50ccde52949ab0e2aa9aaeb7994ce310888e52894fa53a94c623b8aaea488bfe9da889e9dfacbe483921682e8f023c2942699e8d8247ba05a24d93d20cc87e24c3652753a94a24d39bf25209e5253e8c3a1fb94ce29c926a94992128baa662549930e7208f4a98eaf156fcde525339482a6194a253e951e53a8a72a488e866fc9211a61d4ce22394a253e951e29c8f36301aac648392128d8a33aa43a38a93a952639b94267c2930eb7e90964e0acfe4f45e535209e52a616f8b223802e01287fa724ac473ad82d9794ede62ad8892528af8a4d38b7600b804a4c387b6b1194ea0b78c160a7afa62b3a666531892224a8aa27946c474c387b6223802e01287fa72482da1d1a03e811891eb11698752094ce5289526a41930ea61ae6e4e06987549a9064c3a90e4b291c223b841abeb94c62648a6aa618a35bebd526a4194be4c36fab3d2af15be9cc1e2278acdbe8dfe280485d282b6f9f30c9c3dbe6cab62248b8a6da6f971089ed1be4c7faa4d9c91be3cc5e10e6f8b2e49b6942acf828ce90a9b3fc326951656f483acfd1bdc6f695b6f873cd8c22a63a6b23e1806604f8196be0e1ba8a66f7f0e7af7b8efa515bdccf56bdc5c9b2d99c99bddc43a0606f7331683be6916f6f3d5888e00b8cde0128cba3fe8faa0b687fa3b26f6b10c802e0129f6298d82e9bd9cc2670f5f0b2e29f0992cc2820e98c0a92c66cf158a6cdbb4eed279a6f63107ad85bd3cbe22f68b519a5cb6a9a56ed73a1af45bacd0224586e032099a397a5cb7e1ea9e95b5aef4e0f36c5330da3d1b12cc2a31f6b5330b8c7dacacefa403507b36b907989bc70a89b6873426829aa1c4ecf34d8ecda93c5f270b699b156a4659c2cdbaae149df310899247d89dd996c742aca84a5977e60297765ab0eea709598cf42a4b527f653927e5984baf3d28bad64ac29a96a5663990995149fd94e59899223fe927ea599922) (packedGroup 6 0x7bb5bdf2e29991499c8262fca37e0c58efa3d28f5a2f387821e387d60c59eb2a2192667bb8ec6b7b8ec2b268d1a3498b8a664a6220b09e6a7b99eea18c9ea6192864e70685126f7526739bab46a6a8b8a878a3d122add4e813a2963b0ac9a3468d2680f9f5e811a04a24a851e49988a98b7c30e106840189bc6567ec5beb3088f262f3a2ea8ce83d69a48f816b2e30a3d29aca6fa984d7a9deb27a98632a215beb2098f623d29a356b2e26e3d28f62210a30a8d9839e3d68bce1e7a5a284c9bea8ea964e5908b82664adae8b78efa0bc878e6b2a0398eae1329688f5a3d28f622f3a3aa6c48b8a664adae8b483627b663ab84c8f4a6c69eda2e4879e3d68f4a2f399920d8a0398d9cf4a6135beb0a69be98d3cfd2820631f186a9fa6535d137448e298c2cbf2a3362b33be87826b2878d7cbc51e7cb62731ad878d89bcf4a5de620f048869e1605bc320b9bc29d761f30b8a8b9865cd068658dfd870c7ca0e3616b87c868183ccdae2748dfd82fc4fa62160bb13eae9a62150f345290f115dc57613998597efcdc63498f9a3885b8f6e391057e9ca4a361527702292757e6ccfa13b8d4636142e70da82e5794c92a7945f935ba829e66b5f4302b84b163ece8663e5f3f02a80e92c9cb26b4651cf27191cd7cccd4a37e828e38f5da743d90760745d8f8029daa1779fbd760dd8217885ea1739f3d760dd8276385ca7695d8317485e67605f2b86da61e8f4412f2e5812e8cf5c7748aa41a99746bb1ae9c76783870a7915f2736f9b86870859141ec0b641e51cf74c892246291ce29e507b04e90797c4c91e5015ec70efa8dd7b0e3669ee5e873d88fe1794c06297240f301880f1793c1529d4572f2db972d501c07a501535f015935d75bcb5a9db5b7b3089b79751c3e6be348ab01e88a974fc316b605d3b2d9a2b174ccd02a265d1f178a41d549c5de54954cf34494cd6dcc5d26dc5d1b180a20d72ac51689b5c8f371a3dd518cb665185c7b302a74553bcf6653b41833dc8181719dc8e0325b37021a999379c60a6cd4c0f1859c6505cc17237949d730389d571ac7c6b0f5c632dda8212e9c6622e94eb330e8eb1706c66271a5bf330dac75375c26e3755beb2df9be96f9cf6289c5aaf310ae0d238c0a2238571b2dd971967ccb7ea0559333bea3a954cc3c685a552736e9d1953ccb7294554ef3bcaa793c1cefe8d34d7f3c18d7d536cc329bc54cf01e88ad44cc3b2301913152be0d2b6a94a31358789524c30ead6aa9951cd5ee0a796f151acf667b0541b157a465501cd12a9a846d1cfc09a1cf849d239c0962398a0aaa9a8c54fdcd06831539f58f9fd2555531f17985ea75b52ffb71931e4bf9e5d4c7c4f613c9d1d4c6cc3250652ff1429e85146c51a4bfa0f2149852274e52ff1469d327e4852a7e9451b14692fe13d84fa75452ff1469d3e1419ff5146c4f214084fe75144e714684e67d084f21409f49146d2febcb850a1469f994bfdf2a7c985267cc44e713884ee13952f7341aba9047cb9604783854bcd02612c52ef8318c926e852eb0c9adc94b6e1eeaa24ebf60c8e866114b3f3028b3d1d1ce52afb43331088aa2af843130ba804e0c4a1e5032c0ca547934e1d1a9860cc80ca4b694823179bfa94795251f8c6769a6474b1f8ac691d1e986032934e4b6839e0cc92ee4bd8746522931a0be87b61d2a3c253b474b4c6888e2e087fa724aac6be98e6e1cea7ce4bf95311d1e986032934e4b692ee4bd888e1d192ea7a593f63af87fa724afa60a0874a1ce92da4d3a9867a593f6308839e0cca6eeb9d880e4e786321ee9fee95fa6a53afd2eabb594691d1e986032934e4b692ee4bd94ce0cc81821d18ebe524aaae8c187b67944ebf3378cba3afa5e631e9c6256f92f264794e91d1e9864d38c2203292da4bb92f60e783322238b821fe9c92ab1828239b87461ce83d68c190ae48aa41ab30931e4bfd932bb052f70f9af7651c52efa6180ca4d392da0cc888e4bb947254194a2543882e8c1ac6239b94067c294154bbe986032934e4b69482547af662e49c1a6e0a30654952dba61934e03294ce4bb92da4bf94ae4bd54cb1f483162e2a8394bdc42ab7b839e22394da49a92128ba92f650a82ee53b87d2b42af9e2e28aee65394ca0a0aad14bdc39e10a94dab7b942649a92128ba888e0bba5323caa5b64bd94f1536edee310950654394163088f2a7f48e8a536a2ca6f9af9e4a89aae47d54af0cc80ca4b694971f7802e3378cbaa5a86c670f8ebe1d4ae768a884a54bfd2da95492da10a80cab7baf9a6fc8efa72aade6afc9f114bdcb8a8c752dba618332032934e4bb94964bd888e52b92fe4c6931e3caa5324b6a90aa5aa3d239ba499542cf2a93c54af0be94fa3ffa95e93d9425525d34e0328332a61951e4c39e9678094254bdc02e01282de33799f24bd54079da95054bde9da72a92f652594da53b9406302a871525e76e4b894154bdd2fe4bd82ee4b653930a190214bbc0ca2238cde32e92ee10d86a24e452ef718888e))) (q (q (packedGroup 6 0x3d29a8e604824e3d298123d28f62679829a0be83a652294863d78bea2f392e281e9a8242390922e0a17e8baad1e0faa52e0f38c7a0708c1e05e9a62287aca6388a4021a58a81536cff6b474fd73d29655290cf4a29096563f58fd210a87d274f864221f4fd731d88aa3d28a4258694da6a38f623d28f5a67983a63f58fd22f38b6e9409a826f79ea67bc54db2908fd63f48c7622a8f5a3d28f622f394da586abb67a997cf6f79a820ab9981536cfd22f3a7ca3d29656290cf4a3d89a363d297ce22a8a426a3a06e0e98c760a68fd63f48e362fa8b7e1eaa5026c48be2611a5164239092a4691b68ba9b0294b83ce2e79c7a05e8a3253688ee6af4be32fc9f59290c32e3f58fd231d88aa3d68f4a2f38c568138b828b19eb28ac8caeb29a296290ab022328be1290c29a3f58f4a6b48c1e94b90ae9068a422df87aa69ca516902982d290ca42bd382f281e5ad33949ad18a5cbce8138b820cb8f4a3d69eb28acaca632b8fd20f8a06e3f58e3631d88aa3c98c5628aa3268a5a34e2f884366984be32e08bea2f88bce83f8a22aa882da00d826ea2f634f0e98c1e6ab90a694b632732b8be22f3aab68f4803609b88bea2f62b32f38f4a0ebaac63f58f5a3b0a402aad8d5e09baf4d813cc760a6832e22a8f4a0b8a04e0cb82e231d829a3d28ec6b219e05857e50260e606f31d97ce0a6832e3f488aa3d28a66857a06e8ac59833b199818accf4a6c9615f29997ce3f48f4a2f38c8a6c9607b1eaaac181be2c60b8a04f3b18436660d9827915acb08888795f3c8aa31d97ce6b25f2f302aae16b2cf4a3d89aca68d87aaa955acb3d28bf20bc82fa103984d5f3c1c23028f4a3d88bf268d9a9694b83a6429a17e7d6a15e6134c773d299c522acf4a31d88aa671575f106abb559ac52a759517759a921131fc63a7f84c772fc91768df841245d8f4a210a0ce45d8f4a2108f5a2f38c7e45d8bf28df975e0c988aa31d88423d68f4a3d88bce579a2b2647adae66499ad5d7c8aa5ba5267210a0cd45dc8aa21092665d797ce599adfa54f9aca45da3cebd2ae6e5b95acb22a884e1ecabf65a357cf5d78c2249988aa3c997ce8ba91528ce8a7eb408f826b2832e8f1a98e40dc26a0199036a0d5acb308a33ab409aca55a97da1eda36e92e97dd6b2cc228cead022108182b7e843a92e95dd5f3c8aa499975e5f397e2b7e95e55f3d16e3be8f5a3d28f622f3abf65f881827a9884e6f787b23b1986a3a1a07d5d7d2663d888aa3d68f4a3c98bce5b497ce5d7839e6b290c245ba66a21395d21ecaf19499cf6222a92656b2cc228baa33a0f58f820a08e6e3a1adea657575f21096d25f39962060a93e926843a0a08e866f7995d59acb8a6fa5267bb997e134cc43a7bc4cab1bc9e4922ad26622a9aca3d28f5a3c98bce1e7ac623a2884e45ba33a93a8c12308a03a32a83620de99925d74cab3d288426b288aa1e7a03a3c9884e45ba33a93a8c1a3048e8a3df917248aa34e3d687ea1378e8a1e78f1233ba07e81e8ec2b268dae3508d327dba06e10f888653391824648caa4928eda3618b7657655377cb9fad499deda22adaca2fc88aa8df92660609681499c8aa6b281826b28c223d895360a08bf222aa37e4998f2659a9e2b3a2a4ea4ac92ae8a7922a7ad566b55b8e8a31b553754d8bf222aa37e4999aca3c99e2a77d966a0a6818294c957959acbf222aa37e54d9e2a6b28f62060966aa87967d78acf5a3d28bce7ac55372fc88aa8df92666b28f4a3d882e278a8ec654d5e2b813aa4255d882657d55373a69e460ab82a2550882654d48ab8c288a931fcc7e7ac8ec6b21a0b531fc3263d68f62b6ba2b122ac8aa3d28f5a31f8fd278a8ec2b268d1a1a784c219a820e15e5e2b210926610e8c7e31d88aa3be9aca3d88f262f39e2ab7aaabaaad826e130878d78ac2e23a29e464e79c9a0a6a04d31fc842499843a6b28f4a31f8b82a704c7f210926610e8bce9f788aa6b28f4a31f824608f9e2aa29a8ad78acf5a3d284c2a2bac9a837857922ad2666b28f4a22a8ac23a69e2980fcd5e2435e2b21087ea3b1a03d22ad2663d88f5a2fc9e2a22aadaea3388423d68f4a3d88bce8c9843922ade2a4998f4a3d888423d68bce8c2843a22aa3277aca04f5c1882659e5e2b4999aca3d888423d69e2a0f988260e7843a8138f5a3d28f622f3a3260a69eb257d63273088f268c95e2b3d68f628d9a30a78aa04fb6b88ab210926610e8efa3d28f623d68f5e2f382e22e082e221087ea1e0831e0b6aab60208e6e1e788a978ac842499a04e1e687ea78a63674998bf20a0829aa33a04f2108f5a3d28bce10e95767accb8266452673be9aca3d28f623d68bce4999ea67ac8e8a6f78ec6791a04e10498355d7d67a106a49a5d7604f0ab84125a0603f1e7a04d7acdaca3a288263d88f5a3be92667a98f4a2f39bde3b19e467ac82ae5c35eb33d89a1d7a9c316b6b83621e052676b281824998bf28df8f625fe52672fca37e3d28f623d68bce2099266b6b9bde3b1ab46) (packedGroup 6 0x95b959991bc15a7615fdb05685c17a2cce63d3cc363d38ea23ea5daf69c803e0088c36aada69a2e1a8c5768e3fea285d9b0629d8d765c8327a25d8f0e782fa91baca103dcc4203d5cf38039dd61739fdd739dce613e84f673c5ce7739852a7665ceb73a9d961419dad642c5ce77658ff76398fe64285ce774590b7f698ff17a85d276858ef00f802606f57af2acac7939acce23bc804e1b88e695acd8fe64296b263ba64e5eb674700a80460ba612b0aba5a684aaad19cde97657966871f4887d7abc2ae0a695f57a6c4c24ba5e772e2a6d975ec31695c84c2b72878a09da85d75cc07675e9d727ab5d8701f81bd75ec0767a65d731729e754c7e68661e51c7471931e79d85e275e51c779891c675c5d837609d859bccffaa8a66db30da706bd5ac519a6cc362bc5f37bd5a3d176cc4c29a65d9f09e83c9761ddb276185ee7cd5d8776185da767669b0888571574c29e5746267009827a8994d9f3558d9d9a4c2faa9560230bea0219a1e64e5e16683302a98a0f6666f0d780820b6666b34da8fd95fc53e8c0652f021849d81fe4765df5de31ea829a2dfad69764c67276485e61789de180eda728daaa2180ac742abe4ef7365a1de3bd5ff73488d957d9ce4e3bdcef6a205f4b0a0ace5231c8c625f5c9f3be8326727878978dc3e20ba5bc33d5995b30e99596dee03a7db9b7a1c2870681fa27a78d5b7b80e9f6e1bba029456c3a645650ef2fca625430eafe2f4975d043c42a04383813bacf5636c4ee73b985161489f493b9dff61439f6536dc82e9d78ee63ba8b0a3ca8c46308839e8c192ba6f0a8c2430a33a47c9b7a36d8cfe17a89c243b5bc30e79bc1940cc32a2764fb2e5a6d9058cbe69d5815e0588249926c792a6e6493267a681041c7e60418381907cf32a128f85902c4367b463ab308af117f0cf622085db37609f4e7f085d676c63670fd849d8d3cc0a99ba0c98c9ce0e288630b1e596b18bbcc36b88562b0ec882658a62b3308a7598a5dc9298bade9857c736b3c506f340806e2294ca741c906e449a1be1af8ca6164611733e851e831606f02b84ea03a587f32b987d813c50635a5fd304f84ea1759f257d6cc3a2874d6b0158d697a9c07675e9e9a1759e75796cd221558d9909fe226895827d71ecd221558d956c0cc3a285581313a9b4131dc0ca9248e552f8c5d26dca9921a04b9b302a7360f34a433aea3e522aca969e24357290917622a8b9a6048c760d58f263a2a49a5929e966c048ab2f888a9531cbea2f3ab6945dc8aa3fd8a4245d94c60b8517745d88aa3fd8b9a2908c760d58f5a3d28e8a2f39eb23b1963e0a69e5945dcb9a31d91766044b9b29095e60d58c7660488aa2908b9a7e49c7978ccf5a3d7a39eaa45c7b7a99c7aa529e317a9e9de5775c7b9028f5a3d88b7ea5897dabd487921ee8efab4984c261a4b9b22a8a426048c760d58f5a3d28f622f38b9a7a98b7e66ea40a7ac97e20a0adaebd4879295c9c797a9ca425794b9b29095e622a8c760d598120e98c226a08b362e1998e425840261c49572558b9978cd5e2a5899a974def862015c7bb2295e5508c3a630894229c85bdfab69e696c0e9d66105ad32e0aab5586e082ac2a035487c01e9fa51770e9aa492a0e4fa9c84a430d58c7660488aa45d8a426b48bce2a08f265868b562e2921e6c34a430d58a4245dc35631d981245d88a96b4cf2645da53245d8bce2a083a63d68f4a6b451772f38a8266e83a63d291766c05ad36b49bdea929b0d6c0ec869aa5ad33d68f62b6b83628b45abf0da84ea757553754d9d356a3c4ce1e25a836faaa5969cc0229ec582fb26ada122acc760d5981222a982e65f8c223d68f4a2f3a4ee7f492b242da6b20a09bde69f5a63359878d679cf4a40454db53686f5660c44e34e908a9b78ce560bc8aa65f88aa0d58c7660483a6585927242ba41a48aab75604c8aa3d899e20d58f62604982e2909a2960bcf626048c760d58bce9028a825fe9e9657f517745d9269604cf6265957cf1f39539318d8a6318561b3d68f620c587d28b4adae0e254db0d886f931dcc765ba4fcf1f3a8f531dcfce31d976d522c7ceb4a4fcf3d2948a3b18fce0d58e8a3fda0b5522cfce3fd94c53f3c8aa5c84c775ba8356290ce8abbd44031f3a9fd0fac7aa0a88e9678c43573d2977a2fc83ea0d5aafe0fa83560c38c7622a8f5a3d28f622fc8bce100841a6a38c0a67983a65f3a2ee49a43570fa8f4a0d588aa31d8a425229a960e78f5a3d28f622f3ad1e3f38ff60c587d21e0adae6f7aa4a6c4548b3d28bce60498462a0cff69f2435731d8f4a0d588aa6048a820fa4fd73478d1a8f44a833d28b6e3d897fe0e98f5a2f38efa0c587d21e0adae6f7a15d0d5c3ea31d8f5a3d28f622f38a823be83161f48782b6b9bde3d28b6e7e192128ba839e0d59b192a0cf4a22a8c760fa8f5a2f3a42e6a0ae5e6f743eb0faa30a3f58c761ea8f4a3d88c0a0a6909a84592120bea2ea94b97fd0facf4a0fa9b2629094d90fae30a31d8fd629088aa)) (q (packedGroup 6 0x4268c0a475829a485a41a0f751d760eab46a1c51bb58f9ad646e9a1e0c98c3a3d5af720efa35294da902b0e881620686de475886a219864a1e28efe835a3563ec8d363468fce13998c9475cf5630ea412acd8ec946eda1e46e912146fd83e84f99b546eec3a46ccf561b187c28e3877a16d84d61938eb265a80c9466e172187512342692128ba99ae84b983540dc1aa961502ba8fa0113edc39a9644f6f0a697d93c8da225c195f6b3b995d398ce6e37baa061d54af737b8a3797587551fec4321a4addd1f9c12693e43131068b927c0a1260209f610c2c3a629f8c229c8a6b2a63a5b240d42bf09a9121058cc2eb23403710daf3a2e08c2690287e600d834a28d40371a88436bce8c261f98da238c8a969029cd62e08ab231380368e8aaa240a816105ac62e05a8619058e83a058862e05aeca6b55416338aab0d00dc436bcea40ab6780360af8c2638c8a967358ab2313816205aad420c4416b10daf3a902ad9e4758035058c43638c8a9691a8c2632c80363ae8d2632daf3a902ad9e0af830a1fe4037309843691a9c6638c8a969029cd62e0af3a2ac8c4eb7aa3d28a5809e32c8cbe00d8af698dadb2aa681622fd89ae05781692bdcb82309a40a10daf3a8a5aca632d8cb28f4adea02782be0c28e322a5a46a1fedcd62ac8c4e80e8f6e64999028ff9c5500dc43638c8a9691a8c26902af3a8a58cb22e08cbe8f4adea02787e60af9c667358c4e04c803200d89ae849aab62aca636b6cab151f9c4360ffc6b21f3886d0d2e1b6bc54313a22a0390afe40a10daf3aa3582be1f48436bce8b82309a40aa358a367358baa0c298721a890a10c2c43691aa40a735af3a1ba8baa2bd9ac60c4830a63987a6360a0450c2c30a1ba82bd0c2c3120ff8c26902843691a8af66bc8c1a3a28e322a59b0abce9ac623b8b7673586ea2ea8a662e0965a1ea830a63986b2398ad9e0a087e62c787fa4a892b24ab91b68a791b2718834a24a91991fec43691a8af60ff8e8a9029af230686ea8e2ac9268e87fa65447e710da46a2bdaf3a6b183fe3a2965a1eaa40a6bc8c1a2dd86ea67ca5624a09a3a8ce87fab2499510c4c3fe10da46a2bd8e8a38c8a966c2af3a6b18a661f4965a0c287ce639430b2dd8d82a5e80de3c8928d0afc6a210daf3a735a40a3098baa5459c662e0a77e1f981220c2a20e39882be0c4a1b6069af91398c3f6a014af70ff843638c8a962e08af6398a14a58da7be5d44e630ff8436bce8b822bd8e6223babfa589a7be5cd4e6310daf3a2e0a40a38c9cd61ba83fe2bd8e622648ede3ca8baa299a47e38d86b226f82169c64e636a88b763ed87aa852962d2bdc3fe10daf3a735a40a1ba95167198e322a58b823988af66a88b763ede43a5d14af710daf3a2e08e329028a967199cd61ba95160ff8e622bd9aaa2dda43a5d44af70ff8c1a10daf3a2e08e329028a967199cd61ba951639889923ed97363a28f2a311a43a9efa2ca2bd96264ac91fa524839e6064fb73ed83fe3068ede3a28f2a2dd903f36090a940ac86eba8924d3edc436bce8b8238ca40a2a59c6673586ea54583fe39898ae2dda43a5a94e633b78e8a3ca8a661e487aa1e998b662f95a662b899252483167c0a1e623b97a25a98242085a47e8c48e36a47988d2eacc262e0a8aa3f5a2951fec436735a40a1fe8c26bcea84a64947fb38c8a963098b82bce8ab2313a1b60fd982e1fe9c923348e6280e4a370fd9f2ab3c960d0ffc436309af3a2e09cd6902a46a38c8a662a583fe68d86ea545a84a7199b326b09aee6c195125468c463b78b7623b89929c9984e5de8fb65958baa38d86a240a8a36070866616785b249f831236898e28d98d825b843139df87e69ec830a0b3831140ac4367358c2638c8a966c1a46a6cc8a66bce9ac29029aee1baa84a544951a3118ede2dd88ee0ff9a369c9984e5de8fb6595839e46e91be8ba922a5c698e21f9a7b2b428282ab4927d2eac99223b8b763b78c46708a47e46f8baa48a902a5c682f29df98e13edc29a1ea82fa0e7a516423909240fad4646d91ee8ba929639ea6fe6f8aad23ed8f1d0ffc43691a9cd60ff9d965de43ff30987ee10da1562e09cd691a8e3268d9c660ff551732fae068a543ff5959b326b095162dd87d285283fe638984e360ae9d765cb7e1ea829a6ccaf62765984da12cb82b43aca68a5545f30a945da10c04600a83620b6683ba7e861a61658fb3a298f9a08c45a11386f9a05dd6a79085de786425b7599f82147a0a5095c25a01f82555d0d742319600f2dca671691c0ca3149a457dfdf7e80385e277567eb2e2836aa39437f2acaaa261940fb0df80f99ecc42a1f9a84132accaa80d678ba44a9e63e95f53007803206f5d5702b8d46a9858878829885752e012642d90a7f85d2b7529f6a7d4852274a5d4b9e29d561429d499e2c516a32676f0749076447676b3258e3d9d7dfe2b90a011294c8922258a52032675b1579c299d4dfee76e85ea812559f1b4a215566c15a8a18de23eb5597565959e) (packedGroup 6 0x889550b542983558eda1e58e96455efc3de69f564760dae326c3563b0f79509577ee560839c69542da7eb7e963d466cef21e047e735c87e5318d19a83e43df31883de1f49ccd318c42a0f7d7625428c620f795773fe912310dac5d318db1a55d91223189ad660d9b1e0e78f2a93c98065f65577448a4fe0f75123448950bb8c83dd4e7c43621f512358f91225ef9a1d448c3de10d9b1e392c6a221fcff63c887c221f43df5d8963e39291ae6c383de3929122b0e86c61f0a38e9bba52a205a5fe16d84d6192864e29880cabab43df0f791ae39251fbb3b99ad0f7c3de55d839e5908c626b58e4a47e939e57751fb78098065429645205cbea2fb88150f7ce4a0f7963a47e983a4e4a13e66c51fb58e91fa3189ad658e909a48497063929807210a2a202ca6355c1e33a8baaa090f7d63a39283de78099ad58ed63a60c8c62392839e6c49ad67a599aa7809b163caa4f25c1567b2fa8fa93c8c3568ab4e4b68797626c38f2239298ad587ee1e95cae5616886caaa153773ff9c0946fc3a654b4f235d89b0e3189ad64dd91be3dc8f2258fa9d666b53770e99a1d46fc7c26878c1a3cd963e426a4f2483921264f914e1ab91bd321e3ee1e24c6359e986a4dd9806587a6f261a961e601967a30a8c869c9a636318586b58798069bc961e52f9762601967a98d97da6c6583f2fa8bee842580710d961d5f6d63e7a599ad59ed67a68757078a899395a7e04a1799f5d59ed61e52f961e59e970658f9b1eb3598365a7a4295c1d61e109970658f97bfb3598355c1db1e59ed61e3fd8436a8a561f26c81966c34c6331897d945dd176b4e55d707b83310c4c7d2b048311421c6b6b844e0b20ca081318d67a55d983e9ef98392cfe19e82d49573018f3631841975d8801b006a63a06542b7a9b81da1024197255801a38283a6302989e0659a7e0ad9835065ce0a2558196006989e3be83160e98c0a31790122cf983a49aa6aa3cdab1a48392121f2914e8baa33a0f68f86959878a3f9817a37b86429754b3f382801a255819669f832e2099b1a5c19269065ce0a006895662783a6302819669f97be0adc8264af885264f8676afd98c9065ce0a006895669f983617183160cb83a63029ad658a882657587928f183da0a08066587a142a848c6a2cf920e04ea17e065a3324178302421879e0ad57bf5ef87e2afd9799575d0a68baa17e48495d55f2c356a15571b19482513f0c122b954e4b91d9b19255ce0a00689561f4a2d291d86b60e98c0a3f08e4a49a920e484914e8baa33a0f69b1a3cd97ca3e14e4b0e9994e49a8f363924fc30068e0a25587d28b4a4761ad83a6171926a4839212453a2ea8ce9b1a3cd9d35392d20e484914e8baa33a74d4957382801a62787d2b0494eaa85401b38283a630287ee3179ad6006963e7cb909a484a2ea3928c563be8fc20c9a8ce1d194aa2f48be62fb8bf20ee80ca9fd8e46393a0ce0f6817a66ba5469709a92bcaa0d61e585c28c99f5a25599825c69ea53f0ce0a006963e426920e85f8c5e10e8fc28ec983540bc31e077aa853f0c24e6014e4b58f909a382801a40b98360c99a7e6c7920e8d88f4220a8fc23b58e4940bd09a483a17e993a3b26a1401b38298ae58f909a484a33a8ba920e453a17e7cba4763029ad6bd89b3a0e994de5399b1a6be98363cda6b2a638f823e1a7860a5828607181ca4a3801a417902e61a819546fe33a8ba8f3646f58afbd8989f6c7a64e60d51bf9ac8f827d283a646f880561ae8365f2c5de201571b0919d815c1d20e484914e8baa33a0c251bf16191bd382d7623829a1d5b8c48a4ecddb27154e0b38293b25f2983557de2a264f509f130a7161a7a57204886da699909ebae53d74f586c6943417706a89a60f181de05d41bb06eacb5545d51666b551b1e78859545d89e49a53b35458e0a3179ad60c59a7e57dae768a8a59e1f2ac124ec900654687b2815882e1f899454ece2a2b9d8f061e587e24ec55f769f8c5e5b8a51e4018ec657da5a220b9b22b76a0b55b8da7e5b8abf65c1a56a1e557071f898c95b8da7e317900eb5896e21f5abf295c84c29c58b463bf86da048869ebaea16e0ba809e9b456e31e587e2634882e968986957dd9b66fe99b13c1cf561b18f0620385b63ac551b6339bfa63455174dc8e094dde38260d53731f49e2d4a6ca620325297026929946fe2ea8ce83da3e1817ab3d4fb73398e16ba04e0b5d88e0a6874f6f3ed83d5382ce0a3dba582317843a317a51e3179e9d3dbe5823828c5e6b5843a3dba956bb0a38e377ac3a3d59f6639480ca3ac4f6f3178e0a10e963e0b893723db8fba4a5824e5f64f6f4dc8c5e4038f6e46f537365da13e60147af1ebae2d4a5d09a485a41a484a2ea2dc8c0a0a6879a77e83ce0d1a67294583d620f80560bd82fe4dd93720e8aeb13dbed523db9e0946ecffe21c4e0b46e9a1d169ce0a169862546ed1ae46e8c5e4a5951393d9e023ff53933ffa4f54a5d63e46e91f94a3c2964e451fb0f799ad475cffe91143df)))) (q (q (q (packedGroup 6 0x2e083aeab1884258b963644f82827ac86dea3792de889a3a20fd80a62ea96266f98a6a1fa9e1144fce8a1e78c223098b820ebaac60f5913e8ac90ae42e86b645b913a4ada8de4b7885a1c88f7eb24a22619c845e37b95c6aa894a57c0c39e21087b67a582fa8ea82823099eb21b78b820ebaac6a3792de889a3a20fd80a62ea9be61faa6528115be7130869e15e4adf8a78ade2e08c260ebaac67d282826f996562a882fa655908e424a17e8baa7860708b7e1eda5ae0f3867297b5be769c8c262e0a3a299ba36a89586da6f94adf3088b8230983aeab1839e7d282820f590ae90699563088b82ab18c260eb9f4a0a083d642e92b669c8efa2a89f027f08e6e2b78f7e37b8a125798bee44f86b6a375f4b3d8945eb7aa8a605d9f498a7c422613842289dd57e5f88c631ed8e8a318829a2eea2b28ea92829f8620f3ada3d9851cc262ac8c4e2fd8172206612f3fba2c63ada37627c9c91849cf562ac8c4e3ada4d627a9c91840ceba6fb60eb8d8a4ad4c6c2d64c65fc3210879235f869e7f05f4b3be8c262e08c4e7ac9f4a39992dd7f0c4c2a45a3a20fd85717d2cab28ad931a243ad997c0cefa6fb946a36d41df0ca831e40d84c21a78ab27c095de07789a619a865a2878fd2ae85f0394e931a8955edf979aacabb05ebf3be87457a9cc220e7882e8c18f2a39badea0a0a2c1674c2c26745bfb20b9bf97a7ea4684386b6aae839a8dc5e833098eb694282c60b58eea724a0fa040a8c5278cc2206289e254b5e33308a7f2582a305517caa23098ab2267945eb9483c240da8528894a4f0c9842279badbe293840978acfee5385e0b2e0a60610ba8e69735dfb2908ce562ce17e3108b0e8cc4c533148efe62c4623aa883f61885b1f2649b1d77cc892225929976ccf4a30da2ee9cfa3e53f8de323f85d97834a4d5760cb322d3933a9645d373098ab2313a606705a3ed735cc1ebde56938ba9691456cc22456439785383963395c1710bae456fec39eaa789196f8ce6e9085b8338d8fc96c8c20eaa382ce0e35b1f29aa7956c6c2ce4c65b0b9fdac125455afb5f89f2e55f5ab39ab8db7545a8811c3cc220e7aaae8c18db61c3a4416aac2fab7d4c6b29b8c6aa94533b2f4839a4ce521b1ff91526aa4c6b4868c696aad16e2134a5729580c96a8e70689d562319d97065885a8722f8aed699e2b6a48a3e1688c4521158659687e1d638858cf30598cd685cb920c3841a1f2a37eaf3ac1207e80ca9b85a0f032aa8d310cc42a1959ff2f48bf2705593f64f875167cc1c238d867219dacde6534c6f0a08c6d679c1e6aa3ac2612393ad66dc122bae59b38a9862166addf256a5983026862d657c2aebc15947596985283a9a395f5cc165fe97d65f84fc762398d63f195a55f5c2ae8f15087b8299161e58f4242195715f4d7d25f5594320bad7564fe5e21d3592b0efa109634c6367f854730ab9471633e2fa7af4ad3a6f8ad152bcb926e083163beac0a8c849439708f4a3beac0a9fd959254594ae25053a39708f4a0c587ca3beac0a9fd9592959878a52b93a1385ce169b9474b2cc8b4e1d24ea73a9a6ad632e97262fc5ea3e158af20085ce0f648478208846814589f493a83961ac022129583b07caaaa8fd5837650aa6e032a145601ddf67b78ac67bb57db3f999e63fa57bf4688b4e9ed575f7a09eaa1419cfd5d0c61eb7f8625545ce52032a39d42cda1667f90b268354eb20194e7177af85538caa2b1254df8a895e5439d75e2f4a2dd1e6c79a64a4c63308829a78a419743994de06583deb9b90e5065d0e60f79b0e0658c62537e63a60d4c6369f9b0e49a92128ba8b6e30294e6537839e54b993e3189b1e9dc8e92687a2a266b4c6369f9b0e2db94ea538abf663287b283b9a1e7d9a51e8a8859ea919516aac86de19c8c6158fcfee840ae2a90555f707880d14a5c1221a7ae76afc87d61308b3295c85724a5aeb94e8c4d219393a1500e7f6679ad1d439d5f65ef963e50090e66c7a90696e9a1d439d5f6439a81e50055f75ef963e439940260d87b68b69a1e0be87b69caae6a6c7550b18685aeb6254035ef90e66c3963e5009a1e542a58260d550b426921690692128ba81961ed839e0be995654ba98257d9f91500db0e58f909a484a2ea06594ea53883dea41950a7cb91be6c799ae500993d318e0d231856430c9a8ce07b810222e92a9587c7c658754030c9a58e6a451fb2a58e52ae98b46a2050e70f790e6317901269f91fa59097426c8a9065009a2296098395d0d6420f7a5e6688adfa833983947ed0e606583de69f8c5ea7689b25d092125c1963e64f91fa5f69b1ea41a2a268757db0f790e631790129799a1e8339509439db1a0f790e669f8f2a58f9b0ea419a1ebeaa5ba60d563b19587ea1e250e75ef963a6c783de979901296eaec258f94e253a98366c687b60be839e06097da3088c7a1b1a2a2b9d92de64f98ca19d885a45a916e45ca17e8ba970648aa41a9e183da6b590e699781c205e80d66ac825218e9fc2591c8ba) (packedGroup 6 0x293c0a609ba50a0a0ae3255fa20e6fe9659268c82e0e78f726f197662c48f42932a49642991521e487b21ad83ce20095a650e85ce49f470f0efa12509bc0a630989a22a6a7de3fb826e57997e267287b6329426f0298c262688a9a9f78fee1e7826e3dc8b82293829a29fa342a4198265fe8c1e7a7927e9b6818a0f390ae8baa41a1c3916e0cf8d7254680d619d9be65e84a9b3099e6e268ca9a26887b609baf42029af8a2ea97e2329a1766724bab2a689a21ed826ebd080a6be2a5ba85d80c12a6ee32268829a1ed826e0298f722e08c262a68a7e8d0a906609981a5fe8c1e2b897a27a7927e9b6818a0f390ae906870e0cf8d720359be52a6e6420294a7f2df87b66149af20e79cd5268d5e6b8c89a23ee8a4d268c0a61c7e642596426f029af8a2e08c262ac8c4e1c7a0fe2a6a59a8ada3e222ca6d669c921e4be8ea23e68a12aa8804e268826e5e1471f2ea8b82029af9678a91fa1c799ca32997e11c7cb825388aa247e829a2dfaf96029af8a3dc8c261c7a342a41981a4df97fa2b88a7e5e88e6e3e6869e95aa8fa49fa6da4a09692715471f0a68b820299e2abe28c2661495227b39de26559a3a05e909229f913639b8f9a1c78a1e1ad881547ecb82029af9678a982a55a91fa57b582b2e080a678a8a4d5e1cce623e8d5625d4bab1e787b65794a4f55f899659640c3672a4ca65940a703080a60f88842400824e6138efa2e08c262ac8c4e0c98a4e2d440c302983e22e0884206080c21e4879e1ec8baa2ba900252babfa5e14bab03087b61e480a606083e22109002727957d030c0a606083e22e08c2621080c22ba831660a90023bea15690aabfa7829d362ea8da67ca9fae7dda0466af97a160ac0a60308c260c5a622bd983e221090023be94aa0ad40c302981823088e322e08c267478a96855a42a03083a63cd957e92ba4ba89d9282424981a60a98269978c425e887c66f340c30299d1e06080c25fe5d1f02983e22e08c262ac8c4e21083264008a4ea9d4413104949144cc82644c4f6b996849d38fcd4a38f4deb3da8de9741cceea785bef30ea325473c0624734ca31bc8ca12b3cc162b35b1b141a5d9698c05e845506f274906d62cc4369bc52bb1cdad15153c60e15351cb3059d39432c06274c4bb333e9d1d2c3cb8a6c643f30259d05099cf2a308882e9d892c28ce8f8662c8c4a0e78ede4728b0e47c89c24ae92ce43283f28ba83d601985ea04e8bb2099ac62afaae25630c04a98f4db3b0e8db1132c7c6132501b141901962ccc22a30582f1f4aa15375cf623754ca313f8ca1582ccfaaf255df8888fa52b3cb662b34b1320c8b1144fc2a2af540c3029913e2ba83168d483e238c8c262e08ab22109ed2bce8a96a7d824e7829f2a2ea8da64008efabb09b6a74d8d5e0309f767579fae13a97a156fc24e55f513f029a352210824e61380a60f8a3527b48842093900244fa2754c2cda693951fb20b8edeb16891a213828245cabaeb7a4667a91859e1b499e61994f671338779329cb7e0e7a7ce20b8e6ead9a3b529fcc262e08c4e2acaaba6b4946a6fb83c20c78a7d2c2ca2e7cc4a7f0e58efe69840a710b80a5278c316870499720b879e917a0da9c0828245c8b02b7a922a63046231e787b2afd9871077cc228b2a72260040a702981de188965659695fe83aa90d188c0a607787b61889b329329a35188c622a41adfa1089851188da3a78c84225fe41df02981de188965658b95fe30884220e98f3692b957e62ca4f285f914e8ca88263d9a3327be899629f88020c08306329462310880a607791fa2df87b63098b823088c622788b0a0e98f36b7ea4ae92e98264e0937e45b909293c885a5f195de5e88ae26069a76188982a1c38c4214a8b0e0d34b0b31889e23088c262e0945a5fe9452682839e0bea3aa0a0adea2908e6e3aa9516bca8f262fa9bea3e088aa4a092a2684a5122c28c413d9eeeebaa916e39ba2ea6adade9329cca607441df0298f6659593064c395fe108a4ba55f916e209aeee21395e61ec81de5694f6710880a656f8f6647ed84eb7e9a353d9c7b631889e23d9adfa69986224df870e0778da53d9cb8231889e230997fa514839e0bea3aa0a0a2b607799fa2b8988d278d7e2b7e9965077caa22e094e23098c4e077470f48aa9b65828f11077c1de95146234ab90ae92840a70298842400a2c63098b8210894e29f78a960918232188834a1c38e2a2789c5649f49e31888c262e0834a1c38e2a21090023d9839e7a99af2654ad4e2784f6760997c6af99d92806470f3098b8205a4623309a84a1c3862249f9c562b7e706be446233098b823138ab216794a6188982e63c8cd23d9a0391c3cade4c0930a579957e1c396592b7cc625f89e3267240a70298ade44fec3a3d886c63bea6b647e92de36d80ca8518eba0f19e792b7ec3a3d886c63bea6b656fa102bca40a78a78ade9798c7a02996569798c7a02999c60bea5e631e80a60e7829a81e90928ba83d63079aed029c39e7c095e647e8c26)) (q (packedGroup 6 0x11f861905fc17e029884b210871f0f9890505fc17e09b871e55f926a489917a485a67a484a2ea48391b63028b6e17180a621093064c3965a57f9402a5ca3c638d817a0198282a339ebe2f48bee58d9a92579995e546819676c8b86589a56e29c88ee8d7962e2668e1a288889aae38d8224c471f05fa9a655f426f029964905fd65a55f80f749980a7029884203d817eb9b81963058f72230871e20ba15a09b927e20495fd09bc0a621080f6b9b81961c7882e85688c23058b6209b95fe5798b12925a4ca84d86b61e487b264f847a569471f212884203d817eb9b871d230c0a621080f605fae6e0658c160e78f72231882e85689a249f8a4e29f962e06288c219d8a9929fc842b9b930e4c1882eb9d8f060d4832a59195a65898da2360a071293c0a621080f6b9b8196231882e8568ac9268c0a621080f6b9b8196231882e856826e53748c7212817e21080f6b9ba72a596484b02980f69308195204c82e0e78f422c4952a8ba915262b41173058c1e6b540f7204ae3205f8c2e02981162e4884a06597fa0e98f42a4392c252f842e6098c8203daa39212c116b8c817e09b97e24e0937e4fa4117204ae32268ae3209b97e2b9d8a4e05f826eb8c884a5f88c2e029819655f870e39ba0fa970981a2a9937e4e0a2a204083528e3987eb08a22616d8ce604588c5293ee32212826e606937e4e097e205f83520409645212c812b8c884a268d57ea4197f9212c0a6065ae3255f87b605f826eb8c97e20a78c160d4839ab9da6a603797a1204c17e30b8a4e26883a6212817e30b8fee9f78baeb8c80a6065826e31797e2606957e99d829e1ed8ace9998f8a5e898ce342881224a87c66098aa281749a3b8c884a05fa72a5fe484bb8c98511c3cc1626842ab6e6ac3a834417f02988421c38c463b7884a0e7826620bae6e0658aae305a15a4c5931205f8a7e580417f09b870e2128266210ae6e20b80a6065a15a57a93124c58c160e78ede8a8ae7665395aa66a95f265088c21ec83020c182aa05fa162859a34640c8e763a38d7a3cf920129fcf422c4a6ea54a926e47ca2ea45483020c181468f1a97220082aa1738dc1212c84ab8c984d28fe90668d484b1c380a6308884a2e4a63a10b8316a7d8a3e1e487b20e2979a0a0899528fc0a64a98195265cb623a18ad1212c70e02981964a9abea20a87b2647884a28f95a5212c0a6065991e2b2470f210870eb9b870e265a63a613470f265884a305870e0e78baa595470f265984e1c38a7e265884a2f2842207b95d6101840aaf88bf20bc8b4e2a98fea38d96560a787b6bcc90b129fc8423b6ae6e29f46671a586653b6ca7e0e7884a3058baa26596552eac29e8ef8b620a7ae4d29fc99696e984d265c84229fae6e2658a7e212991e2ea8efa57f8ca70e78e86209ad6e45682a64a886b61e4a17e81687812eac84a29f89960f99945265ca7e210ae6e29f839e312884a6478acab9da2a2647930256989965714acb09b95e5265c7b219d96222654a7f2128e863058b6209b80a61c38baa2e4831629f94be10b8aca96797e12eac84a647ae3255f4acb5fead6ea7792b20a091e68bc83862b281265f449973a187b22ea8b623a1a2fe0aa8c162ab885a265916a45b8ee23b6a1368ce8acaa0fa41e340a8b12eac7b23609f0e21649a30a787b62684a7f106aefe1f294ad268e30e2c7add11c3c70e21090024399851265e5963c5470f2129b32647965909bc0a609ba132065426f09b879e029870d09bc26e2658c2e268899630b826e2e4879e029841a4028c820658aa63a594be6b19af2b31a9f66394997029826e29f86ea3b189961069eed29fc6eab2149970298196305a5a6a9291de2ee92ae93a984d09bca7e26580a6065a5a647a90ba3a58b621ba9f8e09b4a7f265a5ba9ca9851265c0a6065a5a647792ae47a90ba30582ae3a586ea0b88ec696d9e0693a8422613484b02981951c3cede9f6819509bda3aa0797d5029c84209bae6e029826e2658a7e1c393e62e08c2665983a63d0a90e20a92c24b192ca4b4a2ea45491c245e880252f97e2509941e667830e106a606705a2ba38ca62266399a68798a66b679c2223b9b1e1e482820509c62212aad2360ab95265ca7e2658a7e1c3ae96b8c97f929fc26e210ae6e029826e3098a4fb8c89a39f58fee614470f09b8c26981826e210ae6e1c3826e10ba9f64c2470f8af826f26887b609b80a6be28a7ea418ca61c397fa4df9e8226887b629f8ca61c3937ea4197fa0298a4e09b470f2688a7ea41826e029a50a0b5af8a1c3945247e4a7f26880a609ba50a0a08baa50ea20e29f543b09b80a694282d6be2a20e54891fb108aa992eac9a21ed826e029a12e2ea9a3abe5a2da6144bab029826e84b9522293ef8a970a50a0b58eb62e08c262ac8c4e83ea12683583c68898efe242ad991c3c0a609b8c262e08eb68f4a50a0b58ab231383be3d5a0fa1c3a1d6a31992a87149a3029826e94282823adae3255fa20e59689a257f8a4e1ec8a9bb9d95a5) (packedGroup 6 0x7d98e522e8c0ca2938ba12c4d26a483a17e2c581c22108b122e8e30a1f898712c4ecde6e099c92c0d26a489917a21086721a5a30a1f88852216882e1e4959261e4a4f167aa4684386de834974299f491b120862d243c71a0aa814603d80a62109012979890e1f58919243c0a62109012979890e672491bb04891a099942a204491b1f5ac1250d8811243d26a483826620b8fcab13aeea61d99f2921471b0aa839e03d8316051926a485922a484a2ea3028b6e1e7a5a284ca93e0f6882e0a0817a1c681962e28c36920883e2b98e6e223a1e23c58ed652a9db205188424eb87961f898e520fcb8a66d471b0aa8146a4f828284c80f60658b8a66d80f60aaa1320658b8a0298842404a5e6051a93e0a0926a489917a5468672968882e1e7839e4849b326398e8a6fa87e21c699510aace760aa97e1204c7d642742ab0aa80f60c5814649a921284da2ea302a5a6204aec23be819652a8ab22e294ee30d9b6a35795163948eae966ac524ce890e23280327b74813051926a489917a546921284da5a61e782aa485922a8ba8b6e39d80f6029884240381962e2883ea3e8e6e204a4829b682820f397c61f885e25e887d67da483f39d9851204d9fe84342ab0aa857339d97e10aac0a6210a51e051879e39d87ee2db82aa90e984d0d7c12288642ab051a5a21e7926a485922a484a33a2db8e76615938a4e3883e293a531051c0f6029835e3c181460aa85722468b02305881268a4b03048831645f8195246c0a615c8b020d78f0605182aa03d81220c5917e2468fba210991664e90866f18c161d290a66ad4b0303d81463f082a9246c2660299a2e6c48c16204ae566534573051ae760aac1460d78f0620b8fba03d80a6210891a2c487921e7941650382aa6589bc69ba976692590a62c086721ad84c255c8b323bf812266d857e15c82820268d72348a3c69b284ae3d48bfa39b900eb6a8fa10aac0f62c4879e1e4835e3c1814602994162468fba210900e1a7abf24a58ef23bf8c360aa81222468b8a9b69cd92c4c0f60d78ba23c1491b09980a666f879e3a44147329835e3c1882e0e78ede31180f60298cf24f9891a1ec93b64ef98c62ab8c163af988a3d09bc69ba926e2c4881247c90a60c0830645481460f683d620080663704ebf0d78f0632980f633c891a1ec80a64ee93c24fa491b03d835e3c18ca620b839e3b780a6932884eb16891a0a991720bc8b020a08e6e48a87ca850a45242c4cf320b82663ee80a621098da40187b21f2a055329cf060d780f60298ca62e8ce9220b839e3b780a68d1884eb16891a0a98ba23cf8f3a45a916e2c083020c1828239b8fcab13a2ea5cf8d420f68cf2019813a9208ebe84c9412502a72d3afd4d2535a72d3a4c82e099839e02994fe54099be84ca70291782a66c48b020a08e6e2e28e928fa9ae5329c79e1ec986d2eae7562fd435f03d8ca63c18baaafd8f4a03d80a6210824e0d781962d88c1684c8ebe6358f4a9fd8e5203280a621086761e593a266e4ebf0e78ebe02991c245ba2ea0f582823b6831642f986e62287ca20995927fc50bf5bf831642f99ba36087ca8509ab93afc0a696799b90d7cf4a9fd8e520328efa0c594aa3158ab22e29db26da82c20b383620d79b22564878a134a3ee013a59ab0a9b0a0948ea23af4f8b02998413afc946b144deb3a99f6630ea0d683eae2a37aaead0e1c22e0898385329c0f602988423e28ebe0e78ca66cba59eafda85668b98da9598f2620987b21ad9219329c0a63e28ebe03d87ca0c588422eaa59eafd8efaa1594aa1e28f263d684d6266915a68a8826329884e1ec98c5470c85221688261ec9889456cc22029916e8cea96e68688264704ebf03d87ca0c58e7602988424de984a611a59eafd8efaa1597f65e7878a3d687b2135899a60c8ebea778a820a08d8245651c345a916e453a2ea8ce8309456e142605430bb5b830942cd9f69a29889402c7b23c74f8b02988425f28ba91c6cc228ba91368ce83da3df817a37b94a6117a1e21c68ae61ada4d93cccac60654f070298e766104ee39dc988d3b6c7b26354e8f401a05139de63a03d4d7b6909a3d2ebc0a668a4bab0299b292b3cd4a12f828e38e4acb3c2a0052a6e8c618b4a7f3c9899aa5b9911293d5da3a291623cc8f2e3b88f123df8cee48c49a33f58d95266cf5e2f3af9a2e282d277e48c7308a4ed05fe3ea86d40f721080a603d843a56f40f705f80f607b88c6960899a30287e29dc958e1a7a8ceb87a5aa9c6499b96081ee03d80a657e83a63d0a90e20a92c24548802161ae1e99595a1231c0f6960817e02995c256d8c0a9dc40f703d817e029964a1f8a8ce96081ee2fc83ba596a7f639188c656949332e1aab503dc17e21095ce03d8f4a1e5a7f6960a8ce07b8e460ee88c7170ae1d09bc5e2a5c417f231817e09b8c0a9dc95fd241c4d688c48c7960817e231882e55f48c7231a2a296895e5231c0a6210a58210e817e5539579230debe0328efa0c994aa3d2840a0ad9cb6194963a))) (q (q (packedGroup 6 0x34c40ff03f80a6210a0ce96080f628f9b3103fc0a6210901203d832e34c831a03d87b649a922645e885a19c991e06592128cea2ea483914e30280a62108326833a8ce0c2a5822f4839a2fc83d60f6828205e835e03f8f369c88f8639b8dee760a7d22bca5d652a888e1e384d2135ae1612388d266c40ff0c680a603d8842833a5820d7926a1ed922645e885a19c92169068b7e07b9a2215cae566e7a4b6b7980fd15cc84202980f60cb831a64781961ed926a489917a21686728338c0aa33a5820d781ee2f4830a483a36268e945a3f1a7ba4258e3623facba706435f03d87b6b3b80c10c6c0a6210835e03d831ab7ea0ce610431b0298842404a5e603d832e833843a0c6435f09980f6029835ea419b290d7e2a22eb4267029884240480f60cb82660d59ef29898439099c0a609980f50c6da2e06097f5099c266a4199c23189b2d099c0a603d826668b9b2e8d0a582611426703d80a63189962670826696097dd0c2c31a0eda5910c1c0f60c0ce6e3ad9d6e06542ab49a92128ba8c0a03d87b6a60829a0bc8f6d051e47239b870e06540ff035811203f834eaa682f29c740f7029884203d8e760518c0a49a920e4849226453a2ea45e82aa0c08306a5ca3c60a0abf695986b60c2835e1e5857220987b115cc30203d830aafd88110d7c7ca0c58efa1e2a142afd8842a158f26a4c90125f68da23698846668430b0aa830203da5661b387ca0c5814649a92128ba8c0a0c1a97205e835e1a580f60aa83023bea566051926a484a2ea3028306a5c817a0e9a33a483914e39d80a6210a8563c9a9329758dee3e1984d0c1c30203dabf615c81460c187e26234307051926a0c180f60aa87ca0c583023be878a135a5661b3ac0a15c92128ce8c0a02988421e5994e29fa8550c1c2aa0c080f695986ce1f283160c1839e051926a484a2ea30283da05e830a0d7cf4a2508cba6c2430b051926a4848c0a0aa80f61f283160c08efa1e284d695986ceb02884215ca33a029a8563c9899a065a96e68d43070c085720aa814649a92128ce8c0a39d80f602988424d893665e287e25ec83161f28efa959878a1b286ce13484d6b0989425ffa8563c9899aa5b97f10c0c2aa051926a489917a484a2ea483914e85f8c0a03d830a243839e198835e9938826a5ca3c68cc9efa214806604e82820c083061d295721ad87fe1fd8f4611185ce16493eea3b43ef30eab490d7c0f60c28146243839e49a920e85f868e20b83ee0bc82aa048917e21086621a78ede485922a2db835e35c8f0e06580a6403ae62a4f82822b188e2823468f15c9a39198c30a1a382aa11e866203d47b321485ce1fd4663048ae610c2c14615c830a1ec8c0a3b88b120c2c90e0c28572051926a489917a21086621e587e26ed884d198c1462438b6e83b926a483830a15c82aa489917a485922a03d80a6210900e68e882e3f2ac4ea3e972e2158e360708e6e19c86623e9988e5168e1238184fa1f2a5c233984d67ea430b15c8146302890e24187b20c2a77209998910c2c90e15c89061ec9bb6051926a48392128cea2ea45398960c298e92c0c5c617385ea1789fe282b9f82b648d2e61a49070298842051900603d82aa2438b6e83b87ca725831615c9c8249a922645e921648aa93e213828220b9bb68509a023608f1e3c4a0663b58e6e35e878a2419f09243c572051926a483a36239d97faa439851188d7aa9dc978915cc572b9d82a915cc6220aa814603d8842243882e15c8b021e5ac3a1f883161f2a2364f693e92c0c572188890e20b814649a839e1fb82aa1ba922645e921648a92128ba8c0a2db80f60298842404a93e0f680660c587ca88d86c697c8b022c4c7b26394b03216a0263c59e923a19129243c572204c14639d97a21f897c5188c2aab9d85720aa814603d884218887961f893d24f293e9188c5720aa814649a922645e920e8d88e7603d884e21487921ec9e925e8ae8e0c5a23663945738a882a90dcd9529dc99190aac14649a921699e92128ba920e85f8c0a2db80f60dc85720aaa64e83b8826a5ca3c68cc9efa5d387b201982820c0830619c862204e943250b987a408901e9ae835e41c90466658d72074935e9a542ab0dc82aa659457315c83730aa80f60c5814649a922645e921648a921284d8b6e1e7a5a29698812bbba93e20b828224383720658b8a9208c3639b8ae63c5888e3b594aa76c9a39243ebf620f9a250dcc0a621097ca21082aa051a5a2204882e49a922645eaeee546879e485922a03d80a64019bb668f9ef28148e8a0dc966a3c44813051926a484a136969879e0aa80f60c5921648aa33a8ba920e8d88c0a2db8e7602988420658b8a243a90e695a3c6204828230da4822b98e6e2238f163b594aa76c9851243ce765fe48135f298551c6ea8e70642ab03d82aa1f5abf2130ac123bf869e048881285b9b4e03242ab2438f561c682aa03d831605188422c08b1220b99cabb08efa7d98e5252a8ba12c4d26a483a17e2108b160709a222c4aec2) (packedGroup 6 0xf380a6a5d980d0f3c372065a9760e883af3b780a651e948265fa3221e4a7d90e8c0a66a64373106a976029947a52094910d7c3463fe869255f842621e43470299615099c4267bc40c302980c264882664f895c24f7982e5f04267030994e09997c6029992209be2be03f42670299922573956656c84260e4aa6e2dd9292616a3520cf40c309b80c20bf826655e97de61197f623192b21f491e696983de0d1842a93843475f797f66118e8a31b42670c9964a1f4aafe98a8416b048bd207e9d7a09980ca0f7a6e28478b560d19b2e66f98da3b787a69f6434730583463caa95261b998a3b78e8640f434768ca74a670433f1f39e990bfc0a66a240c309b82fe1a4833e612984603097dd0cfc26e0bf86928e0965257880c259342ff0299612029a63a602426f09b82f60bf87fa0cf41df9a881dd0cfd56e55a9582231831b4ac91e6969830700d83dd0bfc42603fa37e0e682b60f782e23b182fea9295e90bfd5e63a6a7fd0adc426af381fa032aa6e8de80fe0c986922e083ae6b482b6a29a19eaa883f6186816a18b864a3858ef21e342f7b8c82ab029980d09bc26e1a4a7261fe9582561956a030cede3ca859e20386de1fb80a60308e8a20da32e45792a286fa3623ef8e366ecacce7f784c2aaf974109bc0a660380a68af9615099cb8a70fa6e103fc4321f483160c4af6663040c33a280c103de1f20f740c3308a49d029c0c202980f60cb8849030c2aa02980f60cb8842099843a03087b60bf8f4a0bd8c0a49a9212489a2ea45e885a970a7f639480ca03f87e24df97a2bca8ad61f1848a5fe826e79940ff09980fe5f142ff0aa80a603d832e210826610e80c21ed82f6302926a48492268baa33a45e885aa15a51e3c99eba1f182fe1f8978a63297a50bfc0c202980f60cb8842099843a1ed80fe0aaa51e7ae87c6a1582f6302994e5ec985a64783a642581966a08b865ed42f7029826661042ab03d80a60cb8842099843aa55426703080fe03d80a62108326a33839a2fb8bf20998c0a49a92128ba82aab3f9ebe8338796032a5c21f8952e6b688760f698b6065817a2329bed0aac26621080a6a338bf20e68bd2960900e0aa83063ea42ab0298842403926a489917a484a2ea30280fe03d87b63a383da21687c62c08371099c84202980f6a338bf20c9a58203f87b615cacfe7afa0ce1e580ca9709ada2eb92d6216826645b88f2065426796680f61ed80a62169172906922a6aea65e63541473bf9a8d030c26603082aa5f8826603081460aac35649a922645e92128ba8c0a03f80f61ed80a621082aa960885a3bea7f67afa0ce0c9a8ce52a8e46032839a0ee88760f583da17081960a0817a1c3a69a9c1a9ee64040c309980f61ed82f6030a36e0bf9cb25fa42ff09982f6030814703d9f2e05140c303d87b60aa80c10bdc7ee96097e2051c0f6099926a489917a485921244da2ea30280fe1eda9825268c620a6831ab2a951a0bd82fe065a00ea6d83ce0e88e7a19c852a015833e178871611286c244b90324e181464d6433f653985a051c4c2051426702999ba0d183560cf80a609998429fd8e520328e4638d8efa03f80a60c9a8ce52a839a0eeaa4a17081961c39bf2652835e19d98d607bae1d0d7c0f60a68b7e1ed80a6216879a864916a45b91722c691b68baa9b60f58b9e6ae9afe24b8a310d1c35e0cfc0a69609841051cb7e44ea41aa6d83460cf8d720bc80d615e845e9b687162cca27103fc0f60cb80a6210814610e824e198926a489917a484a2ea30280fe0fea5c203d87b61888f4a9fd8e5239380ca1a3a662a5c885a065817a19cad8e76546230fea2a2198926a484a2ea30280fe02980f60cb8842051843a1ed868ea41a3c69989eba0a081961f18a061889096608468f0fea2a205197f90fec0a603d832e210814610e824e19883fa05197e1198c0a603d832e210814610e824e0518f890fed26a489917a484a2ea48391b630280a603d832e210814610e80fe1eda9826aa829a7cb831a5468b1a80383ce0e68bb619c80d605ea10e478824a07d97ed051c0a621080f60cb81461ec86623be8746032940238d832652a868e49a92128ba80fe0aa8c0a960a8ce65999a6998a3c606582820fe9db26678b8695b998d1ecc1461a382aa03da5821ed80c1051e8ce2f4832603f81463be874652a874b0329a91051c0fe21080a603da8ce2fc900e05199fd1c3ceae9cf468f1a380a621080f60cb8572198940238da8ce0ed839a2f480fe2df87b666eaeca0a6aa4a06583fa6b88c1e0f5a55642990ae2c791b648a8f167088e6e24c9ab91a3c0a69609a290fec3fa3be8746032832652a83b62fb8bd238681b62889f5a233823eb85a36a13480d22cb9db1198c3263be94aa029884250080f60cba8ce0ed8bf20e6a58203f87b6af388c260d9cb6195963a05e807e0258092023878e15ea19e35ca69a065a61a42baca115ce5820d7c0f60299b2aa419a290c6d26a484a2ea302a44a03d40ff03f80f60298842404832e)) (q (packedGroup 6 0xb88c3669c9ba6a7e8dd2b649bf20f38026020aab62cc8b3611286622aa987e07dae3a092ab3e2198582bc7818a09b9db9198cf9a3e489e65eb880a1bd8866a6a444ba7e9cd2094886696243cf0b6a36ab5c43730c180f60cb82e230d9a7203085c61fda3fe02382da8da82760dc9bf67008f56531ac3608c807701d9ee90dcc5c6721a9f20dc87e25eb4373205a18d0adc0c203d8306061829a0dc83ce787829a06582b6790866217985ea1748c3a783874687343cf03080f60c1818609c43731718c3609c9e1e11285c617985ea7839d6a9c1a66a9a642731a8900d061c32e1718c2e3fe81860b89a7209c83ce1fd817a8ffaf9602983710f3c32e0b887fa0f3832e1ea87fe76e43cf0cb82e21718ade1ea83ce17b87fe7d743cf1ffa049061cc2e0a6818678783ce06582b6198c5c679085e617a85d2783a1ce786809299a815a83eac350f3c5c62b7adea7838f9a1799e41061c29a0f3819619882b606147ff1a787e9198c29a08b9df5061c5c68738662a058186062a706165a9ea18c9e3a78f9cf6785892a97243cf1718ade0f387fb08d822e38c47f717198fe7159bf61f8cf5637847b376e9f5e1759fc9112de423e6a69aa28a70675a85e278342b73e68e9679142732e08ab230b8c4e3e48f9ab299c926b4827227a82b50f3edea3e686610c1c7b211280f60c18572030803667086a21f897deb3583ce65847e31078879112c7b20c180f60cb80c2029997a0c482e211299751ecc0c203d832e0c1829a79286220b883131718ade2e08c268b183e2538823209183111d1eade786430703d8ffe0cb830640046637839e4217b9d690f3d9be3ca97de0e7a4f266682fa3b786a20f387921f39156b3643cf0be839e66f8c220cb8b7e3b783ce0a083d642990ae85fa362906a7869eea5160708e369c6ace90f3cc328ad998a9a7986e9c5a5721b799910ebeca66874373778980d0c6e52e127809a0e040ffabe9aa212740f703f937203d431317183710aacf9a768426f7769d8a21a870a7158f9a7df42673ff9ef1045cefe52840f703d964903fc2fe03dc0fe03082aa03d81169cda9760e798b200d83de84a962d045c0f609b826652f80360f781168cd87b2671426f57982670e780360f340f709b8ffaa5d80f6099956903dc26e3fea97603da9762e0ac8255f426f0eb80360c4826e6718ec61718e2ab21a9b2667426f0c6826e613431300d866210c8b922a180ca0c497e1198c3de10c8b922a180ca19887450bdc18a0bd47470c4984d0ebc0360eb47175958df258b43af57983de30582ae26596550bdcdf277442ab0bd82a90e8c276ab543476a58df269742ab03f82aa0d14393693889e69742ab0aa819602983ae6034373715a9fab29a1ad0aac2aab8f80a60dc980d0aac41a0aa42b78758e2503fc0c203f9b2a0e8965a67280360f7839e84a94be6bc40ff67280c203f9b29077e9367e040ff0ad83a20e483de1c5a97607780fe61541dfa5d8e960ab80fe07747170ab96060e9a9de84a965e62c96310e4c3a25969852a5daf660c442b70e882b68e098510ade72656140c303082b60e499026529e9649f43931c582b60e499ba0cb83070c180360b8843677d43070a783051c5c7e203082b60e487161d187f61a4829a0be839e778acd63b7ad3e81e817a68b8e6e423909285fa3628baa7860f5a5b60708c1e3ef9a0638d8e1aa13a71a5da47f70a682fa3b7a07a1a4908e424a17e8d8a2ea9e1a5b616781c290c47e30309e960ad471767280c20ad83921d1829a0be839e1ea835e778a07a6cb817a424a2ea44d86920f58c1e6ba8e1a18b845e1c587221ad8e6ea13acca878474700d92e20f7439303082b60e882fe029839265f43fb1a5859e52cae1e1358a4d0e4c3924b881950e4c392b3583f90e4c32e2e08c260a6aa46aae8e6eb4f42b70ad994a0e487461e6c7d210aad091d1c2b659243930bf82b703082b63dc927e0bd83921d18ffaa5d8e0a57f47473fea9761d195ed0e4cffa30b9b9a9048e1200d8eca399aa450bdee6e0d142b70ad82f61e6843200d83de30587fa653839263e8b5e7388ad11eccf2a3b789962d88e860a090aa9eca6511e6d5e61e682b50c6cc223ca8e8a0c68f811e6c0360f78ec60b882aea659e45198c2ae30589950bdc2b659687fa65442b719880a60e890020d19a9630882b606582ae26542b7309a7d5030c0c20ad82f61e69842bd882f51e6cffa00d85730cb85711d1c03603d4663029997d0bdc2f60bf43fb02999e10adc0c20fe82b619899b91b0c8621a3c85e7bc466303083fa0ad86230d79b2515cc3de0b8844b0a79e490adc2b65f882b60d7984d0adc44a67184268df839a0ada4ce0f742b7109aa6e8dea7262e082b60cfa39a0e4444b0d7994e109a37e0e683ce9c982b50fec0c2029997e0fe80a69ef9a950fec0a66619a9e0d7ce8a0a6a2b24a090927ad40c3030835e0fe844a61084161f4ad0a652444b030835e0bf43fb030835e59243cfa9283dd0d7cf7249f835e) (packedGroup 3 0x8da82767e0a0360dc8a0a898a08e3e5807a3a7a0b50dcc5c66e6a0ae566a9250bfc27206180f60309e4a0a782fe0c499b90bfc0a615c997509cc1860c180f60cb80c2171829a79282e230d8272077808e0b6a78a8da8276b65959a9d782b708b9ef1077c5c677681deb6d86a2ab94273030818603d832e0a69e4a0b883120bf41df171a0ae3e985ee0774187061830666e80a63fe997d09bc5c683e8fb2378a9f1061c0c203d830606182b609c832e0b88c3617183723e48f9a09b9da20238a0a27ba36a2c9ac5109bc2b603085c603d830606182724038372b6d8f9a3e4832e))))) (q (packedGroup 1 0x38840f73b78f2a64340c302980c217180f60cb83063dc81867329cc209c82fe0b8921e4be8ac230d831265e9416077a3fe02389b240da78a) (packedGroup 0 0x2ff190a95909ce1ba6d841df72489f238c418732d8cd2)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(2,979480920031405037093),(5,4439367421650092697),(6,14581570246685),(13,59091649),(22,4758338403678032390),(28,20081801185813),(29,31720030253),(41,33309),(48,34138538013),(50,105667),(59,3842322984881673),(60,3699591021080585),(61,4477019172679765),(62,2273100658112846967433),(63,7614485824098469),(65,917922258624056214496394),(66,984109663875323186975876),(67,13287595255941),(69,60649622),(71,7083074480842885),(75,8177095811617433),(81,31052616342),(88,17416281227936),(90,1192069394149650388568204),(92,27702433451),(93,53835403),(95,4403127724828609172),(96,21507637791),(97,33886689964),(101,55617565),(110,8317623645330053),(119,8601303560592032),(149,14317315497093),(150,17623367618601),(151,7332460551540869),(153,34157478048),(155,2337916957214335112237),(156,18500448966154),(159,1792708577729626836100),(170,622584819911934136938475661),(172,4973807084423358980),(173,67199629),(175,2056600497600604676),(185,7471824184353929),(189,8313149337131549),(191,9023647952226345),(192,8918506729126425),(193,17488617193501),(194,81555),(198,3320994355062587545),(204,30252809870),(207,6803389839392402),(209,8880506338050093),(210,3970782161138707109),(213,66975412),(214,2309344393912365157508),(215,16791124505),(219,5851504194070),(220,4620603911927257637),(223,2309849961116707412109),(225,7612008293279885),(228,7191381593590336),(229,300138674135202012153770493082),(232,14592735259277),(235,1192226299807788190750874),(243,8808967763470980),(247,55673428),(250,8597651059927577),(251,17417895237285),(252,31327619725),(254,4564481465830950030),(255,50680480),(256,34276201110),(260,14663329332889),(298,3248514064563375236),(306,7507627979657890),(310,2162383178127649870980),(313,8175442374248489),(326,8175442374234153),(339,16868129989285),(345,6768136749918857),(349,4185826496421120044),(357,16035843758245),(361,16176637893260),(367,4060712037502976044),(392,8881867827984921),(407,2356399798117347708047),(409,8387237281880738),(419,34410427057),(430,16792291452981),(432,50688689),(445,16792295131189),(446,16791486146613),(447,17626478006952),(448,12116951121961),(451,4602590478864843938),(453,8880500969331224),(454,4294264731332060292),(455,30115180575),(463,12736232770197),(466,4602588412037651106),(486,50682521),(491,21998968525337),(492,6485628823826477),(505,27835839081),(517,53311154),(519,8740408933913),(527,28632756884),(529,34408006193),(541,9999038878594073),(543,17553716240544),(546,16797136145029),(554,32002907850),(557,16248586211980),(558,27567404677),(561,26130193869341),(569,4277589541349825160),(582,8319272240894604),(589,17415074580120),(591,27836912305),(596,33885114028),(597,4405481256820795),(602,31329723048),(611,8740409736245),(616,8213793760979624),(622,3756168342683094385698),(629,823639721034731926412629060),(631,577126495305366597022732),(632,14867740567688),(653,199323773088992546744937029858842),(656,8072368540183188),(658,185157),(660,62496963),(661,14320815146638),(662,16383207119502),(670,11829587775361039),(672,4406031944544285),(678,1885177718659462797444),(685,2129786263060124182),(690,15966571622960),(691,4440872982695430),(692,2292234641045760532),(695,15490517915813),(701,199323647346494035591352645088794),(703,8192407150157),(706,3912760448536079),(707,28642194053),(719,9020005283603572),(734,785430348292074779144),(742,6676534274060),(745,4295462238816384142),(746,1182643179879889628637834),(748,20080192932365),(754,59088543),(760,7497010925583),(771,31853726349),(784,7444245411029359130),(788,15903245311638),(794,3876959087794702),(797,4620111194644126882),(799,34422481450),(801,2272956331818542526614),(808,13690644608068105),(810,17616115626549),(844,17622301228184),(858,3699312250591753),(863,13218342842425),(871,2153160793249573589142),(876,8809449737751684),(877,8988952414484130),(885,34274618003),(888,17273598334602),(889,31319214733),(890,4602587379636464290),(898,34393060895),(901,4367838968524921506),(911,25166254480423),(914,34284602016),(920,199260512404462360438546889995802),(922,4512201339067501700),(937,17557487449781),(940,2338024973927742794402),(947,17350247147173),(953,4185826495331062281),(954,4564481463407938692),(957,17554799163048),(960,6677213231641),(968,67239604),(972,14584250645013),(979,34426185429),(985,31052620969),(986,4620600400798632580),(1005,586227255525830418658317474),(1011,31189193380),(1013,16042431721685),(1016,17626471433378),(1026,13237446785401385),(1030,3912694287584777),(1034,25952608304),(1035,6837403559730825),(1037,7226149638314630),(1051,22279759104525),(1054,3912966606691853),(1064,8175442373722153),(1072,17622435708569),(1074,22279761463817),(1081,34418802329),(1083,34426666651),(1084,160551),(1096,67224257),(1100,4404721039990815),(1103,8121268595225),(1109,3844293507265081878),(1117,34284602036),(1126,32663233686),(1129,2003119700797311497),(1131,50689695),(1132,8915759584340642),(1134,8954177934160048),(1135,19526681647645),(1137,8315628494592045),(1138,23376048437785),(1139,3912966614556169),(1141,17488628777656),(1142,16039071025805),(1160,10281891470002709),(1181,16315023723145),(1183,30244141100),(1187,3662868847197848605702),(1190,16382399448718),(1198,33887184549),(1206,1965824610517666317),(1210,6556961795030674),(1211,2716933134066468003332),(1212,53294943750),(1213,10281332988987913),(1215,3320853204719177769),(1222,14872049183365),(1223,1201144325600277848674333),(1244,98969),(1245,8954177934160045),(1252,8954177934161589),(1255,34284602032),(1256,8989426996042393),(1258,7224499296082059),(1260,4257884090055868973),(1265,7261750340919872),(1269,6838643063337610),(1277,10281332988987908),(1280,34288025792),(1281,2678969353654309),(1286,16867593112196),(1288,8605519329804),(1303,2309903757402079590050),(1304,23380213643801),(1306,64087739),(1308,4582000870678608405),(1314,8672011600095401),(1317,8879888017484441),(1319,8744176216601),(1320,33078210710),(1330,28639056537),(1331,22276404709925),(1334,8597240910524981),(1336,34418831565),(1337,1797120956789072790829581),(1338,241243014476987764794776081413133),(1339,34020895419),(1340,9858297498448404),(1346,155587249965465983570066136438920),(1348,17347423598261),(1349,17556010027170),(1353,7499699213837),(1356,17553049613963),(1357,8174203805127206),(1373,66437825),(1380,17557069324950),(1381,974692672167801845469208),(1382,4620602807860418189),(1383,33603545747),(1396,1718795144460206357013),(1399,17626207217324),(1405,6977934486737031),(1410,7225218976271),(1414,34406487099),(1415,6838229674574990),(1418,3419215024123935),(1423,4602588754025999010),(1424,14114521433247),(1425,3700037109953410694),(1432,8736113980953),(1438,17626207205579),(1447,8316178223096365),(1452,2346778279313078249516),(1464,2180847584342754804269),(1473,28672819223069),(1478,8423382247610504),(1488,4421843539809621160),(1495,4185544332631105577),(1507,4601426640569988762),(1515,8918855859934362),(1519,17626460667534),(1522,17557348253876),(1523,6803317327935512),(1537,16793901017173),(1540,1299467443258003974),(1547,13357525057177),(1549,17545251864196),(1550,27835842198),(1551,53311149),(1560,23380216818244),(1567,31870261420),(1569,3698763703012879),(1575,2142998839598427216008),(1577,24274784540764),(1578,8606337516120),(1582,8604455579707),(1583,6849877876251318797),(1588,34406211114),(1595,27425580685),(1599,16241463466029),(1601,30251761823),(1602,17615039783469),(1612,34274634390),(1622,17419646114477),(1623,12389929204245),(1626,62496461),(1627,24743593620),(1628,25147042439),(1632,8315629699668101),(1652,28637475475),(1653,26130479638625),(1654,8601228253128749),(1655,13975073583024653),(1657,3501385249907614863),(1667,14177993825924),(1669,30246518425),(1681,33612203674),(1682,7612489329086599),(1684,4403127721062910612),(1686,33074539177),(1688,20080191621641),(1689,7508385758213661),(1690,8354803970560677),(1693,66952905),(1697,8600752596816532),(1704,4403127722137700997),(1705,34269901462),(1707,3811454284453059009050),(1708,4602343773654837922),(1714,17618136275593),(1718,8989227292394646),(1725,4404719824679444),(1726,3248161320891857949),(1728,8915967357323404),(1730,17557084555448),(1734,12673878489058825),(1741,32931924617),(1742,66952909),(1744,1299467443392221702),(1751,34418823873),(1754,17552512748697),(1755,26745577164297),(1756,20493046666767),(1758,12806561758261),(1763,20562840675858),(1765,1839512370987159050),(1776,17418830575277),(1778,16247378249356),(1782,31724493452),(1783,8351088820437028),(1784,14872049150485),(1785,31182899336),(1788,4566455714936361644),(1792,15692245060245),(1798,4294264731327863940),(1803,15691842407049),(1810,1025597568283200200196),(1813,16241461893165),(1817,115395),(1818,4600509849592480910),(1819,4439755275990552726),(1821,56524821017),(1822,31333114533),(1827,17349448422060),(1830,8606331464217),(1834,20081805642249),(1849,4185190698959786508),(1850,2142998696932736520716),(1852,8597104271353901),(1856,3248796092524992644),(1857,12814753959548972),(1858,8605529321531),(1860,2328567414023474731148),(1862,33885083301),(1866,9019867303841833),(1871,34276199577),(1873,13215788483103),(1874,17615853000749),(1877,1895035233885753860),(1883,7984500718105),(1884,8315629300957229),(1886,6556961795817625),(1889,14041895736457),(1891,2994524086612492),(1894,1533936924295445017),(1895,12805889144458),(1896,1154447331668914332577933),(1897,20282718557190),(1899,2337916991921433161867),(1900,4602588138102670484),(1915,4402420664750877220),(1916,62490254),(1920,34276210357),(1930,17557482746061),(1933,4619614893167158404),(1939,6345304867675787),(1940,7225763712521),(1942,16042560676517),(1947,30256763551),(1949,8916307591383705),(1953,9024753373902498),(1954,2365749133236927562914),(1957,8597056272921),(1960,6669957606414),(1963,3825607230377703957),(1964,4548158533901052052),(1967,66952863),(1968,47412214382),(1969,34274632863),(1976,5849485163033),(1981,8988675925968034),(1985,34418827417),(1986,16796192172697),(1988,1894367009587613733),(1990,32664023190),(1993,2001149307240846345),(1995,6673721997849),(1997,3970782160059717797),(1999,9293627406422532),(2000,39470517769),(2004,27425577607),(2009,66965179),(2017,47270113309),(2020,14592701903381),(2022,24753123380773),(2025,11442150190387240),(2031,17693851638444),(2036,3908425483557385),(2038,16105367230093),(2045,31333109925),(2055,34423820345),(2056,3416531735951897),(2058,16861147254949),(2060,16317833628297),(2063,16451656322694),(2067,7225218963977),(2075,9293627277971972),(2078,19248573590548),(2079,34007743516),(2094,18499644968463),(2095,20217631886863),(2099,17557348253855),(2108,6561154026616150029),(2112,15767015103157),(2120,24274767985172),(2127,6672910924313),(2130,29041709721),(2135,16860340898436),(2138,36117436456),(2149,1967304210646059524),(2183,1913118077396995599),(2192,22279223282185),(2194,7504533933577),(2201,1182781566487657039338122),(2202,19261468982809),(2203,34422464038),(2213,8600685085300936),(2232,2291247827745276457),(2235,17416820206228),(2242,4564410614975326252),(2245,11407241090701833),(2247,8878579254368380),(2253,52789913),(2259,6677213231636),(2286,10033596720490504),(2293,2201175560589974042),(2294,34291968225),(2299,2272956331818542517910),(2305,9434640309557764),(2307,16929733815439),(2328,17078469182),(2329,16861146204804),(2331,14041903602313),(2340,16247378778820),(2342,6517233329420368),(2347,14511451804038685),(2348,8600951215935573),(2368,8318176627595403),(2376,4477016615435801),(2377,4638618923012528173),(2379,12392635386505),(2387,11291482937897),(2388,50686617),(2390,7755223312453797),(2394,34010920621),(2395,7572182309449),(2397,4601426640569988767),(2398,10386271933336068),(2399,16035842444965),(2416,66447029),(2423,4403547941873735848),(2429,16792291404309),(2430,9293627405898246),(2434,9293627406424585),(2439,32927468181),(2440,7755220623109253),(2445,25953135264),(2452,13768098632244),(2458,16860476164749),(2464,13026735116),(2465,17618136285337),(2468,1749476388785371673),(2470,17418832677012),(2480,16035841395332),(2483,31320001161),(2486,8916518181099685),(2494,4406168449478709),(2498,20493046666765),(2512,3418385819117580),(2513,28501427861),(2515,17416282539713),(2516,8316179855732781),(2518,16036513532557),(2519,17615853013037),(2522,25166253443662),(2523,20969913324550),(2530,9024609486719620),(2534,14664815953049),(2535,17618528424521),(2538,17616119867445),(2546,17622442803865),(2549,34418833561),(2551,34418833609),(2553,16042559885449),(2554,3970675989006332553),(2560,5378642594998538279),(2564,7317582353594601511),(2568,32791930933),(2571,15691036052107),(2574,6204154390321192),(2576,12737305199253),(2586,31316856485),(2591,10492441101620746),(2595,8354390713128589),(2596,4421740877477930664),(2597,17622439641241),(2600,8601302889474189),(2604,539329297475363698656260),(2611,81562),(2635,8743765179417),(2641,49102486),(2646,17616925706281),(2679,8601358580244),(2684,16241463478317),(2694,34410425008),(2697,4088065313487385),(2707,15691842144905),(2722,20080727443981),(2737,8881333812947096),(2747,1973970868115464),(2762,34558820544),(2772,17626202222800),(2773,18499777877514),(2775,1966246479247972868),(2776,1966246479250339853),(2792,2310120247737564354731),(2801,16797136160921),(2807,6767516929038400),(2816,8318177032639689),(2819,13689750181400079),(2820,94371),(2833,2254473452429122806916),(2837,7508385776354459),(2839,67207840),(2843,2236279507931572292258),(2860,25951556256),(2862,15146926041733),(2863,7755225462302373),(2878,25952346271),(2879,34273055391),(2881,25952344735),(2913,82079),(2944,8949629261741599),(2956,115359),(2957,3970782157911961717),(2971,30249398815),(2975,33885100077),(2977,16240655538221),(2980,26746802457678),(2985,35595243017),(2989,8354735250036901),(2995,16313948932745),(2996,16240656597037),(3004,16042292241063),(3010,1895035234288410121),(3013,7755433906367141),(3016,17411842592812),(3017,8318657665536652),(3021,8140396518517906),(3023,16042563046056),(3025,7982875949593),(3027,17281662946454),(3030,34418826905),(3031,17622438871705),(3032,98975),(3039,1660424740075221524),(3040,18500180530698),(3041,3510001866458629428765),(3044,15490522110117),(3046,34281457305),(3048,17623907652653)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (packedGroup 6 0x241e0ae2f8823608182268269dea7598906ab7860a3799fe28298cee24baf0a7ec8532866a08e25f89c65ca49077599f8224185c61769fe2056863a06fa0b202591ce8234be3265a01282b9d663c1aade7f89072829852a2f887f541ce0ae8049d663c1aade7f880921d18d2242184de148a6c281486ea1d08726b70a0b680d9e4a09a907277a9b8e6dc508782ba0123c1aade7f887462f89dea41ce09a0ea974629b81f65d44f07759a01282b9f82017850e17992f6437904e1d18f062448ef140fc65677a4b132c49fb140ce0127f8a75eadf4fcb6d880068314fc7a7490d286c91023f0c1fe77a4fa32c29de93cedd66823a79e0188cf67cfaa5e6d64dcf345a09a389a826373a8763ce4f8b1439b4202a87f53dbdf8233e9d6602aa012143805e823a79e7cf9b4241090529d7a1ea482a0be6d68f477ec864e82c4f3f7e0a01234583f2389a8268238dd282c8d127f8a75e709ab11236c5c62364f3b64b8a6e64d4e3f3518d86482a8110a3de8e0a38e3d3c3c64a7ec4f0782688f23bcdf3e1fd4d1f13a86327ec49077e09d667328a663c1a08e025890609684ea14591da258894a7eca052aff876e1dca23d241cd06759805e4bd90de438904e4828906347a0a624b9b1a3619fb23508ef1241dd66a02891203a80aa02b89053c1df823419d6624889c6432940646484ea4979fb2a788ef3190a0b13b8c6824469112491a1b21648c963278d853b6c0564188e8d3afc056891ae667cf4e937769d6634a89123a48e9f7e085d66209fe13a4ddda2509f82015818e4179056412a1b23a49dea18fa06e7ec4e936209fe27e09dda982910213a8e913a6c13e36e9e4a37f806686a4e93213a0b13a3d04e063800e03a4e7b776a09a39dab4a7524e77272806e33c81a23258cf6415a0a686ca032adc9fe1382c9122744dc334b860e70b4d7b82c88ce7f84d332ec90de418a2460859de933cc06e272a8da0684cd314a92464129b5a03a9f3e82c8ca702b8c8f89b9de9322c912274a0ae01ba09a27281a24179056462a1b22298c96adcab4a7f849d301b85ea274906e86881a131bddda804806e7e0aae6143846e6d090de0039c31318c60e226aeb625f4c47194a0b12edc9caaec4baf18f9de92e8c13a82f80b67694b9f24788a52e4dfe204f9b612cfcb3e7e04b5f04f806e2d78a86415a0a686c8b266d8a0b12ddddda01ba0127e0aae62cf90de418a24677a8b5e085a0992d7c5720684b3f11b8bb213784e28299fb2345a44d2ccc23e7bc4b2735385628d24b1782680560ea8c5e17a8d0227481a2415906641a903a83ca0b22aa8a2a2919dea02a813a074407379280727e0492b14a94ba7f8805624a8cf66d69d564929fb2413a60a2c4c64a77a4073aee80721ba8b3e9ea4a872478a852c0c64677a4aa7068a1a6a784a872728a7f33dabb128fc5c6698494304f813a250499b34aa80923cc92e248a0a6476a08d1fdddea0809ef1162c23a7bc457327389ca82baece82343ab5db858a0ea88f29f7aa362a98c26088a09a776899a5d143ab16283aa80485727309cca1fd8f7230b8f563ea927e3eb8d26389a1d637483c6761990923cc58a23c9dda265c2227bc48f316283aa15c899623c9745162c5721628b8e9f78aa6ad4aefa1fd45f72739745162dd6616285f677648db3898dd29d745f717d874708c9ef117de2c6826a86282389225cd458b0ea857205e858a1fd8f7230b8f563ea8fae49f8d2686b9d49162dd66015858a15c43ab15c85f608e824208482260f8aa36323a09a7768b361d19d2659c91220ea45f717da7de30b86961fd45f715c85f61fd8f7230b8f563ea927e9f58fae34998827f888da7e085d6776822e08d8c89236d87e759854e86da936796a052792a0a60cea79e55145f775985721fb85c628f9dda08b823608181ae17d86120f8a09a77a88da7f8a0ae823814243290fea1f4a3f1aa9d6628f8a4f0919ef128fdf0623c972a55280de5a5499b24c89ca82b92768234997167817a162861a01bab9a823458b17187ee1679fe204f858a86e818d257c17a82b862e27488c1250d8d277a493327389d2826890f257a08d241ddea18f9fb123fc76a2d448f38b1874682648e382c88cf1949de9163e1ea86ca9ae162858e77a800e3278dbe12fa26e82c48c386da08d216ddeab039fb1214e706823484b088aae51d1c9ce272874520deb8a7ec457315c976e1089ef11f8d0eea33457315c884a1f88d3230ba7de5c8a6425a08836555adfa5c596faa4b8bba43147e315c87e2214a9663688857b0ba0a5214cc2e9f7481320c970d1f8c7e25c2881259f484f1909fb1212c572971976d20dd7025bd88325c9481338297751f8e47615cc5725db842e7bc45731f885725db87f670287ffb4e87c20d547f738a87f51fec7c281447f7112a0ad1f8d68295797211d1e0aebafa08d198c5427ec45831988582b809a99198d80e614882a5fe458320b883267845735c395565a0977a4a2977d112d6ca0c4d74637c9779) (packedGroup 6 0x6c6474775988f2826807226ca0b21d1a19a13788fe8298cee24b9b5a48f924a87a91d27a38a7a2c448ff137a75a14f9fb27a388fb87a9112211868923cc15a759807226c89f6823874682c8dde19385c27ec9e5282988db348a75a9bba8fd1d1e08e3409d6601c89b21d1a0a614a88af9e7a242216ca4a6d6474736b8062340888601c89b23489c2a9d6a8fe14fa0521ba9fb21109e8e35290ea43e923a48b9082461916637d88a622b8e3a3dc8e7e2498ac2304a0b62b48ece0ce82b280d45f70a396c915ce0122118872648428f06d807104add66804807226c9f82017850e04a828e776aae60aee16a068428f8049f82143805e26c8a02282a09a8238d122489406229a75e46590527cf80ea77a80ae3c3412b01c89b2804a0ae7e08d061799d66017850e4fd90e240ea9e282c90d286ca1ea0a39dea02a9b7204a9fe10a3df8280485e6759850e01793f6434a1ea1959f427ec412b19384b27ec407304a858a01c418f9928bad04ac07217d818e34b808615c828e04a84a50a3c18e236874601c85f615c891239ea08ea0c8ac2776a0120a3a0a60218d2e17186027f8813e3b884de1499d0281486eab708726792a036019826a216a2020ae45732369dda1d1a09a0a3a0a6063807286d8572823891e5ca48db1d1828e063807217d8c0e04a88d91d1cb3201c428f063807217da0326ddab4e7f885c6185a08e776828e8268e7a2448b5d0a3c5f606380726dd8616776ab4e823806e25b8745063e01201c85f67e0818e826828e776aae601a88f2823ab4ebb3a0a62448bb2144aa7e43790e282c9062482a2467e68c8d23cdf8201a85f634489ca33c81a2244905e4368b3d236e09a829807217daece823891e5cd428f2658071063df82804807208a9ddaab9806a063896e34ca0a5063c07217d822abb38b76823407317d9d6601c818e18383f2776828e82688fe2448c62823a19a1558532829a04e7ec43f334b860ea09a0b2ab78c0e08d9fe208184de14ca09a36f9dea2c29fb1063c07275985f67e0828e82683f27768942063a0a623689123a4a08e3448bb5063dd660a3a09a0fc9dda01c85f62509f822a1818e8238d2a3a748db345aef26209fb27f89fd282ca3ca1aaa3a50fcc28e8269d667e0805e01c85f6184820677a80aa0fc8912236a0a6096897e03a809634a904206fa826481815a82ca64a7f848db77aa09a17da3ca82ca1060eaca2e5d4428f2938071063c05e7109a6101cdd6617d83aa80480720a39dda063a09a23f894a829897e14a888ea0c8b868cf898623e896223c88da3749909258c8fe24485c62b6494b01c828e17da012252ab4a642494b5b29d6601c828e776818e82688fe804805617d8d2e11385c6180885a3229fe2415a08e04fa1b2223a8326d8a0b2353ab6e3d3a0d123fe1b682389ca2489729063dd66804828e776805601c85f623f8912063a0a614aab4a7528b15241cdda792418f77685f634b844ead29fe2752813e063905686cab726d88daa82c8d4e2a48c7523fdd66804828e776805617d807234ba1b68238746829a79e33d8cd2417885aa09892a82c485b1718602063813e7f8474777685f60ea8c5ead28aaa7f89d4a04f818e415a1b26d8a0b28e98a46137853e216428f01ca01275985f6ab78616024a9ca3039fe2ac7a78e77a83f21d1a09a0a3897e239a83223e88f2372a472b4d48f334b844e7a28e2d236d6ba29b96bd0a3e3ca14fa0b27ec8dbe28b828d0fcdd661d188f282640738049d667309cca7e0850e01c89120fc9ddaab98c6e3b6a08e4378bb2ae7abba8298d0e258894a82d8dda792a7aa1c1a0521d988fd0fcdd6601c83f22449f8280488da829897e0258906171a70e9d74907143805e2419a61236c3f280485f60ea8d1623689127e0850e0179cc27328dce3e2a08e2238906aea846634386ea82d8dda792a7aa1c1845a399a052a248d8a834ad0d241d0de4138ef10fcc9128049f82143805e17d83f2776aae631ba08e256a0a633e8bb233490de4178e8d0fce0127e0850e017820a77a9f3e4109046414a1ea435920a0fca0a633e9a6282f9b5a3d1a75d0fce0127e0850e0fc8f3e82385c611b407375980728268906ab99dda8049f8214389d22b6ceda4478681274c3aa29d9745241c0728269d6623cc8f25cd4073759a0127e0805e17d83aa3178906776aae601ca0a63c18bb101cc3aa31785f6241aae67769d668049f82143805e7309cca3458f06ae7846e1198d0e823a0b6223aebea31a62e2b6802601ca7aa274987e85e49d37898d16b638da2b7887665424907759899a0829dea2418f6e829490702a899a823a0127e0850e3cf8aaa171860628a846e7f890d2050966d230c21a7bc45f782b890677685f62938906776a0ae23085f717da099230c8c22cc9d65230ca662419dda82ba01217a90722308912274a08e256a0a614a8b172f88ebe77a48c32419dda82b8b162305073776805682ba01217a9f82143aa8a3c1d0de418a24677a8be30879ef1)) (q (packedGroup 6 0x14e9fb213780722809dda27ca08e01b89b209c83ab77a813a37e828fba6819109cc01204d805a34b808608585c6129a91201c8a02804990a059ae76b644217016813634b801201c8a0277689f2823806e80489b2085a0b237188ce82982727f8813e067905e415902686c8592327828e7ec84fa12d428f1138d622a28c7509cc01204d821682c88ce829805a34b808601c8a0277689f2823806e804860219484a677a853a891a0ba7ec4217016813634b801202180722809dda27ca08e01b89b20859fe218084a61568571085c13e09c819d04dc05a01c8a0277689f2823806e80489b27e0aae6344813641790da462ab3a2cf413704da0b20168072280aae677689f2823806e26ca2460679dea04f88fd04dc05a01c8a02ab99f8277689f2823806e80489b204da0a61448bb235090d2437a1ea418a2460679dea003813e7f884be3c341370168072280aae67e09dda27ca08e01b801280489b225b8b3e43490de87a9062891819e77a800e04f9fe21929fb2138abd9016e01201c89b282b828e8298cee0169dda17a821682c81360ea44b30839ef1085ccee7418aa6497800604ad062066405b085a09a82b828e8298cee804805a004807226c812a04d9fb213e8d4612c85c6be8865277aa0be43ea1ea4829112361868a2478846823855a86644b312c86d523fc6527f8413782ba0121959dea1939fe2be88135236cb0a3f0412b085801207f8129085e0ae0a3a0a633ba012016801201c89b208a9dda17a88da085a0b223f83ab7ec84fa35183aa7f8890f194ab8a77a48ff14eab321938625085e0ae01c80120a3822a776a01217aa0a626c9d06497906201c89b20859dea04e8199236c0128048e0a243428f016801201c85620a388da35388ce9f98a19236c28e0168012158807282c88da286896636848db82ba0120a39dda004805a6dd85c61588d2201c89b22369fb2352821677a813a72b819a13c9066814903a6cda9e233fa0b5236c96e913428f004805a0a39b75233c96e2c9474701aa43e2ec46d777a86527f883ab36ea97ea04405b82ba01201c9f821798d0626c805a7ec84e20eaa0b212c9dea1949fe236e8dfe494925a86c90da8a680064fd44b372b868287dab810eac4e21798d06a789252496a1ea436abda00093f5016e0ae8049f821798d0601c89b201686561939dea7f8813736ea1866dc405b82ba0120169f82179812a192861e5b2412b82ca09a01c9dea29683a9016e0ae8049f8201c89b20169dda18b81367ec812a8298512ae48dae36ea0b21939fe104dc06a80485e6341807226c84e24fd90d243790e286c906240ea70a04d412b004896e7e0806a80485e6341807226c80be152985a142a0521d8a08280d812a9ea847643490de438a1b2418903a8768137891a9e235e412b0daab2d016c22a004e01201c89b2759812a00484b2171805a82680f2776990a04da0a614a892e17d9dea1928d6a7ec45f7015813a982ae6606441377598072804812a00484b2171805a82680f2776805664289b204d9fb202b84f617da0b21949dea04e81924bc905d17dc4f602b807203c9dda7a390f687a904e444a5fa1a28922823a19a157884504dcdd234b844e356853e23fa57ea0ba19a294ad9233986d6205a4de28540f326c8a0a303a08e137806224885f68298cf603c9d567ec8536814a01e0cea936792405b1718d2e113807226c89f2280a08e776990a0188dd2016a0b21949dea02a813a064905e415918a41aa2428298d4e0748a2a31d405b37480722809dda27ca08e01889fa26c892a829a3de0169fb202b84f67a390ea43d905a413819203a80e204d8912b648f563eaa936792833a814855e36844b3004812a759a01201c89b212ca09a1d19dda01581a24179056409904a86c88ce236a0a614a892e97e8ebe32948db01c812a004a01275984b21d19dda01589b2068905e409905686c88ce2369fe2adc8c9e23f9fb202b84f612f48ff3538dc634b844e195853e8e988f38448c75236c01201c812a8049d6612c8746776805626c81a24179026415a1b25c688cf7769d66804a0b27a39fb22e4864a094474775984b2826807226c8a0a1858c0e823892217d897e5ad45f701884de14f9fb202b80ea410904687a91862298c9212f44b301c89b227c8a028239dda01881a24179056409918a86ca242829805a7ec80ae13d9e8e82c84b27f8ab7232784bd016cd5a14fa239004c12a759a01201c89b282b85f6776805617a81a241790564199126409904a86c903a9c29fe21d18a1a34e80a20049dda17a805601c89b2068906640e9056417902686ca70a7f8ab821939fb213d9ba2233401382ba01282ca9e27a39d063268cfe7eca0a682d8d5a14f941a987acf28578d9a8149e4a1baa036244852200480591d1c9b217a874682c84b31949dea02a864e7ec84f612c4747a789e8e7418d027eca0a68238d5a14faf3d17de0ae04a9d6680485f6171afa205688f28268746377864e1709fb2236a0a6262abc2) (packedGroup 6 0x8268a2e074426346290da10f888634494ce40884762b082620a486ea0b99e49085df82068801218d9dea82c9d660178216776a2464179026347985a37e8661085c01201b863677a80aa01c8a02282805a826a08e7ec892260441a301ba0b2004807226c85c618485fa7769fe22508dbe04aeb56066406f82c801201ca0ae01b812a0859fe217781a10aee01e8144217171a0ae36b89b208585526dda9ea70b8632866a0a633a8d367eca08e350863682d84422219dea02d827204dc502814873e1c9813679242731108d4236babda43a922e47f8e7237d421782b9f8217b81a30899dd904ac06e171a0b282b8dae004807226c9d6606882167f884461779dda0248de68298cee3508272823a79e04a8062a2c84de14bad2e127a05282d8726397a03509ccde6829a19a27d85328269fb224b9019085dd6682b8dae004807226c86327ec82728298cee141812a0ae9dda01582160ea427300486327ec80ae110807226c8de634885568c09dda129a19a015809a8239e4a221863677a813a064905e409918a4088dfa881826a13fa0b680d872e81441a3759806e82ca0ae36b801201c89b27e08d0617b85da7769fe20689fb213a8272829812a0aec9f618d8fa2826427382c8d4a13aa0ae01b85da7f885ee776805e3418dae01c821677a9c4a37e90ea09ca08e27d8b0a826427346186ea82b85ee7768d0610f8dae26c888647394ce47fa09a2b08e8239689fe82d83728e4421718d8011068e0ae01b9f82176805a7f8412b75988ae823406f82ca0ae004807226c806e8299d06494925a86c918a04a81a275982167ec82727f891026d89dea04f81fe7764273154aa4e17c8d3634e985a82da08e140a206814873e792421718c9fe24408bad068c12a82c807226c9d064979062496918a494a1ea890a08e068898a7ec41a3004807226c853218ca19a7f8860a776813e015819d04ae0b201c89b2741925286ca1ea0049f8204a9fe24409dea18f9fb213ba801066c06a893412b01c89b2741925a4369f826989d66494a1ea0169fb213baa8a37e8fc2776406f82ba0b2004807226c806e3798d22776819a759aa4e7f8813e04a9b61066c0123799dda82c807226c805606685563488dae18c85f27ec84a68c0985a8668442352809a13fa08e792a0522218d021d0872682d813780d80bb8818e5ea53406f82ba0b2004807226c9f8201b9d6604d9dda01a80ba066eb5e7f84167be0819d02ec072004a0b282b806e02e9d6504ddf8234189b202e9fe207f813502edf823418dae26c863618c9dea7ec8d4a02ea09aa788a2eba4925102ec56ab6e406f7e08d0682c801201c80ba7f8806e34189b218f813777a9102443903aa7840bb341805a01bdfb213a91a5016c632004c07226ca012004805a01ba09a02e81360218d2e059a0a606685c612984de14e855a7ec80028238a0a642865277a88fa82f40033518cf62478001066e01201ba09a059a0a604d80ba016801201c89b20689dda0859fe204f819a415906286c911e48d868213e85267eca0521d89619085cd2e021860219484a677a853a20d41a326c8a0a303a08e137853a33d891e7ec8d46000cd8648f924287a918612f8002229416704d80ba01ba09a01680126dd856217186168e99dda244896639da08d04dc0ba01ba09a01680727e081368298166ab9a75e19386522829fb277aa08e2479609059df828048136829851201ba09a016807226c827104ddf8201680ba37180723458d4e04d85c6ab9a75e7238652283a2861158f5631d8faa844a0dd04de01201c801201680ba0599fb213889b204d9fe20859dda01a81a24179056436a1b28318c96ae1421780481667ec84e235389b2282a08e5018912b8e41673538d163718452152a3a619588f104dc0ba0168012804807226c8136776806a068905e43690261949dea1939fb213892ed04dc4563538d1637186061948c7615ca11215ba3a502ec06e826805a004a01201ca0b2294813617182160218d2e12984de14e9fb202e9fe27528dbe23640bb34b8086129853a7ec855a6dda0a6a44844e74682ba77680ba77a8a2e2e840bb02e8166013ad920f086d2b6542bb9bba285085e0b280489b27e0aae69d78a0a823807a34482168298512247885a229421708581fe19a4217345845602f864a085413701ba09a82c805a004807226c813612da0a61b59fe236f82ba2828c0e82384de14e891e33d8e3e7ec46d704d805a18096c912dc05a004807226ca0326dd9fe218582bb36f9ddaadc813e04ac12a442413701ba09a016a01201c89b27e08136829851209cc7467768a0a7c4a08d04dc1367e0421701fa2868898ba504de01282c805a004807226c81367ec84e209c9dda28282168238fc67f8427301a82b9085c606616856e15c41370168012152a28d01bc05a004a01201c89b227c8a028239dda01b81360218d2e08585c66429b76129a0a614e9fb209ca0b21949dea04e828e82f427300481360168d2e021821617184a6))) (q (q (packedGroup 6 0x814a03632a833a328914117cdd6682b8cee80480120299f82179805e9ce458b17185ea1799dda70a9f8115ce1d2262456b4a3a291154c55200480a61a898a1154c2b67769fb282b85521629d65154c4ea1419f82829819a82c9ef2091821a826907a77a454b1a3a05114ed8060f745032f3a1fd13bcbce9fe44b7029955511dd99e5d19a5e9689ae110fc5da27643ab62880a65a943736a280a65db406b337889654580690bfc33a81042930a4a09d0b9c2e67d586f278342e71bb8706788428f0a395350a4df761769fd50a3c28e13b8506748428f7dd9d5e13a9fad09ac53621c421730c8fd5066cd2287741939d9840d059c0920288a2104dcfa61d0a78904ae1d27a340ef03b9d5e148a04503bc52a1499d4d02ec5e6827407379a85e67ba406f00181d101ac8924a6405b0808881004c01201680ba01a8dc275980ee829806e141884d01bc01201680ba01a80ee8298dc2759807226c806e776894201586427ec80ae04a89f2826892e064ae6603a412b01c89b2004805a02e806a3709d6603ba0a619082627ec40ef3539c7901bcdc275989b22828de6303a08e82985328909fb24608d466db406b016801202e9f8201a84de1909fb213bab06829406b7e080ba016801201c89b201b9d6609a9fe20899dda01a85d6066905e436a0c611b8cfa823a0a615a89668e9406f7e080ba01c89b201b9fb203ba09a09a9fe204a9dda175819a41790267d0412b02b805e26c8a0a8238d12248ab7a22940ef7e080ba01c89b227c8a028239dda344826a7f885d6066aa0eaea40bb016801201c89b282b80ba8298cee03b9dda04a8166137813675986427ec850281482162868d3a866aa4eb7085c63a69fe1085c01204d8242759416701c8012016a0ae02ea0a603b9dda1909fb235186427ec864677a863a7f88dba177a21d04dc0ba829806e7ec8072004805a82b80ee776805626c813677a813a064905e409898904dc012191805904ac0ba829805a0049f8204a84ee213412b01c8012016a0ae02ea0a603b812a77640ef33b89b218e9fe21118dba0599f82024860a03b84deb4b849e866a0b682388861909fb2351813503bc2161909fb20a380ee826428f26c89f6098de5282341671909fb213b86427ec8d4618e9fe21768dba8878b0102ee0ae016801201c8d4e01b9fb202e9dda0a39e5a0988012016863a7f885de04f807226c8056059428f01c8012016806e7ec80ba776a0ae26c9f8217b826aad89fe109ac01218e8059098dd66233896628641a3244904a97e412b26c85eeaa290de418819a31f40bb353a0ae26c8de67e0863a7f88dba17680ba13782fe13a9d661919dea02d8142495910604aa7e6823412b01e826102ecde67e0863a7f885da353864677aac0e43492f611b9d66823856a9f9406f0168642004405b004807226ca0b201b805a3709d6602ea0a604a9fb2141818e7768942015828e6e1418f3509d6626c8a0a823a79e33d9fa6890412b02ea0a6004806e0168dc2183807226c8532303a19a776a08e9e7894229f40bb004806e0168dc27598d2e183a0b201c89b237985568c09dda129a19a2508056026a08e792888604a9fe21118dbe0639fb235280ae06790ea6e184fe814854e1c9a0b680d8d0a02e419f111888686f9186407859a881826a1fba0b6862a035063c06e89f801104ac05a01b80121838d2e15584a60088de67768dc2759807226c863618c9d1ab649dea7ec8c3a3d58faa368854e244a05213f85f5016c06e00480727e0812a067a0a60169fb20689dea18d9fe21759dda2808a0a063a09a8239192247924a7e641a37e0819e829805a7ec84ee01ba0b2004807226c8dfa43a905a461818e776894201a8191063ccfa26c8a02282a09a823807a2e7405b82c819e8299f8233e812a01b801201c89b20169fe21759dda2808a0a826a08e01e891e2299182481818d067c12a7e0806e82c801201c89b289f9fb20679fe21759dda2808a0a826a08e06882170899d65068cd1201e84ea02b892295eabd9067c072004806e7e081a289f9fb2345a0b226c8dd218da3de77a80b60679dda250806a064905e415902641a8dfa07484ea28b9d66090a099067c072004806e18d9dea115a0b27309cca28089ee8a1a09a2948a5a7729e863d58a2e820a262202975a59d882e7bc971e217877904adf82067a0a60a49fe201b8216759a0b236f801201c89b204a421701c89b269890de4189192066a24208542937e0819e8298cfa01ba0b2004807218d9dea0169fb213b8dfa43a90d611bab9e085e08e2829dd9067df82068806e82c801201c89b20679fe236f82160a49fb213a9d6604ac226776894204a429301b8d16004a0b201c89b218faef277a89124409106442918a418819a7768a0a823807a34488a5085dfe282c985a15a85427599fb27f49b8677690ea28290d611ba08d067c01201b9f82068a0b201c89b218d9dea085863215a9fb261680b6a568226776894201a819e417905641a826282389f2) (packedGroup 6 0x6b39aba6b88a6a6bf420b065976107fed1238841a321c87ceac1414f371844e34b8c75052eeae577412b029946d03bc8922258a55039c60274b84a6008ad9221c874290440bf7019c5e1789b7d01fcc3a59e9b0101ee9caa4a8c0d002dd6a7718ac67754007345996ab869b3d000c0021308002001864e82b8002001800a18ca01282c8012029807a02f85fe776807e823aa1a87840bf18ca01200480a6192a19a77aa08e01f9dda70a80ee8299aca3ce407f34085ea83ca1f61a1407b193807a17f9dda1718012029a0ae18ca01282c98a21a1911648ba86a829852a7419d6626c8932257407b00480a682b8632804a0b2628864a6489dea16285ea8299dda14aaade759996a08a9a6e28ba099002c00a1308001002df8282b800a80485e6001800201e985a18b817a6358012302a012179985a341864e82c8dae0299cbe731867e87e859e446911662390da48b83a63cda98e5089222a7890a626d8b9901ec07e82b9f8280485e6193a0b236b850a14385128149d668298d5a21e87629f9a08e01e823e82689c688ba9ce865407f7e0a0ae80485e61938012029992218b801202998a282ba01200480a61799922114850a143a05275980be1dc864a01fa0823f9acde1db9df24aa8581002c00618c8001001c002001800a039853209a40e700284de001a0ae7f8801202980027e085da34186b2804812a039a0b104dc54621c412b19f911a44490da86c8fc9039c4de068903d003d11a436ab11002dfe200480a682b8002039a012be8800e039a0ae7f88006002a012be8812a1898dba11180120299cbe82c81368298cee350814a63593ce87e867e4469112445924648c9206163922e3618f2e83983a6a788b6a8f5414b804852a2659d6504dc002a1a800904ae19a616a08e04a80ef0249c2a127a0a614987f9039e0ae7f8800600280ee039868e1a4a052866a08e04da0a614b9d6670b8d368074137379812b4989dd903be0ae7f885de7768de6b4ba01e152400b001a0ae7f88dba00480027e085da34180ee804861e616850a14385128149d668298d5a1f487629f9a036586880e823800a56d9526abb40ef1a88005039c692616400700084c27f88012029a0ae000812a804afa2001800f1959dea6dca1b24448685001c0ee04a8012029afa26488626024a0127f8a0ae72f9cc682c8136814a4663e9a0b66a29a963028f7606d8686697911a444904a86c9b626dc8006003814e0529dea47d820a07f920e8269d664268a76039413700480a680480026288526a1aa0a504ae0ae7f8801202982b677685de27640ef00480a67f8a0ae7e085da648861e00480a610fa0ad016c0ee8019fee14b9d41000c002137a0ae7ec812a04da012154805a77685ea157a0a609c84f2156455f137857209ce0ae8049dda17a801202992da7e0405b80480120299fb282b84de016a0a602d9dea15781fe09c455f1379fb2804a0a602d9dea17185e607f9f82759857e89287da21440b700480a6621405b82ba01213780b677a805a7e085f2759856e21c405b1578059154c1368048012029a0ae00084de7f8afa236e8552776abd2ae1455304dafa280480120299fb200084de1588136154861e04a800215cc55e21c4563829856217e8fc2759455304dafa27f8a0127eca0ae0008dba00480a6137867e02d911a444911677a90da409a1b248b81fe0548592759800e4bd84be7e0ab8202489b206f413704a869a000412b7eca0ae00084de04aa0a63518552804813677685ea00480a66ea455bae29dea00480a609cc55a759413704aa0a6154a01200480a67ec8002137813607f988677a413704aa0a682b85528048cee00480a67ec80021379d6615f857a02b8792024856217faade04d89b26219dea194a0b251f83726a58dae2b3827246745638048012029afa215c41a38048012029a0ae7f8afa236eabbd04ac012029a0ae00084de154a01217d9dda17a812a446867904ac01202985528049fb282b85f677685ea00084de648862e1589d6604aa0b235380ae15781a285b45f715480028049fb202d87f517cc5e600480a6156c12a31140b700480a613780b62358689154c69e00044f3156887112ce20a7a34443b03a211000c5527ec84f28298442000a012ae284b277a40031549fb213ca0a6110a01213ea0ae17c85c6be885ea8669dda823822aab7a09a26c800117ce01213ea0ae00480a67e085e6616862e19f911a07f902682f9de9110e01213e80120299d6617c860a616812a82c84422438625110c4fa616a0ae4f38cee351844202485fe17d9fe23e9a0b636ea81226e98e1182e0ae171a19a892a08d13cc5527eca0ae804858a00484f26168da21829d66b6e8966826a08e27198b606d8a19182cda2244a0ae804858a00484f261680a6182819a04aa0b1182e01282b9f82187805e4bd90d2437a1ea4139e8e7cf88e113cc4e213d84f27e09d668148d226cdadc2792a0b6368896625ca08e2bb8f3117ee1d282f45f7987a4668579e4a)) (q (packedGroup 6 0x1880021a58d4e8e98dc6723a3ca24f86fe395406301888c20034063003805675980120299dea0189fb2150a0a601ba0b201ea09a24b807f28b9a4e8419a6d01bc00e21380637599dea02a84de0038062829807e82c8dfa29390f6826904e41d892e28b806e03a407f77a800e759807e8268c7e017c92e35180aa000a18235a850a43d9dda0fc904e7e0805e03a407f77a807e00340637599dea02a84de00380561559f82017807a826806282c8a2e37e90f6413907603881d60cb9ef20f98439018ddea0038c7e01ea09a759800e1559f82017800234580aa137805600480627768612a098a0a823892203980e901eca4e003406302985d6b96400f003a0120159d6600480a6018a0a614a98a1018c062003a28e0004063759800e804805600480a67ec84f6628400f003807a1928136018a09a804a0a601580120299d6624b9a4e25f889a6a2800e00080f269b8a6e6978a0a22c990a06599229e08e1a6a540f3826a0a600480a624b9a4e07c812e6039d467bc407b0008136018a09a804a0a601580120299d6624b9a4e25f8d2a00384de7ec857a12ca0b203c992201e86027f8413700384de04d853e151a0521929f8280480567598012029a75eaf7a1ee017800211b846672aa08e1c1a0b6282890504dc0023458062826800e137a0120159d6600480a67ec84b282c80f264888fe01ec0ae00480a6000867a14b911a4448c9232790da86cab12ae19f821859dd9018cbe2003c05675980120298002018a0a6003a09a24b9a8a693825225f8a0a2399a5e23dacad003c062829a0127599dea02a84de01580120298002003a0b23ce8d426a2868a34a89f24469112436a1b241a92060539fe236f81421668e3a99381cd003c07a7599dea1938d620008dc602a84de0038d2e0748a2a10f8e5501ec062829a01277a84de00480a66219fb1018c4de01884c28049dea82c80120299fb28828df9018dd6677a84de0189fb214f864e003df8280480120299fe29d7abbe19e8c96003406335380023718d168049d6677a80aa137806203b8136115807a3399c8e8f295de837a1120ad8e5504dcd4e0008dc680480120299fe21108136171a75e723844e052413714b8c9eaef40638048d4e0008d167598062364407b00480a600085c6181860214b867a7769f8232499de44640571a8a012759801201ea0a614a819e01581c221e98d6107842a5e895a602dc2fa2dca779015c19e8049d6601ea0a614a805600480a60009dea02da0b23ce868a34a911a4368136053818e27c8251053c272000413780480027f8903252e8c0e77640b780480aa14a80120298d621939fe205081368048012029800234b8c0e05380b628a8261067c0560689d6601ea0a6804852a00480a6192819d068e012759807a829852a01580120299dea068a0b23508f3a1a2911a4449246481826a826892e28ba76a6d6426b804852a00480a61a2911a436800234a89f209a8273374ab4a3898a3e7e0426b80480120299fe240c8142a3c8536642823222041a3759807a0688055098e76e19e41d3804801202980027f88142074906a444867a64282729d741a3804a0a614a8012029864e067c26a04de75e7e0a1ee698407b0008d160158d5a3658136015dfb2759a96601e8056829819e82c81a277a86367f882620819dd9098c50600489427f49f267e085c6062a19a09841a314180ae37e8a4e43da09a413892e13c419f1919d6614180ae77a807e826892eba984f101fc2367768942759850602b80022628d6a43d89129e7907627c81d228a8aa9015c07aa599d667ec80ae0008d1601f86367f8864682c8dbe068a09a0819dda25080567f49f8218384a6866809a8239e4a272819e7bc90ea2179b8613fa051068c00218d9fe2345801202982367769fd27e0860e16584a61ba809a7929ef2217a05213f833a6e190f21ef407f0008d1601ea9667ec9d6677a81a282c8a4e82683ee13a84fe7e0a05288e860e379854e330a28a8f7a19a01f43ef28b80ae0009b8643d904e41d84f2074892205089428239fe2a239dd9068c002345807aa59a3a6068a1121a4a825068cd4e3718e561a4a47672340e70009042411a1ea46184be32488a626ca82662085c6b039fe101edfb27598012029a01213d807a14940b70009d4aab99d1a0fb80e501edfb2a5980b6759a01200081a28298d4601e84f602b8012029852f87484bd01ec6529d7807a64241a3068800113cc00297e80ea776805e3039f8102ddd6680484f600480a677a80b682984f2149c4b282c40b78049d6613d80b513ceb06000406324484f600480a6000895a13ca08e4109046413806287a91864479ba219e8c9217188a626ca3c9142c9b224b80ae000898a79490f6823904e282a5fa77640f380480021718652a09a75e03c990913cc9122569f3e018a08d09cca0209c444300480a67f8990a1104447029973510fcd621148e5231d414b34ba9ca0528ce504ac12a4d042b739480ca1158fe109cda6aa72422b) (packedGroup 6 0x2a78eba1cea52a1de897625e8d5a71342bf0459ef5019c5262db9f86483a17e484a33a8ba914e0e989b209f8ac23cda98e17faa1e9aa84b20fa806639c82be9e1828653988061ad86be44b906290185ea15bad490afc0663cd92128cea2ea483914e0e994e60af8805149c52614d8b6e09f89b20c09a669aa84b239b828218086b61d587da3688da682988667b946030e98c0a49a92128ba83da8ce920e4538f3653a83e9063c30206397fa3178ffe182843f0e7843d063cc5e3ff8602993818e5979f2e673860b1f0a445180c302613818f3cd83a63178ffe09f8c323028c3e0159cbe49a83ea7bc920e37b823e088818d0d0c3421ce80d641f45ff7429be212c443f57f843e65945fb84e95cd16ec30255f45473178ffd149c30261343f330e93a50abcda29949ee509fd3720ab41a706b81a609fac250abc2ae0f783f2832921265789390fcc3de0ab82ee0c097e101accba01a42af0ab83f231787c29bba38e954863221c9e023ff965a149a5fd0fcc2ae3ee8c5e1f0a6eeb04a38e193a55218c88723ffa5fe13585b61929df2bab42af0f782ae16ea5520fca4760f782ae832921284d95fe9349a350abc3f291d83de15182ae9e999c5151c3f295483de91d8f029e9965513dc75e1d5849212386ca1b3aa8e54585450fcc3de0fc84f616ec2ee65944f70fc9a3a0f783f217ea0ca485a41a484a136483a17e2d6945251687c213d99fa8cd95fe0a782fa9e1a4d253c83420709a361ee86a204080d6970988e95c89beb98961eb8784861b28d8e16e9ca113dcb5a3b7a0ca485a41a484a1364838c3e13d9e2e57f44f70be84f517ec3f2169c3025fe43f30f783f24dc8536832a64e484947224e43f395483f20f7a9423f641bb06da5c238685a606e862e18984921688ce68958115165cf92ae843f30f7830283292128ba83f255f45370c09af912acf523ec4417939840bb929a4d0e2c45a9804383013a25257d430398e8301076e62260d410702184a9031c0c60c084168de830e17fa62216540c70c084160c3840a8deaa6e1f4ac12031a62207640c70c085fa1f48416a9bac1203182ea00b982d031c4160c3840a8e087d2a9b92ea031af368df8bf28aeac120e283822e5ad4a1b9a19e32d8cde14d8d92041808618f90a261c45fb0c0830e10587d2102aa6eb0481da105830e1028bc20b285f917fc4160c3840aa9b87d2b0481d917ec7d2a17a40d17de75e566aae5165c2ee0f742af0aba34d164c23e25d4303164af620c080a6960997e7cb99e110fd09a484a2ea7cb927268d4303960843e0c985960c08efa52aa8ce7af8bd21d2430310faf6231780a6403a8ce1758302585443fbd880a66788592bd88c5ea338bee2f4a0ce40185960299a9642692128ce8b723028c5e0298f36b0584b29c8817a10f8f86000a9560a08e6e37b8af28f9869608f808a2e18a1e17ce1b62a645d72f4a425165c596029af626488326a338bd20e68bf2164a5c23028c5ea4e909a484a2ea0f5952e0a0801a3ada472935a69a403ad122239ad9165c0a6bd89a96bd88c5e165ad86404859b08e8001165c0a6bd89922164909a484a2ea8ceaf623028c5e0298326a33a9460e6901283383da80499ea62f4593029af62585458f1b39199162e19ab2f41d33028f3642692128ce8f868ba920e4538b7212c82821108e6eb0583a630f80a61d586b620185de04faf868a689c286c81d2444868671645831f0875515cceba0b5875d15bc6c240a456330283a6a63a6b29c88f363e1817a0a08e61157c86a01541d330881d10facc060fa42b7bb082b5156c7aabb745570caa845147ceae14745534f99e75153ca0a266454b00fa265151ddf270645431f59d7914fcc0231a45373378e6914cdce673a452f3099eb1149ce6e3ad852507ecf3642692128ba920e4538b720e9ac169ac895605e82822bd41db07e80ca076452775b83dd147c8d29a6450b1a7aa9513dcaae0a791ca47b89160d041eb2678a8a9a381ea40d44f3b35967d09ac45209a44bf067980d12dc4b658544b3848aee111bdc6ab95902e951446739b9d09110cc068bd443f42692128ba9a7e0fcc3a621d43ef0a082d2a7783dd0fad8a6bd243af1b395150adcefa130865e9c64273371a7f509ac4e64ee42632e19a85097cc329cc41d751883dd074cf360e991f5073cede44f41a30309721067c0a65a040130049a95063e86e287414b0e782fa052414f8af99e1052cb66983829e8ee414358587aa65f41375df812f5a0970eb35955503ddcfe7aa851e79840f32ac83ad03ad6ee0fa9559039c24eb8c980d038c2fa0e7a3c102acaa2097407f0b896ea55583ea5d8407b5ba9746555a9c65d8406f57997e2a039965018c0a65df405f029977e8d09681004c0a65de400f0a089e1001cc122d880f5000c00e230800e0159d6600480a677a807a8268002829892e001807e82c4007190863a7ec9fe2141805d000c07a8269dea01ba0b228b80020038062015801202986960019a6d01bc00e)))) (q (q (q (packedGroup 6 0x25f822a7569fb6141a0c103dc0f61249cfa14a9e7114ec0aa3d586ae1f3ac3a843859ea918bd20f085d621987c21d8865a07d81e6032ac2636c93ae878888a0268539143c1ae0b6a8a1027c09e17c40b70f780b609f979e61b92e256844bb3e6974110fce1a5d09bc1041e98256b40b754e96ae5a3936e5a840ab167880e1a4983eb0e80b610d887e71980aa1b487266798666186861e52cac263718d62b948e5502ac0b61a484361679c66203ac3a1f3ac961b687621969e4e07983aeaa3ac266f693aeadb810602a42bf195ac9d0a5d78267392e2615428b2bfa6f902dd1ae02d418f301953e2dba2e6ab340b710f859e1a480b6063880e1e4828a0a580c20af87260f7861e1868c1637b817a12c9846763964d12ccede3ca84b90a5c7926cb984a5949e960be99c291e82be6c5428b10f859e1a480b606387de0c1418f1f495525dd97721e48b7e1f0ac965b98e3612c40b710f818e09f87d20af8c0a167880eaac86921f38792b25876238d865a070828a02d97a656097e6425829a607acaa2e1ae3502dc0b6595428b0a29ec249a428b0a580b657b926a7a88e8a0a29215063c43e1f3818e5ab96aa1f087d2132d68e5279539063c7d2167880e1a4843e1e4818e5e096865568ede0bea69e5ce87c2b2587621d9876a5bb8e36196936e07083deb3491565d5853e5d2418f1f0818d12ece86b10a4c5063c7d2167880e1a4843e1f38792b2586da1d886de38d865a063968a12e9665063cc06b0e818e1329ec2aa044cb54f84bb2db84b33a2a48d063d3565579af60a0ad5a0eb8ec2063429761595860d797e9010c0820f3403f0108032008803e0a5449303d85121439d0d10fec3a3d8a5e6bb088621678e52842880e03283c21d886de196af2a0ebc1e6aa3835bb0984964eb434f66e964a188976d0afc6920af42d7aaea216aad418f167aab22bca1e206342d3b0e862618b85aa16b847e339a25605142c71f782d265b8b8a1b1a96a52589e21d38a421329b55098cda23bd8cae09842bf167aa46bbe872e1ca87268f98af2187861a2e1854d0a5ec3a0d642633bda22e09841fbb0e8f6201a959e36c418f2bca3e64eb992634a8b862a3417f1cc817e2bb416b3aaa6ad01ac0ca07d806904ec73269440db1f086c61dea38e3179e023ffa8e9019c302036984e09f8ab2036818e30292860198b8a04e81d26cc413b04e806701980da59582faa5799c5019c29603687c249a92128ba818e46f994e1ab82ba595926a483a17e9e181c21f0ac1203692128ba818e46f994e1ab8bc20e9806609f8c0a01a846e07e82be63890966b09a766c18a6e05a42bf1f0ac121ab8b36b529ade16386ca13482beb09849215c84ba8c742bb31791b90a5c0da0199aed07ecf2696da6160a0af2a3ae84f505ac9929af920e85fa7860708c0a30f91f66ab860a38da7f619a8bce3d78f5a135ac6e05a418f68d80db07e818e0368302a8797e107ec18ebd292128baa98e05e920e4538b6e12c82823cd83ea37ba6aa39b83a6019827e1f0875e07e8b8a2ba9f0a278ab4e86d88be0aea0866d5886a28d41fb06380da01987c2bd292128baa98e9aa8e6e3cd83ea0c085ba0a589ceaf986ae07e42970c09825063c3025fe80db06380da019aa1e667818e036af4a484a2eaa63920e46d8f360faaa1e6e28c0a27089ce672a8b60d58b069fd8e363948a3266941d30d5a7f674f8efa31583168cd83ad063c1d2063af49074c43e036c0da04ec27e10a8ae9036c06618080da04e87c2b048f360e781d293c930e5718b6e9aa86ae18384b1074c06618080da04e87c23cdaf4a0fa920e4848716453a2ea8ce856256e413b1f08f360e7827e3028b72b0582fa42684b2742a77a48392120a0829639b813a453a33a1608f7a3e186b62f388068ab85de8a6910a418a40627081d2a2d886a6f440db03695fd0a1c2d60b18719036d26a18492125c1920e85f9216180a78690687c264680a63eea45620e9162b0481c201a82fa2dc8c0a587944e515988e1ee90966bd834e67e82960a180da69d90220719a11184c066682460f39b828213d460b05e8232088a742722833a6d446031f085a731791d5149cb463fa43af394a3ed0d0cd8267e418f484a2ea10a834209f4067063806609f842a2db9f86484a2ea0d0c7d29fb418f169827e0198b6e3029f86484a2ea10a87d26ada4e1019c526019843e1498602019818e1f082fa49a92169068b6e09f83ae0d086090ebd26a483a17e484a2ea302909690d87c29e181c209f8282097988e1acac120eb460b49a920e85fa456484a2ea302a4360e783da510943e9e18fba029813a20e9b3a45899ee072928d180c06657f4527169806701986027cb99c61498602019818e1f082fa2db9f86485a41a09f860a0d0cb868ad88b28f88a9e0a08341182c7c2b048b6e7e1920e85fa7860708c5609f8c322ac8c0a5479ac21a8909621c98e211bae1e9c6a18e37785c23f4a2810ebe5720eba719180c06659545ff2e1a2b622ca3e2) (packedGroup 6 0x51c03e0a1804a051970a1ab80aa91dacfa5dd967e3b7879ab199551051e2a2085814600f828601286ae02a970a55482d25ddacfa13c414700f828601293424d196e6069967e91d97761ab80aa08595523b782fa21c886e9f183de05196a29a797322e1834216784b90a1c0aa10d8ffa6ef4217012803ea5d976d01bcff216b404b0fe8ede02a86ae00f804a085a476b3e82be09f879a01b8eb60e2926a483a3620eb93825fe8f423ef8e3606e828692a43fb00f86ae02aacfa91d98520ebc2be00f86ae02aacfa91d879a012821601b926a1ab80aa484a2ea09f83ae3ad838a30d81b63869bca06e43af9c4a4a901bd26a483a17e01b99c90afc6ae02aacfa5a083ae0af879a20795550ebc2be1ab80aab3e821620496810b4e47600f42178a8803e012821609f86ae02a886eb0e887230da10e0f082d208080d64eb9bda3e688890b4d4260fe42178a8804a5ba41a702aad05012c2161e6849200f83ae09f8c360c086ea2db81a649a921648aa41a16e87aa7cb85620129789069c492085879a0eba64e84f95fd051d4ee3d581463e682d2069820208885562d1a1c9051d4ee3d58c3683ea0d20b58b3605144930eb879a00f821691d85720c0960684f9801085c0aa911821600f83ae09f879a1ba86ae02aa56a843859e0f084923e69bda5d08202b8744933d58c361baa0fa16a850e0f3888a4eb4467302aa2659643af1ab80aab3e82be1e6812e00f86ae02aacfa1e686eab0e95564d396820bea56a84383fa5d1839a070a776b1c434330d8f560b542bf81f803d09aeab6aae831e1e0419b0669ff63548fe906bc44e09a414b30cabc500fc0aab41803d038c39ea06aa31035c1f6683403f1ab80aa06b803e0d0406b038814a03584fe14885160169f96a1a9f4500fc03e0af83ae02aac12119806a124950611b449300f82be0eb86ae1199e0201a847a02a8c2213d97f60e9849113dcc2211e86ae02a839e13d84933cd849237b8f864a892b245390b6a63a6b205e8282186ad7e1d344f702aac1278084660af944a11b44ab3d6a61501ac03e0af83ae1199b2612a803e0af83ae119984278084660af86ae02a8582a5883de635ac1201a8b7e1eeaf527fb828213d8e6e3ae8eaa2a09ef613e84d67e845830af9a2912ac03e0af83ae11986ae2f0842a592446778080650ebd76e5de8b6e1e6803e1ab80aab0483ae01a846e55596825c396a61ee9af60a0846613d43af780803f02a9c0a00f86ae02a81af10d886d00fc0aa3ffac1201a8ffe06b803e5ba806666e435b193858106bcffe00f86ae02a886e10a85f200f86ae02a886e10a834e5deaa1e5c3403f0d5803d069ec1206b81a60b4403f00f80aab04a10aa9183c21b79b0a0eb94b2134835a01341af0f381ae660404b3b784c202aa572b048692a3e8f1eb1f8e6e35c82f23f3adca051848201286e283484a9177cb8a87883f6b3cabc5175c3f6aa8862d075ce6e3ad81d516ad60e1ae45838959add14dcc5e3fd830514ac0665de45075bb827e66f44933cd83a611e86a602aa9a2187817a1619422a638e6e4298752453ad79117cffea5943ef0a68c223a28b7e1eaa07a9a987222c780d6117a6f63c642d324682d109dc75e09d87510afc0aa0af434302a9375087c21e5c3418f54f87a606342bf3fd9c090a5c3ee0c1426bb758269085c0aab4241cf0858ef5031cf62889881902ac7ce03186ae12480c607380aa5a9829600d83dea5898e10a5c5821ff853902ac1ce02a988d073c7c20af80c61ab834207387fe14141cf00d82e2555849200d83de3b181ce368ac2e14a96ee3a582a279541cf1ff80360f784368558bfa8de852a5bb81ce0a5452b3cd9c9a5ba434303180360f78c5e1aba336a5d8ec60d0939e0c1434336896eab0b8e9682842bf1f080c600d83de10d80aa0af85360b887fe14a8c2e9168162855896a16a834277f45ab7ab95d114dc43600d80aa8cda9763688ec668d834292c42bf03180360f786ae02a87925b487d255087fe0a89716a6784925c440c7031860218287c203040c7180860a0af80c614d80aa1f485d617785a9175d58e1f085d514dc60a18087d203180aa1e487c2158853667298529a49659183d7ea7cb9585182ef6202a86021f48135180e4760af45f3019834d015e0120159fb213884fa7e0a6ce82945df1f080aa91d80c20c085d67cb931d175d85e84f978916bcf4a91c45ab56ba64e558458f91d80c1160c7d25f34537302928614d45737cb9659158d5fe5fea022659453b1f0850514acc5e0c1450731780c10afc2be1f087d20d342bf02a87c2019970e5de821fa8796e902ac0aa1aba4761f387ee171853a1f491ae1f084920af80b62ac9396167aa4695a9742b25a8921d88f9a381865a21e8202083821e07d93ae395a1e234f897e08a9fe67779fb604f9b95041cb6e49a921648aa8fa9f88105124cffa10d88790afc7c214e80aa1ab87ce8439396167aa4695a8be65d0ac96a2487623e6865a21e820e08782be07da1e2)) (q (packedGroup 6 0x66cb6ea3e8465012cb8a012413310aa685015c0560f78b5a09f81323a1819904cc1320159e0297981be2198f72bc083dd06fc1323dc80567808ec609f937201f413301583de09f81be3a18b5a04ca0c906fc0560f78f723178ffe93d8f723178ffe3b18e8682d419b742970d05fc0fe162ad4904cd2128ce99d67429715036c80eaac86da07a407301c856d02ad69e7fb4057bd8803e31780aa0158f7254481d102ac0561f08f7200f8c5e02a86b203685a63be84aab049a5a04c8e2a063848a04ed5160ad413330c80f2063af1622c817e95c40f331580f2b298bf209c8e21036de023ffab2102acf7201580da01987c200f8c5e16981322e1ad4a368ac2e1a880aa38a818e06f858902acf7201581322e186a21f085a6b52803e30c858a02a41333dc80561f085a604c86a23dc803e38a805603680661f08bc2063a19a07380fe2f3819a07fa52a1cd813907fc59226041cf3178da2b0b834a06fcbce06fa7f505fc73605f41bf394822a2aaa091063e9f2715815a1708de2391a7f504ccf7201587c2169803e30c85fe03f86a202ac05612a8f7203680661f0803e02a8bc103fe19abc540ab30c8da2b0bab3ead082328a181aa8638a1237888ca6c2405700f80565b2805608780aa01581fe1f3818e3c8886603f8b8640540ff07f80aa01587ce0638f22b0eaec238d886221987923dc803e03f828675c91c6056864e1948e5204ca3fe06fa46e09882564938a665a3969a0a2969504ccf2221888661f381325a9418f3dc8c5e3ff8c06073818e5ba84620858b864259735085c03e03f9f8107fc1fe1ac80aa3dc821605182662cd8401099c3569fd803e21b8f223be826630c8e2a4ec803e9c18efa100948a95c831e32da19e7008aed099c09609a9fbe4ec421707f80aa3dc8c5e06ee71606e41eb4ae81e906ec1ba0ff41ff015821e01580aa07f8b562e18a26bb892128ce82163c8aec219396ea099886a7ae87aa5554267099803e63faaf2a7c426737b8e8a3df42173688f723178ffe073818e1eeac2e819418f063955d07fec1201580aa3dc803e03f828608581fe3c8aec2099886a18eaed1099eec200f8f72b04828603f9c56a7ca3fe193826213996a5085c03e3dc80aab04828603faac607f86a2bb08c32b048ab27159532a7c81b20d641ff3dc85a5073c4ca5ab41af37181fd015c03e02a81ae01586b21f38c0649a921248591368ce922a90681ce3a29901073cf822ee99020fb95c506bc0563dc806602a8c5e07381ad07ac88ab1141cf1f38f729c581bb1f3ac121ac803e0a188723ff83564eca706025a4de4ae8aee6a883cd06bc3fe01540979c19f35015cf7200f8c5e025985a07a81ae2178866640805615b80021d8822294ba9ce7769f82a29a22e6eba0a506bc03e02581ae2e18da2acc9ee506bcf7201981ea02a803e02581ae3c8ac3a218985a0af828604c81ba0859ee904cc03e03f83563be8c562ac8c3207380f6010a3968e8a2b604c41eb00f80aa025985a0af81ea2e18da2acca04507ac2663dc8066b04803e02a809661682beab180fe0a182c60d58f2221a81ea06ea04a085ebe6640aa6657141ebbb0ac122ac803e30c81ce15d864e203881a1b68776b1581ea08542c700f985a0af8f723178ffe7daa06a1669ffa74a84e2144822208f9faa8199dbe8188d5a3688d9627388b664b426700f80aa025985a0af82662e18da2acc9ec90afc7a6b5942673dc806602a803e02581ae61686a200f80febb090a209881ce37582da8ff808209286564bf409700f8c5e09980962178866000a52e212409709980aa3dc8066301803e0af83563c8aec221a80962d58a26bb8864e484aab2206a2ea0e683da0f5817a0a0a9fa63fad121284097019aec238d8f2221aac1200f8c5eab180fe0a1a9f2715815a193817a08882323949ade2d2832a0c7a25640d808e025826225e84e608a95962e682fe756428738a8c320a142bf0998f723178ffe16688710a1eac60618952aafaca6aaeaab6339a14e0f08dd2208426702a8f720198c0600f8c5e733856e7bc8ffe0d582662d58b86bb88da24849ee68ba8da60e783da17a9bae6f79ee9099c0fe79a85e21799d767ba8e2a0618a0eaaf82d5085cefa3158c85074c0665b241bb5ee98f67a595b906bcf72317826502acab23dc803e3178b8a02a842a8cda14a2ba8da2acc81d23ff9f15069c63a18d9df102acb8a2ac8f7231780aa10aa3368528aea36881d23ff8855051cc5e11740ab0c580aa10080aa3dc8c5e3ff87d2a3440ab1f483163dc80667c6803e0b18b8a317806a3ff842a8cda87a9a182260c680aa051aabe7c8414779f9f1e17b9d7d02acda27b5831a7c59e7e1c2a65101ac03e0b18b8a2ac81d1012c2cebb1403f06980aa00f9cceb95a4b66e7ac12083ade6587403f1e6803e1ab80aab3ea47608581a6051828601282be06b950e59498de61281ba2df87ba6ba8c1e01a819692a8282bdf42bf68a964ab359841085e2a2069c03e91d814601280c1) (packedGroup 6 0x147a48201a8c364ff8ab20c58b8a01287d60158d9e1f483f6aa8a3a200993e6007a19e019406b3d2870d019e7aa8c2806601c401f30d831601287d61f493fe2c3a5e600799221e5985a5b196ba5b3806a5ad401f4f982ce30d831601287d29798f563eb851e4ff8ab22e287d60158d9e0fdaaa28e8a6222c3802aab9a82601980729ea8762007880a086866d01cd68e5b996f25b796d65b6806b3008a768b84067029825a776818a626405730d831601287d271f401f30d93fe2c380220078b8a2b9888e8bb94ee3d583162ac97ae0158ce60e589aa1daa8bd015ccc231489ad010c05601a80661f487c21e4804200f8c5e91d807202c830230296b201faa667cb97b102cc03e5b28073bd8804201987c21f487ce91d81361b0827e30d803e95680b202d810601c82ae15b9e6a3e6807a8f89da2a8040b709f8c3600fa55a17d40b300f885e21985f5019c0b2a59806602c80ea09f94ca1ac80da02da476010803e130a57228980f603b8c363029802183926a0e98eb64cf921103dc6b630d8c0a03b97fa0e98f4249a920e484914e8ba88060f683d6161817a0a0a9fa862a3e503bcc36302839e49a92128baa4360f6828205ea3e63e6a18a71540eb019a4765df80b201080ee10a80e903bc04202d812d03aecb215040db01980b691d804200f96ca5f19952993991902dc41e02c8042a9bacb20cf40b3bd8804202c9e2e04b80b281f806502ce4460199e2e09f8c36302a476010803e31780b2616926a01f991a48492162dc9f2e84da41a5ac87ba075817e1d7828294597c502cc06678b827e30d804200f9cce21a80b203a8eb605f827602d80da01e9c5503acc3695680b6863807a7158232088ac02368805a02aac8a569407b30d8ab23e4a28601e40b730d8ab2a7ea9f22f581aa3e68f9227b8baaa2840b330d926a484a2ea02ca55a02d98ee03682aaa7c40db863815a8a183ca3789c865eb40b7715a9fa3e69daeb6440b330d8ab205fa4aa11a828202c817a7158596a7e40b330297960f483a65fe407f17e956501edba6ae8406b0108529019c04201981d1010c05600f8c5e01ea4763be91a2780aec23d8994e01a87d21f3886621881ce01f80720108186aaf83de14182e2087407f94b849eab6a30202481e9010c862219803e01c8e2a254a23a30c80f601081ad01ac07a00f805691d994e7808c5e01a80b201ea476015807d02cd4ca06e406b01e9e0291d805601a9e2e03a406b1a8805601ea47600f9e0201a81cebb091ae02ca19a94ba302036864e14640b391d803e653977a06f99c501fc27e5de407b01eae7601e87ce04c803e02c80b609f80b201e87ce1ac886e10aa57285c807d02de7169b640b301e87ce04c86b221b842ab0e803e21080b602c944603b820eb8740b701e87ce1ac8b4204c8f5602d80fe09f932a95c94461b6811236c40ff1f386b221b842a21cac3a05180ef95ca71651185b21b68936aa140b701e87ce04c86b221b842a21c8216511407b04cac3a00f80ee01e87c2954a90a8e3a6eea5aa5c203f864e192a5fe77ca35901ec0ee04cac3a3d5803eabe849e12895ca51a802e32b851e0fc827e02d87d201e40b703b803e04c86a2572849e128851e8c0a52e46b8c5e043805a02d40ef04c80ee1f086c61d387520a08e6e3ad927a0f740ef00f81fe640803e07f80ee1f482021e481323d588427bc80b230d8faa39b819907fc20203b8c5eb17885e07f420300f8202640820203b886221987d200f8792092819b06696c9092d85a39ba9aa1d88701080c0ee04c91ae08083de1f482e209f88622198c5e01c8f9a02d96ea087dbd6a9c87661da8762118824a6ee9c6e77b420303b88621f48132051821e5ba87d221881463d58862219803e01c8f9aa6a87620808da25a9824b1189e6279c84fa797421f2198f5600f810601c8f9a0ab82033749bf101cc86601c41072198792953856e79a85e249a81064848712aba40ef9119e2e03b827e0f782e25ba86ba39b927a0a89555066d26a485922a06640ef04c9e2e00f82025b29cce1a894ee30dac3a3d5803e05185b216d80ee6fc8fb20d08da22cdad4a28981161b6880a1349a468d58db2b44808eb0bab3d080c1321a89e2e3d5803e080985a49a82be640921648a819a39b83421ae8b860108da2acc8ee6754420373386a253b8c362acac3a3d591ae00f814616c85b603b826e6fc8da208083429948b2ab52ab3e202a26276842033688c0a1bdaaba1aea5f61b68b560b68c660239212acfa2ea90d8da503bcc363e68eae715823208080ee33981162cdaaa289542173d582220109c563e686b9051cc36203a9faa7c86da3e6a25aa28413305186a204c41eb63f824a192975e14c85ea7ba4133015813200f8c5e0ae87c20738ffe07aa52e00041eb3178ffe1f0805600f994e07a81ffab9822200041eb79f846267141bf06f84627d787a259541331a8854604c40eb09f83de0b88ec603a41cf07396a9074c0565de41cf0c0987606fd7a684f95a9))) (q (q (packedGroup 6 0x3299ca03f99baa5d84329f2a8968e1af5e6718bfa29999ae6678df23ca8aae06289debd699a5032c0ca65f80fe45d99b9041c0a665f80fe66e8ffa14d40ff032804265f40ef65f80cb02996e902dc0b601080ca02d810653e40cb02d80ca010803e01a8cd632e8e2eac780ee54193460bd94c103bc0fe223af9203b40cb00f80fe032888e3358cba30c8e2292441079d380ff71980b64d3827e53e40f71a5806903bc06a01e81a671540eb63f80db189806902dd34e029948101ec62aabd806b5b2806a01e80da0c1806a5b280a66488356b4e80b5036d6ca029992291d96ca01e806a03040b3867a2cd01ed6ca029807901ad6ca02c80b6646927e01a80a6648a962a7782827d895c502dd6ca0299922010994902cd6ca02999228e387c29bb86c6193ac3a010a63665c85b616c84d61929df294f994a16f992101ec042648406b01a803601e409fba3a7ce4b18e6e906a26ab7a407b64880a65b2406b0f7992202996c1012c5d27f59fde3c29fc9009c01e3be8316116844eb0287cab818056536a9a9007ef9a0c58f4a01eaf9a012801e029a476009980e2e29db20d8824d009e4760c0a81e0dc401fbe680263be8316b028f4a0078c362ac8b8a6da8c5601a404b3d280260078c362ac8b8a6daaf9a3be8c560c5804ab02806b76c870e9fd8e5256482c2af1878a8fb894e195a252251ac2a094404b91d806a012972101ae4769908371012d3e630d87d6177806a027804a5b296a65ba84627db409f3d2af9a0c5807a01a87d61e4a476be68c5e4f9970e2db84125a083b258a82a65cf8c0239bac2e8f8847501ae476007af9a3be831652a806a9208362027970e20998365a0409f8d4824e5a0406b3be94aa01a407f0c0933101ecce232f9ad901cd47a019c0a64d240574fc80a64c9404b4f98c361f585de1f480260c58b8a3d594ee015859e187843e20680723848e062688bdeb0c8ce6114804a49381269fa40571678f560c58b8a2068bde01cac323d5ac3a53b80268348c363ec8eae4f987d6177862a6e6805601940731da880d019c7d208b8e32aca8db6403405753b8026b0ea0d230d93e61f585de08d8629012d39a029932100bcc36403a606015402700987d20c58115009cab22e28316009a6de6d98ab22e28316732a6dd009c02e1a7802e1a88c363338cca2e2801e00998f252f804a76c900d012d3e62e2802e00980660078c3663c85de3bf83162ac804a3688e1a13580722d48d6e7079cde18e9bfeacc40730078c362e280262b983163bf802e63c80660128e1a1358ab252fa4823e58cce3328b3a357890a27aa226ae88002084866d012cfaebd3804a140406708b822697340274f98c360c5802e3bf8cc62e28ab2009a7d60198fae2f68f563598071019cc36009a7d60b093e60c58cce332802e3bf8cc60078066135aa8e01c8f5605d8db29298d7501cc316b6b87861598001019c02e1a5987d009c02e1a58025015cc363e68e1a237abc5009ccca3318cae0c580263e4987e6b694be403402700b93e630d85de32b801e3dc8056313927e10b9ed238ca29608d8f8e009aaf5015ccca3318cae0c58c360158f8e6b6900d015e7a23ec404b090824696f402f3bf831652884d61f49c7e1f587d200b8552015804a715af21012c05600b87d21f58ab22e283169b78d563bf8b52242804a1548c360198f563e3959aa7cab326169f8a80584e27ee4067015801e00b87d21f58ab22e283163bf8b5224285523338cca3308c36057804e67485c2a7caf21015c01e00b87d21f58ab22e283169b78d563bf8b52242804a3338cca30d8f96015854e057a51a2b94057007802e1f487d62ac8b8a0c5a6de3558efe2d4890a0128f963e6855230d8056009a7ea62740571548cce3328b8a30d8ab20158ae627aa226ae8a9fabc840570da924eab99859012c55232b8c36920abc60b083620daa62e493985a01281de282a83aab9807a7d9900d012ccce3329036715402f00b803e30d804a2f69c71012c01e2ac8b8a0c5a6de3bf8b52242802e3338cca30d804a18b861e056804e0b081b663c404b2ac8b8a0c58d6635593e630d85de1f5806500bcb8a2ac83163bf8d3e4f98c36386802e177ab4a18587d613380561e18f9a0128d56019c12215f404b13785c66e49c5270d813e6e587ee89e883d00bce1a00f801e0c58b8a30d8ab200b8606019abc6012ae79019c02e3868efe3338cca00783162e28c362ac8f9a732a6de2d498f224282c2b09402f386861a00b8057386803e0c58b8a30d8ab2920abc6027804b9b78bda6d98fa900bc01e30d8f9a3e59cca009cb8a2ac831631481723bf8cce332a6de2d48bf663c890a05ba519007cb8a30d82ce8e8a482007802600b85d63e6ab52000402f1a5801d009c01e0b3a4823a88c360c5a62200b802a2e28026834824617540272ac8b8a0c58c3698893fe2c38c5210b8aa9007c2ce30d8316012a4821f4a62200b802a007842e3e3870e403401f30d8316988842e00a802e2c382ce) (packedGroup 6 0x478415076d47a106830e23192b2479a5a669f8c26076409b3179a160304077029805b98e9681012dc3a71785ca701400b00f806a2108272002a93634daafa3ada1721299b5670386ea014804a3fe8f9a01da752090805a17aa02e790809a758405b00f806a9d4a19a2109fea7879ffe750833a09891824638ca24529f961efa86a0164263802a31641ba0062448da1090c00a00f8d36703aafa3ada17276d8272002804a3e6803e34d9c0e01a80769d48ffa1298052abe86ea6d5a9362109daa75a9cee026c33a14887be45190820ac82620994077002804a3e6803e34d9c0eabe8eb685c827201a886a1dfae85012c6a209c8871002c07600fa19a0128d2e129809a9a6802209c82769778c0e01a83de00286c6b64407755d803e0128d2e6d5a19a129809a9a683de1579805012c44e00f8fa699f826e7038cae32c8cb6012886a01d8f56090aade206407700f806a7f68075012c03e01a826e7038cb232b8cb609f9fda70a827209a99da012a04a3c2a09d09fc44e3d5a0fa090aadeaac426f99f827600fa19a01a86a209f8f569359cba09b427f1a8803e866806a09f809a0a1427f1a8803e866806a09f82879a6826d09fc03e1a880ea1298cb2170827609c9372ac98c3605f427700f849e57284a2147aadaabca19a01a83de1a8825909cc03e866873e80a8272ab6aaf209d427300f873e866a02a9a682720f78726937a412219980509cc03e1cfa19a80aa69a01a8272008809209dad920f7800a2179805002dcf2b01800a1739e1a2b19fcd09de69a00f806a3e9886209b427300f873e866a02a9a6806a1298f6a32c8d2e218886601d9fda09bc25a0f7426b6768aca7fb413306c8131099c04256842634f9827e635425bb01800a17a9e428228ac682a42578259f72179a001092db4611c40b702d8db1090c0b60fc423702d8fb5087c0b60e0419302d8191086c0b637a421702d870d084c0b6517420f02d8e15080c0b64e841ff02d964507ac0b659041df02d963d075c0b64fa41d302d9035073c0b64f541bf02d8ee906ec0b63f841af02daa85069c0b69d9419b02d9e8505dc0b660b410b02d810905cc0b66b6416302d8eb1057c0b6b8a414b02d846d051c0b6136413f02dac2504dc0b6895413302daa9904bc0b60c8412b02d8e41048c0b63d4411302da489043c0b690040df02da0d501fc0b6339404f02d804d001c10e1f08112001803604387ce5ab937255783de00f806a0b896f2b5684623a59e0eabe9e45001c11204387ce5a9811200d810e1e483de10d803e0019b5e855a3fa3fe8bfa11284b25de4007044807e00d83de2ab84364dc9556b4c9736bd88ede03796820be812205880065de41232998a962c89751044c53a043c43673340c702d80c5041c22a70440ef288823628440bb7dd80ba801407f137ac2d019c59e01a40471ba80c100bc07a18e9c5500ad3c66a2402703b806600a93f200992e61ea93320c0aa664da402703b806600a807e01980ee4da802e521802a4fc93320bb926a51992128ba805639b802601140579c4a481011c06603b802a523933249a921648a8b6ea3e8792b04402f03b80664fc802a00ba542523402f4cc82ee009946500ac13603b8ce2113804600a8cbe116805604182da1be8ec2990802d041c0ee015802e0418feeb81a822009a745041c02e03b8056113845a04194da03b8ce232f80263b241070f8811100bc0ee0438122041802e03b80560298672b0e932e1e7a2d5044c44e011802a11682ea04486f9048c0ee048410703b8106048d48e0299351041c0ee041810f0309331041c456116880e029882a4cb402f04180ee33884561138cbe116805604a811604b802e1be8f9a0438eca04c812100bc12e048844e115811603b8cda011802a32fa84278da7464be8e32280802e389412f048844e115811604fa8429d18b82309812d04fc0ee015844e116ae061be410703b8106015412f3368cbe3208a023874107041845a113ae061bd410704d844e11581161168c2e04b81061bd8f9a04fa7d64be413f113845a0b9412f03b80561138c2e11686f6b7c812e4be413703b812904cc2328b1412f11384560458f9a9f54123115844eb63a9fa01a4117187a9f201a41133388cbe3b2410701580ef1a88456113803e01aa9faa7c8cbe336810638b8a0a0328ce2aaf80ed043cce232f83e23b241070418456116880e5144107032803e01a8456113845a041810e0449f56176a07658688623e686f5044c10e0328456116880e11387f26de8862820410f0328456113845a7f19f3a1bb9fca2189619041c03e01a8456113a9f2b69845600f806a113a9faa7c8a0a032845a5868f9a03be8224be814a9d140cb03281065ba40cb03b80ca5f880fe66e84260f880fe66e80ca5f8842604395e60b89f9277d410f03297e203f99ba5ba80a604190c265f40cb03b96ea0e780ca57996ea041803e01a80fe66e803610d9b5e66b9f92a8a998e2d9999e227818a4a740cb0e7810600f806a)) (q (packedGroup 6 0x748401b029801a69e40873be878d00ec0a65c340230598c5e011844e008803a34b809e021403b011802203d8e4e02480b607b8166317844e036817a00e80a234ea1e206481ba0438bd22fbaf26422a4d6404403b00880f602d80da05e81ee113811a00880b601180f602484ee09b81ee838a63a0598c5e11381b603981ba40480c21fa80b1008c1ee113803a090802204b80ee08b813104bc03a0118e46393844e04b402300e80463918e4e113802204bcd2e03f82620438161008c03a090804639181ee059844e960802206a81b2046c1922f48bee04b402309081ee838a63a0c080ea0508022940814e0b78d36096976100ec69e01181ee8388e460598c5e113803a03f811a05f901206e97be34d8d3a122814282da502b21417f06a81b20ac83be064416707b833200f411b03a850a074409300e804607b8332113811a021d01206e403b01181ee838844e30e8f4a02180b6030809e06f811a03a9516193817a3a881ae06481a6013821e2fb803a04b40870118f4a30e8e4e11380863ec8d36057951605f828a399816603a9ec607f40870118f4a30e81ee1138c5a0378aba024826602189e6772827eb8740930118f4a30e81ee838844e3168486086827e024850a013412f07b844e0598a12288823204b40ef28682461018bd22fb80ed03fcd2e08d409306a83ba4ea40870248086094406f113804e07480a228540638c69861015c4b6015965a010803e017c43639240573ee8047011804201b404703f805e5c880460c180fe017997e0119a969508061011c0fe017997e5c8805658580460c0a13e603405703f805e65f9722011806203f8ede0158e6e017997e5c883022db980e7e182ee484921669fa2ea48a8f16bb6a71220f405703f805e65f97220688c0a0c0980eab382ee4849a7e8ba8055068c0fe068805f03f9722018805e0c0980e5c8a64e6788c5e01ca38e16c81ce1c740ff02980620ae805e0af80a6018805e0ae80fe075970e5989556a4392ce8f393e64fe41d701882ba03f805e02982ba0b096823178072918871e07597790b0e9020afe4625de42bb029882a20b970e960968103fc05e03f898e01842b714b86daaae82daaaf92baaa880790acc5c67f64237171a229063c5c6063413b171813903cc5c603c4097171809501ac23601a42af171a46d0aac5c68f2418717181850a9c5c60df429f1718add083c20e01a420308080690a6c5c661942971719f510a2c5c699a4287171854909fc5c6ae842771719fbd09cc5c6744426f6f68069052c14a01a426ba918069099c5c6a44413f04f8069098c5c6ab6425f171a2a9090c5c686641ff171a18d076e10e01a41bf11f806906dc48e01a417f17184ad05ec5a201a417711e8069053c5c6129414317185c1047c62e01a411b1208069039c49601a40e31868069033c6aa01a40c36568069027ce1a01a40775d880a669f405f01d806e00f809e10b842212d805e10b84b61088c2e603947a6a69722b3582fa3b799e23d580c203383aa9a787ba69383528e3959e167810201a81be07facba6979d9a08240cf30b842e108980e3b784b6b3599e23d5ae76030c4b60be972203281429f1829a941820a39b8b820b5409f00f806e093809e03940b706d8069027c0a6b8c968101dc06e00f80124008076018c0626a6407701d809e10b84b5027c07609384b643984bd01dcede01daa36a8a824e0278e8602d8bca030972269783926939a6e9528ab623b833629a8b79030c0a61ed974692f973502dd81a60398261eda4bd027c3e208240773b7842201d820a2e08c268b194e29f7824608f809e029a7be6039a4e03282fa9a7834ab9883a9027d722027968101de7c25c8a5225a0406f001803f0478176002834e5db806e68a83a60dc803e01a800a6c98f3605da4f26b8964a1f080b6a589b0e6999aba12a8c2253d9cce1a8807642b90ba71d92b66358f8604e8dee5b8407712a8c320f683d605e8282097807604e817d02dc06e68a8176610964ab359b2901bc372002976e01b9392030406f05d800a0dc9e020d3400b0dcaf6204681da6ca837200f806a61080b601b883268aae7693d87c21b1a636002886a949875101bc37200f806a5db806e6b8818a77080b7610811a01b9ae25db8c1e0dc803e01a818a4dc964a05380b603882820a79b0e3ada4aa9a68a0621980cd02dc06e0dc803e7d498ee0769b2a20c9a2a3d580b61f086c6024808e1d3414f04681da6ca83727b6883205341db91d837101bc06e05dd3720dc414f98d9a2901bc37201b9a2a04694f646c406f0dc806e91d9b2a20caf62610406f0dc811a5db964a04798427b8aa326c390ce01b92d29eb9b29047ef620dc411b0dc858e5db409b8a8806901ddc56a7e8dd29e486ba1d780c9016c076016809a0469842010980d046c30253d81760dc409b01d809a0469372053411b01d9372603409b317805a01d809a6038ffa3fd984e0a59f61026c41a0268ff63fb947a00481da0329836106830e0b2811a) (packedGroup 6 0x2980625a0800a02c81e9018c00a02c806202d8209018c0a601a970e00f800a2a78046832921648a80d6049a59e032879e2ef8e9635caf0e018406b02980de01a9761037c00a02c80b79e680d501ac8260ec803e02c80468328b5a2ff920e4af914e02d80123d2a7f63918e4e058a0da032400b00f8046013800a2da806a029968203580de082801e004812ebd2a5e6483970e45380b5037c046002806a0299682035831600f804e2daa0ca4839216489a17e48a917a02e970e209a3328368b1e03287ca0378042b0b9009037e9fe01140bb00f804600280a65a0a0ca485922a035831696780ca1e78bbe6a9ac2d02dc8260ec91323cd867262a880237b85d216180b603a406b03b808e011800a01980b23be8e4639380d6afd8da2037802695987ca1b386cab73864e134864201a81d202e402700f804603280260bb801e08240ef0348045039de6e008409f5d180a60274007001824d006c00600640330018031037c00610240db001acad004c00600440d7001871d034c00650040c70019475030c00651f40a30018439027c00669740770019a6d01cc0061fa4067001980d016e3da0538fee34981b9012ce522a588aa2978bea149403b0088422641402700197c9005c1223d880662068beeaac826a7d980f600580b62a8826e0388a1608392ba9aba1e1005c0663d8826a047881a09e80c604f8015008ee32002c00a001a0cd002e81e0028029005c1be03b400ba07803e013a63200280060f980760168bfe01590965268042b3f80c9002e632a0783e6013800a01680560058f4a935804a029909671d8c0245c97461eb809d005c00698c83e601680561ed80220058da21faa045005c00630d8f4a00ea63200887eea07940201c8fb23159ebe0c284c23938026028ae3a82486e60058aa901cc00601c80d9008c006029a632a078f4a00e87ee315804eb0b807200283265008e369519ebe0c2a8ce1309752028a56e1b9974600580da99f4017001807230d8ab23e680c209f802200540b3001807100ec00683d803a678409300199e100ee0f600e408f0019721013c446013407b0018efa00c824d013c006693404bb3f804300183a900ac00603f4027001802a02997365d48a7200f40070018041005c04691d802601e80ee05481163d2810606c81360138e023838112282804a315a262280808ebb0880e03183c21b781460378d5e353ab4202c87ea0428016024408f0458f4a767a75e3e68eee05c404f01e80ee04581520128c563d2a26200983b698980ca3e6a63a06c81321fa804eb87407b3be8f4a054869eb07815698e8efa3d2ac1e054869e055adce9fd8e4eba28c5600980d201e80d60378aba03e808d034cefa3d2ac1e054869e05583160218c56009822e00783a20e1a5d20348da202481d20398291055c0261fa8d7e1e287b20ca831e074415302780b601e414f30b814d050c0a65d4413b2fa8bce2a8827214041233d88c2e3fba3ae0538d26066410705681562f5804a89840d30818226034410329b8afea6e40ff00f83025c840c33318cb604880c1035e23a01e405f1a7ae761f1a572b0486ce052ae7e04e848a0634007017800502fcb82309806609a86de0ad404f05481e201340bb0509dcd02cc1ae13140af2a8a2c5028c32602140930938da5023c28e0ea408304d808501fc136711405304d878d00cec3a7d9a88239180326ac807e203864e01487429bb4053468ac3a00c8db63a9a51e31ea8827d98e466ac807e203863ab578652193a4de2ae9ec62058e6e026818605a8f6256780b210b82229b180921d38792014ad22a168102074405302c82561ba8f623158a120a680520238082028972219d820a5d197525a09f7a6d29de682288a20728249028c196015a6120bc9931020c6ea7ff9f4e7e7892213a8081023c3460298311020df4e7e78d1202b824900ce882026803234d8d26346808202c811602e82221939d1615e83a900ccad6a208032020c63a8e3403300c842e4688c7a31cac3a077a8820268f6256780be84080820238d3a03f8a122fba8e1023c75e0288759020c2de0238082126971a03b40bfb0e8f62567ae7ea3886c60f192de013849a1d6808e02c4033a20ad5e026ac3a947821a057810600c8b36059ad5e026ac3a3d8959e2e583660de83762aa875e12681fa03582960944033b0ea882947815e3d8959e31580be1268d2e07e80d683ea67e00c81922f1a4de72e843a8e5872669240bf026ad5ea20a51eb0e821a0578106468a38e16c80be99fa8e102fcf9e0aa8d2a05e80be95d978e20287524cd875905ec23209782ae1d6897e202822a729978d041c63a08e824608baab283e82aa34b8d2a25f8105059e94610e414f3fbace104bc12e40441437f585ce80141331ba86f689786b904bc12e010c04200f40d32cb8b36034412f3fd8005047c1e6142403700dae6d046d372b9b40efa7e80e101fc45a399807d039cabe0a140db3d2821502cdc5604740a31b187e9024dd6275085e6))))) (q (q (packedGroup 5 0x27809246f82020094017003803e002809e0238046000926a484a2ea00a80660e78016b578e5207d8b462988bee54b81d9005c04e003803e0238046000926a48391b63d2800a02780629919c21004c32e035400f01180b201680030118002019803a04b804600087e20194003004804600380560068016000808e060842e00f8b6ebb8920e3bea59e959914e3f7970e1ad8f260eca3f1000c00e0158016004800a02780a60e7802e0248f36010820a00d803e0009ef29a083ea08f89ce82640433cd8e862d8811a110803d00bc01a0038056004800a0278042082802e046803d00bc01200ba0c9010c00a027803600faf4a00bd2125c18099006c0163c88045005c00e015811a04b400f002809e0118c560cb82fa00380d60148f6200580ca0db820a3098b8202fa7f6025ae7e0a9802d005c00e004805206080463be8031003c012023800e7a580c9003c00e01e8045003c08e004800a0278092005800e0068209005cf360e7832e31283e6306803e028ac722dc98ba6f4920e48491f68ba8af9003c0120248f36023839e03080c6002809e30680462df9e96032a4f292b80f685f805e9e1804207087ba012af520188c4207281c615a9c59002c00e011800a30a80e601994be0158016082a642006c0123a18052bd1808d005c00e011800a30a80e601994be01580ae2e08fee004801a4c6805202380926998015014c0a67bf401b00480ca0d79efe02340170028aa202c804684084aa005812a9fd8ed2240810d005c00a02b8b8230a804652f80560138ae20108efab9c87c68408fee02c80163d7810e3d986ca074813a05240173beae7202b8fee2e08ab230a8aa2315a7f680fa1520c7813607489a62fd8a1e05b80f20338176038400f0028c2a0118c5602c8f62006820a2ac8b82084a5ea005931a3be86c600381368fb8051019c19e01940170028046006820a02b8fee2a88e323d88c2a2e094be01580b203287aabb082d600582760a7802e08b822206c80aa0f380728ad852e7899be5006c04600294be01580b22b0801a03282e20a881220328e962b08ec6791401b00680463d8800a30a8aa202caec2a3886c68e3959e2fb83c61938086020a6ee0ca81b21f1806e2858042368808a18e924d018c14201d401b00294be015804602c8b8e78a801215680ca003cefabb0a8e21b1a38e0f188ba01f400b018808e00a8066002803e26c80b201a8b96049a79a0068b5a90b94b600380c901ac02a01980a20014063) (packedGroup 3 0x46d800631580220c9a63a01587b660e80622648a6ea0a8a3a23a8b1a070a23e103820a2f489d65e48ac60404017003803e0058066011800a02780d294d8e3607081f214f8061005c00e00f80020118b6e001800a0278c023d280d631992169fd801e967922a38d820a03280ba3a5879e0408f121f98061004e82a3948061001c046000800e00f808e00a8066004805600680160498b9649a921246a8b6e001800a0278c0269d806203680264f98032026820a2d38ed6062958a84682822b1a49a0e34027009808d006c00e00f808e011800249a92128ba802a0198012015800a)) (packedGroup 2 0x180a6005970e003803e00080462db800a0278c023d28c66483a17e46da7f638d801a019a3322c68011006c0460008f4a9fd8e363be800e002809e00f8c022db8c66485a41a484a13646a920e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s10443 : Store4 := (N (N (N (N (L 3589 32827957 14045636759616 3589) (L 8140307 211265 8140307 8140307) (L 8036632260609156 20416313368 8036632260609156 8036632260609156) (L 56988313 29726 56988313 56988313)) (N (L 44380809 33356411 8881883415887956 44380809) (L 84643 212315 84643 84643) (L 7754883078391948 12389939963928 7754883078391948 7754883078391948) (L 24422989 17339889251368 24422989 24422989)) (N (L 12116140038280 26267916754014 34420637800 12116140038280) (L 46488233 199555 46488233 46488233) (L 6128983214411523140 17337742325784 6128983214411523140 6128983214411523140) (L 115423 24204306476 115423 115423)) (N (L 77335 213273 77335 77335) (L 48583321 15415736567336 48583321 48583321) (L 114375 27400372252 114375 114375) (L 64342725 8881879120920628 64342725 64342725))) (N (N (L 5509637 17350255036596 27681922112 5509637) (L 9998687764228108 220481 9998687764228108 9998687764228108) (L 14112034313 20434139160 14112034313 14112034313) (L 42523 55617566 42523 42523)) (N (L 3938827 33355323 58784864 3938827) (L 20208905110534 215393 20208905110534 20208905110534) (L 6020121941324106766 20434154520 6020121941324106766 6020121941324106766) (L 24418845 7261747114709032 24418845 24418845)) (N (L 6040083 67500256 6040083 6040083) (L 92725 213919 92725 92725) (L 7755433910044820 17339889242140 7755433910044820 7755433910044820) (L 7931769028452512 26888671276 7931769028452512 7931769028452512)) (N (L 78487 215325 78487 78487) (L 21594305750042 15417347180084 21594305750042 21594305750042) (L 45653 26876612636 45653 45653) (L 27562537 14595394670650 27562537 27562537))) (N (N (L 51726981 126707 64576 51726981) (L 19528687036428 216393 19528687036428 19528687036428) (L 5912387943877871624 7048439709847576 5912387943877871624 5912387943877871624) (L 128733 23129511976 128733 128733)) (N (L 53287563 26130210416748 42012680 53287563) (L 8175442375036040 207203 8175442375036040 8175442375036040) (L 59089615 26883428376 59089615 59089615) (L 66437853 27424495656 66437853 66437853)) (N (L 7121152517 206083 7121152517 7121152517) (L 16929734085782 213375 16929734085782 16929734085782) (L 42519 47212572 42519 42519) (L 118501 15417347175476 118501 118501)) (N (L 6484940155332744 218399 6484940155332744 6484940155332744) (L 42966741040 28476208163 42966741040 42966741040) (L 25473561 28487231516 25473561 25473561) (L 121453 55617594 121453 121453))) (N (N (L 9291426234108932 25854391398456 52493384 9291426234108932) (L 59064985 214357 59064985 59064985) (L 20748875 23125317656 20748875 20748875) (L 25475669 12392087447592 25475669 25475669)) (N (L 9434640309031940 9024618900871388 34408054840 9434640309031940) (L 14642600461 213369 14642600461 14642600461) (L 43603 28494047256 43603 43603) (L 49759 30108860456 49759 49759)) (N (L 4974933053048890372 203023 4974933053048890372 4974933053048890372) (L 17068585 221567 17068585 17068585) (L 6165082517612825622 28476208156 6165082517612825622 6165082517612825622) (L 30724709 7895067427639348 30724709 30724709)) (N (L 7612490269928584 207147 7612490269928584 7612490269928584) (L 100933 17347405463619 100933 100933) (L 56994505 33855961116 56994505 56994505) (L 65923827 30097850426 65923827 65923827)))) (N (N (N (L 4650039322884967428 30722613 52465728 4650039322884967428) (L 8140299 213313 8140299 8140299) (L 20746823 14039194286104 20746823 20746823) (L 63069 32798 63069 63069)) (N (L 52769417 32831035 33878505556 52769417) (L 24338846373 207763 24338846373 24338846373) (L 8317833031813260 13764315345944 8317833031813260 8317833031813260) (L 32815701 44073000 32815701 32815701)) (N (L 14315163293832 131836 34423783540 14315163293832) (L 90797 201607 90797 90797) (L 6128138514200037396 15388 6128138514200037396 6128138514200037396) (L 115297 15416273433644 115297 115297)) (N (L 8139287 214297 8139287 8139287) (L 24877814425 23118513708 24877814425 24877814425) (L 126615 32796 126615 126615) (L 60132005 33870116916 60132005 60132005))) (N (N (L 5511685 17350255028404 55617600 5511685) (L 19528687039508 222127 19528687039508 19528687039508) (L 5912387943877872708 12389920554008 5912387943877872708 5912387943877872708) (L 63003 58769438 63003 63003)) (N (L 19668491 32298555 17347406002272 19668491) (L 86695 218465 86695 86695) (L 107089 39878680 107089 107089) (L 32815645 7472853348814888 32815645 32815645)) (N (L 76309 197891 76309 76309) (L 24340417173 215421 24340417173 24340417173) (L 8600134121530516 45111324 8600134121530516 8600134121530516) (L 9022690991124640 7895890987624492 9022690991124640 9022690991124640)) (N (L 78361 210207 78361 78361) (L 21594305745946 15419382480948 21594305745946 21594305745946) (L 23374361 53516316 23374361 23374361) (L 31333126312 15420031537210 31333126312 31333126312))) (N (N (L 3936775 126695 27432884296 3936775) (L 19666394952726 210255 19666394952726 19666394952726) (L 7614145052117128 22588444696 7614145052117128 7614145052117128) (L 128715 7049266491058216 128715 128715)) (N (L 72205 26130210416732 43597862 72205) (L 87595 218023 87595 87595) (L 54893257 13764329508888 54893257 54893257) (L 58043085 7895890450753576 58043085 58043085)) (N (L 11416119813 198921 11416119813 11416119813) (L 94777 215423 94777 94777) (L 60999 24192247836 60999 60999) (L 124645 47215668 124645 124645)) (N (L 7610840062175368 220447 7610840062175368 7610840062175368) (L 36419 15421642156067 36419 36419) (L 45641 58769436 45641 45641) (L 34019333805 28487231546 34019333805 34019333805))) (N (N (L 9293627408781830 25854388252728 30118297676 9293627408781830) (L 58802840 217429 58802840 58802840) (L 53843595 12389922138136 53843595 53843595) (L 25475661 13766462829608 25475661 25475661)) (N (L 14041895736452 17626208790748 60899432 14041895736452) (L 23264578189 214393 23264578189 23264578189) (L 109267 30104666136 109267 109267) (L 48719 8881877510307880 48719 48719)) (N (L 28628560531 198933 28628560531 28628560531) (L 17068569 17337741755928 17068569 17068569) (L 111303 30089966620 111303 111303) (L 64344805 13768087605300 64344805 64344805)) (N (L 7612490269927560 210235 7612490269927560 7612490269927560) (L 11428729413 33855961123 11428729413 11428729413) (L 56994457 23100676126 56994457 56994457) (L 125557 66123834 125557 125557)))) (N (N (N (L 6836920372497540 30714421 53516352 6836920372497540) (L 15482395 215361 15482395 15482395) (L 52792967 14588952197144 52792967 52792967) (L 47643 53516318 47643 47643)) (N (L 52777609 33355379 55639124 52777609) (L 8033879178167428 211297 8033879178167428 8033879178167428) (L 8318658068973708 39875608 8318658068973708 8318658068973708) (L 24422941 22581641256 24422941 24422941)) (N (L 14317315497096 67500256 67209284 14317315497096) (L 90793 211325 90793 90793) (L 6128983214411523092 13766462820380 6128983214411523092 6128983214411523092) (L 12391577405141072 45118508 12391577405141072 12391577405141072)) (N (L 8138259 211229 8138259 8138259) (L 21585847669786 15417347172387 21585847669786 21585847669786) (L 25473621 14595394670620 25473621 25473621) (L 29151847 47250484 29151847 29151847))) (N (N (L 43326085 17350251358388 58769472 43326085) (L 19528687039500 213321 19528687039500 19528687039500) (L 5912387942937561096 39861272 5912387942937561096 5912387942937561096) (L 6237280849675981850 66123806 6237280849675981850 6237280849675981850)) (N (L 40704651 66451187 66124924 40704651) (L 14105727497 220075 14105727497 14105727497) (L 13040393801 7191376222523416 13040393801 13040393801) (L 59095765 7895065817026600 59095765 59095765)) (N (L 7121154581 199939 7121154581 7121154581) (L 12668723873940 210303 12668723873940 12668723873940) (L 61017 14042952394780 61017 61017) (L 9022690990071968 45153324 9022690990071968 9022690990071968)) (N (L 9857679021583380 213279 9857679021583380 9857679021583380) (L 83919416 24192247843 83919416 83919416) (L 25473609 27413485596 25473609 25473609) (L 31332602024 52465722 31332602024 31332602024))) (N (N (L 10228231 30724665 30117249096 10228231) (L 19666394952718 216399 19666394952718 19666394952718) (L 8177095005538440 8878027072098328 8177095005538440 8177095005538440) (L 8811378329097370 7893691427481640 8811378329097370 8811378329097370)) (N (L 10342373899 26130210412636 34403336230 10342373899) (L 10492233063875594 203659 10492233063875594 10492233063875594) (L 59089613 27420301336 59089613 59089613) (L 66435797 28498241576 66435797 66435797)) (N (L 11422415381 200969 11422415381 11422415381) (L 17068597 217471 17068597 17068597) (L 36375 26862449692 36375 36375) (L 124579 47218740 124579 124579)) (N (L 7612490269928596 197927 7612490269928596 7612490269928596) (L 101059 15421642156099 101059 101059) (L 45593 66123804 45593 45593) (L 34019330733 58769466 34019330733 34019330733))) (N (N (L 9293627408781828 25854119817272 8881882342146124 9293627408781828) (L 20003 214359 20003 20003) (L 14649955853 7049264343574552 14649955853 14649955853) (L 32817757 15415736562728 32817757 32817757)) (N (L 73231 26267917806686 64045172 73231) (L 16378902432910 215971 16378902432910 16378902432910) (L 109141 33862776856 109141 109141) (L 65119 44104744 65119 65119)) (N (L 28628560517 202005 28628560517 28628560517) (L 48589481 17337741772312 48589481 48589481) (L 126681 29724 126681 126681) (L 61196965 28501387316 61196965 61196965)) (N (L 8141339 212283 8141339 8141339) (L 28642218693 33855961155 28642218693 28642218693) (L 59093705 45111326 59093705 59093705) (L 30729781 64570 30729781 30729781)))) (N (N (N (L 3412485 34021419701 54041664 3412485) (L 19520230533132 219457 19520230533132 19520230533132) (L 102985 39860248 102985 102985) (L 63059 54041630 63059 63059)) (N (L 27022144137 33355371 17345795389524 27022144137) (L 8034429470852228 213345 8034429470852228 8034429470852228) (L 6020685853485732934 17337741767704 6020685853485732934 6020685853485732934) (L 32815693 7191378370007080 32815693 32815693)) (N (L 14317315496072 131808 14317315496072 14317315496072) (L 91699 212349 91699 91699) (L 8600134121530564 44060700 8600134121530564 8600134121530564) (L 24202299619416 45121580 24202299619416 24202299619416)) (N (L 8138247 212253 8138247 8138247) (L 21594305750058 15417364758580 21594305750058 21594305750058) (L 23374409 52465692 23374409 23374409) (L 119401 32826 119401 119401))) (N (N (L 43330181 65143 66123840 43330181) (L 9998687764228108 214345 9998687764228108 9998687764228108) (L 5912387943877872648 11565288411160 5912387943877872648 5912387943877872648) (L 113355 64542 113355 113355)) (N (L 44898955 66451179 67190867 44898955) (L 6486041818646664 221537 6486041818646664 6486041818646664) (L 13040392777 7261744967225368 13040392777 13040392777) (L 59095757 13766476992552 59095757 59095757)) (N (L 11416121877 201987 11416121877 11416121877) (L 16792295924900 211867 16792295924900 16792295924900) (L 45591 14592710305820 45591 45591) (L 6381115388755739682 13768073442356 6381115388755739682 6381115388755739682)) (N (L 9857679021583368 215327 9857679021583368 9857679021583368) (L 83919408 24192255540 83919408 83919408) (L 49753 55617564 49753 49753) (L 28087851 26876612666 28087851 28087851))) (N (N (L 70153 25854391406680 15420039413832 70153) (L 19666394950670 212309 19666394950670 19666394950670) (L 8177645701662856 11565306236952 8177645701662856 8177645701662856) (L 113245 24203257896 113245 113245)) (N (L 10346576397 26130208839772 48316472 10346576397) (L 6588487181 211321 6588487181 6588487181) (L 59089609 27688737816 59089609 59089609) (L 66435789 8881052876580904 66435789 66435789)) (N (L 4974933052512019460 203021 4974933052512019460 4974933052512019460) (L 14969385 219519 14969385 14969385) (L 60951 27400369180 60951 60951) (L 8530729332999330 7472854959427636 8530729332999330 8530729332999330)) (N (L 7612489329617032 207143 7612489329617032 7612489329617032) (L 102083 17347405463587 102083 102083) (L 59093717 64540 59093717 59093717) (L 122479 17347405463610 122479 122479))) (N (N (L 40178309 128635 30120394836 40178309) (L 22051 210267 22051 22051) (L 8318658068976836 24199063576 8318658068976836 8318658068976836) (L 25475613 44069928 25475613 25475613)) (N (L 18564731638790 26267917802590 131232 18564731638790) (L 90673 217465 90673 90673) (L 15725791765 39910424 15725791765 15725791765) (L 48671 17339889809448 48671 48671)) (N (L 28635902613 211225 28635902613 28635902613) (L 48589465 15415736553507 48589465 48589465) (L 111255 33059868 111255 111255) (L 64346853 30112006196 64346853 64346853)) (N (L 15481371 219451 15481371 15481371) (L 8036082504795268 12389920552984 8036082504795268 8036082504795268) (L 59093657 47212574 59093657 59093657) (L 32827989 33855961146 32827989 32827989)))))
set_option maxRecDepth 524288 in
private def p10443 : Prog := (q (q (q (packedGroup 6 0x14642cb0b28561017c0fa230401b017801913fc35623140ab02a8925125c1d213f84fa13885a2118446f0ae81a1118c10a0e5c47a0d7c2ae04941cf051819d072c1ce0c581c90d6c4620c1846d092c3060c5835d00cc15606840270098031079c33214f4177092813904bc1be03c41230bf8395047c2fe04c814d00fc2f600f80ba03940770cf88e60e3401b05d801a01d410f03f84d501bc35201b811d041c35a0bb8395040c10e0c2812102cc3f609a4013004872204b831203e810604080260ac80b207984950bcc2f214842e30b8838d08ac26608a439b0b485550bec2621c3426f0be826e0e6494b13d84350fac0c60fa8721251c3060e3494303f8356046491f0cf891d244c33e2448539065c1960574373026837124dc0fe046492f0278371249c34a018891315384ce24748df1078431235c0fa04948ab0a088aa10b48a70ac85a5224c91e224838d226c8fe0e343f30fc8411223c4f610c404f01381c2250459f081824d0a1c3320b2825e07d8285164c04203845870fd892d160c2ae10c4557155840a249457b0c5847915dc45215ac41e11e455b1078559158c3320ff806222682810a3c8de0e342870a18896153828d146c34207d851a0a1441b10783c3110847907fc3c207f441722a82810e9c41a0e984150e7c4a20e744b70d588e9125c49612d424f08c824d135c34a13543730dc8911150c37e22944e70dc84e514fc10a24d453b0dc88d5054c2f6223412b0df812904ec13a054416b04f8169094c376094428b09c82890a0c2720a0447b0de847904bc37e04b447f0de847d093c376093400715a8005126c58612642b315e82b113dc57a15d448316484810c6c59e0c6449f16784f5125c582125439f158839d0c6c53e0c6448315083190acc53a0ac400712780050e2c41e0e0c45204280f5049c37e049428f0dc838909ac2f20d9828d080c37a120414f0e08269050c14205341eb07a82010e5c3820e543930e083910a4c2760a441ff07a81fd0e6c3820e6494303488a124fc356247493b0d588f9247c0fa045451b14682150e3c3720e3478b06f80be24747230df80c6049425b096821d117c78e1c881b211740eb02580e9117c78e1e289161e6445b0f484350ebc45e11683ad147c57a14749170de845224548bf10d856e166c59e0de859a11e429b0cf845203f88be0a7829a03d49370b7845222f415b0bd81590a1c2720a145471338505087c20608744d30d284d1135c0aa13440df10781b20df80c60ba80de13544a30018546128435f0df835d056c40e056493303180d90a5c2760da829524bc272025828923cc0d203941130198111149c59e14948e30c58306045455709c82d202a840a0d282890a3c2760a3452309d85210c7c37223588e20f942d709d836a103831d078c2d623c415b09d836a15540df167850215b84be078843605680dd24ac0c622dc37e22d48b303181da22c852d03dc37a03d492722a8431234c37a234455b0dc833a1108559135c4d616681260c58479119c40211940f703d8125248c22e21d491f03482f603a491b09c83fe0a248ef0d582ea0ff88ed245c41e23444c303180fa06d82ea0d2809e13048af22b81dd232c49221f489f011889d22ac89615c456710788a913ec59213e451709c8332018840a23242970bd8295144c516144452b1598529231c09e0ff88c523cc09e03648d70b7833e0e3455b11e88de0e3455702f8295139c502143859e15684d615588f2049420b09d82090d7c8d6031855e0498516139426b0d7826a0e449130cf82e223580da15484c715e84c522dc8b604948af22b8599243c2760d98295242c2760a5428f07e828d241c0660464903046806602048ff156855523ec0fe04544c3036811613384c1229c0fa03188a604943eb0fa80d923dc4d6167850207748f30a7838d23bc09e134c27213448eb111846522fc37a0e3854a16784d616688bd230c35623048c70b5827223148e707688e3155855a14348df15288db1678599235c2e20e348d311e859a16788cf14081d9163c59216348cb226828914bc37e0428125146c52e164851914cc57a14c48ab0de844222a847a163859216848c70a280da14b859213048c30de844222a858e16484da16888bf04982ae11e44d30a2853215e84d204548bb03480e9138c55a13844cf16484cd22dc1da22cc4d622bc59e14048ab1108465229c116135859e13243db0e083d9148c36607e829113ac1b60ba80dd082c35a0a5400b0828009125c49600144bb0558161126c49a00144af12e856a12b431f0bc8295092c58213a4247092831e091414b05080220f181490f6c35a0bb83910f5c59e13543a315985210adc3820be826e0e4422f0f683a20f5422b08b82b608a48a30c080ed227c30203c489b1538897164852d224c4ce164854d223c1c602f80ed0fac4d616784bd0afc37e042845204a80f711e84e215685ad038c0f60af80e10f9c1aa076432b0f983ea0eb40630dc82ca0cc838d016c05a0188329) (packedGroup 6 0x6c01a19d81b622c87e9000c1562188002219401b02e80b600680de022853a17f847a18440df18d831e180408b152855e236851215d83e6190401b00280ea152854e15783d623684ce14480de0ab81da06981b2006810a15d812a184862e01e80f1006c8da194861e1588202012818a055807a0fb8082022815e05e826600640f3012818a0cf890103ac2de14e80620e3860a0cd840e09a8605037c8da0f5852e194856a0c5812502ec0ba02d40bf123887d02ec1b622c80ba06d80c61e983721ae40bb06d88b209281b603182de00280ba15484c624c80960b586be24b87e502ec2e214e80621ab86b2103826902dc66206d88b21f6401306c81b6188400b004881e03a833a047801220680ea0ce811e12482ee03e800a0b483fe0d1827a00480620b2888615381f20e984ce225858e241891a025851a0d683e20918266111405b0258519002c0120ce881603a800a04784920bd80121488445002c2660bc80ba02f826a08a800a0ed83a9002c2f60d982760bc81fa011823e02d82260b0800a016823603740eb004880a03a833a0bf834e00480d2148826e08382e60a983fe07d874622a82820f481a614d80f20e8802e086426f03a8012121826e20142a71228012205421b0b984a60a982190cec4060ce448b03680e90cec01219540eb124885e0bb8012206880a0b7833a03a87cd11bc0962474407004881e0bb80fa004840623b8815101c0da101801220644470908805101c38623240eb15384ce03e837e11180ea25042ef00486c5090c22e22083d21d141e316984f610b40df09981fa090401300480de12b88c904ec8ae15d40df10180120bb81ba11b40af2518569004c0ae00482ee23280de06c81b618a82fe1e2843a1db8692025834a03e811613288da15d8741037c0de12282ed037c0ae24588ca02b801219380c60ba8422037868e0fd84be24c80961a481e207b876d02bc0ae004813a06c81b61df868212bc2fe148413b04e80ae00482ee12b82fe1e2843a21386f2025834a23e854607644af22c8681122c1be11bc48621c413b00487f502bc01221580120bb80ae1e281be12285fa17d884e21c833201881b2152854e1df83d613387fe042852e04a80ca033815621a813a13b86f223e811a0298052128440700481b619e40af004868224987fd01cc0ae12b80710c6c10a125417705d81d9048c4f60fd8405004c012232410706d864903ac54a153858e0c6401311b80120bf848604181220cb846603a81a621e40eb10685ae13885a213380ea1b7446f11b80120bb84ba0ff83460bf843a02588ce14c859623a86b912ec46e00482ee1e286e111bc0fa00482fe0bb84ba0b483fe11b44bb00482fe0bb878a10e809624f84ce14182fe148876a06c81d911bc4d2025843b06f88b910cc43a21d40130bb819210c846e036801111bc43210685a2163846e0d183fe01788ea180446f0368671119c3fe1594433121810619f80c61bb81b613f88490fcc1ba21b430b23d8125092c2de10780c61a3824a152830a03d422b07e804608a43bf20983d21d8432706d83e903ac0fa049811603080e90c8c72618e82f6148430b0c2838d08fc3260c8826a07e83f20ef823d0cec33a0e3440310081aa076850a13d8406119830a22d44070a7858105dc17622d431b0d3831a08e84690fec2ae25242ef1ee80da232420b19b859e1984177142829e08240a303e82ee06a83e622d850614282ae13384f610c8176045406b0d480fa06a841e12e846e0f988d20fe840603280ce1408506142844e23684ce13d8202045811a10d83ca028806a0e744d70b4840a13547bb1f188461ee487b1078442234484721183a61008879211c8461f1c7c60ff83a621e47c7254840a1f149531f182d21ba84d703e84d5253c7aa06b874522ac8061058745223c0d207080ed12ec41e23081da0a7888e142442b07084b90d0c1c216442170b9834207d828210a8215178c1aa04285e20a788b5178c10a06a83e622d820a14244a70b488a911ec1aa245438310785760e085a60a7888d082c4f616041ef0bb8209002c1ee00242b308482b111bc41e230401306d88b200484220ff85e1108c1b60ba841e108441305581ba057402b060802905dc0960fd8209036c486041403708c803500ac15611b401306d80c60ba837e107844211e868e16985ae15b84be138843213a80da0ff8011000c00200a817612943ab0ea8411249c1b622c48bf00d85a115ec41e11488bd108c43215b83d6236857a1c8432b10984220ca48cf0b48919231c41e23144170f4834207d8415088c3d208842e30cd82e118ec1aa06d8639231c0c60e0446707688b6141831616384651c3c70e1a3c3d6236868d230c8b60c588d11c3c1b6233468f15a83161c845630f588da04a831615a45570ba81b610d446f06e8146057443b1b383d21a344170b4841500ec0d211b80f100dc2720d08481000c036000803904bc0d204b44171058439148c0d201081c203c451b07185910b3c2ce)) (q (packedGroup 6 0x39404b1a5841e03981921e3845e023815606e818a01286f605883ce1a3856e15541931e380e61e081870268165053c3de05340e7039863105ec4520c640e7039845d059c41e06a803902bc6fa1a5879203e80ad053c08605a414b04c800104bc5a21368452118409f0d2809e15040c703180fa03d411303e811a13283d623688d60ab83c1042c1b211640ef01080ed041c34611940eb02581ed039c2fe04c8521038c41e078857502dc2de15640ab04b81dd028c2de0a38575023c1b6245408712884f100cc44203e830a07782ae00c407b132858a24e84b601bc09602d405b042812900fc10a23683d6114839500cc59a140402f0f588da11f82020c5835d004c14a0f1804e07a400b03481c200c400303a8002023800a0478819002c002202802e00480ea000800a00f83620bf83921488256098805a06488161d1894e039405b20587aa1d1880e10e83d208180960b3403f01e80a900bc00200280a20d88105004c002202800a0da80ea0bd80d200f814e08381960258522000807a056881a0f682560988012021856e15c857e14984ce0e8802e0b9874625383d215e87cd00bc0fa01b878e0d482e61d288120f4820608c821e00b81860448059021c00a00080ea02182f6148814e0b9816610780e21d141670008821053c00a000836a02881070ad8805021c15a1ea407b01e838602140e30f481ae10d407b03a838602882f614883860008079028c0a202ac00220640a300080ea028804620140a300080a2200800203a83020b788f202586c20cf8891028c0a2021c08600087aa1b180aa20540a303a82f623c80960cd82de00088921b14087000881a004833e02182e60e38552147800a03a815a00080a200b8042202825e0b988161d181f608840a303a81be0cf82e60e3854e133846e0384087028808603a408f000808e00440eb00086560008019028c002201408f208808b0a687cd01ec20e1238241018c3f6237401b20888c61f340131b180030068012000806214883420bf82f60258912022403b23480a2076401b004800206281c600e40030188012000820e00280ea00681b6069867e0d880fa192841e15d84520e282be16885aa16c8496030807a13e852a144818e07581de059817e055817a06883ee0ae814e0e4866a0958262082401b00280ea01880020b98106023863e19f84d610788d20068671023c0fa0b9808e0fa809a1f24107041867e2458649041c0fa0b9808e0fa809602780ba21240eb03a81b619d806203a810606d829a19f40eb01880b219d80fa24a40b32398539018c01202c806212b86e5018c01202c80ea069859202581aa0e180020b9800a1a8815a1b780620a18332152854e1b588da225836e0a283f612386ee15a843e11d40eb02c801200082e603a85220d082f602585161b740eb0e1801202c86a2071848e21c40b302c80ea000860e1bb808f03182e60df841e1a380ae15b84be0c48316023843503ac1aa06d85fd02cc0120fc81b6183408f13a856a08488a5004c00202380b2002801207c80ea06a820e1cb873e1de877205685760e2836204782fe0e4876a16885a60aa83be0958896147821507cc73e2458779004c08e004873e0a68779079c09623e41970a481fe24240f303c81d904bc89a14340f322d83fa14240eb0838921039c40a10540b302c808e18940b3000808e00480fa1de80af06d80c60b9837e107868e03d856e12f87220c3843613a82b2137406701981d9023c002083822e0f48875004c002083822e10c400300480020bf8522004800a000811e0d882b60bf8392098837e1b380fa02381aa06c87261cd875e1d4874e056845215d823222f8755023c83224587d9022c83e13587bd019c2de01940870c0804604b408301886dd019c50214388da23f80ad016c082023807a0958251000c012000808a02c810a0c0804603480e601680961b981da14085060f584ce04a88fa040807a0d48066021826620d40b30c080461ad80d204b80e601687a21fc80960f9841e23480a314184ce238408b004800202282de0c08046034812e22781a601d80a20cc833602c85e224583f61b8826a1b640b31a9869e1a680b20e040a3042853e13983e61a9408b0c0804603480e602589121ae405b06980d22274003000805a06a81b21ec879e0c887b607987ad016c82a0b780761b34003004800a056808a06981b2000818a1a287361d6829a1d7400303a805a1d680420358001016c0a20a6875e016891103ac73600ec04214681560658039022c00a004815a02280ea245882d03ac2de01d80a31b481e61b2408b05687d61f486aa0cc80fa13981d9006c3060284013022801a00283620ad86460428666107891611485760e282be069801212585a216a80c20aa807a062815606384fa14a81a207582ba059814e0e4817a196825609883ee093865d037c0fa22d40bb10381ed022c1b60ba80c6006800a0d882b602280fa22c83ea1f7809602784221f480b70fd81ed022c6aa0e286d1) (packedGroup 5 0x758016053403b009804a018807a107802224581da230803a14280c20a7809613d81be0118071024c032008877606c89161fb407b018804a009802201e802f01a80fa107802223481da230803a05d8306113844a14085060a780ca03380960fd802e15884ce03c83ca04683b200580520a5809213585d2172839d024c5e617a839d01ac03203e802217b85f21f084d6037816605d88420a780960fd82f601a890e20e407b06a81b21ca40731f5810a1ce40630088715017c0a21cf404b0088851009c02204d80e9008c022009814a00d834a01884c2017804a01b8649017c022009814a00d8062130834a0b4805e192863e04b817a245889606381a606c8192051862501bc0fa114812e04e84ce13e80ed009c71e01b836200880720bf80361c080fe1148576168811e04c870a0e480260be40731c7861a023870101bc022018837a107806e03e8032052803609c834a13085ba16d864e114812e0e2813a0af848213384fa03280ce01588fa24d81d6029816e053406f1c68062008810600d40631c7814a0278061017c06e06a8022017406f008803610282d204387f9018c02200d405f107839a00d4023008814a0178022018815a1bf406301b806201b847a1c0406f008814a1c7402300881b601c808e01b870101cc02206d87fa22c871d008c05e00880ba025840e186867e19280fa00f813a04b8452245817a13284fa06981b206381020758626073816e0124023024807200887ca01b86fd008c072061871e03e802101cc072185807a190409306a81b618f4073186806219f405f01780d900cc4420d5841a168858e11a81120df80fa10780f60a8848208e803216b84e204a84ce045801605c80520318092100810601c41130d5811103ac002186407b10788c200e81da025850a04881ed01bc2ea03e84220fd80ea0fa405f04c805d018c1aa05983e60378096142829e07b84f6018405f017867a19f864a01b8575017c1b6017885a24587f5017c05e02389261c7405f1fe805e1c0406f2368079017c356150806e0174193064819d065c042223409f19f809e1c7409b1e1845e114809a00241931618199039c2ba0b180e503bc1d605b811900dc71200d814a03b403700d883d03bc7e21c488162498671026c18e0c640371b780361f8402b010802900dc84a0a68711009c37600d40230268021003c00e00940230ba8325004c02200440e707180ed019c1aa019404701188a102bc2da096404b1e6878e01280ae))) (q (q (packedGroup 4 0x2580ca03380e6002818e07481ca115813e05b816a1718085004c026003801e00b80fa14e854a0f587fa04980c200180420548032062841e15484f60b7802a0f3842e00d80221238412244809609f80122224033003818200181460098042104400f007803206c833e017800e00cc0b2007402f007853a15288da1c085761c7400f06c8779001c01e14e8552147854e133854a0f5833e0b7802600b803200e829a01d893623e852e01680aa06c801602580ca033817e01485de1768732001849a013802a12c84aa1ed83ce01f800e02b403b00b87a500cc6fe00bc31e007402b0108429007c026008804a018803a007802a00b834a01b87e900bc042034815200d402b008802a012806200e801e009804203481521e18796026803e0d280e613281e500ac02600e802a007c03a0128062009802200c802e06981aa17585ce1e8803e0e2813a05e84ca0a7817e063815600282ba10980420658162057809600783ce0ee88fa03881420eb832e0fd848e0ca847100bc026012802e018403300c80221f081aa01a403b01e804a01880fa107837a0098022024815a00e81b216f85c21d982720d2873a114803e0e282be04b806e12084ca03280ce13e80560468116) (packedGroup 2 0x58821000c00200740231ea80061a8401f0078705003c00e195401f0018685005c0061bb401300186ee1c38685003c006183400b20686e6001c00600880d604d80bd001c006007853a157851215384ce152849e0f5833e009800e00b80fa00c80120a6893623e852e01681de0058052)) (q (packedGroup 1 0x38006005800200286ba023860e15d85ae23f815a020400f02d86e9002c00200880660054003002800204c800e0048132003801a1c14017) (packedGroup 0 0x186c600580020228705001c0060058002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10443 : (runProg 5 (evenMask 217) (s10443,get4 s10443 0) p10443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h30 h56 h60 h64 h72 h78 h87 h91 h94 h120 h124
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xab:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xae:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xag:=zu 23 1 [22,21,19] (by decide)
  have Xah:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xaj:=zs 10 (by decide)
  have Xak:=zu 27 1 [26,19,11] (by decide)
  have Xan:=zl 13 0 [12,15,9,5,45] (by decide)
  have Xao:=zu 35 0 [34,51,3] (by decide)
  have Xaq:=zl 18 0 [19,16,22,26,2] (by decide)
  have Xar:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xau:=zs 25 (by decide)
  have Xav:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xaw:=zl 47 1 [46,45,43,39,15] (by decide)
  have Xax:=zu 10 1 [11,26,42] (by decide)
  have Xay:=zl 28 0 [29,30,24,12,60] (by decide)
  have XaA:=zu 51 0 [59,35,19] (by decide)
  have XaB:=zl 13 0 [15,9,5,29,45] (by decide)
  have XaC:=zl 35 0 [33,39,43,51,3] (by decide)
  have XaE:=zl 19 1 [18,23,27,3,51] (by decide)
  have XaF:=zu 39 1 [38,47,7] (by decide)
  have XaH:=zu 9 0 [13,1,25] (by decide)
  have XaI:=zl 26 1 [27,24,18,10,58] (by decide)
  have XaL:=zl 11 1 [10,9,15,3,27] (by decide)
  have XaM:=zl 31 0 [30,27,23,15,63] (by decide)
  have XaO:=zs 53 (by decide)
  have XaP:=zu 15 1 [11,7,47] (by decide)
  have XaS:=zu 21 0 [23,5,53] (by decide)
  have XaV:=zl 9 0 [8,13,1,25,41] (by decide)
  have XaW:=zu 27 0 [31,19,59] (by decide)
  have XaX:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have XaZ:=zl 11 1 [10,15,3,27,43] (by decide)
  have Xba:=zs 33 (by decide)
  have Xbg:=zu 17 1 [19,21,25] (by decide)
  have Xbh:=zl 37 1 [36,39,33,53,5] (by decide)
  have Xbj:=zu 23 1 [22,21,7] (by decide)
  have Xbk:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xbl:=zs 47 (by decide)
  have Xbn:=zu 27 1 [25,19,11] (by decide)
  have Xbq:=zl 13 0 [12,15,9,29,45] (by decide)
  have Xbr:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xbt:=zu 18 1 [19,22,26] (by decide)
  have Xbu:=zs 39 (by decide)
  have Xbw:=zs 9 (by decide)
  have Xbx:=zu 25 1 [24,17,9] (by decide)
  have Xby:=zl 41 1 [40,43,45,57,9] (by decide)
  have Xbz:=zl 47 1 [46,45,43,63,15] (by decide)
  have XbA:=zs 11 (by decide)
  have XbB:=zl 28 0 [29,30,20,12,60] (by decide)
  have XbD:=zl 51 1 [50,55,59,35,19] (by decide)
  have XbE:=zl 14 0 [15,12,10,30,46] (by decide)
  have XbF:=zl 35 1 [34,33,39,43,3] (by decide)
  have XbH:=zs 20 (by decide)
  have XbI:=zu 39 1 [37,35,7] (by decide)
  have XbK:=zu 9 0 [13,1,41] (by decide)
  have XbL:=zs 27 (by decide)
  have XbO:=zl 11 1 [10,9,15,3,43] (by decide)
  have XbR:=zu 53 1 [52,61,21] (by decide)
  have XbS:=zl 15 1 [14,13,11,31,47] (by decide)
  have XbV:=zu 21 1 [20,17,5] (by decide)
  have XbY:=zu 9 1 [8,11,41] (by decide)
  have XbZ:=zu 27 0 [31,11,59] (by decide)
  have Xcc:=zl 11 1 [9,15,3,27,43] (by decide)
  have Xcd:=zu 33 0 [35,37,41] (by decide)
  have Xcf:=zs 57 (by decide)
  have Xcj:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xck:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xcm:=zu 23 1 [22,19,7] (by decide)
  have Xcn:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xco:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xcq:=zl 28 0 [29,30,24,20,12] (by decide)
  have Xct:=zl 13 0 [12,15,5,29,45] (by decide)
  have Xcu:=zl 35 0 [34,33,43,51,3] (by decide)
  have Xcv:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xcw:=zu 19 0 [23,3,51] (by decide)
  have Xcx:=zu 39 0 [38,35,47] (by decide)
  have Xcz:=zu 9 0 [11,13,25] (by decide)
  have XcA:=zl 25 1 [24,27,29,17,9] (by decide)
  have XcC:=zl 47 1 [46,43,39,63,15] (by decide)
  have XcD:=zl 11 0 [10,9,15,27,43] (by decide)
  have XcE:=zl 31 0 [30,29,27,15,63] (by decide)
  have XcG:=zl 51 1 [49,55,59,35,19] (by decide)
  have XcH:=zl 14 0 [15,12,6,30,46] (by decide)
  have XcI:=zl 35 1 [34,33,39,51,3] (by decide)
  have XcJ:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XcK:=zl 20 0 [21,22,16,4,52] (by decide)
  have XcL:=zu 39 1 [37,47,7] (by decide)
  have XcN:=zu 9 0 [13,25,41] (by decide)
  have XcO:=zu 27 0 [25,31,59] (by decide)
  have XcR:=zl 11 1 [10,9,15,27,43] (by decide)
  have XcU:=zu 53 1 [49,61,21] (by decide)
  have XcW:=zu 37 0 [36,53,5] (by decide)
  have XcY:=zl 22 1 [23,20,18,6,54] (by decide)
  have XcZ:=zs 41 (by decide)
  have Xdb:=zu 9 1 [11,1,41] (by decide)
  have Xdc:=zu 27 1 [26,25,19] (by decide)
  have Xdg:=zu 33 1 [35,37,41] (by decide)
  have Xdi:=zu 57 0 [56,59,25] (by decide)
  have Xdj:=zl 13 0 [12,15,9,5,29] (by decide)
  have Xdk:=zs 35 (by decide)
  have Xdm:=zl 17 1 [16,21,25,1,49] (by decide)
  have Xdn:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xdp:=zl 7 1 [5,3,15,23,39] (by decide)
  have Xdq:=zs 24 (by decide)
  have Xdr:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xds:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xdu:=zl 28 0 [29,30,24,20,60] (by decide)
  have Xdw:=zs 51 (by decide)
  have Xdx:=zl 13 0 [12,9,5,29,45] (by decide)
  have Xdy:=zl 35 0 [34,39,43,51,3] (by decide)
  have XdA:=zl 19 1 [18,17,23,27,3] (by decide)
  have XdB:=zu 39 0 [37,35,47] (by decide)
  have XdD:=zu 9 0 [11,13,41] (by decide)
  have XdE:=zl 25 1 [24,27,29,17,57] (by decide)
  have XdG:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have XdH:=zl 11 0 [10,15,3,27,43] (by decide)
  have XdI:=zl 31 0 [30,29,23,15,63] (by decide)
  have XdL:=zl 14 0 [15,10,6,30,46] (by decide)
  have XdM:=zl 35 1 [33,39,43,51,3] (by decide)
  have XdN:=zs 45 (by decide)
  have XdO:=zu 21 0 [20,23,5] (by decide)
  have XdP:=zu 39 1 [35,47,7] (by decide)
  have XdR:=zl 9 0 [8,11,1,25,41] (by decide)
  have XdS:=zu 27 0 [25,19,59] (by decide)
  have XdU:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have XdV:=zl 11 1 [10,9,3,27,43] (by decide)
  have XdY:=zs 54 (by decide)
  have Xea:=zl 37 1 [36,39,33,45,53] (by decide)
  have Xec:=zs 23 (by decide)
  have Xed:=zu 41 0 [33,57,9] (by decide)
  have Xef:=zu 9 1 [11,25,41] (by decide)
  have Xeg:=zu 27 1 [26,25,11] (by decide)
  have Xek:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xem:=zu 57 0 [59,61,41] (by decide)
  have Xen:=zu 3 1 [7,11,19] (by decide)
  have Xeo:=zl 7 1 [6,5,3,15,23] (by decide)
  have Xer:=zl 3 0 [2,1,7,11,19] (by decide)
  have Xes:=zl 5 0 [4,7,1,21,37] (by decide)
  have Xet:=zu 3 1 [7,11,35] (by decide)
  have Xeu:=zl 7 1 [6,5,3,15,39] (by decide)
  have Xew:=zs 5 (by decide)
  have Xex:=zl 3 0 [2,7,11,19,35] (by decide)
  have Xey:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xez:=zu 3 1 [7,19,35] (by decide)
  have XeA:=zl 7 1 [6,3,15,23,39] (by decide)
  have XeC:=zu 5 0 [4,13,37] (by decide)
  have XeD:=zl 3 0 [1,7,11,19,35] (by decide)
  have XeE:=zs 6 (by decide)
  have XeF:=zu 3 1 [11,19,35] (by decide)
  have XeH:=zs 3 (by decide)
  have XeI:=zu 5 0 [13,21,37] (by decide)
  have XeJ:=zu 3 1 [1,7,11] (by decide)
  have XeK:=zl 6 0 [7,4,2,22,38] (by decide)
  have XeM:=zu 57 0 [59,61,25] (by decide)
  have XeO:=zl 62 0 [63,58,54,46,30] (by decide)
  have XeQ:=zl 57 1 [56,59,61,49,25] (by decide)
  have XeT:=zu 58 1 [56,42,26] (by decide)
  have XeU:=zl 61 0 [60,63,57,53,29] (by decide)
  have XeV:=zl 59 0 [58,57,63,43,27] (by decide)
  have XeW:=zl 61 1 [60,63,57,53,45] (by decide)
  have XeX:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XeY:=zu 57 0 [59,49,25] (by decide)
  have Xfb:=zl 57 1 [56,59,61,41,25] (by decide)
  have Xfe:=zu 58 1 [50,42,26] (by decide)
  have Xff:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xfg:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xfh:=zl 61 1 [60,63,57,45,29] (by decide)
  have Xfi:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xfj:=zu 57 0 [59,41,25] (by decide)
  have Xfm:=zl 57 1 [59,61,49,41,25] (by decide)
  have Xfp:=zu 59 0 [57,51,27] (by decide)
  have Xfq:=zl 61 0 [60,63,53,45,29] (by decide)
  have Xfr:=zl 59 0 [57,63,51,43,27] (by decide)
  have Xfs:=zl 62 0 [63,60,58,46,30] (by decide)
  have Xfu:=zu 57 1 [61,41,25] (by decide)
  have Xfz:=zl 59 0 [58,57,63,51,43] (by decide)
  have XfA:=zl 61 0 [63,57,53,45,29] (by decide)
  have XfB:=zs 60 (by decide)
  have XfC:=zl 62 0 [63,60,54,46,30] (by decide)
  have XfD:=zc 0 (by decide)
  have XfE:=zc 4 (by decide)
  have XfF:=zc 11 (by decide)
  have XfG:=zc 2 (by decide)
  have XfH:=zl 14 1 [15,12,10,30,46] (by decide)
  have XfI:=zu 3 1 [2,7,35] (by decide)
  have XfJ:=zu 19 0 [18,27,51] (by decide)
  have XfM:=zu 7 1 [6,5,15] (by decide)
  have XfN:=zu 21 1 [20,17,53] (by decide)
  have XfO:=zu 37 1 [39,53,5] (by decide)
  have XfP:=zu 53 1 [52,61,37] (by decide)
  have XfQ:=zu 25 0 [24,9,57] (by decide)
  have XfR:=zu 59 0 [58,57,51] (by decide)
  have XfS:=zs 31 (by decide)
  have XfU:=zu 19 1 [18,23,51] (by decide)
  have XfV:=zu 7 1 [3,23,39] (by decide)
  have XfW:=zu 22 1 [23,18,54] (by decide)
  have XfX:=zu 38 1 [39,34,54] (by decide)
  have XfY:=zu 54 1 [52,62,38] (by decide)
  have XfZ:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xga:=zu 25 1 [27,17,57] (by decide)
  have Xgc:=zu 17 1 [19,21,49] (by decide)
  have Xgd:=zl 31 1 [29,27,23,15,63] (by decide)
  have Xge:=zl 19 1 [17,23,27,3,51] (by decide)
  have Xgf:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xgg:=zl 23 0 [22,21,19,7,55] (by decide)
  have Xgh:=zu 39 1 [38,37,35] (by decide)
  have Xgi:=zu 57 0 [56,41,25] (by decide)
  have Xgj:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xgk:=zu 33 1 [35,41,1] (by decide)
  have Xgm:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xgn:=zl 24 0 [26,28,16,8,56] (by decide)
  have Xgp:=zu 27 1 [26,25,31] (by decide)
  have Xgr:=zu 15 1 [14,11,7] (by decide)
  have Xgs:=zl 28 1 [29,30,24,20,60] (by decide)
  have Xgt:=zu 3 1 [1,7,19] (by decide)
  have Xgu:=zu 19 0 [17,23,51] (by decide)
  have Xgw:=zu 7 1 [6,3,23] (by decide)
  have Xgx:=zu 21 1 [23,5,53] (by decide)
  have Xgz:=zu 25 0 [17,9,57] (by decide)
  have XgB:=zl 59 0 [58,57,63,51,27] (by decide)
  have XgF:=zu 19 1 [17,23,3] (by decide)
  have XgG:=zu 35 1 [34,39,3] (by decide)
  have XgI:=zl 7 1 [6,5,3,23,39] (by decide)
  have XgJ:=zu 22 1 [20,6,54] (by decide)
  have XgK:=zl 38 1 [39,36,34,46,54] (by decide)
  have XgL:=zu 54 1 [62,38,22] (by decide)
  have XgM:=zl 11 0 [9,15,3,27,43] (by decide)
  have XgN:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XgO:=zu 17 1 [21,25,49] (by decide)
  have XgQ:=zl 5 0 [4,7,1,13,37] (by decide)
  have XgR:=zl 51 1 [50,49,55,59,35] (by decide)
  have XgS:=zu 9 0 [8,25,41] (by decide)
  have XgT:=zu 23 1 [22,21,31] (by decide)
  have XgU:=zu 39 1 [38,35,7] (by decide)
  have XgV:=zu 61 1 [60,63,53] (by decide)
  have XgW:=zl 2 1 [3,6,10,18,34] (by decide)
  have XgX:=zu 18 1 [22,26,2] (by decide)
  have XgY:=zu 33 1 [41,49,1] (by decide)
  have Xha:=zu 21 0 [20,23,53] (by decide)
  have Xhb:=zu 37 0 [33,53,5] (by decide)
  have Xhd:=zu 24 1 [25,28,8] (by decide)
  have Xhe:=zu 27 1 [26,31,11] (by decide)
  have Xhg:=zu 62 1 [63,60,54] (by decide)
  have Xhh:=zu 15 1 [14,7,47] (by decide)
  have Xhi:=zl 28 1 [30,24,20,12,60] (by decide)
  have Xhj:=zu 19 0 [23,27,3] (by decide)
  have Xhk:=zu 35 0 [33,39,3] (by decide)
  have Xhl:=zu 7 1 [5,3,15] (by decide)
  have Xhm:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xhn:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xho:=zl 53 1 [52,55,49,61,21] (by decide)
  have Xhq:=zl 25 0 [27,29,17,9,57] (by decide)
  have Xhr:=zu 17 0 [19,21,25] (by decide)
  have Xhs:=zu 31 1 [27,23,63] (by decide)
  have Xhu:=zu 19 1 [17,3,51] (by decide)
  have Xhv:=zu 35 1 [33,43,51] (by decide)
  have Xhx:=zs 8 (by decide)
  have Xhy:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xhz:=zu 11 1 [9,15,27] (by decide)
  have XhA:=zu 26 1 [27,24,18] (by decide)
  have XhC:=zl 17 1 [16,19,21,25,49] (by decide)
  have XhD:=zu 33 0 [37,41,49] (by decide)
  have XhF:=zl 5 0 [7,1,13,21,37] (by decide)
  have XhG:=zu 20 1 [21,22,4] (by decide)
  have XhI:=zu 9 0 [11,25,41] (by decide)
  have XhJ:=zu 23 1 [22,31,7] (by decide)
  have XhK:=zu 57 1 [56,61,41] (by decide)
  have XhM:=zu 27 0 [25,19,11] (by decide)
  have XhN:=zu 19 0 [18,17,23] (by decide)
  have XhO:=zu 6 1 [7,2,14] (by decide)
  have XhP:=zu 21 0 [23,17,5] (by decide)
  have XhQ:=zl 37 0 [36,33,45,53,5] (by decide)
  have XhS:=zl 9 1 [8,11,13,25,41] (by decide)
  have XhT:=zu 24 1 [26,8,56] (by decide)
  have XhW:=zl 62 1 [63,60,54,46,30] (by decide)
  have XhX:=zu 15 1 [11,31,47] (by decide)
  have XhY:=zu 30 0 [28,14,62] (by decide)
  have XhZ:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xia:=zu 19 1 [18,17,23] (by decide)
  have Xib:=zu 7 1 [5,15,39] (by decide)
  have Xic:=zu 22 1 [23,20,18] (by decide)
  have Xid:=zl 53 1 [55,49,61,37,21] (by decide)
  have Xie:=zu 11 0 [10,9,3] (by decide)
  have Xig:=zl 17 0 [16,19,25,1,49] (by decide)
  have Xih:=zl 31 1 [30,29,27,23,63] (by decide)
  have Xii:=zu 47 1 [45,63,15] (by decide)
  have Xik:=zu 35 1 [43,51,3] (by decide)
  have Xim:=zu 57 0 [56,59,61] (by decide)
  have Xin:=zu 11 1 [15,3,27] (by decide)
  have Xio:=zu 26 1 [27,18,58] (by decide)
  have Xip:=zs 61 (by decide)
  have Xir:=zu 5 1 [7,1,37] (by decide)
  have Xis:=zu 20 1 [22,28,4] (by decide)
  have Xit:=zs 37 (by decide)
  have Xiv:=zl 9 0 [8,11,13,1,25] (by decide)
  have Xiw:=zu 23 1 [19,31,7] (by decide)
  have Xix:=zu 57 1 [61,49,25] (by decide)
  have Xiz:=zl 61 1 [60,57,53,45,29] (by decide)
  have XiA:=zu 19 0 [18,23,27] (by decide)
  have XiC:=zu 6 1 [7,14,38] (by decide)
  have XiD:=zu 21 1 [20,23,17] (by decide)
  have XiE:=zu 37 1 [39,33,53] (by decide)
  have XiF:=zu 53 0 [61,37,21] (by decide)
  have XiG:=zu 25 0 [24,27,9] (by decide)
  have XiH:=zl 41 1 [40,45,33,57,9] (by decide)
  have XiI:=zu 28 0 [30,24,20] (by decide)
  have XiK:=zu 63 1 [62,61,31] (by decide)
  have XiL:=zl 14 1 [15,12,6,30,46] (by decide)
  have XiM:=zl 28 0 [29,24,20,12,60] (by decide)
  have XiN:=zu 3 1 [2,11,19] (by decide)
  have XiO:=zu 19 0 [18,3,51] (by decide)
  have XiR:=zu 7 1 [6,5,23] (by decide)
  have XiS:=zu 21 1 [20,5,53] (by decide)
  have XiT:=zu 37 1 [33,45,53] (by decide)
  have XiU:=zu 25 0 [27,17,9] (by decide)
  have XiW:=zu 59 0 [57,51,43] (by decide)
  have XiX:=zu 31 0 [30,27,23] (by decide)
  have XiY:=zu 19 1 [18,27,51] (by decide)
  have XiZ:=zu 35 1 [34,33,39] (by decide)
  have Xjb:=zu 7 1 [15,23,39] (by decide)
  have Xjc:=zu 22 1 [23,6,54] (by decide)
  have Xjd:=zu 38 1 [39,54,6] (by decide)
  have Xje:=zu 54 1 [52,62,22] (by decide)
  have Xjf:=zu 25 1 [27,9,57] (by decide)
  have Xjh:=zu 17 1 [19,25,1] (by decide)
  have Xjj:=zu 5 0 [1,13,21] (by decide)
  have Xjk:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xjl:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xjm:=zu 9 0 [8,11,13] (by decide)
  have Xjn:=zl 23 0 [22,21,31,7,55] (by decide)
  have Xjo:=zu 39 1 [38,37,47] (by decide)
  have Xjq:=zu 18 1 [19,22,2] (by decide)
  have Xjr:=zu 33 1 [35,49,1] (by decide)
  have Xjt:=zu 6 0 [4,14,38] (by decide)
  have Xju:=zs 21 (by decide)
  have Xjv:=zu 37 0 [39,33,53] (by decide)
  have Xjx:=zu 9 1 [8,25,41] (by decide)
  have Xjy:=zu 24 1 [25,26,28] (by decide)
  have XjB:=zu 15 1 [14,11,31] (by decide)
  have XjC:=zl 28 1 [29,30,24,12,60] (by decide)
  have XjD:=zu 3 1 [1,7,35] (by decide)
  have XjE:=zu 19 0 [17,27,3] (by decide)
  have XjF:=zu 35 0 [34,33,3] (by decide)
  have XjH:=zu 7 1 [6,3,39] (by decide)
  have XjI:=zu 21 1 [17,5,53] (by decide)
  have XjJ:=zu 53 1 [49,37,21] (by decide)
  have XjK:=zl 25 0 [24,27,29,17,9] (by decide)
  have XjN:=zu 19 1 [17,23,51] (by decide)
  have XjO:=zu 35 1 [33,39,43] (by decide)
  have XjQ:=zl 7 1 [6,5,15,23,39] (by decide)
  have XjR:=zu 22 1 [18,6,54] (by decide)
  have XjS:=zl 38 1 [39,36,34,46,6] (by decide)
  have XjT:=zl 54 1 [55,52,50,62,38] (by decide)
  have XjU:=zu 11 1 [10,15,27] (by decide)
  have XjV:=zl 25 1 [24,27,29,9,57] (by decide)
  have XjW:=zs 43 (by decide)
  have XjY:=zu 17 1 [21,1,49] (by decide)
  have Xkb:=zl 20 0 [21,16,28,4,52] (by decide)
  have Xkd:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xke:=zu 9 0 [11,13,1] (by decide)
  have Xkf:=zu 27 0 [25,31,19] (by decide)
  have Xkg:=zu 61 1 [60,57,53] (by decide)
  have Xkh:=zu 18 1 [22,26,50] (by decide)
  have Xki:=zl 33 1 [32,35,37,41,49] (by decide)
  have Xkk:=zl 6 0 [7,2,14,22,38] (by decide)
  have Xkl:=zu 21 0 [20,17,5] (by decide)
  have Xkm:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xko:=zu 9 1 [1,25,41] (by decide)
  have Xkp:=zu 24 1 [25,28,56] (by decide)
  have Xkq:=zl 41 0 [40,43,33,57,9] (by decide)
  have Xkr:=zs 58 (by decide)
  have Xkt:=zu 62 1 [60,58,54] (by decide)
  have Xku:=zu 15 1 [14,31,47] (by decide)
  have Xkv:=zu 30 0 [31,28,14] (by decide)
  have Xkw:=zu 19 0 [23,27,51] (by decide)
  have Xkx:=zu 35 0 [33,43,3] (by decide)
  have Xky:=zu 7 1 [5,3,23] (by decide)
  have Xkz:=zl 21 1 [20,23,29,5,53] (by decide)
  have XkA:=zl 53 1 [52,55,49,37,21] (by decide)
  have XkB:=zu 10 1 [14,26,42] (by decide)
  have XkC:=zu 25 1 [24,27,17] (by decide)
  have XkE:=zl 17 0 [16,19,21,25,1] (by decide)
  have XkF:=zu 31 1 [27,15,63] (by decide)
  have XkH:=zu 19 1 [23,27,3] (by decide)
  have XkI:=zu 35 1 [33,51,3] (by decide)
  have XkK:=zl 22 1 [23,20,30,6,54] (by decide)
  have XkM:=zu 11 1 [9,15,43] (by decide)
  have XkN:=zu 26 1 [27,24,10] (by decide)
  have XkP:=zl 33 0 [32,35,37,49,1] (by decide)
  have XkR:=zu 5 1 [4,7,21] (by decide)
  have XkS:=zu 20 1 [21,22,52] (by decide)
  have XkT:=zu 23 1 [21,19,31] (by decide)
  have XkU:=zu 57 1 [56,61,25] (by decide)
  have XkV:=zl 61 1 [60,63,57,53,29] (by decide)
  have XkW:=zl 3 0 [2,1,7,11,35] (by decide)
  have XkX:=zu 19 0 [18,17,27] (by decide)
  have XkY:=zl 33 1 [32,37,41,49,1] (by decide)
  have XkZ:=zu 6 1 [7,2,22] (by decide)
  have Xla:=zu 21 0 [23,17,53] (by decide)
  have Xlb:=zu 37 1 [36,39,53] (by decide)
  have Xld:=zl 9 1 [8,11,1,25,41] (by decide)
  have Xle:=zl 24 1 [25,28,16,8,56] (by decide)
  have Xlg:=zs 14 (by decide)
  have Xlh:=zu 27 1 [31,19,11] (by decide)
  have Xlj:=zl 62 1 [63,58,54,46,30] (by decide)
  have Xlk:=zu 15 1 [7,31,47] (by decide)
  have Xll:=zl 30 0 [31,28,26,22,14] (by decide)
  have Xlm:=zs 4 (by decide)
  have Xln:=zu 19 1 [18,17,27] (by decide)
  have Xlo:=zl 35 0 [34,33,39,43,3] (by decide)
  have Xlq:=zu 7 1 [5,23,39] (by decide)
  have Xlr:=zu 22 1 [23,20,6] (by decide)
  have Xls:=zu 11 0 [10,3,27] (by decide)
  have Xlt:=zu 25 1 [24,17,57] (by decide)
  have Xlu:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xlv:=zl 31 1 [30,29,27,15,63] (by decide)
  have Xlw:=zu 47 1 [43,63,15] (by decide)
  have Xlx:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xly:=zl 19 1 [18,17,23,27,51] (by decide)
  have Xlz:=zl 35 1 [34,33,39,43,51] (by decide)
  have XlA:=zu 51 0 [50,59,35] (by decide)
  have XlC:=zu 23 0 [21,19,31] (by decide)
  have XlD:=zu 57 0 [56,59,41] (by decide)
  have XlE:=zu 11 1 [15,3,43] (by decide)
  have XlF:=zu 26 1 [24,18,10] (by decide)
  have XlG:=zu 61 0 [60,57,53] (by decide)
  have XlH:=zl 18 0 [19,16,22,26,50] (by decide)
  have XlI:=zu 33 1 [35,37,49] (by decide)
  have XlJ:=zu 5 1 [7,21,37] (by decide)
  have XlK:=zu 20 1 [22,28,52] (by decide)
  have XlL:=zu 37 0 [36,39,53] (by decide)
  have XlQ:=zl 61 1 [63,57,53,45,29] (by decide)
  have XlR:=zu 19 0 [18,23,3] (by decide)
  have XlU:=zu 6 1 [7,22,38] (by decide)
  have XlV:=zu 21 1 [20,23,5] (by decide)
  have XlW:=zu 37 1 [39,33,5] (by decide)
  have XlX:=zl 53 0 [52,55,49,61,37] (by decide)
  have XlZ:=zu 25 0 [24,27,57] (by decide)
  have Xmc:=zu 63 1 [62,47,31] (by decide)
  have Xmd:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xme:=zu 28 1 [24,20,12] (by decide)
  have Xmf:=zu 3 1 [2,11,35] (by decide)
  have Xmg:=zu 19 0 [17,23,27] (by decide)
  have Xmj:=zu 7 1 [6,5,39] (by decide)
  have Xmk:=zu 21 1 [23,17,5] (by decide)
  have Xml:=zu 37 1 [33,53,5] (by decide)
  have Xmm:=zu 53 1 [52,37,21] (by decide)
  have Xmo:=zu 25 0 [27,17,57] (by decide)
  have Xmr:=zl 31 0 [30,29,27,23,63] (by decide)
  have Xmt:=zu 19 1 [18,3,51] (by decide)
  have Xmu:=zu 35 1 [34,33,51] (by decide)
  have Xmw:=zu 22 1 [20,18,6] (by decide)
  have Xmx:=zu 38 1 [36,34,54] (by decide)
  have Xmy:=zu 54 1 [50,62,38] (by decide)
  have Xmz:=zl 11 0 [10,9,3,27,43] (by decide)
  have XmA:=zu 25 1 [17,9,57] (by decide)
  have XmD:=zu 17 1 [19,25,49] (by decide)
  have XmE:=zl 47 1 [46,45,39,63,15] (by decide)
  have XmF:=zl 20 0 [21,22,16,28,4] (by decide)
  have XmG:=zu 51 1 [50,35,19] (by decide)
  have XmH:=zu 9 0 [8,13,25] (by decide)
  have XmI:=zl 23 0 [22,19,31,7,55] (by decide)
  have XmJ:=zu 39 1 [38,37,7] (by decide)
  have XmK:=zl 26 1 [27,30,18,10,58] (by decide)
  have XmM:=zu 18 1 [19,26,2] (by decide)
  have XmN:=zu 33 1 [37,41,49] (by decide)
  have XmP:=zu 6 0 [2,14,38] (by decide)
  have XmQ:=zu 21 0 [20,23,17] (by decide)
  have XmR:=zu 37 0 [39,33,5] (by decide)
  have XmT:=zu 9 1 [11,1,25] (by decide)
  have XmU:=zu 24 1 [25,26,8] (by decide)
  have XmV:=zl 57 1 [56,59,49,41,25] (by decide)
  have XmW:=zl 12 1 [13,14,8,4,28] (by decide)
  have XmX:=zu 15 1 [14,11,47] (by decide)
  have XmY:=zl 28 1 [29,30,20,12,60] (by decide)
  have XmZ:=zu 3 1 [1,11,19] (by decide)
  have Xna:=zu 19 0 [17,27,51] (by decide)
  have Xnb:=zu 7 1 [6,15,23] (by decide)
  have Xnc:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xnd:=zu 53 1 [61,37,21] (by decide)
  have Xnf:=zl 25 0 [24,27,29,17,57] (by decide)
  have Xng:=zl 59 0 [58,57,51,43,27] (by decide)
  have Xni:=zl 31 0 [29,27,23,15,63] (by decide)
  have Xnk:=zu 19 1 [17,27,3] (by decide)
  have Xnl:=zu 35 1 [33,39,51] (by decide)
  have Xnn:=zl 22 1 [23,20,18,30,6] (by decide)
  have Xno:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xnp:=zs 56 (by decide)
  have Xnq:=zu 11 1 [10,3,27] (by decide)
  have Xnr:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xnt:=zu 17 1 [25,1,49] (by decide)
  have Xnv:=zl 5 0 [4,7,13,21,37] (by decide)
  have Xnw:=zl 20 0 [22,16,28,4,52] (by decide)
  have Xny:=zl 51 1 [50,49,55,35,19] (by decide)
  have Xnz:=zu 23 1 [22,19,31] (by decide)
  have XnA:=zu 39 1 [37,35,47] (by decide)
  have XnB:=zu 57 0 [61,41,25] (by decide)
  have XnC:=zs 12 (by decide)
  have XnD:=zu 27 0 [25,31,11] (by decide)
  have XnE:=zl 43 1 [41,47,35,59,11] (by decide)
  have XnF:=zu 61 1 [63,57,53] (by decide)
  have XnG:=zu 3 0 [2,11,19] (by decide)
  have XnH:=zu 18 1 [26,2,50] (by decide)
  have XnI:=zl 33 1 [32,35,37,41,1] (by decide)
  have XnK:=zu 6 1 [7,4,14] (by decide)
  have XnL:=zu 21 0 [20,17,53] (by decide)
  have XnM:=zl 37 0 [36,39,33,45,5] (by decide)
  have XnO:=zl 9 1 [8,11,13,1,25] (by decide)
  have XnP:=zu 24 1 [26,28,8] (by decide)
  have XnQ:=zu 41 1 [43,33,57] (by decide)
  have XnS:=zu 27 1 [25,31,19] (by decide)
  have XnU:=zl 62 1 [63,60,58,54,46] (by decide)
  have XnV:=zu 15 1 [11,7,31] (by decide)
  have XnW:=zu 30 0 [31,28,62] (by decide)
  have XnX:=zu 35 0 [33,51,3] (by decide)
  have XnZ:=zu 7 1 [5,3,39] (by decide)
  have Xoa:=zl 21 1 [20,17,29,5,53] (by decide)
  have Xob:=zs 38 (by decide)
  have Xoc:=zl 53 1 [52,55,61,37,21] (by decide)
  have Xod:=zu 10 1 [2,26,42] (by decide)
  have Xoe:=zu 25 1 [24,27,9] (by decide)
  have Xog:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xoh:=zu 31 1 [23,15,63] (by decide)
  have Xoi:=zl 47 0 [46,45,39,63,15] (by decide)
  have Xok:=zu 19 1 [23,3,51] (by decide)
  have Xol:=zu 35 1 [39,43,51] (by decide)
  have Xoo:=zl 22 1 [23,18,30,6,54] (by decide)
  have Xop:=zu 39 0 [38,37,35] (by decide)
  have Xoq:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xor:=zu 11 1 [9,3,27] (by decide)
  have Xos:=zu 26 1 [27,24,58] (by decide)
  have Xou:=zl 17 1 [16,19,25,1,49] (by decide)
  have Xov:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xow:=zu 5 1 [4,7,37] (by decide)
  have Xox:=zu 20 1 [21,28,4] (by decide)
  have Xoz:=zs 52 (by decide)
  have XoA:=zu 23 1 [21,19,7] (by decide)
  have XoB:=zl 39 1 [38,37,35,47,55] (by decide)
  have XoC:=zu 57 1 [56,41,25] (by decide)
  have XoD:=zu 27 0 [25,11,59] (by decide)
  have XoE:=zl 3 0 [2,1,7,19,35] (by decide)
  have XoF:=zu 19 0 [18,17,3] (by decide)
  have XoG:=zs 34 (by decide)
  have XoH:=zs 49 (by decide)
  have XoI:=zu 6 1 [7,2,38] (by decide)
  have XoJ:=zu 37 1 [36,33,53] (by decide)
  have XoK:=zl 52 1 [53,54,60,36,20] (by decide)
  have XoL:=zl 9 1 [8,13,1,25,41] (by decide)
  have XoN:=zl 14 0 [15,12,10,6,46] (by decide)
  have XoO:=zl 27 1 [25,31,19,11,59] (by decide)
  have XoP:=zl 62 1 [60,58,54,46,30] (by decide)
  have XoQ:=zl 30 0 [31,28,26,22,62] (by decide)
  have XoR:=zu 19 1 [18,17,3] (by decide)
  have XoS:=zu 7 1 [3,15,23] (by decide)
  have XoT:=zu 22 1 [23,20,54] (by decide)
  have XoU:=zl 38 0 [39,36,46,54,6] (by decide)
  have XoV:=zl 54 0 [55,52,50,62,22] (by decide)
  have XoW:=zu 11 0 [9,3,27] (by decide)
  have XoX:=zu 25 1 [24,9,57] (by decide)
  have XoY:=zl 31 1 [30,29,23,15,63] (by decide)
  have XoZ:=zu 47 1 [39,63,15] (by decide)
  have Xpa:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xpb:=zu 51 0 [50,59,19] (by decide)
  have Xpd:=zl 23 0 [22,21,19,31,7] (by decide)
  have Xpe:=zl 39 0 [38,37,35,55,7] (by decide)
  have Xpf:=zu 11 1 [15,27,43] (by decide)
  have Xpg:=zl 26 1 [27,24,30,18,10] (by decide)
  have Xpi:=zl 61 0 [60,63,57,53,45] (by decide)
  have Xpj:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xpk:=zu 33 1 [35,37,1] (by decide)
  have Xpm:=zu 5 1 [1,21,37] (by decide)
  have Xpn:=zu 20 1 [22,4,52] (by decide)
  have Xpo:=zu 37 0 [36,33,53] (by decide)
  have Xpq:=zl 24 0 [25,26,28,16,8] (by decide)
  have Xps:=zu 57 1 [49,41,25] (by decide)
  have Xpu:=zu 27 0 [19,11,59] (by decide)
  have Xpv:=zs 62 (by decide)
  have Xpw:=zu 3 1 [2,7,11] (by decide)
  have Xpx:=zu 19 0 [18,23,51] (by decide)
  have XpA:=zu 6 1 [14,22,38] (by decide)
  have XpB:=zu 21 1 [20,23,53] (by decide)
  have XpC:=zu 37 1 [39,45,53] (by decide)
  have XpD:=zl 53 0 [52,55,49,61,21] (by decide)
  have XpE:=zu 25 0 [24,17,9] (by decide)
  have XpG:=zu 58 1 [62,42,26] (by decide)
  have XpH:=zu 14 1 [15,12,6] (by decide)
  have XpI:=zu 63 1 [61,47,31] (by decide)
  have XpJ:=zl 14 1 [12,10,6,30,46] (by decide)
  have XpK:=zl 28 1 [29,30,24,20,12] (by decide)
  have XpL:=zu 19 0 [17,23,3] (by decide)
  have XpM:=zl 34 1 [35,32,38,50,2] (by decide)
  have XpO:=zu 7 1 [6,3,15] (by decide)
  have XpP:=zu 21 1 [23,17,53] (by decide)
  have XpQ:=zu 37 1 [45,53,5] (by decide)
  have XpR:=zu 53 1 [49,61,37] (by decide)
  have XpT:=zu 25 0 [27,9,57] (by decide)
  have XpV:=zu 19 1 [17,23,27] (by decide)
  have XpW:=zu 35 1 [34,33,3] (by decide)
  have XpY:=zu 22 1 [20,18,54] (by decide)
  have XpZ:=zu 38 1 [34,54,6] (by decide)
  have Xqa:=zu 54 1 [50,62,22] (by decide)
  have Xqb:=zu 17 1 [21,25,1] (by decide)
  have Xqc:=zl 5 0 [4,7,1,13,21] (by decide)
  have Xqd:=zl 20 0 [21,22,16,28,52] (by decide)
  have Xqe:=zs 36 (by decide)
  have Xqf:=zu 51 1 [49,35,19] (by decide)
  have Xqg:=zu 9 0 [8,13,41] (by decide)
  have Xqh:=zu 39 1 [38,35,47] (by decide)
  have Xqi:=zu 57 0 [59,49,41] (by decide)
  have Xqj:=zl 26 1 [24,30,18,10,58] (by decide)
  have Xqk:=zu 61 1 [60,63,57] (by decide)
  have Xqm:=zu 18 1 [19,26,50] (by decide)
  have Xqn:=zu 33 1 [37,41,1] (by decide)
  have Xqp:=zl 6 0 [7,4,2,14,22] (by decide)
  have Xqq:=zu 37 0 [39,53,5] (by decide)
  have Xqs:=zu 24 1 [25,26,56] (by decide)
  have Xqt:=zl 57 1 [56,61,49,41,25] (by decide)
  have Xqu:=zu 27 1 [26,31,19] (by decide)
  have Xqv:=zu 62 1 [63,60,58] (by decide)
  have Xqw:=zu 15 1 [14,7,31] (by decide)
  have Xqx:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xqy:=zu 3 1 [1,11,35] (by decide)
  have Xqz:=zu 19 0 [17,3,51] (by decide)
  have XqA:=zu 35 0 [33,39,51] (by decide)
  have XqC:=zu 7 1 [6,15,39] (by decide)
  have XqD:=zl 21 1 [20,23,17,29,53] (by decide)
  have XqE:=zl 37 1 [36,39,45,53,5] (by decide)
  have XqF:=zl 53 1 [52,55,49,61,37] (by decide)
  have XqG:=zu 10 1 [8,26,42] (by decide)
  have XqH:=zl 25 0 [24,27,29,9,57] (by decide)
  have XqI:=zs 17 (by decide)
  have XqJ:=zu 31 1 [27,23,15] (by decide)
  have XqK:=zu 19 1 [17,27,51] (by decide)
  have XqL:=zu 35 1 [33,39,3] (by decide)
  have XqN:=zl 22 1 [23,20,18,30,54] (by decide)
  have XqO:=zl 38 1 [39,34,46,54,6] (by decide)
  have XqQ:=zu 11 1 [9,15,3] (by decide)
  have XqR:=zl 25 1 [27,29,17,9,57] (by decide)
  have XqT:=zl 17 1 [16,19,21,25,1] (by decide)
  have XqV:=zl 5 0 [4,1,13,21,37] (by decide)
  have XqW:=zu 20 1 [21,22,28] (by decide)
  have XqY:=zl 51 1 [50,49,59,35,19] (by decide)
  have XqZ:=zl 57 0 [56,61,49,41,25] (by decide)
  have Xrb:=zu 61 1 [63,53,45] (by decide)
  have Xrc:=zu 3 0 [11,19,35] (by decide)
  have Xrd:=zs 19 (by decide)
  have Xrf:=zu 6 1 [7,4,22] (by decide)
  have Xrg:=zu 21 0 [20,5,53] (by decide)
  have Xrh:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xrj:=zl 9 1 [8,11,13,1,41] (by decide)
  have Xrk:=zu 24 1 [26,28,56] (by decide)
  have Xrl:=zu 41 1 [33,57,9] (by decide)
  have Xrm:=zu 27 1 [25,31,11] (by decide)
  have Xro:=zl 62 1 [63,60,58,46,30] (by decide)
  have Xrp:=zu 30 0 [31,14,62] (by decide)
  have Xrq:=zu 19 0 [27,3,51] (by decide)
  have Xrr:=zu 35 0 [39,51,3] (by decide)
  have Xrt:=zu 7 1 [5,15,23] (by decide)
  have Xru:=zl 21 1 [23,17,29,5,53] (by decide)
  have Xrv:=zu 38 0 [39,54,6] (by decide)
  have Xrw:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xrx:=zu 25 1 [24,27,57] (by decide)
  have Xrz:=zl 17 0 [16,19,21,1,49] (by decide)
  have XrA:=zl 31 1 [30,29,27,23,15] (by decide)
  have XrB:=zl 47 0 [46,43,39,63,15] (by decide)
  have XrD:=zu 19 1 [27,3,51] (by decide)
  have XrE:=zu 35 1 [39,51,3] (by decide)
  have XrF:=zl 50 1 [51,54,58,34,18] (by decide)
  have XrH:=zl 22 1 [20,18,30,6,54] (by decide)
  have XrI:=zu 39 0 [38,37,47] (by decide)
  have XrJ:=zu 11 1 [9,3,43] (by decide)
  have XrK:=zu 26 1 [27,18,10] (by decide)
  have XrL:=zl 60 1 [61,62,56,52,28] (by decide)
  have XrM:=zl 33 0 [32,37,41,49,1] (by decide)
  have XrN:=zu 5 1 [7,1,21] (by decide)
  have XrO:=zu 20 1 [21,28,52] (by decide)
  have XrP:=zl 36 1 [37,38,32,52,4] (by decide)
  have XrR:=zu 23 1 [21,31,7] (by decide)
  have XrS:=zu 57 1 [61,49,41] (by decide)
  have XrT:=zu 27 0 [31,19,11] (by decide)
  have XrU:=zl 61 1 [60,63,53,45,29] (by decide)
  have XrV:=zl 3 0 [2,1,11,19,35] (by decide)
  have XrW:=zu 19 0 [18,17,51] (by decide)
  have XrY:=zu 6 1 [7,14,22] (by decide)
  have XrZ:=zu 21 0 [17,5,53] (by decide)
  have Xsa:=zu 37 1 [36,53,5] (by decide)
  have Xsb:=zl 9 1 [11,13,1,25,41] (by decide)
  have Xsc:=zu 25 0 [24,27,17] (by decide)
  have Xsd:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xsf:=zs 28 (by decide)
  have Xsh:=zu 63 1 [62,61,47] (by decide)
  have Xsj:=zl 30 0 [28,26,22,14,62] (by decide)
  have Xsl:=zu 19 1 [18,17,51] (by decide)
  have Xsm:=zs 50 (by decide)
  have Xsn:=zu 7 1 [3,15,39] (by decide)
  have Xso:=zu 22 1 [23,18,6] (by decide)
  have Xsp:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xsq:=zl 54 0 [55,52,50,38,22] (by decide)
  have Xsr:=zl 11 0 [10,9,15,3,27] (by decide)
  have Xss:=zu 25 1 [27,17,9] (by decide)
  have Xsu:=zu 17 1 [19,21,1] (by decide)
  have Xsv:=zl 31 1 [30,27,23,15,63] (by decide)
  have Xsw:=zl 47 1 [46,45,43,39,63] (by decide)
  have Xsx:=zu 5 0 [4,13,21] (by decide)
  have Xsy:=zu 51 0 [49,59,35] (by decide)
  have Xsz:=zl 8 1 [9,10,12,24,40] (by decide)
  have XsA:=zl 23 0 [22,21,19,31,55] (by decide)
  have XsB:=zl 39 0 [37,35,47,55,7] (by decide)
  have XsC:=zu 57 0 [56,61,41] (by decide)
  have XsD:=zu 11 1 [3,27,43] (by decide)
  have XsE:=zl 26 1 [27,24,30,18,58] (by decide)
  have XsF:=zl 18 0 [19,16,26,2,50] (by decide)
  have XsG:=zu 33 1 [35,41,49] (by decide)
  have XsI:=zu 20 1 [28,4,52] (by decide)
  have XsJ:=zu 37 0 [36,33,5] (by decide)
  have XsL:=zu 9 1 [8,11,25] (by decide)
  have XsM:=zl 24 0 [25,26,16,8,56] (by decide)
  have XsO:=zl 57 1 [56,59,61,49,41] (by decide)
  have XsQ:=zl 27 0 [26,25,31,19,11] (by decide)
  have XsR:=zl 62 0 [63,60,58,54,46] (by decide)
  have XsS:=zu 3 1 [2,7,19] (by decide)
  have XsT:=zu 19 0 [18,27,3] (by decide)
  have XsV:=zu 7 1 [6,5,3] (by decide)
  have XsW:=zu 37 1 [39,45,5] (by decide)
  have XsX:=zl 53 0 [52,55,49,37,21] (by decide)
  have XsZ:=zu 25 0 [24,17,57] (by decide)
  have Xta:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xtb:=zl 63 1 [62,61,59,55,47] (by decide)
  have Xtc:=zp true [31,35,37] [] 0 0 (by decide)
  have Xtd:=zb 31 0 (by decide)
  have Xte:=zp true [11,13,28] [] 0 0 (by decide)
  have Xtf:=zp true [14,28,55] [] 0 0 (by decide)
  have Xtg:=zp true [41,47,61] [] 0 0 (by decide)
  have Xth:=zb 44 1 (by decide)
  have Xti:=zp true [11,25,62] [] 0 0 (by decide)
  have Xtj:=zp true [19,28,61] [] 0 0 (by decide)
  have Xtk:=zp false [15,51,63] [] 0 0 (by decide)
  have Xtl:=zp true [11,61,62] [] 0 0 (by decide)
  have Xtm:=zp true [21,25,55] [] 0 0 (by decide)
  have Xtn:=zb 11 1 (by decide)
  have Xto:=zp true [19,47] [32] 0 0 (by decide)
  have Xtp:=zp true [13,31,37] [] 0 0 (by decide)
  have Xtq:=zp true [25,47,61] [] 0 0 (by decide)
  have Xtr:=zp true [31,38,62] [] 0 0 (by decide)
  have Xts:=zb 31 5 (by decide)
  have Xtt:=zp true [11,13,62] [] 0 0 (by decide)
  have Xtu:=zp true [14,41,55] [] 0 0 (by decide)
  have Xtv:=zp true [47,55,62] [] 0 0 (by decide)
  have Xtw:=zb 47 2 (by decide)
  have Xtx:=zp true [11,28,62] [] 0 0 (by decide)
  have Xty:=zl 63 1 [61,59,55,47,31] (by decide)
  have Xtz:=zc 7 (by decide)
  have XtA:=zp true [13,19,61] [] 0 0 (by decide)
  have XtB:=zp true [21,35,55] [] 0 0 (by decide)
  have XtC:=zb 13 2 (by decide)
  have XtD:=zp true [25,47] [32] 0 0 (by decide)
  have XtE:=zp true [13,35,62] [] 0 0 (by decide)
  have XtF:=zp true [28,35,41] [] 0 0 (by decide)
  have XtG:=zp true [31,55,62] [] 0 0 (by decide)
  have XtH:=zb 35 3 (by decide)
  have XtI:=zp true [11,19,35] [] 0 0 (by decide)
  have XtJ:=zp true [19,21,55] [] 0 0 (by decide)
  have XtK:=zp false [3,15,29] [] 0 0 (by decide)
  have XtL:=zb 48 4 (by decide)
  have XtM:=zp true [11,35,55] [] 0 0 (by decide)
  have XtN:=zp true [19,37,55] [] 0 0 (by decide)
  have XtO:=zb 0 4 (by decide)
  have XtP:=zb 62 1 (by decide)
  have XtQ:=zp true [13,25,55] [] 0 0 (by decide)
  have XtR:=zp true [25,28,47] [] 0 0 (by decide)
  have XtS:=zb 14 4 (by decide)
  have XtT:=zp true [13,41,62] [] 0 0 (by decide)
  have XtU:=zp true [28,41,55] [] 0 0 (by decide)
  have XtV:=zp true [35,55,62] [] 0 0 (by decide)
  have XtW:=zb 41 2 (by decide)
  have XtX:=zp true [11,21,55] [] 0 0 (by decide)
  have XtY:=zp true [19,25,62] [] 0 0 (by decide)
  have XtZ:=zp false [15,27,63] [] 0 0 (by decide)
  have Xua:=zb 59 1 (by decide)
  have Xub:=zp true [11,41,55] [] 0 0 (by decide)
  have Xuc:=zp true [19,47,55] [] 0 0 (by decide)
  have Xud:=zb 6 2 (by decide)
  have Xue:=zb 62 5 (by decide)
  have Xuf:=zp true [13,28,41] [] 0 0 (by decide)
  have Xug:=zp true [25,35,47] [] 0 0 (by decide)
  have Xuh:=zb 20 4 (by decide)
  have Xui:=zp true [47,61] [32] 0 0 (by decide)
  have Xuj:=zp true [13,61,62] [] 0 0 (by decide)
  have Xuk:=zp true [28,47,62] [] 0 0 (by decide)
  have Xul:=zp true [31,35,55] [] 0 0 (by decide)
  have Xum:=zb 31 1 (by decide)
  have Xun:=zp true [11,13,37] [] 0 0 (by decide)
  have Xuo:=zp true [14,31,55] [] 0 0 (by decide)
  have Xup:=zp true [41,55,61] [] 0 0 (by decide)
  have Xuq:=zp true [19,31,55] [] 0 0 (by decide)
  have Xur:=zl 63 1 [62,61,59,55,31] (by decide)
  have Xus:=zp false [15,57,63] [] 0 0 (by decide)
  have Xut:=zc 1 (by decide)
  have Xuu:=zp true [13,14,55] [] 0 0 (by decide)
  have Xuv:=zp true [21,28,47] [] 0 0 (by decide)
  have Xuw:=zb 11 2 (by decide)
  have Xux:=zp true [21,62] [32] 0 0 (by decide)
  have Xuy:=zp true [13,31,55] [] 0 0 (by decide)
  have Xuz:=zp true [25,55,61] [] 0 0 (by decide)
  have XuA:=zp true [31,41,55] [] 0 0 (by decide)
  have XuB:=zp true [11,14,25] [] 0 0 (by decide)
  have XuC:=zp true [14,47,55] [] 0 0 (by decide)
  have XuD:=zp true [47,61,62] [] 0 0 (by decide)
  have XuE:=zb 47 4 (by decide)
  have XuF:=zp true [11,31,55] [] 0 0 (by decide)
  have XuG:=zb 0 0 (by decide)
  have XuH:=zb 61 2 (by decide)
  have XuI:=zp true [13,21,55] [] 0 0 (by decide)
  have XuJ:=zp true [21,41,47] [] 0 0 (by decide)
  have XuK:=zb 14 0 (by decide)
  have XuL:=zp true [25,47] [32] 0 1 (by decide)
  have XuM:=zp true [13,37,55] [] 0 0 (by decide)
  have XuN:=zp true [28,35,47] [] 0 0 (by decide)
  have XuO:=zp true [35,37,55] [] 0 0 (by decide)
  have XuP:=zb 38 0 (by decide)
  have XuQ:=zp true [11,19,55] [] 0 0 (by decide)
  have XuR:=zp true [19,25,35] [] 0 0 (by decide)
  have XuS:=zp false [15,18,29] [] 0 0 (by decide)
  have XuT:=zc 9 (by decide)
  have XuU:=zp true [11,35,62] [] 0 0 (by decide)
  have XuV:=zp true [19,41,47] [] 0 0 (by decide)
  have XuW:=zb 3 0 (by decide)
  have XuX:=zb 62 2 (by decide)
  have XuY:=zp true [13,25,62] [] 0 0 (by decide)
  have XuZ:=zp true [25,28,55] [] 0 0 (by decide)
  have Xva:=zb 14 5 (by decide)
  have Xvb:=zp true [41,47] [16] 0 0 (by decide)
  have Xvc:=zp true [13,47,55] [] 0 0 (by decide)
  have Xvd:=zp true [28,41,62] [] 0 0 (by decide)
  have Xve:=zp true [37,47,55] [] 0 0 (by decide)
  have Xvf:=zb 41 3 (by decide)
  have Xvg:=zp true [11,25,28] [] 0 0 (by decide)
  have Xvh:=zp false [15,29,51] [] 0 0 (by decide)
  have Xvi:=zb 59 2 (by decide)
  have Xvj:=zp true [11,47,55] [] 0 0 (by decide)
  have Xvk:=zp true [19,47,61] [] 0 0 (by decide)
  have Xvl:=zb 9 0 (by decide)
  have Xvm:=zp true [11,61] [16] 0 0 (by decide)
  have Xvn:=zp true [13,28,47] [] 0 0 (by decide)
  have Xvo:=zp true [25,35,62] [] 0 0 (by decide)
  have Xvp:=zb 28 0 (by decide)
  have Xvq:=zp true [61,62] [16] 0 0 (by decide)
  have Xvr:=zp true [14,21,28] [] 0 0 (by decide)
  have Xvs:=zp true [28,55,61] [] 0 0 (by decide)
  have Xvt:=zp true [31,37,55] [] 0 0 (by decide)
  have Xvu:=zb 31 2 (by decide)
  have Xvv:=zp true [11,13,41] [] 0 0 (by decide)
  have Xvw:=zp true [14,37,55] [] 0 0 (by decide)
  have Xvx:=zp true [41,55,62] [] 0 0 (by decide)
  have Xvy:=zb 47 0 (by decide)
  have Xvz:=zp true [11,28,55] [] 0 0 (by decide)
  have XvA:=zp true [19,31,62] [] 0 0 (by decide)
  have XvB:=zl 63 1 [62,61,59,47,31] (by decide)
  have XvC:=zp false [29,33,63] [] 0 0 (by decide)
  have XvD:=zb 61 0 (by decide)
  have XvE:=zp true [13,19,35] [] 0 0 (by decide)
  have XvF:=zp true [21,28,55] [] 0 0 (by decide)
  have XvG:=zb 13 0 (by decide)
  have XvH:=zp true [25,47] [16] 0 0 (by decide)
  have XvI:=zp true [13,35,41] [] 0 0 (by decide)
  have XvJ:=zp true [25,55,62] [] 0 0 (by decide)
  have XvK:=zp true [31,47,55] [] 0 0 (by decide)
  have XvL:=zb 35 1 (by decide)
  have XvM:=zp true [11,14,55] [] 0 0 (by decide)
  have XvN:=zp true [14,55,61] [] 0 0 (by decide)
  have XvO:=zp true [55,61,62] [] 0 0 (by decide)
  have XvP:=zc 10 (by decide)
  have XvQ:=zb 0 1 (by decide)
  have XvR:=zb 62 0 (by decide)
  have XvS:=zp true [13,25,37] [] 0 0 (by decide)
  have XvT:=zp true [21,55,62] [] 0 0 (by decide)
  have XvU:=zb 14 1 (by decide)
  have XvV:=zp true [25,62] [16] 0 0 (by decide)
  have XvW:=zp true [13,37,62] [] 0 0 (by decide)
  have XvX:=zp true [28,35,55] [] 0 0 (by decide)
  have XvY:=zp true [35,47,55] [] 0 0 (by decide)
  have XvZ:=zb 38 3 (by decide)
  have Xwa:=zp true [11,19,61] [] 0 0 (by decide)
  have Xwb:=zp true [19,25,47] [] 0 0 (by decide)
  have Xwc:=zp false [15,18,63] [] 0 0 (by decide)
  have Xwd:=zp true [11,37,55] [] 0 0 (by decide)
  have Xwe:=zp true [19,41,55] [] 0 0 (by decide)
  have Xwf:=zb 3 1 (by decide)
  have Xwg:=zb 62 3 (by decide)
  have Xwh:=zp true [13,28,35] [] 0 0 (by decide)
  have Xwi:=zp true [25,31,55] [] 0 0 (by decide)
  have Xwj:=zb 18 0 (by decide)
  have Xwk:=zp true [41,47] [32] 0 0 (by decide)
  have Xwl:=zp true [13,55,61] [] 0 0 (by decide)
  have Xwm:=zp true [28,47,55] [] 0 0 (by decide)
  have Xwn:=zp true [37,47,61] [] 0 0 (by decide)
  have Xwo:=zb 42 2 (by decide)
  have Xwp:=zp true [11,25,35] [] 0 0 (by decide)
  have Xwq:=zp true [19,28,47] [] 0 0 (by decide)
  have Xwr:=zp false [15,29,57] [] 0 0 (by decide)
  have Xws:=zc 8 (by decide)
  have Xwt:=zp true [11,55,61] [] 0 0 (by decide)
  have Xwu:=zp true [19,55,62] [] 0 0 (by decide)
  have Xwv:=zb 9 2 (by decide)
  have Xww:=zp true [11,61] [32] 0 0 (by decide)
  have Xwx:=zp true [13,28,55] [] 0 0 (by decide)
  have Xwy:=zp true [25,41,55] [] 0 0 (by decide)
  have Xwz:=zb 28 1 (by decide)
  have XwA:=zp true [61,62] [32] 0 0 (by decide)
  have XwB:=zp true [14,21,55] [] 0 0 (by decide)
  have XwC:=zp true [28,55,62] [] 0 0 (by decide)
  have XwD:=zp true [31,38,55] [] 0 0 (by decide)
  have XwE:=zb 31 4 (by decide)
  have XwF:=zp true [11,13,55] [] 0 0 (by decide)
  have XwG:=zp true [14,38,55] [] 0 0 (by decide)
  have XwH:=zp true [41,61,62] [] 0 0 (by decide)
  have XwI:=zb 47 1 (by decide)
  have XwJ:=zp true [11,28,61] [] 0 0 (by decide)
  have XwK:=zp true [19,35,37] [] 0 0 (by decide)
  have XwL:=zl 63 1 [62,59,55,47,31] (by decide)
  have XwM:=zb 61 1 (by decide)
  have XwN:=zp true [13,19,55] [] 0 0 (by decide)
  have XwO:=zp true [21,31,55] [] 0 0 (by decide)
  have XwP:=zb 13 1 (by decide)
  have XwQ:=zp true [25,47] [16] 1 0 (by decide)
  have XwR:=zp true [13,35,55] [] 0 0 (by decide)
  have XwS:=zp true [28,31,55] [] 0 0 (by decide)
  have XwT:=zp true [31,55,61] [] 0 0 (by decide)
  have XwU:=zb 35 2 (by decide)
  have XwV:=zp true [11,19,28] [] 0 0 (by decide)
  have XwW:=zp true [14,55,62] [] 0 0 (by decide)
  have XwX:=zp false [15,63] [40] 0 0 (by decide)
  have XwY:=zb 47 5 (by decide)
  have XwZ:=zp true [19,35,62] [] 0 0 (by decide)
  have Xxa:=zb 0 2 (by decide)
  have Xxb:=zc 6 (by decide)
  have Xxc:=zp true [13,25,41] [] 0 0 (by decide)
  have Xxd:=zb 14 2 (by decide)
  have Xxe:=zp true [25,62] [32] 0 0 (by decide)
  have Xxf:=zp true [13,41,55] [] 0 0 (by decide)
  have Xxg:=zp true [28,35,62] [] 0 0 (by decide)
  have Xxh:=zb 41 1 (by decide)
  have Xxi:=zp true [11,19,62] [] 0 0 (by decide)
  have Xxj:=zp true [19,25,55] [] 0 0 (by decide)
  have Xxk:=zp false [15,27,29] [] 0 0 (by decide)
  have Xxl:=zb 59 0 (by decide)
  have Xxm:=zp true [11,38,55] [] 0 0 (by decide)
  have Xxn:=zp true [19,41,61] [] 0 0 (by decide)
  have Xxo:=zb 5 2 (by decide)
  have Xxp:=zb 62 4 (by decide)
  have Xxq:=zp true [13,28,37] [] 0 0 (by decide)
  have Xxr:=zb 18 4 (by decide)
  have Xxs:=zp true [47,61] [16] 0 0 (by decide)
  have Xxt:=zp true [13,55,62] [] 0 0 (by decide)
  have Xxu:=zp true [28,47,61] [] 0 0 (by decide)
  have Xxv:=zp true [41,47,55] [] 0 0 (by decide)
  have Xxw:=zb 44 0 (by decide)
  have Xxx:=zp true [11,25,55] [] 0 0 (by decide)
  have Xxy:=zp true [19,28,55] [] 0 0 (by decide)
  have Xxz:=zp false [15,29,63] [] 0 0 (by decide)
  have XxA:=zb 59 3 (by decide)
  have XxB:=zp true [11,55,62] [] 0 0 (by decide)
  have XxC:=zp true [19,61,62] [] 0 0 (by decide)
  have XxD:=zb 11 0 (by decide)
  have XxE:=zp true [19,47] [16] 0 0 (by decide)
  have XxF:=zp true [13,28,62] [] 0 0 (by decide)
  have XxG:=zp true [25,47,55] [] 0 0 (by decide)
  have XxH:=zb 28 4 (by decide)
  have XxI:=zp true [11,13,25] [] 0 0 (by decide)
  have XxJ:=zp true [14,25,55] [] 0 0 (by decide)
  have XxK:=zp true [28,61,62] [] 0 0 (by decide)
  have XxP:=zs 1 (by decide)
  have Xyb:=zc 5 (by decide)
  have Xyc:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xyl:=zc 3 (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u8 := (R u72 (zs 7 (by decide)) 72)
  have u23 := (R u87 (zs 22 (by decide)) 87)
  have u27 := (R u91 (zs 26 (by decide)) 91)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xaa:=bk45.1.1.2.1.1
  have Xac:=bk107.2.1.1.2.2.1
  have Xad:=bk65.1.2.2.2.1.2
  have Xaf:=bk45.2.1.2.2.1
  have Xai:=bk107.2.2.1.2.1.2
  have Xal:=bk107.2.1.1.1.2.2
  have Xam:=bk113.2.1.1.1.1
  have Xap:=bk45.1.2.1.2.2.2
  have Xas:=bk45.2.1.2.1.1
  have Xat:=bk1.2.2.2.2.2.1
  have Xaz:=bk43.2.1.2.2.1.1
  have XaD:=bk109.2.1.1.1.1
  have XaG:=bk109.2.2.1.1.2
  have XaJ:=bk43.1.2.2.1.1
  have XaK:=bk113.1.1.1.2.1
  have XaN:=bk43.2.1.2.2.1.2
  have XaQ:=bk45.1.1.2.2.1
  have XaR:=bk45.2.2.1.1.2.1
  have XaT:=bk43.1.2.1.1.2.1
  have XaU:=bk43.2.2.1.2.1.2
  have XaY:=bk49.1.2.2.1.1
  have Xbb:=bk107.2.1.2.1.2.1
  have Xbc:=bk113.2.2.2.2.1.1
  have Xbd:=bk45.1.1.1.2.2.2
  have Xbe:=bk43.1.1.2.1.2.2
  have Xbf:=bk45.2.1.1.1.1
  have Xbi:=bk45.2.1.2.2.2.1
  have Xbm:=bk43.1.1.1.1.1
  have Xbo:=bk107.2.1.1.2.1.2
  have Xbp:=bk113.1.2.1.2.1
  have Xbs:=bk45.2.1.1.2.2.2
  have Xbv:=bk45.2.2.1.2.1
  have XbC:=bk43.2.1.2.1.1
  have XbG:=bk109.1.2.1.2.1
  have XbJ:=bk109.2.1.2.2.1
  have XbM:=bk43.1.2.1.2.2.2
  have XbN:=bk113.1.1.1.2.2.2
  have XbP:=bk1.2.1.2.2.1.2
  have XbQ:=bk43.2.1.1.2.2.2
  have XbT:=bk109.1.1.2.1.2
  have XbU:=bk45.2.2.1.1.1
  have XbW:=bk107.1.2.1.1.2.1
  have XbX:=bk43.2.2.1.1.2.2
  have Xca:=bk107.1.2.2.2.1.2
  have Xcb:=bk113.1.2.2.1.2.1
  have Xce:=bk107.2.1.2.1.1
  have Xcg:=bk45.1.1.1.2.2.1
  have Xch:=bk107.1.1.2.2.1.1
  have Xci:=bk45.1.2.2.1.2.2
  have Xcl:=bk45.2.1.2.1.2.2
  have Xcp:=bk43.1.1.2.1.1
  have Xcr:=bk43.2.1.2.1.2.2
  have Xcs:=bk49.2.1.2.1.2.1
  have Xcy:=bk109.2.2.1.1.1
  have XcB:=bk43.2.1.1.1.1
  have XcF:=bk43.2.1.2.2.2.1
  have XcM:=bk109.2.1.2.2.2.1
  have XcP:=bk43.1.2.1.2.2.1
  have XcQ:=bk113.1.2.1.1.2.1
  have XcS:=bk65.2.1.2.2.1.1
  have XcT:=bk43.2.2.1.1.1
  have XcV:=bk1.1.2.2.2.2.1
  have XcX:=bk45.2.2.1.1.2.2
  have Xda:=bk43.2.2.1.2.1.1
  have Xdd:=bk107.2.1.1.1.1
  have Xde:=bk113.1.2.1.2.2.1
  have Xdf:=bk45.1.1.1.1.1
  have Xdh:=bk107.2.1.2.2.2.1
  have Xdl:=bk45.1.2.2.1.2.1
  have Xdo:=bk45.2.1.2.1.2.1
  have Xdt:=bk43.1.1.1.2.1.2
  have Xdv:=bk43.2.1.2.1.2.1
  have Xdz:=bk109.1.2.2.2.1
  have XdC:=bk109.2.1.2.2.2.2
  have XdF:=bk43.1.2.2.2.1.1
  have XdJ:=bk43.2.1.2.2.2.2
  have XdK:=bk49.2.1.2.2.1
  have XdQ:=bk109.2.1.2.1.2
  have XdT:=bk43.2.1.1.2.1.2
  have XdW:=bk65.2.1.2.2.1.2
  have XdX:=bk107.2.1.2.1.2.2
  have XdZ:=bk1.1.2.2.2.2.2
  have Xeb:=bk45.2.1.2.2.2.2
  have Xee:=bk43.2.2.1.1.2.1
  have Xeh:=bk107.1.2.2.2.1.1
  have Xei:=bk113.1.2.2.2.2.1
  have Xej:=bk45.1.1.1.1.2.1
  have Xel:=bk107.2.1.2.2.1.2
  have Xep:=bk1.2.2.1.2.1.2
  have Xeq:=bk65.2.2.1.2.1.1
  have Xev:=bk1.2.2.2.1.1
  have XeB:=bk65.2.2.1.1.2.1
  have XeG:=bk65.2.2.1.1.2.2
  have XeL:=bk1.1.1.1.1.2.1
  have XeN:=bk45.2.2.2.2.1.1
  have XeP:=bk1.1.2.1.2.2.1
  have XeR:=bk45.2.2.2.2.1.2
  have XeS:=bk65.1.2.1.1.2.1
  have XeZ:=bk45.2.2.2.1.1
  have Xfa:=bk1.1.2.2.1.2.1
  have Xfc:=bk45.2.2.1.2.2.1
  have Xfd:=bk1.2.1.2.1.2.2
  have Xfk:=bk45.2.2.2.2.2.2
  have Xfl:=bk65.1.2.1.2.2.2
  have Xfn:=bk109.2.2.2.1.2.1
  have Xfo:=bk1.2.1.2.1.1
  have Xft:=bk1.1.2.1.2.1.2
  have Xfv:=bk45.2.2.2.2.2.1
  have Xfw:=bk65.1.2.2.1.2.2
  have Xfx:=bk43.2.2.2.2.1.2
  have Xfy:=bk109.2.2.2.1.1
  have XfK:=bk107.1.1.2.2.2.2
  have XfL:=bk49.1.2.2.1.2.2
  have XfT:=bk1.2.2.1.2.2.2
  have Xgb:=bk107.2.1.1.1.2.1
  have Xgl:=bk113.1.1.2.1.2.2
  have Xgo:=bk109.1.1.1.2.2.2
  have Xgq:=bk109.1.2.2.2.2.2
  have Xgv:=bk49.1.2.1.1.2.2
  have Xgy:=bk107.1.1.1.1.2.1
  have XgA:=bk43.2.1.1.1.2.1
  have XgC:=bk65.1.2.2.2.2.1
  have XgD:=bk107.2.2.1.1.2.2
  have XgE:=bk65.2.2.1.2.1.2
  have XgH:=bk113.2.1.2.2.1
  have XgP:=bk49.1.1.1.1.2.2
  have XgZ:=bk113.1.2.1.1.1
  have Xhc:=bk113.2.2.1.1.1
  have Xhf:=bk109.1.2.2.1.2
  have Xhp:=bk107.1.1.1.2.1.2
  have Xht:=bk65.2.2.1.2.2.1
  have Xhw:=bk113.2.1.1.1.2.2
  have XhB:=bk109.2.2.2.2.1
  have XhE:=bk49.1.1.2.1.2.2
  have XhH:=bk109.1.1.2.2.1
  have XhL:=bk45.1.1.1.1.2.2
  have XhR:=bk113.2.1.2.2.2.2
  have XhU:=bk43.2.2.2.1.2.2
  have XhV:=bk109.1.2.2.1.1
  have Xif:=bk45.2.2.2.1.2.1
  have Xij:=bk65.2.2.1.1.1
  have Xil:=bk65.2.2.2.2.2.2
  have Xiq:=bk113.1.1.1.2.2.1
  have Xiu:=bk49.2.2.1.1.2.1
  have Xiy:=bk45.1.2.1.2.2.1
  have XiB:=bk43.1.1.2.2.1.1
  have XiJ:=bk109.2.1.2.1.1
  have XiP:=bk107.1.1.2.2.2.1
  have XiQ:=bk49.1.2.2.1.2.1
  have XiV:=bk43.1.2.2.1.2.1
  have Xja:=bk49.2.1.1.2.2.2
  have Xjg:=bk107.1.2.1.2.2.2
  have Xji:=bk1.2.1.2.2.1.1
  have Xjp:=bk65.2.1.1.2.1.2
  have Xjs:=bk113.1.1.2.2.1
  have Xjw:=bk113.2.2.1.2.1
  have Xjz:=bk109.1.1.1.2.2.1
  have XjA:=bk109.1.2.2.2.2.1
  have XjG:=bk113.1.2.2.1.1
  have XjL:=bk65.1.2.2.2.2.2
  have XjM:=bk107.2.2.1.2.1.1
  have XjP:=bk113.2.1.2.1.2.1
  have XjX:=bk109.2.2.1.2.2.2
  have XjZ:=bk65.2.1.2.2.2.1
  have Xka:=bk49.1.1.1.2.1
  have Xkc:=bk45.1.1.2.2.2.1
  have Xkj:=bk113.1.1.2.2.2.2
  have Xkn:=bk113.2.2.2.1.1
  have Xks:=bk109.2.1.1.2.1
  have XkD:=bk107.1.2.2.2.2.1
  have XkG:=bk65.2.2.1.2.2.2
  have XkJ:=bk113.2.1.1.2.2.2
  have XkL:=bk113.2.2.2.1.2.1
  have XkO:=bk109.2.2.1.2.2.1
  have XkQ:=bk49.1.1.2.2.2.2
  have Xlc:=bk113.2.1.2.2.2.1
  have Xlf:=bk43.2.2.2.1.1
  have Xli:=bk109.1.2.1.2.2.1
  have Xlp:=bk113.1.2.2.2.2.2
  have XlB:=bk65.2.2.2.2.1.2
  have XlM:=bk49.2.2.1.1.1
  have XlN:=bk107.1.2.1.1.2.2
  have XlO:=bk109.1.1.1.2.1
  have XlP:=bk45.1.2.1.2.1
  have XlS:=bk107.1.1.2.1.2.2
  have XlT:=bk49.1.2.1.2.2.1
  have XlY:=bk43.1.1.1.2.1.1
  have Xma:=bk43.1.2.2.2.2.1
  have Xmb:=bk107.2.2.2.2.2.2
  have Xmh:=bk107.1.2.1.1.1
  have Xmi:=bk49.1.2.2.2.2.2
  have Xmn:=bk107.1.1.1.2.1.1
  have Xmp:=bk43.1.2.2.1.2.2
  have Xmq:=bk1.2.1.1.1.1
  have Xms:=bk1.2.1.2.2.2.2
  have Xmv:=bk49.2.1.1.1.2.1
  have XmB:=bk107.1.2.1.2.2.1
  have XmC:=bk109.2.2.2.1.2.2
  have XmL:=bk65.2.1.1.2.2.1
  have XmO:=bk113.1.1.2.1.2.1
  have XmS:=bk113.2.2.1.1.2.2
  have Xne:=bk107.1.1.2.1.1
  have Xnh:=bk65.2.1.1.1.1
  have Xnj:=bk107.2.2.1.1.2.1
  have Xnm:=bk113.2.1.2.1.1
  have Xns:=bk109.2.2.2.2.2.2
  have Xnu:=bk49.1.1.1.2.2.1
  have Xnx:=bk45.1.2.1.1.1
  have XnJ:=bk113.1.1.2.2.2.1
  have XnN:=bk113.2.2.1.2.2.2
  have XnR:=bk43.2.2.2.2.1.1
  have XnT:=bk109.2.1.1.2.2.2
  have XnY:=bk113.1.2.2.2.1
  have Xof:=bk107.1.2.2.2.2.2
  have Xoj:=bk65.2.2.2.1.1
  have Xom:=bk113.2.1.1.1.2.1
  have Xon:=bk1.2.2.2.2.1.2
  have Xot:=bk109.2.2.1.2.1
  have Xoy:=bk109.1.1.2.2.2.2
  have XoM:=bk43.2.2.2.2.2.2
  have Xpc:=bk65.2.2.2.2.1.1
  have Xph:=bk43.2.1.1.2.2.1
  have Xpl:=bk113.1.1.1.1.2.2
  have Xpp:=bk49.2.1.2.2.2.2
  have Xpr:=bk107.1.2.1.2.1.1
  have Xpt:=bk109.1.1.1.1.2
  have Xpy:=bk107.1.1.2.2.1.2
  have Xpz:=bk49.1.2.1.2.1
  have XpF:=bk43.1.2.2.2.1.2
  have XpN:=bk49.1.2.2.2.2.1
  have XpS:=bk107.1.1.1.1.1
  have XpU:=bk1.2.2.1.1.1
  have XpX:=bk113.2.1.2.1.2.2
  have Xql:=bk65.2.1.1.1.2.2
  have Xqo:=bk113.1.1.2.1.1
  have Xqr:=bk113.2.2.1.1.2.1
  have XqB:=bk113.1.2.1.2.2.2
  have XqM:=bk113.2.1.1.2.1
  have XqP:=bk49.2.2.2.1.1
  have XqS:=bk109.2.2.2.2.2.1
  have XqU:=bk49.1.1.2.1.2.1
  have XqX:=bk109.1.1.2.1.1
  have Xra:=bk45.1.2.2.2.1
  have Xre:=bk113.1.2.1.1.2.2
  have Xri:=bk113.2.2.1.2.2.1
  have Xrn:=bk109.2.1.1.1.2
  have Xrs:=bk113.1.2.2.1.2.2
  have Xry:=bk45.2.2.2.1.2.2
  have XrC:=bk65.2.1.2.2.2.2
  have XrG:=bk65.2.2.2.2.2.1
  have XrQ:=bk49.2.2.1.1.2.2
  have XrX:=bk49.1.2.1.2.2.2
  have Xse:=bk107.2.2.2.1.1
  have Xsg:=bk109.1.2.1.1.2
  have Xsi:=bk1.1.2.2.2.1.2
  have Xsk:=bk1.2.2.1.1.2.2
  have Xst:=bk107.2.1.1.2.1.1
  have XsH:=bk113.1.1.1.1.2.1
  have XsK:=bk49.2.2.1.2.1
  have XsN:=bk107.1.2.1.2.1.2
  have XsP:=bk109.1.1.1.1.1
  have XsU:=bk49.1.2.2.2.1
  have XsY:=bk43.1.1.1.1.2.1
  by_cases h95 : (∃ i, (z i).2.val=30 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
    have u31 := (R u95 (zs 30 (by decide)) 95)
    have u96 := (R u95 (R u91 (R u87 (zu 30 1 [31,26,22] (by decide)) 87) 91) 95)
    have u93 := (R u95 (R u91 (R u87 (zu 30 1 [28,26,22] (by decide)) 87) 91) 95)
    have u79 := (R u95 (R u91 (R u87 (zu 30 1 [26,22,14] (by decide)) 87) 91) 95)
    have u127 := (R u95 (R u91 (R u87 (zu 30 1 [26,22,62] (by decide)) 87) 91) 95)
    have good : Claims4 f s10443 := ⟨⟨⟨⟨⟨XeL,(R u60 XeM 60),(R Xtc u96 96),XeL⟩,⟨Xaa,Xtd,Xaa,Xaa⟩,⟨Xab,(R (R Xte u78 78) u93 93),Xab,Xab⟩,⟨Xac,(R (R (R (R Xtf u56 56) u79 79) u93 93) u120 120),Xac,Xac⟩⟩,⟨⟨(R u72 Xen 72),XeN,Xtg,(R u72 Xen 72)⟩,⟨(R u113 Xad 113),Xth,(R u113 Xad 113),(R u113 Xad 113)⟩,⟨Xae,(R Xti u127 127),Xae,Xae⟩,⟨Xaf,(R Xtj u93 93),Xaf,Xaf⟩⟩,⟨⟨(R u72 Xeo 72),(R (R XeO u31 31) u64 64),(R (R Xtk u16 16) u64 64),(R u72 Xeo 72)⟩,⟨(R u87 Xag 87),XfD,(R u87 Xag 87),(R u87 Xag 87)⟩,⟨Xah,(R Xtl u127 127),Xah,Xah⟩,⟨(R u109 Xai 109),(R (R Xtm u56 56) u120 120),(R u109 Xai 109),(R u109 Xai 109)⟩⟩,⟨⟨Xaj,Xtn,Xaj,Xaj⟩,⟨(R u91 Xak 91),Xto,(R u91 Xak 91),(R u91 Xak 91)⟩,⟨Xal,(R (R Xtp u78 78) u96 96),Xal,Xal⟩,⟨Xam,Xtq,Xam,Xam⟩⟩⟩,⟨⟨⟨XeP,(R XeQ u124 124),(R (R Xtr u96 96) u127 127),XeP⟩,⟨(R Xan u16 16),Xts,(R Xan u16 16),(R Xan u16 16)⟩,⟨Xao,(R (R Xtt u78 78) u127 127),Xao,Xao⟩,⟨Xap,(R (R (R Xtu u56 56) u79 79) u120 120),Xap,Xap⟩⟩,⟨⟨Xep,XeR,(R (R (R Xtv u56 56) u120 120) u127 127),Xep⟩,⟨(R (R Xaq u23 23) u27 27),Xtw,(R (R Xaq u23 23) u27 27),(R (R Xaq u23 23) u27 27)⟩,⟨Xar,(R (R Xtx u93 93) u127 127),Xar,Xar⟩,⟨Xas,(zp true [19,35,38] [] 0 0 (by decide)),Xas,Xas⟩⟩,⟨⟨Xat,(R (R (R Xty u96 96) u120 120) u124 124),Xat,Xat⟩,⟨Xau,Xtz,Xau,Xau⟩,⟨Xav,(R XtA u78 78),Xav,Xav⟩,⟨Xaw,(R (R XtB u56 56) u120 120),Xaw,Xaw⟩⟩,⟨⟨(R u107 (R u91 Xax 91) 107),XtC,(R u107 (R u91 Xax 91) 107),(R u107 (R u91 Xax 91) 107)⟩,⟨(R (R Xay u30 30) u31 31),XtD,(R (R Xay u30 30) u31 31),(R (R Xay u30 30) u31 31)⟩,⟨(R u60 Xaz 60),(R (R XtE u78 78) u127 127),(R u60 Xaz 60),(R u60 Xaz 60)⟩,⟨(R u60 XaA 60),(R XtF u93 93),(R u60 XaA 60),(R u60 XaA 60)⟩⟩⟩,⟨⟨⟨XeS,(R u107 (R u91 XeT 91) 107),(R (R (R (R XtG u56 56) u96 96) u120 120) u127 127),XeS⟩,⟨(R (R XaB u16 16) u30 30),XtH,(R (R XaB u16 16) u30 30),(R (R XaB u16 16) u30 30)⟩,⟨XaC,XtI,XaC,XaC⟩,⟨XaD,(R (R XtJ u56 56) u120 120),XaD,XaD⟩⟩,⟨⟨Xeq,(R (R XeU u30 30) u64 64),(R (R (R XtK u16 16) u30 30) u94 94),Xeq⟩,⟨XaE,XtL,XaE,XaE⟩,⟨(R u72 XaF 72),(R (R XtM u56 56) u120 120),(R u72 XaF 72),(R u72 XaF 72)⟩,⟨XaG,(R (R XtN u56 56) u120 120),XaG,XaG⟩⟩,⟨⟨XaH,XtO,XaH,XaH⟩,⟨(R u91 XaI 91),XtP,(R u91 XaI 91),(R u91 XaI 91)⟩,⟨XaJ,(R (R (R XtQ u56 56) u78 78) u120 120),XaJ,XaJ⟩,⟨XaK,(R XtR u93 93),XaK,XaK⟩⟩,⟨⟨XaL,XtS,XaL,XaL⟩,⟨(R (R (R XaM u16 16) u31 31) u64 64),(R (zp true [28,41] [16] 0 0 (by decide)) u93 93),(R (R (R XaM u16 16) u31 31) u64 64),(R (R (R XaM u16 16) u31 31) u64 64)⟩,⟨XaN,(R (R XtT u78 78) u127 127),XaN,XaN⟩,⟨XaO,(R (R (R XtU u56 56) u93 93) u120 120),XaO,XaO⟩⟩⟩,⟨⟨⟨(R Xer u8 8),(R (R u60 XeV 60) u64 64),(R (R (R XtV u56 56) u120 120) u127 127),(R Xer u8 8)⟩,⟨(R u72 XaP 72),XtW,(R u72 XaP 72),(R u72 XaP 72)⟩,⟨XaQ,(R (R XtX u56 56) u120 120),XaQ,XaQ⟩,⟨XaR,(R XtY u127 127),XaR,XaR⟩⟩,⟨⟨(R Xes u8 8),XeW,(R (R XtZ u16 16) u64 64),(R Xes u8 8)⟩,⟨XaS,Xua,XaS,XaS⟩,⟨(R u45 XaT 45),(R (R Xub u56 56) u120 120),(R u45 XaT 45),(R u45 XaT 45)⟩,⟨(R u45 XaU 45),(R (R Xuc u56 56) u120 120),(R u45 XaU 45),(R u45 XaU 45)⟩⟩,⟨⟨XaV,Xud,XaV,XaV⟩,⟨(R u60 XaW 60),Xue,(R u60 XaW 60),(R u60 XaW 60)⟩,⟨(R u43 XaX 43),(R (R Xuf u78 78) u93 93),(R u43 XaX 43),(R u43 XaX 43)⟩,⟨XaY,Xug,XaY,XaY⟩⟩,⟨⟨XaZ,Xuh,XaZ,XaZ⟩,⟨Xba,Xui,Xba,Xba⟩,⟨Xbb,(R (R Xuj u78 78) u127 127),Xbb,Xbb⟩,⟨Xbc,(R (R Xuk u93 93) u127 127),Xbc,Xbc⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XeX 1),(R u60 XeY 60),(R (R (R Xul u56 56) u96 96) u120 120),(R u1 XeX 1)⟩,⟨Xbd,Xum,Xbd,Xbd⟩,⟨Xbe,(R Xun u78 78),Xbe,Xbe⟩,⟨Xbf,(R (R (R (R Xuo u56 56) u79 79) u96 96) u120 120),Xbf,Xbf⟩⟩,⟨⟨(R u72 Xet 72),XeZ,(R (R Xup u56 56) u120 120),(R u72 Xet 72)⟩,⟨Xbg,XfE,Xbg,Xbg⟩,⟨Xbh,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Xbh,Xbh⟩,⟨Xbi,(R (R (R Xuq u56 56) u96 96) u120 120),Xbi,Xbi⟩⟩,⟨⟨(R u72 Xeu 72),(R (R (R (R Xur u96 96) u120 120) u124 124) u127 127),(R (R Xus u16 16) u64 64),(R u72 Xeu 72)⟩,⟨(R u87 (R u72 Xbj 72) 87),Xut,(R u87 (R u72 Xbj 72) 87),(R u87 (R u72 Xbj 72) 87)⟩,⟨Xbk,(R (R (R (R Xuu u56 56) u78 78) u79 79) u120 120),Xbk,Xbk⟩,⟨Xbl,(R Xuv u93 93),Xbl,Xbl⟩⟩,⟨⟨Xbm,Xuw,Xbm,Xbm⟩,⟨Xbn,(R Xux u127 127),Xbn,Xbn⟩,⟨Xbo,(R (R (R (R Xuy u56 56) u78 78) u96 96) u120 120),Xbo,Xbo⟩,⟨Xbp,(R (R Xuz u56 56) u120 120),Xbp,Xbp⟩⟩⟩,⟨⟨⟨Xfa,(R Xfb u124 124),(R (R (R XuA u56 56) u96 96) u120 120),Xfa⟩,⟨(R (R Xbq u16 16) u30 30),XfF,(R (R Xbq u16 16) u30 30),(R (R Xbq u16 16) u30 30)⟩,⟨Xbr,(R XuB u79 79),Xbr,Xbr⟩,⟨Xbs,(R (R (R XuC u56 56) u79 79) u120 120),Xbs,Xbs⟩⟩,⟨⟨Xev,Xfc,(R XuD u127 127),Xev⟩,⟨(R u91 (R u87 Xbt 87) 91),XuE,(R u91 (R u87 Xbt 87) 91),(R u91 (R u87 Xbt 87) 91)⟩,⟨Xbu,(R (R (R XuF u56 56) u96 96) u120 120),Xbu,Xbu⟩,⟨Xbv,(zp true [19,35,41] [] 0 0 (by decide)),Xbv,Xbv⟩⟩,⟨⟨Xbw,XuG,Xbw,Xbw⟩,⟨Xbx,XuH,Xbx,Xbx⟩,⟨Xby,(R (R (R XuI u56 56) u78 78) u120 120),Xby,Xby⟩,⟨Xbz,XuJ,Xbz,Xbz⟩⟩,⟨⟨XbA,XuK,XbA,XbA⟩,⟨(R (R XbB u30 30) u31 31),XuL,(R (R XbB u30 30) u31 31),(R (R XbB u30 30) u31 31)⟩,⟨XbC,(R (R (R XuM u56 56) u78 78) u120 120),XbC,XbC⟩,⟨(R (R XbD u120 120) u124 124),(R XuN u93 93),(R (R XbD u120 120) u124 124),(R (R XbD u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Xfd,(R u107 (R u91 Xfe 91) 107),(R (R XuO u56 56) u120 120),Xfd⟩,⟨(R (R XbE u16 16) u31 31),XuP,(R (R XbE u16 16) u31 31),(R (R XbE u16 16) u31 31)⟩,⟨XbF,(R (R XuQ u56 56) u120 120),XbF,XbF⟩,⟨XbG,XuR,XbG,XbG⟩⟩,⟨⟨Xew,(R (R Xff u30 30) u64 64),(R (R (R XuS u16 16) u30 30) u94 94),Xew⟩,⟨XbH,XuT,XbH,XbH⟩,⟨(R u72 XbI 72),(R XuU u127 127),(R u72 XbI 72),(R u72 XbI 72)⟩,⟨XbJ,XuV,XbJ,XbJ⟩⟩,⟨⟨XbK,XuW,XbK,XbK⟩,⟨XbL,XuX,XbL,XbL⟩,⟨XbM,(R (R XuY u78 78) u127 127),XbM,XbM⟩,⟨XbN,(R (R (R XuZ u56 56) u93 93) u120 120),XbN,XbN⟩⟩,⟨⟨XbO,Xva,XbO,XbO⟩,⟨(R u49 XbP 49),Xvb,(R u49 XbP 49),(R u49 XbP 49)⟩,⟨(R u60 XbQ 60),(R (R (R Xvc u56 56) u78 78) u120 120),(R u60 XbQ 60),(R u60 XbQ 60)⟩,⟨XbR,(R (R Xvd u93 93) u127 127),XbR,XbR⟩⟩⟩,⟨⟨⟨(R Xex u8 8),(R (R u60 Xfg 60) u64 64),(R (R Xve u56 56) u120 120),(R Xex u8 8)⟩,⟨(R (R (R XbS u78 78) u79 79) u96 96),Xvf,(R (R (R XbS u78 78) u79 79) u96 96),(R (R (R XbS u78 78) u79 79) u96 96)⟩,⟨XbT,(R Xvg u93 93),XbT,XbT⟩,⟨XbU,(R (zp true [19,28,35] [] 0 0 (by decide)) u93 93),XbU,XbU⟩⟩,⟨⟨(R Xey u78 78),(R Xfh u94 94),(R (R (R Xvh u16 16) u30 30) u94 94),(R Xey u78 78)⟩,⟨XbV,Xvi,XbV,XbV⟩,⟨(R u109 XbW 109),(R (R Xvj u56 56) u120 120),(R u109 XbW 109),(R u109 XbW 109)⟩,⟨(R u45 XbX 45),Xvk,(R u45 XbX 45),(R u45 XbX 45)⟩⟩,⟨⟨XbY,Xvl,XbY,XbY⟩,⟨(R u60 XbZ 60),Xvm,(R u60 XbZ 60),(R u60 XbZ 60)⟩,⟨Xca,(R (R Xvn u78 78) u93 93),Xca,Xca⟩,⟨Xcb,(R Xvo u127 127),Xcb,Xcb⟩⟩,⟨⟨Xcc,Xvp,Xcc,Xcc⟩,⟨Xcd,(R Xvq u127 127),Xcd,Xcd⟩,⟨Xce,(R (R Xvr u79 79) u93 93),Xce,Xce⟩,⟨Xcf,(R (R (R Xvs u56 56) u93 93) u120 120),Xcf,Xcf⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Xfi 65),(R u60 Xfj 60),(R (R (R Xvt u56 56) u96 96) u120 120),(R u65 Xfi 65)⟩,⟨Xcg,Xvu,Xcg,Xcg⟩,⟨Xch,(R Xvv u78 78),Xch,Xch⟩,⟨Xci,(R (R (R Xvw u56 56) u79 79) u120 120),Xci,Xci⟩⟩,⟨⟨(R u72 Xez 72),Xfk,(R (R (R Xvx u56 56) u120 120) u127 127),(R u72 Xez 72)⟩,⟨Xcj,Xvy,Xcj,Xcj⟩,⟨Xck,(R (R (R Xvz u56 56) u93 93) u120 120),Xck,Xck⟩,⟨Xcl,(R (R XvA u96 96) u127 127),Xcl,Xcl⟩⟩,⟨⟨(R u72 XeA 72),(R (R (R XvB u96 96) u124 124) u127 127),(R (R (R XvC u30 30) u64 64) u94 94),(R u72 XeA 72)⟩,⟨(R u87 (R u72 Xcm 72) 87),XvD,(R u87 (R u72 Xcm 72) 87),(R u87 (R u72 Xcm 72) 87)⟩,⟨Xcn,(R XvE u78 78),Xcn,Xcn⟩,⟨(R Xco u16 16),(R (R (R XvF u56 56) u93 93) u120 120),(R Xco u16 16),(R Xco u16 16)⟩⟩,⟨⟨Xcp,XvG,Xcp,Xcp⟩,⟨(R (R Xcq u30 30) u31 31),XvH,(R (R Xcq u30 30) u31 31),(R (R Xcq u30 30) u31 31)⟩,⟨Xcr,(R XvI u78 78),Xcr,Xcr⟩,⟨Xcs,(R (R (R XvJ u56 56) u120 120) u127 127),Xcs,Xcs⟩⟩⟩,⟨⟨⟨Xfl,(R Xfm u124 124),(R (R (R XvK u56 56) u96 96) u120 120),Xfl⟩,⟨(R (R Xct u16 16) u30 30),XvL,(R (R Xct u16 16) u30 30),(R (R Xct u16 16) u30 30)⟩,⟨Xcu,(R (R (R XvM u56 56) u79 79) u120 120),Xcu,Xcu⟩,⟨(R u45 Xcv 45),(R (R (R XvN u56 56) u79 79) u120 120),(R u45 Xcv 45),(R u45 Xcv 45)⟩⟩,⟨⟨XeB,Xfn,(R (R (R XvO u56 56) u120 120) u127 127),XeB⟩,⟨Xcw,XvP,Xcw,Xcw⟩,⟨Xcx,(zp true [11,35,37] [] 0 0 (by decide)),Xcx,Xcx⟩,⟨Xcy,(zp true [19,35,47] [] 0 0 (by decide)),Xcy,Xcy⟩⟩,⟨⟨Xcz,XvQ,Xcz,Xcz⟩,⟨(R XcA u94 94),XvR,(R XcA u94 94),(R XcA u94 94)⟩,⟨XcB,(R XvS u78 78),XcB,XcB⟩,⟨XcC,(R (R (R XvT u56 56) u120 120) u127 127),XcC,XcC⟩⟩,⟨⟨(R XcD u16 16),XvU,(R XcD u16 16),(R XcD u16 16)⟩,⟨(R (R (R (R XcE u16 16) u30 30) u31 31) u64 64),(R XvV u127 127),(R (R (R (R XcE u16 16) u30 30) u31 31) u64 64),(R (R (R (R XcE u16 16) u30 30) u31 31) u64 64)⟩,⟨XcF,(R (R XvW u78 78) u127 127),XcF,XcF⟩,⟨(R (R XcG u120 120) u124 124),(R (R (R XvX u56 56) u93 93) u120 120),(R (R XcG u120 120) u124 124),(R (R XcG u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Xfo,(R u60 Xfp 60),(R (R XvY u56 56) u120 120),Xfo⟩,⟨(R (R XcH u16 16) u31 31),XvZ,(R (R XcH u16 16) u31 31),(R (R XcH u16 16) u31 31)⟩,⟨XcI,Xwa,XcI,XcI⟩,⟨(R u109 XcJ 109),Xwb,(R u109 XcJ 109),(R u109 XcJ 109)⟩⟩,⟨⟨XeC,(R (R Xfq u30 30) u64 64),(R (R Xwc u16 16) u64 64),XeC⟩,⟨(R XcK u23 23),XfG,(R XcK u23 23),(R XcK u23 23)⟩,⟨(R u72 XcL 72),(R (R Xwd u56 56) u120 120),(R u72 XcL 72),(R u72 XcL 72)⟩,⟨XcM,(R (R Xwe u56 56) u120 120),XcM,XcM⟩⟩,⟨⟨XcN,Xwf,XcN,XcN⟩,⟨(R u60 XcO 60),Xwg,(R u60 XcO 60),(R u60 XcO 60)⟩,⟨XcP,(R (R Xwh u78 78) u93 93),XcP,XcP⟩,⟨XcQ,(R (R (R Xwi u56 56) u96 96) u120 120),XcQ,XcQ⟩⟩,⟨⟨XcR,Xwj,XcR,XcR⟩,⟨(R u113 XcS 113),Xwk,(R u113 XcS 113),(R u113 XcS 113)⟩,⟨(R u60 XcT 60),(R (R (R Xwl u56 56) u78 78) u120 120),(R u60 XcT 60),(R u60 XcT 60)⟩,⟨XcU,(R (R (R Xwm u56 56) u93 93) u120 120),XcU,XcU⟩⟩⟩,⟨⟨⟨(R XeD u8 8),(R (R u60 Xfr 60) u64 64),Xwn,(R XeD u8 8)⟩,⟨(R u49 XcV 49),Xwo,(R u49 XcV 49),(R u49 XcV 49)⟩,⟨XcW,Xwp,XcW,XcW⟩,⟨XcX,(R Xwq u93 93),XcX,XcX⟩⟩,⟨⟨XeE,(R (R Xfs u31 31) u64 64),(R (R (R Xwr u16 16) u30 30) u94 94),XeE⟩,⟨(R u87 XcY 87),Xws,(R u87 XcY 87),(R u87 XcY 87)⟩,⟨XcZ,(R (R Xwt u56 56) u120 120),XcZ,XcZ⟩,⟨(R u45 Xda 45),(R (R (R Xwu u56 56) u120 120) u127 127),(R u45 Xda 45),(R u45 Xda 45)⟩⟩,⟨⟨Xdb,Xwv,Xdb,Xdb⟩,⟨(R u91 Xdc 91),Xww,(R u91 Xdc 91),(R u91 Xdc 91)⟩,⟨Xdd,(R (R (R (R Xwx u56 56) u78 78) u93 93) u120 120),Xdd,Xdd⟩,⟨Xde,(R (R Xwy u56 56) u120 120),Xde,Xde⟩⟩,⟨⟨Xdf,Xwz,Xdf,Xdf⟩,⟨Xdg,(R XwA u127 127),Xdg,Xdg⟩,⟨Xdh,(R (R (R XwB u56 56) u79 79) u120 120),Xdh,Xdh⟩,⟨(R u60 Xdi 60),(R (R (R (R XwC u56 56) u93 93) u120 120) u127 127),(R u60 Xdi 60),(R u60 Xdi 60)⟩⟩⟩⟩,⟨⟨⟨⟨Xft,Xfu,(R (R (R XwD u56 56) u96 96) u120 120),Xft⟩,⟨(R (R Xdj u16 16) u30 30),XwE,(R (R Xdj u16 16) u30 30),(R (R Xdj u16 16) u30 30)⟩,⟨Xdk,(R (R (R XwF u56 56) u78 78) u120 120),Xdk,Xdk⟩,⟨Xdl,(R (R (R XwG u56 56) u79 79) u120 120),Xdl,Xdl⟩⟩,⟨⟨XeF,Xfv,(R XwH u127 127),XeF⟩,⟨Xdm,XwI,Xdm,Xdm⟩,⟨Xdn,(R XwJ u93 93),Xdn,Xdn⟩,⟨Xdo,XwK,Xdo,Xdo⟩⟩,⟨⟨(R u72 Xdp 72),(R (R (R (R XwL u96 96) u120 120) u124 124) u127 127),(R u72 Xdp 72),(R u72 Xdp 72)⟩,⟨Xdq,XwM,Xdq,Xdq⟩,⟨Xdr,(R (R (R XwN u56 56) u78 78) u120 120),Xdr,Xdr⟩,⟨(R (R Xds u16 16) u64 64),(R (R (R XwO u56 56) u96 96) u120 120),(R (R Xds u16 16) u64 64),(R (R Xds u16 16) u64 64)⟩⟩,⟨⟨Xdt,XwP,Xdt,Xdt⟩,⟨(R (R Xdu u30 30) u31 31),XwQ,(R (R Xdu u30 30) u31 31),(R (R Xdu u30 30) u31 31)⟩,⟨Xdv,(R (R (R XwR u56 56) u78 78) u120 120),Xdv,Xdv⟩,⟨Xdw,(R (R (R (R XwS u56 56) u93 93) u96 96) u120 120),Xdw,Xdw⟩⟩⟩,⟨⟨⟨Xfw,(R u60 Xfx 60),(R (R (R XwT u56 56) u96 96) u120 120),Xfw⟩,⟨(R Xdx u30 30),XwU,(R Xdx u30 30),(R Xdx u30 30)⟩,⟨Xdy,(R XwV u93 93),Xdy,Xdy⟩,⟨Xdz,(R (R (R (R XwW u56 56) u79 79) u120 120) u127 127),Xdz,Xdz⟩⟩,⟨⟨XeG,Xfy,(R (R XwX u16 16) u64 64),XeG⟩,⟨XdA,XwY,XdA,XdA⟩,⟨XdB,(zp true [11,35,38] [] 0 0 (by decide)),XdB,XdB⟩,⟨XdC,(R XwZ u127 127),XdC,XdC⟩⟩,⟨⟨XdD,Xxa,XdD,XdD⟩,⟨(R XdE u94 94),Xxb,(R XdE u94 94),(R XdE u94 94)⟩,⟨XdF,(R Xxc u78 78),XdF,XdF⟩,⟨(R u49 XdG 49),(R (zp true [25,28,35] [] 0 0 (by decide)) u93 93),(R u49 XdG 49),(R u49 XdG 49)⟩⟩,⟨⟨(R XdH u16 16),Xxd,(R XdH u16 16),(R XdH u16 16)⟩,⟨(R (R (R (R XdI u16 16) u30 30) u31 31) u64 64),(R Xxe u127 127),(R (R (R (R XdI u16 16) u30 30) u31 31) u64 64),(R (R (R (R XdI u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u60 XdJ 60),(R (R (R Xxf u56 56) u78 78) u120 120),(R u60 XdJ 60),(R u60 XdJ 60)⟩,⟨XdK,(R (R Xxg u93 93) u127 127),XdK,XdK⟩⟩⟩,⟨⟨⟨XeH,(R (R u60 Xfz 60) u64 64),(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),XeH⟩,⟨(R (R XdL u16 16) u31 31),Xxh,(R (R XdL u16 16) u31 31),(R (R XdL u16 16) u31 31)⟩,⟨XdM,(R Xxi u127 127),XdM,XdM⟩,⟨XdN,(R (R Xxj u56 56) u120 120),XdN,XdN⟩⟩,⟨⟨XeI,(R (R XfA u30 30) u64 64),(R (R (R Xxk u16 16) u30 30) u94 94),XeI⟩,⟨XdO,Xxl,XdO,XdO⟩,⟨(R u72 XdP 72),(R (R Xxm u56 56) u120 120),(R u72 XdP 72),(R u72 XdP 72)⟩,⟨XdQ,Xxn,XdQ,XdQ⟩⟩,⟨⟨XdR,Xxo,XdR,XdR⟩,⟨(R u60 XdS 60),Xxp,(R u60 XdS 60),(R u60 XdS 60)⟩,⟨XdT,(R (R Xxq u78 78) u93 93),XdT,XdT⟩,⟨(R u113 XdU 113),(zp true [25,35,41] [] 0 0 (by decide)),(R u113 XdU 113),(R u113 XdU 113)⟩⟩,⟨⟨XdV,Xxr,XdV,XdV⟩,⟨(R u113 XdW 113),Xxs,(R u113 XdW 113),(R u113 XdW 113)⟩,⟨XdX,(R (R (R (R Xxt u56 56) u78 78) u120 120) u127 127),XdX,XdX⟩,⟨XdY,(R Xxu u93 93),XdY,XdY⟩⟩⟩,⟨⟨⟨(R u72 XeJ 72),XfB,(R (R Xxv u56 56) u120 120),(R u72 XeJ 72)⟩,⟨(R u49 XdZ 49),Xxw,(R u49 XdZ 49),(R u49 XdZ 49)⟩,⟨Xea,(R (R Xxx u56 56) u120 120),Xea,Xea⟩,⟨Xeb,(R (R (R Xxy u56 56) u93 93) u120 120),Xeb,Xeb⟩⟩,⟨⟨(R (R XeK u8 8) u23 23),(R (R XfC u31 31) u64 64),(R (R (R (R Xxz u16 16) u30 30) u64 64) u94 94),(R (R XeK u8 8) u23 23)⟩,⟨Xec,XxA,Xec,Xec⟩,⟨Xed,(R (R (R XxB u56 56) u120 120) u127 127),Xed,Xed⟩,⟨(R u45 Xee 45),(R XxC u127 127),(R u45 Xee 45),(R u45 Xee 45)⟩⟩,⟨⟨Xef,XxD,Xef,Xef⟩,⟨(R u91 Xeg 91),XxE,(R u91 Xeg 91),(R u91 Xeg 91)⟩,⟨Xeh,(R (R (R XxF u78 78) u93 93) u127 127),Xeh,Xeh⟩,⟨Xei,(R (R XxG u56 56) u120 120),Xei,Xei⟩⟩,⟨⟨Xej,XxH,Xej,Xej⟩,⟨Xek,(R XxI u78 78),Xek,Xek⟩,⟨Xel,(R (R (R XxJ u56 56) u79 79) u120 120),Xel,Xel⟩,⟨(R u60 Xem 60),(R (R XxK u93 93) u127 127),(R u60 Xem 60),(R u60 Xem 60)⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p10443 ok10443)
  · have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f s42448 := ⟨⟨⟨⟨⟨⟨XeL,(R (R Xur u120 120) u124 124),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u94 94),XeL⟩,⟨(R XfH u95 95),(zp true [25,41] [16] 0 0 (by decide)),(R XfH u95 95),(R XfH u95 95)⟩,⟨(R XbB u30 30),(zp true [14,28,62] [] 0 0 (by decide)),(R XbB u30 30),(R XbB u30 30)⟩,⟨XbU,(zp false [17,27] [46] 0 1 (by decide)),XbU,XbU⟩⟩,⟨⟨(R u72 XfI 72),(zb 20 1 (by decide)),(R u72 XfI 72),(R u72 XfI 72)⟩,⟨XfJ,Xui,XfJ,XfJ⟩,⟨XfK,(R (R Xtm u56 56) u120 120),XfK,XfK⟩,⟨XfL,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),XfL,XfL⟩⟩,⟨⟨(R u72 XfM 72),(zb 44 3 (by decide)),(R u72 XfM 72),(R u72 XfM 72)⟩,⟨XfN,XwJ,XfN,XfN⟩,⟨XfO,Xxg,XfO,XfO⟩,⟨XfP,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),XfP,XfP⟩⟩,⟨⟨Xcp,(R (R (zp true [11,55] [16] 0 0 (by decide)) u56 56) u120 120),Xcp,Xcp⟩,⟨XfQ,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),XfQ,XfQ⟩,⟨XdF,(zp true [38,47,61] [] 0 0 (by decide)),XdF,XdF⟩,⟨(R u60 XfR 60),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u60 XfR 60),(R u60 XfR 60)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,XuW,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk65.1.1.2.2.1.2⟩,⟨(R u49 XcV 49),(zp true [28,35] [32] 0 0 (by decide)),(R u49 XcV 49),(R u49 XcV 49)⟩,⟨XfS,(R (R XuC u56 56) u120 120),XfS,XfS⟩,⟨(R u45 XbX 45),(zp false [20,33] [46] 0 1 (by decide)),(R u45 XbX 45),(R u45 XbX 45)⟩⟩,⟨⟨XfT,(zb 27 0 (by decide)),XfT,XfT⟩,⟨XfU,(R Xte u78 78),XfU,XfU⟩,⟨XaC,(zp true [21,41,61] [] 0 0 (by decide)),XaC,XaC⟩,⟨Xcs,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u94 94),Xcs,Xcs⟩⟩,⟨⟨(R u72 XfV 72),(zb 51 1 (by decide)),(R u72 XfV 72),(R u72 XfV 72)⟩,⟨(R u87 XfW 87),(zp true [11,41,61] [] 0 0 (by decide)),(R u87 XfW 87),(R u87 XfW 87)⟩,⟨XfX,Xtc,XfX,XfX⟩,⟨XfY,(R (R (zp false [9,29,53] [] 0 0 (by decide)) u30 30) u94 94),XfY,XfY⟩⟩,⟨⟨(R XfZ u16 16),(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(R XfZ u16 16),(R XfZ u16 16)⟩,⟨Xga,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Xga,Xga⟩,⟨Xgb,(zp false [3,23] [46] 0 1 (by decide)),Xgb,Xgb⟩,⟨XeR,(zp false [17,23,27] [] 0 0 (by decide)),XeR,XeR⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 9 1 (by decide)),(R (R (R (R (zp false [29,30,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94) u95 95),bk65.1.2.1.2.2.1⟩,⟨Xgc,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),Xgc,Xgc⟩,⟨(R Xgd u94 94),(zp true [19,28,37] [] 0 0 (by decide)),(R Xgd u94 94),(R Xgd u94 94)⟩,⟨Xaw,(R (zp false [27,30] [46] 0 1 (by decide)) u95 95),Xaw,Xaw⟩⟩,⟨⟨XeC,(zb 33 0 (by decide)),XeC,XeC⟩,⟨Xge,(zp true [11,14,61] [] 0 0 (by decide)),Xge,Xge⟩,⟨Xgf,(zp true [25,31,61] [] 0 0 (by decide)),Xgf,Xgf⟩,⟨(R u60 XaA 60),(zp false [5,17,20] [] 0 0 (by decide)),(R u60 XaA 60),(R u60 XaA 60)⟩⟩,⟨⟨Xbw,Xua,Xbw,Xbw⟩,⟨(R (R (R Xgg u8 8) u23 23) u56 56),(R (R (R Xuu u56 56) u78 78) u120 120),(R (R (R Xgg u8 8) u23 23) u56 56),(R (R (R Xgg u8 8) u23 23) u56 56)⟩,⟨Xgh,(zp true [31,41,61] [] 0 0 (by decide)),Xgh,Xgh⟩,⟨Xgi,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Xgi,Xgi⟩⟩,⟨⟨XaL,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),XaL,XaL⟩,⟨(R (R u91 Xgj 91) u95 95),(R Xuj u78 78),(R (R u91 Xgj 91) u95 95),(R (R u91 Xgj 91) u95 95)⟩,⟨XdX,(R (R (zp false [5,29] [46] 0 1 (by decide)) u30 30) u94 94),XdX,XdX⟩,⟨(R (R Xff u30 30) u64 64),(R (R (R (zp false [17,29,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),(R (R Xff u30 30) u64 64),(R (R Xff u30 30) u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,XvU,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.1.2.1⟩,⟨(R u91 (R u87 Xbt 87) 91),(zp true [37,47] [32] 0 1 (by decide)),(R u91 (R u87 Xbt 87) 91),(R u91 (R u87 Xbt 87) 91)⟩,⟨Xgk,(zp true [19,38,62] [] 0 0 (by decide)),Xgk,Xgk⟩,⟨Xgl,(R (R (R (zp false [29,63] [40] 1 0 (by decide)) u30 30) u64 64) u94 94),Xgl,Xgl⟩⟩,⟨⟨XeE,XvZ,XeE,XeE⟩,⟨Xgm,(zp true [11,21,47] [] 0 0 (by decide)),Xgm,Xgm⟩,⟨XcW,(zp true [25,47,62] [] 0 0 (by decide)),XcW,XcW⟩,⟨XdK,(R (R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),XdK,XdK⟩⟩,⟨⟨XbY,XtP,XbY,XbY⟩,⟨(R Xgn u27 27),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Xgn u27 27),(R Xgn u27 27)⟩,⟨XcZ,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),XcZ,XcZ⟩,⟨(R XeQ u124 124),(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),(R XeQ u124 124),(R XeQ u124 124)⟩⟩,⟨⟨Xgo,(zp true [19,47] [32] 0 1 (by decide)),Xgo,Xgo⟩,⟨(R u91 Xgp 91),(zp true [14,21,47] [] 0 0 (by decide)),(R u91 Xgp 91),(R u91 Xgp 91)⟩,⟨Xgq,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Xgq,Xgq⟩,⟨(R Xfs u64 64),(zp false [20,23,53] [] 0 0 (by decide)),(R Xfs u64 64),(R Xfs u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R Xty u120 120) u124 124),(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),bk1.1.1.2.1.2.2⟩,⟨(R u72 Xgr 72),XtD,(R u72 Xgr 72),(R u72 Xgr 72)⟩,⟨(R (R Xgs u94 94) u95 95),(zp true [14,31,61] [] 0 0 (by decide)),(R (R Xgs u94 94) u95 95),(R (R Xgs u94 94) u95 95)⟩,⟨Xbi,(zp false [17,33] [46] 0 1 (by decide)),Xbi,Xbi⟩⟩,⟨⟨(R u72 Xgt 72),(zb 23 0 (by decide)),(R u72 Xgt 72),(R u72 Xgt 72)⟩,⟨Xgu,(R (R (zp true [55,61] [16] 0 0 (by decide)) u56 56) u120 120),Xgu,Xgu⟩,⟨Xdk,(zp true [21,28,41] [] 0 0 (by decide)),Xdk,Xdk⟩,⟨Xgv,(R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64),Xgv,Xgv⟩⟩,⟨⟨(R u72 Xgw 72),XwI,(R u72 Xgw 72),(R u72 Xgw 72)⟩,⟨Xgx,(zp true [11,31,47] [] 0 0 (by decide)),Xgx,Xgx⟩,⟨Xea,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Xea,Xea⟩,⟨XcU,(zp false [9,17,39] [] 0 0 (by decide)),XcU,XcU⟩⟩,⟨⟨Xgy,Xvm,Xgy,Xgy⟩,⟨Xgz,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Xgz,Xgz⟩,⟨XgA,Xtg,XgA,XgA⟩,⟨(R (R u60 XgB 60) u64 64),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R (R u60 XgB 60) u64 64),(R (R u60 XgB 60) u64 64)⟩⟩⟩,⟨⟨⟨XxP,(zb 3 5 (by decide)),(R (R (R (zp false [27,29,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),XxP⟩,⟨(R u113 XgC 113),(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u113 XgC 113),(R u113 XgC 113)⟩,⟨(R (R (R XdI u16 16) u30 30) u64 64),(R (R XwW u56 56) u120 120),(R (R (R XdI u16 16) u30 30) u64 64),(R (R (R XdI u16 16) u30 30) u64 64)⟩,⟨(R u109 XgD 109),(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),(R u109 XgD 109),(R u109 XgD 109)⟩⟩,⟨⟨XgE,Xwz,XgE,XgE⟩,⟨XgF,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),XgF,XgF⟩,⟨XgG,(R (R XvT u56 56) u120 120),XgG,XgG⟩,⟨XgH,(zp false [3,27,51] [] 0 0 (by decide)),XgH,XgH⟩⟩,⟨⟨(R u72 XgI 72),(zb 53 0 (by decide)),(R u72 XgI 72),(R u72 XgI 72)⟩,⟨(R u87 XgJ 87),(zp true [11,47,62] [] 0 0 (by decide)),(R u87 XgJ 87),(R u87 XgJ 87)⟩,⟨XgK,(zp true [31,35,62] [] 0 0 (by decide)),XgK,XgK⟩,⟨(R u87 XgL 87),(zp false [9,39,51] [] 0 0 (by decide)),(R u87 XgL 87),(R u87 XgL 87)⟩⟩,⟨⟨(R XgM u16 16),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R XgM u16 16),(R XgM u16 16)⟩,⟨(R XdE u94 94),(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R XdE u94 94),(R XdE u94 94)⟩,⟨(R u107 XgN 107),(zp false [3,39] [40] 0 0 (by decide)),(R u107 XgN 107),(R u107 XgN 107)⟩,⟨Xfy,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Xfy,Xfy⟩⟩⟩,⟨⟨⟨Xfl,Xtn,(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u94 94),Xfl⟩,⟨XgO,(zp true [31,62] [32] 0 1 (by decide)),XgO,XgO⟩,⟨(R u113 XdW 113),Xtj,(R u113 XdW 113),(R u113 XdW 113)⟩,⟨XgP,(zp false [27,51] [46] 0 1 (by decide)),XgP,XgP⟩⟩,⟨⟨(R XgQ u8 8),(zb 33 4 (by decide)),(R XgQ u8 8),(R XgQ u8 8)⟩,⟨(R XcK u23 23),(zp true [11,19,31] [] 0 0 (by decide)),(R XcK u23 23),(R XcK u23 23)⟩,⟨XaQ,(zp true [25,35,61] [] 0 0 (by decide)),XaQ,XaQ⟩,⟨(R (R XgR u120 120) u124 124),(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),(R (R XgR u120 120) u124 124),(R (R XgR u120 120) u124 124)⟩⟩,⟨⟨XgS,(zb 59 4 (by decide)),XgS,XgS⟩,⟨(R u87 XgT 87),(R XvE u78 78),(R u87 XgT 87),(R u87 XgT 87)⟩,⟨(R u72 XgU 72),(zp true [31,47,62] [] 0 0 (by decide)),(R u72 XgU 72),(R u72 XgU 72)⟩,⟨(R u60 XeY 60),(R (R Xwc u16 16) u64 64),(R u60 XeY 60),(R u60 XeY 60)⟩⟩,⟨⟨XaZ,(zp true [19,25] [32] 0 1 (by decide)),XaZ,XaZ⟩,⟨XbL,(zp true [14,19,37] [] 0 0 (by decide)),XbL,XbL⟩,⟨Xel,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),Xel,Xel⟩,⟨XgV,(zp false [18,23,27] [] 0 0 (by decide)),XgV,XgV⟩⟩⟩,⟨⟨⟨XgW,(zb 17 0 (by decide)),XgW,XgW⟩,⟨(R u91 (R u87 XgX 87) 91),Xvb,(R u91 (R u87 XgX 87) 91),(R u91 (R u87 XgX 87) 91)⟩,⟨XgY,(zp true [19,41,62] [] 0 0 (by decide)),XgY,XgY⟩,⟨XgZ,(R (zp false [30,57] [46] 0 1 (by decide)) u95 95),XgZ,XgZ⟩⟩,⟨⟨(R (R XeK u8 8) u23 23),(zb 39 4 (by decide)),(R (R XeK u8 8) u23 23),(R (R XeK u8 8) u23 23)⟩,⟨Xha,Xvg,Xha,Xha⟩,⟨Xhb,(zp true [28,31,35] [] 0 0 (by decide)),Xhb,Xhb⟩,⟨Xhc,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u30 30) u94 94),Xhc,Xhc⟩⟩,⟨⟨Xef,Xue,Xef,Xef⟩,⟨Xhd,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Xhd,Xhd⟩,⟨Xcn,(zp true [37,38,61] [] 0 0 (by decide)),Xcn,Xcn⟩,⟨(R Xfm u124 124),(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),(R Xfm u124 124),(R Xfm u124 124)⟩⟩,⟨⟨(R Xan u16 16),(R (R (zp true [19,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Xan u16 16),(R Xan u16 16)⟩,⟨(R u91 Xhe 91),(zp true [14,25,35] [] 0 0 (by decide)),(R u91 Xhe 91),(R u91 Xhe 91)⟩,⟨Xhf,(R (R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u30 30) u94 94),Xhf,Xhf⟩,⟨Xhg,(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u94 94),Xhg,Xhg⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,Xxa,(zp false [24,27,39] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u72 Xhh 72),(R (R (zp true [25,55] [32] 0 0 (by decide)) u56 56) u120 120),(R u72 Xhh 72),(R u72 Xhh 72)⟩,⟨(R Xhi u95 95),(zp true [14,35,62] [] 0 0 (by decide)),(R Xhi u95 95),(R Xhi u95 95)⟩,⟨Xbv,(zp false [18,20] [46] 0 1 (by decide)),Xbv,Xbv⟩⟩,⟨⟨(R u72 Xen 72),(zb 24 0 (by decide)),(R u72 Xen 72),(R u72 Xen 72)⟩,⟨Xhj,(R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120),Xhj,Xhj⟩,⟨Xhk,(R (R XwO u56 56) u120 120),Xhk,Xhk⟩,⟨Xde,(R (R (zp false [3,17,29] [] 0 0 (by decide)) u30 30) u94 94),Xde,Xde⟩⟩,⟨⟨(R u72 Xhl 72),XvP,(R u72 Xhl 72),(R u72 Xhl 72)⟩,⟨Xhm,(zp true [11,35,47] [] 0 0 (by decide)),Xhm,Xhm⟩,⟨Xhn,(zp true [28,41,61] [] 0 0 (by decide)),Xhn,Xhn⟩,⟨(R Xho u120 120),(R (R (zp false [9,24,29] [] 0 0 (by decide)) u30 30) u94 94),(R Xho u120 120),(R Xho u120 120)⟩⟩,⟨⟨Xhp,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Xhp,Xhp⟩,⟨(R Xhq u30 30),(R (R (R Xuy u56 56) u78 78) u120 120),(R Xhq u30 30),(R Xhq u30 30)⟩,⟨(R u43 XaX 43),XwH,(R u43 XaX 43),(R u43 XaX 43)⟩,⟨(R (R u60 Xfr 60) u64 64),(R (R Xus u16 16) u64 64),(R (R u60 Xfr 60) u64 64),(R (R u60 Xfr 60) u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 5 4 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.1.1⟩,⟨Xhr,(zp true [31,35] [32] 0 1 (by decide)),Xhr,Xhr⟩,⟨Xhs,(zp true [19,25,31] [] 0 0 (by decide)),Xhs,Xhs⟩,⟨(R Xco u16 16),(R (R (zp false [23,29] [46] 0 1 (by decide)) u30 30) u94 94),(R Xco u16 16),(R Xco u16 16)⟩⟩,⟨⟨Xht,(zb 30 2 (by decide)),Xht,Xht⟩,⟨Xhu,(zp true [11,14,19] [] 0 0 (by decide)),Xhu,Xhu⟩,⟨Xhv,XtR,Xhv,Xhv⟩,⟨Xhw,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u30 30) u94 94),Xhw,Xhw⟩⟩,⟨⟨Xhx,(zb 53 5 (by decide)),Xhx,Xhx⟩,⟨(R u87 XcY 87),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u87 XcY 87),(R u87 XcY 87)⟩,⟨Xhy,(zp true [31,37,61] [] 0 0 (by decide)),Xhy,Xhy⟩,⟨Xbc,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Xbc,Xbc⟩⟩,⟨⟨Xhz,(zp true [14,28] [16] 1 0 (by decide)),Xhz,Xhz⟩,⟨(R u91 XhA 91),(R (R (R Xxf u56 56) u78 78) u120 120),(R u91 XhA 91),(R u91 XhA 91)⟩,⟨(R u60 Xaz 60),(zp false [5,6] [46] 0 1 (by decide)),(R u60 Xaz 60),(R u60 Xaz 60)⟩,⟨XhB,(zp false [17,27,39] [] 0 0 (by decide)),XhB,XhB⟩⟩⟩,⟨⟨⟨XeS,(zb 11 5 (by decide)),(R (R (zp false [29,51,57] [] 0 0 (by decide)) u30 30) u94 94),XeS⟩,⟨XhC,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),XhC,XhC⟩,⟨XhD,(R (R Xuq u56 56) u120 120),XhD,XhD⟩,⟨XhE,(R (R (zp false [29,33] [46] 0 1 (by decide)) u30 30) u94 94),XhE,XhE⟩⟩,⟨⟨(R XhF u8 8),XtH,(R XhF u8 8),(R XhF u8 8)⟩,⟨(R u87 XhG 87),(zp true [11,19,47] [] 0 0 (by decide)),(R u87 XhG 87),(R u87 XhG 87)⟩,⟨XhH,(zp true [25,37,61] [] 0 0 (by decide)),XhH,XhH⟩,⟨(R (R XbD u120 120) u124 124),(R (R (zp false [5,20,29] [] 0 0 (by decide)) u30 30) u94 94),(R (R XbD u120 120) u124 124),(R (R XbD u120 120) u124 124)⟩⟩,⟨⟨XhI,XvD,XhI,XhI⟩,⟨(R u87 (R u72 XhJ 72) 87),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R u87 (R u72 XhJ 72) 87),(R u87 (R u72 XhJ 72) 87)⟩,⟨(R u72 XcL 72),(R (R XuO u56 56) u120 120),(R u72 XcL 72),(R u72 XcL 72)⟩,⟨XhK,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),XhK,XhK⟩⟩,⟨⟨XhL,(zp true [19,35] [16] 0 0 (by decide)),XhL,XhL⟩,⟨XhM,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u120 120),XhM,XhM⟩,⟨Xbf,(zp false [6,53] [46] 0 1 (by decide)),Xbf,Xbf⟩,⟨XeW,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u30 30) u94 94),XeW,XeW⟩⟩⟩,⟨⟨⟨(R Xer u8 8),(zb 17 5 (by decide)),(R Xer u8 8),(R Xer u8 8)⟩,⟨XhN,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),XhN,XhN⟩,⟨Xab,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u120 120),Xab,Xab⟩,⟨XcQ,(zp false [53,57] [46] 0 1 (by decide)),XcQ,XcQ⟩⟩,⟨⟨(R u72 XhO 72),Xvf,(R u72 XhO 72),(R u72 XhO 72)⟩,⟨XhP,(zp true [11,25,47] [] 0 0 (by decide)),XhP,XhP⟩,⟨XhQ,(R (R XwS u56 56) u120 120),XhQ,XhQ⟩,⟨XhR,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),XhR,XhR⟩⟩,⟨⟨(R XhS u78 78),(zp true [11,28] [32] 0 1 (by decide)),(R XhS u78 78),(R XhS u78 78)⟩,⟨(R u91 XhT 91),(R Xxc u78 78),(R u91 XhT 91),(R u91 XhT 91)⟩,⟨Xdr,(R (R Xve u56 56) u120 120),Xdr,Xdr⟩,⟨(R u60 XhU 60),(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R u60 XhU 60),(R u60 XhU 60)⟩⟩,⟨⟨(R (R XaB u16 16) u30 30),(zp true [21,47] [32] 0 1 (by decide)),(R (R XaB u16 16) u30 30),(R (R XaB u16 16) u30 30)⟩,⟨Xbn,(R (R XxJ u56 56) u120 120),Xbn,Xbn⟩,⟨XhV,(R (zp false [15,53] [40] 0 0 (by decide)) u16 16),XhV,XhV⟩,⟨(R XhW u95 95),(R (R (R (zp false [20,29,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),(R XhW u95 95),(R XhW u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,XtO,(R (R (zp false [24,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk65.1.1.2.1.2.1⟩,⟨XhX,Xxe,XhX,XhX⟩,⟨XhY,(zp true [14,41,47] [] 0 0 (by decide)),XhY,XhY⟩,⟨XbJ,(zp false [18,53] [46] 0 1 (by decide)),XbJ,XbJ⟩⟩,⟨⟨XhZ,(zb 24 5 (by decide)),XhZ,XhZ⟩,⟨Xia,(zp true [61,62] [32] 0 1 (by decide)),Xia,Xia⟩,⟨Xbr,(zp true [21,37,62] [] 0 0 (by decide)),Xbr,Xbr⟩,⟨Xam,(zp false [3,18,27] [] 0 0 (by decide)),Xam,Xam⟩⟩,⟨⟨(R u72 Xib 72),(zb 48 2 (by decide)),(R u72 Xib 72),(R u72 Xib 72)⟩,⟨(R u87 Xic 87),(zp true [11,37,62] [] 0 0 (by decide)),(R u87 Xic 87),(R u87 Xic 87)⟩,⟨Xdn,Xuk,Xdn,Xdn⟩,⟨(R Xid u120 120),(zp false [9,27,57] [] 0 0 (by decide)),(R Xid u120 120),(R Xid u120 120)⟩⟩,⟨⟨Xie,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Xie,Xie⟩,⟨Xbx,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Xbx,Xbx⟩,⟨Xdd,(R (R XvO u56 56) u120 120),Xdd,Xdd⟩,⟨Xif,(zp false [17,18,51] [] 0 0 (by decide)),Xif,Xif⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,Xud,(R (R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk1.1.2.2.1.2.2⟩,⟨Xig,(zp true [31,47] [32] 0 1 (by decide)),Xig,Xig⟩,⟨(R (R Xih u94 94) u95 95),(R (R Xxj u56 56) u120 120),(R (R Xih u94 94) u95 95),(R (R Xih u94 94) u95 95)⟩,⟨Xii,(zp false [23,39] [46] 0 1 (by decide)),Xii,Xii⟩⟩,⟨⟨Xij,Xvu,Xij,Xij⟩,⟨XdA,(zp true [11,14,31] [] 0 0 (by decide)),XdA,XdA⟩,⟨Xik,(zp true [25,31,38] [] 0 0 (by decide)),Xik,Xik⟩,⟨Xdw,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Xdw,Xdw⟩⟩,⟨⟨Xil,XuT,Xil,Xil⟩,⟨Xec,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Xec,Xec⟩,⟨Xcx,(zp true [31,38,61] [] 0 0 (by decide)),Xcx,Xcx⟩,⟨(R u60 Xim 60),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u60 Xim 60),(R u60 Xim 60)⟩⟩,⟨⟨Xin,(zp true [14,41] [16] 0 0 (by decide)),Xin,Xin⟩,⟨(R u91 Xio 91),(R (zp true [13,47,61] [] 0 0 (by decide)) u78 78),(R u91 Xio 91),(R u91 Xio 91)⟩,⟨XaN,(zp false [5,20] [46] 0 1 (by decide)),XaN,XaN⟩,⟨Xip,(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u94 94),Xip,Xip⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 13 3 (by decide)),(R (R (R (zp false [29,54,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),bk1.2.1.2.1.2.1⟩,⟨(R (R Xaq u23 23) u27 27),(zp true [35,62] [16] 1 0 (by decide)),(R (R Xaq u23 23) u27 27),(R (R Xaq u23 23) u27 27)⟩,⟨Xdg,XwZ,Xdg,Xdg⟩,⟨Xiq,(R (R (zp false [29,53] [46] 0 1 (by decide)) u30 30) u94 94),Xiq,Xiq⟩⟩,⟨⟨(R u72 Xir 72),(zb 37 4 (by decide)),(R u72 Xir 72),(R u72 Xir 72)⟩,⟨(R u87 Xis 87),(zp true [11,21,25] [] 0 0 (by decide)),(R u87 Xis 87),(R u87 Xis 87)⟩,⟨Xit,(zp true [25,41,61] [] 0 0 (by decide)),Xit,Xit⟩,⟨Xiu,(zp false [5,23,53] [] 0 0 (by decide)),Xiu,Xiu⟩⟩,⟨⟨Xiv,(zb 61 4 (by decide)),Xiv,Xiv⟩,⟨(R u72 Xiw 72),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u72 Xiw 72),(R u72 Xiw 72)⟩,⟨(R u109 XbW 109),(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 XbW 109),(R u109 XbW 109)⟩,⟨Xix,(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Xix,Xix⟩⟩,⟨⟨Xcg,(zp true [19,41] [32] 0 1 (by decide)),Xcg,Xcg⟩,⟨(R u60 XaW 60),Xvr,(R u60 XaW 60),(R u60 XaW 60)⟩,⟨Xiy,(R (zp false [9,30] [46] 0 1 (by decide)) u95 95),Xiy,Xiy⟩,⟨(R Xiz u94 94),(R (R (R (zp false [18,29,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),(R Xiz u94 94),(R Xiz u94 94)⟩⟩⟩,⟨⟨⟨(R Xex u8 8),(zb 18 3 (by decide)),(R Xex u8 8),(R Xex u8 8)⟩,⟨XiA,(zp true [41,62] [32] 0 1 (by decide)),XiA,XiA⟩,⟨XiB,(zp true [21,25,35] [] 0 0 (by decide)),XiB,XiB⟩,⟨XaY,(zp false [3,5,51] [] 0 0 (by decide)),XaY,XaY⟩⟩,⟨⟨(R u72 XiC 72),Xwo,(R u72 XiC 72),(R u72 XiC 72)⟩,⟨XiD,(zp true [11,28,37] [] 0 0 (by decide)),XiD,XiD⟩,⟨XiE,XtF,XiE,XiE⟩,⟨XiF,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),XiF,XiF⟩⟩,⟨⟨Xaj,(zp true [11,37] [32] 0 1 (by decide)),Xaj,Xaj⟩,⟨XiG,(R XuY u78 78),XiG,XiG⟩,⟨XiH,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),XiH,XiH⟩,⟨(R u107 (R u91 XeT 91) 107),(R (R (R (R Xxz u16 16) u30 30) u64 64) u94 94),(R u107 (R u91 XeT 91) 107),(R u107 (R u91 XeT 91) 107)⟩⟩,⟨⟨(R XcH u16 16),(zp true [25,31] [16] 1 0 (by decide)),(R XcH u16 16),(R XcH u16 16)⟩,⟨XiI,(zp true [14,28,41] [] 0 0 (by decide)),XiI,XiI⟩,⟨XiJ,(R (R XwX u16 16) u64 64),XiJ,XiJ⟩,⟨XiK,(R (zp false [23,27,30] [] 0 0 (by decide)) u95 95),XiK,XiK⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R XvB u124 124),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk1.1.1.1.2.1⟩,⟨(R XiL u95 95),(zp true [25,41] [32] 0 1 (by decide)),(R XiL u95 95),(R XiL u95 95)⟩,⟨(R XiM u30 30),(zp true [14,31,41] [] 0 0 (by decide)),(R XiM u30 30),(R XiM u30 30)⟩,⟨XcX,(R (R (zp false [17,29] [40] 1 0 (by decide)) u30 30) u94 94),XcX,XcX⟩⟩,⟨⟨XiN,(zb 20 2 (by decide)),XiN,XiN⟩,⟨XiO,(zp true [47,61] [32] 0 1 (by decide)),XiO,XiO⟩,⟨XiP,(zp true [21,25,61] [] 0 0 (by decide)),XiP,XiP⟩,⟨XiQ,(R (R (R XtK u16 16) u30 30) u94 94),XiQ,XiQ⟩⟩,⟨⟨(R u72 XiR 72),(zb 44 4 (by decide)),(R u72 XiR 72),(R u72 XiR 72)⟩,⟨XiS,Xtx,XiS,XiS⟩,⟨XiT,(zp true [28,37,47] [] 0 0 (by decide)),XiT,XiT⟩,⟨XbR,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),XbR,XbR⟩⟩,⟨⟨Xdt,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Xdt,Xdt⟩,⟨XiU,(R Xuf u78 78),XiU,XiU⟩,⟨XiV,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120),XiV,XiV⟩,⟨(R u60 XiW 60),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R u60 XiW 60),(R u60 XiW 60)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,Xwf,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk65.1.1.2.2.2.2⟩,⟨(R u49 XdZ 49),(zp true [28,47] [16] 1 0 (by decide)),(R u49 XdZ 49),(R u49 XdZ 49)⟩,⟨XiX,(zp true [14,47,61] [] 0 0 (by decide)),XiX,XiX⟩,⟨(R u45 Xda 45),(zp false [20,51] [46] 0 1 (by decide)),(R u45 Xda 45),(R u45 Xda 45)⟩⟩,⟨⟨Xev,(zb 27 1 (by decide)),Xev,Xev⟩,⟨XiY,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),XiY,XiY⟩,⟨XiZ,(zp true [21,41,62] [] 0 0 (by decide)),XiZ,XiZ⟩,⟨Xja,(zp false [3,23,51] [] 0 0 (by decide)),Xja,Xja⟩⟩,⟨⟨(R u72 Xjb 72),(zb 51 2 (by decide)),(R u72 Xjb 72),(R u72 Xjb 72)⟩,⟨(R u87 Xjc 87),(zp true [11,41,62] [] 0 0 (by decide)),(R u87 Xjc 87),(R u87 Xjc 87)⟩,⟨Xjd,(zp true [31,35,41] [] 0 0 (by decide)),Xjd,Xjd⟩,⟨(R u87 Xje 87),(R (R (zp false [9,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u87 Xje 87),(R u87 Xje 87)⟩⟩,⟨⟨(R XcD u16 16),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R XcD u16 16),(R XcD u16 16)⟩,⟨Xjf,(R (R (R XuM u56 56) u78 78) u120 120),Xjf,Xjf⟩,⟨Xjg,(zp false [3,27] [46] 0 1 (by decide)),Xjg,Xjg⟩,⟨Xfc,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u94 94),Xfc,Xfc⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,Xwv,(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u94 94),bk65.1.2.1.1.2.2⟩,⟨Xjh,(zp true [31,61] [16] 1 0 (by decide)),Xjh,Xjh⟩,⟨(R u49 Xji 49),(zp true [19,28,38] [] 0 0 (by decide)),(R u49 Xji 49),(R u49 Xji 49)⟩,⟨Xbz,(zp false [27,33] [46] 0 1 (by decide)),Xbz,Xbz⟩⟩,⟨⟨Xjj,(zb 33 1 (by decide)),Xjj,Xjj⟩,⟨XbH,(zp true [11,14,62] [] 0 0 (by decide)),XbH,XbH⟩,⟨Xjk,(zp true [25,31,62] [] 0 0 (by decide)),Xjk,Xjk⟩,⟨(R Xjl u56 56),(zp false [5,17,23] [] 0 0 (by decide)),(R Xjl u56 56),(R Xjl u56 56)⟩⟩,⟨⟨Xjm,Xvi,Xjm,Xjm⟩,⟨(R (R (R Xjn u8 8) u23 23) u56 56),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R (R (R Xjn u8 8) u23 23) u56 56),(R (R (R Xjn u8 8) u23 23) u56 56)⟩,⟨Xjo,(zp true [31,41,62] [] 0 0 (by decide)),Xjo,Xjo⟩,⟨(R u60 Xem 60),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R u60 Xem 60),(R u60 Xem 60)⟩⟩,⟨⟨XbO,(zp true [14,61] [32] 0 0 (by decide)),XbO,XbO⟩,⟨(R u91 XaI 91),(zp true [14,19,25] [] 0 0 (by decide)),(R u91 XaI 91),(R u91 XaI 91)⟩,⟨Xbb,(zp false [5,33] [46] 0 1 (by decide)),Xbb,Xbb⟩,⟨(R (R Xfq u30 30) u64 64),(R (R (zp false [17,30,63] [] 0 0 (by decide)) u64 64) u95 95),(R (R Xfq u30 30) u64 64),(R (R Xfq u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Xjp,Xxd,Xjp,Xjp⟩,⟨(R u87 Xjq 87),(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u87 Xjq 87),(R u87 Xjq 87)⟩,⟨Xjr,XuV,Xjr,Xjr⟩,⟨Xjs,(R (R (R (zp false [29,63] [46] 0 0 (by decide)) u30 30) u64 64) u94 94),Xjs,Xjs⟩⟩,⟨⟨Xjt,(zb 38 5 (by decide)),Xjt,Xjt⟩,⟨Xju,(R (R XtX u56 56) u120 120),Xju,Xju⟩,⟨Xjv,(R (R Xuz u56 56) u120 120),Xjv,Xjv⟩,⟨Xjw,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u30 30) u94 94),Xjw,Xjw⟩⟩,⟨⟨Xjx,XuX,Xjx,Xjx⟩,⟨(R u91 Xjy 91),(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),(R u91 Xjy 91),(R u91 Xjy 91)⟩,⟨Xed,(R (R XtV u56 56) u120 120),Xed,Xed⟩,⟨(R Xfb u124 124),(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),(R Xfb u124 124),(R Xfb u124 124)⟩⟩,⟨⟨Xjz,(R (R (zp true [19,55] [16] 0 0 (by decide)) u56 56) u120 120),Xjz,Xjz⟩,⟨(R u91 Xdc 91),(R (R XwB u56 56) u120 120),(R u91 Xdc 91),(R u91 Xdc 91)⟩,⟨XjA,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),XjA,XjA⟩,⟨(R XfC u64 64),(R (R (zp false [20,24,29] [] 0 0 (by decide)) u30 30) u94 94),(R XfC u64 64),(R XfC u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,XuG,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),bk1.1.1.2.2.2.1⟩,⟨XjB,XuL,XjB,XjB⟩,⟨(R (R XjC u94 94) u95 95),(zp true [14,35,47] [] 0 0 (by decide)),(R (R XjC u94 94) u95 95),(R (R XjC u94 94) u95 95)⟩,⟨Xcl,(zp false [17,39] [46] 0 1 (by decide)),Xcl,Xcl⟩⟩,⟨⟨(R u72 XjD 72),(zb 23 1 (by decide)),(R u72 XjD 72),(R u72 XjD 72)⟩,⟨XjE,(R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120),XjE,XjE⟩,⟨XjF,Xuv,XjF,XjF⟩,⟨XjG,(zp false [3,17,18] [] 0 0 (by decide)),XjG,XjG⟩⟩,⟨⟨(R u72 XjH 72),Xtw,(R u72 XjH 72),(R u72 XjH 72)⟩,⟨XjI,(R (R XuF u56 56) u120 120),XjI,XjI⟩,⟨Xae,(zp true [28,38,61] [] 0 0 (by decide)),Xae,Xae⟩,⟨XjJ,(R (R (zp false [9,18,29] [] 0 0 (by decide)) u30 30) u94 94),XjJ,XjJ⟩⟩,⟨⟨(R u107 (R u91 Xax 91) 107),Xww,(R u107 (R u91 Xax 91) 107),(R u107 (R u91 Xax 91) 107)⟩,⟨(R XjK u30 30),(R XxF u78 78),(R XjK u30 30),(R XjK u30 30)⟩,⟨XbM,(zp true [41,47,62] [] 0 0 (by decide)),XbM,XbM⟩,⟨(R (R u60 XeV 60) u64 64),(R (R Xtk u16 16) u64 64),(R (R u60 XeV 60) u64 64),(R (R u60 XeV 60) u64 64)⟩⟩⟩,⟨⟨⟨Xft,(zb 5 0 (by decide)),(R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u95 95),Xft⟩,⟨(R u113 XjL 113),(R (R (zp true [28,55] [32] 0 0 (by decide)) u56 56) u120 120),(R u113 XjL 113),(R u113 XjL 113)⟩,⟨(R (R XaM u16 16) u64 64),(zp true [14,61,62] [] 0 0 (by decide)),(R (R XaM u16 16) u64 64),(R (R XaM u16 16) u64 64)⟩,⟨(R u109 XjM 109),(zp false [23,27] [46] 0 1 (by decide)),(R u109 XjM 109),(R u109 XjM 109)⟩⟩,⟨⟨XeB,XxH,XeB,XeB⟩,⟨XjN,(R (R (R XwF u56 56) u78 78) u120 120),XjN,XjN⟩,⟨XjO,(zp true [21,61,62] [] 0 0 (by decide)),XjO,XjO⟩,⟨XjP,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),XjP,XjP⟩⟩,⟨⟨(R u72 XjQ 72),(zb 53 1 (by decide)),(R u72 XjQ 72),(R u72 XjQ 72)⟩,⟨(R u87 XjR 87),(R (R Xwt u56 56) u120 120),(R u87 XjR 87),(R u87 XjR 87)⟩,⟨XjS,(zp true [31,37,41] [] 0 0 (by decide)),XjS,XjS⟩,⟨(R XjT u120 120),(zp false [9,51,57] [] 0 0 (by decide)),(R XjT u120 120),(R XjT u120 120)⟩⟩,⟨⟨XjU,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),XjU,XjU⟩,⟨(R XjV u94 94),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R XjV u94 94),(R XjV u94 94)⟩,⟨XjW,(zp false [3,51] [46] 0 1 (by decide)),XjW,XjW⟩,⟨XjX,(R (R (zp false [17,24,29] [] 0 0 (by decide)) u30 30) u94 94),XjX,XjX⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,Xuw,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u94 94),bk65.1.2.2.1.1⟩,⟨XjY,(zp true [35,41] [32] 0 1 (by decide)),XjY,XjY⟩,⟨(R u113 XjZ 113),(zp true [19,28,62] [] 0 0 (by decide)),(R u113 XjZ 113),(R u113 XjZ 113)⟩,⟨Xka,(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),Xka,Xka⟩⟩,⟨⟨(R Xes u8 8),(zb 33 5 (by decide)),(R Xes u8 8),(R Xes u8 8)⟩,⟨Xkb,XtI,Xkb,Xkb⟩,⟨Xkc,Xvo,Xkc,Xkc⟩,⟨(R (R Xkd u120 120) u124 124),(zp false [5,18,23] [] 0 0 (by decide)),(R (R Xkd u120 120) u124 124),(R (R Xkd u120 120) u124 124)⟩⟩,⟨⟨Xke,(zb 59 5 (by decide)),Xke,Xke⟩,⟨(R u87 (R u72 Xbj 72) 87),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R u87 (R u72 Xbj 72) 87),(R u87 (R u72 Xbj 72) 87)⟩,⟨(R u72 XaF 72),(R (R XwT u56 56) u120 120),(R u72 XaF 72),(R u72 XaF 72)⟩,⟨(R u60 Xfj 60),(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R u60 Xfj 60),(R u60 Xfj 60)⟩⟩,⟨⟨Xcc,(zp true [19,28] [32] 0 1 (by decide)),Xcc,Xcc⟩,⟨Xkf,(zp true [14,19,38] [] 0 0 (by decide)),Xkf,Xkf⟩,⟨Xac,(zp false [6,20] [46] 0 1 (by decide)),Xac,Xac⟩,⟨Xkg,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u94 94),Xkg,Xkg⟩⟩⟩,⟨⟨⟨XeH,(zb 17 1 (by decide)),XeH,XeH⟩,⟨(R u91 (R u87 Xkh 87) 91),Xwk,(R u91 (R u87 Xkh 87) 91),(R u91 (R u87 Xkh 87) 91)⟩,⟨Xki,(R (R Xuc u56 56) u120 120),Xki,Xki⟩,⟨Xkj,(zp false [33,53] [46] 0 1 (by decide)),Xkj,Xkj⟩⟩,⟨⟨(R (R Xkk u8 8) u23 23),(zb 41 0 (by decide)),(R (R Xkk u8 8) u23 23),(R (R Xkk u8 8) u23 23)⟩,⟨Xkl,(zp true [11,25,31] [] 0 0 (by decide)),Xkl,Xkl⟩,⟨Xkm,(zp true [28,31,37] [] 0 0 (by decide)),Xkm,Xkm⟩,⟨Xkn,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u30 30) u94 94),Xkn,Xkn⟩⟩,⟨⟨Xko,(zp true [11,25] [16] 1 0 (by decide)),Xko,Xko⟩,⟨Xkp,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Xkp,Xkp⟩,⟨Xkq,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Xkq,Xkq⟩,⟨Xkr,(R (R XtZ u16 16) u64 64),Xkr,Xkr⟩⟩,⟨⟨(R (R Xbq u16 16) u30 30),(zp true [19,61] [32] 0 1 (by decide)),(R (R Xbq u16 16) u30 30),(R (R Xbq u16 16) u30 30)⟩,⟨(R u91 Xak 91),(zp true [14,25,37] [] 0 0 (by decide)),(R u91 Xak 91),(R u91 Xak 91)⟩,⟨Xks,(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30) u94 94),Xks,Xks⟩,⟨Xkt,(R (R (zp false [20,29,51] [] 0 0 (by decide)) u30 30) u94 94),Xkt,Xkt⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,XfG,(R (zp false [24,27,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.2.1⟩,⟨Xku,(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u120 120),Xku,Xku⟩,⟨Xkv,(R (R Xvw u56 56) u120 120),Xkv,Xkv⟩,⟨Xcy,(zp false [18,23] [46] 0 1 (by decide)),Xcy,Xcy⟩⟩,⟨⟨(R u72 Xet 72),(zb 24 2 (by decide)),(R u72 Xet 72),(R u72 Xet 72)⟩,⟨Xkw,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),Xkw,Xkw⟩,⟨Xkx,(zp true [21,35,41] [] 0 0 (by decide)),Xkx,Xkx⟩,⟨Xei,(zp false [3,17,51] [] 0 0 (by decide)),Xei,Xei⟩⟩,⟨⟨(R u72 Xky 72),XwY,(R u72 Xky 72),(R u72 Xky 72)⟩,⟨(R Xkz u94 94),(R (R XtM u56 56) u120 120),(R Xkz u94 94),(R Xkz u94 94)⟩,⟨Xck,Xvd,Xck,Xck⟩,⟨(R XkA u120 120),(zp false [9,24,39] [] 0 0 (by decide)),(R XkA u120 120),(R XkA u120 120)⟩⟩,⟨⟨(R u107 (R u91 XkB 91) 107),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R u107 (R u91 XkB 91) 107),(R u107 (R u91 XkB 91) 107)⟩,⟨XkC,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),XkC,XkC⟩,⟨XkD,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120),XkD,XkD⟩,⟨XfB,(zp false [17,18,23] [] 0 0 (by decide)),XfB,XfB⟩⟩⟩,⟨⟨⟨Xfa,(zb 5 5 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Xfa⟩,⟨XkE,(zp true [31,41] [16] 1 0 (by decide)),XkE,XkE⟩,⟨XkF,XuR,XkF,XkF⟩,⟨(R (R Xds u16 16) u64 64),(R (zp false [23,30] [46] 0 1 (by decide)) u95 95),(R (R Xds u16 16) u64 64),(R (R Xds u16 16) u64 64)⟩⟩,⟨⟨XkG,Xyb,XkG,XkG⟩,⟨XkH,(zp true [11,14,21] [] 0 0 (by decide)),XkH,XkH⟩,⟨XkI,(R (R XuZ u56 56) u120 120),XkI,XkI⟩,⟨XkJ,(R (R (R (zp false [3,29,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),XkJ,XkJ⟩⟩,⟨⟨Xat,(zb 54 0 (by decide)),Xat,Xat⟩,⟨(R (R u87 XkK 87) u95 95),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R (R u87 XkK 87) u95 95),(R (R u87 XkK 87) u95 95)⟩,⟨Xbu,(zp true [31,37,62] [] 0 0 (by decide)),Xbu,Xbu⟩,⟨XkL,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),XkL,XkL⟩⟩,⟨⟨XkM,(zp true [14,28] [32] 0 1 (by decide)),XkM,XkM⟩,⟨(R u91 XkN 91),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R u91 XkN 91),(R u91 XkN 91)⟩,⟨XbC,(zp false [5,9] [46] 0 1 (by decide)),XbC,XbC⟩,⟨XkO,(zp false [17,27,51] [] 0 0 (by decide)),XkO,XkO⟩⟩⟩,⟨⟨⟨Xyc,XvG,(R (R (R (zp false [29,51,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),Xyc⟩,⟨Xcj,(zp true [35,61] [16] 0 0 (by decide)),Xcj,Xcj⟩,⟨XkP,XvA,XkP,XkP⟩,⟨XkQ,(R (R (zp false [29,39] [40] 1 0 (by decide)) u30 30) u94 94),XkQ,XkQ⟩⟩,⟨⟨(R u72 XkR 72),(zb 37 0 (by decide)),(R u72 XkR 72),(R u72 XkR 72)⟩,⟨(R u87 XkS 87),(R (R XuQ u56 56) u120 120),(R u87 XkS 87),(R u87 XkS 87)⟩,⟨XbT,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),XbT,XbT⟩,⟨(R (R XcG u120 120) u124 124),(zp false [5,20,53] [] 0 0 (by decide)),(R (R XcG u120 120) u124 124),(R (R XcG u120 120) u124 124)⟩⟩,⟨⟨XaH,XwM,XaH,XaH⟩,⟨XkT,(R (R (R XwN u56 56) u78 78) u120 120),XkT,XkT⟩,⟨(R u72 XdP 72),(zp true [35,37,62] [] 0 0 (by decide)),(R u72 XdP 72),(R u72 XdP 72)⟩,⟨XkU,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),XkU,XkU⟩⟩,⟨⟨Xej,(zp true [19,35] [16] 1 0 (by decide)),Xej,Xej⟩,⟨(R u60 XdS 60),(zp true [14,19,61] [] 0 0 (by decide)),(R u60 XdS 60),(R u60 XdS 60)⟩,⟨Xci,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Xci,Xci⟩,⟨(R XkV u94 94),(zp false [18,27,51] [] 0 0 (by decide)),(R XkV u94 94),(R XkV u94 94)⟩⟩⟩,⟨⟨⟨(R XkW u8 8),Xwj,(R XkW u8 8),(R XkW u8 8)⟩,⟨XkX,(R (R (zp true [41,55] [32] 0 0 (by decide)) u56 56) u120 120),XkX,XkX⟩,⟨XkY,(R (R Xwu u56 56) u120 120),XkY,XkY⟩,⟨(R u113 XdU 113),(zp false [3,5,18] [] 0 0 (by decide)),(R u113 XdU 113),(R u113 XdU 113)⟩⟩,⟨⟨(R u87 (R u72 XkZ 72) 87),(zb 41 4 (by decide)),(R u87 (R u72 XkZ 72) 87),(R u87 (R u72 XkZ 72) 87)⟩,⟨Xla,(R (R Xxx u56 56) u120 120),Xla,Xla⟩,⟨Xlb,(zp true [28,31,61] [] 0 0 (by decide)),Xlb,Xlb⟩,⟨Xlc,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u30 30) u94 94),Xlc,Xlc⟩⟩,⟨⟨Xld,(zp true [11,31] [16] 1 0 (by decide)),Xld,Xld⟩,⟨Xle,(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),Xle,Xle⟩,⟨Xav,Xwn,Xav,Xav⟩,⟨Xlf,(R (R (R Xvh u16 16) u30 30) u94 94),Xlf,Xlf⟩⟩,⟨⟨Xlg,(R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u120 120),Xlg,Xlg⟩,⟨Xlh,(zp true [14,25,61] [] 0 0 (by decide)),Xlh,Xlh⟩,⟨Xli,(R (zp false [15,57] [40] 0 0 (by decide)) u16 16),Xli,Xli⟩,⟨(R Xlj u95 95),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),(R Xlj u95 95),(R Xlj u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,XfE,(R (R (R (zp false [24,29,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),bk65.1.1.2.1.2.2⟩,⟨(R u72 Xlk 72),(zp true [25,62] [32] 0 1 (by decide)),(R u72 Xlk 72),(R u72 Xlk 72)⟩,⟨(R (R Xll u23 23) u27 27),(R (R Xtu u56 56) u120 120),(R (R Xll u23 23) u27 27),(R (R Xll u23 23) u27 27)⟩,⟨XcM,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),XcM,XcM⟩⟩,⟨⟨Xlm,(zb 25 1 (by decide)),Xlm,Xlm⟩,⟨Xln,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Xln,Xln⟩,⟨Xlo,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),Xlo,Xlo⟩,⟨Xlp,(R (R (zp false [3,18,29] [] 0 0 (by decide)) u30 30) u94 94),Xlp,Xlp⟩⟩,⟨⟨(R u72 Xlq 72),XtL,(R u72 Xlq 72),(R u72 Xlq 72)⟩,⟨(R u87 Xlr 87),(R (R Xxm u56 56) u120 120),(R u87 Xlr 87),(R u87 Xlr 87)⟩,⟨Xar,(R (R Xvs u56 56) u120 120),Xar,Xar⟩,⟨XdY,(R (R (R (zp false [9,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),XdY,XdY⟩⟩,⟨⟨Xls,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Xls,Xls⟩,⟨Xlt,(R (R (R XwR u56 56) u78 78) u120 120),Xlt,Xlt⟩,⟨Xeh,(zp false [3,5] [46] 0 1 (by decide)),Xeh,Xeh⟩,⟨XeZ,(zp false [17,20,23] [] 0 0 (by decide)),XeZ,XeZ⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 6 4 (by decide)),(R (R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk1.1.2.2.2.1.1⟩,⟨Xlu,(R (R (zp true [31,55] [16] 0 0 (by decide)) u56 56) u120 120),Xlu,Xlu⟩,⟨(R (R Xlv u94 94) u95 95),(zp true [19,25,61] [] 0 0 (by decide)),(R (R Xlv u94 94) u95 95),(R (R Xlv u94 94) u95 95)⟩,⟨Xlw,(zp false [23,51] [46] 0 1 (by decide)),Xlw,Xlw⟩⟩,⟨⟨Xlx,XwE,Xlx,Xlx⟩,⟨Xly,(zp true [11,14,41] [] 0 0 (by decide)),Xly,Xly⟩,⟨Xlz,(zp true [25,31,41] [] 0 0 (by decide)),Xlz,Xlz⟩,⟨(R u60 XlA 60),(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R u60 XlA 60),(R u60 XlA 60)⟩⟩,⟨⟨XlB,(zb 57 3 (by decide)),XlB,XlB⟩,⟨XlC,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),XlC,XlC⟩,⟨XdB,Xtr,XdB,XdB⟩,⟨(R u60 XlD 60),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u60 XlD 60),(R u60 XlD 60)⟩⟩,⟨⟨XlE,(zp true [14,41] [32] 0 0 (by decide)),XlE,XlE⟩,⟨(R u91 XlF 91),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R u91 XlF 91),(R u91 XlF 91)⟩,⟨(R u60 XbQ 60),(zp false [5,23] [46] 0 1 (by decide)),(R u60 XbQ 60),(R u60 XbQ 60)⟩,⟨XlG,(R (R (zp false [17,29,51] [] 0 0 (by decide)) u30 30) u94 94),XlG,XlG⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 13 4 (by decide)),(R (R (R (zp false [29,57,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),bk1.2.1.1.2.1.2⟩,⟨(R (R XlH u23 23) u27 27),(zp true [35,62] [32] 0 1 (by decide)),(R (R XlH u23 23) u27 27),(R (R XlH u23 23) u27 27)⟩,⟨XlI,(R (R XtN u56 56) u120 120),XlI,XlI⟩,⟨XbN,(R (R (zp false [29,54] [46] 0 1 (by decide)) u30 30) u94 94),XbN,XbN⟩⟩,⟨⟨(R u72 XlJ 72),XuP,(R u72 XlJ 72),(R u72 XlJ 72)⟩,⟨(R u87 XlK 87),(zp true [11,21,28] [] 0 0 (by decide)),(R u87 XlK 87),(R u87 XlK 87)⟩,⟨XlL,(zp true [25,41,62] [] 0 0 (by decide)),XlL,XlL⟩,⟨XlM,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u30 30) u94 94),XlM,XlM⟩⟩,⟨⟨XdR,(zb 61 5 (by decide)),XdR,XdR⟩,⟨Xdq,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Xdq,Xdq⟩,⟨(R u109 XlN 109),(zp true [35,41,62] [] 0 0 (by decide)),(R u109 XlN 109),(R u109 XlN 109)⟩,⟨Xfu,(R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64),Xfu,Xfu⟩⟩,⟨⟨XlO,XxE,XlO,XlO⟩,⟨(R u60 XbZ 60),(zp true [14,21,35] [] 0 0 (by decide)),(R u60 XbZ 60),(R u60 XbZ 60)⟩,⟨XlP,(zp false [9,53] [46] 0 1 (by decide)),XlP,XlP⟩,⟨(R XlQ u94 94),(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),(R XlQ u94 94),(R XlQ u94 94)⟩⟩⟩,⟨⟨⟨(R XeD u8 8),Xxr,(R XeD u8 8),(R XeD u8 8)⟩,⟨XlR,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),XlR,XlR⟩,⟨XlS,(zp true [21,25,37] [] 0 0 (by decide)),XlS,XlS⟩,⟨XlT,(R (R (zp false [3,9,29] [] 0 0 (by decide)) u30 30) u94 94),XlT,XlT⟩⟩,⟨⟨(R u87 (R u72 XlU 72) 87),(zb 42 3 (by decide)),(R u87 (R u72 XlU 72) 87),(R u87 (R u72 XlU 72) 87)⟩,⟨XlV,(zp true [11,28,41] [] 0 0 (by decide)),XlV,XlV⟩,⟨XlW,XuN,XlW,XlW⟩,⟨(R XlX u56 56),(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R XlX u56 56),(R XlX u56 56)⟩⟩,⟨⟨XlY,(zp true [11,41] [32] 0 1 (by decide)),XlY,XlY⟩,⟨XlZ,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),XlZ,XlZ⟩,⟨Xma,(zp true [37,61,62] [] 0 0 (by decide)),Xma,Xma⟩,⟨Xmb,(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u95 95),Xmb,Xmb⟩⟩,⟨⟨(R XdL u16 16),(zp true [25,31] [32] 0 1 (by decide)),(R XdL u16 16),(R XdL u16 16)⟩,⟨(R Xcq u30 30),(zp true [14,28,47] [] 0 0 (by decide)),(R Xcq u30 30),(R Xcq u30 30)⟩,⟨(R u109 XcJ 109),(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),(R u109 XcJ 109),(R u109 XcJ 109)⟩,⟨Xmc,(zp false [23,27,51] [] 0 0 (by decide)),Xmc,Xmc⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (zl 63 1 [62,61,55,47,31] (by decide)) u120 120),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk1.1.1.1.2.2.1⟩,⟨(R Xmd u95 95),XvH,(R Xmd u95 95),(R Xmd u95 95)⟩,⟨Xme,(zp true [14,31,47] [] 0 0 (by decide)),Xme,Xme⟩,⟨Xeb,(R (R (zp false [17,29] [46] 0 1 (by decide)) u30 30) u94 94),Xeb,Xeb⟩⟩,⟨⟨Xmf,Xuh,Xmf,Xmf⟩,⟨Xmg,(zp true [47,62] [16] 1 0 (by decide)),Xmg,Xmg⟩,⟨Xmh,(zp true [21,25,62] [] 0 0 (by decide)),Xmh,Xmh⟩,⟨Xmi,(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u95 95),Xmi,Xmi⟩⟩,⟨⟨(R u72 Xmj 72),XfE,(R u72 Xmj 72),(R u72 Xmj 72)⟩,⟨Xmk,(zp true [11,31,35] [] 0 0 (by decide)),Xmk,Xmk⟩,⟨Xml,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),Xml,Xml⟩,⟨Xmm,(R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64),Xmm,Xmm⟩⟩,⟨⟨Xmn,(R (R (zp true [11,55] [32] 0 0 (by decide)) u56 56) u120 120),Xmn,Xmn⟩,⟨Xmo,(R Xvn u78 78),Xmo,Xmo⟩,⟨Xmp,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Xmp,Xmp⟩,⟨(R u60 Xfp 60),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R u60 Xfp 60),(R u60 Xfp 60)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 3 2 (by decide)),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk65.1.2.1.1.1⟩,⟨(R u49 Xmq 49),(zp true [28,47] [32] 0 1 (by decide)),(R u49 Xmq 49),(R u49 Xmq 49)⟩,⟨(R (R Xmr u30 30) u64 64),(zp true [14,47,62] [] 0 0 (by decide)),(R (R Xmr u30 30) u64 64),(R (R Xmr u30 30) u64 64)⟩,⟨(R u45 Xee 45),(zp false [20,53] [46] 0 1 (by decide)),(R u45 Xee 45),(R u45 Xee 45)⟩⟩,⟨⟨Xms,(zb 27 3 (by decide)),Xms,Xms⟩,⟨Xmt,(R Xun u78 78),Xmt,Xmt⟩,⟨Xmu,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),Xmu,Xmu⟩,⟨Xmv,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),Xmv,Xmv⟩⟩,⟨⟨(R u72 Xeo 72),(zb 51 4 (by decide)),(R u72 Xeo 72),(R u72 Xeo 72)⟩,⟨(R u87 Xmw 87),(R (R Xvj u56 56) u120 120),(R u87 Xmw 87),(R u87 Xmw 87)⟩,⟨Xmx,(zp true [31,35,47] [] 0 0 (by decide)),Xmx,Xmx⟩,⟨Xmy,(R (R (R (zp false [9,29,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),Xmy,Xmy⟩⟩,⟨⟨Xmz,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),Xmz,Xmz⟩,⟨XmA,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),XmA,XmA⟩,⟨XmB,(R (R (zp false [3,29] [46] 0 1 (by decide)) u30 30) u94 94),XmB,XmB⟩,⟨XmC,(zp false [17,23,51] [] 0 0 (by decide)),XmC,XmC⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 9 4 (by decide)),(R (R (zp false [29,33,53] [] 0 0 (by decide)) u30 30) u94 94),bk65.1.2.1.2.1.1⟩,⟨XmD,(zp true [31,61] [32] 0 1 (by decide)),XmD,XmD⟩,⟨(R u49 XbP 49),Xwq,(R u49 XbP 49),(R u49 XbP 49)⟩,⟨XmE,(zp false [27,39] [40] 0 0 (by decide)),XmE,XmE⟩⟩,⟨⟨XeI,(zb 33 2 (by decide)),XeI,XeI⟩,⟨(R XmF u23 23),(zp true [11,19,25] [] 0 0 (by decide)),(R XmF u23 23),(R XmF u23 23)⟩,⟨XdM,Xug,XdM,XdM⟩,⟨XmG,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u30 30) u94 94),XmG,XmG⟩⟩,⟨⟨XmH,Xws,XmH,XmH⟩,⟨(R (R (R XmI u8 8) u23 23) u56 56),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R (R (R XmI u8 8) u23 23) u56 56),(R (R (R XmI u8 8) u23 23) u56 56)⟩,⟨(R u72 XmJ 72),(R (R XvK u56 56) u120 120),(R u72 XmJ 72),(R u72 XmJ 72)⟩,⟨(R u60 XeM 60),(R (R (R XuS u16 16) u30 30) u94 94),(R u60 XeM 60),(R u60 XeM 60)⟩⟩,⟨⟨XcR,(zp true [14,62] [16] 0 0 (by decide)),XcR,XcR⟩,⟨(R (R u91 XmK 91) u95 95),(zp true [14,19,28] [] 0 0 (by decide)),(R (R u91 XmK 91) u95 95),(R (R u91 XmK 91) u95 95)⟩,⟨Xce,(zp false [5,51] [46] 0 1 (by decide)),Xce,Xce⟩,⟨(R (R XfA u30 30) u64 64),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R (R XfA u30 30) u64 64),(R (R XfA u30 30) u64 64)⟩⟩⟩,⟨⟨⟨XmL,XtS,XmL,XmL⟩,⟨(R u91 XmM 91),(zp true [37,61] [32] 0 1 (by decide)),(R u91 XmM 91),(R u91 XmM 91)⟩,⟨XmN,(R (R Xwe u56 56) u120 120),XmN,XmN⟩,⟨XmO,(R (R (R (zp false [29,63] [46] 0 1 (by decide)) u30 30) u64 64) u94 94),XmO,XmO⟩⟩,⟨⟨XmP,(zb 39 1 (by decide)),XmP,XmP⟩,⟨XmQ,(zp true [11,21,61] [] 0 0 (by decide)),XmQ,XmQ⟩,⟨XmR,(R (R XvJ u56 56) u120 120),XmR,XmR⟩,⟨XmS,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u94 94),XmS,XmS⟩⟩,⟨⟨XmT,Xwg,XmT,XmT⟩,⟨(R u91 XmU 91),(R (R (R XuI u56 56) u78 78) u120 120),(R u91 XmU 91),(R u91 XmU 91)⟩,⟨Xah,(zp true [35,61,62] [] 0 0 (by decide)),Xah,Xah⟩,⟨(R XmV u124 124),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),(R XmV u124 124),(R XmV u124 124)⟩⟩,⟨⟨(R XmW u78 78),(R (R (zp true [19,55] [16] 1 0 (by decide)) u56 56) u120 120),(R XmW u78 78),(R XmW u78 78)⟩,⟨(R u91 Xeg 91),(zp true [14,21,62] [] 0 0 (by decide)),(R u91 Xeg 91),(R u91 Xeg 91)⟩,⟨Xdz,(R (zp false [15,24] [40] 0 0 (by decide)) u16 16),Xdz,Xdz⟩,⟨(R XeO u64 64),(R (R (zp false [20,27,29] [] 0 0 (by decide)) u30 30) u94 94),(R XeO u64 64),(R XeO u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XeX 1),XfD,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),(R u1 XeX 1)⟩,⟨XmX,(R (R (zp true [25,55] [16] 0 0 (by decide)) u56 56) u120 120),XmX,XmX⟩,⟨(R (R XmY u94 94) u95 95),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R XmY u94 94) u95 95),(R (R XmY u94 94) u95 95)⟩,⟨Xdo,(zp false [17,51] [46] 0 1 (by decide)),Xdo,Xdo⟩⟩,⟨⟨XmZ,(zb 23 2 (by decide)),XmZ,XmZ⟩,⟨Xna,(R (R (zp true [55,61] [32] 0 0 (by decide)) u56 56) u120 120),Xna,Xna⟩,⟨Xao,(R (R XvF u56 56) u120 120),Xao,Xao⟩,⟨Xcb,(zp false [3,17,23] [] 0 0 (by decide)),Xcb,Xcb⟩⟩,⟨⟨(R u72 Xnb 72),(zb 47 3 (by decide)),(R u72 Xnb 72),(R u72 Xnb 72)⟩,⟨(R Xnc u94 94),(zp true [11,31,61] [] 0 0 (by decide)),(R Xnc u94 94),(R Xnc u94 94)⟩,⟨Xbh,(zp true [28,41,47] [] 0 0 (by decide)),Xbh,Xbh⟩,⟨Xnd,(R (R (zp false [9,20,29] [] 0 0 (by decide)) u30 30) u94 94),Xnd,Xnd⟩⟩,⟨⟨Xne,(zp true [11,61] [32] 0 1 (by decide)),Xne,Xne⟩,⟨(R Xnf u30 30),(R Xtp u78 78),(R Xnf u30 30),(R Xnf u30 30)⟩,⟨XcP,(R (R Xup u56 56) u120 120),XcP,XcP⟩,⟨(R u60 Xng 60),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R u60 Xng 60),(R u60 Xng 60)⟩⟩⟩,⟨⟨⟨XeP,(zb 5 1 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),XeP⟩,⟨(R u113 Xnh 113),(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u113 Xnh 113),(R u113 Xnh 113)⟩,⟨(R (R (R Xni u16 16) u30 30) u64 64),(R (R XtJ u56 56) u120 120),(R (R (R Xni u16 16) u30 30) u64 64),(R (R (R Xni u16 16) u30 30) u64 64)⟩,⟨(R u109 Xnj 109),(R (R (zp false [23,29] [40] 0 0 (by decide)) u30 30) u94 94),(R u109 Xnj 109),(R u109 Xnj 109)⟩⟩,⟨⟨XeG,(zb 28 5 (by decide)),XeG,XeG⟩,⟨Xnk,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Xnk,Xnk⟩,⟨Xnl,(zp true [25,28,31] [] 0 0 (by decide)),Xnl,Xnl⟩,⟨Xnm,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u94 94),Xnm,Xnm⟩⟩,⟨⟨(R u72 XeA 72),(zb 53 2 (by decide)),(R u72 XeA 72),(R u72 XeA 72)⟩,⟨(R (R u87 Xnn 87) u95 95),(R (R XxB u56 56) u120 120),(R (R u87 Xnn 87) u95 95),(R (R u87 Xnn 87) u95 95)⟩,⟨Xno,(zp true [31,37,47] [] 0 0 (by decide)),Xno,Xno⟩,⟨Xnp,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Xnp,Xnp⟩⟩,⟨⟨Xnq,(zp true [14,19] [32] 0 0 (by decide)),Xnq,Xnq⟩,⟨(R Xnr u94 94),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R Xnr u94 94),(R Xnr u94 94)⟩,⟨Xcr,(zp false [3,53] [46] 0 1 (by decide)),Xcr,Xcr⟩,⟨Xns,(zp false [17,24,39] [] 0 0 (by decide)),Xns,Xns⟩⟩⟩,⟨⟨⟨Xfw,(zb 11 3 (by decide)),(R (R (R (zp false [29,39,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),Xfw⟩,⟨Xnt,(R (R (zp true [35,55] [16] 0 0 (by decide)) u56 56) u120 120),Xnt,Xnt⟩,⟨Xba,(zp true [19,31,37] [] 0 0 (by decide)),Xba,Xba⟩,⟨Xnu,(R (R (R (zp false [29,30] [46] 0 1 (by decide)) u30 30) u94 94) u95 95),Xnu,Xnu⟩⟩,⟨⟨(R Xnv u8 8),XvL,(R Xnv u8 8),(R Xnv u8 8)⟩,⟨(R Xnw u23 23),(zp true [11,19,37] [] 0 0 (by decide)),(R Xnw u23 23),(R Xnw u23 23)⟩,⟨Xnx,(zp true [25,37,47] [] 0 0 (by decide)),Xnx,Xnx⟩,⟨(R Xny u120 120),(zp false [5,18,51] [] 0 0 (by decide)),(R Xny u120 120),(R Xny u120 120)⟩⟩,⟨⟨Xcz,XfD,Xcz,Xcz⟩,⟨(R u87 Xnz 87),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R u87 Xnz 87),(R u87 Xnz 87)⟩,⟨XnA,(R (R XtG u56 56) u120 120),XnA,XnA⟩,⟨XnB,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),XnB,XnB⟩⟩,⟨⟨XnC,(zp true [19,31] [16] 1 0 (by decide)),XnC,XnC⟩,⟨XnD,(zp true [14,19,41] [] 0 0 (by decide)),XnD,XnD⟩,⟨(R XnE u124 124),(R (R (zp false [6,29] [46] 0 1 (by decide)) u30 30) u94 94),(R XnE u124 124),(R XnE u124 124)⟩,⟨XnF,(zp false [18,23,51] [] 0 0 (by decide)),XnF,XnF⟩⟩⟩,⟨⟨⟨XnG,(zb 17 2 (by decide)),XnG,XnG⟩,⟨(R u91 XnH 91),(zp true [41,47] [32] 0 1 (by decide)),(R u91 XnH 91),(R u91 XnH 91)⟩,⟨XnI,Xvk,XnI,XnI⟩,⟨XnJ,(zp false [51,53] [46] 0 1 (by decide)),XnJ,XnJ⟩⟩,⟨⟨(R u72 XnK 72),Xxh,(R u72 XnK 72),(R u72 XnK 72)⟩,⟨XnL,Xwp,XnL,XnL⟩,⟨XnM,(zp true [28,31,41] [] 0 0 (by decide)),XnM,XnM⟩,⟨XnN,(R (R (R (zp false [5,29,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),XnN,XnN⟩⟩,⟨⟨(R XnO u78 78),(zp true [11,25] [32] 0 1 (by decide)),(R XnO u78 78),(R XnO u78 78)⟩,⟨(R u91 XnP 91),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R u91 XnP 91),(R u91 XnP 91)⟩,⟨XnQ,(zp true [37,41,61] [] 0 0 (by decide)),XnQ,XnQ⟩,⟨(R u60 XnR 60),(R (R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30) u94 94) u95 95),(R u60 XnR 60),(R u60 XnR 60)⟩⟩,⟨⟨(R (R Xct u16 16) u30 30),(zp true [19,62] [32] 0 1 (by decide)),(R (R Xct u16 16) u30 30),(R (R Xct u16 16) u30 30)⟩,⟨XnS,(zp true [14,25,41] [] 0 0 (by decide)),XnS,XnS⟩,⟨XnT,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),XnT,XnT⟩,⟨XnU,(R (R (zp false [20,29,53] [] 0 0 (by decide)) u30 30) u94 94),XnU,XnU⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 0 3 (by decide)),(R (R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk65.1.1.1.1.1⟩,⟨(R u72 XnV 72),(zp true [25,61] [32] 0 1 (by decide)),(R u72 XnV 72),(R u72 XnV 72)⟩,⟨XnW,(R (R XwG u56 56) u120 120),XnW,XnW⟩,⟨XdC,(zp false [18,27] [46] 0 1 (by decide)),XdC,XdC⟩⟩,⟨⟨(R u72 Xez 72),(zb 24 3 (by decide)),(R u72 Xez 72),(R u72 Xez 72)⟩,⟨Xcw,Xvq,Xcw,Xcw⟩,⟨XnX,(R (R XtB u56 56) u120 120),XnX,XnX⟩,⟨XnY,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),XnY,XnY⟩⟩,⟨⟨(R u72 XnZ 72),(zb 48 0 (by decide)),(R u72 XnZ 72),(R u72 XnZ 72)⟩,⟨(R Xoa u94 94),XuU,(R Xoa u94 94),(R Xoa u94 94)⟩,⟨Xob,(R (R Xwm u56 56) u120 120),Xob,Xob⟩,⟨(R Xoc u120 120),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u30 30) u94 94),(R Xoc u120 120),(R Xoc u120 120)⟩⟩,⟨⟨(R u107 (R u91 Xod 91) 107),(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R u107 (R u91 Xod 91) 107),(R u107 (R u91 Xod 91) 107)⟩,⟨Xoe,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Xoe,Xoe⟩,⟨Xof,(R (R Xtv u56 56) u120 120),Xof,Xof⟩,⟨XeN,(zp false [17,18,27] [] 0 0 (by decide)),XeN,XeN⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 6 0 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.2⟩,⟨Xog,(zp true [31,41] [32] 0 1 (by decide)),Xog,Xog⟩,⟨Xoh,(zp true [19,25,41] [] 0 0 (by decide)),Xoh,Xoh⟩,⟨(R (R Xoi u16 16) u64 64),(zp false [23,33] [40] 1 0 (by decide)),(R (R Xoi u16 16) u64 64),(R (R Xoi u16 16) u64 64)⟩⟩,⟨⟨Xoj,Xtd,Xoj,Xoj⟩,⟨Xok,XuB,Xok,Xok⟩,⟨Xol,(zp true [25,31,35] [] 0 0 (by decide)),Xol,Xol⟩,⟨Xom,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u30 30) u94 94),Xom,Xom⟩⟩,⟨⟨Xon,Xyl,Xon,Xon⟩,⟨(R (R u87 Xoo 87) u95 95),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R (R u87 Xoo 87) u95 95),(R (R u87 Xoo 87) u95 95)⟩,⟨Xop,(zp true [31,38,41] [] 0 0 (by decide)),Xop,Xop⟩,⟨Xoq,(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Xoq,Xoq⟩⟩,⟨⟨Xor,(zp true [14,31] [16] 1 0 (by decide)),Xor,Xor⟩,⟨(R u91 Xos 91),(R XtT u78 78),(R u91 Xos 91),(R u91 Xos 91)⟩,⟨XcF,(zp false [5,17] [46] 0 1 (by decide)),XcF,XcF⟩,⟨Xot,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Xot,Xot⟩⟩⟩,⟨⟨⟨Xfd,XwP,(R (R (zp false [29,53,57] [] 0 0 (by decide)) u30 30) u94 94),Xfd⟩,⟨Xou,(zp true [35,61] [32] 0 0 (by decide)),Xou,Xou⟩,⟨Xov,XwK,Xov,Xov⟩,⟨(R u49 XdG 49),(R (R (zp false [29,39] [46] 0 1 (by decide)) u30 30) u94 94),(R u49 XdG 49),(R u49 XdG 49)⟩⟩,⟨⟨(R u72 Xow 72),(zb 37 1 (by decide)),(R u72 Xow 72),(R u72 Xow 72)⟩,⟨Xox,Xwa,Xox,Xox⟩,⟨Xoy,(zp true [25,41,47] [] 0 0 (by decide)),Xoy,Xoy⟩,⟨Xoz,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u94 94),Xoz,Xoz⟩⟩,⟨⟨XbK,Xtz,XbK,XbK⟩,⟨(R u72 XoA 72),(R XtA u78 78),(R u72 XoA 72),(R u72 XoA 72)⟩,⟨(R XoB u120 120),(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R XoB u120 120),(R XoB u120 120)⟩,⟨XoC,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),XoC,XoC⟩⟩,⟨⟨Xaa,(zp true [19,35] [32] 0 0 (by decide)),Xaa,Xaa⟩,⟨(R u60 XoD 60),(zp true [14,19,62] [] 0 0 (by decide)),(R u60 XoD 60),(R u60 XoD 60)⟩,⟨Xdl,(zp false [9,20] [46] 0 1 (by decide)),Xdl,Xdl⟩,⟨(R Xfh u94 94),(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),(R Xfh u94 94),(R Xfh u94 94)⟩⟩⟩,⟨⟨⟨(R XoE u8 8),(zb 18 1 (by decide)),(R XoE u8 8),(R XoE u8 8)⟩,⟨XoF,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),XoF,XoF⟩,⟨XoG,XxC,XoG,XoG⟩,⟨XoH,(zp false [3,5,23] [] 0 0 (by decide)),XoH,XoH⟩⟩,⟨⟨(R u72 XoI 72),(zb 41 5 (by decide)),(R u72 XoI 72),(R u72 XoI 72)⟩,⟨XaS,(zp true [11,25,61] [] 0 0 (by decide)),XaS,XaS⟩,⟨XoJ,(zp true [28,31,62] [] 0 0 (by decide)),XoJ,XoJ⟩,⟨XoK,(R (R (R (zp false [6,29,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),XoK,XoK⟩⟩,⟨⟨(R XoL u78 78),(zp true [11,31] [32] 0 1 (by decide)),(R XoL u78 78),(R XoL u78 78)⟩,⟨Xau,(R (R (R XtQ u56 56) u78 78) u120 120),Xau,Xau⟩,⟨Xby,(zp true [37,47,62] [] 0 0 (by decide)),Xby,Xby⟩,⟨XoM,(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30) u94 94),XoM,XoM⟩⟩,⟨⟨(R XoN u16 16),(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),(R XoN u16 16),(R XoN u16 16)⟩,⟨(R XoO u124 124),(zp true [14,25,62] [] 0 0 (by decide)),(R XoO u124 124),(R XoO u124 124)⟩,⟨XbG,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),XbG,XbG⟩,⟨(R XoP u95 95),(R (R (zp false [23,24,29] [] 0 0 (by decide)) u30 30) u94 94),(R XoP u95 95),(R XoP u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,Xyb,(R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk65.1.1.2.1.1⟩,⟨(R XbS u78 78),(zp true [28,31] [32] 0 1 (by decide)),(R XbS u78 78),(R XbS u78 78)⟩,⟨(R (R XoQ u23 23) u27 27),(zp true [14,41,61] [] 0 0 (by decide)),(R (R XoQ u23 23) u27 27),(R (R XoQ u23 23) u27 27)⟩,⟨XdQ,(R (R (zp false [20,29] [40] 1 0 (by decide)) u30 30) u94 94),XdQ,XdQ⟩⟩,⟨⟨Xep,(zb 25 2 (by decide)),Xep,Xep⟩,⟨XoR,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),XoR,XoR⟩,⟨Xcu,XuJ,Xcu,Xcu⟩,⟨Xbp,(zp false [3,18,51] [] 0 0 (by decide)),Xbp,Xbp⟩⟩,⟨⟨(R u72 XoS 72),(zb 48 5 (by decide)),(R u72 XoS 72),(R u72 XoS 72)⟩,⟨(R u87 XoT 87),(zp true [11,41,47] [] 0 0 (by decide)),(R u87 XoT 87),(R u87 XoT 87)⟩,⟨XoU,(R (R XwC u56 56) u120 120),XoU,XoU⟩,⟨(R (R XoV u23 23) u56 56),(R (R (zp false [9,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R (R XoV u23 23) u56 56),(R (R XoV u23 23) u56 56)⟩⟩,⟨⟨XoW,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),XoW,XoW⟩,⟨XoX,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),XoX,XoX⟩,⟨Xal,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Xal,Xal⟩,⟨Xfk,(R (R (zp false [17,20,29] [] 0 0 (by decide)) u30 30) u94 94),Xfk,Xfk⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 6 5 (by decide)),(R (R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk1.1.2.1.1.2.1⟩,⟨Xbg,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),Xbg,Xbg⟩,⟨(R (R XoY u94 94) u95 95),XtY,(R (R XoY u94 94) u95 95),(R (R XoY u94 94) u95 95)⟩,⟨XoZ,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),XoZ,XoZ⟩⟩,⟨⟨Xew,Xts,Xew,Xew⟩,⟨Xpa,(zp true [11,14,47] [] 0 0 (by decide)),Xpa,Xpa⟩,⟨XbF,(zp true [25,31,47] [] 0 0 (by decide)),XbF,XbF⟩,⟨(R u60 Xpb 60),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u60 Xpb 60),(R u60 Xpb 60)⟩⟩,⟨⟨Xpc,XfG,Xpc,Xpc⟩,⟨(R (R Xpd u8 8) u23 23),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R (R Xpd u8 8) u23 23),(R (R Xpd u8 8) u23 23)⟩,⟨(R (R Xpe u8 8) u56 56),(zp true [31,41,47] [] 0 0 (by decide)),(R (R Xpe u8 8) u56 56),(R (R Xpe u8 8) u56 56)⟩,⟨(R u60 Xdi 60),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u60 Xdi 60),(R u60 Xdi 60)⟩⟩,⟨⟨Xpf,(zp true [14,47] [16] 1 0 (by decide)),Xpf,Xpf⟩,⟨(R (R u91 Xpg 91) u95 95),(R (R (R Xwl u56 56) u78 78) u120 120),(R (R u91 Xpg 91) u95 95),(R (R u91 Xpg 91) u95 95)⟩,⟨Xph,(zp false [5,27] [46] 0 1 (by decide)),Xph,Xph⟩,⟨(R Xpi u64 64),(R (R (zp false [17,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R Xpi u64 64),(R Xpi u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 13 5 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R Xpj u23 23),(zp true [37,41] [16] 1 0 (by decide)),(R Xpj u23 23),(R Xpj u23 23)⟩,⟨Xpk,(zp true [19,37,62] [] 0 0 (by decide)),Xpk,Xpk⟩,⟨Xpl,(R (R (zp false [29,57] [46] 0 1 (by decide)) u30 30) u94 94),Xpl,Xpl⟩⟩,⟨⟨Xpm,(zb 38 1 (by decide)),Xpm,Xpm⟩,⟨(R u87 Xpn 87),(zp true [11,21,37] [] 0 0 (by decide)),(R u87 Xpn 87),(R u87 Xpn 87)⟩,⟨Xpo,(R (R XxG u56 56) u120 120),Xpo,Xpo⟩,⟨Xpp,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u30 30) u94 94),Xpp,Xpp⟩⟩,⟨⟨XaV,XvR,XaV,XaV⟩,⟨(R Xpq u27 27),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R Xpq u27 27),(R Xpq u27 27)⟩,⟨(R u109 Xpr 109),(R (R XvY u56 56) u120 120),(R u109 Xpr 109),(R u109 Xpr 109)⟩,⟨Xps,(R (R (R Xxk u16 16) u30 30) u94 94),Xps,Xps⟩⟩,⟨⟨Xpt,(zp true [19,47] [16] 1 0 (by decide)),Xpt,Xpt⟩,⟨(R u60 Xpu 60),(zp true [14,21,37] [] 0 0 (by decide)),(R u60 Xpu 60),(R u60 Xpu 60)⟩,⟨Xbs,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Xbs,Xbs⟩,⟨Xpv,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Xpv,Xpv⟩⟩⟩,⟨⟨⟨(R u72 Xpw 72),(zb 18 5 (by decide)),(R u72 Xpw 72),(R u72 Xpw 72)⟩,⟨Xpx,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),Xpx,Xpx⟩,⟨Xpy,(zp true [21,25,41] [] 0 0 (by decide)),Xpy,Xpy⟩,⟨Xpz,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Xpz,Xpz⟩⟩,⟨⟨(R u87 XpA 87),Xxw,(R u87 XpA 87),(R u87 XpA 87)⟩,⟨XpB,(zp true [11,28,47] [] 0 0 (by decide)),XpB,XpB⟩,⟨XpC,(R (R XvX u56 56) u120 120),XpC,XpC⟩,⟨(R XpD u56 56),(R (R (zp false [9,15,30] [] 0 0 (by decide)) u16 16) u95 95),(R XpD u56 56),(R XpD u56 56)⟩⟩,⟨⟨Xbm,(zp true [11,47] [16] 1 0 (by decide)),Xbm,Xbm⟩,⟨XpE,(R Xwh u78 78),XpE,XpE⟩,⟨XpF,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),XpF,XpF⟩,⟨(R u107 (R u91 XpG 91) 107),(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u95 95),(R u107 (R u91 XpG 91) 107),(R u107 (R u91 XpG 91) 107)⟩⟩,⟨⟨XpH,(zp true [25,35] [16] 1 0 (by decide)),XpH,XpH⟩,⟨(R Xdu u30 30),(R (R Xtf u56 56) u120 120),(R Xdu u30 30),(R Xdu u30 30)⟩,⟨XdN,(zp false [17,18] [46] 0 1 (by decide)),XdN,XdN⟩,⟨XpI,(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),XpI,XpI⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R XwL u120 120) u124 124),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk1.1.1.2.1.2.1⟩,⟨(R XpJ u95 95),XwQ,(R XpJ u95 95),(R XpJ u95 95)⟩,⟨(R (R XpK u94 94) u95 95),(R (R Xuo u56 56) u120 120),(R (R XpK u94 94) u95 95),(R (R XpK u94 94) u95 95)⟩,⟨Xaf,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),Xaf,Xaf⟩⟩,⟨⟨(R u72 XeJ 72),(zb 20 5 (by decide)),(R u72 XeJ 72),(R u72 XeJ 72)⟩,⟨XpL,(zp true [47,62] [32] 0 1 (by decide)),XpL,XpL⟩,⟨XpM,(zp true [21,28,37] [] 0 0 (by decide)),XpM,XpM⟩,⟨XpN,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),XpN,XpN⟩⟩,⟨⟨(R u72 XpO 72),Xvy,(R u72 XpO 72),(R u72 XpO 72)⟩,⟨XpP,(zp true [11,31,37] [] 0 0 (by decide)),XpP,XpP⟩,⟨XpQ,(zp true [28,37,61] [] 0 0 (by decide)),XpQ,XpQ⟩,⟨XpR,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u30 30) u94 94),XpR,XpR⟩⟩,⟨⟨XpS,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),XpS,XpS⟩,⟨XpT,(R (R (R Xwx u56 56) u78 78) u120 120),XpT,XpT⟩,⟨XaJ,(R (R Xxv u56 56) u120 120),XaJ,XaJ⟩,⟨(R (R u60 Xfz 60) u64 64),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R (R u60 Xfz 60) u64 64),(R (R u60 Xfz 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Xfi 65),(zb 3 4 (by decide)),(R (R (zp false [27,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u65 Xfi 65)⟩,⟨(R u113 Xad 113),(R (R (zp true [28,55] [16] 0 0 (by decide)) u56 56) u120 120),(R u113 Xad 113),(R u113 Xad 113)⟩,⟨(R (R (R XcE u16 16) u30 30) u64 64),(R (R XvN u56 56) u120 120),(R (R (R XcE u16 16) u30 30) u64 64),(R (R (R XcE u16 16) u30 30) u64 64)⟩,⟨(R u109 Xai 109),(zp false [20,57] [46] 0 1 (by decide)),(R u109 Xai 109),(R u109 Xai 109)⟩⟩,⟨⟨XpU,Xvp,XpU,XpU⟩,⟨XpV,(R Xvv u78 78),XpV,XpV⟩,⟨XpW,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120),XpW,XpW⟩,⟨XpX,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u30 30) u94 94),XpX,XpX⟩⟩,⟨⟨(R u72 Xeu 72),(zb 51 5 (by decide)),(R u72 Xeu 72),(R u72 Xeu 72)⟩,⟨(R u87 XpY 87),(zp true [11,47,61] [] 0 0 (by decide)),(R u87 XpY 87),(R u87 XpY 87)⟩,⟨XpZ,(R (R Xul u56 56) u120 120),XpZ,XpZ⟩,⟨(R u87 Xqa 87),(zp false [9,33,57] [] 0 0 (by decide)),(R u87 Xqa 87),(R u87 Xqa 87)⟩⟩,⟨⟨(R XdH u16 16),(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),(R XdH u16 16),(R XdH u16 16)⟩,⟨(R XcA u94 94),(R XvW u78 78),(R XcA u94 94),(R XcA u94 94)⟩,⟨Xbo,(R (zp false [3,30] [46] 0 1 (by decide)) u95 95),Xbo,Xbo⟩,⟨Xfn,(zp false [17,23,53] [] 0 0 (by decide)),Xfn,Xfn⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,XxD,(R (R (R XvC u30 30) u64 64) u94 94),bk65.1.2.2.1.2.1⟩,⟨Xqb,(zp true [31,62] [16] 1 0 (by decide)),Xqb,Xqb⟩,⟨(R u113 XcS 113),(R (R Xxy u56 56) u120 120),(R u113 XcS 113),(R u113 XcS 113)⟩,⟨XcC,(zp false [27,39] [46] 0 1 (by decide)),XcC,XcC⟩⟩,⟨⟨(R Xqc u8 8),(zb 33 3 (by decide)),(R Xqc u8 8),(R Xqc u8 8)⟩,⟨(R Xqd u23 23),XwV,(R Xqd u23 23),(R Xqd u23 23)⟩,⟨Xqe,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),Xqe,Xqe⟩,⟨Xqf,(zp false [5,17,53] [] 0 0 (by decide)),Xqf,Xqf⟩⟩,⟨⟨Xqg,XxA,Xqg,Xqg⟩,⟨(R u87 Xag 87),(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),(R u87 Xag 87),(R u87 Xag 87)⟩,⟨Xqh,(zp true [31,47,61] [] 0 0 (by decide)),Xqh,Xqh⟩,⟨(R u60 Xqi 60),(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u95 95),(R u60 Xqi 60),(R u60 Xqi 60)⟩⟩,⟨⟨XdV,(zp true [14,62] [32] 0 0 (by decide)),XdV,XdV⟩,⟨(R (R u91 Xqj 91) u95 95),(zp true [14,19,31] [] 0 0 (by decide)),(R (R u91 Xqj 91) u95 95),(R (R u91 Xqj 91) u95 95)⟩,⟨Xdh,(zp false [5,57] [46] 0 1 (by decide)),Xdh,Xdh⟩,⟨Xqk,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Xqk,Xqk⟩⟩⟩,⟨⟨⟨Xql,Xva,Xql,Xql⟩,⟨(R u91 Xqm 91),(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u91 Xqm 91),(R u91 Xqm 91)⟩,⟨Xqn,Xxn,Xqn,Xqn⟩,⟨Xqo,(R (zp false [30,33] [46] 0 1 (by decide)) u95 95),Xqo,Xqo⟩⟩,⟨⟨(R (R Xqp u8 8) u23 23),(zb 39 2 (by decide)),(R (R Xqp u8 8) u23 23),(R (R Xqp u8 8) u23 23)⟩,⟨XdO,(zp true [11,21,62] [] 0 0 (by decide)),XdO,XdO⟩,⟨Xqq,(zp true [25,61,62] [] 0 0 (by decide)),Xqq,Xqq⟩,⟨Xqr,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u30 30) u94 94),Xqr,Xqr⟩⟩,⟨⟨Xdb,Xxp,Xdb,Xdb⟩,⟨(R u91 Xqs 91),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u91 Xqs 91),(R u91 Xqs 91)⟩,⟨Xbk,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Xbk,Xbk⟩,⟨Xqt,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Xqt,Xqt⟩⟩,⟨⟨(R (R Xdj u16 16) u30 30),(R (R (zp true [19,55] [32] 0 0 (by decide)) u56 56) u120 120),(R (R Xdj u16 16) u30 30),(R (R Xdj u16 16) u30 30)⟩,⟨(R u91 Xqu 91),(zp true [14,25,28] [] 0 0 (by decide)),(R u91 Xqu 91),(R u91 Xqu 91)⟩,⟨XaD,(R (zp false [15,27] [40] 0 0 (by decide)) u16 16),XaD,XaD⟩,⟨Xqv,(R (R (zp false [20,29,33] [] 0 0 (by decide)) u30 30) u94 94),Xqv,Xqv⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,XvQ,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u30 30) u94 94),bk65.1.1.1.1.2.1⟩,⟨(R u72 Xqw 72),(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u72 Xqw 72),(R u72 Xqw 72)⟩,⟨(R Xqx u94 94),(zp true [14,35,61] [] 0 0 (by decide)),(R Xqx u94 94),(R Xqx u94 94)⟩,⟨Xas,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Xas,Xas⟩⟩,⟨⟨Xqy,(zb 23 4 (by decide)),Xqy,Xqy⟩,⟨Xqz,(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),Xqz,Xqz⟩,⟨XqA,(zp true [21,28,61] [] 0 0 (by decide)),XqA,XqA⟩,⟨XqB,(zp false [3,17,27] [] 0 0 (by decide)),XqB,XqB⟩⟩,⟨⟨(R u72 XqC 72),XuE,(R u72 XqC 72),(R u72 XqC 72)⟩,⟨(R XqD u94 94),(zp true [11,35,41] [] 0 0 (by decide)),(R XqD u94 94),(R XqD u94 94)⟩,⟨XqE,(R (R XtU u56 56) u120 120),XqE,XqE⟩,⟨(R XqF u120 120),(R (R (zp false [9,23,29] [] 0 0 (by decide)) u30 30) u94 94),(R XqF u120 120),(R XqF u120 120)⟩⟩,⟨⟨(R u107 (R u91 XqG 91) 107),(zp true [11,62] [32] 0 1 (by decide)),(R u107 (R u91 XqG 91) 107),(R u107 (R u91 XqG 91) 107)⟩,⟨(R XqH u30 30),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R XqH u30 30),(R XqH u30 30)⟩,⟨XdT,(R (R Xvx u56 56) u120 120),XdT,XdT⟩,⟨(R (R u60 Xfg 60) u64 64),(R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64),(R (R u60 Xfg 60) u64 64),(R (R u60 Xfg 60) u64 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,Xxo,(zp false [27,39,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨XqI,(zp true [31,35] [16] 1 0 (by decide)),XqI,XqI⟩,⟨XqJ,(zp true [19,25,28] [] 0 0 (by decide)),XqJ,XqJ⟩,⟨Xbl,(R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u94 94),Xbl,Xbl⟩⟩,⟨⟨Xeq,(zb 30 1 (by decide)),Xeq,Xeq⟩,⟨XqK,(R Xtt u78 78),XqK,XqK⟩,⟨XqL,(zp true [25,28,41] [] 0 0 (by decide)),XqL,XqL⟩,⟨XqM,(R (R (zp false [3,29,51] [] 0 0 (by decide)) u30 30) u94 94),XqM,XqM⟩⟩,⟨⟨(R u72 Xdp 72),(zb 53 4 (by decide)),(R u72 Xdp 72),(R u72 Xdp 72)⟩,⟨(R (R u87 XqN 87) u95 95),Xtl,(R (R u87 XqN 87) u95 95),(R (R u87 XqN 87) u95 95)⟩,⟨XqO,(R (R Xvt u56 56) u120 120),XqO,XqO⟩,⟨XqP,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),XqP,XqP⟩⟩,⟨⟨XqQ,(zp true [14,19] [32] 0 1 (by decide)),XqQ,XqQ⟩,⟨(R XqR u94 94),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R XqR u94 94),(R XqR u94 94)⟩,⟨Xdv,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Xdv,Xdv⟩,⟨XqS,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u30 30) u94 94),XqS,XqS⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 11 4 (by decide)),(R (R (zp false [29,51,53] [] 0 0 (by decide)) u30 30) u94 94),bk65.1.2.2.2.1.1⟩,⟨XqT,(R (R (zp true [35,55] [32] 0 0 (by decide)) u56 56) u120 120),XqT,XqT⟩,⟨Xcd,(zp true [19,31,47] [] 0 0 (by decide)),Xcd,Xcd⟩,⟨XqU,(R (R (zp false [29,33] [40] 0 0 (by decide)) u30 30) u94 94),XqU,XqU⟩⟩,⟨⟨XqV,XwU,XqV,XqV⟩,⟨(R u87 XqW 87),(zp true [11,19,38] [] 0 0 (by decide)),(R u87 XqW 87),(R u87 XqW 87)⟩,⟨XqX,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u120 120),XqX,XqX⟩,⟨(R XqY u124 124),(zp false [5,20,23] [] 0 0 (by decide)),(R XqY u124 124),(R XqY u124 124)⟩⟩,⟨⟨XdD,Xut,XdD,XdD⟩,⟨(R u87 (R u72 Xcm 72) 87),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u87 (R u72 Xcm 72) 87),(R u87 (R u72 Xcm 72) 87)⟩,⟨(R u72 XbI 72),(zp true [31,61,62] [] 0 0 (by decide)),(R u72 XbI 72),(R u72 XbI 72)⟩,⟨XqZ,(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),XqZ,XqZ⟩⟩,⟨⟨Xdf,(zp true [19,31] [32] 0 1 (by decide)),Xdf,Xdf⟩,⟨(R u60 XcO 60),(zp true [14,19,47] [] 0 0 (by decide)),(R u60 XcO 60),(R u60 XcO 60)⟩,⟨Xra,(zp false [6,39] [46] 0 1 (by decide)),Xra,Xra⟩,⟨Xrb,(zp false [18,23,53] [] 0 0 (by decide)),Xrb,Xrb⟩⟩⟩,⟨⟨⟨Xrc,(zb 17 4 (by decide)),Xrc,Xrc⟩,⟨Xrd,(R (R (zp true [41,55] [16] 0 0 (by decide)) u56 56) u120 120),Xrd,Xrd⟩,⟨Xek,(zp true [19,47,62] [] 0 0 (by decide)),Xek,Xek⟩,⟨Xre,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),Xre,Xre⟩⟩,⟨⟨(R u87 (R u72 Xrf 72) 87),XtW,(R u87 (R u72 Xrf 72) 87),(R u87 (R u72 Xrf 72) 87)⟩,⟨Xrg,(zp true [11,25,41] [] 0 0 (by decide)),Xrg,Xrg⟩,⟨Xrh,(zp true [28,31,47] [] 0 0 (by decide)),Xrh,Xrh⟩,⟨Xri,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),Xri,Xri⟩⟩,⟨⟨(R Xrj u78 78),(zp true [11,28] [16] 1 0 (by decide)),(R Xrj u78 78),(R Xrj u78 78)⟩,⟨(R u91 Xrk 91),(R XvS u78 78),(R u91 Xrk 91),(R u91 Xrk 91)⟩,⟨Xrl,(zp true [37,41,62] [] 0 0 (by decide)),Xrl,Xrl⟩,⟨(R u60 Xfx 60),(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R u60 Xfx 60),(R u60 Xfx 60)⟩⟩,⟨⟨(R Xdx u30 30),(zp true [21,47] [16] 1 0 (by decide)),(R Xdx u30 30),(R Xdx u30 30)⟩,⟨Xrm,(zp true [14,25,47] [] 0 0 (by decide)),Xrm,Xrm⟩,⟨Xrn,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Xrn,Xrn⟩,⟨(R Xro u95 95),(R (R (zp false [20,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R Xro u95 95),(R Xro u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,Xyl,(R (R (zp false [24,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk65.1.1.1.1.2.2⟩,⟨(R u72 XaP 72),XvV,(R u72 XaP 72),(R u72 XaP 72)⟩,⟨Xrp,(zp true [14,38,61] [] 0 0 (by decide)),Xrp,Xrp⟩,⟨XaG,(R (R (zp false [18,29] [46] 0 1 (by decide)) u30 30) u94 94),XaG,XaG⟩⟩,⟨⟨XeF,(zb 24 4 (by decide)),XeF,XeF⟩,⟨Xrq,XwA,Xrq,Xrq⟩,⟨Xrr,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),Xrr,Xrr⟩,⟨Xrs,(zp false [3,18,23] [] 0 0 (by decide)),Xrs,Xrs⟩⟩,⟨⟨(R u72 Xrt 72),(zb 48 1 (by decide)),(R u72 Xrt 72),(R u72 Xrt 72)⟩,⟨(R Xru u94 94),(R (R Xwd u56 56) u120 120),(R Xru u94 94),(R Xru u94 94)⟩,⟨Xrv,Xxu,Xrv,Xrv⟩,⟨Xrw,(zp false [9,27,39] [] 0 0 (by decide)),Xrw,Xrw⟩⟩,⟨⟨XbA,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),XbA,XbA⟩,⟨Xrx,(R XvI u78 78),Xrx,Xrx⟩,⟨Xca,XuD,Xca,Xca⟩,⟨Xry,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u30 30) u94 94),Xry,Xry⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 6 1 (by decide)),(R (R (R (zp false [29,30,33] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk1.1.2.2.1.1⟩,⟨Xrz,(zp true [31,47] [16] 1 0 (by decide)),Xrz,Xrz⟩,⟨(R (R XrA u94 94) u95 95),Xwb,(R (R XrA u94 94) u95 95),(R (R XrA u94 94) u95 95)⟩,⟨(R (R XrB u16 16) u64 64),(zp false [23,33] [46] 0 1 (by decide)),(R (R XrB u16 16) u64 64),(R (R XrB u16 16) u64 64)⟩⟩,⟨⟨XrC,Xum,XrC,XrC⟩,⟨XrD,(zp true [11,14,28] [] 0 0 (by decide)),XrD,XrD⟩,⟨XrE,(zp true [25,31,37] [] 0 0 (by decide)),XrE,XrE⟩,⟨XrF,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),XrF,XrF⟩⟩,⟨⟨XrG,(zb 54 5 (by decide)),XrG,XrG⟩,⟨(R (R u87 XrH 87) u95 95),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R (R u87 XrH 87) u95 95),(R (R u87 XrH 87) u95 95)⟩,⟨XrI,(R (R XwD u56 56) u120 120),XrI,XrI⟩,⟨Xcf,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Xcf,Xcf⟩⟩,⟨⟨XrJ,(zp true [14,31] [32] 0 1 (by decide)),XrJ,XrJ⟩,⟨(R u91 XrK 91),(R (R (R Xvc u56 56) u78 78) u120 120),(R u91 XrK 91),(R u91 XrK 91)⟩,⟨(R u60 XdJ 60),(zp false [5,18] [46] 0 1 (by decide)),(R u60 XdJ 60),(R u60 XdJ 60)⟩,⟨XrL,(R (R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u94 94) u95 95),XrL,XrL⟩⟩⟩,⟨⟨⟨Xfo,XtC,(R (R (R (zp false [29,53,63] [] 0 0 (by decide)) u30 30) u64 64) u94 94),Xfo⟩,⟨Xdm,(zp true [35,61] [32] 0 1 (by decide)),Xdm,Xdm⟩,⟨XrM,(R (R (zp true [19,35,55] [] 0 0 (by decide)) u56 56) u120 120),XrM,XrM⟩,⟨XaK,(R (R (zp false [29,51] [46] 0 1 (by decide)) u30 30) u94 94),XaK,XaK⟩⟩,⟨⟨(R u72 XrN 72),(zb 37 3 (by decide)),(R u72 XrN 72),(R u72 XrN 72)⟩,⟨XrO,Xxi,XrO,XrO⟩,⟨XrP,(R (R Xwy u56 56) u120 120),XrP,XrP⟩,⟨XrQ,(zp false [5,23,51] [] 0 0 (by decide)),XrQ,XrQ⟩⟩,⟨⟨XcN,XuH,XcN,XcN⟩,⟨(R u72 XrR 72),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R u72 XrR 72),(R u72 XrR 72)⟩,⟨(R u45 XaT 45),(zp true [35,41,47] [] 0 0 (by decide)),(R u45 XaT 45),(R u45 XaT 45)⟩,⟨XrS,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),XrS,XrS⟩⟩,⟨⟨Xbd,(zp true [19,35] [32] 0 1 (by decide)),Xbd,Xbd⟩,⟨XrT,(zp true [14,21,25] [] 0 0 (by decide)),XrT,XrT⟩,⟨Xap,(R (R (zp false [9,29] [46] 0 1 (by decide)) u30 30) u94 94),Xap,Xap⟩,⟨(R XrU u94 94),(R (R (zp false [18,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R XrU u94 94),(R XrU u94 94)⟩⟩⟩,⟨⟨⟨XrV,(zb 18 2 (by decide)),XrV,XrV⟩,⟨XrW,(zp true [41,61] [32] 0 1 (by decide)),XrW,XrW⟩,⟨Xbe,(zp true [21,25,28] [] 0 0 (by decide)),Xbe,Xbe⟩,⟨XrX,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u30 30) u94 94),XrX,XrX⟩⟩,⟨⟨(R u87 (R u72 XrY 72) 87),(zb 42 0 (by decide)),(R u87 (R u72 XrY 72) 87),(R u87 (R u72 XrY 72) 87)⟩,⟨XrZ,Xti,XrZ,XrZ⟩,⟨Xsa,(zp true [28,35,38] [] 0 0 (by decide)),Xsa,Xsa⟩,⟨XaO,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),XaO,XaO⟩⟩,⟨⟨(R Xsb u78 78),(zp true [11,35] [32] 0 1 (by decide)),(R Xsb u78 78),(R Xsb u78 78)⟩,⟨Xsc,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Xsc,Xsc⟩,⟨Xsd,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120),Xsd,Xsd⟩,⟨Xse,(R (R (R Xwr u16 16) u30 30) u94 94),Xse,Xse⟩⟩,⟨⟨(R XbE u16 16),Xux,(R XbE u16 16),(R XbE u16 16)⟩,⟨Xsf,(zp true [14,28,38] [] 0 0 (by decide)),Xsf,Xsf⟩,⟨Xsg,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),Xsg,Xsg⟩,⟨Xsh,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u30 30) u94 94),Xsh,Xsh⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,XfF,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk65.1.1.2.2.2.1⟩,⟨(R u49 Xsi 49),(zp true [28,35] [16] 0 0 (by decide)),(R u49 Xsi 49),(R u49 Xsi 49)⟩,⟨(R (R Xsj u23 23) u27 27),(zp true [14,41,62] [] 0 0 (by decide)),(R (R Xsj u23 23) u27 27),(R (R Xsj u23 23) u27 27)⟩,⟨(R u45 XaU 45),(R (R (zp false [20,29] [46] 0 1 (by decide)) u30 30) u94 94),(R u45 XaU 45),(R u45 XaU 45)⟩⟩,⟨⟨Xsk,(zb 25 4 (by decide)),Xsk,Xsk⟩,⟨Xsl,(R XxI u78 78),Xsl,Xsl⟩,⟨Xdy,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),Xdy,Xdy⟩,⟨Xsm,(zp false [3,23,27] [] 0 0 (by decide)),Xsm,Xsm⟩⟩,⟨⟨(R u72 Xsn 72),(zb 51 0 (by decide)),(R u72 Xsn 72),(R u72 Xsn 72)⟩,⟨(R u87 Xso 87),(R (R Xub u56 56) u120 120),(R u87 Xso 87),(R u87 Xso 87)⟩,⟨Xsp,XxK,Xsp,Xsp⟩,⟨(R (R Xsq u23 23) u56 56),(R (R (zp false [9,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R (R Xsq u23 23) u56 56),(R (R Xsq u23 23) u56 56)⟩⟩,⟨⟨(R Xsr u16 16),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Xsr u16 16),(R Xsr u16 16)⟩,⟨Xss,(R XtE u78 78),Xss,Xss⟩,⟨Xst,(zp false [3,17] [46] 0 1 (by decide)),Xst,Xst⟩,⟨Xfv,(zp false [17,20,53] [] 0 0 (by decide)),Xfv,Xfv⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,Xvl,(R (R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u94 94) u95 95),bk65.1.2.1.2.1.2⟩,⟨Xsu,(R (R (zp true [31,55] [32] 0 0 (by decide)) u56 56) u120 120),Xsu,Xsu⟩,⟨(R Xsv u95 95),(zp true [19,28,31] [] 0 0 (by decide)),(R Xsv u95 95),(R Xsv u95 95)⟩,⟨Xsw,(R (R (zp false [27,29] [46] 0 1 (by decide)) u30 30) u94 94),Xsw,Xsw⟩⟩,⟨⟨Xsx,XfF,Xsx,Xsx⟩,⟨XaE,(R (R XvM u56 56) u120 120),XaE,XaE⟩,⟨XcI,(R (R Xwi u56 56) u120 120),XcI,XcI⟩,⟨(R u60 Xsy 60),(R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64),(R u60 Xsy 60),(R u60 Xsy 60)⟩⟩,⟨⟨Xsz,Xxl,Xsz,Xsz⟩,⟨(R (R XsA u23 23) u56 56),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R (R XsA u23 23) u56 56),(R (R XsA u23 23) u56 56)⟩,⟨(R (R XsB u8 8) u56 56),(R (R XuA u56 56) u120 120),(R (R XsB u8 8) u56 56),(R (R XsB u8 8) u56 56)⟩,⟨XsC,(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),XsC,XsC⟩⟩,⟨⟨XsD,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),XsD,XsD⟩,⟨(R (R u91 XsE 91) u95 95),(R (R (R Xxt u56 56) u78 78) u120 120),(R (R u91 XsE 91) u95 95),(R (R u91 XsE 91) u95 95)⟩,⟨(R u60 XcT 60),(R (R (zp false [5,29] [40] 1 0 (by decide)) u30 30) u94 94),(R u60 XcT 60),(R u60 XcT 60)⟩,⟨(R (R XeU u30 30) u64 64),(R (R (zp false [17,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R (R XeU u30 30) u64 64),(R (R XeU u30 30) u64 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,XuK,(zp false [33,39,57] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R XsF u27 27),(zp true [37,41] [32] 0 1 (by decide)),(R XsF u27 27),(R XsF u27 27)⟩,⟨XsG,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u56 56) u120 120),XsG,XsG⟩,⟨XsH,(R (R (R (zp false [29,63] [40] 0 0 (by decide)) u30 30) u64 64) u94 94),XsH,XsH⟩⟩,⟨⟨(R Xey u78 78),(zb 38 2 (by decide)),(R Xey u78 78),(R Xey u78 78)⟩,⟨XsI,(zp true [11,21,41] [] 0 0 (by decide)),XsI,XsI⟩,⟨XsJ,Xtq,XsJ,XsJ⟩,⟨XsK,(R (zp false [5,27,63] [] 0 0 (by decide)) u64 64),XsK,XsK⟩⟩,⟨⟨XsL,Xxb,XsL,XsL⟩,⟨(R XsM u27 27),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R XsM u27 27),(R XsM u27 27)⟩,⟨(R u109 XsN 109),(zp true [35,47,61] [] 0 0 (by decide)),(R u109 XsN 109),(R u109 XsN 109)⟩,⟨(R XsO u124 124),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u95 95),(R XsO u124 124),(R XsO u124 124)⟩⟩,⟨⟨XsP,Xto,XsP,XsP⟩,⟨(R XsQ u27 27),(zp true [14,21,41] [] 0 0 (by decide)),(R XsQ u27 27),(R XsQ u27 27)⟩,⟨(R u45 Xcv 45),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u45 Xcv 45),(R u45 Xcv 45)⟩,⟨(R XsR u64 64),(R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u94 94),(R XsR u64 64),(R XsR u64 64)⟩⟩⟩,⟨⟨⟨(R u72 XsS 72),(zb 20 0 (by decide)),(R u72 XsS 72),(R u72 XsS 72)⟩,⟨XsT,Xxs,XsT,XsT⟩,⟨Xch,(zp true [21,25,47] [] 0 0 (by decide)),Xch,Xch⟩,⟨XsU,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),XsU,XsU⟩⟩,⟨⟨(R u72 XsV 72),Xth,(R u72 XsV 72),(R u72 XsV 72)⟩,⟨XbV,(R (R Xvz u56 56) u120 120),XbV,XbV⟩,⟨XsW,(zp true [28,35,61] [] 0 0 (by decide)),XsW,XsW⟩,⟨(R XsX u56 56),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R XsX u56 56),(R XsX u56 56)⟩⟩,⟨⟨XsY,(zp true [11,47] [32] 0 1 (by decide)),XsY,XsY⟩,⟨XsZ,(R Xxq u78 78),XsZ,XsZ⟩,⟨XcB,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),XcB,XcB⟩,⟨(R u107 (R u91 Xfe 91) 107),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R u107 (R u91 Xfe 91) 107),(R u107 (R u91 Xfe 91) 107)⟩⟩,⟨⟨Xta,(zp true [25,35] [32] 0 1 (by decide)),Xta,Xta⟩,⟨(R Xay u30 30),(zp true [14,28,61] [] 0 0 (by decide)),(R Xay u30 30),(R Xay u30 30)⟩,⟨XaR,(zp false [17,23] [46] 0 1 (by decide)),XaR,XaR⟩,⟨(R (R Xtb u120 120) u124 124),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R (R Xtb u120 120) u124 124),(R (R Xtb u120 120) u124 124)⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
