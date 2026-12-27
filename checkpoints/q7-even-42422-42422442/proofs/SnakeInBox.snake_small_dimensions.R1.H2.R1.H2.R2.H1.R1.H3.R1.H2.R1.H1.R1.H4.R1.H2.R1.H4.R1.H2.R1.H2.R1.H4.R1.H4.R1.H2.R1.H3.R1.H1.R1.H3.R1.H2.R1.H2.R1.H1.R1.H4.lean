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
private def s39271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050845) (lf 1062937482922655764) (lf 57349)) (node (lf 10671579283) (lf 112163272884252) (lf 10671579283) (lf 10671579283)) (node (lf 11585104749883086422042) (lf 864783491727163420) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 729173) (lf 1004399483054063624) (lf 729173) (lf 729173))) (node (node (lf 79791760605864921497911300) (lf 3293461) (lf 1098979474886524984) (lf 79791760605864921497911300)) (node (lf 1324114368224616482) (lf 12885450816) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 9445602264933327044768) (lf 9371702681051725103134) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1826975) (lf 17181179987) (lf 1826975) (lf 1826975))) (node (node (lf 17043571204107) (lf 3178821) (lf 1153035865225297962) (lf 17043571204107)) (node (lf 59926672416811) (lf 7526983229984559317008) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443753096) (lf 8265069178910537269288) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 1044957722250641476) (lf 16040927463) (lf 16040927463))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460905) (lf 8264852997332330070040) (lf 12953460905) (lf 12953460905)) (node (lf 53331750395921) (lf 9372080998813587701818) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 6272559594774731063308) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 1044925284241702948) (lf 1204359)) (node (lf 10551960982613777367054) (lf 10940039198) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581229) (lf 918836583665713180) (lf 1581229) (lf 1581229)) (node (lf 1007709) (lf 1004403881369075724) (lf 1007709) (lf 1007709))) (node (node (lf 110512261177481) (lf 3473695) (lf 1062977066146562152) (lf 110512261177481)) (node (lf 26940786663433) (lf 1008922877850550356) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 9371783745845017919518) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397715736690848) (lf 1004400584578973734) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 13892837519) (lf 3440975) (lf 1153055656837546032) (lf 13892837519)) (node (lf 130303739125901) (lf 94567664025616) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 8264979109117012951084) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 6493884492663606050824) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14295441557) (lf 3506557) (lf 14295441557) (lf 14295441557)) (node (lf 12416606357) (lf 9297933715856727310360) (lf 12416606357) (lf 12416606357)) (node (lf 941365585509941392) (lf 8265096213702441074752) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974963) (lf 140748226920460) (lf 974963) (lf 974963)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 792727003643379754) (lf 4630814725)) (node (lf 123705863905425) (lf 918828887084204067) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114341567) (lf 954873077803057180) (lf 17114341567) (lf 17114341567)) (node (lf 1826971) (lf 1004403881503293454) (lf 1826971) (lf 1826971))) (node (node (lf 13624254603) (lf 3195179) (lf 7010528450110397169700) (lf 13624254603)) (node (lf 101716168335525) (lf 17046986878) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512007) (lf 9298113863140357341214) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 140752455024682) (lf 1990887) (lf 1990887))) (node (node (lf 10035389090457605750792) (lf 3391835) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12819243151) (lf 9298059812248247402512) (lf 12819243151) (lf 12819243151)) (node (lf 130306960629901) (lf 9371954890327439704108) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846282987) (lf 1098966279136378888) (lf 16846282987) (lf 16846282987))) (node (node (lf 1302679) (lf 878307490117713936) (lf 1302679) (lf 1302679)) (node (lf 12416606375) (lf 7527172385566955733016) (lf 12416606375) (lf 12416606375)) (node (lf 9003002018649834406036) (lf 9371954905720602493000) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338057388088) (lf 1153019370537369612) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 9597689991) (lf 3293453) (lf 1062946279820984368) (lf 9597689991)) (node (lf 1466531) (lf 12482723875) (lf 1466531) (lf 1466531)) (node (lf 1441187619047669808) (lf 1135023662652096540) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241755165) (lf 116009483894820) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217805837) (lf 3277113) (lf 9003074047650059616292) (lf 42334217805837)) (node (lf 8560118009301034123428) (lf 9297843639466133225488) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 110514274869385) (lf 9297996775047603634216) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 140752455090226) (lf 7852564517) (lf 7852564517))) (node (node (lf 114910844559501) (lf 3309929) (lf 114910844559501) (lf 114910844559501)) (node (lf 1071961176731369614) (lf 774702701744455704) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405532717199) (lf 9371846811632964010042) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135037413930598604) (lf 8560081958509419560968) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 119307280490633) (lf 900827138058944536) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825541145) (lf 9298167903037351002136) (lf 3825541145) (lf 3825541145)) (node (lf 1777863) (lf 9372081009808703979598) (lf 1777863) (lf 1777863)) (node (lf 17114816699) (lf 828750301896310798) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 548869) (lf 9445872513900345131228) (lf 6789194534027151147028) (lf 548869)) (node (lf 12550627467) (lf 286748) (lf 12550627467) (lf 12550627467)) (node (lf 16845889723) (lf 954855485616750620) (lf 16845889723) (lf 16845889723)) (node (lf 6510288921) (lf 1004417075240370184) (lf 6510288921) (lf 6510288921))) (node (node (lf 92918464454791) (lf 3473689) (lf 1062953976402378814) (lf 92918464454791)) (node (lf 1384615) (lf 1144021520621748288) (lf 1384615) (lf 1384615)) (node (lf 1614019) (lf 8264916051025648255006) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 1004399484933111844) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9961376916589078724614) (lf 3293509) (lf 7674674293757002055728) (lf 9961376916589078724614)) (node (lf 26941055082509) (lf 9371657637358869921808) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 8265096200508301541416) (lf 5167996939) (lf 5167996939)) (node (lf 16040911047) (lf 140750642372676) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751733905) (lf 6862945483724127797272) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858317001) (lf 109964048269376) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389566565) (lf 738678309214519308) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597587) (lf 141304224555201) (lf 140748495519780) (lf 1597587)) (node (lf 8191075032088930599054) (lf 864783498371137576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138551351525548) (lf 12482723868) (lf 138551351525548) (lf 138551351525548)) (node (lf 679963) (lf 936825693877698572) (lf 679963) (lf 679963))) (node (node (lf 7379454313395251101828) (lf 3195173) (lf 1071986464424575084) (lf 7379454313395251101828)) (node (lf 57727112241161) (lf 14228676692) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377182341) (lf 8265006123018195828766) (lf 125908377182341) (lf 125908377182341)) (node (lf 827459) (lf 1004417077253636134) (lf 827459) (lf 827459))) (node (node (lf 26939175854093) (lf 3244369) (lf 1153025970560024632) (lf 26939175854093)) (node (lf 15906250925) (lf 7527109330774125920272) (lf 15906250925) (lf 15906250925)) (node (lf 100344827939109294114947084) (lf 105564659515436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 720654014831771656) (lf 1925227) (lf 1925227))) (node (node (lf 1677910035) (lf 3408255) (lf 1677910035) (lf 1677910035)) (node (lf 2007219) (lf 7527109335172172431384) (lf 2007219) (lf 2007219)) (node (lf 1745107) (lf 123158187999296) (lf 1745107) (lf 1745107)) (node (lf 2023667) (lf 7010501415318493364236) (lf 2023667) (lf 2023667)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 882798996190953514) (lf 13221568645)) (node (lf 1008894837821472912) (lf 1008913530458210348) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1564859) (lf 1144024264971190300) (lf 1564859) (lf 1564859)) (node (lf 1663131) (lf 1062972117136277518) (lf 1663131) (lf 1663131))) (node (node (lf 11476885643) (lf 3326251) (lf 6789194542823244169252) (lf 11476885643)) (node (lf 128104984289447) (lf 1144052852273938499) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259986953) (lf 9371954882630858309662) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 1004407182319927344) (lf 1925315) (lf 1925315))) (node (node (lf 97316511015053) (lf 3375457) (lf 97316511015053) (lf 97316511015053)) (node (lf 11476983951) (lf 9371864802941729341456) (lf 11476983951) (lf 11476983951)) (node (lf 8707854109071898132620) (lf 7379562422871689527354) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 6789140484234552836104) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759301653) (lf 10939924496) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819259559) (lf 9298059816646293913624) (lf 12819259559) (lf 12819259559)) (node (lf 974937) (lf 113263388508236) (lf 974937) (lf 974937)) (node (lf 8389615731) (lf 8707718963693170966540) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 11208351879) (lf 3244303) (lf 828760198708920370) (lf 11208351879)) (node (lf 10773348923201055662114) (lf 1135009369000796218) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 175926222979120) (lf 1144037459110920220) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980386013) (lf 122606956314666) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552835723) (lf 3522875) (lf 8560081975002093977638) (lf 112711552835723)) (node (lf 32438613270539) (lf 837748699420655632) (lf 32438613270539) (lf 32438613270539)) (node (lf 128107132035269) (lf 7822284270745919422504) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 1044957721445335096) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844690577) (lf 3244397) (lf 114910844690577) (lf 114910844690577)) (node (lf 35737416605737) (lf 918817891967795224) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125297806) (lf 113262180548666) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298226494919463764140) (lf 8560117987306438590472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7969714099905612644488) (lf 10939990040) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515673) (lf 756691601501437980) (lf 1515673) (lf 1515673)) (node (lf 2023635) (lf 138552693194836) (lf 2023635) (lf 2023635)) (node (lf 2072701) (lf 140748226936846) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548883) (lf 14093884496544365527102) (lf 747687708834709540) (lf 548883)) (node (lf 1279072873654468628) (lf 139646432731164) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12550758555) (lf 1144006672784883740) (lf 12550758555) (lf 12550758555)) (node (lf 15101272277) (lf 1004384090159480844) (lf 15101272277) (lf 15101272277))) (node (node (lf 84122371432581) (lf 3391773) (lf 1044942876427747396) (lf 84122371432581)) (node (lf 1368199) (lf 954875282128011340) (lf 1368199) (lf 1368199)) (node (lf 46734412161093) (lf 7084387480700872769566) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441489) (lf 1004410480049553444) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 87420906365063) (lf 3424585) (lf 1153022671488221232) (lf 87420906365063)) (node (lf 11068532859376786292772) (lf 7600815242275805528080) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1679437) (lf 123156577386536) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1062977070374420584) (lf 1908841) (lf 1908841))) (node (node (lf 10182981046451145187346) (lf 3539321) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1378164162030886946) (lf 8264898033328603856920) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 114912858284177) (lf 8265060184905422045248) (lf 114912858284177) (lf 114912858284177)) (node (lf 139104664576213) (lf 801728703997820940) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409359877) (lf 1157564759124213952) (lf 828753601639153702) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 1008898681950724136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956063) (lf 918839882200645660) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 1099000914021089292) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1138699) (lf 3326245) (lf 140753461575790) (lf 1138699)) (node (lf 31338833158153) (lf 15033983072) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 8265042151815214858270) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942147) (lf 1004399485335765034) (lf 942147) (lf 942147))) (node (node (lf 44533509398543) (lf 3473749) (lf 1153049060304551992) (lf 44533509398543)) (node (lf 8707655931444491223180) (lf 9371783738148436525072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 112161729380396) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742763) (lf 738678308946083848) (lf 7315742763) (lf 7315742763))) (node (node (lf 2080563207) (lf 3539327) (lf 2080563207) (lf 2080563207)) (node (lf 1515669) (lf 9371783742546483036184) (lf 1515669) (lf 1515669)) (node (lf 1744981) (lf 139650862661696) (lf 1744981) (lf 1744981)) (node (lf 7986913385) (lf 6789167508031340363788) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 1071950180540858410) (lf 11074183301)) (node (lf 1008911880453030032) (lf 1135014320024813612) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17114325179) (lf 13690830876) (lf 17114325179) (lf 17114325179)) (node (lf 6510321749) (lf 1004392886789505044) (lf 6510321749) (lf 6510321749))) (node (node (lf 15944059559947) (lf 3244337) (lf 9002803831672416895012) (lf 15944059559947)) (node (lf 128104984289445) (lf 6198790635077291409424) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 7084324435803647606824) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 1044957720908464176) (lf 1876069) (lf 1876069))) (node (node (lf 114908697059465) (lf 3514795) (lf 114908697059465) (lf 114908697059465)) (node (lf 16040419471) (lf 9298113855443775946768) (lf 16040419471) (lf 16040419471)) (node (lf 61028331806795) (lf 8265006138411358617658) (lf 61028331806795) (lf 61028331806795)) (node (lf 13429788191944845590604) (lf 6494001586253917896712) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10330573011789929414664) (lf 1134986279256612880) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974287270038) (lf 9298077831044803428376) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 679959) (lf 9298167931624653324364) (lf 679959) (lf 679959)) (node (lf 8523833403) (lf 1153049057351761932) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7305658333200028598407) (lf 3408145) (lf 1071954578587369522) (lf 7305658333200028598407)) (node (lf 11611218085) (lf 900825489529700416) (lf 11611218085) (lf 11611218085)) (node (lf 17248559295) (lf 6862945487022662680606) (lf 17248559295) (lf 17248559295)) (node (lf 1135030266232471756) (lf 122607895838776) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 112711552835717) (lf 3350935) (lf 6789194546121779052586) (lf 112711552835717)) (node (lf 10994736881380117200906) (lf 9663905808) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107668971721) (lf 9371810772940340330536) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 140749837066296) (lf 15906676901) (lf 15906676901))) (node (node (lf 7674638256168252850316) (lf 3211631) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11215908654132547092496) (lf 10200776728) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 44535523156041) (lf 116560715481146) (lf 44535523156041) (lf 44535523156041)) (node (lf 1648386740300103782) (lf 8560226073697495678984) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 7969822190145161560200) (lf 1134990677303123992) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953526425) (lf 900806791724777500) (lf 12953526425) (lf 12953526425)) (node (lf 1826967) (lf 139653010145376) (lf 1826967) (lf 1826967)) (node (lf 1711436586065756252) (lf 765699907515662356) (lf 1711436586065756252) (lf 1711436586065756252))))) (node (node (node (node (lf 1204357) (lf 9445881521099734106334) (lf 828752502127525924) (lf 1204357)) (node (lf 1302559) (lf 878296495940796446) (lf 1302559) (lf 1302559)) (node (lf 16980123835) (lf 11543085084) (lf 16980123835) (lf 16980123835)) (node (lf 15101272217) (lf 1004393985764278284) (lf 15101272217) (lf 15101272217))) (node (node (lf 110511187370117) (lf 3522845) (lf 1044949473497514064) (lf 110511187370117)) (node (lf 31338833174565) (lf 13825761358) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115943859833552900) (lf 7822257243650597011486) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005191888) (lf 1099000915631702052) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 13892722831) (lf 3457357) (lf 8707800048277673082928) (lf 13892722831)) (node (lf 11611234469) (lf 9371702673355143708688) (lf 11611234469) (lf 11611234469)) (node (lf 59928551710733) (lf 139649252048936) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108608430249) (lf 140753327874156) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108257235091) (lf 3391869) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466515) (lf 6862963498122637312024) (lf 1466515) (lf 1466515)) (node (lf 123709085556881) (lf 7822347334334842257472) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549845) (lf 936836692819181580) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 1062940782262845478) (lf 2483134469)) (node (lf 106113677910161) (lf 13087604776) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691405471) (lf 12885426204) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056413) (lf 1004392886386851854) (lf 2056413) (lf 2056413))) (node (node (lf 5033287691) (lf 3260711) (lf 8560036937906308562980) (lf 5033287691)) (node (lf 57728186064937) (lf 16912449571) (lf 57728186064937) (lf 57728186064937)) (node (lf 6912860231) (lf 113260301500446) (lf 6912860231) (lf 6912860231)) (node (lf 1990885) (lf 1004417077522071594) (lf 1990885) (lf 1990885))) (node (node (lf 10035244958226898321416) (lf 3408215) (lf 8560226106682844512324) (lf 10035244958226898321416)) (node (lf 16040468651) (lf 105562780467216) (lf 16040468651) (lf 16040468651)) (node (lf 121510062301325) (lf 8265096202707324796972) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 828750301493657608) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253527) (lf 774708755769425936) (lf 1253527) (lf 1253527)) (node (lf 2007205) (lf 7822284261949826400280) (lf 2007205) (lf 2007205)) (node (lf 102762974726248130400632852) (lf 9371873840927309676616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852466233) (lf 6789194529629104635916) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1105927) (lf 3326217) (lf 828759099197292592) (lf 1105927)) (node (lf 417827) (lf 864793393975787578) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 13825064988) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 1004403881905946644) (lf 6241820749) (lf 6241820749))) (node (node (lf 42332338626565) (lf 3277107) (lf 1153022670682914852) (lf 42332338626565)) (node (lf 101716705222793) (lf 7526956208386795044880) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877768) (lf 7600896320263237877800) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852630117) (lf 140752455073840) (lf 7852630117) (lf 7852630117))) (node (node (lf 97316510998665) (lf 3309923) (lf 97316510998665) (lf 97316510998665)) (node (lf 16040583311) (lf 139647641436176) (lf 16040583311) (lf 16040583311)) (node (lf 100948774286038799349235726) (lf 7822320309438543102010) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 1153012773199069192) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84122774184073) (lf 837759151089598488) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 8265096191712208519192) (lf 1515577) (lf 1515577)) (node (lf 974871) (lf 116562057658446) (lf 974871) (lf 974871)) (node (lf 16980599019) (lf 747685508603494414) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 40134926016521) (lf 3522833) (lf 882806692772347960) (lf 40134926016521)) (node (lf 15369347237) (lf 1008911880586788928) (lf 15369347237) (lf 15369347237)) (node (lf 12953460897) (lf 7822176178857304195102) (lf 12953460897) (lf 12953460897)) (node (lf 778271) (lf 122609506451536) (lf 778271) (lf 778271))) (node (node (lf 918828891648401546) (lf 3473729) (lf 1153018273038991402) (lf 918828891648401546)) (node (lf 8633913990596238000266) (lf 6346391609265000529936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7969930299079227113608) (lf 8265042157312772997160) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 1062972120357503038) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3178869) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381381648) (lf 6346391613663047041048) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 44535523123217) (lf 9298167921729048674362) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718439) (lf 1153035862943596552) (lf 17114718439) (lf 17114718439))) (node (node (lf 2080595987) (lf 102265520603164) (lf 2080595987) (lf 2080595987)) (node (lf 11584834533905444192282) (lf 10603446300) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9076798002143725928598) (lf 122606285029384) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17249050875) (lf 855771900063236116) (lf 17249050875) (lf 17249050875)))))) (node (node (node (node (node (lf 90117) (lf 16980549869) (lf 1071944682177413140) (lf 90117)) (node (lf 10671579275) (lf 116561319460892) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124557991190806554) (lf 900812289282998300) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5973385241) (lf 1004403881100640264) (lf 5973385241) (lf 5973385241))) (node (node (lf 79791760605869319544422404) (lf 3375385) (lf 140749837697080) (lf 79791760605869319544422404)) (node (lf 10847144904496058220550) (lf 13087801408) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 565315) (lf 6862963501421172195358) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 17181696160) (lf 1843297) (lf 1843297))) (node (node (lf 43432789811215) (lf 3195205) (lf 9003074050948594499626) (lf 43432789811215)) (node (lf 24741897609229) (lf 8264852992934283558928) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 113260972589096) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1062972120760156228) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (node (lf 11879653521) (lf 86871619387416) (lf 11879653521) (lf 11879653521)) (node (lf 53331750363153) (lf 7527172407557188288576) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 6493920523659648335884) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597575) (lf 141304359002337) (lf 1062939682751217700) (lf 1597575)) (node (lf 88521357615247) (lf 13087522846) (lf 88521357615247) (lf 88521357615247)) (node (lf 2072769) (lf 927843783054671900) (lf 2072769) (lf 2072769)) (node (lf 761883) (lf 950363984375562252) (lf 761883) (lf 761883))) (node (node (lf 110512261243017) (lf 3490079) (lf 1071984265401319528) (lf 110512261243017)) (node (lf 57727649128487) (lf 14227767331) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 7379562407478526738462) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 1004403883113906214) (lf 843877) (lf 843877))) (node (node (lf 7600770206283894702214) (lf 3457359) (lf 7010591508201761865778) (lf 7600770206283894702214)) (node (lf 11879686309) (lf 9371720687753653223440) (lf 11879686309) (lf 11879686309)) (node (lf 100344827939109294114947140) (lf 102266124582956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 6789032397843495747592) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14295408773) (lf 3539325) (lf 14295408773) (lf 14295408773)) (node (lf 16443187379) (lf 9371720692151699734552) (lf 16443187379) (lf 16443187379)) (node (lf 1008921229322190992) (lf 116561118134336) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040503) (lf 6272631652368769122316) (lf 1040503) (lf 1040503)))) (node (node (node (lf 9463472261) (lf 3260675) (lf 801734202898137130) (lf 9463472261)) (node (lf 123708011454617) (lf 918828892922937388) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575583) (lf 1008916274136809500) (lf 12953575583) (lf 12953575583)) (node (lf 2056403) (lf 1004407180038225934) (lf 2056403) (lf 2056403))) (node (node (lf 10403045515) (lf 3244331) (lf 8707628904894762926116) (lf 10403045515)) (node (lf 92919941079177) (lf 17047249022) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486430125394151096454) (lf 9371900839435329765406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 1004400585250062384) (lf 1892547) (lf 1892547))) (node (node (lf 10035389090457605734408) (lf 3490139) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16040583345) (lf 9371846788543219826704) (lf 16040583345) (lf 16040583345)) (node (lf 8707854109071898132676) (lf 138550008840236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 140748226887688) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237127) (lf 900827137522073616) (lf 1237127) (lf 1237127)) (node (lf 12819308711) (lf 7600959361861928157208) (lf 12819308711) (lf 12819308711)) (node (lf 9002984002601856041108) (lf 138551887888456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693417238545760312) (lf 7674674273965792755724) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 10134560903) (lf 3326221) (lf 1071953479075741744) (lf 10134560903)) (node (lf 1351717) (lf 12483584058) (lf 1351717) (lf 1351717)) (node (lf 175926223028280) (lf 1144030862041055260) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389369885) (lf 122606553661476) (lf 8389369885) (lf 8389369885))) (node (node (lf 81000834017446539126980612) (lf 3359035) (lf 1153051257985663012) (lf 81000834017446539126980612)) (node (lf 8560118009301034123400) (lf 9371630615761105649680) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 9371783751342576058408) (lf 128107132035271) (lf 128107132035271)) (node (lf 6778560549) (lf 1004407182856798264) (lf 6778560549) (lf 6778560549))) (node (node (lf 97317584773257) (lf 3342697) (lf 97317584773257) (lf 97317584773257)) (node (lf 1071961176731336846) (lf 837753097467166744) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405532684431) (lf 112162668904506) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413930598572) (lf 1153018270757289992) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 101715631349897) (lf 918841536568459288) (lf 101715631349897) (lf 101715631349897)) (node (lf 1405158271937216536) (lf 138548666662936) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 2023641) (lf 123159530176596) (lf 2023641) (lf 2023641)) (node (lf 16846315707) (lf 855771899660582926) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 90119) (lf 2089087) (lf 8707655917696434176020) (lf 90119)) (node (lf 837756402512576650) (lf 1335324) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12550824107) (lf 1008898681950502940) (lf 12550824107) (lf 12550824107)) (node (lf 729161) (lf 1062972116733624328) (lf 729161) (lf 729161))) (node (node (lf 110510650499207) (lf 3490073) (lf 1098982773421408318) (lf 110510650499207)) (node (lf 11342766215) (lf 954873085252239432) (lf 11342766215) (lf 11342766215)) (node (lf 1630403) (lf 94568603549726) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 1004400584444756004) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9961593089371192508422) (lf 3342661) (lf 8560118009296671146032) (lf 9961593089371192508422)) (node (lf 59926672416805) (lf 6862945479326081286160) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893214411) (lf 116559507521576) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 1044957723055947856) (lf 16040911015) (lf 16040911015))) (node (node (lf 46730922074117) (lf 3449251) (lf 46730922074117) (lf 46730922074117)) (node (lf 864788446778294416) (lf 7084306412609045069848) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709085573325) (lf 9298059838636526469184) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566549) (lf 747685508469276684) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 7158066364012550996100) (lf 141304291885280) (lf 765703206855852070) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 918841537642201128) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 1135009369000722460) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 1004417075508805644) (lf 1007691) (lf 1007691))) (node (node (lf 7379454317793297612932) (lf 3227941) (lf 1099008062188847212) (lf 7379454317793297612932)) (node (lf 31339370061861) (lf 1135023667417153620) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172896167502018) (lf 105563719991326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876647) (lf 1062972118746890278) (lf 876647) (lf 876647))) (node (node (lf 44531361898509) (lf 3375445) (lf 7674728341350577111096) (lf 44531361898509)) (node (lf 11611185293) (lf 8264979093723850162192) (lf 11611185293) (lf 11611185293)) (node (lf 100344827939107644646129676) (lf 109962706092076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 7674485120582419595272) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080579607) (lf 3441023) (lf 2080579607) (lf 2080579607)) (node (lf 12013838485) (lf 8264979098121896673304) (lf 12013838485) (lf 12013838485)) (node (lf 1728707) (lf 9298167925027583557696) (lf 1728707) (lf 1728707)) (node (lf 17114783975) (lf 8707601870102859120652) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 936842191719497770) (lf 10000375941)) (node (lf 1008911880453079192) (lf 11543085091) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 927853678659469340) (lf 12819325087) (lf 12819325087)) (node (lf 2056347) (lf 140752454795278) (lf 2056347) (lf 2056347))) (node (node (lf 13624500363) (lf 3391789) (lf 7010555471708161441828) (lf 13624500363)) (node (lf 128105521160359) (lf 1144052856904466556) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 138549069316126) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 950367285326413872) (lf 1925283) (lf 1925283))) (node (node (lf 114908697059469) (lf 3408225) (lf 114908697059469) (lf 114908697059469)) (node (lf 16040419495) (lf 113259361976336) (lf 16040419495) (lf 16040419495)) (node (lf 8707854107422429315212) (lf 7527136375461634375738) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 7674584199774221926408) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301641) (lf 13087408144) (lf 31337759301641) (lf 31337759301641)) (node (lf 16577454247) (lf 9371846792941266337816) (lf 16577454247) (lf 16577454247)) (node (lf 729111) (lf 116561923440716) (lf 729111) (lf 729111)) (node (lf 8389615723) (lf 1153025967607234572) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13355835527) (lf 3293455) (lf 855781796473192498) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 1144016568389681187) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575609) (lf 16912449564) (lf 12953575609) (lf 12953575609)) (node (lf 14832804045) (lf 116010289201200) (lf 14832804045) (lf 14832804045))) (node (node (lf 95117487743109) (lf 3162431) (lf 1153018272770555942) (lf 95117487743109)) (node (lf 10994520700901422022666) (lf 864770297587531792) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912455598217) (lf 8265006128515753967656) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 1062972119954849848) (lf 15638241445) (lf 15638241445))) (node (node (lf 6493974569610265067656) (lf 3309933) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 26941055115281) (lf 927825091356753944) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092566125265038) (lf 9298086856935755857978) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413527748780) (lf 1153022668803866632) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7969822190145161576596) (lf 13087473688) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526441) (lf 774706000279355420) (lf 12953526441) (lf 12953526441)) (node (lf 1728663) (lf 139652204838996) (lf 1728663) (lf 1728663)) (node (lf 68727732084845) (lf 1153018271159943182) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884494345342271550) (lf 765702107344224292) (lf 77978150488493595035746308)) (node (lf 1279072873654468620) (lf 139651063988252) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 16845856939) (lf 837764092583575580) (lf 16845856939) (lf 16845856939)) (node (lf 14564368585) (lf 87970326142988) (lf 14564368585) (lf 14564368585))) (node (node (lf 92918464454789) (lf 3440925) (lf 1062957274937262148) (lf 92918464454789)) (node (lf 1892519) (lf 954875284275494988) (lf 1892519) (lf 1892519)) (node (lf 42336097181701) (lf 7379535385880762466334) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709622460577) (lf 1004417077119418404) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9731956871) (lf 3457353) (lf 8707718983484380266544) (lf 9731956871)) (node (lf 11879686315) (lf 8264898028930557345808) (lf 11879686315) (lf 11879686315)) (node (lf 59928820162635) (lf 9298167911833444024360) (lf 59928820162635) (lf 59928820162635)) (node (lf 7047274537) (lf 140753059438696) (lf 7047274537) (lf 7047274537))) (node (node (lf 10182981044251920580612) (lf 3187075) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1378164161560985618) (lf 92369177608216) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 123709085573265) (lf 112163071557696) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549875) (lf 828750301762093068) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483101701) (lf 141304291655872) (lf 882796797167697958) (lf 2483101701)) (node (lf 88521357598865) (lf 1008913530189774888) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823216705567) (lf 927847081589604380) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 140746884276236) (lf 1827037) (lf 1827037))) (node (node (lf 1006739467) (lf 3162407) (lf 140753864228980) (lf 1006739467)) (node (lf 57728185999397) (lf 1135030264486920288) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 109961766567966) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 1004403883382341674) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175837705) (lf 3490133) (lf 1153051259327840312) (lf 26939175837705)) (node (lf 11879669927) (lf 7527136352371890192400) (lf 11879669927) (lf 11879669927)) (node (lf 130305886871693) (lf 9298077842039919706156) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960523) (lf 747685508200841224) (lf 7449960523) (lf 7449960523))) (node (node (lf 10268893331) (lf 139651063988259) (lf 10268893331) (lf 10268893331)) (node (lf 2007225) (lf 7379562404179991855128) (lf 2007225) (lf 2007225)) (node (lf 64327135043605) (lf 9372081002112122585152) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913337) (lf 7010528436916257636364) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13221666949) (lf 3211529) (lf 1098971778305130538) (lf 13221666949)) (node (lf 303139) (lf 1144008874291871788) (lf 303139) (lf 303139)) (node (lf 140200551866527) (lf 1135019264605519900) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 1004393986301149204) (lf 6510321741) (lf 6510321741))) (node (node (lf 42332338626571) (lf 3162419) (lf 1153018272636338212) (lf 42332338626571)) (node (lf 101716168319113) (lf 6346364587667236257808) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485877828) (lf 94569274638376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726437) (lf 1062972119417978928) (lf 7315726437) (lf 7315726437))) (node (node (lf 97317584773263) (lf 3539297) (lf 97317584773263) (lf 97317584773263)) (node (lf 12819161231) (lf 123154966773776) (lf 12819161231) (lf 12819161231)) (node (lf 44535523139599) (lf 105565599039546) (lf 44535523139599) (lf 44535523139599)) (node (lf 13429788191944845590572) (lf 6789149491433807593480) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10330573028832560988180) (lf 1135014318145765392) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1107986675349635222) (lf 9371864807339775852568) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 778263) (lf 138552156323916) (lf 778263) (lf 778263)) (node (lf 8255266875) (lf 1153051256375050252) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1122313) (lf 3440913) (lf 1098976176351641650) (lf 1122313)) (node (lf 11342749829) (lf 900827140743299136) (lf 11342749829) (lf 11342749829)) (node (lf 12953526449) (lf 7084306415907579953182) (lf 12953526449) (lf 12953526449)) (node (lf 794719) (lf 104464342736958) (lf 794719) (lf 794719))) (node (node (lf 774698310208405636) (lf 3375425) (lf 7010555475006696325162) (lf 774698310208405636)) (node (lf 11611234443) (lf 1134986279256293392) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035209) (lf 7527172394363048755240) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 140751649833016) (lf 16443547845) (lf 16443547845))) (node (node (lf 7674638256168252850312) (lf 3285391) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1369129474381414440) (lf 1134990677302804504) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 53331750412365) (lf 9298113878533520130106) (lf 53331750412365) (lf 53331750412365)) (node (lf 1648378493627318350) (lf 8707800026287440527368) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1269787) (lf 1135014318682636312) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 918821190502694940) (lf 12416524441) (lf 12416524441)) (node (lf 2023623) (lf 9372081019704308629600) (lf 2023623) (lf 2023623)) (node (lf 1711436586065690716) (lf 792721505279934484) (lf 1711436586065690716) (lf 1711436586065690716))))) (node (node (node (node (lf 1335429) (lf 9445881521099733975230) (lf 855774099891798052) (lf 1335429)) (node (lf 10551960965571011592206) (lf 864780749256523806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1532077) (lf 1144008871808172060) (lf 1532077) (lf 1532077)) (node (lf 14564270233) (lf 1004396184787566604) (lf 14564270233) (lf 14564270233))) (node (node (lf 110512261111941) (lf 3359007) (lf 1062963872007028816) (lf 110512261111941)) (node (lf 22542605918217) (lf 13826023502) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 8264979101420431556638) (lf 117111747322053) (lf 117111747322053)) (node (lf 8302034753247350751392) (lf 140752454975524) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10671480971) (lf 3490125) (lf 1153049059767681072) (lf 10671480971)) (node (lf 95119232770189) (lf 6862963493724590800912) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 9372080988917983051816) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 140753462091886) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14295408787) (lf 3416479) (lf 14295408787) (lf 14295408787)) (node (lf 1990835) (lf 7527046284777389129752) (lf 1990835) (lf 1990835)) (node (lf 123709085524113) (lf 8265069192104676802624) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443547861) (lf 1044923083876270092) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 4630618117) (lf 3195139) (lf 1071947981517602854) (lf 4630618117)) (node (lf 123705863954577) (lf 1135014319756378152) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200686117051) (lf 1135012667535654940) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810587) (lf 1004393985898496014) (lf 1810587) (lf 1810587))) (node (node (lf 9597722763) (lf 3309863) (lf 1153012775078117412) (lf 9597722763)) (node (lf 57727649128457) (lf 16912769148) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302181895) (lf 9298086841542593069086) (lf 5302181895) (lf 5302181895)) (node (lf 1876163) (lf 1062972119015325738) (lf 1876163) (lf 1876163))) (node (node (lf 10035389073414974177288) (lf 3424599) (lf 9002947964452679057476) (lf 10035389073414974177288)) (node (lf 12819243175) (lf 9298023783451228373008) (lf 12819243175) (lf 12819243175)) (node (lf 130306960629957) (lf 116559775957036) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 936836692550746120) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 878296495001272336) (lf 10671546515) (lf 10671546515)) (node (lf 2007189) (lf 105563317338136) (lf 2007189) (lf 2007189)) (node (lf 134704470204565) (lf 8265096218100487585864) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338862825560) (lf 7010555458514021908492) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 855780696961564720) (lf 1006706695)) (node (lf 1351843) (lf 954865381221548067) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 1135020364117164060) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 1004410478975811604) (lf 8389369941) (lf 8389369941))) (node (node (lf 24740957921293) (lf 3309875) (lf 8707718976887310499876) (lf 24740957921293)) (node (lf 128105521225897) (lf 7600743184681767469072) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527527676485861384) (lf 7822257249148155150376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693637) (lf 1004403883919212594) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697043081) (lf 3342691) (lf 114908697043081) (lf 114908697043081)) (node (lf 855780697633505422) (lf 9372080975723843518480) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465358) (lf 8265042167208377647162) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 7674611221371986198536) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88520954912905) (lf 878304192119652376) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953443865) (lf 116558433779736) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038938879508502) (lf 123159127523406) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980598971) (lf 765699907113009166) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40134926082057) (lf 3178773) (lf 936849888300892216) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559281) (lf 8264898036627138740254) (lf 17248559281) (lf 17248559281)) (node (lf 1843423) (lf 129756533358700) (lf 1843423) (lf 1843423))) (node (node (lf 918828891447050372) (lf 3506497) (lf 8707691958588081111082) (lf 918828891447050372)) (node (lf 1417261) (lf 6862900443329807499280) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 9371846801737359360040) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 1071979319612260414) (lf 7449944167) (lf 7449944167))) (node (node (lf 3422724115) (lf 3228021) (lf 3422724115) (lf 3422724115)) (node (lf 11879686313) (lf 6862900447727854010392) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412305) (lf 9371954898024021098554) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718415) (lf 1153049057083326472) (lf 17114718415) (lf 17114718415))) (node (node (lf 2080595979) (lf 105557411520540) (lf 2080595979) (lf 2080595979)) (node (lf 11585104751532957909034) (lf 1134993975837704220) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777753) (lf 1004392885984198664) (lf 1777753) (lf 1777753)) (node (lf 16980599021) (lf 882793497827508244) (lf 16980599021) (lf 16980599021)))))) (node (node (node (node (node (lf 155653) (lf 16980549853) (lf 1098966279941685268) (lf 155653)) (node (lf 12550660251) (lf 123156241842204) (lf 12550660251) (lf 12550660251)) (node (lf 12819325107) (lf 918826688060915740) (lf 12819325107) (lf 12819325107)) (node (lf 6510288969) (lf 1004407179635572744) (lf 6510288969) (lf 6510288969))) (node (node (lf 79791760605869320014209028) (lf 3408153) (lf 882809991307231294) (lf 79791760605869320014209028)) (node (lf 10847144904496058220550) (lf 1135012670153392192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 581699) (lf 7527046288075924013086) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 1004393987374891044) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43432789794827) (lf 3227973) (lf 7010591507102250238000) (lf 43432789794827)) (node (lf 59926403964965) (lf 86871082516496) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 9298086847040151207976) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1071979320014913604) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944596496403) (lf 3375481) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953460881) (lf 9297870665461944008728) (lf 12953460881) (lf 12953460881)) (node (lf 12396576851988690042896) (lf 7822320312737077985344) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566579) (lf 8707529812508821061644) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 1204363) (lf 141304359002305) (lf 1071946882005975076) (lf 1204363)) (node (lf 105014166282395) (lf 1134996726899245086) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980123821) (lf 954865381221548060) (lf 16980123821) (lf 16980123821)) (node (lf 680011) (lf 1004407179904008204) (lf 680011) (lf 680011))) (node (node (lf 6198790635083801870468) (lf 3522847) (lf 1099005863165591656) (lf 6198790635083801870468)) (node (lf 31338833174537) (lf 14228414548) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747289221) (lf 7527136360068471586846) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 1004407181648838694) (lf 876645) (lf 876645))) (node (node (lf 1187857) (lf 3539279) (lf 1153022671622438962) (lf 1187857)) (node (lf 97318390243469) (lf 7084387473004291375120) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 9297996777246626889772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541313192) (lf 7674476113383164837896) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 954846693886673028) (lf 3359103) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466533) (lf 7084387477402337886232) (lf 1466533) (lf 1466533)) (node (lf 1008921229322158224) (lf 9298113881832055013440) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974951) (lf 6493992581253686394892) (lf 974951) (lf 974951)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 828755800662409258) (lf 10000343173)) (node (lf 123708011454609) (lf 918841537910636588) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114341567) (lf 13422362652) (lf 17114341567) (lf 17114341567)) (node (lf 1728667) (lf 1004417075643023374) (lf 1728667) (lf 1728667))) (node (node (lf 11476787339) (lf 3260715) (lf 9002776810074652622884) (lf 11476787339)) (node (lf 128104447402149) (lf 1144052852273938467) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 123155906297886) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 950360688256548912) (lf 1892515) (lf 1892515))) (node (node (lf 79724190736521) (lf 3539291) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040468623) (lf 112159850332176) (lf 16040468623) (lf 16040468623)) (node (lf 8117504253868195217548) (lf 139649520484396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 6125057697579801018376) (lf 16040943787) (lf 16040943787))) (node (node (lf 1253401) (lf 918841536031588368) (lf 1253401) (lf 1253401)) (node (lf 12416508055) (lf 7822320290746845429784) (lf 12416508055) (lf 12416508055)) (node (lf 9003002017000365523092) (lf 139651399532616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 8707691942095406694412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208302727) (lf 3162383) (lf 1098975076840013872) (lf 11208302727)) (node (lf 55528357437477) (lf 13087752250) (lf 55528357437477) (lf 55528357437477)) (node (lf 175926223028272) (lf 15033171996) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 122606687879206) (lf 15101305045) (lf 15101305045))) (node (node (lf 95117487743115) (lf 3391803) (lf 1153055656032239652) (lf 95117487743115)) (node (lf 8560118009301034107016) (lf 711647907975233552) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147913) (lf 7379562412976084877352) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 1004410481391730744) (lf 15906709733) (lf 15906709733))) (node (node (lf 114909770817673) (lf 3178861) (lf 114909770817673) (lf 114909770817673)) (node (lf 1071961176328683662) (lf 864774695634042904) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297862) (lf 9298077849736501100602) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1067481769849749676) (lf 7674647250169005228040) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 119309428007049) (lf 954870333587488792) (lf 119309428007049) (lf 119309428007049)) (node (lf 1581241) (lf 139648178307096) (lf 1581241) (lf 1581241)) (node (lf 1777815) (lf 9298167936022699835476) (lf 1777815) (lf 1777815)) (node (lf 16846250171) (lf 1062937482520002574) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 155655) (lf 14093884496544902529118) (lf 1153018271562596372) (lf 155655)) (node (lf 1279038238836817932) (lf 1597468) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12550824091) (lf 11274616860) (lf 12550824091) (lf 12550824091)) (node (lf 5973286937) (lf 140752454746120) (lf 5973286937) (lf 5973286937))) (node (node (lf 92919001325703) (lf 3522841) (lf 140750240350270) (lf 92919001325703)) (node (lf 15503532199) (lf 13423370312) (lf 15503532199) (lf 15503532199)) (node (lf 1663171) (lf 9297933719155262193694) (lf 1663171) (lf 1663171)) (node (lf 123709890896033) (lf 1004403882979688484) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 87420906365067) (lf 3375433) (lf 8707691961886615994416) (lf 87420906365067)) (node (lf 59926672416781) (lf 7084306408210998558736) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 9298113868637915480104) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 1071979320820219984) (lf 16577781927) (lf 16577781927))) (node (node (lf 46731190509573) (lf 3473785) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466419) (lf 7379454317788934766616) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 9371846814931498893376) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852564565) (lf 765699906978791436) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1089541) (lf 141304291885248) (lf 792724804620124198) (lf 1089541)) (node (lf 8191210140627843104910) (lf 954870334661230632) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356244511) (lf 1144016568389681180) (lf 35738356244511) (lf 35738356244511)) (node (lf 614427) (lf 1062972117002059788) (lf 614427) (lf 614427))) (node (node (lf 7379454317793767399558) (lf 3260709) (lf 140753327358060) (lf 7379454317793767399558)) (node (lf 26940786647049) (lf 1144030866671910996) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 9298023791147809767454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 1099000915765919782) (lf 942183) (lf 942183))) (node (node (lf 26939175854089) (lf 3391829) (lf 8560226100085774745656) (lf 26939175854089)) (node (lf 15906218149) (lf 102264245534736) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114897932) (lf 7600977387255553949740) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8255283307) (lf 720657313366704136) (lf 8255283307) (lf 8255283307))) (node (node (lf 1677910023) (lf 3473791) (lf 1677910023) (lf 1677910023)) (node (lf 16443138213) (lf 102264782405656) (lf 16443138213) (lf 16443138213)) (node (lf 1990867) (lf 9371954901322555981888) (lf 1990867) (lf 1990867)) (node (lf 2089207) (lf 1153011673955860492) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 1044928582776586282) (lf 11074117765)) (node (lf 1008911880453079184) (lf 11543273516) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 17114325179) (lf 954875276826345500) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956932425629850) (lf 116009215361044) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7453250302387237781643) (lf 3178801) (lf 8560081973902582349860) (lf 7453250302387237781643)) (node (lf 101716705222821) (lf 684626310076760080) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120437257) (lf 139648580960286) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 1004410480854859824) (lf 1990851) (lf 1990851))) (node (node (lf 88520417992841) (lf 3440993) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819193999) (lf 9298086833846011674640) (lf 12819193999) (lf 12819193999)) (node (lf 8707854109071898083468) (lf 7600923351756606799930) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478797) (lf 8560027915313891016712) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 31337759285257) (lf 1134986279256350736) (lf 31337759285257) (lf 31337759285257)) (node (lf 855785096216887446) (lf 7822338305145354944536) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 680007) (lf 9371900864724097204300) (lf 680007) (lf 680007)) (node (lf 8389615675) (lf 1153029266142167052) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208417415) (lf 3326223) (lf 1044932980823097394) (lf 11208417415)) (node (lf 10773348921001831055364) (lf 1144016570873266234) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575601) (lf 17046683676) (lf 12953575601) (lf 12953575601)) (node (lf 16980353237) (lf 122607358967856) (lf 16980353237) (lf 16980353237))) (node (node (lf 112709673787525) (lf 3244351) (lf 8560118003799113007142) (lf 112709673787525)) (node (lf 10994736881380184383522) (lf 918813493921284112) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107668906181) (lf 105564391079976) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 1071979319209607224) (lf 16443613413) (lf 16443613413))) (node (node (lf 7674566190327676371080) (lf 3342701) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737416605713) (lf 954846689523630104) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092016033906830) (lf 9371873833230728282170) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 7674701293364533772296) (lf 1957999) (lf 1957999))) (node (node (lf 7969822186296669536392) (lf 1134990677302861848) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526425) (lf 837756396002066460) (lf 12953526425) (lf 12953526425)) (node (lf 1827015) (lf 9372081013107238862932) (lf 1827015) (lf 1827015)) (node (lf 14020088513050675347548) (lf 738678309751390228) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1106053) (lf 115457101795695841518534718) (lf 792723705108496420) (lf 1106053)) (node (lf 10478164980977407000588) (lf 878294296917508126) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227823600260169882) (lf 918828887084204060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368537) (lf 122606285062156) (lf 14564368537) (lf 14564368537))) (node (node (lf 110510650499205) (lf 3473693) (lf 1098986071956291652) (lf 110510650499205)) (node (lf 1384489) (lf 13691805772) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 7527109338470707314718) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441441) (lf 1044957720103157796) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 10671497359) (lf 3490121) (lf 7674728336952530599984) (lf 10671497359)) (node (lf 97318390292621) (lf 92368640737296) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 9371954888128416448552) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047028777) (lf 1071986468652433516) (lf 7047028777) (lf 7047028777))) (node (node (lf 10182981046450943836164) (lf 3219847) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11289920815357025861650) (lf 9297915701458217795608) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085556937) (lf 9298077853035035983936) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662549) (lf 855771899526365196) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630585349) (lf 141304157438144) (lf 936839992696242214) (lf 4630585349)) (node (lf 106113677910169) (lf 11274616867) (lf 106113677910169) (lf 106113677910169)) (node (lf 1432179870104240158) (lf 954868679756480540) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1810643) (lf 140752454778892) (lf 1810643) (lf 1810643))) (node (node (lf 2885787659) (lf 3211559) (lf 6494001601647080685604) (lf 2885787659)) (node (lf 57727112224777) (lf 1144037459110920259) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 112160789856286) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1004407181917274154) (lf 1892581) (lf 1892581))) (node (node (lf 44533509398541) (lf 3539285) (lf 8560172060188781084734) (lf 44533509398541)) (node (lf 12819243179) (lf 7822284257551779889168) (lf 12819243179) (lf 12819243179)) (node (lf 130306155323589) (lf 9371864818334892130348) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 765699906710355976) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671562903) (lf 878285499884830736) (lf 10671562903) (lf 10671562903)) (node (lf 16443187349) (lf 7527136356769936703512) (lf 16443187349) (lf 16443187349)) (node (lf 102762974726248130400632900) (lf 112163608428616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986815033) (lf 8707628891700623392780) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221798021) (lf 3227913) (lf 140748898172970) (lf 13221798021)) (node (lf 319523) (lf 1144008871808360492) (lf 319523) (lf 319523)) (node (lf 1564831) (lf 1144026463994478620) (lf 1564831) (lf 1564831)) (node (lf 8389402717) (lf 1004396185324437524) (lf 8389402717) (lf 8389402717))) (node (node (lf 24740957888523) (lf 3195187) (lf 8560118002699601379364) (lf 24740957888523)) (node (lf 128105521160357) (lf 6862873421732043227152) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135164195684672269221896) (lf 7084387486198430908456) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 1071979318672736304) (lf 7047258181) (lf 7047258181))) (node (node (lf 114909770817679) (lf 3162467) (lf 114909770817679) (lf 114909770817679)) (node (lf 16040583335) (lf 9298167898639304491024) (lf 16040583335) (lf 16040583335)) (node (lf 61028331806735) (lf 9298023806540972556346) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429720636300764741676) (lf 7674593206973476683784) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10330573028832560988168) (lf 1144021517400522768) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1107989974287171734) (lf 113259898847256) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 974919) (lf 139651667968076) (lf 974919) (lf 974919)) (node (lf 17114833147) (lf 1153055654421626892) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 22541666230281) (lf 3457297) (lf 140749435043890) (lf 22541666230281)) (node (lf 15369314469) (lf 954868685058244672) (lf 15369314469) (lf 15369314469)) (node (lf 12953526433) (lf 7379454321087469649950) (lf 12953526433) (lf 12953526433)) (node (lf 778319) (lf 122608298491966) (lf 778319) (lf 778319))) (node (node (lf 918813498284261508) (lf 3408193) (lf 8707655929791062081578) (lf 918813498284261508)) (node (lf 15772000427) (lf 1143993478645252112) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 7600959370658021179432) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 140752455139384) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638256168252833928) (lf 3342703) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1369121227708629008) (lf 1143997876691763224) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 44535523155985) (lf 9371900854828492554298) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718443) (lf 8781587002582412951560) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080612379) (lf 1144021517937393688) (lf 2080612379) (lf 2080612379)) (node (lf 1531963) (lf 954849988058529820) (lf 1531963) (lf 1531963)) (node (lf 1630359) (lf 139654889193596) (lf 1630359) (lf 1630359)) (node (lf 14020088513050675347548) (lf 801728704534691860) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1597573) (lf 9445881521099197104318) (lf 882795697656070180) (lf 1597573)) (node (lf 10551960982613777399830) (lf 878307491057238046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2072763) (lf 864793387331960860) (lf 2072763) (lf 2072763)) (node (lf 1008925627771322520) (lf 1004399483322499084) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 92919001391241) (lf 3408159) (lf 1098992669026058320) (lf 92919001391241)) (node (lf 57727112241189) (lf 1008922871206674467) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713432342661) (lf 102265185058846) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005191840) (lf 1004396186532397094) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 113810124955787) (lf 3359055) (lf 9003074054247129382960) (lf 113810124955787)) (node (lf 11611234445) (lf 7084324422609508073488) (lf 11611234445) (lf 11611234445)) (node (lf 44535388872717) (lf 7527109346167288709164) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 140753864745076) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10268876933) (lf 3441021) (lf 10268876933) (lf 10268876933)) (node (lf 12550824083) (lf 8264916047727113371672) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322191048) (lf 113262583201856) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1135041812513980628) (lf 1062937482385784844) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 1098969579281874982) (lf 2483200005)) (node (lf 123708011454623) (lf 1144021519011135528) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581247) (lf 1144019866924613660) (lf 1581247) (lf 1581247)) (node (lf 1827019) (lf 1004396184921784334) (lf 1827019) (lf 1827019))) (node (node (lf 10403029131) (lf 3326247) (lf 6494019616045590200356) (lf 10403029131)) (node (lf 57728185999369) (lf 16913031292) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893181639) (lf 8265096195010743402526) (lf 13893181639) (lf 13893181639)) (node (lf 1876131) (lf 1071979318270083114) (lf 1876131) (lf 1876131))) (node (node (lf 82209907429028706310520840) (lf 3539287) (lf 1153051260938453072) (lf 82209907429028706310520840)) (node (lf 11879637135) (lf 9371810759746200797200) (lf 11879637135) (lf 11879637135)) (node (lf 121509793800333) (lf 9371900847131911159852) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 1044923083607834632) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237139) (lf 837748700024881168) (lf 1237139) (lf 1237139)) (node (lf 16443023509) (lf 9298023787849274884120) (lf 16443023509) (lf 16443023509)) (node (lf 9003002018649834406084) (lf 116561655005256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693418338862825528) (lf 8707655913298387664908) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2617319431) (lf 3195149) (lf 882802294725836848) (lf 2617319431)) (node (lf 1368227) (lf 1008908577555300387) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 1008922871206674460) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 1062972117538930708) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143965709) (lf 3326259) (lf 1153035864822644772) (lf 42333143965709)) (node (lf 128104984289417) (lf 8264825971336519286800) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614661) (lf 8264979106917989695528) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 1004410480989077554) (lf 7315693605) (lf 7315693605))) (node (node (lf 97317584773261) (lf 3178857) (lf 97317584773261) (lf 97317584773261)) (node (lf 1071961176731369638) (lf 711652306021744664) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929432590) (lf 109963645616186) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 6789194527430081380360) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715631349909) (lf 864780748853870616) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543145) (lf 9298113859841822457880) (lf 4362543145) (lf 4362543145)) (node (lf 1777875) (lf 138552290541646) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 792721504877281294) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 79790579942186610048679940) (lf 3227925) (lf 1044936279357980728) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 12885426211) (lf 1368103) (lf 1368103)) (node (lf 17248559265) (lf 92369580261406) (lf 17248559265) (lf 17248559265)) (node (lf 1827023) (lf 129757338665068) (lf 1827023) (lf 1827023))) (node (node (lf 918828891648401540) (lf 3522881) (lf 1153022671085568042) (lf 918828891648401540)) (node (lf 26941055131685) (lf 7084261372214724771856) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 112161460944936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 140752455188542) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403094675) (lf 3277173) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 7084261376612771282968) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 138550948364346) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983758) (lf 6789041407241773760524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3959676955) (lf 105557613084700) (lf 3959676955) (lf 3959676955)) (node (lf 11585104751532957909018) (lf 1144001175226662940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288981) (lf 1004393985495842824) (lf 6510288981) (lf 6510288981)) (node (lf 17249050869) (lf 936836693356052500) (lf 17249050869) (lf 17249050869)))))) (node (node (node (node (node (lf 286725) (lf 16980484317) (lf 140748226986004) (lf 286725)) (node (lf 12550627475) (lf 123158389325852) (lf 12550627475) (lf 12550627475)) (node (lf 12819325099) (lf 927833887449874460) (lf 12819325099) (lf 12819325099)) (node (lf 794713) (lf 950373879711924232) (lf 794713) (lf 794713))) (node (node (lf 84122371432583) (lf 3424537) (lf 1044939577892864062) (lf 84122371432583)) (node (lf 1324114368157466630) (lf 1135014321366990912) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 614467) (lf 7822194193255813709854) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 1004396186398179364) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 43432789794823) (lf 3260741) (lf 7231952435987167510576) (lf 43432789794823)) (node (lf 59926403964941) (lf 9297870661063897497616) (lf 59926403964941) (lf 59926403964941)) (node (lf 7181279307) (lf 9371873823335123632168) (lf 7181279307) (lf 7181279307)) (node (lf 15638257831) (lf 1099000917779185732) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944596496389) (lf 3408249) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318390276241) (lf 9371657641756916432920) (lf 97318390276241) (lf 97318390276241)) (node (lf 12396644407632368042000) (lf 8265042170506912530496) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852679253) (lf 1153002877862707212) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1597579) (lf 141304358772929) (lf 1098968479770247204) (lf 1597579)) (node (lf 87421577519247) (lf 878304193193394216) (lf 87421577519247) (lf 87421577519247)) (node (lf 2072749) (lf 1008908577555300380) (lf 2072749) (lf 2072749)) (node (lf 1007699) (lf 1004410478438940684) (lf 1007699) (lf 1007699))) (node (node (lf 7379382255801213173892) (lf 3178789) (lf 140753058922600) (lf 7379382255801213173892)) (node (lf 57728185999399) (lf 14227767363) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840311429) (lf 7822284265248361283614) (lf 125907840311429) (lf 125907840311429)) (node (lf 942181) (lf 1004410480183771174) (lf 942181) (lf 942181))) (node (node (lf 9346855575561) (lf 3211601) (lf 7674701319752812838968) (lf 9346855575561)) (node (lf 11879686285) (lf 7379535378184181071888) (lf 11879686285) (lf 11879686285)) (node (lf 100344827885064449117683724) (lf 9371783753541599313964) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108407095464) (lf 1152998479547695112) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 1466517) (lf 7379535382582227583000) (lf 1466517) (lf 1466517)) (node (lf 696403) (lf 9371900858127027437632) (lf 696403) (lf 696403)) (node (lf 17114783987) (lf 6789140486433576091660) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074084997) (lf 3293443) (lf 855777398426681386) (lf 11074084997)) (node (lf 864779649745617040) (lf 954870334929666092) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 140200686117023) (lf 1135017065582231580) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056395) (lf 1044957718626762766) (lf 2056395) (lf 2056395))) (node (node (lf 13624270987) (lf 3309867) (lf 1153014974101405732) (lf 13624270987)) (node (lf 97318121824393) (lf 1144052854756982908) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 9298167906335885885470) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 1004403883784994864) (lf 1990891) (lf 1990891))) (node (node (lf 88520417992845) (lf 3318163) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819194023) (lf 9298077826646756917264) (lf 12819194023) (lf 12819194023)) (node (lf 8707800064226900869260) (lf 9372080991117006307372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846250155) (lf 6493992579054663139336) (lf 16846250155) (lf 16846250155))) (node (node (lf 13745439023113) (lf 1008913528579162128) (lf 13745439023113) (lf 13745439023113)) (node (lf 16577405095) (lf 109961363914776) (lf 16577405095) (lf 16577405095)) (node (lf 729159) (lf 9372081006510169096264) (lf 729159) (lf 729159)) (node (lf 8523849851) (lf 1153022669072302092) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355786375) (lf 3211535) (lf 140749300826160) (lf 13355786375)) (node (lf 10773096719422698307588) (lf 1135009369000722467) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1441187619047669808) (lf 1135030259721961500) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 116009886548010) (lf 15101305037) (lf 15101305037))) (node (node (lf 112709673787531) (lf 3506491) (lf 6789194543922755797030) (lf 112709673787531)) (node (lf 1400875) (lf 774698303697944592) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 7527136365566029725736) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 1004417078461595704) (lf 16443580645) (lf 16443580645))) (node (node (lf 114910844559497) (lf 3195245) (lf 114910844559497) (lf 114910844559497)) (node (lf 1450033) (lf 900803493189877784) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 9371864826031473524794) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135037413930401964) (lf 7674674271766769500168) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 6789122479188201341064) (lf 10200834072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515689) (lf 9372080980121890029592) (lf 1515689) (lf 1515689)) (node (lf 1728711) (lf 9371954912317672259668) (lf 1728711) (lf 1728711)) (node (lf 9372081034555501134010) (lf 1098966279539032078) (lf 9372081034555501134010) (lf 9372081034555501134010))))) (node (node (node (node (lf 155659) (lf 14093884496544902398014) (lf 8560226080294565445652) (lf 155659)) (node (lf 10478164980977407000588) (lf 138551552344092) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16845856947) (lf 1134999473395925020) (lf 16845856947) (lf 16845856947)) (node (lf 729113) (lf 1004380791624548364) (lf 729113) (lf 729113))) (node (node (lf 110511187370119) (lf 3375389) (lf 936856485370658884) (lf 110511187370119)) (node (lf 11342766215) (lf 1135017070347386952) (lf 11342766215) (lf 11342766215)) (node (lf 1613893) (lf 9371720695450234617886) (lf 1613893) (lf 1613893)) (node (lf 141302345474209) (lf 1004407181514620964) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9731956875) (lf 3408201) (lf 9002839867066505691184) (lf 9731956875)) (node (lf 59926403915789) (lf 7527028265980833103888) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634004080183119200394) (lf 9371900844932887904296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 140751447679056) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182728842672787832836) (lf 3506553) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1378133375235407890) (lf 7527028270378879615000) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 123709085573321) (lf 7822338327135587500096) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724936101522781798484) (lf 792721504743063564) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 872488965) (lf 1157564759124213952) (lf 801732003874881574) (lf 872488965)) (node (lf 8191210140627843072142) (lf 1008898681950502947) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956091) (lf 900825483422728220) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007643) (lf 1071979316256817164) (lf 1007643) (lf 1007643))) (node (node (lf 7379454317793767399556) (lf 3309861) (lf 1099009161700474990) (lf 7379454317793767399556)) (node (lf 57727649128485) (lf 15033720928) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412634141899923931268) (lf 9371810767442782191646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 140752454991910) (lf 942187) (lf 942187))) (node (node (lf 44531361898505) (lf 3424597) (lf 8707800052675719594040) (lf 44531361898505)) (node (lf 15906218125) (lf 9297996761853464100880) (lf 15906218125) (lf 15906218125)) (node (lf 130305886871749) (lf 7822338316140471222316) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 7674512142180183867400) (lf 7315742795) (lf 7315742795))) (node (node (lf 2080563219) (lf 3506559) (lf 2080563219) (lf 2080563219)) (node (lf 1515685) (lf 9297996766251510611992) (lf 1515685) (lf 1515685)) (node (lf 1728659) (lf 138551351017536) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 6494019602851450667020) (lf 2023655) (lf 2023655)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1062942981286101034) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 13087637548) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325087) (lf 1008918473160097820) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 122606285127700) (lf 1810525) (lf 1810525))) (node (node (lf 1155085) (lf 3211569) (lf 8707655926492527198244) (lf 1155085)) (node (lf 97318121808009) (lf 5829855753602429288464) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259970569) (lf 9372080983420424912926) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 1004417077924724784) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97316511015049) (lf 3490145) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040583339) (lf 116557896908816) (lf 16040583339) (lf 16040583339)) (node (lf 1695823) (lf 7822284280641524072506) (lf 1695823) (lf 1695823)) (node (lf 68726792233005) (lf 1153011673687425032) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10330428896601853558792) (lf 1134996725959720976) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107989974287270054) (lf 112160387203096) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 974931) (lf 123158993305676) (lf 974931) (lf 974931)) (node (lf 8523833451) (lf 1153035863212032012) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13356032135) (lf 3375377) (lf 1062947379332612146) (lf 13356032135)) (node (lf 10773348923200854310916) (lf 1144021520219095098) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575585) (lf 1144052852273938460) (lf 12953575585) (lf 12953575585)) (node (lf 16980353229) (lf 101165807853624) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552868493) (lf 3277119) (lf 1153051258119880742) (lf 112711552868493)) (node (lf 10994736873683535806474) (lf 1008885487810871312) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595131529) (lf 9298023796645367906344) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 1099000916973879352) (lf 15906676933) (lf 15906676933))) (node (node (lf 7674638247921714299016) (lf 3162479) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 35737416572945) (lf 1008889885857382424) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 8265096210403906191418) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 7674728314962298044424) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7969822190145161576584) (lf 1134996726496591896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 864777994168942620) (lf 12416524441) (lf 12416524441)) (node (lf 2023647) (lf 138553498501216) (lf 2023647) (lf 2023647)) (node (lf 1711436586065756268) (lf 747685509006147604) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1138821) (lf 141304358985967) (lf 801730904363253796) (lf 1138821)) (node (lf 1279072873654419468) (lf 774708756708950046) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581243) (lf 1008900880973791260) (lf 1581243) (lf 1581243)) (node (lf 15101272265) (lf 1004392886252634124) (lf 15101272265) (lf 15101272265))) (node (node (lf 92919001325701) (lf 3490077) (lf 140750643003460) (lf 92919001325701)) (node (lf 26940786663461) (lf 1135019269370642508) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 7600896314765679738910) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345375905) (lf 1071979317867429924) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 113810124972175) (lf 3391821) (lf 1153029268558086192) (lf 113810124972175)) (node (lf 130304007577771) (lf 9297915697060171284496) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 138549740404776) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282128667113555558440) (lf 1099008066416705644) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268876947) (lf 3375485) (lf 10268876947) (lf 10268876947)) (node (lf 1532083) (lf 9371702677753190219800) (lf 1532083) (lf 1532083)) (node (lf 114912724066449) (lf 9371864829330008408128) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664461525) (lf 882793497290637324) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 1044926383753330726) (lf 1409392645)) (node (lf 123705863954585) (lf 11274838056) (lf 123705863954585) (lf 123705863954585)) (node (lf 1432213955031851066) (lf 1008911876090232860) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1810635) (lf 122606285078542) (lf 1810635) (lf 1810635))) (node (node (lf 2885804043) (lf 3227943) (lf 6789149506826970382372) (lf 2885804043)) (node (lf 31339370061833) (lf 1144037463741677664) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 9298077834343338311710) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 1004410480452206634) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398537) (lf 3359063) (lf 8707746012778725933118) (lf 44533509398537)) (node (lf 11879669903) (lf 8265006115321614434320) (lf 11879669903) (lf 11879669903)) (node (lf 114912724033677) (lf 113261241024556) (lf 114912724033677) (lf 114912724033677)) (node (lf 7181262891) (lf 792721504474628104) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268893319) (lf 107212047613968) (lf 10268893319) (lf 10268893319)) (node (lf 1351829) (lf 7600923333064909127704) (lf 1351829) (lf 1351829)) (node (lf 102762089264516544363790356) (lf 113263120072776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852597305) (lf 1153014972490792972) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 7231862348606289805445) (lf 3293449) (lf 801737501433020464) (lf 7231862348606289805445)) (node (lf 352291) (lf 1144021519279570988) (lf 352291) (lf 352291)) (node (lf 2089151) (lf 1008919572671741980) (lf 2089151) (lf 2089151)) (node (lf 6510321693) (lf 1004399483859370004) (lf 6510321693) (lf 6510321693))) (node (node (lf 15944059559941) (lf 3227955) (lf 8707691955289546227748) (lf 15944059559941)) (node (lf 128104447385737) (lf 7379382255796850196496) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527523827993837576) (lf 7379535391378320605224) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047258149) (lf 1099000916437008432) (lf 7047258149) (lf 7047258149))) (node (node (lf 88520417976457) (lf 3195235) (lf 88520417976457) (lf 88520417976457)) (node (lf 16040386703) (lf 138548129792016) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465414) (lf 9371810782835944980538) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639757) (lf 8560036922513145774088) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10330573028832560971784) (lf 878296495538143256) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1107989973884518550) (lf 9298086838244058185752) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 581655) (lf 9372081008709192351820) (lf 581655) (lf 581655)) (node (lf 16980599027) (lf 738678309348737038) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 40133852274697) (lf 3490065) (lf 855785095008075832) (lf 40133852274697)) (node (lf 11611185285) (lf 954870336271843392) (lf 11611185285) (lf 11611185285)) (node (lf 17248559289) (lf 7600815249972386922526) (lf 17248559289) (lf 17248559289)) (node (lf 1040479) (lf 107762877620292) (lf 1040479) (lf 1040479))) (node (node (lf 7527046280383705464964) (lf 3440961) (lf 9002803834970951778346) (lf 7527046280383705464964)) (node (lf 12550758539) (lf 6198817656675055681552) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 7822320299542938452008) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 1004417078864248894) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 1369129474381414416) (lf 6198817661073102192664) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53331750412361) (lf 123157785346106) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943823) (lf 9002947931467330224136) (lf 16040943823) (lf 16040943823))) (node (node (lf 3959660571) (lf 107213658325020) (lf 3959660571) (lf 3959660571)) (node (lf 34638576115755) (lf 1008893184392282140) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023575) (lf 1004380791356112904) (lf 2023575) (lf 2023575)) (node (lf 1711436585663037532) (lf 828750302298963988) (lf 1711436585663037532) (lf 1711436585663037532))))) (node (node (node (node (lf 1138823) (lf 9445881518900173848766) (lf 936838893184614436) (lf 1138823)) (node (lf 10551960982613777399822) (lf 1008895937332641822) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980074669) (lf 900822184887795740) (lf 16980074669) (lf 16980074669)) (node (lf 761931) (lf 1004400582834143244) (lf 761931) (lf 761931))) (node (node (lf 110511187435657) (lf 3440927) (lf 140751448309840) (lf 110511187435657)) (node (lf 31339370061863) (lf 1008922871206674499) (lf 31339370061863) (lf 31339370061863)) (node (lf 125908377215173) (lf 9297996769550045495326) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005126304) (lf 1004399485067329574) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10671480967) (lf 3408207) (lf 1153051258790969392) (lf 10671480967)) (node (lf 15906218155) (lf 8264916043329066860560) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162573) (lf 7822257251347178405932) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108541542568) (lf 720652915320127496) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117108257235077) (lf 3473789) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515699) (lf 94568200896536) (lf 1515699) (lf 1515699)) (node (lf 8265082710607389065360) (lf 9298086860234290741312) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023543) (lf 1098966279404814348) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 140748629737510) (lf 4630683653)) (node (lf 106113677861009) (lf 878304193461829676) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575583) (lf 918844280247222300) (lf 12953575583) (lf 12953575583)) (node (lf 2056415) (lf 1004399483456716814) (lf 2056415) (lf 2056415))) (node (node (lf 11476770955) (lf 3162411) (lf 6789167521225479897124) (lf 11476770955)) (node (lf 97318121824421) (lf 17046683683) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503794375) (lf 116558836432926) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 1099000916034355242) (lf 1925351) (lf 1925351))) (node (node (lf 10035389090457605750796) (lf 3359067) (lf 1153055658985029712) (lf 10035389090457605750796)) (node (lf 16040468647) (lf 109960827043856) (lf 16040468647) (lf 16040468647)) (node (lf 130305886822541) (lf 123156845821996) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 1062937482117349384) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671546503) (lf 864780748316999696) (lf 10671546503) (lf 10671546503)) (node (lf 1098979476094877844) (lf 9371810764144247308312) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8117540287063797563540) (lf 123158724870216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1693418338862694456) (lf 1153018271025725452) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2617368583) (lf 3244301) (lf 1044931881311469616) (lf 2617368583)) (node (lf 1400995) (lf 1008913531397734458) (lf 1400995) (lf 1400995)) (node (lf 35738356228145) (lf 14227767324) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369933) (lf 140752454844436) (lf 8389369933) (lf 8389369933))) (node (node (lf 42334217707533) (lf 3211577) (lf 1153049058962374692) (lf 42334217707533)) (node (lf 6789194545579406164104) (lf 83572547584016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 102265856147496) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 1062972119552196658) (lf 7852564549) (lf 7852564549))) (node (node (lf 114909770817677) (lf 3211625) (lf 114909770817677) (lf 114909770817677)) (node (lf 1071953479747289230) (lf 756688302966538264) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405666967695) (lf 9298059835337991585850) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127393965) (lf 7674638242969750470664) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 101715094446217) (lf 878307490654584856) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 123155503644696) (lf 4362543129) (lf 4362543129)) (node (lf 1827033) (lf 139651802185806) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 801728704132038670) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 79791760533807327459983364) (lf 3277077) (lf 1062950677867495480) (lf 79791760533807327459983364)) (node (lf 1324080283297005574) (lf 12886237248) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 141300197695665) (lf 9297915704756752678942) (lf 141300197695665) (lf 141300197695665)) (node (lf 2089183) (lf 130856850292846) (lf 2089183) (lf 2089183))) (node (node (lf 1171471) (lf 3547567) (lf 8707718980185845383210) (lf 1171471)) (node (lf 26941055131661) (lf 7379409277394614468624) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262142083443769480) (lf 9298077839840896450600) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 1004417079266902084) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013756563) (lf 3309941) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 7526983234382605828120) (lf 11879686289) (lf 11879686289)) (node (lf 44535388905489) (lf 139650460008506) (lf 44535388905489) (lf 44535388905489)) (node (lf 7852679219) (lf 720657313635139596) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959644179) (lf 109964249595932) (lf 3959644179) (lf 3959644179)) (node (lf 11585104751532957843482) (lf 837761893560287260) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973385289) (lf 1004396184519131144) (lf 5973385289) (lf 5973385289)) (node (lf 17249050861) (lf 1044923084413141012) (lf 17249050861) (lf 17249050861)))))))
set_option maxRecDepth 524288 in
private def p39271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc37f805f1eea0d4479541f184b21dfc1c8400785f633447af83b71e5e14bc0028007005a00dc01f8f251ede1fec7b9830103e23d6a3fdc53f0ff507c61dc8f77074a3d943bf91d5052a33447af825b1c0e382405f80f301f60494288853f0a7a14c40f88f728a5f0bec1db8f2f19a23d7c2978f73061a0c047928f5b009a02fc07980fb024a14441d28f6502f60ee47bb877f04b23dcc05f91d5052a33447af825b1c0e38244bd85b31ede14f429881f183e21ca43a3864d082248143bf82590db2117421487e90ea247cc4b2497b8a221dfc7b986d9017e475414a8cd11ebe096c7038e0923ea475c7b7853d0a6207c439487470c9a1044901837908ba10a43f4878f0ea225ec903c98312d1480e0bd877f04b2480a297c2fb076e3cbc2978f2507720e947bb8f650ff6144429f8f6f23ea475a3fdc04d1c0e38243b5c0fb0ed6201c3fd9142a3f31224259c53f0965475e24186df0b661262297c2fb076e3cbc6688f5f05fe3d6c39f852f239a3dda297c78305f633447af82ff1eb6096c39f89271c0e38240c191d7074a3d948fc8f6f2412481c297520b90fa260c42f5209891212cc3b491c50cda14ee30985c08a5f14ec297864ca40f1cfc3fd8762a40b0de4901d1f3119947e60bd877f05f6120c36f85b323ea126428880e10ed21fa48fc51d799a23d7c17f8f5b05f6096c00b805523ae0be47b78f6507ea120c36f85b304b21dfc0bd839511a620e443d8901032a038424c51d599a23d7c12d91d505f646947b78483240a09ec00b802d009a01447928f2f05fe0c347ad8f7323ae1cfc17c83b91eca10747bb87690dbe16cc9015205a3aa0bec8d28f6f090633447af86d10de21bd47b98f77061a0c047928f5b009a02fc1db83a51e5e3d9407d85b3007e480e28891f50931480643d91ff9326234a427c84f111947f61a78f74a3f7191c2a451f98f1e06544bfc84912fd47de46b8983118547c624484b2a3df120c24c878f120e25f64b9897ca3ab0ee47bb825b075e3d9c8f7804d065647528f7cf2523de46947b783b91eee1b7c1db8f2f006e120c2d983a51eca0ebc7b391f5093205ec6688f5f23e220e443d88cd0326065406e83e107be0dc28f8c3b71e5e0e947b2817b07723ddc3bf825923e147d60bd877f04b224048f9c83923e3234c1c951ef876e3cbc1d28f6502f60ee47bb877f04b20c641968f5b1ee61cc405a82ef1186210446b8392a3d31cc412b91e8a3db22fc4c98900a3d7265446751e9816a14843aa896523cf20e445f82ee92db21344b651e5932622ca8f1c7010e3d47864b287548ac7210445b406b891601ac2b187090985477e18091dd88163d6a8edc73105d91cf639d873d0c99476645989931199475e0268f25002e33447af825b061a3dcc8e0c40b238146f605a82ff05d546e61448f54a36326544604cd1a37246c48dc91d7237a33428ebc25723a546f68e983f72379334619191b9057e0ee47bb83af1ece096c668804d23ab09ec37591ac92f3234c4c9897899a33c941db832323720afc8d28f6f07720ebc1d28f2f1eee16cc36f803f09063d9c7b2817b23a2234c41c887b120206540c984991e7603841f083df08f233428e9c3331eb547460bd838ea39f02d417887290e623dcc8e6c8030ec5472e39f8762908b211446c51b9a37247261dc8f76a38f46ec42d51c58912015437b84aea387122402a86f70961470639f82f8a37346e47aa51bf84aa0a02440c1931093212444051b9a37246f61d28f64a377264c45f51b984aa0edc7978323075e3d9c0bd877f0726234c41c8901237246947b784830dbe00fc2d984970f6e13143928f70a37309543bf83b71e5e05ec1c988d5107a22d414a82d11ee21bf414051b785020e448dac8b52367265446a51b186763db28d7c2592355140612c82a70a0146b63db8f708a0314048d5c00d0725153637586f51ee21edc7bb45478a9a18dc2a34861928e21828d4c9831209469e12a8286a34b096c02a86f704f5468e4b491a1930622aa8cfc6dd007a09ba8cec74901960be28cdc6650c221a6a3b3c7670d6e1daa8ccc25700be0a0a8cbc9a711354656374871ca3271bbc404519180ba14028c7c2e305be1bac38e518d8f461f048c5c4671312262c47b47278e4e32ca8c4c98d230f25dc48951858cf6185c2cd869a8e4f1c5463e47258e4e1ad439251838cf616a430885f8a3030a8c14b8f4ca2bf19ec2c5850b0acd13b633e915e862b02fc18a80f289bf13b426f85f89d973b3476585f89c47388c71285f8a2ff1d043be47e58fca1f8c367517da29608c48bdc2030055140637e828489f714042f084fa8e8712242dd86f309651d063a187410c9945e630d81eca2ef186c0f75175929645ce4cd892ca2e319742db916f841e45b6497898b112545ae44891699336252a8b3c5050a4945961218beea2c70fcc0d081ec8ba717642e9880ea2c319ec2c7915f897a15aa8aec4bd0cf6163c2b3515b8fc220728acc67b0b2a199c34c51579136269c44151558cf207f43e8821f22a7203c4518951135d45460fb83fca29f1d2432641f1924e0be4209864c83cf07c42f281e6924f104406482f88b0f133424a858712062654493514d8df61cd43b9514b8376080411851498dce1c723abc7570eb61b3a8a3c2050455451633985fd0ca21a1a8a1c0bd018219328a0c25304d5) (ReplayFast.packedGroup 6 0x3d940038f4b04a60ca440187630e7e3d6c1fb827d1e4a0c0c8e788c3069f260c455826e84fb0ca437688030ec61ce439d873f0ece381c7048541228609f490a8f5484fb000c7b683151eca3d6c1fb80071e96094c13e8365029203cc0258f2f23a223644b988b9118a0996143800b05e103f64618983116e0a1a001c0071e9614bc7ad80fd060a3dcc17e8f5f00060cec7aa829d1ee20d0c7ba86ff0e6a0d04795805f06063c9413282fb062a3d94129834f1eee1dfc29f86b312b623c445e82868a7f1b947038e0909063dbc29f804f0ed514be00180071e960cd41a38f5f052e3d5207ec003000e3d2c129852f1306230c07e8f5f052e3d541aa8353243514be0038f4b04a622dc297833b06820d0c7aa8f2b1eea017c37f82868a5f000c0038f4b1ebe0aac14b8f6707863d521a7c003000e3d2c19d8f55053200261d98f668007001c7a5825300063d5419d834706aa0d4c7af8f5b1eea3cac17e91ab1186260c45584048007001c7a58253069e3d6c0048f730dba1cc418280011306230c1778003001609ac8f3827e8003094c45588b704d6000413f4009869e3d6c0038f4b04a600241fa852f05fa3d7c1a083431e563dd405b87350dfe46dc1784009801214be1a78f5b000e3d2c2028283114e3cac4c9835910b900261a78f5b062a3d940038f4b04a60bec17e8f5f06820d0c2368f2b1eea1cd437f9199116622d44c98995114e255c2978f770dc21dfc13680090d6514be4018428881b200c7bb434f800e3d2c12f8335069e3d7c7ba86ff237e22cc4c988a7080a0c241858f251ee6101c9014405800e3d2c129826704d200b4020803d00721b743708f6f1e5e3c947b98f770a7e1d0a18ac4051eaa103435288a7132622fc459839f1ece001c7a583151ebe0aac129852f050209fc7ad86ab108110162028f6d081a1a944538993117e001c7a58253068e0d541a9921b1eb5103618a91c11ebd10161cf8f67062a3d7c22f8405000e3d2c155826104a647ac7ad83491e56477479292031ee61b741858373081a09a28eec39f1ece001c7a583151ebe0aac8ee52038e7e02fc19082f8a3d70e7c7b383151ebe117c0038f4b05560bf490186a4a3bb0c2409486a506e210368f588a8880b47742028f6d062a3d7c0038f4b05fa0e7c7b3845f07ea0aac1298e071c12103c20686a5114e22a44c98995117e233c8de91db06e23c947b981250a660cbc07c51d390061bb43b446a5873e3d9c0038f4b062a3d7c15586a48193032432640fd868633440038f4b04a60d0490c40f981f2005c07e48ef91de25cc4624315872e0c52352c0071e96094c1d483a71eee3cbc370803d04d90c5635283151ee6474c7bc52158dca1c1c164871ea3a711ec3ff8428862b0c540038f4b073e3d9c12982991eaa0cf479591d306663d6c39880b705de230c4c188ab233e0e9c79751d3800e3d2c18291d2862b487c7b88315000e3d2c36e825304d2229c4c988b3117e48547ad87312441486690c8f2aa443001c7a5825305de002c05b827f1e560cf47aa5215873e48547b34315800e3d2c36e86a5073e3d9c1308253060a0c3c7ad8f25017e0be490a86b70d7e22cc4c988a704da00b438f83830629487e1cf8f670f6e0ea47bb521d874e07b290dcf751e5646ae39a92188d4b0c4c8d58f5a8507017c12986a505061a8c3558269241e4862352c253116622d44c98995114e230413486a5243146ae17d80071e96094c19483271ee646ac7925219816e0bba90bc6650b8148560038f4b06663d5414c852ea4271aac14352118906148424c520fa376229a484c9471211479e8f288a68a6714cc2a0864ca3571cc405a91e723554836298864ca41313040155205890616cc24b5203915247ac1b951c184c2001c7a582fb06120bf41858f251eb63dcc05f91c089671bb40038f4b005a010401e80391ede3cbc79284890b7612ca42ecf750dfe1cd442e51fd800e3d2c17d82fd05f23d6a8eac25305fa0baa8d5c8a7000e3d2c01c825323563d5413782670dba0a5c7b983291ebd46ae45380071e9600e48d591d51ee147ce372871ea3bf1b9c39044df89be1c828eac707000e3d2c129826f04ce1b448e4c2950e3d46e616591ad8dce1c7a8d5c8a7000e3d2c01c82530dae09ba4c0c0530e8521364268980800f0ee47bb91d5000e0b047b382c5235920f6104820700551fee23b8f78800f1fec7aa8f5b04ae475414a8007074a3d9414088b5107a23543fd8f5b04ae0edc797817b07261dfc8e4485d84ae22cc45f82831083002c1774839932a2172003c6ad23aa1fec7aa8f5b04ae0a541d283b71eca3cbc003817b001620e2003c7fb1eaa3d6c12b800723aa0a5435586ad05de2304461883d108222d446b91ab04fd46de46185632331334639a8f7490730e4c8da827e906f20dc00947fba3aa0a546688f5f075e3d9c41c845f1eda0edc1dc83a51e5e3ddc7b2817b0efe09648db8f550726235441e88b50ff60a028dbc3af1ece33447af883908be0d1c7b64839a36e20e445991d5052a14bc8dc51b7919a4754003829519a20dcc7af497b85120b8a41dc2550721153641d8012800f475414a8cd11ebe096c17d80070d6e1bac37886f51ee23dcc7bb830d06023c947ad80bf05f20fd48ef8f6504b21dfc2a68f6705823d5437e91b68a9b153400347fb8dfe47f2297c2550502)) (q (ReplayFast.packedGroup 6 0x1b44370840d0ed1003e0048f5f000e3d2c000830b1ee60abc7b882fb1c12381c17e8f5b04be1cfc49383091e4a480c20985330501000e02580fa800303f40048f5f062a3d940038f4b04a60004092827d1eaa000c7b882af0dae10144538993117e234c4aa82ed072a0044007817b23aa3cbc7ad834b06923dd479586fb02521acc792872b017e012c7b9831f01e50bb60048f5f000e3d2c0018f71055e1014455898312d2229c4c988d3117e03f418a8f6504a61abc8e88f2f04fa3d54000812501fa00247af80071e96094c1768f5b06923cac0948f25009602fc07980f5064214447b986dd0ea910d617a86ce869f263c175c9511115000e000812501fa00247af80031eda001c7a582eb1ece0aac22f8405114e22a44c9899511d6237c21a83e30432071479d8f7908fa091a175c3151eca0d3c7bb877f000e3d2c370827d1eaa03f41658707062a3d940038f4b04a6381c70483c5078e0e4426f88d91ede25cc02082ea869f09f41a78f54862f02fc079400180023d5413ec0091ebe001c7a58297062a3d9407e8253080a229c4c988b311a609fc006838e800300040048f5f062e09f44c188d106e90c5e0018f6d00123d7c22f8f6701fa0c547b280071e960a541578f7107623cbc01e817b062d0dde8ff88a6862f1c1c18a8f65000e3d2c1298e071c120f141e3838f09be23647b789730dc60bae456826e800303f40048f5f062a3d940038f4b04a60c5c79580011eaa0d5c1a48f751eb61cd417688c1132a233c1bb4001852e0dc4468898305d6000218bc0091ebe001c7a58253062e3d5414b805f06e2476413f4317862e260c13e434f852646e218bc0091ebe23441bb427d81fa00247af83151eca001c7a582531156235c20282af1ee21c1c13e8405052a46b213ecf770dc21dfc1378005072903f60018f6d062a3d941fb8f5b01fa0d24004827d02de3d7c0038f4b1e4a0c247958129062e0aac7b386a51ee61b7401c82530d560ddc1a788d08d57001c7a5800301fa3db418a8f6507ee3d6c1a4800904fa05bc7af8f2506123cac0948317052a0aac7b382af1ee21a941a5842d085e3dcc3838f251c0e38241e283c709be3dbc2a3852116021aac5a444df8dd2137a355c8210c9608c2352cf6d062a3d941fb8f5b04be382439f831f124e0f141188af9085a1fec58e431780123d7c13e8f25000e3d2c184840500123d7c0018f6d062a3d941fb8f5b01fa0d24795827d1e4a04a40038f4b061222a44ca88cf06e90a06372876484fb000c7b683151eca0fdc7ad80fd0692097c1fa80091ebe001c7a59203063a09947b987290dba0c2c13e88a9115626544c188cf12d21d4c3aa87e90a220a041b9828788ba10a2140cf5f000e3d2c18e82ab1ece10a414380f884fb00240018f6d062a3d941fb8f5b07ea099435f86b7050209f2143c47502e50a067af80071e960abc8e48f7084fb00247af80071e96000c7b683151eca0fdc7ad825f07ea0a1a07ec0031eda0c547b283f71eb6097c1fa80091ebe001c7a582531eaa0a5c07e8f2b06a23dd437f82811166264c453827d1e4a0a1e9018f730616101213ec0071e960a5c184840481fb00247af80071e963d5414b83151eca000c7b683f71eb60fd412980ff00be0d8c13f87451166264c45380fd0809099612f80bf063a0be207ec25f000e3d2c18491fd017e3c92004c0031eda0c547b280071e96094c0048f770dc21dfc07e83f71eb60cdc19983391e563d547ba805f0dfe0a1c45988b51326265445388d5072600140bd826d1e5e0a641d88f6681fb0c547b280091eee1dfc0038f4b04a603f47ad82651eaa0cf439d86a51e55099607e8f5b062a3d940048f770efe001c7a58253072223644b988b9118a09f479583451eea1cd437f826484fb02dc02f921305e103f618a8f6500123ddc3bf80071e96094c19b833306723cac7aa8f7500be1bfc1c891b5050d00260038f4b01fa002436886dd1ee609f418b84b38e7e473213ec0fd0012000c7b683151eca001c7a58f5b07ee09f4461898305d509f60018f6d062a3d941fb80071e9603f400486d71ee21b747b986a304a60bb4181827d1e490bae3538253096503f60018f6d062a3d940038f4b04a61ca4355873b1eaa1d0c7ba8339068a03f47ad8f2b1ee60fdc02f80b70dda0a1c45a899511820bac17d91cc8e871ca439a872b1eb63dcc18b86ed23991cee199833f19a23d6a004c0090df2000c7b683151eca001c7a582530e763dd419c833f068a3d6c7aa8f2b07ee1bf402f80b71ee20bc437388c3130622dc8e4827e8e771ab40018f6d062a3d940038f4b04a61bfc7aa8333067a3d6c79583f70d4b02dc17888c3130612ce46b8390801300247b980fd09663dd207ec0031eda0c547b280071e96094c19c833f068a3d6c7aa8f2b0a7e017c07e44b380123dcc0018f6d062a3d940038f4b0966265446088d50a7e3d6c7bc86a507ea1ff423d831308511a9618a8f65000e3d2c12991d107763cba29fc25307ee0c148ed44b39ef225c43b8880b0ffa0d9623d882c8013000c7b683151eca001c7a5825309661bb41b28f710652200c8e58f5b07ee14fc7aa833d1e5602dc17888c3130622ac35282b300111a960038f4b0a83094c136453f86ca3dc425980071e96094c14e82811166264c453826c8a5f052407943658dda12cc0018f6d062a) (q (ReplayFast.packedGroup 6 0x116400152f588b608aa979c0ed00554bc62d385b6a5df1a043348619046e1a72976c115045d4bae95f8468a56b075495a8886a4eb19e493a489b8cf2119c47988f7134e262c44d8989043a4ba62ec87c0a5cf1c3447a52e587d241f2439ccd307ba4b0c3928d2b16421c5403c910b03c63d820a0d2bd028224444c58872a5c71c5469552e18cba4a9a96fc4b709b14a36330928ca55b09048c248ab8cba22aa944c4310f460f7433c81ab0c1e4ab494452dd8576003a423c013128e211a96dc65703ea48c633c92308b831e642e052d98356074a95cc44925711cee33c873aa5af112483b473b8f3e176439d83d0a5ab01d40ea527b8cfe49ea969c94b1336224410952d1837245da967c1b90bf14b36067820ea597186c04f817502e602ec07d804f009613e42fa81e8a5931c3443852c793124ad64c592b49267254449952c58e4a429a43cc8ff10f124764d3891ca5870dbc59041d7808603ca0e7c1d70b96073a446c88d0cea156c47f8924a44719ec11b9222a58318bc3108210a57f074c91488f6a3bb16a48ee40118b52004295ec7150c1601e425b857909b14aee47e8468a5730e5c95252b7893e16f295ac8f708d114ee2d4866d0f3214ea8a3c44b038208143409147246608c2928c60324a117062d4866d0b814ace0da8681046608a40f781eb021a065c93252b1a49a4abe4a7895111f611a2956c9a711e6261444184670f820aec0ea52ab8f9a1e8c94c52a983561a92953c18904211a9633c86a4a54b0fa420252a38b521702950c321253f1efc1e7c3cf133114ce21681ab08c614cc4ad529d92d223d294dc7d1253310cc8a9c67722a54a5e30786630b4e06243c585b9252b499c3df4b1d8cee2c7293ec5a7031249f2949c1a3033600aa948c68103820814118528f8bea17cc1e8528d81ba083a003c67f000d4a2e285864c800f113441a8006a49719cc32a87c724954a2644d89a5043a18bc407528782524a164478212879f266c4c343cd879a17dc1e75283912e25444d05153a2a60872412c7ad10494a060dc92558c2a07aa412c67f104a495293fc5a724fb1e2c2dc527b889a001a93cc6630c1e1e2c7b852778f4610bc58e5275843a49ce2998466a4e306ac0fa83df2397183c32e8189239510362068464a4df04a4232526d83060842935c61523d53d9631d86331ec93c962268f24a4d3027c8bb5267a2e6261a932c091010e00aa931c7a311a9498633986070caa210292fc61b03d523964cd88e4a4bb261c3df525b8eea496249bc9a7126e176a92cc7a70f561b3a47ec8ff11f9248e4bb8922a4af06243c588d0a4ab1f5440d525380ee0752928c18903a5493e06e8f9ca46f16a43cc9236a49b181c32b8686a497203c7978686a49320a492152478d02114c8a352459046490e334869c8b8306842e052418e0e1c8245bc5d703a10a061088281116d48fe108923d8502269221cc681087148ee340843f2472018411752398d0210fc7b3826b040200aa21cc439228d48de33685c0a46b195c6685233822a09427bbc8f311f6269c4a8889b129e3ddc10e52178b52485a918ccd10356254c10e88a591fe2292917c44907a148b633385990d3548ae32b860919a2074c4a692299316221a352c6a50439103620689a4a44f1a042279146a44b1a04911c44f04f9488633f84470456192c40d4f6d9eda226a90fc6090ce607f48db821ca4371f7c3ee86cea433009407d52138b5a1f743c051fd8cfe1f842298820a3d716a433585c0a3cf16a42e051dd893616f28edc0cf0425476610980cf02d547562d485bca39f25444a751cd83ee08428e5c1d3239308448e0c70d110946e60fa81ab062a08728dbd15703a5466e0d5895a815f10ac23240ad815a005405751698cfe116c40d4f799136269c47984649eef172c3434f758eea1de43674f7388ae206a7b8c1891157169c4554f6f8f9a1fc27afc6771ebd3db64d38948916f19dc45b4f678d0210fc7b2c1c104553d7e3438949134e22de44d89a5116d22fe33188be9eb7080c086822891a3180c2d388d09eab45147a5c463129e254447d4f2f92923cae4d389a4930326048494f25872e0f42704c44b0d0207048a348bf886222fa703c29307ad33463048686963b203c4d289a711e6118a4b8c4bd09fd25a64cd899892b719e421681fd043924be4a59144925b24b44cd890e91bf262c49748d987520f4246ac6770f8e0c8440788d39332266c4d448d18b72074c460c92d1336221245fc6770f8e0c844cc899b113a26a445bc21d0bb2203a459c44d103522ae2dc88a3925e262c449821090bb1c0440c48418fe21a1c401d16913311fee0dc81ea8ed718bc3f847538f061fc23a1c95111451cee215821c8e1f45ac108470d93362242355c94f12a2263a352c4630a67226c206c9a711e510160dc87ad07a10c863e387f0862b0844176c89b0503269c447427d836a451a136c67b233509ae101822a81fb010413540118cd6126c2df400f87be183c0ea40098e1e1c342fc40078fc2000e3d6881a80030c547b280071e96094c7038e0900123d7c07e800105f60bf418583091eb63dcc792825f0e7e480c05f8927082614cc0018f2f007a05ec007801104da229c4c988d3072a1dfc8e98f768023382470380091ebe001c7a5800106163dcc17e8f5b05f6097c39f892706123c9490184130a66) (ReplayFast.packedGroup 6 0x19c2fc51b98cca1a628cfc1bd0055464633a93348b0f120c2c340798af201e28c0c1c1247145f60e0923aa2e319cc91551658cf246e27b8c65d1ee13dde3398f76a2c71b7c8f751558d0245f24d3c5a722e1266e0fe92aa932b07f497e49938bfe4bda4c5c30723d12626219915493070da496140fd8dc603f24bbc673249925d636d921092e70a848c0496f84b247424b3c2a92321258e12b91bc92b3094c8cf49518c2a458a47fc23722c9087e33c821e84ff095413f468b8ce61a2a1c9c25907250e4612c8390872b09641ca438f84b20e3a177c25705dd0bc612b82f0892b120c24a44978906125a24cc483093109a6129826884df094c13745598cea15622dcc5a70b7116d62d385b48d1319cc344480f8cee203a10dc6790435088633c8220902319dc408480d8cee203240ac6771029157633a855c8aaf19d42ab455b8cea156a133c25304cd23a647f88e8927f254449f487792a221da44bc951112d24564a88914907f260c41f487d930621f242ac98310a925064ca89408a9b26542a64903932a240a454c9951151255e4ca8966923325dc48c487592ee21d249cc98b127125564c589889277266c49d49179336245a465c99b119524f64d3893c91c7269c47148f191e225d24a3c8f112c5242e478890a90d7251c4354857928e215a470c97311c121fe4b9887e8d67264c3594837932620da4a2c99312dd23ae4c988ea90cb264c43246b392aa1aca4a1c9590d6525064ab86b28c632514318493f928618c249ec93f0c6124ee4a086308bb724f42ed49399276176a425c9390bb5004e42580129087210c009483f907e004a984c7a325331f440fe9298a56f1bf4142c2550509087633c821ca5231824342c6730d094776309866b23b9204e33b8812a49319b495b485d8cfe2172916c67b2459491630d930884d71a0413551d78cfe49128d5c67b2491456e01f91d6924f095c8d547818cfe456a255c489095512c624484b08b5b16b43c045af84be249a0c0c5af030109ee12d827a8d3f19ec34f469d8cf61a7234dc67b0d351a6633d86988b8b16a42e245bf8b5216fa2e1c5a90b85143e246850e895b122425644af891212ba2b3c67d0acd1a8633d86a08987122c26142f984be0be22b4c67d0ad1159633e85648ad719f42b5456d8cfa15b2410c67f1041206633f8818903b19fc40e422f8d0208ba114c681045108ae340822a845b1a04116481b8cfe206a40fc67f103d48d630b9234a427112c9484825888220923d3c7a72425480e12f9202a33b097c8ce51598c2e45628a5c68122954bde2bf92f684631a0411844bf897e17e299ac21b0c5a1562999c50b0a91487e0d5921ea663010c05252b78b521e5c95b485d8f5621722dec7150b794cbe33e84bd0bf14cb6472889c9eb71a047ad52358cf6199c2ca869aa40f06e48bc4cd18cc624b2482d2071209263e33191cc931b268448dc9511235253e49989a0925b07d410849138f8e198c3f848418ce62102459c67f0fc222ca445c92d09a5221e3398cd1129e25344a8898b131e221c98548898ce648d22dec5a900f6183c1f0898d0bb217540ea8889111625dc4a88913131e135c3e1848f0f0616f2995c10d022200aa93ec60f0cc649f2985c60f07c201ec38a930aa65306d492346878ce61a1a993c7cd24c14c968e481cea55706ac955498d8b52183c1f08715264a1f042eb898d131e25dc4a889131116135c0e7848f030616fa992c60f07c201ec38a81d5069e1f0298ec23703d509f633d823704f94ac63d187c70cc62666300878b0f7e261c4cd89990fe14a064c387baa46f0fa40d09280912346941df4873912221cc694841d19a60f7469192b11a7e185c3089236a62719e40d5821ca61b19740c491cca563334c20e8d29263a21cc4488d2307ba1f5433f8d3f173e19a441192450d324c340018246912321cc98e8d29083a22446695237973e34ec9898d2a92232e7c0c48d3a9123195c33987d50cfe0f746918b9f246e181c92685e31296253c4a6899b12a2262c44888fb122247342318189085634ec41086130ef634ac69b807b0e2a15dc96f52378cae19cc5cf924d1296266c44891cd0306062491b8d3a90e74c74694841d10e618649588d3ea647253c4a888fb25db0f7423448739a52334c1ee8d292632107498e92b10cfe334c69f8669248a208c11b82410d32322c961838b164215bc216887308c245642c788f91a6234dc4bb80dd020621d409f52b199a60f7433f8d2325da19cc95852ed8ce64b0c926894f12a223ec231842b085a322c0da823325d94c3611d859b19164c3469553218306479a98ecd2919a60f7498e531f830607aa98ecd29263249dc6a2531b8e2a1f0298cc41d1a451f663ec87d70d9d4c5e4c589108b6f169c0c491cd22da16da98ac07b07b64c4244cc8ff11314c4e03d93118cba06240e791c123994c3e93b8d20a61b183403d81ab03aa455c4ad530ba5d20752984c1b50466027c0f4530787660eec0f5530587ba49de33b87d124ed4c0e3e08985134b269c33b89a5101d490e33d924291af260c46b53018cae1f4497fc1f708663d7e7af85cb1f3317248a9414181ba3e6203cc07902813dce3ea867f0f5a3dca97ec6070fa210cc7af52fb836a08cc340845925d94bd634092f4a5f31f5400152f78e2a01e424884da8b8318542e040038d02)))) (q (q (ReplayFast.packedGroup 6 0x8ba910d3c70d3a178c2f29220a957164c65c53c78c7618e422393c72953111c40d54a7888608baa52c90d09a9528e30b859b0d4152860c49006a93f25543e0549d8b321a7aa4dc0dd0cc2084aa4cc1210459525e2489096a92b111440f53778cb212449bb4bd9896e2f62a49c2f906a252463ef8820a1cb3f54890830921c9523e3a787f2a79b179434e44f18c0e13c28dbc1ab236e4c4a5ecc077279913c6300860f17b1138e27884e30bf11c1638287030bf151eea3d8684a91b1244978548b929e0c82355c6ab0d095226307895524521f042ec81d2a83b1244a0e54878c2e1a72a42d1b1119d520e0fb86630425503e303940e925b195c496545b8cae516c4bb52d181460fbc968548187560b7a20cc4191a7551fe0fb8212883310645cf547d89223f32a37c7c708664d1c469880e883334a4a37841918314a6e3d181ab03ea4a6aa39d22924a14f468e481d08833180c0c4823d048a19745908c8b03ea06ac4608d4310521064691947327a2227444f870d2452083c0e880dd00ee34c48ac8d2aa8e70914590823d19162304a398d42a8df51bc5cf547b934a2522a3cc3e100ea073a497c70d125d51de3d486cea8eb06248b8546f9832062432e8d291a7e45144a5870d082e51baa39c8251a8951c63c587bea8df4734691546d8f8e252c4b4946b8f161fc2a34c9691139519e00b80a6a8cb1edc7e8546383ee49e29bec93d111d23060d581f522de49f4460812726f951861c0897a81a3037406884950027242c009470f83121974387545fa2d62222a2ec1890cba2224a2dc94b0e1a24b2387c70f1111516631b8698a5ab0f8496a533180ca4cc2a2bc48d0c9951563c59260a8a7251c00954518b6a513e2478544a89b1cfc3b4544b8ca21a12a24cf6d2289511e222877b103d51162fb8230a8870bdca20c291005550fe3d187bea87b0e0438dc28905c11c6638c871b0d9d50ee14582dea8731dec1b15437928650d64848494a8670bac0ea543186ae0f529eec10327ba156aa17c103027550b6081821aa85725a432d87f0a7a307f49e85429855a4442a13c90b1161509688b85b32019506637784ae9033206440d876d085650642ae411d8056080c08e8228a84707d410e5421898617e2a0fc9970fd94dde2da93770a59507632c916726ee16d2933c5b524ce1eea425c9691095506e3e6893ca8332494452821ea82f24e44d55415891e152aa09c88f232e24749efd3df043512ae37984aa91d30ff447489a2a45f0e5c9175411925a503e8b58686a81b473c343540b817603caa04c7e11041501e0dc81eea80b12f42b254038eae1f64404520781460fbc90354018c5614a299ac955262e4cd29ffc50512794ff62fb81eaa7f719242a453f98206087a9fbc4b70aad4dd632885fd0afa12449ba5379a6f216e29fac4b10dde15229f9c23127e3046c08f802aa7df1edc83f51e18d6647829f6c72f12794fae04e81e6a7d31d2c2a553e78bc217d40f653e58dee47c29f1c5f703dd4f860da81eea7bf175c2ac53dd8c5a086a9edc7390ec94f6603282e0a7af123c3c191d4a5f3208c97c53d58be615b2446c1ab020622340e953d38206262294ad2950b714f462199312a79f253c3f653cd8356040c0e893cba45246429e4c84f13454f1e2fb822aa78b12dc0819191262e13629e1d31709a922de26d84d90b6622da9e0c1c10f5a11641e853938c1a1e0c2e2848f09b64e4c26a53bf8c8e152a9dec0cf0a954eee3d6845910414ee648c8894a76f24ac49a8f2b11322034317820ea2d31f548b453b588b64ece3f0881aa763248c45053af8bb21efa9d6c3e7267d4eae02480430a8d4ea62a1804f09614e9e3168524a74b012c07947a98f520e6c2d653a38c5e203a9d0d14301ed3dce4118f72a37318448dc539f872e4a3a9cec9a912d24d1a9cdc7c70f4620329ccc20504614e5e02280a6a72b0ea41e646c18dce4524360879ca6cb06f49b25191913e24848c853938bae1edc0ea5391803e029a9c7c7d126431e8c40747418f064c822b0c7410ac2143a9c6c4bd0acd4e2e2489380a4971e8c9255389809212b28cfc1c3233d4df69be892aa70f04642b4516f8cc606248b7927ca70b06ac0fa821aa7071f1c3f653818ca21e2c8a29175a2ea16d29bfc6570d0e07d44a4937da32e086a9bdcf2f0d0d4de68b9894b0d0d4dde48c8930a6eb4bc48b9937392961a12445c6590922222c978493f927e26ba9b8c7a326df1f1c407536d8c9215b29b5c99d0fe14da603981d0a6cf1e642e25365873206029b1c6f3095d4d8606780ff02d94d7e93385b4a6bb142c2b2525d8c061e2c32d85b911a245cc2ec925ca6b718b42ac53598d0a45d42dc5357837606029aac42b04614d4e4238942a6a30ddc1c9533990464ce29a7c7ad10354d36411927aa6971ba425753498c26479a974d22912aa183c9749250a68f198c7b7534587ea10a2460c60f031249f446081d0a68705340499154a6830a241b1533f85120f5299ad3350f754cf641b887aa6771d1417c53398f5a4cde3ea881aa66b175426952fd8faa20622abc5050aad4bde1d582c507a54a4632b9290a5870a24955c397079949368ea91e7034612ba91dc5230c561fca91cc053095d47468e880e2a457045490952118a061d2c2a451ef885647a614483cca3a320fc42f51bd808a01242df40678386) (q (ReplayFast.packedGroup 6 0x552e33d868102c60932aa4c0fd1e06544405a82fb2a1e22bc4308039084217b42f7867b0be21a042ef83291c02551407185111cda092c1268091013e0594767851d28323b2a0f8c3bb074e3b5c76183f703e1551633d86812a5b04941268e6caa23544418f83291d61544676983131d753c0e17d80fd2a1e109c210867b0d020dc41418729024a3aae1268e7c8e5322a446782fb06e90a0e18f828286e30d9c17d80fd2a1e22bc43088a7237600e413184270842033c33f867b0d020b9c05a83312a220bbc3948371024a28ae12686b590623a0a1b8c67d0cfe19ec071851110621d8435a877d1e3503f617d8a2b0842109c1b89545065e0c7407e470b9d6254e476440fd81fa0a0e33f867b2a5903f607e88a7237619fc33d82831e2220c47064283850609a633f867b1062392a07ec25301fa099c134803d0dae1b847814283850619f433f9543124e1ca43988f150e163aaaaa1c0b705dd38b61b382fb0bda17bc2f885df2a910dc651582fb0bda17bc2f885df0066099c45391bb06e2550c70e83131c3638b4aa4ce232a2a249c1a08e0e9c5b550c1b88e1d065238b41898e1b084228ac17d803304ce229c8dd80730cf617c434085df0a7e387c1d3839f03da092c70a554386e2109c21083270cfe19ec4188ed886e328ac17d803304ce22a446788a723ca109c21095432a8a0cbc1b8954706ea19f433d8681024a04b41268e3701760d641a981231cfe399402c9522aa8f19fc33d88311df90dc601982671152233c45391bb23ca19fc33d954706e2117c4188ec11e323bd429f839f1dc1551e33e867b0d020494096824d1c6e02ec091805900d209fc73255458cfe19ec4188e34aa870bec33d8681063a0dd4092824d1c29550602e8284aa7f19fc33d88329e2319f434080bb1e211c2e385877c9e071b74781553d8cfa19ec2ce4f11828a2c42781cf031e2154eea9d8341067638eaa9dce431d4b0cf47525539aa723b541aa83591d3e0a0c71f55398e6a249c1778e3f00160d4ca9bd5231d3d54d602f9522aa6746fc13f86ff00be3b541a88e3eaa633354638952f8862338a781ce0b1cba3c5c78185bb2a0554b64188ec0aa57017c1425529914e479413f4a2b9456549e21084270cfe19ec4188e9aaa4b0fa40f755238dfe0a123acc7590d9d544e33d8681049a398a715c67b0d02092c731471b87ce1c6a515c3191455389e2bd8d029457548c195951304e209e413b825b0c8218f433d85f10d0218cc2ef8421065a0e941dc83b704960934716818123ce027c043814d02ca12c40668e2b0a92389c015851b1455548ea89867b0be21a042ef8421075e54861db951f83da092aa8ec6070d15512e2fe944aaa374b4c3444c07a602301aa8cc67b0d020932a8bc717117b251c45e4b1180c2048a587c67d0cf62c4c5888573161d54562f685ef0be2177c70e8e2f0686388aa89c32b1c29544639a82fb0cfa19ec2f886810bbe521405a8125025204cc177824d1c6e37e446180612342048c00b950f1cc60ebc1db827103d60292a87c03904cd3ba690782ee9d2b3a547748ec7055e3a32768c6190d393a5674a8ed105663a2274ac2ab05723a52a86c2af056a3d728d1d1a30ea9530e37d9140a90b02d4a4251418dae530c01c9140a90b1cd41ba948505dd542e05a82eea963110ca5855098c3209049164a93896e15dc2ac4a9195262a4401555078c32090c0f554b1847252c2a82c12124251216021814509093726a828db50aee3722a82c5730afa36da39cc7390ec1540e27786e9009212c2a17c575285d4a362dc916d25194dde2ff9376aa0318142bb8684a9ff05f4061802aa9ab1814a6a54fd8c0a1a2aa7dc6571e961a1a41dc77f1075539e02486e909de12ba18dc31b009a03ea7a8c15702ca15127a3c66d0cde47c27a2cf47055e0a8c15d8f449e8f3d1c15a829d1ea13d1ea738f46a5c74b8c6694015802a00840d24c139636304c06e8d1ca9f3082c32654f795622a342be8a94a6b317f49ac54f590f2254aa79c235045553c606e8142a9df162c34c53a5848646aa9b9d37301c2036c594537395d2037c6105193a2864e92870c66d0f2e464c8ea50d18e1a4dca862d0c521c20c0486850e3a1a63eb418690e2a9db0fdc82a54eba33a1d142d7864c8d571aac3e054e9860a4002a73c2a9216953968a194cd01e5496600d801d24b1538e33080e10429538633286110d39085e69080db165508361068623042d537e3038686a9bb156c30f8684a9b7194c34254d9888e4caaa6bc04f090b02ec07a41fb80a217120fcc05100aa16fa0cac0312626088431481f503f607e402d8939032a121499e54d58caa1a12312c8a11246227c33c8103096e24e43128558a9a7183c0e954d1845e19242fa856ca99f16942d180118c260042a66c04b009e16fa995d4bb26550a2e145835aa6574cac8bdd4bb045e08b40df917aa997496440f54c9821e531e089802aa4b7206c92d881ca98b182434354c38e2e251c45854ad847252b2a29d4530e2d5306102822ca97f17942fa84fca97b0c2c860532da65a0ff2a5dc201037608aa9bcc65126f1509ea138494a6af08049ab54b98ebe152a068c0d701a152de4a58888a96b14142ad54b38c8e2072263c4c70b6952c608a822ca93b199ca4e54af8b261a7a5e2c6010c162f12910c827244152b622193c7822a) (ReplayFast.packedGroup 6 0xbec18c86a710c23a2470e832f063a3b4c75886dd13160cb41a98355079238fc76a8a911d85262e3538e1d063a3ac41978ed306323a2400582fb13163b5c1a98355077638fc76a8e57124f38444934861aa461a9c18c800b05f621841558cd913160d4c1a3835507863acc7778e211c823bb41dd832f124e39647758e11918646844ac4cd980160aac18c8421084e0bec19686e106a60d1c1aa83c907863acc76d8e411dda2a463bf89271186468446b826f000a0e4a430d5230632549a353c3190d02108400582fb0cf62a44708898b06a60d1c1aa83c907863a5470f86a71d1a3a6471c8e871d2e0adc1dd80b7124e37ec72888c7006e2184754851129ce398c748824d0a3a3362353c00b05f600e41558edb1dde39047768eb30776249c3538e589c3f0bec7448ec31dae544471f8ed500720eec4938e570d4f230c0bd91a111ae09bc35383929c230c64340842100160bec33d8e1107620e7c1e183e90496387c7448e571d8600e47864e1f80160bec73180390dc20a5c1378ea11ca6229c3bf817b2985384617d867d0cf63a546fe8353068e0d541e48e111d4e387c71c8e971d163a3474380b70efe0adc4938dfb1186231c46b886110d646bc1c9810b000a15547548e930a2213cc2ce4e1f80721b84155826f1d66390477688a72376249a708ce891d6238fc76a80390dc2249c907826e9bfb37f47638e8905323a7a6fecdfd1d0a0aac7514dfd853e0a5c7464a91819e0c64210842700161d2c19883470659262e4c583b31d323b5c14b8eac931717bc2f883d3075237f476b432d8cfe19ec4178e448633108417d86410c7a17bc2f886330bbe096c13b8319065a0e941d783b9076e0cac1e981f10302479c1aa8291019a00ac244854b13163b4c72b8ed71c3a2a44766498b8c66177c8f38e111c623afc78b8f070db6262a708c6330c7a152c32080cd0be206047088e551d76386c75b8a918b6614845484e119cba396c70f8e111c5e3b747074e5d9dbe3c5472e8e491dbb1dfc0bd892723ee0e4a72dc0b50e620bbc46188c711ae218472d803b0a423aa272dcedd1cb654b63bf817b0725548e21384212a8d3c363bf817b0dc23c32a61d1ff07254bfe39882eea283552c73a4f0da6a209ba785d31725bd3c161bb826e9e07399414f8e709bfb3bbc14f8eac854337f414b82a11bf537f66fe82ad1d093c0639587549cf319ec340824a9c8b3abc76c82971d35382e1bb896e9a03016c0404cd982ca3a4a63bc1c500f92c460628b10980f19f433f867b0d02340463b8cd9180e341a588c67d0d020d2416f814d162137fe14482de99d70fcc1254b0faa3239d2394c24b1d051c2e328899486eb0d1c1e940fd8cfe1a04a98867f0d0203f46398371886633c207ec67f0d020dc2005c5ef0be203f400583a5075e07c41e84371885a10bc6404283829a07b20f8c5ef0be20d4c1e941278ac646fa07ec00b084e106c21080fd019e190431e825b04ee09c418c83a5075e0edc06681270be219040c0867f0d020a0c0f88be917fe304460781fd085a1f4432a8f5e850717bc33d85f114660a0a0f8c5f10c8206042f7868103e22854141c02b05220f4a0f8c5f10c8206042f781f108560f420f8c1f50cae049c96d8f7708ca3a9c0f88f5f26021f1c67041f18cfe17c42ef8b19172e28f493281ec824f19fc33d868119de31cc6788ceb19aa300433187cd25fd002e0059526810b0714125400b884203f406782fb04c600e4a8788af10ae002c1ba8085024e0cc43a58f031c1638fa093c08506ea002c17d80fd2a1e22bc42b88610072108433e867b0d020ca40f880b506fe093471b805b024e020407184c50a22167c1bd8b0f1cf107c617d867d0cf63aec71e80b300b6049c07180810a22147c262859d1d7102161ba800b05f603f4a8788a7237647940428329067a07c474e83451bfe3af20f8c2fb016a0d1417787310e6a3c52042c37500160bec07e8263084e10840678331010a0dc4141408580e6543c457885710c2229c8ff91bb23ca00e433e867b0be21a042ef8eb10e1655140f880b52a5a39b4125824d038a07b41f98155010a3b3c2be85711a010dd600582fb01fa543c4578857114e479401c842106260dd43948ed51bfe3a7c70583491c7d382e33d868100b6049c03e81c5049639b26ffc05d2a451ca61a595331d3d0dd600582fb01fa543c099872880170bec07e950f1152233c210867d0d02002c7058dff01620dd40928b111d4d382e394867b0d0204941268df89bff03f406782631c161d2c21082fb2a9237fc198800b05e63912753c67b0d023a9a754c67b0d02038c753c1250252093471b4e45aa1e22bc43080390cfa19ec3408e4501c60494094824d162238da722c25f2a1e22a446786330bbe144428f85211d4e3bfc24494e700923c2c75484c5095a12bc37991e725260dd403081291c893aa6a6191411e1a1bf41a58ea89d4f1484288953d098a13cc2758f012986450478286fd06963a9a005c0fd084200e417d950f115e218470595491bfe229c8f2867d0bda17bc33d85f10bbe3804758800b2a5a144428f85211d9e3b2c275859f02ca39b2a96c67b0d0254b4071400b801602cc71f8351069254dc76a4dff862637fcaa58e68aa930beca8788a723761cc4a854e0b88423c0caa48ed31c16552c73e554f86760f4aaa6c3f70721))) (q (ReplayFast.packedGroup 6 0xedc58882df1d6a0d5ca428efa863b0eac0f8426999b2334c1a982de84cf021401c800b02c6099c22e867f0cf61074134882f096509a633d868108ba09340a9826884cf002c0b1845d142a3a0a127c45d1cf100e6042803906ea38da0b1c67f0d020c7201cc3af00721174005867f0d020f9c1f48163049e099c18ec31d191e10b4693431d886210bc641426788ba002c01c83af07ce0fa40b1824f01fa0da418e8349067a3ac470e83031d11093e320863f072e0c741a4841482c717b42f7867b0be21a042ef8e751c463a3c708824f1c0a054c0b18a2b1d91058e156829b1d4a3b2201cc3af010a117401c8163068238e20b1c45d010a00e4215800b04ce383c71b81631bee0a845488cd3053654ea548c67b0d020fcc1c1824e85430c0c19a8e3c84cf11740428341007337ec01c8e151c1e383470e40399bf6385c01c82a11cda38fc7088e0104ce0a6c1a98e9e84cf099c45391e523760d34a9c8eb08543002c33d8681054238dc5488ceb19a5386e3bf839495230a5c1e18e3a854310ac70d8a911c220d4c1504e1b80160f9c6694e179cc638e47068e889c2319ec34081e3029a093a706c00b0cf61a041e183e707d2334c127814d054137ee6fd8e0d1c723a2417f834d1d0d383618483031c7e0d347584dfb9c1e387470b82fd069a386a64bc2af14570c246694085810a1a9e708837588ba28aa0b1c67b0d02078c0b1824e810b384400585ef0be2021471686a7192e3b6471a8dfb19a6383418483751d3537ee35380850bde17c414483d3074e37ea706ced91c6a0bfc7604dfb874a0ea41e48e351cbe3c7474d8eaf006e1b842a0805f2a51325e708845d2a96384422e951908ba38440428e2d147a1a9c33d85f10d02177c092824b038a07b41dd8e351e3a3a6c70686e10072147e28f8540947b54640b18e4507560cb2353c08508ba28f4353833b1dea3a6c14c8eae8d4f19ec2f886810bbe0edc3534a3d810a117451e82950cf61a04126824b182a37f466c87070792236404f91df077d305600585f10bbe0edc4fb81ec947b325c76c4375874a0dd2519c1fd2625289e33d8681144d25ee33d8681049a092c04e897a944f30541264a158cfe19ec20e882e93ef1bac6fd48d98cf61a0446c463d8c8218f42f7867f0cf617c434085df1cf207b40cb83b7074e067466c8831083a0f4c1a3828905220974066802b147a28cc50a8a27260227da722c67b0be21a042ef951e9bf70b5c023827a91b3076c12546b58cf617c434085df0496552c90e832c8d4f092caa581ec865b17bc2f8954e810b11740428e251c42117c70e954b1c890216042832d1dfa12ce76c845f1de90cb6042845d0c7a17bc33d85f10d0218cc25988d91bf610743ff824d0496170418e83d105120e941d380fd19b23a540b295030a921a9c19686b5086210bc64a4dfb88ba37ea46cc5ef0be22362259c08508ba19fc33d84b3105d305604e824a89673b24a8c800b0ffe3be418684b31c89147e02d8e57115d12ce77c867b0d02092c31e863302ca027477b854910e6147c60a408588ba546409281631c5a395477a803908ba002c70682b100b6021403e88531152543c2a0830f06061b443708f191d8212cc78e40858cf61a040424e5790ae01f272ace9b08ba19ec2f886810bbe5482729c6bf0ec939460b1845d1c8b19ec2f886810bbe547c2f785f11c630e9c1e84e2f8efe4d42716c45d2a7d387e17f94849c330aac6694e1188ba19fc33d88331d05380e70185ef0be20c741998e690606398c1d283af07a1380e22e8e831bf61ffc73e8307066a39a26fdc67f0cf620c26e6cec91dc60adc7024db381d200aa66cccd91b663a241588e009b670adc1558dfa99b33b1c74682ad1c05325e77a82b91e252c2677182ab1d1d2a4654883c31ce92a4673282971cc528ae1f48e7890c30534a8c4563849a055c0f643239e0639b218cc2f32881002e00585ef0cfe17c431985df0842106c213831908560c8c2b18861192e0f441d483a723ce07ac5848a91187a369c5158bbe992f19fc31985df07620ecc1f491e716122a4461e8d571b66369ca318bbe96131a045f78ca714562df2548c433183a353c5d28a2b8312393a4c5cca70922328a430c42b0c7a17bc33f867b0be21a0431985df049609341f483d1074a0ea41d38e9523ce07b4a81816502ae3d4435386b51a9632942198d968d6b1ad443082ab1d9e147470e48619c42147477346b59c2e147474946a78bda17bc2f885df1d223b2c1558ee48ac710ac33e863d0bde19ec2f886810c66177c2b1824b07d20f441d283a9074e3a548f381ed2a060cb41268165013e3d44218842f1936325c64c8c93192a15dc2488efe865b177c2f8867b0d02092c0f6863323ce18f433f832d02ca055c7a886b508be38847778e591dca1a9c77346b58c66177c8f3867f1dae395c7668ecf1c3a1a9e2d9851d1b99158e33f867b0d690cb633f867b0d020934736836f161210b459843238cfe19ec340837f14550c762f785f107ae0e7c1ea43198842002ca91831906260c8c193832906fe0d0419d8563065a544c36e831d1d3a3afc14c83b31d650cb633d8681049a0cb473145638cf61a04755432d8dc219ec340824d1cd20c7617d8731063a00e405a8ee904dd0c761b38e2d2a2a386470788c30dfe017c2b191a686331084a9184270016) (q (ReplayFast.packedGroup 6 0x38e61f993ea9c6f113ca604e35845a08bc31d93cc9c5b1e8c21888d49c5716449c64e258faa206c92d85e321c1388e30b858f0d3538863a78c8a9c3b08bc11685e50c761a6a70cc1c108aa08ba70bc65f0f1612447b7894f0b6915ae08c877b0ad538568f383470f06123c3e1918909a538462c9869b0bc217942b3864904511df632c948c8d8b1b1412e825f0d961df41ae4c13a6e6304a707c0c52925383630792d49c0b18149c5488b8bfe222a701c2b32a1938063289358917f17f49c046f383ea22fa191c6f30645021616380849bfb199ca774dfb836a53ca18dc0bf06352f163078bc49bf3070497a4975807625d221cc1b508710d1e30883469bef18649d24dcd847a4882675c613249133663e8842f2641330e1c6840105ce0e941984c158cc6495a603c3ed0372541a473c7c708623d7a31ec3fd11ce23943a189a90c792c467bc821e961f090ca704439846a10e2584d1970cf21f344ad81fd0ba224f22b0c64d018e1582548c7ad1e4928f63d192a09457081434087db0cde1932513c233036a07bc7ad9264942b1414549497b905253824b9c5e307a5259e36186bb0e3d2366308866523a92186246848b0b2604642b347f78912123433385990a851fbe244848b0d861aec30b859b09ee13e4050871e8e53111424046b5891218540d085be86a71e2c1a946a7859e09ea1fccf4507f225cc85c82ad1ead1906244848b0c3613f231ec1fd0c6710cc40785f18bb208722f7c5ed21f60c2c87845ed85fa0c1488645df8cfe16ac24585bb8f5a4b3a2b1c7db0c99147e21993f88967186c27c43fb9f723f141808fb087f33d147b090cd053643a21d5c65125a6512a1bac2d104cd0d660e083d486ab0f7ca6943538cb64f3c2dc43478cca16fa196c0db01ba3212191c5bb09610c761fd862f07f10a863018f7085071fbc31087f684d318648eb424f8d123db410f41f18c4218bc918416385120f4a005c6a7001617bc2f8922e824f09544b340fd82b20e2a042c159266100e612f82f90d9200aa005c03908ba021407e8269038a058c1db83bb0342002c7718e8f049e049c18e81251cea055c0a38e0506a6390a005c03908ba02141348163074e0edc196800b19b223647388e63055639b2005c68108ba02142f885ef007209a40b183a707a60a241aa834703e20cb40d083bb076e0714005867b19a60a0c1268157024a057c1918e391d2e0a847494323863a0c8c7008e3f06a700cc28f432385fa38f475e8eb90543155460342838506398a134c0fd0072117431985df04d20a841d283a9074e479c73c8e750792393c7318e65007a0c742a088a723ca09fc02e805f1bf23c4471b431d8da21b8c37086dd1e0e3c5c02791f8854309a407e80850072117400585ef0cf617c4340824b0542013473a832d07a60a241a38cd304f639b473486f1060239f2150c45d0cf61a041258e750cf61a0412585ef0be20cb41e98289068e334c71582839cda0bf473441279612049a134c08508ba19ec340824b07ba39c2133c6eb02a7013413d41279d1e3b2415881531c0903f6042803908ba17bc33d85f10d0210ac1ea83d105120e9c07e8163024e0f6c1258e7082c719ec2f886810bbe158c0f5408588ba002c33d86810c66177c1ec83b10766479c042816307ce03f41b48269050610bc64d826719310a0e33f867b0d0233241338cc284d319fc33d8431085a35ec6ba8267a55e4512093c67f024e0576218842d1761049e33f868116f610bc5c3408587b2002c04283e707d2334c33f81270cfe1a040ae8c8f0a66349a0aed28924ee320a093cb9924ee2e8a042c3af0072021474781271d92093c0ae8e74849f1174587415388ba4502093c30b05fa3be49018eb4810b0ebc01c845d0cfe19ec1f480852406049c0a9882f1d363b0417e8ed882a70fa422e867b0d021ffc394412788ba0f0c1f4808507660ec41cf834106860c7472f8ee11e3a3abc7258f1b02f61dfc02f86ff072646d48d34085875e117433d8681049602147318e7d061639b2042c3351cc639f41828e6880731174042812702a60a0c01c8e3f061a392418e8e4a80730a0c0a98267024e00e4042845d0cf617c434085df05420c8c259831d06a6117c769830f1d120edc134824e86a73b1c1868eea863b19fc33d831c8647117433f867b1d920c3477c8efd063b1ffc41742a19bf6218418e8e448507054c13381270072021422e867b0be21a042ef8e0f1c42387422f8e251bf60edc1258269850609320a9c267010a117433d868104d2054c707426984ce117433d868102a6099c0938039010a117433d868104d239441264269854228f471c4267824e00e40428e371c2a380c7388e6d08be0bfc73a834d1cd1049e01c808504ce09a471b8e151cea0d0409383530645049e1a6835906a639a473f8e650e6a1bfca858127118509a622e867b0d0209a41ba815382a609321bac26904ce00e4042845d0d6a390a134c2670072021422e82691c8638fc72583750c7a3904005867b0d02092c60a8a271c3238e21bace3f1c82002c723897b0572334a134c45d0cf61a041348ec9049a05341d5426988ba19ec3408269029a0932134c45d001619ec2f886810bbe0dd412581ed076e09a21d5c00b03e20f241d28dfd05be334a1bac45d0bda17bc33d85f10d02177c711951f1c0a04cc0058dcd19a6) (ReplayFast.packedGroup 6 0x2bc42c5807722ae31629d7c5cb275d141e28386a4a837268c9a35413a3ee0bbaa00c3df25b14ff632f893d0a321fca9fcc5d9293d4f2622e93c8a4771dec2d05119922e25a491d9119050548ee32f923aa4eb4a0c10951af8436084c007927508d1385630586650c2246bc70a53eb82061414a098212a79b4f34a5a53d997aa4fdc5e3450791ee172c2834e159c2a224c93653d7a5ce11a29e6c89912494f262158796a787112484653b388ba001a9d8c7251cea42929d2c0dd134d0d568e48354a7471e8c21887c716394e3621684629df31eb42268ef89ef73dec9c0538b89224e028c5c43123154e0e6c48e4119d94a562829294a703180432c85b4a6e738ec6844ddb8ef6376a96ac7a319b2262496a9298a3171e8c74985cb231512fe3d784bea6bf17046f3535986de34429a8c7ad26971134a04533f83720fbc0f6525781fe495a99bc65f291d4cc632f8f6ea607182c32c84910b6a1edc26952d59356175c09693c2a4cf1804933527383fa10b4939821ea59f185c2c78698a317462c3df529d885a3dbc94e84628e931d2428752af8aea459a950c7ad1df144760fe842d1ede265c8cb8b090a06447410f508f88624dc2293c1030a0a197c33c81fd085a1f3410f85cd113a174449d450792aa4eba249c7cd085a07f42bf865f0fe6265c4d089a3232e238c584891b11fa087410f840307fe121c283850908ca06bc0d8836d02520bbc29388c3092620fa255c571211e12ac84e52958aea1562295d1190a5549d607f80cf00e6495e1b3816aa4930db475452318c22485a842c5b321093aa63a78ea908d148262459208a45f0f9c8f45221899224e290ecce924070f9c1448e86a3f31844a668f06a3bf037c7e951b58f463a6249fc505127d46be4aa93170f864f5c269518d892235ca8c4c7ad08ae20828bac07722af040c25b93cb001d0d3e1a7800e94b70f7c29981951e221e2c52d4f1187be183c3d184311e213a763e28e9ca2830a241f382dea26f0dec763512f86f639f22e6c6790b993a7e1bd8ec729ce39f22e6c505020615d474f821b0b9a24ec44e5127876641fa88ec0ff22b94466247878311b144263d68457103d440e41694e09aaf1f1c3e68d56a1ef1b9438e4e458a0a3912766c65f1d9939f61448e7c9d1f0da42344797906a206a0e9c79723cd06561ef81ab0c1e19e43d184310f8e203c74789ab135e261444187430f7e003c0e9878b03293a3e8cb8f2b1d1d4316144838306b513b62c884ec9b5b4c246d64f7b924624c26bdcf7b1aa210c46bd4f7b885a10cc6d64f719b4210b46b74f5f87be14ca474c8e91edd1b0e35d86c30e391c16382871c9eaf1c741704f458c024a52792c67903fa1f343f64f179e323c5c5a14f1d80aa4f9278dc433226d3c6658c8cfb00ee3d0a78bc71500f63dea78ace4513513c4e3d187d108664c0a788c7bf130a465c79593a32625100e12b825908053c3635b86b90fcd3c1e308921726c60d1a257c4eb237a12ba296ced71af9149e293861f0a593c0e79593209d7f0b9416f8707229110ee413843b1d7e1a7277fc4e926953bf614883d69df7180493f4ef98ef6502277bc74f173d3bd63a78d449ddf178c2f283d09da717942f183d31c963b4a776c8271dd711049a74ee99dce41fa37ac6b70d8e1e72192c6010c1e2f6a0a9c6f5064a054a773d001039a3cfa772c1ab28593b8e3e687c71afd3b863d6881e9dbf1f3471f941e9dbb1bb437785c49c7f19e471f4dbb8c02182c6dd4edb8ae6536a76cc25f1476510a76bc7a31d553b569e481d49c831c5432c84911c813b4e147802a9d9f2cbc7068ce09d973b2c1724ecd8f9a523a765d3d9014d3b26219938e86330d8c18c83609d8f09c438d4ec38f161d3c9c145298e9e037c2944ec1843603fc2b64ebf8bc64eca3f6c96922e6197c300878b0b6a1fb472247618afa12448ba86848e731ce4a4887609d7b01dc9c94ebb8e9e0a0a75cc50517a93ade149921a8fdb14543f64eb58e2a136a759c289070250e2758c3eb28c1026e04d827305bd3abe3db84da9d5b194ca6243cf879e1ef2755c1ab25313aa694e82829d4f4a742324ea5a0ee1a5c8934ea388623a4c2e5918c9d43260c1b68cd29d3f1414081821b2762156274ecf7510413a5e74b911e9d23465c7958e909d370db42344e9988621a943178b1c9d2f418434b91189d173a2c83f4e958c425002749c7a30862119c93a88f30c5e2692748c4311d1f4c8431793129d1b10b40d58a3322ae003a745d1330d2e44ba744d1971e56087c31793209d0f11249554e858c1e0f7c3e04e8385120dec1388e7d09e61c6a73fc823266d0bce1bd8289233e0bcc1ad4e7d87ce09c416f4e79891616ac2fc4e75988a39c638a8c0c81d719fc2d4866d0faa450a072c0e501d600aa62bc5710afa315a720c6011c81394e8f986e51ca5399619f833b1041397e08982910981397619a833307a90e761ce81809cb7431472d830b05fa440a72dd11d060a43da72ccfb90a3a44220c0c1b30301395e2ee85eb03d539562f193fc9ca306dc0384e4b84c209741e94973837225cc0f744c1898201c2320c09f12ce1902724c4ff09f21ba48f84e4791ca0ff2722c5a70cb224ea721c1b92a491ef63de85c90f8539069af87c29c7f07f4a0d4e3d837202741f781ee86a718041a94e3b88ae1eb40dc83ef267d))))) (q (q (q (ReplayFast.packedGroup 6 0x39d460687c300f60d3a201c06f03ea100c60a83df0a6649e46b84c15880601bc75c9235178a198c0fa866715be2f6c74e878b0b16305275cc66700de48d45e284030b323a72754c3a921153a763318bad17b61f343c594b50fe21c2606789a1112e520a201c06f08063a741ef81f503561a9421592790cce48d4384869b0ade162c6de8dd922ea2d3a74ec3df03ea06ac352842b24f248d491687098bca178c3f0839715220f5c1f3841b0e4a36f469d8d0b1cca0da438a905e880701bc33392350e123a74201869a9d3b48d42b7858b0cc61eb422694090eda07d45e38adf17aa040c25b855d0836247c5cf8b8f8e1a1ee606d82128e1301bc91a922d0807179454883e707661c945e38bdb17261e2ca0f406fa46a1444136859900de455c03783df0a66183c136858b0b3215bc3088667246a002ca868183242e100c6b48d5d22ea2cb2201c3b3080501be5b8826d0b16166491a806f07b21c241ee83d90cc607d4136856f0c222e3c60a87830f721edc46c9217091e060c6688893262e2f1c5ea84b709a53a2e2168ea6982b2f545d68103085a3dbca34821e971f1844568845705120f341d483a7242d1c262cc86110cce002c201c7e10b521eb4548844d072e50240e183cd04ba0d2c20a841b0c92539420186bb0d9212243b1854a8807082441e9293094a46f45c7406f8c2201bc2018783242e060c668870d11ea130e9c68bac8807198c94e8bac80df09b491a858b0f5a1134a0483970eda100c0d3918307ae1c2403784c2880709b42cc8adf04da162c2b7840306de11a44799197123a4f745ea4403872e48bc5c9401b8036117441694e117ca06ac63683df182a37aa04ac42d291d006e04a801b18a1025604a801b080639061ef888d8a6630a2201c095003622341ef8c5f0f16106c60c87670e9e100a70bc4911ef6149a705c4a1237a53345c7c1f900ad223622687ad28121db4136856f0c22183c1ef8a0b141a2e3c578877b18b214144468183242e1e6c3ca8f74971f09b42b785930b3631646228527123e44643a784ab8836306204acb71003707d400d8095095649e46e547399ef20872255c095179d100e89390aa812b02541ef83dd07b2006c3318bdb064a2e4c3c58403175a4cc470b8997178e2c2488e8eb88807113496140958036100c0fa81ab0d4a10ac93c8533012a06ac0fa8d71169e1eb4a4d9409111e1dec8cb942d1bb102560fa81ab0d4a10ac93c8533095635c45528aa90f5a1f841cb94090ef61db46ec85271b7a166c8c2863b082a0bdc1a8834b06720f5c0b98095233d149e2b893f6895706ac331891f124224943869229114a23f4007807324ad100e00d84030cc607d45ed8adf064a1e2c9469249253a244420d8bac8807006c3318bdb0f161eb494e8bad0fc211341cb94090ef62f5420184ab230a18ec20d8415173e0d2c75483691d0e0f9c5c944ab97b62f1c24884aa88071e2c2b7859b28862f1c1f38e411725006e00d840307b20f741ef8b8f0f5a07d422b82891d0e0f541e68ba9034e0e3421687cd265a256a201c01b179e14cc6b1860f2a1a060c0d581f50d4a10ac3328611242e1e6c2df84890f2a1eb41cb940907660f3412e8f7486ef3dd48c4401b84da199400d837707be100c71187391c16149a739c2890f5a115c1ea452795be2eb42938bd48e7315bc2168bad0cc61f84745440386ee0f7c00d826d0b421ce4705845707be16c433181f523f22eb4998908b0f9a265c1dd83b90752465c4718b091ff2406c835821d0806121c284817b007a064c0d8933c9c17114420d8ef68e730f7c215842d25422eb21bbc01b04da15bc33286110cc607d4a83842b085a39cc0d5860f2a1a060c90b85bf0f361e542448e0b1c460ddc3d68b2d14c635a474e85cc86ef06141bb45258a0a4ee429243778c22060c90b879b0f5a0e5c39c83b3077241fc80c90690e9e25641bb838e9c1739cc307950d04da15bca83842d0856382a739c26d0ade541c216801b0cca198c5d687e11ce6388c745c1f515be2f5406e81032312084c3b693cc9ce709b400d85a10ade541c21592a0803709b433181f50cf2164c2cd801b1d16115c1ef8e731dee106c5d687cd23f24cc44cb8eb9127947e633286110f061edc92688d90dd2421a77bc7671dee4222745c01b07be0f741ec842b085a2eb41cb83cd05122e4a00dc26d0b3615bca83842b085a006c307950d1c171eb43328611030616fc8e292170f3647e4136856f0e72542c7c990191d160ea407089591c1641a2a87d1ff12dd543696c91c119a1542e30883b3242d541e33181f50cf21a9423185d111e623d447b870d12d244644aa8213275e1fac9fe401b885610b45d6826d0b3615bc00d944388361d9c77b8e8a80371eb4a0483b10cca184490b85bf1e0e1e6c3ca848900363dd20f8c60708621e8c0d58e9103e22524a219152a9e7181ca2054c58cce5312a77c65b1df5495e0fa8213043611a40679256a9a7112461554c5905a3b42a61c449175d52d632d85a71ede527e4cb89a11c7e5146499850328a136d66da871519f9524e1ef91b6a923060ca2d548f88ae4232753c7cd1d4e1fc298fc1f5043a08440d3931ea91b162c34d54858b3609b2a30c4a311b1510e3118686a8831954343543991ee25543de5175835645d277ec7ad1df9507e38a90a4a2af06ac2b78c51188a) (ReplayFast.packedGroup 6 0xfa400d8a5b257230aa04ac6070036117404a897712a623f452e882f17ce0f7c54e90831b020f9c68d841b1d1e351a52eca5d156b006c54fc3df17c52976303801b08ba297454e8007175d2a7621694fa94bb25dc4a6922912aa25248cb894b0cae07d4303845d035651d496d917112b6086c0c180ff000e06ac00787ad0036117433c8d73279218e43e2864714ba0f9c8ab4a5d99c23b3c03d8d5f0022184c7158d6523ce35ac3c185050f7e173c49d4095803602549d98c6e812b006c04a8be71ebe36024b1c37b20b5025604a801b12c610b45b98c61289228ca4b1c01b1855025600d809503062dcc61583df085a487a04ac01b012a006c4b183e71856296e216840692c7006c615842d16e6303c5198e8d232e01ec4a48c471d5a004462941958c9645d204ac3df16e5006e22e801b012a202c4178e81032a423c4d888fd135e1d0c4d489690e1a1f1c218867903ea1bcc331821319a23ae410e9313043e24ec232878b0fe600dc059830d035e1464283c1932416038a0cad08f135e473ca7989a922e606540e2923712c61fec80385070bf60fd41cb8c5d20ea196c3c58ab50b69258e0c194ef18b9141e218908f135225a44d791cf29e6065491b83e921060f742838289037239541e9838d0f8e0ea4859878b1ade21260fe863c8a0f337468484db8cb61e2c7b74195a11e26bc8e794f309b60e5c83a8259032a2dba26dd08f135e473ca7984db1ebe2dba26dca5d032a2eaa0c7c50708c502560c780950036117491b83e90372136c4178de7210618043c583dd2166345463481f51156060c1d48e5502c5136e04a9237031e006c95c84db0cc621240c18cd11126296c46f8efb1add21264b183dd10921e2c95c8e3b08ae3374952842d1d51258e33181f507d248dc0e2845d1fee258c21586a508c606bc0d888f311ea23dc8cb870d12aa087c10993af016600dc3c58193153e2a7499e4963a5720fa491b92a520ee0ea488c8f7089b702540c7801b09b60f7471d8c0a909348dc9b944db812a0fa495c9237031e006c26d865b0f164a7461344db88ba3dc4203c45720ed0d3e4b7819182f60d3a0c7c6072882254c47e894b0e1a195404a801b08ba48dc1f481b909b6336c95c8397105e41d40c781f528b6084c0c1896f1caa21141e888c50856101c232896320a9063e3039441129645cc32a81c5031e3bec631418f92de05ec46d88490322063c01f88be99b7136c04a81b907d248dc00d845d224e516c0c18e5519b620bc6ba90830f160f748598ce30752058a66dd45b03060fa472a86550c0e51044a584db246e25a400d845d23f20f7471d84570f2e336c3e2946aa3f30fa400d845d22af20d4841512789b60254616915707ba136c89351758f5a115c3cb515789b648dc3039441129a25544a591730caa30943c58efb0f7a060c3fd861b183e1c54893ce3b17fd44663c590809e331e6c25185c48b5b1e542d644db8c0e51044a988fd129625a44a488e3232e19540fe84da956b00fc78c4095956a117400d8835012a44641ef90830a66183c22e950d08520bec5e24095956a117400d8835012941ae285858d0a9102565d6809517c92ad622e801b106a41ac1cb907524f60fd45f2866303ea09641ef81ab0c1e420ca8683b3178a0ebc0c3818512de42cc81488db23fe1e24453854106d211a447988f511ee23ec8cb870d2452473c10d821303aa53cc02d80b3156a211a88ecf5f184944666148f5f16e141ae93d8c6c9ef70f7c5d64f799292252c4b493fc978b0ecc1cf83af216641d4814878912de00f478248818ece42b477a8dd48927196c7508efa8037124c405801b0c32117441694e11da2193c5e2888107b24e8a440d08f135e1d0c4d4870d08624c7c62f44938926220400d8f790f16196c30c87fb03063bec46f899d1ede30a27bcc4931102006c91b83e9184a318c2168e3b08ae302478bc3dd20ed124e440849294b722644d1870d11ea223c47191970cc607d426dc42d0f9a3dbc584895b07fe087c23283fd0fe61e1439781af016e0e4c1809412892707d400d861908ba124c3338ed1105a296c30c92370ff6060c668870d11ea136a249c1f5003618642498a5b8c021e2c78b44938036186422e92371c861fec0c18cd1111e224c3868899262e23d44d184930d4220b426dce3b1ef1124e24992d11ef1124e2b78a5b00e6198c7bd8dcb1ae236f45a7938d1612182c24987b70a2a136a7bdc6191c7a3de66b88d0b07ba4e3252dc6631ede35c2440c88114b631b278cc17b071e48040c7488191021e2c300801b0c3207d478bc8ab1d43060c3fd498393063a8458a47fb87d21fea720d187112922064408deb14b74ae400d4881a46e006a1a7c88111b5006e22e801b10160d3c720910314b539061a7801b211e26a44b48e410cb61e2c3798f6f16c53906720801a8a3f07f428f4ef786da119275cc1f50cc6084c937821e9d3b0d9c0b84e4188ba202c8818bda982b196c5e2c78b1c59100e5b0827116bd0d3e00d84311016117441693c280df465c39d401b803648d422e806f105a52745f283df21060f9c05687251e863c6403a8f1680df01bc2018e4108062dc2037c403246a01bc5e2834f16e11f0e9018c02869f06ac3e18667246a14448ab8c5f0d361e2c2f2834e8f8748d491685e518be1e2c1a7c34f07ce2a421a7cc4507be)) (q (ReplayFast.packedGroup 6 0x33ba189c31300362e841f0920319d92e8600d920b03ea195c444894b0e1a2e848ed8683106a06ac4a49197043603fc4a692290c1e0754841807302da165c1f38839a4023622189c6830036482c5d0883503ea195c444894b0e1a476c288917324fa06ac4a49197043603fc4a6922925b6183c18983e1178a3e8405980ff024a0a241c1903f02d6017c039827f03a222d40c3883901c6463617d8428978b335467493270f061edc8ee92c4862722244a692290c1e45c40ea908300e605ac214839f05f60c4c83a94ed17892e8634181c517413c961f0920319cd3b661f08d8fa40633ba672c3e1240630025d0d20b0c0e51044a5870d1e4a006c5d0883521060f8467680a11e8607344964ba19742482c96d8f25003620d484183e108560e5c67283cd05124802672d20319c92e86303920b2882252c8b9927d0e1a006c8c68d4b1b1e263c0c18ed90bca184c5d08d82a31b006c9058607243e5102179c37f1ce639f404982f29e4b0f64303801b0cf2482c0fa9441129646349178bb517723c943f68ba50f8e001c5df522f835651d46d1518d80362eec8c6920b0036364c1ec81ab03ea45c441a86072882252c386865507ea476c7d080e11789463600d8bbb231a184c90583d9003606ac8b88183245e3b6676c8d4b264e1e0c8f3923d8c7245d2917c6072882006c90fc8351d02354c7bcc94b0e1a07d433c87cd1ef2520a905c01b1871463600d8835231a0f9c900c725214e47e638a8ceca31b006c6c44ba1976a2e8476c515da8be520a893cd5d0aee35a288ccdbd0aee3762858c73f0b5d1b2e3658762a10b1d2c1fd8307061a43c282dc78b264d3dc63ca87a89e2738fc77dc5030a913b660d58d4b2612365a5d0cd910caa221c6738b5187ce39ca55ac60128e10d062328095a5ce084a00dcba1012a202c00d845d156a48dc96883410c321fec71e8183298a480c5a84c4781ba12444d34b5188622d4476c8cd9136223f423287a31db24c244c48cd90b9604a409889a90e1a08346238e2b25a93b666af8d731856371c6b2860b03ea4e925a8cb2f16a22bcc66c865d247a47321a0cba124060254218880b08ba20bc8468ba1052a0a2481f8ed920ce0cd41a1834120aa42c47f480b70e6a54d445a91b11d520bc276cc095101611744178ba108624234144903f156a4b440dc923707ce0a5400d83671d9e3b640fe93090fa206bc0d8863d04fe0e3445a83d3236639541c983bb0efe42ca76cc4310f4635e45978d5f1ae6181c2c191450ca251ec4a4894b0c5e3a2438694d30252084a767c3e71c7202741db82de9d7310c4754c40d19b12ad655a8ba107ce0254405845d1d5138ae6308c470922314a6e3cd5f231a35921ced277175d081e103839c97430254218801b174238ac1ee83df172a48dc6e386190ff6303c0c181f51d9d371e00d8e2b07ba0f7c5ca92371a1a0254218880b08ba20bc689908d0ca226546e34e2b97420254405801b08ba3a4c0d58eb917c52e8604a84310f46006c1b38e2b17420f641ee83df172a186491b87fb1a1a303c0c1819d032e19740fa8211111e3cac7448cd9102603fc670876d08923a1c76c836097432e8422e809510163ae61f48ea9905a420a5d0c09524ee38ac04a801b174206ac3078f1125123a443c1888325b2060c6079251246234325d0cb95175e0da420d8ba09c570254218880b00361174417908d1d520f746898eb9246e343432889951c56338420d8cd29d530254218880b08ba20bc846801b21060fa41e1903f1d724a241518ea917c2181c7894eb99a2607c45ca4ea9a512530a715c3691b8f11246704a5da7ea151204aca5d085a07f404a801b1c560f741ef8ea91a362f9c9688619246e371c3fd8e431c7a37b4637860b030601cc5ad865d042222ac44788930e1a1edc8cb931711ea256c10f84650bae04c426c4ea9812a3aa430c8eb90ff53b3e6868c0f0cba084497384649d73115c1d392a49d5338ac1ef83dd07b22974216809500362e5475487ad085a07f422b828907aa069c39c4ea987b20d9c3d6845705120f341ea83a707520e942f28ff9242e422c38d82df17ba540c8424e2b94ba10b404a801b1c563aa430c92370ff637b463781830cba473497384629d5314cc5f34e2b94ba10b42038a5d003614cc5f14cdb8c3e084a564c097033a079a52ecac907be0f7400d8a5d1b02480c68d4a5d803629745d7920317292b2622e8ac907d2420c416801b257235f2564ccdb15920254901841b1c553a3e2cc826c94b7198452d4e2b8036379c5f18d17035611a447b8955245249449858e0d1bd2370ca428b569bcf345c68ac3691a85336e00d8d7c98d318dc8ae4ac9803631aa04ac01b012a37cc56483dd07be344c71d8be09593006c04a8df3276635e421681fd08ba14cc2318be111e6238c66d440787d2101a52dc0e10425025600d845d012a48dc1f48a5b105e2b245628ded210619448a283dd1292252c68d91970e1a31a40fe842d12b6087c0d781b1051240fc13f88bb18de4734109818d0166211a634c3e91b020e5c8f793c294b7117452d81f512ee25244718c69085a336e22b9175254a1f14668c38d07f931a652d8977129a255495c801b1c7633841ee9491246e35cc1f487fb1fee079c30d8d5f0e2a41f43de95030b6641e252dc01b14b60f7471d8c0e94bb4ae471d8ce094b7) (q (ReplayFast.packedGroup 6 0x503447d4c058d4a4fe447b4bff885a10c46164b6f87ba0c6c38a84c5080e1c9497249db885a35da498c66f01de1d7c835440792622e4c4988313080e10741ee8be524ee2eb2498c31b080e24c44ed81f50c4e34624edcc0d12630c6c1898407251201ec746841d1afd189e1ef81ab0c1619e43d18e910862454c4c288832626189c3e0800f2442227a203c31b0c1613141898407104639fc39294e1085624c40fa90a70e2a342c5c98189292524c641184c50e4a39c485345d592ee254c47e894d2452252c3868949232e195c0fa81ab235d101e189841d080e17541ec83dd07be2e245c889771292465c4ed45d5880e0c6c2ea893117bd17563058a9d19be195c4438bac880f485c18d84c50e4a101c1898b6f1cea17543378c0517fe10b4620c457210d30165b885bd110e01ec3288e8d1ae1101e189841d06260c6c262861d18821e642d885e10fd21c9473a93b116de101c2ea858d0ad517562ea8b5f180a2ffc756842d1eda28ca2eacb71110e01ec3298e8d1841101e20385110ba931061ee83df16bd2dbe5b78c27181601ec74645d58c163104a7e894d12aa4c5c3e085d50f42134c26c803522c531062bb8c58880f13142ce909918ae3724627431b8636101c30c8e3d080e0c4c18d950904d219a48c286190d36164c20e8679188a07d460183dd19ae33ec67a8cf30b821f4466c85051e2a33da601cdc524ee35725e5c8f508d12f0620f8872840f065c10340c7818e05aa5d3d14518bd2e5e93691e6880f0c4c20e8406917f098412e83d68e1723d438692c0880f0c6c3f684068aaf069c984440786360c4c2e084070aae0f641ee870b0706300c66b8cf9260233ea385c8bf0e1633e44b9c2891d9d1c2e385930119f63de4a2d48bf99ae027471c8289290225ca2abc3130636101c2e08557117e49dc6e048bf8c0e2a74385cc490e1631022abc5570b82356c6ac8c1f0ca207d43e1cf7708c5155e21684311ac1101e2ab84071c761f5439287ad08ae421c40d87b70ffa422a203c4070aaf10b46ae431b86360c4c3e1841d0cd246145d38b9703fa3dcc5e587a324ee1f4466c930913120f6445f863d135226b40d385d701fe0e0c144838d11ca248c1e983ff0bc60b9c916869b06be2f042b785930eda155c5e147c387be06ac18d83130cd2461472f8efd23b21f0c0fa86a4a43f1e6491847c398924a243e151d988a239fa77ec3130cd2461421584311b8a39fe8eb85e31cfd397e1ef860f03560c6c1898669230a2e5c72f8efd03ea14cc8db8d61030606247888d5922071e0c9184efd983e4c246244e5f86263dcc18d4b97885a10c47b98d608637485c18d49d986d2344218dc31b17be0f7c498c5331aed0c6e90b831a8987070c77e431ba20624c4189921f1292252c4a991971e561c3447e84c31cbe05742ec89d907b20f7418d81fd19b2087c5ba8b9701fe476218dcf2b17622e24744881301420e0c14480ff0eda05ac0b982df06be165c18d49d982ba118a261d21f1292465c3ea84c307b20f744ec89db92b6069c4ed51d981420e0c32b91d893b739cc5c949d993b627645c48457231202841c1871985121dd41e682e307361c6290fc60712ee45143438b6d0ca61e648ee8b688987254c47e84c29cbf3cac8cb895b176210c4990862f043912f625e856a8117022c0e18e5ea20724c48819217883a0c4a905c79106ed440e1ef853303e20f7c0d586070626482c4a6922925b2060c29d9103185a51d46ba520b9d5a25dc8a28c21184a461e3cc91dca2070f7c0d583130faa29946148a6328ea46246b887750ef21e64675947692632f1c189841d07be14cc6ae483990720f7c5b348bf87ba0f7c5c6483996ce14cc60f431380360c4c6d744d78c72206a189c4d70626542400d8da909ae0c4ca848835241607d449886010f16196c00d9145117e252c247870d22e625a48ed927f030638e4141874b0a8e165c41c4f79830638e2702c7cd285524c600d83131b46135c4989509106a185400d8e3d107124c60d080108ddf3a542e244d78036364c37783130c32197c00d81b91c7a3de4262860b1c0a1e2c2488ced270616d438a83d9126207bc8c3807309ad3de63778313003618646c4809f1c853816881801b1b45135e30592670baa135a189c3131c091bbe00d8da90036364c18991031c0a20d4303801b0cf230e40fa94411d023de437787ed813e186c72146ef8c0e51044a586550dde49ec6d1878b0ec21fb43e38d8c9c0b006c5dd46ef9a9e38146a446ed8dde1bb48ea510380360c4c91b8bba9d2b060c4964e7d8096069270ac387014239f2189c01b062636ba492c925114a086a189c01b241607d41898e15245a184474a4e15a41607d400d8e151d2b49e46d14e158036364c90581f5062609b4881856f1d2a34a470a8e418836354a70ac6110cca09b42cd8d890b7a33b42c98d9d096e07d46c9856f1d2a34a45418a7f0c1e06ac70a83d91c824d1c4cb91970436087407f842b05e5390630887830f6e485c46c8183091e263c72084d29c2b07d46c9826d0ade3a5469486110cca166c6c485bd19da0e1c2c98d9d096e198c3078e150e2209c490f81831e0e479c8de83b305c9487e4c791c125b10c4e189801b1b513a56070874f178a296c9dc8e94978b198c5e24efb9df624ea5e2c74f14b64a0c3f9431380360c4c6d74ba187ce) (ReplayFast.packedGroup 6 0x1eb4a4a416d8a0a056e08193de822722848cb892312925372043c6ef0afa54240ad8da90dde044c04e807307d206e418985c10fda182c262857d0cde54240ad84070cae1a1c4a6931719e61eb4725816d010e15bc2c6860b19da367438a92de810f024452e848d0c921434043926503c24d920b6c6570d0e252c38681f523b5044e37783e903720c4c3f6857d02b6390c4c281e70bc2392c0cb819d18ae044c0b684c90fda1bbc2be950902b629ec0dc89851c9653240b58e5d159200ac28680cd0c9633cc67cc4571cca0f520b6d50914f633e2089d50914f60fa40f3819d032e06e44c28e4b0b821314337811302da297428694c68227542453d83e903ce06740cb81b9130a392c72185e10225315e20386ef07d2079c0c187ed0c16315a089c0e70056044c5644cf981ce052c0158ac985223942264c28907061322445c3f31591021e72187fb0122021c0cb802b0a1a039c52e457d82b6364c67c8d590dde056c189857d0cd2186434d8e3d0ade164c6d18ced1b3a1fec38a84b70306222a67cc15b062615f43348cf89ab30c4c2e086ee99f346146c44cd78bea392402984f898af195ca08457d82b615f46d449858bc64f8a2bec4070cae1fb43058687129a4c5c18986ef0b82056c4c28073013a364c2be860b1b4633b42488eb4930b1bbc1f486570c161a1c4a5870d1d2a079a3f6ce570fda1bba0d9c1b3032e07a242ec4491c0d1bbe6da8313083a056c18986ef10ba527438cc8230ba91c3e0c485b88ddf1bbc0d5815b0626107466b815b080e36b4377c70f0dde131418987d5080e183c0d581f502b61eb462b83e719f2368432e818922ca0844215889310420e0c144877924524da48c7470f862610740ad831310ba101c3778c571b5207d40d588891292465c10d80ff0f5a1f5496d842b10420f9c2d4867f0cde29fc54182f329d64312377c85d0626056c20386ef0e1e165c3ea8985014235646e0888914f629e438c4dc1831219740d581f51292252c8cb870d04364d841074d5994ee29d438c470f83ea361c3878d848ddf101c42e815b0626461c6c3888912961c343cc8a7114e61f5433791890ef21dd43d486cf09461bba42ec15b17763564189841d02b606ac6e0885c9caf056c6c44dc19ee60c4a38cc0a107ce0e0c22b8719231136d60ad8bba9ab3056c6ac8bba9b5b36c49808d529ab3101c0ad8da90626056c444894b0e1a07d432b8427042634a40708d9299f322244a5870d0cae07d49538da299e71314419920099af36b46a84c579b52195c620c88719d926160d5840702b626146768da91b460f84a3a49858356101c0ad831319da36a46c483e122e2060c29d4973a3ce171430991c490bb36c49848d5290b712942e2470b870637fa31ec5771b3917566d88ed71aa5101e0ad8c38863700cc36e854084a72c740aec70b08c5056e0ad815d070625ca0aec85b02b60c6c262831304a6175420383df02ba0f645f2866903ea1cb43d18cd90fa24c244c489a9135a26c431e81a701fe239449188fd071a0ffc23282e706ce0a241af83d30eda178c916869b179e15bc2c993d8880f0c4c2ea825310b6056c18d885d080e2f9493b8bad07ce4b5a203c1f50c16101c8db81830312487c6f5485d886210b49018d7e8bab17541ef8bdf02b6216c12985d524063dec1ef930117c90576901815c8bab094c42d85d510ba2f7c0fa92a890bb10c46f845d592ee254c47e8463086217545f2472f90ba43dc8a4880884a70c4c7b9825302b62f7c1ef8533240635da129c85b12ee25248cb81f502b60c6c189825307b20f7c3978c4104391cbe216872da4062eb2129c60b098a25dc4a988fd08c62a744bb894d245225544a5865703ea1f543d6842b104219e41f382530e2210745d681ab001e0e0c144807305c5094e73782950f8241f43d287a10e021c7487b86d10dd209d483f90792032120c12980410a82229c359872f0e5a24ea42dc15b10b6261463286191c7926160ad885b0626170462f914512923cac71d8c6d19b210746144883a57230a2191c0530645101e0d5860b0cf21e8c2188e910c4e261444186290c5e101c3e04c41834e39ca5b7c30f20c1216e189885b146b0f7c5b8485b883a22345b844d38dee12c2264c2e325ee0b7a203c00f26421324a0b415ba42e0c6c66b8b6f080e0c4c269885b146a31040dc815a9883131466f8d191a22170466c93090cd2542430c869b1a1626a44d585d71b6a15bc8b993172605056e1ec84c50e4a429c41986690c321a6c0f7816702b6417c7cd87ff21420c3451bc42710e528d61348d1090b734441348cdf24ee34623ddc42d2a5d134e18d8b6f19ae1eec33f8cf9080e0c4c2e084d318811eee66f93011a31134e33785110cae25dc4a5870d07b217044a988fd22e625248cb81f50c1604943ea8d0b18ae087410f81b1035e134c3db8a37146a16d42dc803f0306084c2328e57016620dc42d80e305f60bfc22b918929d6411a269c977129a255430581f51292465c10e85d90f76087c07f85d712a623f498b894b0e1a195ca2d8cf30b6615bc2694cfb83064732620c6570d0613143928cfb214e20cc32b8cfb098a1c9462b8c4099f7182c26287b71b6a1d846854cf999ae0c6c5b7860b153a337a67bc5bf26c6479a679c21308ca033c74e4cd796de303262bc42d19bd30166028462989f)))) (q (q (ReplayFast.packedGroup 6 0xf0483741679fea0f047f7414f8596053c1e383af02ce3fb47f783c3242a40021e1c3c31ff21b7438383c506660cfc7f89003060a14fc464896d1c9a393c27184df1ffa3fec28d8f0082cf0b2c0a783c7075e059c2768707235916162aa858489db1b4427683c306661b8a271c4e30e4913b636886d90efe0cf4383817b06760ccc27687031cd2399c1e284df209216cc97b88db11ba47fc484884d114e456c3c7874f12b11cd60b080f88e074d6c3988305114e46ec29f82ef016e3f8a276cfd72036404c39884ec8dc7409c845905326b6483c29f46d1892e0cf40bd86e70dca42ac7f2877f06760ccc19f9089209e42a439a84ed816e0fdc17891f70729059e16583c702ce0ca681c83290dca47cc35f87630ffe40fa0b3c167076640f20b3c2cb078e05ec71783af202200f40b3903b08e64d6c4ac902b05f60c3c7c5872507160cdc0b084ed1fb240d42aa80871c3232e20b3c70102cd0f1e165902d078e1bac24bc7070e3d0f1e7f99015205a1c1c7368e6b029e0b2c1e283c109be415c82e83c7235a41921e3c6e302f600f42d9877f25ee236c46e91ff12122134453915b092e1e3c13784c50e9e1c8c3729060829f0f1c1658fef205a053c79980310e0647cc81c85f30bc61c9438f84c50da21bac37486e7202240cc27c903d0b66125c48488af12b20bec1878f8b02c211cc1c54167a3e640e4392871f098a1b4437586e90dce4044819903d0b66125c48488af26b60ce4815414f85961c0c81691f320723fbc9549033029e0d1419c8fd90e4a1c7c81584f30dd61b9c3989035202240f428d830522b647b4aa1414f859640b438192a9206600fc0a791f320721b6c81d93610e4a1c7c1c584f30dce0bec81a903d0a36456c4828f00829f1c0c954903323e640e4092814f02b2059c7ec8f8b206a02cc28e86db0e4a1c7c26286eb092a4044485830f10c6038a9b0c47f207d0b2e16d82cb20594aa627792a8a6b70c144ac533d9efe25fc7c8533581e602f4114532d803e005c054531f803e005c052531382f6064a97bc77f07254b96370803d0a8121ae085886b118d1b5e36b8540a5af0a642a052d583822044962c64b04614b0e2189164a56708eca5152a98dd21c8a951c59b0c2e1a62950c2411da1494e3069252a53b110ca4c528d8306301a945c12104a23862944c2431da105b648e919703ea05b2292c661246223640c1848f0a4a0832708c5931c2149fe0f384af04d949be84694ed20e90cae195826692ff05ec2d9877f032625fc3c74dad832636b424c526d82fa082a311c1b90c45194e32886530cae3132311c23f0c45374633086631ba11aae30386aa849f07d4127526984764612823d4f5027d1d4e3a992309ef73dec82346ada3ca47fcaa086ad0725499e8b5898ea0ef41dc82283f720d149960f781eb00c20114a7f52578886120288dd11b0f6e4482926c1b5046a529a924c1b5295948be0768174a443197c06e90d12905485e36986fd09a21c5a900d293246115862b0944489b3172c2eb84d8839718342eb81cb09b1476e30a92a29c17184c70551d9853e46fa3a3c74705f126962bd89a4a35f54747978cd89cbf25244a988e311fa0ff4231838d1cbd204e3e3843103ea1ce423285d91025461e95c8246a2c7183c1ef87bea293198c3868969131e421c7b75103911e265c87bc98f268e421e0c19102a0d7209ca7042a3a192435415190b6a08f405480c82b920413dee7bd82af055641f27bdd05f056641627bcd0271fda16cc80e4f6d801250820adc91d232e056a78ac6530b021a2277ec6750ca64ffa767c66d0faa202270fc45d010d20463d6882087b722244a988fd12961c344a48f2b11c6195c30487d1085e07dc40883ff29f6119410983db1c3d384608b8e11047618dc31d85670bea08a2311c3ed24d1156e2bd855d1292188c2ad4ec1836a08dc117402f805e1b4c2908eb5899e1252759d08308f64162513d2b30402289a756c189236d3a7611a81b907da45dc04c917c9d2b195c34348a181f2493a30fc18922c9171e0fe842d043d16260d385f51d81157648e91970b11044e45081131246171c2ae455b8d121a2c30f855a8993040c8cb891d1cea10ac40f876d0991384611d8e109b77181c6dd477d8bfe1df245bc60d116d3a462d494e491cf195447346258af218926dbc60b2669161e01a8586934b160c6db4925a7aa207a319c1fd1e56465c3e886328ab7172c2ad46238c461a222adc103124a156a203c1030af62694344842b129220848cb891d0eda101a4d2c57b0d1239d44a44813934a23ca2f8d1971e562044409862f0be13a3624684890a9539fe3e387f28ad31dec2b442f785ee033231ec63d1b1139d648e919702060886110821f0bae4d6a2c8c7ad08ae22fc1bb44bd8b2212f2679c3f319e539c61f382e49cbf0f641e84e5d87be11a272bc5ab28ad35d63c58d749c0f381c6c44e518a96151c28585a482c706e41f781629c93023499f4e078b062ce26e0c655064136d63e29174966b0a44743458d9676170459a408f811e45e22b4c1190b1a142c2b4480390061fca6d6c87f120d35661b6836f19a533ce051917898af01cc0f6467d8cfa4a2a4c2c4a50b7d1fb62c18ebd24c1101e203857b27b9162608184c88afb110475944c9a7ba101e2eb855c86bb1dec285858928090c4e707835c83c3) (q (ReplayFast.packedGroup 6 0x410436e8541114e22b44be84970776414a24bd1ff038a0e9c82184970b6206940bb92f6892f1dfc3c787e920aa0e4423d9344856b0a5415a829b209a40ac3748496a1270c141878f8d0616410436e804f00660bec8498540a12f0ad4158829b209a053c8225093915e215c849807d024a013c07c940b0a6e3f6c097904aa127016c7ed852f817614ba79fc7b70ed13c7628887349cf72f3480e4e67a0320c148224e53a0a60c148554c4d9cce0c1473d4bcda1260c148244975a9d23fc2403c5b3212d1da6826830521411bc617d86f1189a0c0c5e646f1900e1da417d86f11ca627dc16783b9234a0edc1d283af26d20c1c82990491fe2410c2d991f512e9394e79f83071e691bc6403876905f61bc435393fd1e851a9e02386a6989b404c17d83071ca5201e17d8807189a0c1c1818e53a0464ff48144c4d900e0bec8098bcd861e413c9fe9054900f0bec3b48bcd1ca6201c78e83b9189a425484883af0f6e41e2626cbcd100e0edc17d8c4d2819394e1688e52a81b401c9fec7ff0ecd31360398c4d075e079c84081cd26914fbe8f28126a6934d2406f80e115994d2656c80db16d12f364038f1d00e60ee41db83af03ce4d2418390ab1dd2424c80085b3169e037c5e6534980e6079c8278ff120a6411482481cd0a4216cc5e6480787720edc3b482fb100e4d241d79369060e505c82953e58f6e41129b4d0ab27de42829a4c2d10e4a46949b44807900e25ca853d0b3214e1edc84148078cda1d9a3b4c2fb27fa50348f894130de24f941db8055008e4d2417f8ff120923cd409983b920a616cc5a781fb0b86201c30987690d7e09cc1d78723282f50448225349a81a47c4a09934907723e7a9a4d40d23e2504c9f2805527fa1e0c9a45413a8263e3417e8f88a8270c2417f9012a7cb0bec9fe91f1281a0ee41db9413269247149f2853b0ecd4d261db8f9f1f2e3dfc2d982fb282e4d242e2541785f62d3c1b687670846368aa09d1f105fe4ff4a0987ff20a9504e17d8766a8231edc82651f1a81a4ff417d904123e24d264038766a3e33e3c181901507721bc41db8ff328260e9482b941123e24d248e25411a0ca3fcc82e85c52821504e83281fb00aa4174626c5b3169e036c06f8c4ca82316cc8fa8b4f01be456aa06c2fb01f14ff617d8cdb01f221ba66dccdb061a0c1c8204cdba09e0bfc830486f9f1e3e741808f8c82b7040c0fa80db06da04fc437887102b61c3466d53f98482021a7b6c2911ed94fde11d93c8a0e34fc48aa411d836a222c1f9907103de07ac2d0808d032e04729fac18924b94fae0c18f00a7c70dbc90a53df84664f229eec23b1c114f661f78702a7ab10c42f8491f8cae07dc06d951a913b185c2c794592809174e4d4889d0fa2174c4ad4221923e22741104e5f83ee397a293c5270ef907ee02a81faa79b37e432593baa793045470c539984a209340da9398a78719740c4842d22c94ee61f687ad07a94ece218840c8a53141429453b18ca21a829d2c1f50e7211942ec88f311ea3cac38692c1101d1f5e3eb87a8a08f195c06d836d208d4e8e0c492f08ddf092c377539788624b6a293c92b123a149a9c9c66303ee24f4881538d835607d421891528a57225444c891913461fcc141862b0a554e0e52d862f266d1c3e32e870ea6d7237c317936a924b1deca59892482db03740b6886f285d382e0d18e0aa6f7010c053801f01e94dce0c1820ca6df19740c4820e802b00549cb53698c26170a9b1c23d23554d8633080dd255d072e9c98183039e07443db81ca91cf07d44735283a506244a9adc1b5089e4e62991c1f50862084c44791971e56508c2ec936ea63749d419052a9848618641f881a101e2079a932c60b0f165072925c42b070a1202919c09703d948569918976a08f411c34440af81fe04a40578230a41f07d406e857527d547de3bd881ca3e70f7498d51ed813a07b28d6c1151c6d45de06f8f9ca2a3192431d8597093a03b42a250bd8a6e535a381c1b50e050986130825d07993ad636a8eb48d570f7438a87a30d55422e22d81211042191c325856d0bea08c2844c65b0f16498a206c7c7081a4c82838c3f3014645da837d19d0e7e032417c4f4b9e96222281ac5a323ba1692817c1832461400e130825f08293ff639282db05ba079a7fdc01b19153fe600d8c7c9feb006c58245bb8cfe16ea7f2c7ad0bf13f8e18390bc86bf097412f835e9fbf10c40fa87c7163a1a962ec86a48bb722642ed4fd98c32090471e4f018f164d1c77ec94f29dd39b607c866f228539ae11b83c29c9f182c2bc931724524b7c3da92529c9b1d3c69d4e2f8cce52324c6c98d0fe933de2f19264989f0df466149279dda18e494449058f9a4542474c60724952376627846491b725248cb81fd085a256c0d38e5e91934d1c0c1838d0f060efa463c3b706611c0e11b86190e063b02431c0ff1c311c0e932822a8dc70b9c19846d18f9a23a2350c60726f633622b9c7a307be2c7229fc3df24ed13b642388c689c71c3452d43c7872e105213cd1bd19ed03c633291bd1e0d03a613c875d066203a4078802a878b070419943c18ae6536c77e8948866708ac91982308653120ca1b42cb8dd212c20b3c51b099a12520a7c2cb078e0ebc0a7816706520f1419e8333067e0f0480b8fdf208641c41828926878b0e7c81743c38c321a82194c329242a) (ReplayFast.packedGroup 6 0x1340a983b7074a0ebc16682b5058202dc042831b0dfa017c13d9081054e07648d3427b8db6120c24b803f04f624043db883702f641a2042c15900ca021405481b924bd0b360ef812706ca0ebc0a982c303be049c1b283af02a60cec166831a8677049c0ef836502a60edc1d7833b200a125e3db8ff68677049c0ef836502a60ebc19e82c100b600bc05b833f067600d41d286db0906095c24b9073210242bc0bd82bd0df6514a24bc1df075e0e9436d87b704f641dc834950f12010d9601781df060e0ee41d78f9f0f6e3e4a18dc31b20610b067f387b71fc1077e017830700660bec7c482c12022077c24b833f204a0d9428d8735203d0d9636d83650929125e01a8f3102b203e20efc033005e0c1c7c482c120221b6c288833f204a0d9424a8035007e3cc47f681df01090f2e3db902686cb1bec3988901121225144b587710ea240a440587e906c90eb623d9028858300cc1608f31059b0aa407b42c185821bf4019802f060e3e2436d82fb02b20ad47eb80f90a22017c24a890123ca469a160c033005e0c1c7c4812705f600b401a803f1e623fb40ac80f3263e077e0ef83ac824f00bc0198127006a00fc16082cd1e623fb416c83ad9cce1edc169c3bb204d0b3616082cd059e0ee4161cf390f6e3d02160c301202a3cdc1dc82d30645049e01783010066049c37e82c1024e1bf416a82c286371edc81e42c38066049c37e86fb0635049e017830100660b0c09382c10586049c16a80330586049c7eb832b867a4042161c29503b21b6c017830700660bec8cc832b12be25844818857092a144416182c700b6020409283ad057e03e47c443ad81f23e2a161c295005e0c040199015205a47c416181251a023cda195c2950db61c5a160d015205a0b041dc8323a0b21edc832431ba0220cfc81242d5859a0afc81887b7077240f2163c2c71e660afc79842c7858e0b3c80841d98db6545a093c29501ee00bc183830100660bec09381d9059e3e247eb82b580860564a0541d985f640547c78fdd008e0762093c2fb1e623cdc78f8f29009a14ba07bc6fd099e1b6c028d517024d00be07b90490db600bc262803300a2404a13dc03f2409014602883b7007e3fc207bc02f098a00cc80982fb234a0a5413d904501ee3cd44fb82c3209a40ac36986fd0e2e25741dc83a523ca47fc82990430efe140207bc27b208a00cc80980f70772414a13dc033075e404a07bc03320260bec8d2831b0066404c17d91a5052a00bc262805d01ee3fc401881cd0106214415a826382f61ab207bc033076e404a017c033202603dc79a8263005e0a5416882bf059a4134815904505aa412413d80550dee12c42d88323075a3fc48218031039a05ec98986ad10f50b561318033202600bc168904d01ee1b4c79a84cf006a014213dc7b720a501461db83b906563fc2017c03320260bec8d29049005e4134375826704f63e3402883b90a423fc482982d522b500be0199013076e03dc79a803320260bec8d29049099e00d41318ff107963e3401782d587720b5482943cba34a412436d81530657414c16a920484c703dc79a803320261d2c17d8cdb208221bc131832b234a413482483b7075e133c15d8ff1208a079c0e68b8c84c700cc80983b7052a00cc809874b19b621bc02683b920a603dc79a8ff10062098c82484d30b620e941d79043208a05ec0e6819310f61ab418dd02b058a5042131c03320260ee4829826305ab47d415ac3a52085098e018803320260ee482986d9240a456c267874f209a0b5482283a5039a25fc82140f7806603dc80941d9828a502a07bc2fb0772414c4fb904d075e4f9205dc15900834cb4079403385f60c2c182830f20823e340198f3502b2010402cc47305b20e2a020c30b060a41041878f8d00663cd40ac80430e96098c17d8e6700b2010401e8bcd1fe20eec0798e531e7e0b74277932c80b3098c733830b060a41041878f8d00663cd40ac80431cd21b743a58c4d05f601647f883a701f203cc28680bd0176413416e932d263e13bc27a84f309ca22b40ec85f90a86242431c866f115e4b5c81583cb082a0ad421440bb8e960c1402c8ff10776394c13187b71ccd01661318e67060a00cc79a830f1f1a0c2c82086dd0e960bec0c1831b114e22c48f2894701ee1da41598059098a125a02cc059058e40ac37e8159008603cc05d952b1fb501660ac80430152016403292b7205503de36e8305061641041878f8d00663cd41318e67063622bc48481590e960b7407b8ffd115b0c140198f350dba098c3a584c509de13cc73d904b0a36125207bc04305f602b498f84c509de03dc73d851109290c6e0ac80430a824b5c14a82b3205641340328085037202a427a81ea856b11ec82a403384c622b473382b10e960ad473d8033060a0c3c7c6830b20821b7417d831b114e22bc8f2890902ce412c0b0897d092a3ad4262904d21263fc4025940b1fb6016c39282c904fe40aa849d15b20a61b9c1d4904302f61ab48159051859249024bec2fb12eb144407c48ad8e96098c15a8e7b060a1b7418583b307620e7c7298975212e410c97285b30efe22b4457897d12121e3c3a7915a892f1c5c37e86fb20560cfc82842b58e960c1415a9093092e25d40e690450766394c97288a723fe0e7ca969042a68b05ec70d449785f60c2c182830f1f1a0ad4849804f0066))) (q (ReplayFast.packedGroup 6 0x39c02f885910da042c084854f0aaa086481287010061017e3f483f5016e016c7318e610e62017c81287010102214c433810b0212153c10c8031810649b47f681cd006201f2041c64d0faa45fa040c7310fd2017c812884d07ea02dc02d8e631cc2095c04090290ff21ff4326808300623fb41d3901707ee0d0c80d4083a04e016c0418fed074e49b40be901704321dfc084878f10d216c442a8c770349020e02d8183039a0efc03e817f10a2082c43282190211020635486d9204e0ea41dd90171fda05ec018854c80bf23c44b6855500bd01fe3f4805b009e12247318e61057a0a9403f902120224094374870704ba15547a387d90216450c433886d01f6255c478851100bf1dcc3518750800b02dc02d873100be409c04180b1204a01fc002885123760bc203fc2a501090016002807d0102073403f8fed20220e9c41d9016800b00140188fed074e386c80b40b1816e155443582f0810702dc3988845118a0bc203fc4c509a24084374905080bf02dc02d825707520eec80b8fed02f600c402f88c305e1017e46b883f0d620e5202ec033005e0c1c0288f89001a40740278301202a398c730873105f603e4079853d0162450c02e81df00fd01761fa840f0812405c80d82f11186235caa6896f0efe0b4c7f6405180260034017830706020bec028905d1f2e41e41dc909506ea1edc8484051802600bc18082fb00aa46941db83b9052a0e94028905920ca3fcc82b817b0f6e417c16b82c51e6e40b40e6803104c60174428887b0106064c26285b109a501663db905e80a30bec8d283b9060e0b44028805900823e4c7cd87b71f3d016684c907b0f6e4272028c2fb234a0afc16886f70d4e0e9414a83b9076e1cc40288fff214a41b479e907d206e0734018817b0db2098c02e896510a221ec03e8083032615fc3c5875080a30bec8d286f70d4e0ee416a82950586030490b404182c20142009c00d005e0c1c180803305f60ebc00990151f12407402f8041203e014629b80f88083017c02080591e61010636984d100823f5c05d833d202201441a2902480a31bec02840c1a7de257205dc2a90655010603980ff016e016c097804080bf1b4c0928159029205847988fd7203e02dc02d804180be40942aa914d0082042a02fcf311fae134402f8085867e404202fc6fd05521c5c45e919880271cc402f83af202a3e24810901d08e60b6c3748013203e0ec40a7805d071604940a48fd7016e02148f19024810b1bfc2aa810b0ee60106478886c806b013c90693a0801b00bc183830100660bec0208085001a0ebc01a86db0e6240547c4902108e60b6c009901f0a3613340b38901235246ec494838b024a05247eb80b70b0a0bc4812834320360fdc1cf9016802705841c5400d810a01cc020802f006602ec73390210026079c7f683071f120c0480a80350db6120c17d800d07521b9c80b817b018224040b3901f02c203e42888495098a414480882a504ae017413f88b523661534174838e818303f47eb833d20220a94356400d860e3e241809015091e0bec7bc8127091e3de47f681cd060e3e241809015006a0bec483890b10fe21640c9800d17b6054c0ec407f875a10a2009c041006602ec8108e67005e02141d383bb204e0bec1809015060e3e24025852f1fae016c0098e631cc200d436d901702ee03e40798511018201fc29c914304ce126424a85b1098a06940e28725052a0b24808827f116a22e48d988e110760f8c1fa902908ba1fe421442678efe24048ff954d203611b4204842903bf1fe4814407f80b600d436d848f0e96407c2a184cd025e059c335890b034a21640e2807e82ef00d436d812502c2407c26681671216216403f83e10101054e092816100fe133480f4127806a1b6c0b384991e3a407a07ec257016e016c41b4013806a1b6c2418257004a05dc079814902c23f5c80f80b700b6004c0b340bb810a010405d83b70772429483e80351ffe073407e83a520d903f62d986db01f902ee04280350db600bc1838301076e049c7c98f7f039a0ee41d28f9f1f2216cc99e817b0175049e17d83b7006a1b6c13383b905a20e9482c8ff320ca415c0e685b301fb05ec4bf80bb8e9e36b2042c041005e0c1c18082fb010a02ec79b8f1f06ea3cf205dc2fb13ee417c7cd83b902b242941db83a51ffe054c836408580663cc4019804120420bec0178301202a0c1c7c482dd02b20eb41c5405f875e40547c48f3108e60b6407e40418db6120c01783070e620c0401982fb010a131426784cb00be02ec1d790151f123cc409382d90086010202fc257076e40547c48f31024e012c079940b265a3f5c14a82c700be1bf414288b512820eec813877f074e405a05dc085099e13140178307060200cc05d8fed1e5a3dfc7f982cf008e056405680a9074a395403281b707a502ee04284cb099e1314241802f060e0c04019803f017640547c48e67024e077c80b83a90795077e17d817b1e62010c12b80f3281602c49968fd7052a0b1c02f86fd108e22ec8cc41d98b8a19ac07c40bb810a133c262802f060e0c0417d83b903b241947a080bb1f3d076604284cf098a00bc183830105f61edc79c90591f2602ee16780470175054e2d9803f0db60bec8fa89750931049e0ac81611e75021601783010066021480a83b9075e0c8a042c127005e095c17d81df06ca) (q (ReplayFast.packedGroup 6 0x1a8e30d85ba8c7f08ec7474637868e0eec46c46358d06092a314c45925a9187e30c85ba8b9b1fc44b492808b0b07045a845558912007424680270cce45642ca882d0a8a150c3af80f28a9f116400181c1258915360fb8657252214f606d92d28a7307f4772405d888e08e408a805c88db11b486590c105fe3ea2298c3850e5114be2218dfa8a0306ac2e640b58f9a198ca41898f0fe600dc05a80e3238e4bfa27fc07b1ed113d60fa84efa3924b62272c7db0961138e125801a89a72ad43c58e05130d12c634082051cad126633286b4856b185415a449784724f2224ac681038239e223fc6430c7e17e2236c46d06120c0c879446d9f760bf47d9440f8f16049a204cfa71f620c147e243f7885a35fa1e5d4cd28150f1e33691d48787199c34c41538356054a1d6c15f01f10e56271894a85e310dc47782f086eb19a434c43658fd210a21a1c88f29350cee0fb860d092203740c489a686574dc43c5939c8647068492a431b8fa24c8479794de85d308e408a91ad29620e141ad836305b3080c99d41d183a24d8a164cd4305920b6216ec7d50e5d0b6e27f84fb093a482216ccf731a890b261648d4285af019c052d1bd01490b2616484231a510b26164853f263103ee39b80fa85ab0f344728cd085930b245cf42d38532442a164cdf7183221cc16681f51a520b2421887a30b82480c6918d3b0c663aa44c4865d250d0b3e3c987d6859b30646fb887319160fbc22a8261149e1c0a164cdf705920b344dd89b915ce2be4439845527b10b366fb93f71fb221cc5f542c99bee4fe459042c7a42608149a887e106a20f1a0cac4590382065419942c5891e4d8215fc74b277904260848f14856b06842e142a999a6356490a427f87da501a134c0531dfd077e3d68cf882db06d4119922682931a1c2e5895a823b0524695811d183248d415f80f91bee1d9c0b68b2103be34d469988271b9a41aca4383c3190a34bc31c858f1a6e040c7f48445103a1e2c1a290b3076612020efc0dd1f423e744138ef51a8d05b615f8b21246a0afc07c8df702da077c21c826904fe29145218e9c84ff198406e85051c2619dc6a18d230f8e07dc9be948284d348d46fb81df036a09a406e8fa11a6e388c31d8471045509a691a8d3082db48d46fb861903ea0fb40dc8c0703de060c039816d1a6e163c7118d430c6a18dc32787c7265e50143cf876d247e20320b6cd310aea05b208ecd2b0292047460c82b5246a09a459080f91a62202c06e882d1f4109a640592ad0cd220b4a51411d9a560524134811d255a18ec1548beb04fe306a154c2691a52322c91282a8823b05246958269246a1864162866923ae1a6c60d8a5714a6323c08e8872858b34ac0a48b21246a09a469880f9058a323c9128428858b48d43b38c1901ba3e7416382c519190b1e71082c5a65210a2134cd291a8a09a400d42c3a1122d3a160c78323b50afea4292350c32166ca5192cb013e11fc0f78cd703cd0ad6968887285534ab433494851ff6348c69d8d4327d64912142c1b5022a08a213fc1b525e909ee2178ea88293052469542678ef64f32025c04b24320692131c3df27e905260a48c1884370e2c4c18f8e829348d40a48d291a622e7c1ef821b1a76199413694851c4615bc07c8b211a6e03747c983b30a49086e0a48d29173e0f7c30b93f51a86475c4398d4524ee480c69141499a56306430b91ab1a86198c5cf92351a6205246e68d450f46086c2c78e111c4609b459086371a76244406e940524fa1db49db421b9b9a351430b91ab1a861f1c33b92351a621d9c69b85051ece48d4698863b03e608148c28d2301f22c8406e924f24f2384c9c98e4c83b318ec7b3414998322e7c30b91ab246a07640a48c8f03be209c13141498c2e46ac91a81f50436052413188270ece34d477a8b230b36521484d8d3d031245bc3c590010a3a260485541498436185c8d5923504ce209c3b38d351dea0522133d235024a03e410d94e11f4203744608d2e8437185c8d58d4283b3185c8d581d9191606ac10d9309082e3492131d4a31641086e0d5821b2612105c58d421ba90a07d40d5930924f2105c68f41d98c2e46ac91a81d903bf049407c8c8d065a32143b38e211f39076676b84171a4507462f294ac82ff189449c8629285905f622c8ee082ef040c2bc84b703564f2c929416780fa4e240f341618cce4a220acc78b1c2d054e30680772789053e215933880bf0f7c02f4149824a2282093c1f5054104268b5949a81fb453c20a40fb89da0bba060d1c103a102ee7ae8f53052e3d2205bd30d23824942058c7991d9d021622083d4810743b415790e68103086c4a485cb0d0901fe035823080fb014c256405f83ea180c756405d845e08b42fb864b2951016e01380290416395a028c0ff1249010612294ae806708f470440318cba187a017c661241d004e0fa91b6801b1c349864005806600bc18380511f12003480e804f0026399c18090150e620bec020901f00ba04940ac81491e623f5c02d80b7075a00141fa84290fd200c481086d300fa017c07d85110ea225944328087021101f681088050795017e7318e6100bd00c63988041203e04940ac8f3102923f5c05b804f000a0fd4214807f1cc639843748f47006203ec02fc1df228500c602786e91e8e056479881491fae016c1fa80b7024a398c73085110a62) (ReplayFast.packedGroup 6 0x247422780af01fe28544e286ad078900fe01f84b10f8a13940f18a7728aa2a1a0f1ca9b03c61dc450741e395365154501921324562d3c20d80ff0af6411c523403f83c6193c3b482050d062a6c20e86710a2200fc2bb85ab141e179410286830b2d16ae2f2864f040a1a0c2d58aab0b2f165c227861b066516ae4bb894b12d2081434185ab089e106c199816d0ebe08c22d5c78b122515de54d82050ed2193c20e86830ce2144401f8a77150e1f1ca2a41e383c61a0c20e867083c7193c3b48205153612342d585111456078c01f857714ee2a1c30f8a728aef1e8c34182050c0e19d42cb8a0f15562a3c4bb85a7096e15dc2278949126e1aac0d38a3b06660a24353c3e91d0d187ea3695008b2f1f1c930861f0f1615dc3559203145900fe36686bb0f3a1a0c4178a8913662ab456586a714261dcc0da90b3007e08cc4ea41e3891a16ac51585110c9e1da410286071536078c2b785970d0a252c4b48793151226cc5568acb0d4e284c4ea8773036a00fa3c9c64106422af20f1c1e31c111dce5448aad1596284c13189f483c7122c24484f909ee1a0c91586cd0d7612342d58a2b0f3a09440f181db08360e5c4fb83be8ee3484c915841b0ebf03fc3af461f8c3e2a2a3b4c41d0d06001a3b0ca470d5a29123afca5113a615ec82347378f160a0a0aac155029a13e2398c5a300b60942397c7a3253e244a1e0c7f70e620f02394c2452945158e33d848d0b5619a42b1462b800a41822aec09f22f10eae48c899f266d02be9cc8e36807f17f42bd868912a623f44a5896922e6252448e85b51c021fc4141803f0c5e18ac3e587c90db60eac0578a930ab212e419445558306315a1e0c489091a16643338544822710ac23140818cae07d42bd81030226157404040298052283215fc657254d016e30d8489091613dc27c80a312cd00a639b8a9b00520afc02d8729144606d4a5685551396247c2128a4e80b700a454d87370e52288c15f882515861f440fb86070d06007401389eb1112252c38681c1295a15544e5891f149e016c54a85a301ea0f0406e8e2880b727ac244848d0cde1d7c2a18e8d0b4a033c02d936f15510afe54d80290e6e07dc55e87cd0e5e2a5415f876115791cbe30384891db61cbc4a542bf93d64c9c15f866b0c811d86356905b1551111e22381c127721d469e68357045d0afe44482bf12951ca632b8607091212349808e951586252c3868969104a2af43e6932729061cbc32087f3019e1ca454a4737956200a450687511bee2af424c873715511d4601489eb0ea2108c55e4751941a1224a318aa9068e23640e3c1830f06071a39bd28d1e011cd63c58aa08e6303bc3b142bf8cc61224246870d12d2084c15f87f28e5f25a4386865703ee1f34a4183c10fe61484784847d1ced1ca633593e88e031eb426446fd8912278c4f089f313ca15c43c5849122751ad64f2878b13e51a9e556878b15951906554878b1579187e3c58a8e8aab15ec4e542cd8f161732014c0291506155430f8a0d0fde25dc4a5870d059a4c3432046a3834e256a320c65703ee25dc4a5870d0422060c4f5861b013e4cfc32042cd9552195c0fb897712961c3410881830d42122430985bf0b8618e43368783264e0b3230fc0290aaa1fbc558455580522a0c54d861f0d462ac4506865d03ee169c33a85ab0916185c35389eb0b762b0c2aa87d1127e3362353d3c30a7e288c56187ad09291a8e5068aa90c3e1a8c5588489068e23640c18783038e2af22aacab10aaa2a52351c02900b7184c244866d00b5187e01484890c3e28344bb865712961c348e681830d462aa430986a68d47195c4bb894b0e1a47340c18969155207dc24486130022170c3c1934713a6526c54b461f950600a454d8a0d0ca216ac24581f712ee1a8482d894b0e1a4c34109861f136a1a8c4ea461f819e1a0c2d5848b0af6247c06e86fd0c3e1ad46ea86a313c51ad6244848d0d6a52e230fca570c3e21ca37ec5ab09162b2c35189f28d6b18e433782cda2ea2b2a0e3c663131e22644d18f6e80b71e648ea4029953600a4166805b0cda12245468ab10c1615dc345894b0e1a283432b91cd03064d9a02dc02900b653dc2ce8dbb0d862a6c33a8489151a2ac45548a95096e169ca25865126ea12443b08949129a44e43d887b7262e1c5449b912b09aa28e40e383f313d5016e5548a8d141a0b345418029156207dc33783f515361224246857712ee46bc1d5894b019e1c342a2930d0b4a2b0c4f5800b0faa4f7c02d461f9c76275a266c233278d0b360148a9b15060b345468ab1157a2aa42bb944b0f1638144a542cd953612245468ab1157a15dc32a94d51292252c795896919b23dbc5618783056a27ac7af88871446161451c4029950600a416641a589121e6446c40298d8616ac2458a8d0c3e28340fb860b003a00a44f583df0a3e2aa40d2865d03121ad42db93110d622a5426684cf13961664807451f891218da166c6c315062a6c5468ac319b214fc4d789eb0e860b3451193f90a3d0b36561853f13d633644d68923096e08dc1668a950a0a15c44318558859b2b0c29f89eb046e086466c89b111fa26ac98b842f0cce542476889cb105a4af413d8ef714720d9c76382cc8a3f147c4e546d3885e422235ac661092216da358c3df00ee4c92356c66b0d691aa62d5848b0c2a16ea353c66d0b7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b422fac45d032906460bd803703224bda2d7c1b5046e08aa2d5c6630f8a18e4386896904221d043f8459fa546091a2cbc64b1bf115b60e08115046114a61b78af28a43162c28593a92665147622a870289e71b748d1895886cb0d9416444c387d207b2041c2e10106334a066c3570199127634b883087f742141fd82ff21f5120e842910c88d711ac184830d05fe430a235c46b1f560bf47da446b86020c2c7d143f987f244f428e8fd287f3146c2908fce876b2554914930a86bf362c2488da486330ed412642f38f164e2a174c23929b10b4e2c0922082ab17f40aa40f78cbe03da159c2190c690abe0dc93b8854f180c9d140f18c2203c20a5c14b21790a96301870e8547195c6e8401b8fd2006a14fc45709850a76430801c85370c7c85840cb81961d2214cc3e705e50a5e1af831881a3120c06842278cbe3b0a0f2c7af10b9076606e865f0e1a25a4a4d820d0c5e060c3a9414183ea1ee2062c3dd210502fe021940a81770c2c1868f8880ab19ac4c2404da84a4482016c42100aa0a54026847308d6009c01182f90d6e1afc1d7802d0086089a016c421009a11ac013847305f21d1439f86bf0d6e0ba4011847700aa02ec016901121de43ac18582ae805b11dc0168473052a40a414d829720c21b747df900d1ec60c3c02480ad12b2445c26288af0a4250d205dc473052a06d42cb83f903ca15b2026c421009a110c174404d817e01540628083009a0a54210925708e2009c01182f90d6e1afc39f859701f202ec808902d055640c205dc0bb202a0a7c80c40bb805a020c14a829b052e0a6405d910d1f72012405686dd061e441c26284f304de3964a1340c5866e386205fc443074a0f32026c1d90099020e04180bf05460a7c15390cc8107031404182ab056643a2062d0b7216a0ae485c40bf852e0a74169404d88420134221802384be52ec01380390046047c8bd404d809a015414a8421233a005c3a382f908861adc35f873f0e8a03142a5849d234a01240a0822f066e1c841fc404d8842015414a919d017e09943a386b70d7e1d1422182e901e6010c02680c5028208bc19b82278e3e0fe20a0c443044e0d8c23d814120623dac14d90d88283050414c82b11eb1050685d82a51e9d0316340864d0bd608aa04dc73f23a5009e12f8017004e03148bd40558842110c0a08337018a52ec08f803905f21adc35f805507d614a41d2809a8a53110c02a83eb0799026e04d8f5680ab10840a080c505f21cfc22194bb023e00e419b835100aa0f8e1f2848080ab1afc35b871f00a903de2ba852880ab334c07b90a32152015483140f788ee334c016845d07c603dc816905920be1bfc8df88b511521b5c80a87b70772419207bc30b061a0154810804d1f350156186830b00aa40447c4804f00863cc407b901c80ab0154023804d1f2e3e2c07b8f1e87c700b481c906120fe428437f91d9116a22e445488e10dae0f8c81180471dd1165e0da83810e4515b61f681ea8703186c04c81e88283110ca5d8421233a1a04116822f0c7619143258203216216bc2fa81bf29d61adc35f856d00720d8c1c2847b070238d40a080f9009e010c2a185a50e3e52fa0a0d19d0bea15b42cb85a3162a30346888cfd1c4e05022cbc5490b4a127624e854a86e7054457942af88ba40ec8168fef1f16404481c89590e561b7445888a912da233c3aa83730a22148415782ad206640dca738f328a3f32f43c58cc689cb1e2c653424f8cae093a107d2470bee47f20f1c77b2115035e3bd81b508b6048484582310be64db2057c23b0b32387202dc0b3020e4742019c65d01ae0634107401d80662af4506805b003a02bc01981e315061a0c47380071585138e1b4921489330fcc8f6405b803a00cc50681e303ea1264271805b150e27cc0d583df0a3e472c555405b803a00cc50681e30932138c244805b0c6e277c2078a7680b700740198a0d03c612642718a9b015e086400d84e500b61dcc7ef86f307be1ad202dc6cd0d761e74123927b0d2e016c1e086fd04c62aa2272c01d0066078c24c851f09c708642718a7a893300740198a0d03c602bc244849914f62acc95c8ab70de61e0c15a84e4893300740198a0d03c62a0c55e84990c3219042ef86f3158515de3c1878b056a2d3a2b1c7c71789139639a8ab2899b061441f44398c1610e21e0c6c90d760f0221cc57917b10e561ca8eda876b19a434f83750c32091a13ec5e325f9016e3f7805b048d00ce20e80ae80531e8c9c6401d80522994511922b14463824019801d082e0942019ca23040a00742448563006618dc55e8a83141a2aa413189ea807f0d1c1da88d8803b288c0579223144602bc912803f015e007420e8ab2803b00fc5118233015e10e413e87e9105e112c909841b138e281c53d801d004e2924079836d01b63efc19e83e9255509f651180af007e114c13e8ab0807f078c01f43bda3aa0ef42df41e3882e02ba0aac18926f100fe01f8a2281eb06d4266403f807e02be0148a64807f00fc34180af0c2603d43568e0904661cc207ac489091603d47048155242503d634184b0815f1a0c3b4803f03c620bc54d922b015e03d4258c2511c1103d63038a9b0af61a2c4a4891d0b621a0c00e80270d5a03d42cf92131f9e03fc25880dd01b6106c3b044b193fe285450041e38cda1392057c2050d0626dc4e189771292) (ReplayFast.packedGroup 6 0xbec4bb89491296238c38689691bd21f3405a443d9292252c471870d12d202d21bec097020a1d1c92482ad969e195c341897712961c3438d83ed087e08d469d837d084a20ac2404105812e07dc32b83f50d06372c0828bdb1112252c38682ad0cfe1eb422b843d03820f140f188bf0c761914324864b0406007440887750ef2065410980cf16a20b3c21383770eae21cc17c87550e3e036c27384bf169e1504375443d855a025c0828bdb111225349148949232e07dc3418dcb049610f48cd8cbe887b329c0d58087169e14e47068d9919d2142c3bd858916a10ab65ed8889012e04141568cbf08aa07046d18deb12923cac3e8842f101e1e7c72f42ad911225248cb93012336369a082c0970cae10f45ed888912961c340828b4f0e36041e2108d3a820b22244a589690e1a25244719197104a195c6e58125092e15a40fb8aa3154e37a46ec8cbf0f9a263ca4187f10fe64e140c38185020a041c156884310be211430680e2887b195c5ed888912961c343af8b4f0e3610f41be8d3a887b0f9421e845d0d06108420c8481084620aa3afc4970e8f37ac9808cbe8e3707dc3dc460da5ee158618384008a8305a418243eb9292252c471870d12d2030a1c4c0ff22a9025e62f83891ae102368f4912f0732025c046907087130e2420b83eb197e484c0b6950501fe2d3c2668da3208e143e20d8d3a85ef039c2868209021e0bda266c57b1bb10fae20b83890d0611246d1920308364ae41f4841d105e0fac1ee91290862138c69e440b89c6342a1f5cd0d11ce343a1c4cc5f1ae20e245ed8683083a451c341824b0d06001c44483eb072e254c47e8683105e41d4224908d1cba117c84183af07620ecc814900721661b8401e896f23fe229c13783690a810fae444894d2452329c0d58087169e383490e43aba40631e21c4c4171ae10ab60c384cc8557039c979419181b60832063c7e1018d05fe08181ab0cf2183403b8579096e4644727817e818f08143408453276a15843c04045846e186413f917d008a301a061c905268e263c0c8948281070eac07b405383ee1f345e24021848a521430886650f260ef41c28245290a19941c494e10f2625ec3088021237a53340b5805308ee1084392876706920c1466992e3055a3d847b482ab1e99014e3328611004246f412294cd02d652141c4872504da164c3c9897b29c216a433d847708e210843b38083060a032c029840b0799014e00c80170e8e0454a7c4021848a52143c98f0707761994122906b053a09b42c9879312f61844a4285a90cf648c48ea873500a61adc35e8021082e3c3420980c30c9a143c8a180c680430914136859320d619943c994850e6a1adc30886bd23aa48c402983890ebe0a744bd867b0156007c010850f22fa16a420b8f0d29f10e26332824504da1e4c308948507120fac1de863710ba1cd4345871a90bb0ef43cd84af1d7d0ef68e283bc8ebf1e4c12294852551104e221932a8823104c20880cb0c9907a630c8237036a07a233ec6670cf914de1a385372371194e329868688131d7c87d84090606435a15bcf831e4207347dc42b18562436486982b71e9d0ac61588f6b05563d8a158c2b128511596245848d0aca007242cc6751c8917be8b694e28bdb17bc2f64837a7e245ea2f6c5ed21912016402883690af3bbc8f54855800a215c42a906090af0014827485585fa408a429c8530176408c1848f9c90a740545b78f8e88d7010c05f9334860b11ac182485182420072241c66d0b890c0618082ff060e402a180cf8306023e121fdc3fb09050c5e219803082af0a2416f885102ae010c18b484d85fa0c247db4771909a434a182c771060a0c3c7f143059f4a0c147d74837906e432a428c2df06b6055c05f45ef8bde42fc18090d69077036c41d4025804a0064079484da1f20c0c7df483f8c66223a3f7c7ef1f7520eea078212906f444c18290f290633eb486982ff218d201640290db05fa43fa402c30129791fde8f48cd28bdb17b487847ef9f920c2c7d447d9981a2e4c66f8d1728c6342a3ebc36721c60c2c1848fd2855f1104157427d84fa490a3e4c07329e11f0e3d681c10ea20f52368c1f70da1023e0db808e855b0ab415882b721990ab688582ad21a91b6636c91e0818719149369143018605aa3cec6570f723bdc82381f30f391ec63e593ed0fe51e7607f93548f27091474743558cc60d523b9c7e108291dc623590cf21ea0c0c7de47698cb61f1c1ef87a31331118606e889712364e9ca4d4095812a11823b0ccdb10dd1d7e2048307061e42fa2b0c5e90ac11d563ad854a83a719b40e9474987e648ca3a0c1fd085a1f0a39fc1c108aa4fca39ac8d9247248c2398d16d0ef91c8e23b847520cd04de3918131026e3ca2391cf37025e3f72357c86910ce235c8d883930d5e0bba2afc55f0b411c7e33785488dd700147ce904f0606408a168c6eb05a21c7a390c79b23cd1c3e2c993868dfb2364a30849f0b411bde3ee87df1eea532a30ec8992835139e273861c8dd3160c75e40b5816a1002373c1f70cc649d49a346e3819e1b8a1e7c3cf268d1b762d594b68daf00241eb46cd8faa20d225fc25b0dee470c25f86ce8c83110432081e08d930faca1e46bf8ef6227235aca3318511ab61f58e728d57209c944468b8dd21b9c8ea464187da0abc19f84808c6b1eb4a23461f846e)) (q (ReplayFast.packedGroup 6 0x32fa228c59f290d0a661ef85331ae206ac1ef934d236a37aa127c0291bc62f6c016824f1ae20a648a38cbe853322244a5870d01c607d452d850e849f378c5ed888912961c3407184cd084e34ea045c1c10ada0454045915122a907c6090915e818f19c4063407988a2164c3bd856b0be65022014c02d00521a0c41a8da300f22f741278ded0a7e07c46b991471981093e5ee802d24f635cc7af8195198101e601480e3005a368c34184f10a22194c4a5856117b634ec03c8deb0a7e041e20d8d7080f300b40148683106a49ec6b88195020d00a66f4802d049e368c405882d0f8e2f6c6f1853f1ae200a465f921327ba03fc5a795052406106c6ec8d0b130634ec03c80831b9645646de424f849e11fc14c8deb005a11346f482ad058e32fa156c219048e006a14cc47f049e37ac016927b106a4f749a8844d17b62a945548cbf1bd20f7c0d581f50036198c34b83970836480c14f8d3b1a160da423488f311ea23dc8cb870d0ac2255491493850426372c007930b01fe033c0398dbd02de0ce43b991511079093e6b8802d049e368c14c8deb005a2d3c0fb866101ba084c08381c10e1a23d45ed83df16a211a41b787d8853337ac016810704324fdc14c4107820e32fa127cd711bd237ac1278dcb055a11fc65f8de300fe199c0e08bdb07be2d3c3d686630f9a07dc0f18b511bb21f6433a836f08d223d447b870d12d248a410987f31c1a033c3a585d11df511fe0168da280ff11640e087ad0cfe165403f8df9279a08bc322864b00d6000c34885f880ff11640e087ad0b2a1a5c349800302fa192c03f847e855b32fc9fb8de282f705ec97b81871e090a6601681951979093e016810683a3115c897814d0531041e6d18f5f17b500b662f84170059011630382d2805b041c016882503a237dc6f1824f1ae100b60e88107005a2aa45528044805b00b46f1424f89ce0ab2016cd711bd2074408381b5005a372c30382d3049d139e083924903a1109641f9482820f10940e881071bee35c465f93011bc511ae4698ec8884b183408344058c7211148fb41079bd200b431281071b950fb61f6840483a3074462f43e383ea158a0e8c41707c6139c2358829047a00b46e581d1169e03747d0842501f1139e1f184e71ae10d0e319834289cf2f6c273860d904a37aa1f1cde908d60f8c344846b047a3d9c0f9802d1b961f1c5e293f708421832344cdcd1bd50f8e1f18bda8c4b07d40fb8c9887c70f8c2738d7087c711ac0168dcb1bd6209c1f18b4f01ba00b46e584210ece03e47e98e4d1bd10f8e1228deb08820e1441383e28c1b2d3c0168dcb08ba1d9c7268419114116260c191708ac325a4386938288d7105c6b88c5f17b6378c235802d1b9622244a5870d099a108c2108d42899b07dc52d446b98be00b46e5810703ee35c2083cd710f9a2f14083440b888638d20a9c103096e15e440c402d882e35c40a9840b0cce00b4a84861904862d3c34d8aa5155237ac2c58dd90f464f4c0228cbe805b102c2668c5f17b6054c6f58ed7197e1f4491a8dbd07ea11ac2388477105237a433184211a7602bc5a7871b112622644aa922913461fcc98587d9000a47a414483a7005911ae20584cd18be2f6c0a98deb1dae32fc91a8dbd0cce1a74a4e85e5169e01dc7a184211a7611ac2a0c0db1f411336205823d099a2f6c273ced7197d13360a98dea887b10cc76486331352223c4cb88e50185054e20586671b9a209c355843d22b2199c34e869f293a17ec2b7858b169e2f6c65f8dbd1bb206ac0a9853902ee1ed4312443d904e199c3558dcd084609145a78c5f17b632fc6f48663084234ec0a0888f232e14e43d694471bb1102e28880e31bc502be08a80ae849f52b45a74117841a4b240a14105871a2122071c09718bd02d63a586e2812f025c6e58105016a038c3418117087a1eb422c81b5106a05f4001864b04620fa4a1841179b4610f42138117169e38ec06b824f10e5045e22c8427036a1eb445f8657046637e41178117003a4cac8a891190d12252c38691cd030638e42058872887b368c32b843c897f53cc1f5d16b0e350cfea5d93f1045d093e266891e8293036c1b6834081c702d4082809703ee195c3a380e31b46052465f40e3812e02d407181050e8e1eb40dc81c503ee195c3418835049e33044bb87cd1292252c1f583e911c61c344b4842b04261fcc95283d5103e033c3a5833f1985093e04b8105016a038c6d181c5085a37a41f5897683270a443d688111cca16441a580e881c7025c08280b50e8e07dc32b80e31b4612fc0a4c42d1eee119469d83691c76342a071c097020a02d46d18cbf05f606e40e281f70cae372c3a0842d029204d41ec91cd04262d3c0c180371262157488c8689049e2524059919701c6256c42f81af10fa064a25fcc8709c638ec63c413583ee195c2168f7708ca052410981350252093a0a4c88f0e1a465c4a58148887b1a846f5437d813a44ba05ac0970cae02d45a7837d12ee252c386871b1a750df604b810506fa11041f6840503ee195c4bb89491296238c38689690426033c21e87cd0fe61d2c627443d86fa20946f440b5812e04141be844107da1014412838d03ee195c09280b5087a25dc4a4894b11c61c344b482131bd21f342b087f2887b07dc6a189770f9a10f205ac105012e0df4092844107da1014412838d03ee) (q (ReplayFast.packedGroup 6 0x42a087c0cb038e2f8c56f89e913d62eb411d9149170623d4216846307ba043c5c941c7807e032c22e82470782071c208cccb077b3d7c6be41c787be0ef47af81c703ca288414f810f0e4d0ef63088665193a298c0fa81ab06aa060c008810f1aba16f466f410f8b32184408386650cf6043a14fc9552912421c3de410f821e2d420f2c99d112643da065c45d053e049412380cb077a2aec55e81e4877b0ef44f489eb03c90ef630783df089610541de872f0f06236424481e4877b112c20a8ac303c90a7e22e80cb053e091ca82845d01960a7c123801d1392079214fc45d105a46e433286110cf616a411d81072546164c0b4815f077a106c3b3829f05921044182429f8cca18441de841b0ece1174416829f03ea0a046ea8d451dea14aa14fccb5191638843eb911e819711740658209858e091a065c64d00f3113420a87e1072e1eb42d68079053e217400e80cb0f360824900464d889a10543f083970f5a16b41e0886f06ed10561d18260844b1f841cb87ad0b5a0e8c42f40b1a9c2199430885a90cf61f5405890e1084e1d949ed873d044a2072065c6650b5219ec32680cb10f6105243ec82323721e64058853511b121ee1d383a9246121be3cd94608a1b1e0c2e444959e56440a1d1c3b12a150d8e345871c807f184402a8455038216a433d87ad03c6125445f86e3007e126c7b683d707420e8c9184055834601520e1c37f02dd043e0e181bd05560a241c184570b5221bc0e8810f0a1a0d8c1ad8549102e41ba437d29300aa467a37ec6110cca1a649fb845503821eb40f18495117e1bdc3cd86fc8a4b1b9c2ba852483c71eb40f146f38c961cfa0f2d213023e046c1028455038219942d4867b072e48043ca879b03c90a0633181f508621bcc3e387832462060c14046a588621a92436c183243d14ae33180e10a56296a435c6632586421c379406b88b2070411d9269279a01ac11747538cc61c344b493730ea521a63cc88d9243e068c334882301621144a0c48678e421b3a432d1970f0217444ad40b583ee198c3e6948307fe02d43f947e588b638920e9c7d50cda074c90591e68def1bdc92d44e18bc617dc2e48332815319941a381ed237a138405444ef8cc213ba0f2c1e501f90a3e0e1828f07a51b4633186d081fb1f9407e86ce82bb10ac0ae46a583ea1a9412948638ef62f52424cae110922cba084cb4f0212025a430cadf026a2eb20a6c14d2992067c0f6485f88ae4624130829890bb0a649a54849885a4b6a16bc5a905ad14963c18524864f0c9c07c476b8e1a25a43b5949a889f0814227900327e5128625085c28b9318ec0f98b9682bb057458e84630bb2172495f483d87fa239441e428584660a1241ec8f508c5207e2b3801c90330da42b08bca893f127c2e141c78022071c8ee480f84ba097c1ad460d8cba18323bec48f0ef91ed6039912e8aab155409c4793859206449738ef68a3b0fa428e47818cea4ffa3bec5030a851de63c188d48ee70624398475f9ab211a2398c731041910d621a83308eb334545ca47578cde500a3a4cbe5199a4f0c6bf43db99be34441ed8b928e8f07d421886aa8e3f06d4371c45507a20f541cc829120e104166bd8d2110e61f4408281628963117425846cd88624e92290c6670a411aae0a482c88d2331a496746898b164d722f3c5e722bd19c632e867083230644164467185424dac152465382424d6a322c1f3078b11541e2460d91461df22dcd48b0b7117fe9ee8cce8bbf18642ef81b90f5a392c22c87028b5f38ec51b45a38696167e1d283048b2f465c2e3456d8bfe311a2b5c75d0eb1158e11b93288933178c2fb84988a4f21cc6a1450f87fe0bfc10944f1833a1d221d0c1c108b21eb41ac83a107ad0b1e22c82c689cf162c99944c1873e0f5a1acc7ad08b20d62259c45b04ce52ec00e8836883f1ffc41a43ef903e1b3441043c388a6081420a41bf837e130214cc77b003a3dd204ac70d11ca25a404a42298c7608a2001c597000504ee8938d76825735ac6af85271ac9041e2cc83c2812b09c404a40c78c3e18ec2d74095920a23244c7402995522a940168da30052031c04a8cbf244635c40838deb24ee0f6428e41078052031c04a8cbf15522a9422d83e90e050256063802d1b4600a404a8deb27f22d3c0838d710256041c14c412b9bd23f7c1ee92031a15041e21887a303ea09ec31987d1261226249e9927706de223c42481a701fe37641ec8d0b29360e3414483d31b9617cc8af40959b464fe45a78095257235c204ac1f5085a3dcc71d84571bd2342c33183dd06de49cc04a83e901c704ac7529128818f00b46d180291bc6038c32b89770a2225244a58953123a245c43c8107197e031c6f586a11ae205b49ad8b4f01fe04842c080dd027637642d1916700e6285494a848f1b7a12d425940c7805200b46f180e3020e32fc0da8da312ee254c47e894b0e1a144432b92fb169e160406e879d28fe34ec6b8841f106a031a083cda31bc625dc4a5870d0cae07d452d8d3b07de37ac350810687df368c6f186071c76342c1ee8a9d1ae2107c00343c98cce01fc34d411183ea10b41a04071846638f42f08e3907de02740dc8f5b1116065c9958ed300560f240888070849f4624366817c805311fc5ed8029049e37ac29f8299883a35c2127c29900524be4127429988fe2f6c014824f0532) (ReplayFast.packedGroup 6 0x43f48b2d084e0b241b682ba81630e74000921f0306117423980b1082a0762058c473073a0f7c000921f0346060c0d280b115823754330841d1afe473438688f5053e2d6411d811326550a7e1ce8001243e060c23980b11baa198420e8d7f239a225448c81f707be4c9403988930cca18443cc91d5091e01dc9b08c031bbe163c4b88711053d11ce1ce83df000221f42268d7f08e618fc2998ccc88e7000443e879923ba37141ce83df243e060c3f48b5900ee073c442870d084e0642226c41d00010e76000921f030611741ce8b83082a2f942268bad08e60f749018b9288e71174000921f03060e745c184150d4a2f92226c43103ea1fa43198eb908221f4444788e5041a0ffc21382ff0591105643e8868873b4fdc56f800101622f9490f81830fd210745d6842f084e1e4a058c82310fa02c20ecc60f07be33346ea81f509dd01e67b98be480d72b8c93b8ad4800301e400094e108ba20b40ec808719961eb430886650b5219ec0e0806b0bf101e6000923700f20f7c1ec80010036538422e882d082a2e0a03cc001246e000400d866304da1844332839d03b2164c8c2922d00f207dc3e68b83220645244c38885196632e465a930b0f0231f41f38e6e80f300041ce801b00f232720ecc39d000207621cec00129c2184433285a90cf611740e0839d105a01ac7f2444b88e61c8a20ac4590f850fb63378754828f051ca0540858f5a02121e1c65d08290d361a68e0e863f11041f6427d8fc20f0a0a2c82304f902fe0a280be81370c7c04d42a78cba0a9a10fc02d186905e63e3866308624dc44d489690fe6112c33c81f50f46454c2e8893b0a32204c4d78743043e04a43868211006e0c34059938d02f2422428341cb8c16072a074c6bd01d1112e3319322882b180c2db44118866174a1e4c57124c90ef633181408743382c2d04225810e2e0a03cc00129c20894747845d00f220b2112c0011c1207667fa81d9000248da0ecc1d9153e117400094e1105a1eb420883bd044a0764092826d0cca184433d85a9157635f429983a1279a07046fc8459045e17e413582010abe382c90443bd844a117400094e1105a184420883c903b20ef41d0422588ba0004a70882d1df20892208c1d917c5089600094e1044a117441682c703b20e846ee802f1ba50e860ec8cca8437476c1d9832283b3000491b821b0002006c22e83a108222e0c1ef8cb5193a076406e88f508521b9c234878306de236474f8ff88823117400094e104360e84416801b0cca184491a8b8307be32cc64e85bd22923fe44428b51034e494a1d0c125073b0004a70826d0cca1174416839d08b6099c2d08e0b0966097413083a12a150e7630883c88437000400d812529c2117441682c7044a106c901832d01f2086a112c45d00025384416886f04490d563078955245250fc843947885af00441dd91dc85770f7c23488f511ee1c344aa8191210e458a140c0dd0a4907963a7852a815321bc10286650c2219ec2d483970382112c20a80a902b71f8c7b840fd873a2f9a078c60f03ea3c442188783205e46da054c0fd0f5e1b5a000c61108ba00041208237015220b40ad8df516ae332c21881a101e2071e0dc84c281e30d1c24791b90ade184403984eb01e2370c6fe860b1bba12dc73a94a482b71174054882d237215bc00082370482199430881c705022d640dc81e51b8a182c0d083e9068e07b4247807301e237f46ef815b096e351426a841b121e45246bf41e5a2b24b3c6ea802f1bbd071e33191b90ade19943088ccd0f4606e48ed81a107d21e0c1a381ed11aa244c24784eb085e26746598c9d1b6e480c39340a9815200020dfce3b06de31f2085c4572549032e3318321268e3282054c1a10482184433d85a90f5a16ec1f481b927ce019c71d80a88003032c000810b17c62f945d6849519b1042e065845d000220b48dc83df021637d493b8d7c82170f7c33286110cf616a4085853f1ebe452466688f5047607042348b5906de0db468c8d45226e3a0c087c68b0e09042e77186630c1e0f7c5328d7f14c621ac3978573193a1e0c215823b038248c459681830336068c39f93f120e207cc14886b1264a357403981be8003032c22e810b024a091c0008be3175a452447a81c116a22e4c01fc36f25d90006065810f1afa07dc085803f1ba6526c38688f5111e24741ef846908ba04940008246821f032c085803f08ba049412383df021e440c8a4891d11ea11a4000c36f03821eb48c184b5024a1994308867b03c61bf42c2869705ae33f46818575252a04b4000410f88ba04941238d630f5a049433286110cf6078c37e85851ad21a5c16b8cdf0aea043a01fc45d0216049401f8246821f01d4000410b8196043c0e38be315be2f3c5d68663047607dc3e69103170621945e2919711c62c24216895b0b8e142448283ff035e06c408541c7821e032c1ef81c704762cb45ab8b4503ee1f343319103229223d4442846903c616145a58b150f0207942e892dd053d071e065810f08ba091c208860f07be19943088663038e07dc3e68f5f2206452465a8a23144223d44428bc508d2322c0e88c7d0b7a32cc25e81e519720a7c3c082bb0ba207520e3c6630cca18445328c9d14c6358c0fa81ab06aa060c91887210f061e5414c83770f8a191c2d587f10e1e261c4cb8d6922c6173c3c0410b8d5e)))) (q (q (ReplayFast.packedGroup 6 0x5e401984310226017c57083e913a2273432e81f507ea112420d83972406350c58b83690e721b341a083dd035e06c40c680d52316448c4218787108a0e42019c06f0076044c32e817901fa00cc6be804d8f460252019c0fd00de00ec21881f5022619740bc86ab00be202c000845d04f62ebc5348a6700660f74670913706f644bca8180a30202199c41686c11da2076c02641019abe35946e3857f20ba445c24e911481fb01bc01d843103ea044c32e817908361aaa04ac41113121c34094947e806710c40fa8e9323163a8c23381af03621e1c3c688f311ea3cac2f88e890e1a4c8437d810100661f3c9a9403b812a332c0ec809519964fdc04a8a9f012a01bc01d880b01fa02de29f8d7c807708149099505023603fc00080290cba180404a806f0f46480c20d8d43016e2b844e68b17169a062411483690f0e1e3423488f311ea23dc795870d22e62554914948925820834978930b0e26203401d80e10ede0ca205bc0950836350c00080290cba180403787a30246036c23481ad11ea23dc47c870d122e255443a81910f8204fc09c8183031216cc388856f00e613449b289ef17ae4abc5e48bd10c2e0b6a04ac06f0002117433181110c320254095824103723f6412c83d907ba07ac63c8183037d0256088861900de1f1c33187a303b206e412c83d907ba050c04a86010f1642240df89130b9a10bc22f818313421c4457d8c7103da481c43b8933226e01cc64985b5016e320a04ac66300022d3c63c8c990c4a3364217814913520254643414380de04440ec825907ba0f640dc86190f8e198c3d1800108920eac300878b211206fc48985cd08be060c4d0871103da21dc49980730b6a123c1cb920308364a3c57b8cd301b6050c2b784cb09ee31d212cc001256200a20ecc06f1016117411b84551eca0a7a0dfc6010f1616e20d4c3dd16ee480c5bd411180de000401492b1211210bc1ee82630e5a2e4a05bc0db0996050a037c45d016e01bc9fc825880df02dc088845d00de332c095d2fb037d01be0378111016e274c4e7851d160d02de08881130cba02dc0fa828517c502de0888ccb04b206a40ec81110226384411d845b022a02bc116822f1c3a192c0d385f70b3620843b68be303120f7c05b812a83b301bc08882bb03b24ae45ad82411c3d0aee0ec81f502261974142811117c50a160c491c90c020624a004259822201bc5ab41d983b20444037825927ba332a12cc2c7160d0766088806f0bfe2d6a088c06f0226117408881d904b24fe414287ad08ae063c596428580de044422e825927f22d6212cc1d90222044c13182590f5a115c5d6818f83ea1e2c21684db0da2063c4cb838d07b2465c35183d084b3044c08881d904321d220ecc11100360864089878b00de180422e81d927f2461c1f49203072e106c0dc844916322c8c1e883dd06d21e7c0d641d9822207d433c81132406106c13189e717262e7c1ee836910321252088c11300de076412c8619073a2c1412092b902210966089826300de2b7c9fb8b82837f0a14416863b2541044664e80e39d423c02037c1bf00de038c1b781110576345c71d8d7d1ebe2f8a088c06f1be9038e03781bf03ea086409281130cba117412c847308ae038c71d8247022210b4226411192c61aaa071c65d08ae0cfc1f481f51afa345c216811107ba038c588447384b201bc0df81f50226197422e8ac51b020344216811117ce2c4406e8619020637546f0882d1bf9096603781bf022611cc90181f50432049432e845d072e4ae48c3841b1a860e2c3dc90570e1a096447a80d108d20f745ca4473837e01bc0fa81130cba480c20d8d1b1a860f749eb87b880df06fc092811308ba0ab4239806f096a0dbc25e8e3b19bd12d623981f508ba049415686190cf212f40dc84b51c76337c5308494897b117409292b9055901be0df811308e635fc0378123a406106c6ac406f822606fc30081f50f1622ac0c1845d024a0ab430c8219037212d46ea882d22b237f40e3920307d20e5c20d8b35265a01bc1c5812307ba3fac0818d06896b18043c588ab030619743b5949b11ea21c4449889908d2237c4d183d90b6a1cdc0f6851b0f9112563c583dd092a18043c588ab031a19742d38469035a23cc47a87a50f4245cc4b485b50e6e1ec436d8328892b0f7438a943908d111ce3c5865d09b63a2c37389970252165a037c469035a01bc47941bf822606a40df8ccb08e60dbc2c28d1688e70e7419f444d975e299c068441589820d6219fcbe31572034215dc36d08360b220dfc1a902260cfc1ce8415037e0cfc1ce8e3b193a31f415d84da882b044c0d492b9067d0e761f485de867f098c5c1826300020b1c0e087ad08b20cfc1b793ad17250cfe5d693ad09b61f6415dc9a307ba4aea114c8d10bb23d120d4c1a903b208a4667429f905a187a114cacb158e14720ecc1a9022611743c5882d199a18640da8237260e42ca0d6d2c70f7d06a60898df504c62f92068c3df0312197430092eb08d217640d481ad11ea23dc7a2870d22e648a4974878d041a0a9c0e784cf01a1069657d84db160d0576114861e8227000401440b1836a02c2078c823199902c622a833e800300042e0839d07be02c407881130a7e113464e4113873a02c429f83df0002487c0d18183034a11345318113047605749954113873a02c429f844d0f46) (q (ReplayFast.packedGroup 6 0x1a04012811b299a1bca038c03b08ba080c03885af024625dc4a5870d0cae040422a83e904c205040c191cd1a4e29bc0464141836a11549d685e309e20fa48f4839904c23924903907114ae1b0c89b410180e2117451b407188aa06d4000845d00e245d4325823107d207641ac407182464f7c4bb894b12d21c344a486570ce6000422e882f07d20504080807116b62c640fb91cd28fe416c3e6932707ba060c5a787f30f063bc430a91eb127a14646ea414188aa048c4bb894b0e1a06d49d687af02821aec52b913701461c720a0c1b508aa4eb42f184f107d247a41cc82610cae02346938d4320b64c9c39f850d1a7904069f1897712961c3432b860719c6346c8e6905b05a64c9c0c18101012d048e0a093df0246106c59141238836480c091921519a508166ba8d80840700ec0da800108ba050c22d83e906b216bc8ba864b046207661ab824e835300046bb4191858a0ad2046c3e908aa06d40464143800237c20a0c00108ba38ec5e08006827f25dc4a988fd12961c342718657036a036c3ce871b041a160c0c18cdf19e63572095c0db0aaa083208dc0f90cd63a42062c7c500be51ac68f407187d22cc40388233018901c65368a6f166201c467141019baa1e0c93540f18cd600a203cc66b23b501ae1c6831c80bf1f7c31c86a90c2a0684433403b80d61174000803b0496089201dc06b00be000422e803b022a03c403c81010cae138c3508b8907060f1422a90c505b24d02080c07900d6045401d8001175607dc3e88cd9085e26a447283ff05ce11548629305172103c601d806b2456017c0008b9d1732195c350403b807601ac02f800108ba2f7c27183c508aa48ac08a864b04062f948c4877501e22e4a01dc06b00be000422e8ba308b200ec3ea8873277601e41e281150eea080c078c2f9218901e6915806b80be01ac03c80f10cae25dc4a5870d02021a845cc8ad502822dea080c06b01e201e456f83f512ee254c47e894b0e1a195c080836d0f7211a40fa81a88203017c5cf40f180f2000402f8b9d15ba2e0406d836d03ea10c41a08ef70c42040203cc00100be117403c865712ee1a844a5870d01e22e6456a86450f7103c600084b080f3000422e825100be2e7456e836d04f638245d5406b80be01ac32b897712961c3403c806b12ee252c386865701e22b7c08d93510eda1dec5ea855b1705046e02f8ba302822e1a078c00108ba094402f8e0917be195c4bb894b0e1a01e2068c30928fd01e65cf8adf0e362eb202fc41b00be01ac32b86a1175901be14984de80bf000422e805f0432092c037806b010e2182037c05f00de000422e821904961f6c0358657010e2f943d6935115be101c431406f8002117410c824b00362f845f38977000e45d422b87ad175e1f1446d405f884e017a035c00117bd017e5f28b83007700042fa4033834619ac42d400180021174035803300de4fe4014865d0fd200ec03c843100be03c41648113175901e6068845d00d600cc03793f900f10346000806b24e200a2037c03b000203445a7865d00de01ac01987e901e20b245968113886207d43e8841104f61c34472850e81fb19743308dca809b197402640d180d601bc01987e9000200a432e84270e8d0136026827a80df00cc7b98b5900663dcc01d806b03ea00cc3f48001005235fc32e842d01e21aaa035c06f00d600cc334800101a2186401d8029193a07dc3e88cd9135203f4a848241196a1a6c42c94aa81fb01bc035803b193a10bc00080290cba00cc582842702250346037806b00762e0c29f8c9c80d701ac07e80d1023503f61ec845504c203f208dd27714c6299428e40d1a44601ae035880b006619a408d83df01a249a411d8e091805034608d853f00661fa401d8b2d01a20db421382c881a3298400080d10051046e03580010052197401986690fd22f1c9348adf00762eb40fb842f084e1aaa035d3f700d614fc08d803b1659046e000802900d614fc1ef81890f4600cc3f48077039e2214427870d1322064474287110e2a107489b8cde80d7202c01d811b00d62b541ec83dd03ee1f4466c842f15a226a4144845505a9046e01d80330fd203c4164836d04f62eb2089c0330fd20b243558ef70c5e040678188f281e3109c019406f806619a4037810125424f7c0784111a71201f40f44101822607dc08880330cd201bc41192a305ba04040008029024a1a0c6598b83262a06241ef83c326220a8463e860d0dbe161c26783e7196a1664896411382020444019934d193904466668101a7ee01ba04ac1890c1901be0198f73012a01ba07ecec110a21c0a051c0a3225d02566668ac315821472037cb59000200a432e803b00661fa403782c906da025438d870d11ea39745f2409594d603445d8406f800200a401d8d7f00de0dbc68c8be507be1ed4988406f97ca2afc068403b883a00ce000845d00de19dc3d1803b03ea05e4218803327f200a42d3865d00be27c44f6809501fa2eba04ac06f007605e422e803327f210c4000802900be27b44f8865d03ea1e8c20d92031a862e543ac87390d9a0d041ee81af0362063406a918b1d462c7442387870f1a1c4c3e78942806701bc01d843102f207d43d186770226169c32e8033139a274404a8b2f01fb1f44208930904f6262449d870d11ca06bc0d880b9239a51fc1ff818d05fe03ea04ac06f0076) (ReplayFast.packedGroup 6 0x7d41fa895311fa25344aa894b0e1a195c303803b0002117441a945b042600dc0dc83e915220e5c39d811302570f7468c411388d244943df8de70f160d3a082c7830f16476c01440fb883603ae026804f18fa138c645408d809a013c04640b9a406107420d804d12ee254c47e89491e56013c01d846308ca0f641ee8de718fa423c0dc8a911a31023e22e824d00362c5a046caf909c62bda026c03b0002023404780b9009a03ac07d81050cba044c6bb4105813a06e44a8802881f70004075812b011a023c05c803b009a02740dc895101f6202c22e8d211a720414319865d0932223c67d412b807602e41be804c81f705e40008d791bca1974089912f1a85013601d808d011e013c000845d049a03ac91b80fb084e01340958b2b169e1974089412b886207d4000814906da197475c8d6e809b00046908b1f009a34e207dc179000204ac6bc804d1bc903ae90180b9811a023c21881f50f4619dc01d800101d6170409f83dd145e28c468485a70cba050c66e87d10c664c244c48411022624ec44781af0362239405c821304220ffc01b80fa82870234047803b083a03aa09fc03b011a023c07584310f46013c000845d24ee118c74c825311ee069c2e5818312aa0fa40a1824d0aba04fa0a1c7fb0c3604fe20e813e81d710c40bc880b00021174689882f07ba0fa493b9129089235e2046c08d007605b40478143032e38ec3ea803b0002117404380eb0052180432e814d1a2211741b48a36829b07d495c800103b223d438682110306080c22b81b9029a33741f4842d03be44120a6c9db0372226c38a83e90aba36fa075c7d523121dec00e87ad0372115c45f867f0b5218540e985bb0332067c0ee81db029a077c1ea82911eda00ac67580eb10be05bc3c8818e832f00045a9418f89ba0f1a0b6c03b000211740b681f5031e37cc95c8e3b08ae45d46bc8d13254a1f1421683dd071a20f20c7c00102da00ec1f481b908ba050c95c8e3b08ae1eb48ba88bf07aa1f143ee829300be065c6bb842d031e118c1ee8d0883b31194234842d07ba33720cbc663000223d44b4946b1ade10b40cb416d80760fa40dc808d009e000422e8a1f19922c0c66392b91c76115c3d69175193631ec1ea87dd07ba0a4c02f8cbd0a3e3c041e781830e2a05b20cbc8f311ea238c3868969018505b62ae8cb08187136c061413f9ab647cc66e412b88ba093400d8b54811b013c000845d024a093401d813f03720fa404687d51c76115c3d681df2312206c1ea935920b2109c3ff834b07ba18ac669408d827e000401d935f0cba023422e812b1af607d40008149084e350209fc04f00021174092824d0256006c046803b1be635e421683e91c76115c78b8d1282730bb438d412b809e000422e8125049a00ec66481b907d248dc71d845718f64a941ee836f20b20ea40ef90810faa147a046c04f00021174092824d083a023204cc1031bb5023e000804f1989023622e80071992006c6f9404f8076013c047808d0132195c35093df1659023604c86570d4202349f180990cae048e3508cde811b02c4046813f147d026620e809902da25dc4a589690cae106c0959203024504ae1038653003a05b40da87c71b8215dca358783169e18540d091db0c72113c02481c682472c5c2718d4281334d6c07f86530836480c9f1897712a621e447e894b0e1a06d46ac8cd308d21e741ec857b0b0604ac30d8cf4811f013c405803b00024f7c09c808f07ba02640cb80b1138e048c52f40b1836a11549d685e309e20fa413080710161065e0008b1319ba048e1b6827a813311541f4826105f64f7c000845d0ca64d6c20e839724064aac00e882f1dde2c4c19e8099038e036c1b680bf1f7d023e22a83e904c201c409c880b036a000422e819703b20264047812327590766000927714bd023e22e8001101604e417d83e9032e10a42e0845504c24f7c04c800105f61e8c93b8cdd1656085c6b783690ebe180447b88f912aa21d43e0808f0e2a356a0cbc45507d20984038865326b610741cb92ab003a20bc777833d06924fc404c81c7222243f4023804305fa0bfc7d34139a7be11540da800107d201c4130813907ba065c9d6808d0bc6292427880b1813202c20cbc0011626334c20d8cdd26b209ea09cc80b000204e40cb930f011b11541f48261226e028c361808c832f117451b8001101604e422a83e908ba20bc894842f1aed04e61f493df08aa11749ad841d2406106c955882f163e0cf46ac911080e3065c1cc9356809f00ec038804f09c604e497d81d91c762c520ecc45b01ae25dc4a9887911fa252c38684e30cae06d43ce836d0f7215ec2c1846903e60f6411880ff0256186c71d8cf48273138c0ec81b508aa4f7c1f4826113aa2c648f4809902724eb2091c5e3024507664bb895310f223f44a5870d0cae06d43ce836d0f723bdc2bd858308d207cc21583d9046203fc090812b0c3636e2027c03b0002050c97d8b53007601c40a192fb05f6000422e80db06da0fa471d81d90b8200a41c5804f04070f7468841d9a5724632027c7d525f606d43408fb91d8a03e4736866f01e6464c021804f201207b488385e30b6645a43fe910e82831e2c37341398bc60e64091c4f101633924838409987d211540da819d032e1c7c05893f120e217cc0ed8ac8811f06d4047917900e602641c481388203))) (q (ReplayFast.packedGroup 6 0x136000800b038a1174006824b006e0f7c417908307660ec4214839f075e42cc80383f520ea40a40c393450dc247fc453826f25ca138c662400d806e002c0e2800108ba07041e281f30c92192c006865712ee252c386804d0b0a078c0ca8873003a0b3c2718a5b0b220afc1098cfd0052033c25183ec809b00344bb895311fa252c386865708ba000400581c5078a192c0f9863b08aa451c01b83df1066028c3f482cf009a2024047829b057e084423482230052060c1b3880f06b6120c76e8361052612243ab93da8147117401b8428801b1174000800b038a0f1432581c1228e00dc1ef80a30b0a078c0ca8873003a0b3c2c881a913b211a405988f5001a00a2059cceb00160f7c000846911ee48a44aa8dbf26163442046c08d00160714000845d228e331201bc427006d028e22e8001001607148a3808d801600046f8853f1aed00de00581c50002117441a8037011a092c047c00b07be420c1d783b307620e7c81490b3200e41d4370877f031206143c789790725023601b80010016071422e8195228e002c05b8df4806f000422e883505f6002c1ef81c5006e092c84183b307620e7c1d790b3200e41d4814878902f500de046800b07be3d2c215897712a623f42348367038a098c014894b12d21c344a488e30cae000422e81c1078a013c31d81f30c9608441098183019e00dc3e693470fe61e0c3a584e10f52171466188bf09120f5c148829320e209dc2548434806f0234000800b038a11740ca83c50cae25dc4a5870d03e608440c183df1e9610ac4a988fd08d20d9c1318029106a2534914860f011e045440780a3225e44dc70a86c3006d028e22e800100160714046883504c600a41ef897712a623f423483671e9610ac0ca865712961c341e281f30422060c8a3808f022a049431d804f12923cac6bf8a6507b64e6c443876d1806382c14b408fa28e0704128928b045e007436294cf023e427c09d81c1078a013c31d8e0b20e10236000845d011a002c0e2808f1ebe0654662408f8002117441a927b001607140ca824b00dd02360058001011a14fc6f8408d883606a2037cd790036326a035c1c108b21eb420a404f83760804199404d80161e0c3cc8155005100ee00583df0bca069c2c491e6806f01cc049808903aa4cac0d393428017117401d804d0cae25dc4a4894b12a6238c38688fd0172002c035947f1c76115c952838d006e0a1c439804f085a030a027c00b007600dc71d80ea806f109c01b837f0076002c22b87ad254a01344bb894b0e1a195c035947f019e07dc4b4894911c6013c000845d22ea1f1446d8cc30e961fcc665406b801600ec71d80b9009a01ac2718cde80d701344bb806b00760fa40dc800b08ae1eb41ea8293254a0e6c72580b9129625a432b800108ba21cc6a180c522e901ae213804d12ee252c32b803b07d206e400584570f5a0f5414992a50736392c22e80b912d200048ba87c500be00a4a358d7c806f002c01d8e3b009a00dc4bb895311fa01ac037808d085a260c232406f92ee252c38686570e360aa2035c04d006e013c000860700d604d454e83dd084e023a035c03703ee013c000845d049a02e40268977129625a401d9237084e04240d2905b27c631fa01bc00b007638ec035804f00021174126804d006e006c03784e30a4d01be01b81f500d602e4026897712961c3432b8b0b0f72334a01bc0b9009e2bec01b8c7080d7002c01d8e3b009e000422e824d00d6006c05c803b07d2109c67083dd22ad01ae027800b017200ec57d80371c7631c201bd3e30099002e026897712a623f44a5870d1292238c8cb86570076002c08981f500de028c980842d28fe47344ad85c708ca00dc0598183035e06c4035849902c60e341fe831d0fa6095c17f82ef14aa13b2035c04d12ee252408980a312961c3432b91cd0306254c47e842d08ca51fc09a930100de00ec00583f311c6013c000845d049a2c8c72a82ff00d6058a051c03b0016013408980a3013a0e0c8a0945b030612641d281628147002c1448113009a07d44bb8949232e028c218821d036206bc74493d5052a02e44a5870d0cae013c01d800108ba093491b80b5106600a481f906704aa1bfc8df88bb28b6084c0c680b3025226f442340b5809a044c05184310cae181c1b388dc814702e46bf406f822607d401d800b017201344bb894d262e25248cb8657009e000422e837b00de1a840bc84311d1208748979137014601cc04e8711049a109c4178b2f1abe419c09884d880df002c1bd8271007601bc02689771292044c000803b009e02e4005812b06f6252c38688e312d209c421680b5026a109c5ad412b88ba44bc04e824d0036109c6c04123874a47a2061c46505fe0c72037c09d2281002e02680b900160f7432b81230256002e089800b017201344bb895311fa1174037887309c61eec231406f884e002e05c804d0cae044c00583dd00de1a840bc8ce080df044c05c800b07ba1eec02689771292252c4b4870d11c6338c0618d1a8017013c000845d009a20bc01d81130c0e2a741f49083049a3bcc0dc80b9001625dc4a988fd129a2554a2d8463030610ac21887bb0aba358438a87c10f7a44c43cf8783040a0f5403782b4822702e4026897712923cac0278c9d19b2333207dcc810d4231c205cd203083a106c05c80fb086201344bb8949232e) (q (ReplayFast.packedGroup 6 0x10460008c5108222dc430c84138f5a06e40e3845707f9104622e808d000207141568bf9058e101e0008c2908ba1fa421483df0f5a070422c83fd08064cc44d0899d05d625543de93af0e22383489b8c0c88071e0c3c5923118bd0ff61d88e30866b0ec41d391e880470cd401143f7800231b21f1c3a107c60fdc4118619046e4f841ec9225078d0fde0008bf907c618641f983a1083a00044118427059231b41bec00108ba30a41be808c87e7090472143eda7ba2bca1f1c3a1104610741edc27b07af0f7c1e343cf88aa4eb21e3c00118da49dc61443c380022bd493b8ae88757000422e8bf9046614cc12943a1800231aa1aacc3b085235540fb8213112644bc67783e106a907a611b81e8873b44bc21443939126226446f816c87230d8445543898342071a1b0c183038d0bbe1db83b128764a4a16ec7a30c1e0b743e3878b067e0b540c4899d17de25541278ce5287d0b7661d8cad03ea19740c481ab05ba08444498ed928e50a7e5df8bbd0f8e2d94331847f02c6088c30081af05aa1c444d08933240616d45c5848f09f60a7a094c1290641066604381991946329c65287c706c1088e11182ee86fb0db475c437b80022db43698b6286ef00045ae876917e90d8e0948ecc86c304a416a435b92d24cda1a0c65f1b950cfe300878b0cb616e218ec2fb00022dcc5ba8b5d0f461f1c2188b1d07ba100c8a08b5e8553091c000842906160bfc18a8bfd183606ac1948c63063a0f7c307846925d623dc0c1895524621e0c1dc83b30f7a43243888e0305ca0aa2194c0011422062c18ec369240630420c5c3df24ba062c32d878b0c1e11a416681ad11ea23dc3d287a122e625a44aa85b505aa3aec3de86d5099e1f2c194431587be183c00087a30f8e1da42b9843117d62fd49018be906d216f423481ad17e223d43c1896923ba4cdc5f942ff87be000463782ff17f50c2e0008b7316ea2d745b093b306d2480c5af42ff835646d217cc18902f50bbe5df8bbd21122ee2176cc731336335216eccad1d5635520f4c61903d20ec49f042db80022dcc1568b5c85b31e2c08942d58cb651aa162c00115ea2bcc1628acc859b183c1ef81ab25690b163b48b4e853f1c5414f83e117650aee3c586708553000411d8c11181e4ecc5f4429f9b0a36346c582978cb61e2c3008a3c852b122c246881e803f007ca33428d89364652046c08d15e10a1e31c91fa850b18e49df427b80022dc213ac63b27f509be6d4800118c9098e6178c31043e385c61942598a5230ea0bbc17717f1095e34485e11bf9057611b815c84ab2bc4622807716e105760da815c849f30741278b6484a730b460f85730c5e189a127ced7187908ce5ff8c1d086630f2114caeb020630ca112c78b043d088e2198ba4843b088c10e83f71b61088e6558ccd085e327210ec4310866354a10acdd5042a32542178ca4840b08146eb421781f634a210ac4310866352a103cc1918a21d3c63542059aca10cc65b42039aca2f4476b8cb684031d3c6ea41e381b603845a341dd87720edc4b94027804e1d14011800d0741076e30c81db1c5e00720ddc1bb11b1076e30c87031c5e1b120ecc0db0849074e1a381bb8a6a09b20d8c6b90d8e1d8a0d7c7a30f8e0b32013c02705f106a617d854b233a1d820d3c0011dae0f8466a41a5800219843318d94833f00046d28dcb07c6329a0ccc0871959028e0c4865d0e1a4b340514197931632920c7d1e919cd06368f48cec82f71974a77893511be22644ce82150c5e51aa0bcc005200105be7808d26804b009473e416d8b4e0a9c3be863082c71e2c5dc41558dce1e2c000843d194d053630c813a8293353c3c58d548287198c98d413f868e1844332927e827706d498e41358472104a021c043272203ca098c16728f904ae5f1874f179d04a64a782f2823f19a46fe87ff09cd044e94183bc81f736bc3a78d9281d736242488d9281a3000406d80e11665032e16f828d06c503163a78fd281871d3c9bb40b9862a4e12009c1ab03ea459400986211f3102de9fc8b38816b2d6c7808b30816718cc88140a38cba169c8b9893b054e140ca0a408f80023622046c001167101be0008d52809b00046d8403b80022eea01bcefd0195003e0008caa801b110c94e812129a1002e33192628003000400581c508ba003410c824b006e0f7c026806f12ee51744a98087005223f43368469001e1e6401d8b511305003e005800d035601bc4bb894d2452003c1ef895311fa11a40fa865712961c34109813308ba00040e282190496021c3078a9d272e00dc5918b312406138c58c406f8002002c00683df0a6635dc20e804d801a000400581c508ba0864125801b03ea00dc6a1806f0cae25dc4a58087009a1c343dc8007109101be0268001001a002c0e2845d0432092c1ef8533000e01ba026c00d0002002c0e2845d0432092c00d882f011d003602680010016071422e800d04960f7c05187d5011a195c4bb894b12a61c3447e8469059e46243bd801d0166138c5108c7d06ee10741f38275193a034480c40b3801a00dc64540a3809a000422e8037000e10a2046c001001a3312026c08d0146138c4bb895311fa195c02680010016071422e800d04960f7c7a58469085602cc07d83e723d2420c1d287ff20320c2c83f40b3883a0132051c04d001a00dc005845d191e21cc29f92031905) (ReplayFast.packedGroup 6 0xf341a487610fed009e0f781e9104e2f940f781e910522f8c210841703de07a4414847b08fa11c40098bad13d227ac5cf8adf01b6109409e86110cca09b40dd8026827b07dc3e386630cee00b419285a728d606bc4cb89a10e223cac49e88772736386475880ff02422e4c5ea82bd0572154409e402780aa53340fc8027060907be10481ef1052209c238801310f6105c1468be307b20f84166419b833637d2166c2cd23d2346a166c2cd23d231fa166ced723d23382146c1ef0842105c43d8209104e11c400981b307b207641f0827f23d2346213fc27f23d231f213fced723d2337a0eccbe503b22e0a13ed1e91631083e8f48b0a841307bc308847d04fd07be23e802d082e20a44138411036605bc6fa8be3033714b4665416f9dc605bc0cd41b398da2fe46148ed716e1066e3c5927d17ca2e0c5d687a328dd05be4a782d4825f31bc5fd8ed7185504b6639837119a9046e5d2843316f900e65d784331709009630c9406802700240128013187100de20e8d52802700dc00983b3076248c4014802500120a3201bc01307660ec491880290cba00940048037083a2ce46a981f707d22eec0c4932500ea0f9c676403780260ecc1d8923100520e7c01b8025001220b408d8d55036600e4656820f08a609f41a894c0807307d401c411b83ee00e61f48b3b0cba2ef40c4932500ea2e82009c037004a00246d78823083a36c46a9803902de2eec009812c8073009400480371b5e109c69488231b6210746a988010ff21ffc53f8a830cf62ce406d80390d2e1a540f78029243e046c2e0819b03463f0c791824727e204bc7be41ef83ee1f443d18677150229f42d386010cba1c6c44788931e5618cc49e8955245220346558733287e1f0437d81e90f0e1e343598bbb12ba062414394790e2e15b46c940399a522ce406d803917763ce47c9807701f206de91a8d888197032c73841b3806e0094004882d1aaa4ae410440c9907e1c6a01cc67b0c3206cc0f381ef033a0edc2f581b7232610248ce80c900710a360b78bbb06c204b20b7c1e927f232aa01bc025001230e401b80250012198c0b780290c2219945418a7f02661a5c120823b177632ac30781f509ea060c9188783051a354c20d8d2903ca364c16b8d890b7a0bbc676428d8fd20fd488186e70852465c06782cc8297052c46c41d385ae199430884291a9216f466a838704e23afc17282df11b21c1c146417b8d7a12ca0b7c037004a0024099824127ea2eea099c087025b4fdc6554037804a002401b8695025a30e41d983b1246204cc014412d804a002461c80370d2a00943f4882d001204cc014887b071204b2099c6010f160aec5dd81e9195607d41c8412da782091a01bc025001204b461c83b3076248c401482bb006d04b6012800918720094004812d006e2ce479c80771b1248d46c980dd064e3e4a096c0250fd220b4004867b02020aec0148611167204b482c8f391aa604cc3f0841b02363e4a0a5c2e505be13a43839194825b09b482c8f39026604b43738f931fc21e0c0a588d88203002401bc415177500962388423082e108423e847b104e009401b8c6b0842105c01b8021005a108c080836102834f2466541018846062c5f14037804200b414b8c6d004200b414b878b053a10445f2818906c2518c01b817b02de29b499580e105ee359a012c82708ee11f42118471020237d4238847d08f611dc4138101084631ac21082c9082e108c0a080250c22199413681bb0796274c4e78b2f1dae2c1c2128055299a009c1fd40258842108c016818916ae071406d8f93004a3fda0a0c41708462f8c6be861903d207bc2ab8cca8203108420b8423028210d46368af108420a5c01686650c22105c614899b17f228345058eb31e7204cc08041bb8ece074c1dd81ba886b10d415d802d0c2219941e58b58886b1e8c94b802d0c22199413683cb139627245908b2d1dae2c142128055299a07e43b3802708111096a5d883687973acc79c8133025a3e4c1e58fe0828305042088b70828305045f284118c3209fa0a0c421082e10440ec8b83175a2b7c4f589e9173e036c0a0802d0c221994080c1011f2500363b6800c83b32eb456f81d9173d10460f3818303420cfc0164361835607d48e543178c66223c1b08210802710cc18b801287e70b5c014865d050d004e00983e390da00a217bc599245d0bbe17b838305de48c41d983b91d7d0e4e8819197059b4e1407f81c2850f0e4c95341939c8234a20c5c61907e500260c9800907c611740008bf927f22dc4208807b80023d7c6148a09083630649018c0d06d20b340c5807b050d1046000845d27f22dc412ec00118a23d7c61481ab07be183c20d8c19240630341b4846925d623d40c1896908063aea0c9d3f7001300241f187e908ba20b40008bf900360ab434a841280130f8c3f4845d105a0b1c20883e30fd21174416845d0fd210a403587ad08b207041fe800906ae1eb40e0845900d60ff40048817084a097403f82950325002612e807f0aca0022212c7a907360ecc1e8419388b207041ab914b032506b61ef860f000211a40d688f511ee17644b4922909b6494c143cc5f05ae3112004c1c100fe199c33d93cd277618a434a86430c8e192c3ee87df00d200249b2856b0d9e0a1c2a184a71b65105630c8e4288230f8c3f4845d082220b216dc45d05b5))))) (q (q (q (ReplayFast.packedGroup 6 0x4a6c24b8cca80c72aec6e9809d0122027c30c8a271a2e1c942568dc31996124438a84332269011e010802d003e4f240b74015804200b441388292a1202bc0b7806919964a6c6be400d884220a4413847d002a03e43b3800d1a8a37546fa8b590402493a006c829084200543b380f9082e11ec23e8471001200346be8abb157a0b240f1806319961094023885280c710cc7ca400d802a108420b882708ee11ec23e80090cf6007c006802d0c22199413681dd00c613ac31b4063a37a16a405680a71d96018c087400d9dc616c419f82d502de0624488899713422f3c56f8f2b123603dc9cd800d17a9007e080802d251a0cfa00ac421082e20a4413847708f611f40049235002a35146fa8b591afe036c00f806d17ca518c016401f8cce0414373401588fa48d423b847b00120054016923700d900563d1847d246a108420b8829104e11dc23d8471001216c409f8d7d16ae0b2406d815b003e2f8c0eb8189002a3dfa0adcb570c32076c7178ccb27a6377209fc6010cba11dc2388009067e06bc0c18711180e02b48f483a50d9104ce5d194631a4d040630c866503421c8409f406d815a19ec2d4861110de015405380630e0a3b2c1dc83b7246101665978ed7160d012e6528ed71a95009e3e685a70cb60b54012874b1e26265a012c7cd0b4e196c3c582d51dbe51444d0402383fa1402009c05920c900260048013004a30e2009c0250046004c238847d08f6209c4148021005a06dc5b884170842009c10387671dce060c02581750b3601f49e4806c804f0a742cc922d02ea05cc1ec802680db081c080806d17f50406103876700da30ac7158f1b18dd01b619f83530f9a30b2012c02300260f64004818b004a04cc34b868f047601b43ff8823083a109c694810102b632bc6528c9107c21f442668c73111e1c2c79583a523de4c820adc41d07b20f84096802903ba056a096c031085604b4091870a8203107414e83d90202286c6578c9107c219dc0fb87d118e60fcc1c182890e160b8c8c783b7074a09cc3d7921f07a60b2c14781bd0556151a080c427083a0f640808029243e0edc1f0815b8e16069c678410183ea00c4970842b111e224c8cb88df270a0a9c07f848f0a8646741f090c5025901b60118133047600940c58013001208240368ed9020207bc0fa841b1a520aec01481e51e49040676c83d9057600a443780cb8fc2056c42f406d8412008c09980250316004c004842900da2a1c080406d8012004c011818b004a04cc34b86950d1e0824065842904760f641f082bb005201b46398a1d14360742036c42910f60694036818324620d1c3908795091244bc22b885f14523adc1e6406d8f5a07d48b282110856223c13083d1079a465c0de806d270a03fc14a80e50385032e214823b0782032c080ca8507c2074467740cb88520f6408083e1057631cc0148271070e0b5c0654101885203bc1ec81010726074a080c1f50cf200a409381010f9a0522104c18b105907be1f0920318e504ce0c58023001204ca012c02327ee062c0118013001207bc012419b8f9a198c01481630b4e1804a4f946a804b0f64012819a83df09045dd417982f2084a0cdc08716f9062e011847d2792062c0e28827082e008c010802d105205bc0cd418b80460084016865d0b4e209c20b829d105211ec23e847100260f640c58e1103de2f545f18be513d22eb43c58ee312264cac0fb899705ee1e045e7418b882e008c010802d031601a6414882702de2f8a013c5e50bc6098477783d5073201a41554023804600240138c388203169c32e8189050e0844197888f112624f446f8503289e0a9a011c101004e002410480231671082620e816d858e20b2011c28d020207a401380130012008c4118bbd08520f841044023820207a4013801307b2002441687ff0ff220042138d2901b6008c34b869503822eec30783e11aa636c467681f70fa219dc15c88931132237c22a818d275a21ec2f980290cba06244d3816d091e13e40754179841a19741f14023884e34a406d81e907b2008c0148bbb07c20624106888f1e5605e46a98db119da4e3c21581231bfd05e61c584551c320cd419b81788047109c33d8611243e3a441db81a30dd6008c42942b9a6de0f8c106428d8012004c013810103d21fa441681f987b22eec15d802910f64f020dbc3d9004904060048027187204040db80270026002414681f919550a3620e8ed883f3004c0808027036e0f8400481f9084e08268978cee83f3009c08080090e3210a20dbc0270202004c00487e907c220b40db8b0d24061fa41ce41b7838a091c15d802903f2199430887e90cf6106c3f08d291d2206ec06d8f9d1e3e03ec03b81b683f31fa4214912f19d90406013800902021a5412381f904122cec57e858d104610740fa865d167a0c5c5924209804e002465581f9004e0404123800903ea0a346d78d531046109c2e08db11a5200a43198208851b10748c3882c8413036c32e928483f3009c08082470d2a1fa4209882c8203009c08041ef8c324f82013c47d08f607bc0f4802716e211c400983d9141628341f081f9181904f60e68f36804f07bc414847b08fa11c400983d9004e0f8409e8abb157a345c0fcc42504e637fa09ec013004e0f840f7882908f611f423883d903823d9c7b2822f0c96108433d82bb005a184443d81bb1d22) (ReplayFast.packedGroup 6 0x36240548d9c80ab01fc0008bbb011a00248ac801500fe023c03b80010cf636742bc80a908fe16a4308813f07b20f84676842710de015490f81c11a521c140c183b701b63b2c1b38116827f000403b841d1aa607dc0008427243e34a40c180db039e47040bc40a9831219742bc80770c1e000420e84271aa634a40fb871b05424c9444987b71e1501fe61c8b71001201fc8ac8af107be31140bb8c5880ff2dc400a807f25f20f5a03fc41d00290096004813e802b0024054807f004a00248ac816d048e538423f8bbb187205bc00a840f167505be0c482bb1b3e362c21c8cac82db02a40b1c009023d04062f188b280ff1dec12b40258202000405483a1055a2bc41d08009004a047c16d402580022fe40b18077000230a4012807f18bd058e000813fa2b2311203fc07f2371047e0be854f06ae01aa080c0a9001249ea054c6670012047c0808db1015204046d786670012456461c813f08fe0e8c43d8bbb0c2236246a985bd22063cac9c7815b8856063209fc2bb177502a60808db1020236bc00e8009027e11fca7080a9048d04fe19f8c3903122eea055c0ab16c9040633380090202047e2c58dfd0d3e17840f88246820300041fb8101146a0f1a080c10100125384123801d015104060008c6b04f60004080410f8f8e00041bd85730ed210bc61241018ed2317a07bcd97271e352a079c65b0681038e25b80cb8392212a064c5d5195503063a78cb4816f202c10e40af95be2f3c07b8bd4814f0d6c47a40a38f8e00040518b5d06ee18443328314814710c42b9830a80d30bfc5b940258c1e0f7c26d84d313421764a19400d9ebe30b2004c025000201a4004841d18d500260348009001a029a034c025000201a45b883df014631ac41183c6814700940008c29001201a45b8800d0fd220b43d693f708b2070404683fd080e100c62881ad06de16146064009804a00040348b710c1e0f7c004807317f206ac0ea922911ee118c2188c6d104631ac03d825c80d300940008a0b141a01a428e8bf880d30094000806918d6208c00693f9083a02460008c6d06fa109c60c4069801a1fa441680690fd218640128001001a317c41680a3046e158c0488c28814700343f4882d004a000462f878b0cb62fe49fc8883006b0234000842d1d4e0dbc71d8c0c804b0034012800900e636bc61c87ff1002208c6d8841d084e354c69481f70fa202bc5dd8ed71956028c014921f10f6060c1d880351b26538c44788931e5648a4990842b031a4fdca3c8b38806b003461c80251b5e208c057800900e61ffc4008db1084e34a420e8d5303ee1f445dd8ed71956028c014921f0762060c30887f90c7e0b5c01a806d167236246ce836701b615e408b40a38f46169c32e81890146364ca71888f11263cac3c088df101a3674153876d0242458407540a38312197433b80a3121e22141509325050e1edc2b78595116e3622057c00d004a36bc4118db1187210746a984271a522a0c53f85c11b461974057851d195502be0fb8ec9016e2e3c4d44025801a009461c40ab8c1e30f410f865b052e06bc1f08711226e3002044cd5700ca29d453b851c80cb08dc30c808905a90096006802500ca029e3f4816c80cb00340538bbb0fd220b43318025001201cc6a981f728c600a40328d93015e2ce40fc80dd264a421c37340658cca184400491bd001a1fa4416863f05ae0192053c00d0fd220b40128619046e158c6a9809301c6368a033d3710ac226a2012c025001a30e2012c663001a002403980c1195607d40128bbb0c1e06ac93c93d10052060c308866524620d1c390878300ce364c13c84af03ca1a6c6948247083602846a98ced268e0f8476a4067801a00945dd800900e607d493c80290c1e198c0d593d1030648c433d86110b521eb403383b30cca1c848de8a8314fe1fa416b80cb014e02ac21481d1010d0096006802500d2368a012c00d016e07d43f4878b004a364c06e949b0dce22646a989a30836085c1414025801a009495c8d52804b199c300878b03ea22ac0c18619004a1a5c3fd40c18fd2003441640bf977e1f1c04381f50cf2198c3f4822302c611fc20d87f10286169c3008d29132e2684070893d12662ed428185b5091e3d42057c23b015e002205ec3dd0b0a2d7a032c0a700ca01aa057c6110cca46f4a428279077605ec39a40ad911e05e204fc60325c2062406040358b164eac33d850b023e150c05f80f3017a179c01a409d9a9632940648d96812706d411b86650435024626d8089934224cc249406990f6042a012c6010b4e198c9a386e7132e033c71f92110049018e653800117e9011e592800115d1005657e800115c90036414882708ee11ec23e84710012105c0068c6b18da282c5068c291dc600545b88047004200b414b83e1181a266c044809323022fe2023c00d08fa20a42108c1915e2011c07c8767040e45dc6284047801a11c423e847b08ee20a44138c6d082e31ac771801516e2183c3d18677001248d4622806d005a169c32d82970f160cfc16a81af0392265c4d089371266131a00ac417185228342108c19141631ac3818bf91d9210cc0fe89a911ca25a41ff82d505ce00b433281bb23b60ee4402400d882e20a4413847708fa11c4004800d004200b400a8df51afe3c04a318183180e2f9200ac021005a209c14e8829002a011c6be806317c6)) (q (ReplayFast.packedGroup 6 0x1d9c07d8fd2814f04940078009083a106c6298083840e03e4164807b8ece477a00ac00f002a09ec20d800118da000462887c700020f7c60c80a71d35005600a8001083a316c5b9950505fd005620e800f000231b46288c6b0f8e020c255400f815a3dcc03d800f03ea02b400086670012005430c86990ade37f40b092a122b219ec0468d891b3a36bc305866303721eb493d84c902a6354c447892b132e190c3e2810507d2520c7b687f5019e0f4c3a5828510f6123c2da8028801f002400a81610cce187c007807a815b002400a86191bfa058403d80011b3a199c950808d0c3e003c0fa86990ade02fc213841d1a52087406d8e75015902fe0008db10f4636bc08293d30226064a03dc009002a058461c807b1ee601ec3338009002a186434c856f1bfa058495080bf019602346358c2918b2042c3e681fd085a040c1c68e470441032e03d866700120054950861f1da205848c340bf80120054333861f17f101ee03d841d0012005433392a10c3e02460488bf880f7199c00480150c3237f430f816125422fe403d841b18da1e8c0468c2927a6316203dcbf918da009e218808d18d630641b6840c802b01ec0048015020e17ec2f1949d047609142cc91b90cce009c7b98009002a16648dc8107017e00a42d3807b293a0914333823b0bc617ec013841d00022e945be865d084e0d942f08bbf02361f443d181f50cf200048dc866722b24e3c4c48633135203fc44788e51276457c10983ff0a062edc06783030a8a154c8e190dc817f01ec5b84027804e00045be8bbd017e22cc2148ba501de066a05fc001177a02fc14f402796ba2d945b68b730f16196c7168b75116610a45b180ef004d01ee03d8009002a16648dc80cb00523dcc000841d00125274122823b001e01fc1b0807307b20f8409640cb802a01ec20e80090b3246e409f847f0b4e3dcca4e823b048a2fbc0d5867922b230bc60e81070bf608cc61e8a330f461f4444f88a5127226c425b8815019630ca09fc3df111a04fa080cbef06ee2ff2065c76d04ad01ee0048015293a08ec12285992372040403d847f00524474031407b802a0024a4e8245020210a407785990196041c2fd823b0cce01ec15d8bef004e307203dc0cb00f6000400a8009027f527411d8bf8820304fc00480150202041a09fc0cb00120054a4e823b048a16648dc9159014610a408b813988fe0aec055411787be0eaa051c0092372106c08b847f0052028c63141178f16045c093813905ba30f209cc78b024e028c1948c1a822f0aec5f780a317f9032e0048015293a091402a40b5987602a67af8c2a80db316c0008d9e80ab0e846d74025995a00045fd401988ae1bda00bd0dd0606440200ac009002a00946fe85e3288e009400a80091bfa17848af86670b161a7c211823d0bba46e4285825722b2105c2108055002e006410587770cfa1f9c78681b10a4101560a38a5c804b009402a8ade804b0154012801500da02a400494e108de0074437800913d21bda054c423082e10845f1800929c208f40ec406d802a01b46e68025005a197402a800922b2108c20b8421013e1e2c5cf80db0dce2eb204fcbc917ae2e145d782c90af21c6c380888e80db009400a802d00aa002421184170842027c00491590cba02a43c58b8303ea01b2054cbe7175e2f245eb82c9170a00e40fb857901b639d4942409f8cce08f434e85e517c6110c016878b047a08ac0f9806d97ca2e7c06d814280ab005402a80a900da007400494e108de21bc4e486f680db0054054805500da0024a70846f10de007454c86f680db01b400a80a900aa009400e8663001253842378dcd22b2105c210886f013e07d40d5817f285a357409c8d2a813f288437b406d802a108c6ee8015015201546e6802500125384211847908ea456420b842100da027c164818301b614dc91882b707723afc1b58d168153005402a8825002a009402a80a9005a373400491590576169c3078b4d16822c1c33a84b703ea049c1b081ab25c21ecc2ed40a9884602a401682bb1bb902a601681891b9a199c054843b0576108404fc2c901b608344479197013d02a60168dcd0312117420b84210832036c106888f1126465c46f927d013f35f429c8cca80ff07d40d5809e80ab0054211802500aa005403f800929c208f420b80a91bbe35a44cd8cb8815337846b58ed7197501fe01684171bba062432e81bf28c635b202ac0150cce00248ac805500fe02a4a708611047a11d423785bd082e21ec13e8059160a02cc10740a9802a01540168189082e02d419f8b5680ff00245a08b43082e2c9ca318ed7005a2bfc11e94e080ab005403f817f00aa00b400494e108de11d411e86110cce33342de841710f609fa02ac57900ee12dc004805511262484970862d03ee156407f80a9082e05fc64e40a9847a102a03fc00922b201fca70823d1b863714659899b082e357203fc00922b200b420b807f25c207dc6ae407f9126237c93e8dc280ab062430793172452237c96f81cf0f6e0a92012cb71002a108c00a802500aa2bc462c8dcd02fe2fe202ac015004a31ac0048055082e06ca02ac23d29c200b462c8675096e1e2c32d85a70c1e31b43d1833f052e032c19040158cce002400a80550b1637f434f83190bc207c202ac07f00022eec03f80010012015412394e108fe00548ac8001011a) (q (ReplayFast.packedGroup 6 0x3f047e38fad014a1b9c7ea83bb0f360d1c7c384af007a0d3c0e68f268113049407c80891f8e02943738d67192a044c68e4089824a036c1968c1317363b5c69a4083801e049400a80090072538421080f90cca077420b807508de108c23c8475047a184416480db01120814164800f024a03e40048fc71f5a3efc05282fd0fae020c04d8fb6811311b43f7807d8dda513203ac015001200e4a708423047a2c3c092800f082e108407c807500fa027404440a5a3721e0c3db88d9246209a47e8409d824a037c6098b611836266c5f5407d825e2dca03acb6918aa314c5f9899b1841019e8038807216500e60078125001200e400a842101f20fc403e802d00ce1e2c1218df7013a037403a811d098a04c204ec12501f2090c00f85411a69007e1f88243003d01f6007801500720024944864f005a019c03e8125084203e43c582431bee01d40528129023901f662a928d037d019e00a803900fa090c0048125001e1084033407d802a01f401c4083824a03e416480df1fa901f66fb800f0012314c092842101f20b2406f8df7011100e600a842300fa020c06e8029002a04940078417084203e401c809d0f1601d4099409d88422f9c05682c88073003c0928083002a108407c807d01ba00a407e845d013a003c0928015084203e420b8009059202b47d08009047a11bc01c8fca815b003c092842101f200240c48f871f420eec1db83b108f23f547d68fc71f7e1edc17e87d71fa23edc372944c81070054016808300fa029600a8125001e108463780f918361e2c03a4083802a00b403e80150cb21174092800f0012108407c8083013b1f1c3c587f1134224cc17980750832047203ac00f0012037c03a4083824a020a044c767040e3f4a03ec0150846009c0078dcb00fa375c15d8bd280fb009c0078dcb002a01f410c87a3001e105c101878b057651bc5d4407d801e009c07e8dcb002a003c20b807d16fe3254a318cb680fb003c092842101f2002411e807d052e1e2c0df83d9001606242158b9b1c6a12049a48fd5067a4e5203ec12500cf03e42a082c8804f003c6284015804e36c400a80670b8200540048067004e0494007841d084e34a407c861906ea15bc92192ef0cd2049404480fd01a20274052807d03ea526c44786331a9e3524248873103720fa47e68183271207b203ec19700f902962c78cab005e07d41a18d4c81131e8c0928c31183a087c47f80df2532262431983e90bae08a4486892b1f8e4b3c9818c2e80cf005400480672372199430c800f00f706841a38721095e18640e34067801e005401380b700ce032c0e280ef00f6022406e810280f7037400780fd1aaa362c1af857f00f632b47648461135d01ee004800f02ba04440f484851f99019e0078125004e106c694807b01a2002400a80f9016e029403380ad03ea067ca4d889311324c5c4d182271b16264c6c74067818e04442158fcd00ce0d7a052cd951b961f1c03280a4816f003c00a8027016e032c07780dd038a015407b810382aa354a07bc009001e057411b81e9090a3e82077cd4b1b2a372c3e8832b00ca0852065cc31183a30ec10f86590fa208941908065132e18cc5f740b7804e005420d807b001e049420d8d2901a2002407c8fa1046e067c05280ad005e07d4a4d88991346089c6cf8691113a0d5c35340ad9a52003c0048cad09ca01d2052cd9505b2329203dc00f024a002407c8d29186230ec06f822500eb1d3c7ea8fd30dea474a013c3f7002a01d42e0801500ea1e8c00494e1046e1994007807b00aa197c01380b70ef2476a048c00117f1009e00081250836009c5fc407d9f9a01f49c481c680eb0004636801500ea1074092800925de0004048407b8002314203ac001002a003c03a8c5f0cb20054000861900aa1e2c0df82971c5a060c1ec813b17f101d6000861918a6372c079878b037e0a5c716818307b204ec5f9401580f62eec03a807b002a04940078009014a091c0258427024a34a407c80df1f41012e0258dd4814b01d4213807b1b62003c09280f900f634a400a80750012029406f80ad017f46e490f87990746068c46c8fd51f8e3bfca3240ad8012003c09280f91a52037c23f8d53015a02fc6178189099a3e1c447889307620e9c7959229271e51e40ad40bf80ee124479393891f9902b66a987d10cb20024007812501f234a406f8e330cd24b3c61c84cd03ee223c3c08d9c814b003c09280f900f634a40048c3101a2029423f83a310f63f1c22a83e1031d029603d800f186200546a581f71a52049406880f9001206249708f87111e224c1d883a71e5648a407b9479017d01d603d8db100ea0054214807b001202940568d57027246e4332856f1aa6362403b8c3901ba1b9c3a9890f110a072a056c125001e00246aa8c3b1b16198406e81f7067601dc2bf949b08fe224c308866506aa4c5c914827926f6072c1dd8fd4814b01546a981392372163c61c82811b3901d600a807b024a003c0048c311b2a352c15d847f0c22199488183a310f63cac07b842b031e0f348f483e100ea0a440528f6a80f709ec1eb8015802a2eec00a8db1001e049420d80f9002a34a405687e90012032c3a7807a81971f1c007812501f234a40048c310576034423f8753074621ec4d48fc726e20f8405fc42b031d02b600a8125001e002420e841b1876365469480f901ba) (ReplayFast.packedGroup 6 0xbc12092a302d2059403487251776362467691f9009900be0048023003e00a4a7086650c2246e40208219001e01ec123401f801a3dcc00f804127f200e40208023001e01543c5802f03ea000404680eb293645b49c0402f8046010400680090002023401786bf1b3900e60118001001e364a00fc023008207d410c800d001e002400f87e90cd2109c22882c9009600045da814f0061007e01180410002003400780090072019410c8001177a0624018801f085611443d684d680cb1e2c0938bba809b0f8427f404b80022eec075804c8083008c0008093195500f6164878b0b62000420c811d05e6237c4ce9347190602245cc403983ea00046ca9279176900d61808f80804f038433082fb004e1e2c01a8adb178615fc01c4035879200bc56b4027813e2b82011c00d001e002404a8023004e19a42118145290e1a7c043923a804f0024011803529465384013800d001e00f420b8421005a081c635804b080a0102025c78b188a316461484910a0a15c43e6804a807b008c01a8087012900d60078035084200240118064806b30e40118095007a00d400d80a2807b009c0078009082e106c07c803d0046025400d80a6811f1ad45b840238136008c1228241011e10a4006800906fe02748dc86110cca21ec1d1815f0b26007422b9109079a098437b834b0dda231c390409d812a009c006800f00120272051cc3b01522dca04ec7ad08ae442440d876d0ef618e4951809d016a02b405140238166008c00680090c6902de3bd91088047009c6358243082e025410c865f16e230a457887cd004502ce04a8219048e023c61c803598d6009c32f8095001a1eb40dc845707fa100c01a8c28807b00f457540a7814e2bca056c839013a3d7c6128159184502963c590e481470894131409d96e62db45b5815916cd026e7b9800c812b2fe4049c1630019023e004927b001902260fa809480472fe462c80231851020e0fa80b880eb04ac7e9401f8002009400f8d8a80cb1d9c10390ac8097197c4c68522807b34a43b380fb23bd00ee06f80c480730384061401f83ea183200ac1f700710036006801f084e1fa4164841d08460054007800900b2012c070803b005246e4a70815f007900ee33492a3254200ec07081890e62023a025c669254200045da93f700950166211808c807b003c00480be80731244026401f801e002400f8039007a108412288811be901360c485ef054d00f601c804d001900e600f800d001200e41228021005a00f414b878b07b2492c005403d801e003400f8039004200b412280090e52108420b803d07e2059c6e994971b8500f61648021005a1ca401e80e11b861dcc5f1403da7ee080a01cc01f001a003c0048039007a016412094e100510166000800f001200a48dc94e10cca07741d1856f0b3608ec0b2815f02d20ac402c8065083601a41768b8a80d33afc0a540659a521d9c3a787d71d2d0166000870b19cd00f63e381a5000216c4300833f052e1e2ca3581af03120f6400589a10e2224cc2da848f007a090403294a3033100f62158001176a0bcc5d992b30c2e166c08d939f09ed00e600680011b5d007e0068015001e00e420b8421003e2d6c5988b2300a62d2200fc00f001a00e421080f9082e0054004801f00d22d3ca7083a3161e08f402c803d01c2304c0598af880b301645704069801a002400780150072105c00f8661084201a43e3833f28d6060c0c489a1112e301c56a84cd15a501a600a8b56803f2d1c594801f169e538411e80b31601007e594801f28c62b6201cc0150119003600a800f001200e40068423082e108463580690e520914010807480fb1f349e782f280eb117410f807518aa30b460d8363189101d622e821f0f1603cc3e38321052e265c1ec8f2b24964c82034caed15ca2bd45738ae908d63b32006c069007200540078009001a46e4a7086110cca01d40b281690b3630e400492a10fd201f41548117063901d65768ae515ea2bac123865f058238b2006c06900720054006807527f22fe203acae515ea2bac60a8b4e801b01a43f48039020201d4043808300fa043c0068b7481072d9461e82dd043d01f620d87e90616028c349868d02ca05a4154406980720054004806900fa19a4950808c80fb2bcc9fc802480d300e4034841d07b6093c5f7406980d230ea03ac039002a00245728af515d6091c56680830862490c7af841d0c2e094a01cc015001e002403a91b929c21844332809303ba0e8c11d823d15da2bac56683df0786436420e841b00720eb45738fc70e9e0c0c899807d21f901d600a800f001201d4079808908ba105c210821f01360fc4735815d03d205340a88183037e2bd204dc23d002a003c004809b0e5238443c5809d014a30b46248f6f129e4e2a052c78b0642268449982f3188902763c586010b4e31545b48c3f189619dc3d181bf052e038c190409b8c02003c0048aed15ea03e457381af052e1d3c38883d9214e3e84856809b0de1022603a80150012022473580c702ba07a4215815105862bd2044c0750fd200549fb8083858a2baa03ac015010601d42118c6a810700249778e6b02ba0dcc0f44075802a00e49fb8aeb159a0f7c1e14039802a10741f6401580ea0054004803929c211d411e8b0f024a003c20b842101f2020c04480dd007b21ec332800f03ba002430891b90b62)))) (q (q (ReplayFast.packedGroup 6 0x11d482d802d04c2010437b40278cc604ac010c80329e500560048bde801b000c006801480330ee41db83a510ad005600a847d0282009c00a8889129a48a44a5870d08ee11f41c284450c12195c0fa81ab26fe4b8452d821301fe00b4067880f02d601cc0ea8385088a10841f08019006a345a00cc76719fe048c4294015870a111420b8043003a005429883b1075e006401094a10059008621087670a620ec4010800f0d95006642a885304be099435b86f6802b1114021801d004e182432b84170472006464f8a25197607dc37b83951112005465b401983ea11140218385004e51740168475003a111421087ad04c200640f0804110361d9c31c81dd00760d2c04283cd0bca0e9c390403b8c1217b418283e102ae33fc1ca8d04806b11142108417008247a401a839b05310036001803b001901161f285308087046449240418f3619ac00784a3074e3bbc8ea403b8072105c22e880b070a00ec23e8041092e3272020d4f3129a48a44a5896911961c343048663024a07d496d81ab26fe24b410980ff030a033c06a816b00e6075421b83e111da23ac8d088d7119a0e3c01e87f305061f2c97282f106f20c4201ec0cf0e960c3442983a520ad00ee1c284450072105c01d805d193900eea79894b12d21c3433181f5125a084c00987f30f8a4d3a009c0cf08421d2c186830f21c60ee40094039a9e6252c4b4870d1292238c331842103ee4c9c3e69483131e1e0c3f9830703060c34200844b071a0efc1c28013889600e423e8eb3027a27dc0094039a222446c0e689f71ec5003620b80091aee014c20b8009001a35da01ac7ad05120c4c9a0400d801a000a010c4450a6200e41d8800e801b07dc0049279005a003416b8021019e039c0769483112625549148ab1155e36fc9858d11233e1ab2010c03508ee11ec23e847103ee49e4016866b05ae16a43e68009007636fc23b847b08fa11c43318421082e19fc00493c9198a00843f98997134226748cb82eb12aa4e1498580ff1a224d04862881729d5008621084170e960c3442981a90042469201dc7cd0cc61b9ca418f931f1e1edc44c8f9b13461c943f98123017500d60fb9279005a00d47d083850a62419c1d78309205100e62b4801d0ded00d60048aaf156219ac23a846f0dee128c3cd91d50b8a0e9c777400d8012373a001c421082e0024001800d1a8600c45ce8b99008a2b4a018c0091a7e182459082d31a45003600680030cc2105c004803117c22b845d786070b0243442664031805e00240298baa805f53cc2b0894a801b00bc0068b56805f000c20b800d004e16042a68d7c804f00246f7400d8842000c288876701c203e4004874f001a3e72011c613093d00564a5870d04220afc0c1802d001f19ac78c40038842105c00480150006350c5cf8b211a4634fca7982bb264e252c4a6802d0e1a4c5c91482d70cd6263c69581830dd1000e0078015082e00240018bdf15be2eb44bb865707d5000e0048421082e000c5ab8b2d16a625dca31860f0cc64c9c0fb87cd12962534016870d12d24c5c16b866b0426263c3f98b3f019e1d2c002830d1ca24674225848f0a923acc2b781cd1d5d000e0048417000635f46f7854d0af6160c6ee835d1b85000e001801f8cc6036c20b82f929e600b44a5894d05ae19ac00f40038cc6036c0048421082e35dc3e694630e3600b4447889311320b5c3359197262e48a44d18dbf00ee1eb4001847b0dce1fcc0e5874b000a15bc8ce834d0a92010c09b40038006078466280992709008619a8b5123d23fcc2f283a9031247ac016401f8e1a4c5c91494830f7208346ae862f03061fb200ac421082e00241518dd31a62373c5a284bf1ac5003e004800d849211f408f4009803e0034412802f003e108420b8023004e003c0048245001a00c4010802d01fa1ca46e6803d002a2f8c66580891b8500563c5874f006a049c64e8015196500d63c58bad00fa2f1a018c3f10a6100be00f8027001209140068641003e008c0138021005a00346e6800f196a2f3c2078dd2804f003400f8825001a007c00489270012003405b80270012003400f94e108ea11bc210887b001e03e433291b90b42382c00e81e11dda1eb413083d1079a191c325919f06960332013c01f004600b4006800f0012105c210802f004e00d40188040806b00240078023001a007c6e680f90ece00e401e403181fa00c40c4808308560142013c02f001e008c00f842101f21d9c20b802d001a37340048027006a2e14567803b16f10106011801f082e00b40068dcd006b332ca318c9c804f00bc007801f08421d9c20b8023005a00346e68009006a0104013803c8083003c2d0802303ea03e400f802d00124b8444988df07f20a9a01ac02303ea00bc007801f084203e43b38001098a00d4020841914b6225448c80af17c501063b3811d01c204ac7ce403981c201d201ac617098a008c0fa800f003e108407c802d001a00240188361031201fc970842b07b201cc447889311be0a9c2478039103620742f485f30f5613e427e80350d1a120408e82d106721baa01ac01f0842105c0118001001219eca4394eb08f2106418280e1076e00d201cc02303ea19e400f802d0b4e003c07e80090f8a24f428a85171fa500be00f800f004600b45e782bb1ba5007e0048023003e00a4a7091b90746199400781dd0002) (q (ReplayFast.packedGroup 6 0x8c4367833d069203a2023c04d01ae007422d80f50caa181c00180151a52106c00494411296245c4b48051008e35340298d4f00b736d4a3540538006296460e800900a61e6c41a86f680a7068430a82b523d6123c9b08d4a80a3181ca20894b12d2245c4a4891d11c6116c02680f501ae06d432a8003002a34a400487cd1ede51ac01087830f0a1e243a5805b13fa087c57589fb186618540d091db056a15ec8f586390c76123c618879704624abc3a6851901fe014ca6b80d901a6156402884b9097607fc9a9405b8caa25a47b787830f9a1c3422d80f5036a000c00481f7131e520c0848183019e185415a85ab0b921e5c118805300a3014412d825f0661014e1a288351039014606b801d036a116c661818127e609dc254833105ea4962026c003008700240ca403d800600240ca8006803708b411785e50b91001e003803d000200545f5841b17da1f3400d80030086002493087830f16018c025d23d23b5001e0018015007a010ca79894b12d2006c32a80010012001c3d681b907d238ec8ba845707a218e43e283a923b60b546128c0907ba1d0200dc003007a005402180910566006a021c0010096006c02180010096002460b824d0836309c0fe842d0f5a06e41f48e3b08ae0ff42ae8c0b18860f7430587151809012e0048bf680870024125801a807b012c0218015000634a401e837f083600243d681b907d245d422b88bf07aa0f4431c87c505220ea41cc91db0caa53cc010926112921d2c3c5814909ca238c53b81fd01ca330a025c043002a000c694800929e625349148955007a003420d8c9117de4c9c27281f716fa45d436e85e50c262d440264043807a00540018d29083600246548d51001a07f400180151a52002461b8663083635443e68a7b14f20dfc3d681b907d245d422b83fd0aba0f541e886390c964d946c3829105260ea48ed80e524363684a3589971342238c4998cc305e61d746c8403d802a000c6948009007a53cc4a589690caa093420d91750f8a008493082d50f0611fc0258c91183a07d4021404b8006002401e94f3129625a48ba87c505aa11fc93087830caa0084126804b17de07dc021404d99464c2c639404b800653cc4a58969001245d43e282d508fe49843c18655004207f4021c003001245d43e286550ce620d474080b7127640d484f8e070a260b5c6c9403d8006002413740338caa0014010401580060bec2148009000d003610c86ee80071084001800d1a86005401940238f061e2c01e40158842105c00a8d2320b64c9c0168105246e18e423e8eea801b008c0068c6a8047000c011823f001a0fc42208623063e1eb40dc83fd0c820e9471c847b0e4a3dec68b4023801a000c22082af0372008c66582350ea1008e20b800d0046012c001831f074a06e43d6844107fa0fc45a88042809707d432b883b165d010e0dc8657008611f44bb81eb1296186c38687250e362c5c23d8f7a8087078405b876d16ae02046ee4023801237bc006c023082e30a43e680230006003432a926100421e0c3c5874f005a01e4628400d8046003201ec0790059008e01e8003082e008c021844719390116331853d29e5010e11a8c9c807b07d43318003008608fc011804512ee252c386896904260c7c91b8641071a00b423d803d0e6d011620b80091aed010e0fa86630006105c021897712961c343dc892d03062cb44bb894b0ac2416c993802d0f0649ac5a24043882e00246bb802380060c7c1d283a7075206e41f884211c76008c19186410ff600b423d861b0f161c9483290270dce325c852402388f211f422287cd0cc60fc418f82af04c2078477583a9074a0e6c149834b0c72017c082802d1cb61d2c3fa87090149000e00180230067108460c40278f061e2c019802c8047000c635800316e2000c01180268077184c2504027882e30a2011c7cd004e000c006865529e64984010894d0f061e2c3a79317245200b46288a0b141a2fe416b866b006a008c1744035988a2bc412a85830395009e0018b71000631ac00184171852009c00187cd001a195493080210f161d3c0168c5114160f9416b8385188a00d44438c0c806b11148f486ad05120cd401a83a9074a179416f82e129ce170a013c00318d6000c20b8c290432002412480030f9a07f40d58421082e003432a94f3004225244a68005232e48a457887ad1dca38341a68c590afa3032006c00918c9000e006800308422e7a011c1a310b5000e001800d0842350c01184210012009c21084170076125c641403b88420aec016888912961c3433187cd131e00840c1803b2792322a01dc445084211f411c8a19142e388437b800f1909009e24b8c888047003400181ab03ea10846a18663001211141c280150c1222249bf89491296253407f870d2452203c49682bf0426060c0c38185005a033c011847d08ee05c40b5807303aa0f8466980a1088a203c004857d006a1672011c6791a860494021801d0dee1e6c00780230ece16746e4913f1e1e44f43f5893d090e1464520805b1a59005621080091a7d003600a800d17c500560068003004e11f400a93c917050056013800d002a07d423b847b08fa11c4331841729e6252c38685610426033c5d68bcf0f9a416c010802d0e9600644294015801a0052013c003008a003420b8bad0006003400a846f008600743e6802708de) (ReplayFast.packedGroup 6 0x12949d58056800f07dc00286810cae000c21184271a5210740048115002622244a5870d099a084c1088011019e060c2d487990cda479c24185e30bca12240038a7f1b62364c3ea845b110e12941f78ced22aa53ac1c1828a800f000c336879923ce17942f1853b0b5204543408423084e34a420e80091b1a29c46c187d508b645a4007801b07de0ccc20f94eb053209d43d381690b3d00160018423083a354c32b80030846109c6948005002622244a5870d0e360232002c1f70012000c211880b1066195c2138d29000e1314302868712961c3426682130422060c00980110f3219b424191e70bc2178c2f280cf022a000c21184271a5200241e293c9079e192432591a510120a6c00281690ace18f400b400783ee195c0018423084e34a4003888912961c3426682110022060c29d8d88800f195c4ef89dd17660c6c4bb842b1296022c38684cd176900163b8884d1061000e00480051bde001c0048003000a37c2003c005001209bc00380050012105c2108cc51aee34fc6328433003e2f7c764800b1352008c4b48018803f002420b8d7713363312003c005001209bc00381b5000600241f882351056110c926852f0902048419e801d04c233dc1ea40199d9a373a003c009000a09bc3e380050012105c2108ab11aee2abc69f8c6517be198c0fb849716a6036c3dc889308860aec5e286e7005a373c3c1802705ae0f940e08dbf0dc60ed42f18d11066a47aa002c007000a0152003c005000637d40038417000a31ac6be93011995001e00381b5046a00142108d43082e31ac55e8abb1afa110c924924d084a04845ab819d0702269448f4007800a105c0018c6b1bea35f432b8007132a332a003c00518d6195c5f184171afa10846a1888912961c3424b871b16ad001602387c70caa000c002800711d20084a6f926112923cac00c821d0836007c3c5800100520414694866b01f500661f4842b04c21e2c3c181c5003200bc0008c2918be106c1cb81a1056a480c448401980e21e2c3c18043150630e46d181050c2a068415a863b038e012439f4007800a011c3e386550006002420b84211056001c00c8d23004249843a780231ac500663e38655132a00f4010926100460302003c421082e06e41f4843f009608d411784811a460cdc0194005800a001c00c841b00de30a200cc0050026011c304944112961c344a48f2b001210a48a38019003f30e48478bf8803300046948cab001a0ef459c4007800a004c02386092882252c38687c7004a1e0c001865507ea10a435088e9000e10ac0648c39002600240e083c50b92178c30993ad18823622009c27b177500160238655082e10841f2801918522eb4691888912961c344b485611cfe358c026801f165a001464e81f5125a084c1c28012800b070421f82390009007e2108417003e348a00cc421008e1f1c32a8995003200f45fc8b83004200e4060801f160900660238417084201341f287c70caa10fc01a8c19173e293452586070042537c930878b0f0a00fc4a4802d1e56125c9cd80310e5634c436c84f305ae006402086f90df61c7486f4035887e0704023804d07ca1f1c32a80450c125104012894b129a25a498b92291cfe3b34002823908f21e2c016805118a219ac16b803480a318248ae8013007d00161178005066e1202022c3e5087e098432a8b7113d607dc0109261008a04ac013813515bd013600180091055012e0dc83e9087e08d41308481045e48dc19b802d24de0e9c1d481e700ce018424480492301001e00380aa808f000c6368003000236c420b8d7f03ee10846a2804516b200e45f2823f246e416c6f540438caa1a8201fd267288100f660c9301191500be6d88bbb1aa630e430387c7083634a401780251b261e2c07881048077000460c8369181900ae8a28096804b195442040079112252c38680071b4500568aa802b021a09441354011812e001e0fb82be8007000c0048011000e00546d5800118cd00560088007000600546a180250836002401d800118563d7c2168b7308ae38ec8ba92a5181e18e41d483dd23b63d54630403b8022001c0018dae8023002400880010076319c01d80110002116c0018009140a06540da80f515de0fa471d917500d64a94605864b0fba0a4c1d483dd06de08c402f833d18ba1e2c887403b8022000c01d800108b6010c06b80f500da2bcc2bd951d12a623f471d8c0f04b24bb201dc65500220004001800929e6252c4b4804d007a4ae401d805b184900ee0d086150b52035c00e845b036a000433f89f907d201ac3d692a50dc63db41d4803a807b116c02680f529e6254c47e894b12d2195400880011ede136c3c1803d169e38ec01f8c08807b000c004804a8023000c02380091b560054694841b1aa230dc0088da10f1618740018047001200546948c37083635440fb8dab08b600f407a8b3714f629e4a4d80511b21004600180470012116c6d5803d01ea2cdc06b8d9b036a0054694841b1aa21f3461b81f70cc600446c8949b01ba225437389190f060642008c1a10c2a0024335801123d616fc6c387830766123c3058579096e1fc40f689a100e6245426a404780060054694841b08b60024303804718762a1c5428d550cae07dc02680d701ea01b459d857b0d0a252c386949b1b2a01460da845b07d245d41ac80710c961f743ef82930522))) (q (ReplayFast.packedGroup 4 0x10746148003083a0014006800f11e6465c00888fb239e002c22b800680230004047400f801a001423183df04f500360058005085610b4006800f08d223ec8e78007801600140008ba717f2000c3ea91890ef600743d6881b0ffa0b3c2118009009e07040358007117e164414880150952120a007c003084e00ec2c28090801b0f7c00080bd16b9002e002800100061074614800504f614fc1fb4007838211541fe40058006108c61c8003084610746a981f70cae001c0018423084e34a400580d104261c344a580f9000a00241268fa1228a22243fe88010212476c009400b8a22001c32b80030846109c694808d0e36247c3868e0712960b5c01540078006108c20e8d530016000c00385c10846109c6948d931b4624bc266400b8006001c2e08511012e451400581f70cae252c3868213019e108c2138d2900061f5416781b907d21eb442f918908ae077c1e883d50eb6168a005c003000a108c65593011b61001e00180050012108c0068caa800b000c2118037000e07dc00280030b82195c21184271a5204248a2894b0e1a1c6c02c8002800f4f7c002c003084610746a980050cae000c21184271a5200240fb800704a2004c444894b0e1a1c6c2668213042226fc4e08b3d1666004406781830fca099c259866f0f3214ec20f85a503f6) (q (ReplayFast.packedGroup 2 0xc211826e8003000c0028001083a30a40058003000e17040028001084e003462f85fd0ca2237471d803a801b002c3d6800707d206e400187d5000a0004213842b085a4a94408881b07aa0e941a587ff183228345fc80b103be30341ee85ec8017000c00385c1000a00041fb93b118bd001e00280010006) (ReplayFast.packedGroup 0 0x90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39271 : (runProg 6 (evenMask 217) (s39271,get4 s39271 0) p39271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h56 h60 h64 h78 h87 h90 h91 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u94 Z3200 94),(R Z7184 u16 16),(R u1 Z3 1)⟩,⟨(R u109 Z657 109),(R Z4160 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1491 u30 30),(R Z5078 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5984,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨Z164,Z3418,(R Z7360 u16 16),Z164⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4575 u56 56) u120 120),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1676,Z5207,Z1676,Z1676⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6289 u16 16) u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z302,Z3632,(R Z7622 u64 64),Z302⟩,⟨Z1099,Z4776,Z1099,Z1099⟩,⟨Z1889,Z5398,Z1889,Z1889⟩,⟨(R u113 Z2602 113),Z6636,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z455,Z3849,Z455,Z455⟩,⟨(R u87 Z1232 87),Z4932,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2064,Z5752,Z2064,Z2064⟩,⟨Z2942,Z6904,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3263,(R Z7302 u16 16),(R u65 Z25 65)⟩,⟨(R Z749 u16 16),(R (R Z4238 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u94 (R u90 Z1556 90) 94),(R Z5140 u78 78),(R u94 (R u90 Z1556 90) 94),(R u94 (R u90 Z1556 90) 94)⟩,⟨(R u45 Z2300 45),Z6064,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z186,Z3464,(R Z7388 u16 16),Z186⟩,⟨Z995,Z4676,Z995,Z995⟩,⟨Z1772,Z5267,Z1772,Z1772⟩,⟨Z2486,Z6360,Z2486,Z2486⟩⟩,⟨⟨(R u87 Z346 87),Z3683,(R Z7687 u64 64),(R u87 Z346 87)⟩,⟨Z1131,(R (R Z4809 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1962,Z5459,Z1962,Z1962⟩,⟨(R Z2677 u120 120),Z6719,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u90 Z501 90),Z3878,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1336 90),Z4964,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2098 u120 120),Z5774,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z6931 u16 16) u64 64),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3322,(R Z7320 u16 16),(R u1 Z45 1)⟩,⟨Z821,Z4337,Z821,Z821⟩,⟨(R u91 Z1605 91),(R Z5159 u78 78),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2321 109),Z6132,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3519,Z7415,(R u65 Z227 65)⟩,⟨Z1017,(R (R Z4718 u56 56) u120 120),Z1017,Z1017⟩,⟨(R u107 Z1819 107),Z5301,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),(R Z6448 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3735,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1182 87),Z4874,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1989,Z5502,Z1989,Z1989⟩,⟨(R u113 Z2718 113),(R Z6777 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4012,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1388 91),Z5021,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2204,Z5810,Z2204,Z2204⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6991 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3378,(R Z7339 u16 16),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4537 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5181 u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2338 45),(R Z6234 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z267,Z3585,Z7484,Z267⟩,⟨Z1037,Z4749,Z1037,Z1037⟩,⟨Z1867,Z5371,Z1867,Z1867⟩,⟨(R u49 Z2531 49),(R Z6532 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z395,Z3799,Z395,Z395⟩,⟨(R u87 Z1198 87),(R Z4906 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2038,Z5724,Z2038,Z2038⟩,⟨(R Z2781 u120 120),Z6824,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z606,Z4088,Z606,Z606⟩,⟨(R u60 Z1433 60),Z5049,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2228 107),Z5852,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3147 109),(R Z7058 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3205,Z7228,(R u1 Z7 1)⟩,⟨(R u109 Z664 109),(R (R (R Z4173 u56 56) u78 78) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 Z1496 94),(R Z5082 u78 78),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2249 43),Z6008,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z173,Z3436,(R Z7373 u16 16),Z173⟩,⟨(R u91 (R u87 Z967 87) 91),Z4588,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5217,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6304,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z321 u23 23),Z3639,Z7646,(R Z321 u23 23)⟩,⟨Z1107,Z4783,Z1107,Z1107⟩,⟨(R u45 Z1899 45),Z5403,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2613 113),(R Z6649 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z472,Z3860,Z472,Z472⟩,⟨Z1244,Z4941,Z1244,Z1244⟩,⟨Z2076,(R (R Z5757 u56 56) u120 120),Z2076,Z2076⟩,⟨(R u60 Z2957 60),(R Z6917 u16 16),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3306,(R (R Z7306 u16 16) u64 64),(R u65 Z32 65)⟩,⟨Z772,Z4274,Z772,Z772⟩,⟨(R u94 (R Z1569 u78 78) 94),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u45 Z2308 45),Z6077,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z190,Z3489,(R Z7392 u16 16),Z190⟩,⟨Z999,(R (R Z4680 u56 56) u120 120),Z999,Z999⟩,⟨Z1777,Z5272,Z1777,Z1777⟩,⟨(R u49 Z2493 49),Z6380,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z356,Z3691,(R Z7747 u64 64),Z356⟩,⟨(R u94 Z1136 94),Z4851,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1967,(R (R Z5469 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2681,(R Z6732 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u43 Z516 43),Z3882,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 (R u90 Z1340 90) 94),Z5004,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5779 u56 56) u120 120),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z6938,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,(R Z7325 u16 16),(R u65 Z65 65)⟩,⟨(R Z825 u78 78),Z4352,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5164 u78 78),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2326 109),Z6156,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3525,Z7424,(R u65 Z237 65)⟩,⟨Z1022,Z4731,Z1022,Z1022⟩,⟨Z1847,Z5306,Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z6464,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z382,Z3758,Z382,Z382⟩,⟨(R u87 Z1186 87),Z4882,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1993,Z5708,Z1993,Z1993⟩,⟨(R u113 Z2726 113),Z6783,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z568,(R (R Z4034 u56 56) u120 120),Z568,Z568⟩,⟨(R u91 Z1397 91),Z5027,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2213 43),(R (R Z5819 u56 56) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3111 45),Z7012,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3385,(R Z7343 u16 16),(R u65 Z126 65)⟩,⟨(R Z905 u26 26),Z4547,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5186 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2358 109),(R Z6244 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z283,Z3596,Z7507,Z283⟩,⟨Z1050,(R Z4757 u78 78),Z1050,Z1050⟩,⟨Z1875,Z5376,Z1875,Z1875⟩,⟨(R u113 Z2551 113),Z6552,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z399,Z3813,Z399,Z399⟩,⟨Z1212,(R Z4913 u78 78),Z1212,Z1212⟩,⟨Z2046,(R (R Z5734 u56 56) u120 120),Z2046,Z2046⟩,⟨Z2785,Z6843,Z2785,Z2785⟩⟩,⟨⟨Z613,(R (R Z4106 u56 56) u120 120),Z613,Z613⟩,⟨(R u91 (R u90 Z1442 90) 91),(R Z5057 u78 78),(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨(R u107 Z2233 107),(R (R Z5858 u56 56) u120 120),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3158,(R (R Z7067 u16 16) u64 64),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3235 u64 64),(R Z7293 u16 16),(R u1 Z16 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R Z4185 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u94 Z1500 94),(R Z5087 u78 78),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2269 107),Z6036,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z178,Z3452,(R Z7378 u16 16),Z178⟩,⟨(R u91 (R u87 Z979 87) 91),Z4626,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1742,Z5258,Z1742,Z1742⟩,⟨Z2478,Z6324,Z2478,Z2478⟩⟩,⟨⟨Z331,Z3654,(R Z7651 u64 64),Z331⟩,⟨(R Z1117 u30 30),Z4792,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1943,(R (R Z5408 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2628,Z6676,Z2628,Z2628⟩⟩,⟨⟨(R Z482 u26 26),Z3864,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R Z1276 u26 26) u27 27),Z4947,(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨Z2082,Z5763,Z2082,Z2082⟩,⟨Z2978,(R Z6921 u16 16),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3314 u120 120),(R Z7310 u16 16),(R u1 Z37 1)⟩,⟨Z776,Z4295,Z776,Z776⟩,⟨Z1582,(R Z5149 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2312 45),Z6096,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z194,Z3496,(R (R Z7396 u16 16) u64 64),Z194⟩,⟨Z1003,(R (R Z4696 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1781,Z5280,Z1781,Z1781⟩,⟨(R u49 Z2502 49),Z6404,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z363,Z3712,(R Z7762 u64 64),Z363⟩,⟨Z1144,Z4858,Z1144,Z1144⟩,⟨Z1976,(R (R Z5484 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u49 Z2688 49),(R Z6764 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3886,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u94 (R u90 Z1345 90) 94),Z5011,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨Z2155,(R (R Z5785 u56 56) u120 120),Z2155,Z2155⟩,⟨(R u60 Z3054 60),Z6961,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,(R Z7329 u16 16),(R u65 Z69 65)⟩,⟨(R Z829 u78 78),Z4364,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u87 Z1613 87),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2330 45),Z6176,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z249,Z3547,Z7432,Z249⟩,⟨Z1028,Z4735,Z1028,Z1028⟩,⟨Z1856,Z5317,Z1856,Z1856⟩,⟨Z2522,Z6476,Z2522,Z2522⟩⟩,⟨⟨Z386,Z3763,Z386,Z386⟩,⟨(R u87 Z1190 87),Z4892,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1999,Z5712,Z1999,Z1999⟩,⟨(R Z2755 u56 56),Z6794,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z587 u16 16),Z4043,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 Z1409 91),Z5034,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2218 43),Z5830,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3121 45),(R Z7030 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z139,Z3393,(R Z7350 u16 16),Z139⟩,⟨(R u90 Z920 90),Z4554,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u94 Z1655 94),Z5197,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R Z2381 u78 78),(R Z6256 u16 16),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z292,Z3613,Z7568,Z292⟩,⟨(R Z1068 u23 23),(R (R (R Z4764 u56 56) u78 78) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1880,Z5381,Z1880,Z1880⟩,⟨(R u113 Z2555 113),(R Z6565 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z403,Z3820,Z403,Z403⟩,⟨(R Z1222 u23 23),(R (R (R Z4917 u56 56) u78 78) u120 120),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2050,(R (R Z5739 u56 56) u120 120),Z2050,Z2050⟩,⟨(R (R Z2809 u23 23) u56 56),Z6869,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z617,Z4115,Z617,Z617⟩,⟨(R u90 Z1451 90),(R Z5064 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2237 107),(R (R Z5865 u56 56) u120 120),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7175 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3258,(R Z7297 u16 16),(R u65 Z21 65)⟩,⟨Z724,Z4196,Z724,Z724⟩,⟨(R u94 Z1549 94),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u107 Z2275 107),Z6048,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z182,Z3458,(R Z7383 u16 16),Z182⟩,⟨Z991,(R (R Z4658 u56 56) u120 120),Z991,Z991⟩,⟨Z1756,Z5262,Z1756,Z1756⟩,⟨Z2482,Z6344,Z2482,Z2482⟩⟩,⟨⟨(R u87 Z336 87),Z3675,Z7674,(R u87 Z336 87)⟩,⟨(R u94 Z1126 94),Z4798,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1953,(R (R Z5414 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2664,(R Z6700 u64 64),Z2664,Z2664⟩⟩,⟨⟨Z489,Z3874,Z489,Z489⟩,⟨(R u91 (R u90 Z1283 90) 91),Z4955,(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨Z2090,Z5768,Z2090,Z2090⟩,⟨(R u90 Z2991 90),(R Z6926 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3318,(R Z7316 u16 16),(R u1 Z41 1)⟩,⟨Z811,(R (R Z4300 u56 56) u120 120),Z811,Z811⟩,⟨Z1601,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1601,Z1601⟩,⟨(R u109 Z2316 109),Z6112,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3503,Z7406,(R u1 Z207 1)⟩,⟨Z1007,(R (R Z4713 u56 56) u120 120),Z1007,Z1007⟩,⟨(R u43 Z1801 43),(R (R Z5294 u56 56) u120 120),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2508 113),Z6428,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3718,Z7818,(R Z374 u16 16)⟩,⟨(R u87 Z1178 87),(R (R Z4864 u56 56) u120 120),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1984,Z5494,Z1984,Z1984⟩,⟨(R u113 Z2708 113),(R Z6769 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z3990,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z5015,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨Z2178,Z5801,Z2178,Z2178⟩,⟨(R u60 Z3068 60),Z6972,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨Z88,Z3359,(R Z7333 u16 16),Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z4514,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u91 Z1617 91),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2334 45),Z6196,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z260,Z3559,(R Z7452 u64 64),Z260⟩,⟨Z1032,Z4743,Z1032,Z1032⟩,⟨Z1862,Z5366,Z1862,Z1862⟩,⟨(R u49 Z2527 49),(R Z6492 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z391,Z3773,Z391,Z391⟩,⟨(R u87 Z1194 87),(R (R Z4900 u56 56) u120 120),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2018,Z5719,Z2018,Z2018⟩,⟨Z2770,(R Z6805 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z593,Z4078,Z593,Z593⟩,⟨Z1413,Z5042,Z1413,Z1413⟩,⟨(R u43 Z2224 43),(R (R Z5839 u56 56) u120 120),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3139 109),(R Z7054 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z160,Z3399,(R Z7355 u16 16),Z160⟩,⟨(R u90 Z927 90),Z4570,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u94 Z1665 94),Z5202,(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6272 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3617,(R Z7577 u64 64),(R Z297 u78 78)⟩,⟨Z1093,Z4769,Z1093,Z1093⟩,⟨Z1885,Z5385,Z1885,Z1885⟩,⟨Z2575,Z6616,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z3842,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1226 u23 23) u56 56),Z4922,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2056,Z5745,Z2056,Z2056⟩,⟨(R u87 Z2831 87),(R Z6873 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4146 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1487 u30 30),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u107 Z2241 107),(R Z5968 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u94 Z3188 94),(R Z7180 u16 16),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u94 Z3202 94),(R Z7185 u16 16),(R u1 Z4 1)⟩,⟨(R u109 Z659 109),(R Z4168 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1492,(R Z5079 u78 78),Z1492,Z1492⟩,⟨(R u43 Z2246 43),Z5992,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z165,Z3432,(R (R Z7361 u16 16) u64 64),Z165⟩,⟨(R Z959 u23 23),(R (R Z4576 u56 56) u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5211,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,(R (R Z6292 u16 16) u64 64),Z2435,Z2435⟩⟩,⟨⟨Z309,Z3633,Z7628,Z309⟩,⟨Z1101,Z4779,Z1101,Z1101⟩,⟨Z1890,(R (R Z5399 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2603 113),Z6640,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,⟨(R u87 Z1233 87),(R (R Z4933 u56 56) u120 120),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2067,Z5753,Z2067,Z2067⟩,⟨Z2946,Z6905,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3293,(R Z7303 u16 16),(R u65 Z27 65)⟩,⟨Z752,(R (R Z4240 u56 56) u120 120),Z752,Z752⟩,⟨(R u94 (R u90 Z1558 90) 94),(R Z5141 u78 78),(R u94 (R u90 Z1558 90) 94),(R u94 (R u90 Z1558 90) 94)⟩,⟨(R u45 Z2301 45),Z6070,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z187,Z3465,(R Z7389 u16 16),Z187⟩,⟨Z996,(R (R Z4677 u56 56) u120 120),Z996,Z996⟩,⟨Z1774,Z5268,Z1774,Z1774⟩,⟨(R u49 Z2490 49),Z6364,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z348,Z3684,Z7689,Z348⟩,⟨(R u94 Z1132 94),Z4812,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1964,(R (R Z5460 u56 56) u120 120),Z1964,Z1964⟩,⟨(R Z2678 u124 124),Z6721,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u90 Z505 90),Z3879,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1337 90),Z4965,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2099 u120 120),(R (R Z5775 u56 56) u120 120),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z6933,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3323,(R Z7321 u16 16),(R u65 Z62 65)⟩,⟨Z822,Z4338,Z822,Z822⟩,⟨(R u87 Z1606 87),(R Z5160 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2323 109),Z6140,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3521,Z7419,(R u65 Z231 65)⟩,⟨Z1018,(R (R Z4720 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1833,Z5302,Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z6452,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3739,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1183 87),Z4875,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1990,(R (R Z5504 u56 56) u120 120),Z1990,Z1990⟩,⟨(R u113 Z2719 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4016,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1391 91),Z5022,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2205,(R (R Z5812 u56 56) u120 120),Z2205,Z2205⟩,⟨(R (R u60 Z3078 60) u64 64),Z6995,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,(R Z7340 u16 16),(R u65 Z116 65)⟩,⟨Z883,(R (R Z4538 u56 56) u120 120),Z883,Z883⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5182 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2339 45),(R Z6236 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z270,Z3589,(R Z7485 u64 64),Z270⟩,⟨Z1040,Z4750,Z1040,Z1040⟩,⟨Z1869,Z5372,Z1869,Z1869⟩,⟨(R u49 Z2532 49),Z6540,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z396,Z3800,Z396,Z396⟩,⟨(R u87 Z1199 87),(R Z4910 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2041,(R (R Z5728 u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z2782 u120 120),(R Z6828 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z608,Z4092,Z608,Z608⟩,⟨(R (R Z1434 u26 26) u27 27),(R (R Z5052 u56 56) u120 120),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u107 Z2229 107),(R (R Z5853 u56 56) u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3150 109),(R Z7060 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3211,Z7234,(R u1 Z8 1)⟩,⟨(R Z665 u78 78),(R (R (R Z4174 u56 56) u78 78) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1497 94),(R Z5083 u78 78),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6016,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨Z174,Z3437,(R Z7375 u16 16),Z174⟩,⟨(R u87 Z968 87),Z4600,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5218 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6308,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z323 u23 23),Z3641,Z7647,(R Z323 u23 23)⟩,⟨Z1108,Z4788,Z1108,Z1108⟩,⟨(R u109 Z1918 109),(R (R Z5404 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),Z6656,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,⟨(R Z1253 u120 120),Z4942,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2077,Z5759,Z2077,Z2077⟩,⟨(R u60 Z2958 60),(R Z6918 u16 16),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3311 u120 120) u124 124),(R Z7307 u16 16),(R u65 Z34 65)⟩,⟨Z773,Z4284,Z773,Z773⟩,⟨Z1572,(R Z5146 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2309 45),Z6080,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z191,Z3491,(R Z7393 u16 16),Z191⟩,⟨Z1000,Z4688,Z1000,Z1000⟩,⟨Z1778,(R (R Z5273 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u49 Z2495 49),Z6388,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z357,Z3707,Z7748,Z357⟩,⟨(R u94 Z1138 94),Z4854,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1968,(R (R Z5477 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u49 Z2682 49),Z6742,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3883,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1341 90),Z5007,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5781,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3042 107),Z6942,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,(R Z7326 u16 16),(R u65 Z66 65)⟩,⟨(R Z826 u78 78),(R (R Z4353 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u91 Z1610 91),(R Z5165 u78 78),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2327 109),(R Z6168 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3528,Z7426,(R u65 Z239 65)⟩,⟨Z1024,Z4732,Z1024,Z1024⟩,⟨Z1849,(R (R Z5308 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2517 113),Z6466,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z383,Z3759,Z383,Z383⟩,⟨(R u87 Z1187 87),(R (R Z4885 u56 56) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1994,Z5709,Z1994,Z1994⟩,⟨Z2734,Z6787,Z2734,Z2734⟩⟩,⟨⟨Z573,(R (R Z4036 u56 56) u120 120),Z573,Z573⟩,⟨(R u91 Z1404 91),Z5028,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u43 Z2214 43),(R (R Z5824 u56 56) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3113 45),(R Z7015 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3388,(R Z7345 u16 16),(R u65 Z127 65)⟩,⟨Z906,Z4549,Z906,Z906⟩,⟨(R u94 Z1652 94),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 Z2360 109),(R Z6246 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z285,Z3606,(R Z7511 u64 64),Z285⟩,⟨(R Z1063 u23 23),(R Z4758 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1876,Z5377,Z1876,Z1876⟩,⟨(R u113 Z2552 113),Z6556,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z400,Z3816,Z400,Z400⟩,⟨Z1213,(R Z4914 u78 78),Z1213,Z1213⟩,⟨Z2047,Z5736,Z2047,Z2047⟩,⟨(R Z2786 u120 120),(R Z6847 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z614,(R (R Z4108 u56 56) u120 120),Z614,Z614⟩,⟨(R u91 Z1444 91),(R Z5058 u78 78),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2234 107),(R (R Z5859 u56 56) u120 120),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3163,(R Z7117 u64 64),Z3163,Z3163⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3236 u64 64),(R Z7294 u16 16),(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4188 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u94 Z1501 94),(R Z5091 u78 78),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2270 107),(R Z6037 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z179,Z3454,(R Z7379 u16 16),Z179⟩,⟨(R u91 (R u87 Z980 87) 91),Z4628,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1744,Z5259,Z1744,Z1744⟩,⟨Z2479,Z6328,Z2479,Z2479⟩⟩,⟨⟨(R u87 Z332 87),Z3656,Z7663,(R u87 Z332 87)⟩,⟨(R u94 Z1123 94),Z4794,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1946,Z5410,Z1946,Z1946⟩,⟨(R u60 Z2637 60),(R Z6688 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z483 u26 26),Z3866,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z4948 u56 56) u120 120),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2084,(R (R Z5764 u56 56) u120 120),Z2084,Z2084⟩,⟨(R u90 Z2979 90),(R Z6922 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3315 u120 120) u124 124),(R Z7313 u16 16),(R u1 Z38 1)⟩,⟨Z808,Z4296,Z808,Z808⟩,⟨Z1588,(R Z5150 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2313 109),(R Z6097 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3498,(R (R Z7397 u16 16) u64 64),(R u1 Z195 1)⟩,⟨Z1004,Z4704,Z1004,Z1004⟩,⟨Z1782,(R (R Z5281 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2505 49),Z6412,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z365,Z3713,(R Z7765 u64 64),Z365⟩,⟨(R u87 Z1175 87),Z4860,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1979,Z5486,Z1979,Z1979⟩,⟨(R u49 Z2693 49),(R Z6765 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3970,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z5012,(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨Z2175,Z5788,Z2175,Z2175⟩,⟨(R u60 Z3056 60),Z6963,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3352,(R Z7330 u16 16),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4366,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1614,(R Z5170 u78 78),Z1614,Z1614⟩,⟨(R u45 Z2331 45),Z6180,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z251,Z3553,(R Z7433 u64 64),Z251⟩,⟨Z1029,Z4736,Z1029,Z1029⟩,⟨Z1858,(R (R Z5323 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2523 49),Z6480,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z387,Z3764,Z387,Z387⟩,⟨(R u87 Z1191 87),(R (R Z4894 u56 56) u120 120),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2000,(R (R Z5713 u56 56) u120 120),Z2000,Z2000⟩,⟨(R Z2756 u56 56),Z6796,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z588 u16 16),Z4044,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1410 91),Z5035,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2221 43),(R (R Z5833 u56 56) u120 120),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3125 45),(R Z7033 u64 64),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z141,Z3394,(R Z7351 u16 16),Z141⟩,⟨(R u90 Z923 90),Z4556,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u94 Z1662 94),Z5198,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6261 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3614,Z7570,(R Z294 u78 78)⟩,⟨(R u87 Z1071 87),(R Z4766 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1882,Z5382,Z1882,Z1882⟩,⟨(R u113 Z2556 113),(R Z6566 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z404,Z3823,Z404,Z404⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z4919 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2051,Z5741,Z2051,Z2051⟩,⟨(R (R Z2810 u23 23) u56 56),Z6870,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,⟨(R u90 Z1453 90),(R Z5065 u78 78),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2238 107),Z5868,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7176 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3260,(R Z7299 u16 16),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),Z4214,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u94 (R u90 Z1550 90) 94),(R Z5101 u78 78),(R u94 (R u90 Z1550 90) 94),(R u94 (R u90 Z1550 90) 94)⟩,⟨(R u107 Z2277 107),Z6052,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z183,Z3460,(R Z7384 u16 16),Z183⟩,⟨Z992,(R (R Z4660 u56 56) u120 120),Z992,Z992⟩,⟨Z1768,Z5263,Z1768,Z1768⟩,⟨Z2483,(R Z6348 u64 64),Z2483,Z2483⟩⟩,⟨⟨(R u87 Z340 87),Z3677,(R Z7681 u64 64),(R u87 Z340 87)⟩,⟨Z1127,Z4802,Z1127,Z1127⟩,⟨Z1955,Z5417,Z1955,Z1955⟩,⟨Z2670,(R Z6708 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u90 Z495 90),Z3875,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u91 (R u90 Z1284 90) 91),Z4958,(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨Z2093,Z5769,Z2093,Z2093⟩,⟨(R u90 Z2992 90),(R Z6927 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,(R Z7317 u16 16),(R u1 Z42 1)⟩,⟨Z812,Z4308,Z812,Z812⟩,⟨Z1602,(R Z5155 u78 78),Z1602,Z1602⟩,⟨(R u109 Z2317 109),Z6116,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3505,(R Z7410 u64 64),(R u65 Z221 65)⟩,⟨Z1008,(R (R Z4714 u56 56) u120 120),Z1008,Z1008⟩,⟨(R u43 Z1802 43),Z5296,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2509 113),Z6436,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3719,Z7821,(R Z375 u16 16)⟩,⟨(R u87 Z1179 87),Z4866,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1986,(R (R Z5495 u56 56) u120 120),Z1986,Z1986⟩,⟨(R u113 Z2712 113),(R Z6773 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3992,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R (R Z5017 u56 56) u120 120),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨Z2201,Z5802,Z2201,Z2201⟩,⟨(R (R u60 Z3073 60) u64 64),Z6974,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,(R Z7335 u16 16),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4529,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1618 87),(R Z5176 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2335 45),Z6208,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z261,Z3560,Z7464,Z261⟩,⟨Z1033,Z4744,Z1033,Z1033⟩,⟨Z1863,Z5367,Z1863,Z1863⟩,⟨(R u49 Z2528 49),Z6496,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z392,Z3774,Z392,Z392⟩,⟨(R u87 Z1195 87),Z4903,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2020,Z5720,Z2020,Z2020⟩,⟨Z2777,Z6812,Z2777,Z2777⟩⟩,⟨⟨Z602,Z4080,Z602,Z602⟩,⟨Z1430,(R (R Z5043 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u43 Z2225 43),(R (R Z5843 u56 56) u120 120),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3141 109),(R Z7055 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z161,Z3412,(R Z7356 u16 16),Z161⟩,⟨Z932,Z4572,Z932,Z932⟩,⟨(R u94 Z1666 94),Z5203,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6278 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3618,Z7593,(R Z298 u78 78)⟩,⟨Z1095,Z4773,Z1095,Z1095⟩,⟨Z1886,Z5389,Z1886,Z1886⟩,⟨(R u49 Z2576 49),Z6620,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3845,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1228 87),Z4926,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2058,Z5746,Z2058,Z2058⟩,⟨(R u87 Z2833 87),(R Z6877 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4149 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1488 u30 30),(R Z5071 u78 78),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨Z2242,Z5972,Z2242,Z2242⟩,⟨(R u94 Z3193 94),(R Z7181 u16 16),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u94 Z3203 94),(R Z7186 u16 16),(R u1 Z5 1)⟩,⟨(R u109 Z660 109),(R Z4170 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u94 Z1493 94),(R Z5080 u78 78),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2247 43),Z6000,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z167,Z3433,(R Z7370 u16 16),Z167⟩,⟨(R Z960 u27 27),Z4582,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5214,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2457 u16 16),Z6296,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z315,Z3635,Z7644,Z315⟩,⟨Z1102,(R (R Z4780 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u45 Z1892 45),Z5401,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),Z6644,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z460,Z3858,Z460,Z460⟩,⟨(R u87 Z1235 87),Z4935,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2072 u56 56),Z5755,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u60 Z2947 60),Z6913,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3294,(R Z7304 u16 16),(R u65 Z28 65)⟩,⟨Z753,Z4246,Z753,Z753⟩,⟨(R u94 Z1560 94),(R Z5142 u78 78),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 Z2306 45),Z6072,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z188,Z3467,(R Z7390 u16 16),Z188⟩,⟨Z997,(R (R Z4678 u56 56) u120 120),Z997,Z997⟩,⟨Z1775,Z5269,Z1775,Z1775⟩,⟨(R u49 Z2491 49),Z6372,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z353,Z3688,(R Z7696 u64 64),Z353⟩,⟨Z1133,Z4849,Z1133,Z1133⟩,⟨Z1965,Z5462,Z1965,Z1965⟩,⟨(R (R Z2679 u120 120) u124 124),Z6725,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z507 u78 78),Z3880,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 (R u90 Z1338 90) 94),Z5002,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R Z2100 u120 120),Z5777,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z6934,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3324,(R Z7322 u16 16),(R u65 Z63 65)⟩,⟨Z823,Z4340,Z823,Z823⟩,⟨(R u87 Z1607 87),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2324 109),Z6148,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3522,Z7421,(R u65 Z232 65)⟩,⟨Z1019,Z4729,Z1019,Z1019⟩,⟨Z1837,(R (R Z5303 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2514 113),Z6454,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z380,Z3741,Z380,Z380⟩,⟨(R u87 Z1184 87),(R (R Z4879 u56 56) u120 120),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1991,(R (R Z5505 u56 56) u120 120),Z1991,Z1991⟩,⟨(R u113 Z2720 113),Z6779,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z565,Z4020,Z565,Z565⟩,⟨(R u91 Z1394 91),Z5023,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2206,(R (R Z5813 u56 56) u120 120),Z2206,Z2206⟩,⟨Z3105,Z6997,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,(R Z7341 u16 16),(R u65 Z117 65)⟩,⟨Z896,(R (R Z4540 u56 56) u120 120),Z896,Z896⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5183 u56 56) u78 78) u120 120),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R Z6240 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z276,Z3591,(R Z7488 u64 64),Z276⟩,⟨Z1041,(R Z4751 u78 78),Z1041,Z1041⟩,⟨Z1873,Z5373,Z1873,Z1873⟩,⟨(R u113 Z2549 113),Z6544,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z397,Z3810,Z397,Z397⟩,⟨(R u87 Z1200 87),(R Z4911 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2043,Z5730,Z2043,Z2043⟩,⟨(R Z2783 u120 120),Z6833,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z611,Z4100,Z611,Z611⟩,⟨(R u91 (R u90 Z1440 90) 91),(R (R Z5053 u56 56) u120 120),(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨(R u107 Z2230 107),Z5855,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3151 109),(R Z7064 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3232 u64 64),(R Z7237 u64 64),(R u1 Z9 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4176 u56 56) u78 78) u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u94 Z1498 94),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2251 43),(R Z6028 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z175,Z3439,(R (R Z7376 u16 16) u64 64),Z175⟩,⟨(R u87 Z969 87),(R (R Z4608 u56 56) u120 120),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5220,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2476,Z6312,Z2476,Z2476⟩⟩,⟨⟨Z328,Z3652,Z7648,Z328⟩,⟨Z1111,Z4789,Z1111,Z1111⟩,⟨(R u109 Z1925 109),Z5406,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),Z6664,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z477,Z3862,Z477,Z477⟩,⟨Z1254,Z4943,Z1254,Z1254⟩,⟨Z2079,Z5760,Z2079,Z2079⟩,⟨(R u60 Z2960 60),(R Z6919 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3312 u120 120) u124 124),(R Z7308 u16 16),Z35⟩,⟨Z774,Z4292,Z774,Z774⟩,⟨Z1575,(R Z5147 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2310 45),Z6088,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z192,Z3493,(R (R Z7394 u16 16) u64 64),Z192⟩,⟨Z1001,Z4692,Z1001,Z1001⟩,⟨Z1779,Z5275,Z1779,Z1779⟩,⟨(R u49 Z2496 49),Z6396,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z359,Z3708,Z7754,Z359⟩,⟨(R u94 Z1139 94),(R (R Z4855 u56 56) u120 120),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1969,Z5481,Z1969,Z1969⟩,⟨(R u49 Z2686 49),(R Z6748 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3884,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1342 90),(R (R Z5008 u56 56) u120 120),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5782,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z6945 u64 64),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,(R Z7327 u16 16),(R u65 Z67 65)⟩,⟨(R Z827 u78 78),(R (R Z4355 u56 56) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u91 Z1611 91),(R Z5166 u78 78),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2328 109),(R Z6170 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z244,Z3545,Z7429,Z244⟩,⟨Z1026,(R Z4733 u78 78),Z1026,Z1026⟩,⟨Z1850,(R (R Z5309 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2518 113),Z6468,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z384,Z3760,Z384,Z384⟩,⟨(R u87 Z1188 87),Z4887,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1995,Z5710,Z1995,Z1995⟩,⟨Z2742,Z6788,Z2742,Z2742⟩⟩,⟨⟨Z579,Z4041,Z579,Z579⟩,⟨(R u91 Z1407 91),Z5030,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2216 43),Z5827,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3115 45),(R Z7021 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3390,(R Z7348 u16 16),(R u65 Z128 65)⟩,⟨(R Z907 u26 26),Z4550,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u94 Z1653 94),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 Z2361 109),(R Z6248 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z286,Z3609,Z7526,Z286⟩,⟨(R Z1064 u23 23),(R Z4760 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1877,(R (R Z5378 u56 56) u120 120),Z1877,Z1877⟩,⟨(R u113 Z2553 113),Z6560,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z401,Z3817,Z401,Z401⟩,⟨Z1215,(R Z4915 u78 78),Z1215,Z1215⟩,⟨Z2048,Z5737,Z2048,Z2048⟩,⟨Z2787,Z6857,Z2787,Z2787⟩⟩,⟨⟨Z615,Z4113,Z615,Z615⟩,⟨(R u91 Z1445 91),(R Z5062 u78 78),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2235 107),Z5862,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3179 u64 64),(R Z7173 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3237,(R Z7295 u16 16),(R u65 Z19 65)⟩,⟨(R Z696 u30 30),Z4192,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1518,(R Z5094 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2272 107),(R Z6040 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z180,Z3455,(R Z7381 u16 16),Z180⟩,⟨Z989,(R (R Z4636 u56 56) u120 120),Z989,Z989⟩,⟨Z1754,Z5260,Z1754,Z1754⟩,⟨Z2480,Z6332,Z2480,Z2480⟩⟩,⟨⟨(R u87 Z334 87),Z3658,Z7667,(R u87 Z334 87)⟩,⟨Z1124,(R (R Z4795 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1949,Z5411,Z1949,Z1949⟩,⟨(R u60 Z2648 60),Z6692,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z484 u26 26),Z3868,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1279 u26 26),Z4950,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2086,Z5766,Z2086,Z2086⟩,⟨(R u90 Z2982 90),(R Z6924 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3316 u120 120) u124 124),(R Z7314 u16 16),(R u1 Z39 1)⟩,⟨Z809,(R (R Z4297 u56 56) u120 120),Z809,Z809⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5151 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2314 109),(R Z6100 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3500,Z7399,(R u1 Z200 1)⟩,⟨Z1005,Z4707,Z1005,Z1005⟩,⟨Z1784,(R (R Z5288 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2506 113),Z6420,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z369,Z3715,Z7798,Z369⟩,⟨(R u87 Z1176 87),Z4862,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1981,Z5487,Z1981,Z1981⟩,⟨(R u49 Z2694 49),(R Z6766 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3976,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1349 90),Z5013,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2176,(R (R Z5792 u56 56) u120 120),Z2176,Z2176⟩,⟨(R u60 Z3061 60),Z6967,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3353,(R (R Z7331 u16 16) u64 64),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4367,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5171 u78 78),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2332 45),Z6184,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z255,Z3555,Z7448,Z255⟩,⟨Z1030,Z4740,Z1030,Z1030⟩,⟨Z1859,Z5363,Z1859,Z1859⟩,⟨(R u49 Z2525 49),Z6484,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z388,Z3765,Z388,Z388⟩,⟨(R u87 Z1192 87),Z4896,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2006,Z5715,Z2006,Z2006⟩,⟨(R Z2757 u56 56),Z6800,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z590 u16 16),Z4048,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u91 Z1411 91),(R (R Z5038 u56 56) u120 120),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2222 43),(R (R Z5834 u56 56) u120 120),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3134 109),(R Z7036 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z158,Z3395,(R (R Z7352 u16 16) u64 64),Z158⟩,⟨(R u90 Z924 90),Z4566,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u94 Z1663 94),Z5199,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6264 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3615,Z7574,(R Z295 u78 78)⟩,⟨(R u87 Z1072 87),(R Z4767 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1883,Z5383,Z1883,Z1883⟩,⟨(R u113 Z2557 113),(R Z6568 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z405,Z3825,Z405,Z405⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z4920 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2053,Z5742,Z2053,Z2053⟩,⟨(R u87 Z2828 87),Z6871,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u45 Z622 45),Z4120,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1466,(R Z5067 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2239 107),(R (R Z5871 u56 56) u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3183 u30 30),(R Z7177 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3261,(R Z7300 u16 16),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),Z4216,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u94 (R u90 Z1552 90) 94),(R Z5138 u78 78),(R u94 (R u90 Z1552 90) 94),(R u94 (R u90 Z1552 90) 94)⟩,⟨(R Z2294 u124 124),Z6056,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z184,Z3462,(R Z7386 u16 16),Z184⟩,⟨Z993,Z4673,Z993,Z993⟩,⟨Z1770,(R (R Z5264 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2484,Z6352,Z2484,Z2484⟩⟩,⟨⟨Z341,Z3680,Z7683,Z341⟩,⟨(R u94 Z1129 94),Z4803,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1956,Z5456,Z1956,Z1956⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6712 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u90 Z499 90),Z3876,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1286 90),Z4961,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2096 u120 120),(R (R Z5770 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2993 u124 124),(R Z6928 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,(R Z7318 u16 16),(R u1 Z43 1)⟩,⟨Z813,Z4312,Z813,Z813⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z5156 u78 78),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2319 109),Z6120,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3506,Z7411,(R u65 Z225 65)⟩,⟨Z1009,(R (R Z4716 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u107 Z1815 107),Z5298,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z376,Z3724,(R Z7839 u64 64),Z376⟩,⟨(R u87 Z1180 87),Z4867,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1987,Z5498,Z1987,Z1987⟩,⟨(R u113 Z2713 113),(R Z6774 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4007,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u90 Z1353 90),Z5019,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2202,(R (R Z5803 u56 56) u120 120),Z2202,Z2202⟩,⟨(R (R u60 Z3074 60) u64 64),Z6978,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,(R Z7336 u16 16),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4533,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1625,(R Z5178 u78 78),Z1625,Z1625⟩,⟨(R u45 Z2336 45),Z6220,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z262,Z3561,(R Z7478 u64 64),Z262⟩,⟨Z1034,Z4746,Z1034,Z1034⟩,⟨Z1864,Z5368,Z1864,Z1864⟩,⟨(R u49 Z2529 49),Z6508,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z393,Z3793,Z393,Z393⟩,⟨(R u87 Z1196 87),(R Z4904 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2021,(R (R Z5721 u56 56) u120 120),Z2021,Z2021⟩,⟨Z2779,Z6819,Z2779,Z2779⟩⟩,⟨⟨Z603,Z4082,Z603,Z603⟩,⟨(R u60 Z1431 60),Z5045,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2226 107),(R (R Z5848 u56 56) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),(R Z7056 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z162,Z3415,(R Z7357 u16 16),Z162⟩,⟨Z936,(R (R Z4573 u56 56) u120 120),Z936,Z936⟩,⟨(R u94 Z1667 94),(R (R Z5204 u56 56) u120 120),(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6280 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3619,(R Z7596 u64 64),(R Z299 u78 78)⟩,⟨Z1096,Z4774,Z1096,Z1096⟩,⟨Z1887,(R (R Z5393 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u49 Z2579 49),(R Z6628 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3847,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1229 87),Z4927,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2060,(R (R Z5748 u56 56) u120 120),Z2060,Z2060⟩,⟨(R Z2834 u120 120),Z6891,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4151 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1489 u30 30),(R Z5072 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2243 43),Z5976,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u94 Z3197 94),(R Z7182 u16 16),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u94 Z3204 94),(R (R Z7187 u16 16) u64 64),(R u1 Z6 1)⟩,⟨(R u109 Z663 109),(R Z4172 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 Z1494 94),(R Z5081 u78 78),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6006,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨Z172,Z3434,(R Z7372 u16 16),Z172⟩,⟨(R (R Z962 u23 23) u27 27),Z4584,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5216,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6300,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z318,Z3637,Z7645,Z318⟩,⟨Z1105,Z4782,Z1105,Z1105⟩,⟨(R u45 Z1898 45),Z5402,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2605 113),Z6648,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z470,Z3859,Z470,Z470⟩,⟨Z1239,Z4936,Z1239,Z1239⟩,⟨(R Z2075 u56 56),Z5756,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u60 Z2949 60),(R Z6916 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3300,(R Z7305 u16 16),(R u65 Z30 65)⟩,⟨Z761,Z4272,Z761,Z761⟩,⟨(R u94 (R u90 Z1563 90) 94),(R Z5143 u78 78),(R u94 (R u90 Z1563 90) 94),(R u94 (R u90 Z1563 90) 94)⟩,⟨(R u45 Z2307 45),Z6076,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z189,Z3488,(R (R Z7391 u16 16) u64 64),Z189⟩,⟨Z998,(R (R Z4679 u56 56) u120 120),Z998,Z998⟩,⟨Z1776,Z5271,Z1776,Z1776⟩,⟨(R u49 Z2492 49),Z6376,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z354,Z3690,Z7742,Z354⟩,⟨(R u94 Z1135 94),Z4850,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1966,Z5463,Z1966,Z1966⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6730 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨(R u94 (R u90 Z1339 90) 94),Z5003,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5778,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3037 107),Z6936,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,(R Z7324 u16 16),(R u65 Z64 65)⟩,⟨(R Z824 u78 78),Z4348,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1608,(R Z5163 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2325 109),Z6152,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3524,(R Z7422 u64 64),(R u65 Z233 65)⟩,⟨Z1021,Z4730,Z1021,Z1021⟩,⟨Z1840,Z5305,Z1840,Z1840⟩,⟨(R u113 Z2515 113),Z6456,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z381,Z3756,Z381,Z381⟩,⟨(R u87 Z1185 87),Z4881,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1992,Z5508,Z1992,Z1992⟩,⟨(R u113 Z2725 113),Z6781,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z567,Z4032,Z567,Z567⟩,⟨(R u91 Z1395 91),(R (R Z5025 u56 56) u120 120),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2212 43),Z5816,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3108 45),(R Z7000 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3384,(R (R Z7342 u16 16) u64 64),(R u65 Z118 65)⟩,⟨(R Z904 u26 26),Z4545,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5185 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6242 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z277,Z3595,Z7502,Z277⟩,⟨Z1042,(R Z4753 u78 78),Z1042,Z1042⟩,⟨Z1874,Z5374,Z1874,Z1874⟩,⟨(R u113 Z2550 113),Z6548,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z398,Z3811,Z398,Z398⟩,⟨Z1201,(R Z4912 u78 78),Z1201,Z1201⟩,⟨Z2044,Z5731,Z2044,Z2044⟩,⟨(R Z2784 u120 120),Z6842,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z612,(R (R Z4105 u56 56) u120 120),Z612,Z612⟩,⟨(R u91 (R u90 Z1441 90) 91),Z5056,(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨(R u107 Z2232 107),Z5856,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3153,(R Z7066 u16 16),Z3153,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3234 u64 64),Z7278,(R u1 Z12 1)⟩,⟨(R Z693 u16 16),(R Z4184 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u94 Z1499 94),(R Z5086 u78 78),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6032,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨Z176,Z3451,(R Z7377 u16 16),Z176⟩,⟨(R u91 Z970 91),Z4616,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1731,Z5221,Z1731,Z1731⟩,⟨Z2477,Z6320,Z2477,Z2477⟩⟩,⟨⟨(R u87 Z329 87),Z3653,Z7650,(R u87 Z329 87)⟩,⟨Z1114,Z4791,Z1114,Z1114⟩,⟨Z1939,Z5407,Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R Z6669 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3863,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1275 u26 26) u27 27),Z4944,(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨Z2080,Z5762,Z2080,Z2080⟩,⟨(R Z2971 u26 26),(R Z6920 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3313 u124 124),(R Z7309 u16 16),(R u1 Z36 1)⟩,⟨Z775,Z4293,Z775,Z775⟩,⟨Z1576,(R Z5148 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2311 45),Z6092,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z193,Z3495,(R Z7395 u16 16),Z193⟩,⟨Z1002,(R (R Z4694 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1780,Z5276,Z1780,Z1780⟩,⟨(R u49 Z2499 49),(R Z6400 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z360,Z3710,Z7755,Z360⟩,⟨(R u94 Z1141 94),Z4857,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1975,Z5482,Z1975,Z1975⟩,⟨(R u49 Z2687 49),Z6758,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u43 Z525 43),Z3885,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u94 (R u90 Z1344 90) 94),Z5010,(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5784 u56 56) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 (R u91 Z3045 91) 107),Z6959,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,(R Z7328 u16 16),(R u65 Z68 65)⟩,⟨Z828,(R (R Z4356 u56 56) u120 120),Z828,Z828⟩,⟨(R u87 Z1612 87),(R Z5167 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2329,(R Z6172 u16 16),Z2329,Z2329⟩⟩,⟨⟨Z247,Z3546,Z7430,Z247⟩,⟨Z1027,Z4734,Z1027,Z1027⟩,⟨Z1853,Z5312,Z1853,Z1853⟩,⟨(R u113 Z2521 113),Z6472,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z385,Z3762,Z385,Z385⟩,⟨(R u87 Z1189 87),(R (R Z4890 u56 56) u120 120),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1996,Z5711,Z1996,Z1996⟩,⟨Z2754,(R Z6792 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z586 u16 16),Z4042,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1408 91),(R (R Z5032 u56 56) u120 120),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2217 43),(R (R Z5828 u56 56) u120 120),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3119 45),(R Z7026 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3392,(R Z7349 u16 16),(R u65 Z130 65)⟩,⟨(R Z908 u26 26),Z4552,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u94 Z1654 94),(R Z5192 u78 78),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2363 109),(R Z6253 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z289,Z3610,(R Z7563 u64 64),Z289⟩,⟨(R Z1065 u23 23),(R Z4763 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1879,Z5380,Z1879,Z1879⟩,⟨(R u113 Z2554 113),Z6564,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z402,Z3818,Z402,Z402⟩,⟨Z1218,(R Z4916 u78 78),Z1218,Z1218⟩,⟨Z2049,Z5738,Z2049,Z2049⟩,⟨Z2801,Z6863,Z2801,Z2801⟩⟩,⟨⟨Z616,Z4114,Z616,Z616⟩,⟨(R u91 Z1447 91),(R Z5063 u78 78),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u107 Z2236 107),(R (R Z5864 u56 56) u120 120),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7174 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3239,(R Z7296 u16 16),(R u65 Z20 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z4194,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u94 (R u90 Z1546 90) 94),(R Z5097 u78 78),(R u94 (R u90 Z1546 90) 94),(R u94 (R u90 Z1546 90) 94)⟩,⟨(R u107 Z2273 107),Z6044,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z181,Z3456,(R (R Z7382 u16 16) u64 64),Z181⟩,⟨Z990,Z4644,Z990,Z990⟩,⟨Z1755,Z5261,Z1755,Z1755⟩,⟨Z2481,Z6340,Z2481,Z2481⟩⟩,⟨⟨Z335,Z3672,(R Z7672 u64 64),Z335⟩,⟨Z1125,Z4797,Z1125,Z1125⟩,⟨Z1950,(R (R Z5413 u56 56) u120 120),Z1950,Z1950⟩,⟨(R Z2651 u56 56),Z6696,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u90 Z488 90),Z3873,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u91 (R u90 Z1281 90) 91),Z4951,(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨Z2088,Z5767,Z2088,Z2088⟩,⟨Z2989,(R Z6925 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,(R Z7315 u16 16),(R u1 Z40 1)⟩,⟨Z810,(R (R Z4299 u56 56) u120 120),Z810,Z810⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5152 u78 78),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2315 109),(R Z6108 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3501,Z7401,(R u1 Z206 1)⟩,⟨Z1006,Z4708,Z1006,Z1006⟩,⟨(R u43 Z1789 43),Z5290,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2507 113),Z6424,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z372,Z3716,Z7799,Z372⟩,⟨(R u87 Z1177 87),Z4863,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1982,(R (R Z5490 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u49 Z2700 49),(R Z6767 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z547 107),(R Z3980 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u94 (R u90 Z1350 90) 94),Z5014,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨Z2177,(R (R Z5798 u56 56) u120 120),Z2177,Z2177⟩,⟨(R u60 Z3067 60),(R Z6970 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨Z87,Z3357,(R Z7332 u16 16),Z87⟩,⟨(R u49 (R u1 Z849 1) 49),Z4368,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5173 u78 78),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2333 45),Z6188,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z258,Z3557,Z7449,Z258⟩,⟨Z1031,Z4742,Z1031,Z1031⟩,⟨Z1861,Z5364,Z1861,Z1861⟩,⟨(R u49 Z2526 49),Z6488,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z390,Z3767,Z390,Z390⟩,⟨(R u87 Z1193 87),(R (R Z4899 u56 56) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2017,Z5716,Z2017,Z2017⟩,⟨Z2768,Z6801,Z2768,Z2768⟩⟩,⟨⟨(R Z591 u16 16),Z4064,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u91 Z1412 91),Z5040,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2223 43),Z5837,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3137 109),(R Z7053 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z159,Z3397,(R Z7354 u16 16),Z159⟩,⟨(R u90 Z926 90),Z4568,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u94 Z1664 94),Z5201,(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6265 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z296,Z3616,Z7576,Z296⟩,⟨(R u87 Z1082 87),Z4768,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1884,Z5384,Z1884,Z1884⟩,⟨(R u113 Z2558 113),Z6608,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨(R (R Z1225 u23 23) u56 56),Z4921,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2054,(R (R Z5743 u56 56) u120 120),Z2054,Z2054⟩,⟨(R u87 Z2829 87),Z6872,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4128 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1477,(R Z5068 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2240 107),Z5960,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7178 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3262,(R Z7301 u16 16),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z4234,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u94 Z1554 94),(R Z5139 u78 78),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u45 Z2299 45),Z6060,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z185,Z3463,(R (R Z7387 u16 16) u64 64),Z185⟩,⟨Z994,Z4675,Z994,Z994⟩,⟨Z1771,Z5266,Z1771,Z1771⟩,⟨Z2485,Z6356,Z2485,Z2485⟩⟩,⟨⟨(R u87 Z343 87),Z3682,(R Z7684 u64 64),(R u87 Z343 87)⟩,⟨(R u94 Z1130 94),Z4808,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1959,Z5458,Z1959,Z1959⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6715 u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z500,Z3877,Z500,Z500⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (R Z4962 u56 56) u120 120),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨Z2097,Z5772,Z2097,Z2097⟩,⟨Z2999,(R Z6930 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,(R (R Z7319 u16 16) u64 64),(R u1 Z44 1)⟩,⟨Z820,Z4328,Z820,Z820⟩,⟨(R u91 Z1604 91),(R Z5157 u78 78),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2320 109),Z6124,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3517,Z7413,(R u65 Z226 65)⟩,⟨Z1016,(R (R Z4717 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u107 Z1818 107),(R (R Z5299 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3733,(R Z7842 u64 64),(R Z377 u16 16)⟩,⟨(R u87 Z1181 87),(R (R Z4872 u56 56) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1988,(R (R Z5499 u56 56) u120 120),Z1988,Z1988⟩,⟨(R u113 Z2714 113),(R Z6775 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4010,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u90 Z1357 90),Z5020,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2203,(R (R Z5807 u56 56) u120 120),Z2203,Z2203⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6981 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3375,(R Z7338 u16 16),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4536,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1630,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1630,Z1630⟩,⟨(R u45 Z2337 45),(R Z6232 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z263,Z3582,(R Z7482 u64 64),Z263⟩,⟨Z1036,(R (R Z4747 u56 56) u120 120),Z1036,Z1036⟩,⟨Z1866,(R (R Z5369 u56 56) u120 120),Z1866,Z1866⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z394,Z3794,Z394,Z394⟩,⟨(R u87 Z1197 87),(R Z4905 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2032,Z5723,Z2032,Z2032⟩,⟨Z2780,Z6823,Z2780,Z2780⟩⟩,⟨⟨Z605,Z4084,Z605,Z605⟩,⟨(R u60 Z1432 60),(R (R Z5047 u56 56) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2227 107),(R (R Z5849 u56 56) u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),(R Z7057 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z163,Z3417,(R Z7358 u16 16),Z163⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4574 u56 56) u120 120),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1669,Z5206,Z1669,Z1669⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6284 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z300,Z3620,Z7608,Z300⟩,⟨Z1098,Z4775,Z1098,Z1098⟩,⟨Z1888,Z5395,Z1888,Z1888⟩,⟨(R u49 Z2588 49),Z6632,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1230 87),Z4929,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2062,(R (R Z5749 u56 56) u120 120),Z2062,Z2062⟩,⟨(R u49 Z2902 49),(R Z6901 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4156 u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1490 u30 30),(R Z5077 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2244 43),Z5980,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u94 Z3199 94),(R Z7183 u16 16),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39271 ok39271)
