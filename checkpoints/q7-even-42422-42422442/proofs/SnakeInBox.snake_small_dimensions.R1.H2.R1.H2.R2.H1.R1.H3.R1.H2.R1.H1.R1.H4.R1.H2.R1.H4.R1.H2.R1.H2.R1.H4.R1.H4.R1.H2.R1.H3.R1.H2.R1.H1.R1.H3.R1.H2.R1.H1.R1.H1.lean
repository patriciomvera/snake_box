import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s34638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 936838893184614436) (lf 57349)) (node (lf 105014166282395) (lf 9371810759746200797200) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026797) (lf 1144016568389681196) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056347) (lf 134154579509304) (lf 2056347) (lf 2056347))) (node (node (lf 79790579942186610048679940) (lf 3375433) (lf 1099005863165591656) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 954846689524023320) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115624304816) (lf 9371810780636921724982) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443613413) (lf 8560054936911655288840) (lf 16443613413) (lf 16443613413))) (node (node (lf 81605370723237347941498886) (lf 3449251) (lf 6936768498711723900970) (lf 81605370723237347941498886)) (node (lf 26941189349391) (lf 13825064988) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 116562057658446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 9002749775282748817420) (lf 1957999) (lf 1957999))) (node (node (lf 10182728842672787832836) (lf 13826023502) (lf 1062952873400696888) (lf 10182728842672787832836)) (node (lf 103366039732372) (lf 10604183582) (lf 103366039732372) (lf 103366039732372)) (node (lf 8117540287063797563540) (lf 90170691674148) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443613405) (lf 87970460139534) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 1597575) (lf 3162407) (lf 792727003643379754) (lf 1597575)) (node (lf 123705863905425) (lf 10200776728) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823350956091) (lf 123153356161068) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843423) (lf 6124949611188743929864) (lf 1843423) (lf 1843423))) (node (node (lf 110512261243017) (lf 3424597) (lf 792723698129174564) (lf 110512261243017)) (node (lf 128104984289447) (lf 139648178307096) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115943859833552900) (lf 864793391090106426) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 7231970428395444469768) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898505) (lf 1144021517937393688) (lf 7010609518202224869418) (lf 44531361898505)) (node (lf 61026049777679) (lf 9371702681051725103134) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 1004379691844468744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 8781415867995595816972) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 7084234350616960499728) (lf 9003074060844199149628) (lf 10671562903)) (node (lf 105015642742935) (lf 1144006672784932904) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023635) (lf 1004396186398179364) (lf 2023635) (lf 2023635)) (node (lf 1148555360443678942) (lf 6936768483318561112078) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630683653) (lf 3195187) (lf 1044931881311469616) (lf 4630683653)) (node (lf 1351717) (lf 9371702677753190219800) (lf 1351717) (lf 1351717)) (node (lf 69823216607263) (lf 12885426222) (lf 69823216607263) (lf 69823216607263)) (node (lf 942183) (lf 747685508200841224) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3440993) (lf 7674692301558441803812) (lf 11476770955)) (node (lf 90068884478223274941366282) (lf 3087368220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 9371954898024021098554) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608430249) (lf 720657313635139596) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114908697059465) (lf 1597484) (lf 8707908131370195288106) (lf 114908697059465)) (node (lf 11215908654132681343016) (lf 7084369466302363254814) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53331750412305) (lf 950340894631034892) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523800691) (lf 846753699786588172) (lf 8523800691) (lf 8523800691))) (node (node (lf 10330573028832560988168) (lf 7084261372214724771856) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11511056563710617518104) (lf 900812292504485928) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8120901705) (lf 1004407181648838694) (lf 8120901705) (lf 8120901705)) (node (lf 3293443) (lf 747685509006147604) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3277117) (lf 855787294031331388) (lf 4764803079)) (node (lf 100616656707719) (lf 819738703118647320) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 1144030862041055278) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 7010501413119470108680) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 80999653353768227677749252) (lf 3342701) (lf 7010555472807673069606) (lf 80999653353768227677749252)) (node (lf 59927477723179) (lf 1144014369366392860) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595131529) (lf 113263120072776) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 936836692819181580) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674638247921714299016) (lf 12483584058) (lf 8560172052492199690288) (lf 7674638247921714299016)) (node (lf 11289920815357025861650) (lf 900806794946347038) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 942163) (lf 1004392886386851854) (lf 942163) (lf 942163)) (node (lf 113643491687329514818043960) (lf 8560145011103226118156) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627467) (lf 1008885487811018768) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 139646432821292) (lf 105016045559963) (lf 105016045559963)) (node (lf 1007691) (lf 1062972119015325738) (lf 1007691) (lf 1007691)) (node (lf 3375377) (lf 7010528441314304147476) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 1098968479770247204) (lf 155655)) (node (lf 8191075032088930599054) (lf 113259361976336) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658630518499585654812) (lf 13422362668) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 6510321741) (lf 1062972120223285308) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869320014209030) (lf 3539273) (lf 6936723459416915230756) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 1143997876692156440) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115489988768) (lf 113261912113206) (lf 106115489988768) (lf 106115489988768)) (node (lf 16443547813) (lf 6936768480020026228744) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124972175) (lf 3416479) (lf 8781442906086034505770) (lf 113810124972175)) (node (lf 61026184060967) (lf 14227767324) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 13825409102) (lf 59928551661581) (lf 59928551661581)) (node (lf 13503584176538450182222) (lf 6936723446222775697420) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10268876947) (lf 15033983072) (lf 8707718990081450033212) (lf 10268876947)) (node (lf 134153036398740) (lf 819747494782402600) (lf 134153036398740) (lf 134153036398740)) (node (lf 729159) (lf 116009886548010) (lf 729159) (lf 729159)) (node (lf 137455329968348) (lf 6493992582353198022670) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 1335443) (lf 3309863) (lf 855777398426681386) (lf 1335443)) (node (lf 1008894837821472912) (lf 7084261376612771282968) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 35738356146207) (lf 139646433427500) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843297) (lf 630578718380752904) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793297612932) (lf 3408215) (lf 8707655926492527198244) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 819741997224149020) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026930679425286276) (lf 12482871354) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 8781496930589865377800) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398541) (lf 10939367452) (lf 8707709972986590625834) (lf 44533509398541)) (node (lf 1450033) (lf 86866519228446) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 1004393985495842824) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306045013) (lf 6936768482219049484300) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10671546503) (lf 684626316250775568) (lf 10671546503) (lf 10671546503)) (node (lf 1107986125593821334) (lf 819747499211669544) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826967) (lf 950362886474530852) (lf 1826967) (lf 1826967)) (node (lf 9408965512754617893054) (lf 7674647253467540111374) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3326259) (lf 846774597218435122) (lf 11074084997)) (node (lf 10773348921001831055364) (lf 1008889885857513496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 140200686117051) (lf 13422362670) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892581) (lf 87970057486344) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3539297) (lf 9002857874867945439268) (lf 13624270987)) (node (lf 128655344099490) (lf 116553870049308) (lf 128655344099490) (lf 128655344099490)) (node (lf 57729796874309) (lf 7600959383852160712768) (lf 57729796874309) (lf 57729796874309)) (node (lf 1049465172316979368) (lf 7010429357724455305228) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520417976457) (lf 13087211566) (lf 1044931877552980016) (lf 88520417976457)) (node (lf 106114751733905) (lf 7084387480700872769566) (lf 106114751733905) (lf 106114751733905)) (node (lf 53331750363153) (lf 950352989259120652) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783987) (lf 1044912086343680012) (lf 17114783987) (lf 17114783987))) (node (node (lf 972865490711134356) (lf 92368640737296) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11511308769138242289688) (lf 954855488033030184) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 14564368585) (lf 950357389318963242) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 87970862792724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 1062952876890751036) (lf 9597689991)) (node (lf 1035920284480454790) (lf 8264979098121896673304) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362592313) (lf 983086) (lf 4362592313) (lf 4362592313)) (node (lf 7047258181) (lf 6494001586253917896712) (lf 7047258181) (lf 7047258181))) (node (node (lf 79174300680324) (lf 3342703) (lf 846767993437749286) (lf 79174300680324)) (node (lf 59926672416805) (lf 12482723868) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 139651399532616) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 1098966279404814348) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 900827140743299136) (lf 846774590507515954) (lf 3422724115)) (node (lf 16308986035) (lf 1144001175227039774) (lf 16308986035) (lf 16308986035)) (node (lf 1990867) (lf 1004399483456716814) (lf 1990867) (lf 1990867)) (node (lf 8255332411) (lf 9002893890470824935436) (lf 8255332411) (lf 8255332411))) (node (node (lf 10478164980977407000588) (lf 7084369458605781860368) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911276715) (lf 100060658843692) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827037) (lf 122607358115888) (lf 1827037) (lf 1827037)) (node (lf 3522833) (lf 8560081965106489327636) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 91270202982438) (lf 1106053)) (node (lf 8191210140077751713934) (lf 9664659472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559227) (lf 139646433067052) (lf 12953559227) (lf 12953559227)) (node (lf 6241755165) (lf 1099000917376532542) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370119) (lf 3457357) (lf 6567806592340562624548) (lf 110511187370119)) (node (lf 31339370061833) (lf 9371873814539030609944) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630403) (lf 12214796342) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 6936777487219280986120) (lf 7047274567) (lf 7047274567))) (node (node (lf 927828394321764490) (lf 107212047745040) (lf 7674647268860702900266) (lf 927828394321764490)) (node (lf 34637770743847) (lf 1144037459110920220) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114947084) (lf 1008922872817385556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773452495) (lf 6567806579146423091212) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954846693886673028) (lf 1335416) (lf 8707746011679214305340) (lf 954846693886673028)) (node (lf 65424767508531) (lf 11274649640) (lf 65424767508531) (lf 65424767508531)) (node (lf 974871) (lf 122608164274236) (lf 974871) (lf 974871)) (node (lf 1126034063100707004) (lf 6936723447322287325198) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 872488965) (lf 3244331) (lf 1062942981286101034) (lf 872488965)) (node (lf 303139) (lf 6715371531134182948888) (lf 303139) (lf 303139)) (node (lf 34638576148511) (lf 100063611633710) (lf 34638576148511) (lf 34638576148511)) (node (lf 8302034753247350751392) (lf 7674476113383164837896) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1006739467) (lf 3539287) (lf 8707664933691781955620) (lf 1006739467)) (node (lf 1044928033423917192) (lf 86869471903772) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302198343) (lf 927843785873408058) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 8707800026287440527368) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090457605750796) (lf 1597468) (lf 7674701312056231444522) (lf 10035389090457605750796)) (node (lf 35737416622121) (lf 819741997224280094) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125265038) (lf 122604673761288) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1675405039932047444) (lf 8707655913298387664908) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 31337759301653) (lf 79167924437008) (lf 31337759301653) (lf 31337759301653)) (node (lf 66524816023607) (lf 102265856147496) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002143725928598) (lf 1044957720103157796) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8120967233) (lf 7231970431693979353102) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 1062947379332612146) (lf 13221601413)) (node (lf 1026913085091496068) (lf 837753097467314200) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 105015911309471) (lf 8053686318) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876131) (lf 1044923083607834632) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3211625) (lf 8707908128071660404772) (lf 1155085)) (node (lf 26941055131685) (lf 102258474074140) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 113262583201856) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 747685508469276684) (lf 7449976939) (lf 7449976939))) (node (node (lf 114909770817677) (lf 12214255651) (lf 7231970450385677025328) (lf 114909770817677)) (node (lf 12886352016) (lf 837756400163045406) (lf 12886352016) (lf 12886352016)) (node (lf 123709085524113) (lf 122604942196748) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 7231970430594467725324) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 864770297587662864) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 139649252048936) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 1004406082405629994) (lf 14564270233) (lf 14564270233)) (node (lf 3293449) (lf 1044923084413141012) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 1044942876427747396) (lf 13356032135)) (node (lf 26940786663461) (lf 864774696439644184) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362575921) (lf 8264979114614571089974) (lf 4362575921) (lf 4362575921)) (node (lf 7315693605) (lf 8560036922513145774088) (lf 7315693605) (lf 7315693605))) (node (node (lf 9463480452) (lf 3228021) (lf 7674692302657953431590) (lf 9463480452)) (node (lf 33538124849165) (lf 12885426204) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443753096) (lf 116556286296140) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 6567779557548658819084) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 1008913531800387648) (lf 8707709977384637136946) (lf 10403094675)) (node (lf 16443220147) (lf 9371873817837565493278) (lf 16443220147) (lf 16443220147)) (node (lf 64327672045637) (lf 1004407180038225934) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056379) (lf 9003056020057410568204) (lf 2056379) (lf 2056379))) (node (node (lf 10478164998020038557708) (lf 7084387473004291375120) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 138001260109995) (lf 1144014369366392876) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810587) (lf 1044957720908464176) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 747687708834709540) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1044926383753330726) (lf 1597573)) (node (lf 106113677910161) (lf 83565836730392) (lf 106113677910161) (lf 106113677910161)) (node (lf 1564735) (lf 14227767340) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1071986468652433516) (lf 794719) (lf 794719))) (node (node (lf 110512261111941) (lf 3457359) (lf 7674611236765148987428) (lf 110512261111941)) (node (lf 97318121824421) (lf 123155503644696) (lf 97318121824421) (lf 97318121824421)) (node (lf 55531042086981) (lf 864793388137316410) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927719) (lf 936823494652919816) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 864780748853870616) (lf 882798990016839722) (lf 9346855575561)) (node (lf 61027123585067) (lf 756691601904173086) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028331806735) (lf 15033368672) (lf 61028331806735) (lf 61028331806735)) (node (lf 139654017630414) (lf 7231889365801174908940) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1677910023) (lf 139651063988344) (lf 8707908141265799938108) (lf 1677910023)) (node (lf 93696104703966975552176150) (lf 864783491727212584) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777863) (lf 130852622024787) (lf 1777863) (lf 1777863)) (node (lf 8523735103) (lf 765690005736996878) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 96767761121328) (lf 1409392645)) (node (lf 1351843) (lf 7822176175558769311768) (lf 1351843) (lf 1351843)) (node (lf 69823216705567) (lf 1008908577555300398) (lf 69823216705567) (lf 69823216705567)) (node (lf 843877) (lf 720657313366704136) (lf 843877) (lf 843877))) (node (node (lf 1812062219) (lf 3473755) (lf 1062939679261130788) (lf 1812062219)) (node (lf 25841543503883) (lf 1008898681950502940) (lf 25841543503883) (lf 25841543503883)) (node (lf 13490512007) (lf 954865383637680186) (lf 13490512007) (lf 13490512007)) (node (lf 13282128667113555558440) (lf 6124958620587021942796) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 97316511015053) (lf 13086851116) (lf 7674728333653995716650) (lf 97316511015053)) (node (lf 26941055115281) (lf 10603577374) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412365) (lf 1004417075240370184) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 6936777489418304241676) (lf 2007269) (lf 2007269))) (node (node (lf 10330428896601853558792) (lf 9663905808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901717) (lf 1004396186532397094) (lf 8120901717) (lf 8120901717)) (node (lf 3219847) (lf 8781496933888400261134) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3391803) (lf 114359947362360) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 1143997876691910680) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 864796144299327646) (lf 1144027563506122798) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990891) (lf 6125057697579801018376) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3342697) (lf 7010528451209908797478) (lf 24740957921293)) (node (lf 33538124898341) (lf 139646432821276) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877768) (lf 123158187999296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449960491) (lf 87970325921804) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844559497) (lf 107214598504502) (lf 8781496952580097933360) (lf 114910844559497)) (node (lf 63225610002451) (lf 7822284265248361283614) (lf 63225610002451) (lf 63225610002451)) (node (lf 1008921229322158224) (lf 1044957718492545036) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121131113) (lf 8781496932788888633356) (lf 8121131113) (lf 8121131113))) (node (node (lf 10671579283) (lf 1143993478645383184) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 105557411610668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761883) (lf 950373881993625642) (lf 761883) (lf 761883)) (node (lf 3326221) (lf 6494001592850987663380) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271621) (lf 3260741) (lf 1044949473497514064) (lf 13745036271621)) (node (lf 31339370061863) (lf 864774699392434200) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691421857) (lf 7379562420672666271798) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906709733) (lf 6936741458422261956616) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789811215) (lf 3252619) (lf 7674701309857208188966) (lf 43432789811215)) (node (lf 90671650296583557193433100) (lf 622620) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772278987) (lf 983116) (lf 15772278987) (lf 15772278987)) (node (lf 1639370194860736556) (lf 7674584201973245181964) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 46730922074131) (lf 1144021520621748288) (lf 855787287454646328) (lf 46730922074131)) (node (lf 12684927125) (lf 9371900839435329765406) (lf 12684927125) (lf 12684927125)) (node (lf 102762974726248130400632852) (lf 1071979316391034894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315707) (lf 738678309348737038) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777399822) (lf 864770298393133072) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150619963546) (lf 954865381221548076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056403) (lf 122608297689144) (lf 2056403) (lf 2056403)) (node (lf 3424537) (lf 90170691354660) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 1044925284241702948) (lf 90117)) (node (lf 105014166282383) (lf 109960827043856) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026781) (lf 12885426220) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956932425629850) (lf 1004407183125233724) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79791760533807327459983364) (lf 3408201) (lf 1099008062188847212) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 1008889885857775640) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115624304800) (lf 109963377180726) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676933) (lf 8707628889501600137224) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 3539321) (lf 7231916403891613597738) (lf 87420906365067)) (node (lf 61026184060971) (lf 113257751363612) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162629) (lf 954876378753957966) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076637231) (lf 6272640659568023879692) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10182981044251920580612) (lf 1008922877850550356) (lf 1071960072789655608) (lf 10182981044251920580612)) (node (lf 134153036513444) (lf 139648580960286) (lf 134153036513444) (lf 134153036513444)) (node (lf 9003002018649834406036) (lf 122606553661476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443613373) (lf 846764700405825550) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 1204363) (lf 3211559) (lf 801734202898137130) (lf 1204363)) (node (lf 123708011454617) (lf 83570937004056) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356211759) (lf 1144037459110920236) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827023) (lf 6272523563778688778248) (lf 1827023) (lf 1827023))) (node (node (lf 6198790635083801870468) (lf 3473749) (lf 6936768495413189017636) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 1143997876692516888) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111478853765) (lf 9371810782835944980538) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 7674692286165279014920) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398543) (lf 13086588956) (lf 7231970447087142141994) (lf 44533509398543)) (node (lf 61027123585039) (lf 86864505962526) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644899552838074382) (lf 1004380791356112904) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224480056519836713138) (lf 9002776796880513089548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893319) (lf 684626313297985552) (lf 7674728344649111994430) (lf 10268893319)) (node (lf 855784546461073558) (lf 7084369471799921393704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728663) (lf 950356289404665892) (lf 1728663) (lf 1728663)) (node (lf 1148555360443547838) (lf 8560081961807954444302) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630814725) (lf 3227955) (lf 1062946279820984368) (lf 4630814725)) (node (lf 10773096719422698307588) (lf 819738698689380376) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 96114251522628260181950494) (lf 105561169854510) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 942187) (lf 765699906710355976) (lf 942187) (lf 942187))) (node (node (lf 13624254603) (lf 3473761) (lf 8560136017098110894116) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 100059182366748) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259987013) (lf 12483231802) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474212521) (lf 6272559594774731063308) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97317584773263) (lf 123158389325870) (lf 9003083058147849257002) (lf 97317584773263)) (node (lf 11215841098488869093392) (lf 100066161770526) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750395977) (lf 122606285062156) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986896951) (lf 855760899175546892) (lf 7986896951) (lf 7986896951))) (node (node (lf 10330573028832560971784) (lf 86871082516496) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11511308769138242404392) (lf 11274911784) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 5973286937) (lf 1071979318001647654) (lf 5973286937) (lf 5973286937)) (node (lf 3318163) (lf 765699907515662356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617368583) (lf 3162431) (lf 882808891795603516) (lf 2617368583)) (node (lf 127005875314855) (lf 9371765728147973521432) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356260921) (lf 15033172014) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876069) (lf 7674584199774221926408) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 8560081975002093977638) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 864793387331960860) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668971721) (lf 116561655005256) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 1044923083876270092) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674638256168252850312) (lf 13087752250) (lf 8560226095687728234544) (lf 7674638256168252850312)) (node (lf 12550856883) (lf 1008893184392658974) (lf 12550856883) (lf 12550856883)) (node (lf 679955) (lf 1004393985898496014) (lf 679955) (lf 679955)) (node (lf 2056315) (lf 8707718963693170966540) (lf 2056315) (lf 2056315))) (node (node (lf 837756402512576650) (lf 9664053264) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648939) (lf 837769590141796396) (lf 103916399648939) (lf 103916399648939)) (node (lf 614427) (lf 1071972721200316458) (lf 614427) (lf 614427)) (node (lf 3408145) (lf 8781415872393642328084) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155659) (lf 3408159) (lf 765703206855852070) (lf 155659)) (node (lf 8191210140627843104918) (lf 116557896908816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1423172670715281452) (lf 109959216431148) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510321693) (lf 1071979319478042684) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605869320014209028) (lf 3375437) (lf 8560036937906308562980) (lf 79791760605869320014209028)) (node (lf 31338833158153) (lf 8265069170114444247064) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 116560447045686) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 7231916385199915925512) (lf 15369543845) (lf 15369543845))) (node (node (lf 711647915559436422) (lf 3359103) (lf 9002803834970951778346) (lf 711647915559436422)) (node (lf 34637904994319) (lf 116556286296092) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947140) (lf 139651802185806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538450182190) (lf 8707610877302113878028) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10268876933) (lf 1144037461594194016) (lf 8781505966376422457404) (lf 10268876933)) (node (lf 1499191) (lf 837761893560320040) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 122606956314666) (lf 729111) (lf 729111)) (node (lf 137455329968316) (lf 6936714440123032567822) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 1597587) (lf 3326247) (lf 882798996190953514) (lf 1597587)) (node (lf 1008911880453079192) (lf 8264852997332330070040) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 69823350956079) (lf 837769590141796398) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600517712) (lf 6936606350433440595976) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7379454317793767399558) (lf 3424599) (lf 8781442902787499622436) (lf 7379454317793767399558)) (node (lf 128104984289417) (lf 927828389891653660) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670170696942895236) (lf 102262635069498) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781927) (lf 7674701293364533772296) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398537) (lf 13086851100) (lf 8781496949281563050026) (lf 44533509398537)) (node (lf 26941189365801) (lf 10603560990) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092566125297862) (lf 950352988990685192) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1675405039932162148) (lf 7010555458514021908492) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 12282224791) (lf 9371630615761105649680) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220062870) (lf 9371765736944066543656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023623) (lf 1004406082002976804) (lf 2023623) (lf 2023623)) (node (lf 8523817057) (lf 846754799298215950) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 882803394237464626) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 10200907800) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691372703) (lf 109959216431150) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925349) (lf 846764700003172360) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 3162467) (lf 7674701308757696561188) (lf 11476885643)) (node (lf 128654337392778) (lf 360476) (lf 128654337392778) (lf 128654337392778)) (node (lf 44535120437257) (lf 109964048269376) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541313192) (lf 7674512144379207122956) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 97316510998665) (lf 837769597188259894) (lf 1062946276330897456) (lf 97316510998665)) (node (lf 105564995911824) (lf 7822257243650597011486) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085573321) (lf 1004396184787566604) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880247) (lf 1062926485121597452) (lf 16577880247) (lf 16577880247))) (node (node (lf 972861642219094152) (lf 79167924568080) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1531963) (lf 123156577386536) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 116009885696042) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 846764700808478740) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 1071960076145508412) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 102264782405656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362592305) (lf 17046683694) (lf 4362592305) (lf 4362592305)) (node (lf 7047258149) (lf 747672308692598792) (lf 7047258149) (lf 7047258149))) (node (node (lf 79174300680324) (lf 3482023) (lf 1044926379994841126) (lf 79174300680324)) (node (lf 33538393350157) (lf 102262634922012) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560226109437932765320) (lf 13825065036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 6125057699778824273932) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422773267) (lf 105564055633984) (lf 7010609522600271380530) (lf 3422773267)) (node (lf 8929061901273685835922) (lf 8265069173412979130398) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728659) (lf 116008006647822) (lf 1728659) (lf 1728659)) (node (lf 2089211) (lf 8707800028486463782924) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020038606868) (lf 819734302119346192) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105015911211163) (lf 927841584031383596) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810643) (lf 950362887279837232) (lf 1810643) (lf 1810643)) (node (lf 3358995) (lf 846758097833099284) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 846768000148668454) (lf 1138821)) (node (lf 88521357598865) (lf 139647641436176) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953559227) (lf 13825065004) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 1099000917779185732) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261111943) (lf 3359055) (lf 765702100364902436) (lf 110512261111943)) (node (lf 57728186064937) (lf 8265096191712208519192) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663171) (lf 139650191573046) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 7674647250169005228040) (lf 7047274535) (lf 7047274535))) (node (node (lf 927828394321764486) (lf 10939924496) (lf 8707664936990316838954) (lf 927828394321764486)) (node (lf 25841409253391) (lf 983068) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114897932) (lf 9371954912317672259668) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139654017663206) (lf 765688906225369100) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1237015) (lf 983107) (lf 8781532987974186729532) (lf 1237015)) (node (lf 34638441930791) (lf 92367030157352) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038938879508502) (lf 122608298491966) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 134156258083004) (lf 7674593210272011567118) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1409359877) (lf 3260715) (lf 1071950180540858410) (lf 1409359877)) (node (lf 319523) (lf 6862945483724127797272) (lf 319523) (lf 319523)) (node (lf 69823216705591) (lf 1144014369366392878) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013431976714764448) (lf 720654014831771656) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1812045835) (lf 3359067) (lf 846766893926121508) (lf 1812045835)) (node (lf 1044931881915957384) (lf 1144001175226662940) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 98531217785703672605851654) (lf 9371873833230728282170) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 8781587002582412951560) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10035389090457605734408) (lf 139651063988252) (lf 8560145027595900534826) (lf 10035389090457605734408)) (node (lf 26941189333009) (lf 837756396002197534) (lf 26941189333009) (lf 26941189333009)) (node (lf 8781650092016033906830) (lf 1004406080123928584) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662549) (lf 8781442889593360089100) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301641) (lf 837748699420655632) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772715033) (lf 837761897721184296) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777753) (lf 1062972118612672548) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 7674692289463813898254) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 103364830920760) (lf 11074183301)) (node (lf 1368103) (lf 1008889885857529880) (lf 1368103) (lf 1368103)) (node (lf 140200551866551) (lf 139646433067054) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925351) (lf 1062937482117349384) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 3228009) (lf 9003056033251550101540) (lf 15944059559947)) (node (lf 33538393350187) (lf 113254932529180) (lf 33538393350187) (lf 33538393350187)) (node (lf 57730333745161) (lf 927847084408291392) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742763) (lf 765699906978791436) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559501) (lf 12215148598) (lf 7674692308155511570480) (lf 114910844559501)) (node (lf 105564995911824) (lf 9371783745845017919518) (lf 105564995911824) (lf 105564995911824)) (node (lf 123159329751240) (lf 950362884863918092) (lf 123159329751240) (lf 123159329751240)) (node (lf 1144050111280365750) (lf 7674692288364302270476) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 2080612379) (lf 79169937834000) (lf 2080612379) (lf 2080612379)) (node (lf 34638576115755) (lf 1144006672785539112) (lf 34638576115755) (lf 34638576115755)) (node (lf 1008925627771322520) (lf 950363986388828202) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3326217) (lf 1062937482922655764) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 1062957274937262148) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 7600923333064909127704) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362543153) (lf 102266795671606) (lf 4362543153) (lf 4362543153)) (node (lf 7852564549) (lf 6494019600652427411464) (lf 7852564549) (lf 7852564549))) (node (node (lf 9664831620) (lf 3277173) (lf 8560136018197622521894) (lf 9664831620)) (node (lf 59927477723173) (lf 13422362652) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 1144030862041055308) (lf 1663051) (lf 1663051)) (node (lf 1639370194860933196) (lf 738667308461096972) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 12013707411) (lf 12886237248) (lf 8781496953679609561138) (lf 12013707411)) (node (lf 12013838485) (lf 8265096195010743402526) (lf 12013838485) (lf 12013838485)) (node (lf 64327135043605) (lf 1044951121556996110) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816755) (lf 8781713105571002810380) (lf 17114816755) (lf 17114816755))) (node (node (lf 1302559) (lf 837748700628860944) (lf 1302559) (lf 1302559)) (node (lf 7010609527555859234970) (lf 900822184887795756) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056415) (lf 1062972119417978928) (lf 2056415) (lf 2056415)) (node (lf 3293461) (lf 765702107344224292) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1062940782262845478) (lf 1138823)) (node (lf 123705863954577) (lf 819738698689249304) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356244535) (lf 116556286296108) (lf 35738356244535) (lf 35738356244535)) (node (lf 778319) (lf 5460866824533992112136) (lf 778319) (lf 778319))) (node (node (lf 92919001391241) (lf 3539279) (lf 8560054952304818077732) (lf 92919001391241)) (node (lf 92919941079177) (lf 1008889887468552216) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734412128261) (lf 7600923351756606799930) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986798631) (lf 1044909887320424456) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175854093) (lf 1008913529116033048) (lf 936842186350592042) (lf 26939175854093)) (node (lf 61026049810447) (lf 6715371534432717832222) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465414) (lf 139653010145376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144045712696983758) (lf 7674611223571009454092) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691192343) (lf 684626310076760080) (lf 8781695117560772362300) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 92364077383720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023641) (lf 130856850292846) (lf 2023641) (lf 2023641)) (node (lf 115457101795695841518534718) (lf 6936741461720796839950) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 846773497706807344) (lf 2483134469)) (node (lf 1368227) (lf 8264898033328603856920) (lf 1368227) (lf 1368227)) (node (lf 34638307647519) (lf 12482723886) (lf 34638307647519) (lf 34638307647519)) (node (lf 876645) (lf 6272559592575707807752) (lf 876645) (lf 876645))) (node (node (lf 2885804043) (lf 3318163) (lf 1098968476816965668) (lf 2885804043)) (node (lf 58827831894059) (lf 11274616860) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503843527) (lf 9371900854828492554298) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 6493893502061884063756) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 114908697059469) (lf 116561319460908) (lf 8560172049193664806954) (lf 114908697059469)) (node (lf 35737416605713) (lf 86869472034846) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523155985) (lf 1044957718224109576) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007253) (lf 7674647252368028483596) (lf 2007253) (lf 2007253))) (node (node (lf 10330573011789929414664) (lf 79172890492944) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524816023593) (lf 864783495485456424) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385241) (lf 1004399485067329574) (lf 5973385241) (lf 5973385241)) (node (lf 3227907) (lf 7674701296663068655630) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 127554087092280) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 6863008534118911098904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1144019871287689374) (lf 1008922871206674478) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1925315) (lf 6272631650169745866760) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 3178861) (lf 7674611237864660615206) (lf 42333143965709)) (node (lf 24741897609229) (lf 837769590141796380) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 12885884992) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7181262891) (lf 846764700271607820) (lf 7181262891) (lf 7181262891))) (node (node (lf 114910844690577) (lf 864793393975787578) (lf 9002857881465015205936) (lf 114910844690577)) (node (lf 11289668611578869858322) (lf 105563719991326) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 123159329702032) (lf 1062972117002059788) (lf 123159329702032) (lf 123159329702032)) (node (lf 8121131065) (lf 9002857861673805905932) (lf 8121131065) (lf 8121131065))) (node (node (lf 10671579275) (lf 837748699420803088) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550600218) (lf 5100650540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778267) (lf 1044951123436044330) (lf 778267) (lf 778267)) (node (lf 3162383) (lf 6494019607249497178132) (lf 3162383) (lf 3162383)))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 1098992669026058320) (lf 22541666230281)) (node (lf 26940786663433) (lf 900803493458673688) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691323553) (lf 864791189114060854) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443580645) (lf 7010528434717234380808) (lf 16443580645) (lf 16443580645))) (node (node (lf 43433863553039) (lf 3375481) (lf 8781713119864653971494) (lf 43433863553039)) (node (lf 90673421238059478307651596) (lf 8053686300) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 17046683724) (lf 13893197963) (lf 13893197963)) (node (lf 13429720636300764741676) (lf 8560027917512914272268) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190509587) (lf 13423370312) (lf 882808885621522488) (lf 46731190509587)) (node (lf 16443220133) (lf 123155906297886) (lf 16443220133) (lf 16443220133)) (node (lf 102762974708232082422267924) (lf 950352989795991572) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846250171) (lf 747685508603494414) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777367054) (lf 8265006115321614434320) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 9224218816401005428890) (lf 1008908577555300396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728667) (lf 127557509644344) (lf 1728667) (lf 1728667)) (node (lf 3522841) (lf 846766900637040676) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 1062939682751217700) (lf 155653)) (node (lf 105014032031887) (lf 9664299024) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064438813) (lf 105561169854508) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 1004417078730031164) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 6494001601647080685604) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 10201169944) (lf 31339370061861) (lf 31339370061861)) (node (lf 869299194305052832) (lf 12214435894) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15906676901) (lf 9002776794681489833992) (lf 15906676901) (lf 15906676901))) (node (node (lf 113809185431691) (lf 3187075) (lf 8560081977201117233194) (lf 113809185431691)) (node (lf 34637904994343) (lf 1144027563506122780) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 9371900865823608832078) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029808201775) (lf 6494001588452941152268) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10182981046450943836164) (lf 14228676692) (lf 7674701321951836094524) (lf 10182981046450943836164)) (node (lf 134153036513428) (lf 1144001175227400222) (lf 134153036513428) (lf 134153036513428)) (node (lf 9003002017000365523092) (lf 122606687879206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443482301) (lf 1062937482520002574) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 1335435) (lf 3227943) (lf 93469226237994) (lf 1335435)) (node (lf 123708011454609) (lf 1143997876691763224) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356211743) (lf 983084) (lf 35738356211743) (lf 35738356211743)) (node (lf 2089183) (lf 6493884492663606050824) (lf 2089183) (lf 2089183))) (node (node (lf 7379382255801213173892) (lf 3539285) (lf 7010555471708161441828) (lf 7379382255801213173892)) (node (lf 97318121808009) (lf 756691601501437980) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026937276696404162) (lf 109963645616186) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257831) (lf 8560136001704948105224) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175837705) (lf 107214597963804) (lf 7674692304856976687146) (lf 26939175837705)) (node (lf 91276186993368266130636814) (lf 819741997224263710) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 131405666967751) (lf 122606285029384) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 6567833600744187363340) (lf 2007157) (lf 2007157))) (node (node (lf 12282175639) (lf 8264825971336519286800) (lf 8560172060188781084734) (lf 12282175639)) (node (lf 1107989974220161190) (lf 8264961092519480180776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827015) (lf 1004399484933111844) (lf 1827015) (lf 1827015)) (node (lf 1148555359906676926) (lf 8707655914397899292686) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9463472261) (lf 3277107) (lf 1098975076840013872) (lf 9463472261)) (node (lf 10773348923201055662114) (lf 83567984345112) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 106115691405495) (lf 1144019866924613678) (lf 106115691405495) (lf 106115691405495)) (node (lf 942147) (lf 792721504474628104) (lf 942147) (lf 942147))) (node (node (lf 10403045515) (lf 3490145) (lf 8707709969688055742500) (lf 10403045515)) (node (lf 90068884532267569981440010) (lf 102258474057756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 40136939708425) (lf 139650460008506) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 6493920523659648335884) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114909770817679) (lf 1335342) (lf 6936777509209513541680) (lf 114909770817679)) (node (lf 11215908654132681310224) (lf 819742001653530654) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 44535388905489) (lf 950349690724188172) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523800679) (lf 882782497342423052) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954912905) (lf 7379454313390888255504) (lf 88520954912905) (lf 88520954912905)) (node (lf 11511308769138242404376) (lf 113260972589096) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 8120901657) (lf 950356289807319082) (lf 8120901657) (lf 8120901657)) (node (lf 3326211) (lf 792721505279934484) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 936852087324147772) (lf 4764852231)) (node (lf 819747502366670982) (lf 7084387477402337886232) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362592317) (lf 123153356161070) (lf 4362592317) (lf 4362592317)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017453136196747268) (lf 3211631) (lf 8707655927592038826022) (lf 81000834017453136196747268)) (node (lf 33538393350181) (lf 102259682131996) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035209) (lf 123158724870216) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 1062937482385784844) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674638256168252833928) (lf 107214866939962) (lf 9003056039848619868208) (lf 7674638256168252833928)) (node (lf 16308953267) (lf 10603823134) (lf 16308953267) (lf 16308953267)) (node (lf 1745107) (lf 950352989393338382) (lf 1745107) (lf 1745107)) (node (lf 8523833451) (lf 9002866868873060663308) (lf 8523833451) (lf 8523833451))) (node (node (lf 33537050976269) (lf 1143993478645399568) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648923) (lf 864791188308672556) (lf 103916399648923) (lf 103916399648923)) (node (lf 1007643) (lf 1071979318270083114) (lf 1007643) (lf 1007643)) (node (lf 3440913) (lf 9002776801278559600660) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 548875) (lf 3440927) (lf 792724804620124198) (lf 548875)) (node (lf 8191210140627843104910) (lf 123154966773776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1423172670715281436) (lf 622636) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 6241820749) (lf 1062972120357503038) (lf 6241820749) (lf 6241820749))) (node (node (lf 84122371432583) (lf 3391821) (lf 8707610890496253411364) (lf 84122371432583)) (node (lf 57728185999397) (lf 113259898847256) (lf 57728185999397) (lf 57728185999397)) (node (lf 581699) (lf 123157516910646) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 7674638242969750470664) (lf 1892455) (lf 1892455))) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 6936777505910978658346) (lf 7600770206283894702214)) (node (lf 61027123601455) (lf 15033171996) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344237589254090412032012) (lf 1144027563506466894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503516619794991923246) (lf 8781397853597086302220) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295441557) (lf 1144037463741677664) (lf 7674728343549600366652) (lf 14295441557)) (node (lf 34638441930803) (lf 864783491727196200) (lf 34638441930803) (lf 34638441930803)) (node (lf 680007) (lf 122607358967856) (lf 680007) (lf 680007)) (node (lf 137455329837244) (lf 8707601871202370748430) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 936842191719497770) (lf 7158066364012550996100)) (node (lf 1008911880453079184) (lf 86871619387416) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 69823350956063) (lf 864791188308672558) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709622460577) (lf 7010393326728413020168) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7379454317793767399556) (lf 3473751) (lf 9002803831672416895012) (lf 7379454317793767399556)) (node (lf 792726454291169416) (lf 1008893184392282140) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1026937276495052932) (lf 1144016568389828666) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 7674728314962298044424) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035244958226898321416) (lf 123158389325852) (lf 9002857878166480322602) (lf 10035244958226898321416)) (node (lf 35737416622125) (lf 86869472018462) (lf 35737416622125) (lf 35737416622125)) (node (lf 8191291231262545068174) (lf 1004396184519131144) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724918087124272316500) (lf 7231916387398939181068) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 6715326495144419672198) (lf 711647907975233552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558569) (lf 7084387486198430908456) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 1004407181514620964) (lf 1630359) (lf 1630359)) (node (lf 8523817025) (lf 936826793187803150) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 936846589766008882) (lf 10000375941)) (node (lf 11342749829) (lf 1143997876691894296) (lf 11342749829) (lf 11342749829)) (node (lf 140200686117047) (lf 123151745384494) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990885) (lf 882793497022201864) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3309923) (lf 8560145024297365651492) (lf 13624500363)) (node (lf 1053944578863022218) (lf 139646432804892) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933166948361) (lf 927847081589702720) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108407095464) (lf 8707529812508821061644) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 114908697043081) (lf 878304194132918326) (lf 1098975073886732336) (lf 114908697043081)) (node (lf 12886352040) (lf 8264979101420431556638) (lf 12886352040) (lf 12886352040)) (node (lf 114912858284177) (lf 950356287794053132) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114783975) (lf 1098955282677432332) (lf 17114783975) (lf 17114783975))) (node (node (lf 972865490711134344) (lf 819734300642869264) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638710399027) (lf 9371954888128416448552) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272265) (lf 122606955462698) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 882793497827508244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 1098981673909780540) (lf 11208351879)) (node (lf 1035927981061849222) (lf 837753101628162072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738222010417) (lf 139646433427502) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852630117) (lf 6936723444023752441864) (lf 7852630117) (lf 7852630117))) (node (node (lf 79174300680324) (lf 3178869) (lf 7010609516003201613862) (lf 79174300680324)) (node (lf 59927477755949) (lf 1144016568389681180) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262138234951729288) (lf 1008922871206674508) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 6272631652368769122316) (lf 15772246187) (lf 15772246187))) (node (node (lf 82814444134824463330082835) (lf 107215269232704) (lf 7674692309255023198258) (lf 82814444134824463330082835)) (node (lf 12685041829) (lf 113260301500446) (lf 12685041829) (lf 12685041829)) (node (lf 1744981) (lf 122605076414478) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 9002947933666353479692) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606860) (lf 100065222246416) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 138001528610987) (lf 12214255660) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810635) (lf 1004406082808283184) (lf 1810635) (lf 1810635)) (node (lf 3178773) (lf 7231970434992514236436) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 882796797167697958) (lf 1204357)) (node (lf 106113677910169) (lf 1143993478646005776) (lf 106113677910169) (lf 106113677910169)) (node (lf 1548475) (lf 113257751363628) (lf 1548475) (lf 1548475)) (node (lf 1843421) (lf 1071984269629177960) (lf 1843421) (lf 1843421))) (node (node (lf 84122371432581) (lf 3408207) (lf 6936741473815424745508) (lf 84122371432581)) (node (lf 57727649128457) (lf 116558433779736) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 1144014369366933558) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 846751500763332616) (lf 7986864231) (lf 7986864231))) (node (node (lf 927828394254614662) (lf 13087408144) (lf 846770192461004842) (lf 927828394254614662)) (node (lf 61026049810471) (lf 17046683676) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 14228062292) (lf 1695823) (lf 1695823)) (node (lf 131407344877774) (lf 6936741460621285212172) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1677910035) (lf 1597560) (lf 8707800054874742849596) (lf 1677910035)) (node (lf 34638307680295) (lf 819747494782418984) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 122609506451536) (lf 1777875) (lf 1777875)) (node (lf 2089087) (lf 8560036925811680657422) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 1098971778305130538) (lf 2483101701)) (node (lf 352291) (lf 7084306412609045069848) (lf 352291) (lf 352291)) (node (lf 34638576082975) (lf 864793387331960878) (lf 34638576082975) (lf 34638576082975)) (node (lf 1013431976714698912) (lf 6936615357632695353352) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 2885787659) (lf 3391835) (lf 855774093315080228) (lf 2885787659)) (node (lf 1044931881915941000) (lf 92362064068636) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 13893181639) (lf 8265096210403906191418) (lf 13893181639) (lf 13893181639)) (node (lf 13282196222757368004680) (lf 9002947931467330224136) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 79724190736521) (lf 13087522846) (lf 8707718980185845383210) (lf 79724190736521)) (node (lf 35737416622097) (lf 864777994169073694) (lf 35737416622097) (lf 35737416622097)) (node (lf 1712209) (lf 1004407179635572744) (lf 1712209) (lf 1712209)) (node (lf 2007283) (lf 9002803818478277361676) (lf 2007283) (lf 2007283))) (node (node (lf 31337759285257) (lf 864770297587531792) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136297) (lf 9371783751342576058408) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288981) (lf 1071979317867429924) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 8560136005003482988558) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3309881) (lf 104464342564920) (lf 13221666949)) (node (lf 30239724216359) (lf 10200924184) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551866527) (lf 13825065006) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990887) (lf 1071944681372106760) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932939) (lf 3260777) (lf 6494019617145101828134) (lf 42333143932939)) (node (lf 26941055131661) (lf 376860) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877828) (lf 116561118134336) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8255299691) (lf 792721504743063564) (lf 8255299691) (lf 8255299691))) (node (node (lf 97317584773257) (lf 12214362166) (lf 8560136023695180660784) (lf 97317584773257)) (node (lf 105564995911824) (lf 7379562407478526738462) (lf 105564995911824) (lf 105564995911824)) (node (lf 114912791167120) (lf 1004406080392364044) (lf 114912791167120) (lf 114912791167120)) (node (lf 8121147509) (lf 8560136003903971360780) (lf 8121147509) (lf 8121147509))) (node (node (lf 3959660571) (lf 9664036880) (lf 3959660571) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 100059182383148) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778333) (lf 1004407181917274154) (lf 778333) (lf 778333)) (node (lf 3244301) (lf 1098966279941685268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3195205) (lf 1071964474192019524) (lf 1122313)) (node (lf 22542605918217) (lf 7822284261949826400280) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238779568176) (lf 837769594302578742) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 6567806576947399835656) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3309941) (lf 8707709970787567370278) (lf 1171471)) (node (lf 59926403915789) (lf 116553870311452) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 15033172044) (lf 5302231115) (lf 5302231115)) (node (lf 1639370194860933164) (lf 6936714439023520940044) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7674701316454277955634) (lf 7748434236364146507923)) (node (lf 16443138213) (lf 116558836432926) (lf 16443138213) (lf 16443138213)) (node (lf 102762974726248130400632900) (lf 1044957718626762766) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816747) (lf 720657313769357326) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960965571011592206) (lf 102264245534736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150620029098) (lf 102259682132012) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826971) (lf 116011093688376) (lf 1826971) (lf 1826971)) (node (lf 3375385) (lf 792723705108496420) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1071947981517602854) (lf 1204359)) (node (lf 123708011454623) (lf 83567984214040) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356244527) (lf 1144030862041055276) (lf 35738356244527) (lf 35738356244527)) (node (lf 1040479) (lf 720652915320127496) (lf 1040479) (lf 1040479))) (node (node (lf 110511187435657) (lf 3375445) (lf 8707628904894762926116) (lf 110511187435657)) (node (lf 128104447402149) (lf 9371954879332323426328) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 8265006138411358617658) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1098953083654176776) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898509) (lf 10939990040) (lf 1062942977796014122) (lf 44531361898509)) (node (lf 34637770711055) (lf 6862945487022662680606) (lf 34637770711055) (lf 34637770711055)) (node (lf 100948774286038799349235726) (lf 17046683768) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1990771) (lf 8560054939110678544396) (lf 1990771) (lf 1990771))) (node (node (lf 3691241495) (lf 6198790635077291409424) (lf 9003056046445689634876) (lf 3691241495)) (node (lf 93696104730988573316399126) (lf 11274666024) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777815) (lf 1004393987374891044) (lf 1777815) (lf 1777815)) (node (lf 140204578824383) (lf 8560054940210190172174) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 882802294725836848) (lf 4630618117)) (node (lf 1400995) (lf 92369177608216) (lf 1400995) (lf 1400995)) (node (lf 69823216672815) (lf 102262634922030) (lf 69823216672815) (lf 69823216672815)) (node (lf 827459) (lf 7674512142180183867400) (lf 827459) (lf 827459))) (node (node (lf 9597722763) (lf 3375457) (lf 7010609514903689986084) (lf 9597722763)) (node (lf 90067113590792198824411146) (lf 92367030124572) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165191) (lf 123157785346106) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757367775272) (lf 6936615359831718608908) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 88520417992841) (lf 123158389325868) (lf 8781532978078582079530) (lf 88520417992841)) (node (lf 35737416572945) (lf 1144001175226794014) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412361) (lf 1071979315988381704) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 8560090967907697573900) (lf 8523817079) (lf 8523817079))) (node (node (lf 10330573028832560988180) (lf 6198817656675055681552) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524816023577) (lf 900812289551695912) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967257) (lf 122606687027238) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 8781713106670514438158) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543577607) (lf 3178813) (lf 129753110380600) (lf 1543577607)) (node (lf 88859811120682653817520134) (lf 7084369463003828371480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019871287656606) (lf 14227767342) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925283) (lf 6493992579054663139336) (lf 1925283) (lf 1925283))) (node (node (lf 42334217707533) (lf 3195245) (lf 792724797640802342) (lf 42334217707533)) (node (lf 59926403964965) (lf 12214255644) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 139650862661696) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 855771899526365196) (lf 16040960235) (lf 16040960235))) (node (node (lf 6493974569610265067656) (lf 878307492936286266) (lf 8707718983484380266544) (lf 6493974569610265067656)) (node (lf 11289920815357227327522) (lf 9371810767442782191646) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728595) (lf 1071979316256817164) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 7231979437793722482700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550660251) (lf 864770297587679248) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559987) (lf 376876) (lf 105016045559987) (lf 105016045559987)) (node (lf 680011) (lf 1044957720505810986) (lf 680011) (lf 680011)) (node (lf 3211535) (lf 765693304271880212) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133852274697) (lf 3342661) (lf 1062977066146562152) (lf 40133852274697)) (node (lf 57727649128487) (lf 7822320290746845429784) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115557105825) (lf 105565330604086) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638241477) (lf 7231889363602151653384) (lf 15638241477) (lf 15638241477))) (node (node (lf 43433863667727) (lf 3408249) (lf 6567833617236861780010) (lf 43433863667727)) (node (lf 26941189349415) (lf 139646433067036) (lf 26941189349415) (lf 26941189349415)) (node (lf 1053955576127045770) (lf 139646433427532) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1639370194458083372) (lf 8707601870102859120652) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 46731190542357) (lf 1597516) (lf 936852081955274808) (lf 46731190542357)) (node (lf 16443220117) (lf 1008893186003435550) (lf 16443220117) (lf 16443220117)) (node (lf 134704470204565) (lf 90170691575844) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332141) (lf 765699907113009166) (lf 16846332141) (lf 16846332141))) (node (node (lf 86441664369572064459407374) (lf 105562780467216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227823600260169882) (lf 12482723884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 127558314950712) (lf 2056395) (lf 2056395)) (node (lf 3375389) (lf 855774099891798052) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90119) (lf 3522845) (lf 1071946882005975076) (lf 90119)) (node (lf 105014031999119) (lf 79172890886160) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738221912093) (lf 1144019866924613676) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321749) (lf 1044957721713770556) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869319544422404) (lf 3457353) (lf 747687701855387684) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 83570937397272) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115624206496) (lf 100063611813942) (lf 106115624206496) (lf 106115624206496)) (node (lf 16443547845) (lf 792708304966385672) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365063) (lf 3219847) (lf 8707655929791062081578) (lf 87420906365063)) (node (lf 26941189316623) (lf 1008922871206674460) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162573) (lf 123159127523406) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438094895) (lf 747674507715854348) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10182981046451145187332) (lf 1144030866671910996) (lf 8560145037491505184828) (lf 10182981046451145187332)) (node (lf 134152365310100) (lf 92362064101416) (lf 134152365310100) (lf 134152365310100)) (node (lf 778329) (lf 93469226459178) (lf 778329) (lf 778329)) (node (lf 15906611389) (lf 1098966279539032078) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 1597579) (lf 3260711) (lf 846770199171924010) (lf 1597579)) (node (lf 864779649745617040) (lf 711652306961285144) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 69823350956087) (lf 17046683692) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826975) (lf 6567671468958578475016) (lf 1826975) (lf 1826975))) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 8560081973902582349860) (lf 7379454313395251101828)) (node (lf 128104984289445) (lf 86864505847836) (lf 128104984289445) (lf 128104984289445)) (node (lf 954873085387358340) (lf 900822188109135930) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911047) (lf 8707709954294892953608) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361882121) (lf 105564055535644) (lf 8560136020396645777450) (lf 44531361882121)) (node (lf 91277957943850287122169870) (lf 837756396002181150) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967695) (lf 1004392885984198664) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528306159701) (lf 792710503989641228) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671546515) (lf 83572547584016) (lf 8707800055974254477374) (lf 10671546515)) (node (lf 1107989974220161174) (lf 100066832859176) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023647) (lf 122606552809508) (lf 2023647) (lf 2023647)) (node (lf 1148553160883421374) (lf 6936777490517815869454) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 10000343173) (lf 3309875) (lf 97867272749106) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 954846689523761176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691405471) (lf 109956263641134) (lf 106115691405471) (lf 106115691405471)) (node (lf 106994141370981130044981282) (lf 801728703729385480) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3514795) (lf 8781496945983028166692) (lf 11476787339)) (node (lf 102266058326154) (lf 5100634140) (lf 102266058326154) (lf 102266058326154)) (node (lf 57729259986953) (lf 900825483691229248) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542568) (lf 6936642381429482881036) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 114910844559503) (lf 1597486) (lf 846773490995888176) (lf 114910844559503)) (node (lf 11215908654132547092496) (lf 9371765731446508404766) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750395921) (lf 1004392886252634124) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800631) (lf 936825693676175372) (lf 8523800631) (lf 8523800631))) (node (node (lf 720660063086346376) (lf 756683907336044560) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11511308765289750265880) (lf 116559507521576) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272277) (lf 1004399485335765034) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 801728704534691860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 1044938478381236284) (lf 4765048839)) (node (lf 1035927981128999074) (lf 7379535382582227583000) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356228145) (lf 1144037459110920238) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852597349) (lf 8707601867903835865096) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136398098436) (lf 3285391) (lf 6936777503711955402790) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 1008908577555300380) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 13422755912) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 1071944681640542220) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 1144021520219095098) (lf 8781713125362212110384) (lf 1204243)) (node (lf 12550824083) (lf 86869472280606) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 1004396184921784334) (lf 1728707) (lf 1728707)) (node (lf 8523833403) (lf 8560172032700990390284) (lf 8523833403) (lf 8523833403))) (node (node (lf 10478020865789331144716) (lf 6863008529720864587792) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103916399583387) (lf 900819985864507436) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608356753915930) (lf 1098994318964588586) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3457297) (lf 6936768486617095995412) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 801732003874881574) (lf 77978150488493595035746308)) (node (lf 8191210140627843072142) (lf 9371954874934276915216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1423172670715166748) (lf 8053686316) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 6241820701) (lf 1071979319612260414) (lf 6241820701) (lf 6241820701))) (node (node (lf 92919001325703) (lf 3440973) (lf 6494019616045590200356) (lf 92919001325703)) (node (lf 57727112224777) (lf 927825094175735832) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 9371954895824997842998) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 8560081958509419560968) (lf 7449944167) (lf 7449944167))) (node (node (lf 927820697673220230) (lf 3473791) (lf 7010564482205951082538) (lf 927820697673220230)) (node (lf 61026184060943) (lf 123153356161052) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827885064449117683724) (lf 123159530176596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773485263) (lf 6494019602851450667020) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295408773) (lf 983075) (lf 8560172059089269456956) (lf 14295408773)) (node (lf 31339772796967) (lf 92364077367336) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 14966587448) (lf 581655) (lf 581655)) (node (lf 137454792966332) (lf 747675607227482126) (lf 137454792966332) (lf 137454792966332)))) (node (node (node (lf 1089541) (lf 3195179) (lf 1044928582776586282) (lf 1089541)) (node (lf 1008911880453030032) (lf 9371657641756916432920) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 34638576148527) (lf 12214255662) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013431976714764496) (lf 7231754255613330292744) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1138699) (lf 3490135) (lf 6936777502612443775012) (lf 1138699)) (node (lf 1044931881915957412) (lf 10603446300) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1630279) (lf 113262180548666) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8560226073697495678984) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389073414974177288) (lf 1335324) (lf 7231979454286396899370) (lf 10035389073414974177288)) (node (lf 26941189365777) (lf 1144001175226777630) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092566125297806) (lf 1004399483054063624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1675403390463279188) (lf 8560081960708442816524) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1253401) (lf 756683904920027152) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 8264979106917989695528) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023575) (lf 1004417077119418404) (lf 2023575) (lf 2023575)) (node (lf 8523620417) (lf 7010609502809062080526) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 1044932980823097394) (lf 11074117765)) (node (lf 15369314469) (lf 819738698689396760) (lf 15369314469) (lf 15369314469)) (node (lf 140200686117023) (lf 622638) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876163) (lf 936836692550746120) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 8707718976887310499876) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 100059182383132) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729259970569) (lf 12885524544) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 738678309214519308) (lf 1925227) (lf 1925227))) (node (node (lf 97317584773261) (lf 1008913531129298998) (lf 7010609521500759752752) (lf 97317584773261)) (node (lf 11879645328) (lf 102265185058846) (lf 11879645328) (lf 11879645328)) (node (lf 123709085573265) (lf 1004399483322499084) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114783927) (lf 7010609501709550452748) (lf 17114783927) (lf 17114783927))) (node (node (lf 972865490711117960) (lf 837748699420786704) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638710399019) (lf 11275272232) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272217) (lf 950362886877184042) (lf 15101272217) (lf 15101272217)) (node (lf 3227913) (lf 936836693356052500) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 936856485370658884) (lf 11208417415)) (node (lf 1384489) (lf 9371783742546483036184) (lf 1384489) (lf 1384489)) (node (lf 4362575929) (lf 7084387493895012302902) (lf 4362575929) (lf 4362575929)) (node (lf 7315693637) (lf 7674593206973476683784) (lf 7315693637) (lf 7315693637))) (node (node (lf 9664831626) (lf 3195253) (lf 7231970444888118886438) (lf 9664831626)) (node (lf 59926672416781) (lf 105558217064476) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 14227767372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224444023324234301610) (lf 6493992581253686394892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 954870336271843392) (lf 8560136024794692288562) (lf 10134659219)) (node (lf 12685041813) (lf 927828392710619166) (lf 12685041813) (lf 12685041813)) (node (lf 48933972254741) (lf 1004406080526581774) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056427) (lf 8707908114877520871436) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 819734305072136208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 102816351084699) (lf 100063611633708) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056413) (lf 1004407182319927344) (lf 2056413) (lf 2056413)) (node (lf 3195157) (lf 8707709960891962720276) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 936839992696242214) (lf 1335429)) (node (lf 123705863954585) (lf 756688302966538264) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581245) (lf 1008922871206674476) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 1099005866588143720) (lf 1810645) (lf 1810645))) (node (node (lf 92919001325701) (lf 3440975) (lf 7010528450110397169700) (lf 92919001325701)) (node (lf 57728185999369) (lf 954846691940007960) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412161093) (lf 7379562422871689527354) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 855758700152291336) (lf 7449927751) (lf 7449927751))) (node (node (lf 1187857) (lf 1144021517400522768) (lf 855777391849963562) (lf 1187857)) (node (lf 34637770743823) (lf 139646433427484) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523106831) (lf 139652204838996) (lf 44535523106831) (lf 44535523106831)) (node (lf 139654017663182) (lf 7010528436916257636364) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 2080579607) (lf 17047249022) (lf 8781587031169715273788) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 837761893560336424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827033) (lf 127558315409512) (lf 1827033) (lf 1827033)) (node (lf 8523833455) (lf 8707610878401625505806) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 801737501433020464) (lf 4630585349)) (node (lf 417827) (lf 7379454317788934766616) (lf 417827) (lf 417827)) (node (lf 69823216705583) (lf 927843783054671918) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976446263456) (lf 7674485120582419595272) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 5033271307) (lf 3440987) (lf 1044925280483213348) (lf 5033271307)) (node (lf 32438747504683) (lf 864783491727163420) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503794375) (lf 116560715481146) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757368004648) (lf 720654015100207116) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 88520417992845) (lf 107215269134380) (lf 9002866885365735079978) (lf 88520417992845)) (node (lf 35737416605737) (lf 1008893184392413214) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 950373879711924232) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443547861) (lf 801717703244398604) (lf 16443547861) (lf 16443547861))) (node (node (lf 48932092846101) (lf 927820693310242832) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279136281) (lf 7600923341861002149928) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385289) (lf 950352991003951142) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 8707709957593427836942) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 107762877497400) (lf 13221798021)) (node (lf 88858040197222780681601030) (lf 83570937151512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551833759) (lf 113257751363630) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 1098966279136378888) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559941) (lf 3309929) (lf 6936741474914936373286) (lf 15944059559941)) (node (lf 59926672416811) (lf 8053440540) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135164195684672269221896) (lf 954868682172563520) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449960523) (lf 801728703997820940) (lf 7449960523) (lf 7449960523))) (node (node (lf 114909770817673) (lf 13087719478) (lf 8707709976285125509168) (lf 114909770817673)) (node (lf 1466419) (lf 864777994974527518) (lf 1466419) (lf 1466419)) (node (lf 123159329751184) (lf 1004407179904008204) (lf 123159329751184) (lf 123159329751184)) (node (lf 66528440295481) (lf 8707709956493916209164) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3959676955) (lf 79172890624016) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550665770) (lf 102258474074156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 761931) (lf 950367284923760682) (lf 761931) (lf 761931)) (node (lf 3293453) (lf 6936714443421567451156) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 1098986071956291652) (lf 13745036271623)) (node (lf 57727112241189) (lf 105563317338136) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691421873) (lf 9371783759039157452854) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778560549) (lf 765686707202113544) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603766799) (lf 3342709) (lf 8781496947082539794470) (lf 25840603766799)) (node (lf 59927477723149) (lf 123151745384476) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302214667) (lf 123153356161100) (lf 5302214667) (lf 5302214667)) (node (lf 13429720636300764741676) (lf 7010501415318493364236) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1220629) (lf 107215269593152) (lf 8707800049377184710706) (lf 1220629)) (node (lf 16443138197) (lf 954849990474891294) (lf 16443138197) (lf 16443138197)) (node (lf 102762089264516544363790356) (lf 1062972117136277518) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114816699) (lf 6493920524759159963662) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777399830) (lf 837748703581650960) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150620029082) (lf 927843783054671916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728715) (lf 122608163455032) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 801730904363253796) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1098969579281874982) (lf 1335431)) (node (lf 106113677861009) (lf 1008889885857382424) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356244511) (lf 15033172012) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 6051162634893771505672) (lf 778271) (lf 778271))) (node (node (lf 110512261177481) (lf 3391829) (lf 9002776810074652622884) (lf 110512261177481)) (node (lf 97318121824393) (lf 10201530392) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115941660810297348) (lf 105565599039546) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 7010609499510527197192) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854089) (lf 13087473688) (lf 1098971775351849002) (lf 26939175854089)) (node (lf 61027123585063) (lf 92369580261406) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929465358) (lf 116009886015530) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 8707628891700623392780) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 6862873421732043227152) (lf 8781713131959281877052) (lf 10268893331)) (node (lf 105015642841255) (lf 92367030173736) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728711) (lf 950352990869733412) (lf 1728711) (lf 1728711)) (node (lf 140204310388927) (lf 792711603501269006) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 936845490254381104) (lf 2483200005)) (node (lf 1466531) (lf 756688308335345688) (lf 1466531) (lf 1466531)) (node (lf 69823216672799) (lf 1144016568389681198) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 738678308946083848) (lf 876647) (lf 876647))) (node (node (lf 10403029131) (lf 3408225) (lf 7231970443788607258660) (lf 10403029131)) (node (lf 90068884532267570048622626) (lf 1144006672784883740) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1646665) (lf 1008908579166224442) (lf 1646665) (lf 1646665)) (node (lf 13282196222757233557544) (lf 8781289767206029213708) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 97316511015049) (lf 1335340) (lf 8560226092389193351210) (lf 97316511015049)) (node (lf 91880723694654925561987088) (lf 6863008537417445982238) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 44535523123217) (lf 1004380791624548364) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147447) (lf 8707664920497642422284) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252196339615170568) (lf 6862900443329807499280) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279021593) (lf 109962437656616) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288921) (lf 1004406082137194534) (lf 6510288921) (lf 6510288921)) (node (lf 3285391) (lf 738678309751390228) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3244349) (lf 134151156957240) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 100065759117336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1144019321196298398) (lf 116556286296110) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1990851) (lf 6936714436824497684488) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 3244397) (lf 6936768496512700645414) (lf 42334217805837)) (node (lf 33538124898317) (lf 100063611633692) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455598217) (lf 13422395464) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 882793497290637324) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674566190327676371080) (lf 1008913531397734458) (lf 7674728336952530599984) (lf 7674566190327676371080)) (node (lf 11289920813158002606098) (lf 109961766567966) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 696403) (lf 122606285078542) (lf 696403) (lf 696403)) (node (lf 8121032761) (lf 7674701295563557027852) (lf 8121032761) (lf 8121032761))) (node (node (lf 12550627475) (lf 79169937850384) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559979) (lf 8053440556) (lf 105016045559979) (lf 105016045559979)) (node (lf 1007699) (lf 1062965521945559082) (lf 1007699) (lf 1007699)) (node (lf 3244303) (lf 6936741465019331723284) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926082057) (lf 3293511) (lf 1071984265401319528) (lf 40134926082057)) (node (lf 31338833174537) (lf 109961363914776) (lf 31338833174537) (lf 31338833174537)) (node (lf 869299194305052832) (lf 864791192066850870) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638241445) (lf 7674611221371986198536) (lf 15638241445) (lf 15638241445))) (node (node (lf 81604190059559036492267526) (lf 3424633) (lf 792726996664057898) (lf 81604190059559036492267526)) (node (lf 34637904994347) (lf 1008919572671741980) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928551710789) (lf 8265096221399022469198) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906717924) (lf 8781388846397831544844) (lf 15906717924) (lf 15906717924))) (node (node (lf 46731190509573) (lf 139651063988300) (lf 1044938474622779448) (lf 46731190509573)) (node (lf 16443023509) (lf 9371954882630858309662) (lf 16443023509) (lf 16443023509)) (node (lf 9003002018649834406084) (lf 116009483894820) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846266557) (lf 792721504877281294) (lf 16846266557) (lf 16846266557))) (node (node (lf 88521357615247) (lf 864770301345923088) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 102262634922028) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 130856849883192) (lf 1663131) (lf 1663131)) (node (lf 3391773) (lf 882795697656070180) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p34638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81e9218eb5040e48961bd8ea2a43305a41ad44f18622486473f4207840e3aac9218eb509e20f341ba8e9289e339bc10392291cfe2e3c71e924f1c62079492b8e6f1d32081c755839324863ad43448233171e38f411c8013018e094471b826f054e0dd40318eaf1d2613c40b49224908b1efc422525784723aac90c82cb0dc63ac417b8ac0a4330c7c18e9218a49f39bc74c82071d560e4c9218eb50d1208cc5c78e3d0472013c060825104de0a9c1ba8eaf1d261a4c0b4835b10821ee44118259063e490616586e91d6548a674c82071d56118c737839324863ad43448233171e38f411c8311079e47fc718804f04a209bc15383751d5e3a4c349816904b2489691f835aa3ff079405a82df08120af43dbd24b10b9081e9218eb523fe0dec7518eb1040e39fc17086d31cde08cc5c78e3d1d320dd47498169071e0f441ad88430f7a20c491482c2840f490c75a91ff06f63a8c3448e6f04662e3c71e8e9904724894128826f054e0dd47578e9302d20e3c10380af018e030471b8e3100c600e427888230f721edc420800f0c8a0d7a103ce3d1d2605a434982331a6e34e416582c70cb61bb437483cb07d63acc1ad88410f72208c12c84f10642016471b802d02ea16b4103852b02294896758804f00ae38c4756850905ee30328ffd2431d6a47fc3c18ea2a3ff490c75a86891cde08cc5c78e3d1d3208e469b8d39244a47fc73f82df1c62013c12882a706ea3abc749869302d20e3c1e8835b10821ee4411826f242649049218eb504721a2416f8e31009e3a6412882a71d5e1d7c9218eb51cde08cc5c78e3d1d320dd47498169071e0f441ad83c3249320fc482884ea44b0ffc9218eb5241208e469b8d39244a39fc8ffc6e305920b2c3c0877d07d647fa912d2251cde1fcc71b831317b1490e7378b8f1c7a08e49218e9306da3a8c9278eaf054e19fc91582511d5a013c2b98e3103ca4922927ce990eba199c1408693249e1ada92ac48f00ae1a2c25452538ada15cc7569251891e015c34584aaa49f3a643ae8667171e38f446887b911de1cc42b685731d5a493624780570d1612b23f9d23b1c9d1f0e3e187f2958f38c471e81e5158e3ab2925c9051059492675186731d3248243ad873111e21ef442f840f05ee0b7c7588e7f248f1b8c37f4ac79d62142417b8ac6a48708cc5c78e3d1d3205a438f838f06be20fc3da88ed248648ac75686730ae649163ad872ca4873a641c782330e3e2e3c71e816906be21043dc8823107e1ed4427826f054e3abc3ae84f10786018c920ce4f08c238dc91dc14306a12e3e11c8053171e3ac43428251054e0dcc1bf8eaf1d263ad4333923aa47f208c91ec90710812e3e0298e9904722e3c718837906e60dfc7518e931d6a08dc38f866d24760944324864b0cfe3abc3ae872b11da1ed4410883f247239bc91e835d07960f4473f80c1059948f61c58266a47308dc140838f247148ee38f823724763a62917c14f1c9d2e3e9178e7f00a63a641bc837306fe3a8c7498eb505ee08dc38f866d171e48ac91dc26f05320a9c7378eaf071e1d7439588ed0f6a208441f923989e248de004835e971f3ad474c82391d5a14245c78251054e3abc3ae8c0e971f3a6411c86490c9619fc1278eaf171e0a04737923584d248ce00d82caa45f02d4171922f06f23a8a3ebc8bb0fad48c62e486170b0548be369823506e60dfc74c8e931d6a0f44336871f058620b441887b50f7a2174476884308161cac1d8835ca42b4854161522d8faa23e443b522b8472015c3458250a45302ec71b80b51c6204e40579227809e03b2912c47b1c9d488e1c78e98a44323e440c521f8ce200fc125521d8dda0334166521b87c63a8a90cce371d66031c90bc6e90595485637b882d120a236a909c23500c60c4c12d52118fc2483e4868808a41b1a0c3c441138b26203448088aa8223044400d8112a4172e0450880f91a11481e9059207140a14dc504520b9406337c29d8ce094630eec1d883bd14614826751846f1d31481e2a2853f19d5481602f869304b5480e2688ce6a4030acc156867f0d8947fe06686029d3b1d7c3ac8e9ca3fb031c8fdc6e3059d47e616983d117ad221e4758886a3ef39bc74682fd1cfd1b3631085cd0aa218c2365c6cd0c921b2a8fac33514a947ce1978c02a3e309f41388e64a38b188c8e251ef818203a28f6c6e90e2947ae1f4836b0cb20b3a8f4c65905911dee37582ca8ef30fec3bd87790cc1479e8dd821123cb076c01651e388da0f02278c69304b913ae278859909d54786247857d0d0e12b28efc6e70dca180a8eec5d10395476e2e881cca3b322fc35fc909113d1af635f86390d79475e0ed80cea3ab183c2bb81e923a722848e8c9011001473e30581e90c5647363ff8909117d472e27a850ca3931734310854b238617b431751c78b9a152c25a91c3238e13bc27c869f0e25471e310854b238b12d429851c3896a4706310854b0a5946fe3bb87a48e3339a474382811d1d1c5e37482ce87eb1c643298716839f202448687f4838f073c2ce81c687cf0f9c06582cc87e70fd430083f2a37b0d241288013059546ee0d381d9042146e6387810ea36f19ec36251b58c3e074c2ea51b383ba082a8d8c5ab0b36028427645d5884a46ba2c3c55f0b0e17542bc51af833a07da8d6c6090a8e14328d5c0bf0186180a8d4c231048d) (ReplayFast.packedGroup 6 0x2f4718847317b247a475191f91d260dcc71e81e5158147a623c8e4e93a33a6402c8e8d13a2119c755846d1d460f7c5c78239058e03040638e3102c238dc08d89d493a32e3c02c8e8d0472490475591e91cde4a1c00d80c1018e38c40b08e370236272c4e8830f1d661ba435482c9088a09b2943d2411d5647a47378b8f00b23a3411c82c705961ba47598c0317ba1114187928b1c6d47a69208eab1d3208e4943838f1d260fa416392411d563a64943838f1d260fa41c58239004647a41b55287971e016474692870182031c71881611c6e046c18389caa50f49047558b8f00b23a3411c82c705961ba4759830917b211145ea5241a48203040639286a4832e3c02c8e8d047249045ee528b80da0b2c329826ca50f38c45c780591d1a058471b811b0616272a920c30d248149f6119838f06b949ee47c885e971f0164746927d00b23a3411c8b8f1d460bac16982ed1c6239fc75880c124512e3e02c8e8d06f238f45c7802f007238c49438eb105ae498473f4b8f80b23a345c7927aa51323e446f4b8f971e38c4943c04f1a6e34e407892858f0e1dfc8d5528391de241c4685243a4860d12918c48b0ce615cc2504b8f86f238f45c787831d692e3e39280591d1a0b5473f86e31a6e05dc5c7836d1d263a645ed92311d594a063ae86bca463123c256923124a949fe2e48582a44b1ed441f835e97b705a438f848b0ce615cc3df84a101be2f6a5c7c0591d1a0b5473f82390026015c5c782cd1d5a3a4c1e5848b0ce615cc11b871f02d20d8441f87b50fda21cc0c280df0941102602c8e8d0472102493f82510026013c71882d505de0bac73f8eb11d461b8c912527f88120164746927d8d0a49ee75882ef05ae38c473f9271809e498606080f08ff7241441f47c98f921fea204c4091d312f6e39781850f271f0c47a478b8f1617bc3c9440988123ad45ed867324563ab25edd26124e238c402c8e8d17b63a8c23684091d6a015c0298ead1c7a07942b9840f10be1ef4478875b0e6149e63ad872aa4ef1a7c363527590f249ce47388f2a4e3013c93047b78f6e102a937c48f095949b637a834124d22372930c0591d1a08e4128867f1d5e0a4c5c84bdb88123ad402c8e8d04723a645ed804f04a219fc75782930eba2e4a5edce9906da3a4c1bc8e3d08123ad411c8e31007248ac756848b0ce615cc3df84a117b6142475886850dc609440099225882a0b325edce3124563ab42048eb50ce60de471e8039091615cc1b68e931d321efc25081690e3e016474682391cfe49845ed868504a2004491287b50fda20e44768183030a1cb406d83bf077a0cfa912c0b506f238f41b68e9302d2102475a871f046e3a6411c882d107e0b041af86d9071e3acc73786a904d11efe0b4871f046e21cc43c87b50f7e20fc3f888f3244a0d7a5edcead1c623ac42848bdaa44b1cb41db818288131024912526b80da09a2934c9071075499e7598e37018e1c5a932c26504ce006c32982cea3ff099c3528eae881347fc34480591d1a08e4128837f06ea004c0278e3d1d323a4c71881e508da08dc932840910ba1ed492f883f1cde0e3c90c526584720f2c16351ff8d12016474682391cfe08d4930825106fe0dd41bd804f1c7a3a647498ea31c6211b41e891fea4c339fc02c8e8d23ee0c04930806d1c6d498e23891fea4c339fc02c8e8d047247dc18182690d523aca470c7c711c149764828820a42b02d428492148df7142437d48258f7a209290dd21b1cfd496636f86e10c05495e73f8e8d23ee0bfc1cf8eaaa49f0d04921c821120a20e25c7c04f1c62004c02c8e8d04720bac1778ea31d6210361f191fa840f241c4174059971e38f474c8239040e0a649158ead24c248d473f840d1d560164128801104d20994352838b073e3abc749866902d2490c1e88ea306f63ad42b9875d0e3e495c1af5243840e48d473f8299081a3aac11c805904a2004413486a91d661b64132839f1d26013c71880b5071649849158ead171e38f4927921906f6210c75187bd05be20c4161440d840e498492e840c80b32e3c71e86891d6a081c14c922b0cfe13ac9298e991d5e1d743318649246a39fc9308ead0082122c11c826704d201640368e370176496492d8eab073e3a4c0b4871f001e1cb492187b2a4b30e2c5c78e3d0d123ad41038299245619fc27592531d323abc3ae866324c21034755839f24b148d614c823924be0944324864b2469498614c8239046a08dc73f8e9324be0944324864b04ce0d8c164525f8022004c13486530595497614c82390796496c73f82c9058e192c0098250a4b70f3c1e9925a881b081c14c8239081a004c00d82510c9209a292dce93158f0db4751440d881a013c56352599d261c7c90c92578e5a20fc921c90511d92b1e727814f01d510365c78207053248ac74c8239081a0e2c1c68e9306da3a8c563868504a20044132440d9c622e3c71e8207053248ac75692431d6a15cc3398e99249e0db47518463158e0794342840d10be1ef447887310eba3abc35286c6a49f38f475a85730ce601042458e991d260e140b4871f243220fc3da87ed10e623b40c2818309421cb472780df077e0ef423e8b8ca487081c14c8b8f1c7a3a6411c868904a2004c027837506f638c47498ea303ca05a41e6838d08c60d6c41f87b510ba102417b82df1d6239fc914c6e30595)) (q (ReplayFast.packedGroup 6 0x8fc118826f04e639bc35289d11c6e4a5494b8e7f0da602ec18b82c1106223e440c921f06de38f294bc2c7003609a294ac00d252a398a947c00d1cc608c41a8834d02860a8471b928f1cdd4a5616e82f51cfe38c4949c0c1058d486e11f839f0d4a0a841334e9d8db20c6c05d82c08e3b003411f836b0e420e2474e871c93a31a94150926a895b0034731823109591ef6031831304621ef412d86390c7e091490d928e8f7b08c44108823120a241c40a882f048a18ec94744ad848a1ef412186711d6a12b4758486191ce218238ec173047e0034731836b0e3a1c8475a867513a21ef2948c76b0f194a3e05d8313058148fe18a8699247d4826904840aa51b0f3c205528784061162931c6130b0547ae11f839f06d647ac32a801b04d9495e93c8eb4a4a7031c16552378c2e1e3212fc821105a097a912c48b0a121282911d1ab01e1486e9258814a3f70044085487b917621ea8f0c00d1cc60b6c178921a97bf497440a4b8f8d261aea563c2f105b20bcc7188e7f1d6203048fd425f86220f3c15f82bd0c7e001c12f4ac1897200b24e8c81b11ce23cc3954937891615cc24f48f7847e194c32c826d003a0daa469c817107f49a41a042bb847e0aec3e3c01b004609b432a836a857708fc3e3826d003a01b41b58e370cb20c0415d47c78ca61aa41678eb3060639fa206c23f001a398c17382d105d238c473f8eb101821032256c681001a398c0178043007e3ab471e848f0afa12b23dec2310cea09123dcc0b1023603823dac81911f2217c2054409905a208415f82bd0c7e001c12d42bb859e39fa02cc05523c10036006863f1d32274473f80591d1a102415d82ff15823aac1c592571d264894751846d126d10263dc8409053a3abc74c8b8f0f6a3a8c1bd8eb50eba2f7a3dbc7c711ed1ed602c8e8d1d3211b43dc800d0c7e18ec204829d1d5e3a645c7826f00b23a341a0883d0f7a1d7c46986b6801b00347518ac70f6e0dd491b8eaa801b0034320863908121ee414e8eaf1d32274473f823504de0db41bc837b1d2638f475a81690eba488c560838b06be20fc3da88cf11da494c35e522388121ee474c829d1d5e0dec911400da4c63a8c1b68e93001a2b041c5922593a239fc11a837906f638f475a81690e3e4894943400da4c63a8c1b68e9308121ee414e8eaf13a239fc11a8b8f06f20dec71e8eb50e3e199c94387b5105a232c160800d0c8d4a1e20487b91d320a74757875d0cce09bc46788ed0d76494e39684bf24a5498e20487b9053a3abc74c8b8f04de0164746846d158e0dd475a86670eba1edc755839f15820d0492dc6b7107a490647c88d2a46f1ee41cf8ac108123a6414e8eaf24473ad43ae8b8f17bd2b063dc89d11cfe0164746823915811ede4e88e7f00b23a3417f925b0f6d2b1e02c8e8d1d3211b41ff89d11cfe3a4c1e887b705fe24dc75547b780b23a343db8e98926f1024127824d0f72274473f8b8f00b23a3411c830306023acc71b86a900da09b45fe8445126e1de40f081df00592b0618183011d6638dc354884180da09b23dcc9d100b247dc7378e7f046a2e3c204826f1d32488c5608e93071e096441187b9105e21045638ea307a249f432182be958f274473f823506f238f40b4835f0e3e0dec75a4ac180b23a647468ac108da2b1a560d2231582274402c91f71cde39fc5c7840904de3a341b68ea3049a0dcc71e92371d621b4c91f87b51072217419f9263081d48de2048059056619fc8f48eb300b23a344e891f71d32102491b8b8f04de39fc73792230db24a1c91fc235104220b412d8007058148de02c84731d19488e204824d0c82102402c89d123ee39bc73f823504de48dc9208ea306da0de47498e3d244605a4003923ea48348dc20480591cde18fc74c89d123ee39fc11a8b8f04de3a3423692410582001c9278256a50f1ed441c8340a48301647468e9908da48dc2048e6f13a247dc73f823504de20b441787b50f72213c41183c304ae001c9118e9306ea1d6c75a523793a201648fb8e990c7e39bc1c78e9306da3a8c746846d158239fc11a8b8f246e1ed441682c1016a02ec7188e3717b2122409b80eca46f01647468e99081239bc1c78e9306da3a8c23692411c7a2b044e891f7171e09bc41c885d067e48dc931c11703ca03a471847b788da274473f8235171e1edc15f523780b23a342368b8f081d488e4e8805923ee39bc73f8235171e1024137863f0c820b0441788310f721ef474c882310860e3c91b8256a3f319643894ac1815e274402c91f71cde39fc11a8b8f1d1a2b041e582bd105a20c43da87bd10ba210c8fc86411d3249f4749836d1d4611b420551f9815e274473f8235171e01648fb8ac107960af441787b9104639bc204826f04b2484c71b80bd248238f48fc8ea306da488a920c3732447488c74951f99c62274473f823500b2498c7464ac1971e274402c91f7015e39bc73f8235081209bc7468e9915823acc36c8699058220b441787b50f722174411825924260e3c71b8e93017a0dcc1b68e311c7a3a8c0f2846d081d2b06204805913a247dc74c8e6f1cfe08d41378ac11c6e018c8fc8ea306f20dec1b68e3d1d6a3a4c0b4871f071e48fe1af923f04ad47e64e88e7f0812093c02c8e8d07fe47e474983750f1647a636e86fe8f671ecc0074ac19d32274473f8b8f17ae496c75580591d1a) (ReplayFast.packedGroup 6 0x6ac8d9444388a6110a718c61f083e075c0fb4d3989b6227e44f8c059212220a450c90111412e4e2bc81bd1717227c48487f6970f227c484880a958f15e4479c8a1120220040f548df8d3e1e823ffc9090ffd234e30a863290c720244868866908306943a783a6907f07ac417c809121a1ff2416c5bf0c55091e021824690430ef42e281c0903313ec8e147f38182485a38ec6ad0d5616c2233c6e90e25110e3bb840d8e9e1e8a204c6670eb21ada1f8c65d0ca601ac13443e3809a03c219fc7fb10290bfe33c86c6859f19e437f42bd903223e446f86f485771e64385425f827203a2079c2bb067e3a640068e6301e63a34142825f055a47dc5c3425f84be102471b425f857639bc12f833f07e2205448288211d32003473180f31d1a0a1411f8231060e1ef40318e7f04b61a647598717018238c423982fe8577097c19f83f11036239c4798815120a20b40798e8d1d3208fc0068e6304620af4755839f057623dc3e383e3059e38dc73f80bb1d3a0b04759863b0c861aa4136801d06d61c8492b43e380da0afc15a8264867f03cc746800d1cc60b942068ea285ff3a640068e6301e63a34142833e857b3a640798e8d08ce00347318285057a39fc16882ff07c50af674c80f31d1a119c0068e63050a0af42048e3708860304718833f85ce046c1f8830b067d110e12f823f058d102612f823f018e0b1a1f1c8d307e10c2e9348816857b097c0798e8d047e0c34185926684bf3a640068e6301e63a341e5825f1d56119c15e8e7f07c63a8c17287b507e10afe3528840857b3a640798e8d04be3aac23383cb001a398c142823f04620b4417f871d07e2205440b8905120e20b4431840910760af415f8e6f067e02bc05d86cf0d52045c71b806d0e2609b40858795071607cc221471d84be3aac0798e8d05fe003473182d11d32119c1e5828504623acc36c82bf095b20fc41743f19d32003473180f31d1a0a14256425f87960fa41ee8e99001a398c75180f31d1a39fc168846d050a0fc2079c00d1cc603cc718803b1716097c118871d07960f748f08243103223e442f92091d451c7611f8b931d462b1c5c584ad102a24144108c051cfe0034731871d1cde1ef471b825f1c9e11ec3f9471d847e2e4c7518ac7171612b440a8905102e241c4688821180a39fc69c8eb304be0e7c90d871c9a73097c4168b8b1d3208fc0068e6304621b6491f8e9d1cde38dc1cf921b00da09b4757868d0cd6301e3af86b6980b2e2c12f823f001a398c11882c70592008c06386590dd20dac8f58e371d660e2c737832100c6095a5f2c6a90e252e4e1b78b9297b3032c3014b939c7a03cc7188b8b1d320034731837125423ad440a8819103619d43ad890511f2239c41688df11e6393c5c98eb105ea1cac32186f49727097c23b800d1cc603cc718823f04be34dc73f82db0cea1cac39886430ae63ab4341834d251e0ac41cf88f70dfd2e360a780ee8f8f08fc3e3471d9d5e1aa4136801d0e392e2e12f8e99001a398c139828d1cde486c75743e58d021e3212fc25f07ca478471880f3a45e03be077801301e50f9612f836307c92e2693d881887cb0f945c4826f04be00347318b8d1c6200ec5c54b8d971a0f945c4834904de097c1e58eab1d320034731823123de03a473f80af017a38dc18b8bd5057a0e4c4188e6f11f20a8440c8eaf0cd609125c6c3e5171209bc12f802f171711841e5800d1cc608c420882430f6a3a8a5c4c3e508c2097c1e58b8b08223a8c1f8c7b509590f961f283f11d322e2c5c68b8907622e4a5c5ce99047e00347318273051a47fc73743f186c6097a1f2c25f1d563a641f28e6f07260d8c74c846917c90f9613782a1001a398c757866b07e239fc12f836307963aac11f800d1cc608c41f2826d0d523acc36c8319057e20c447c881904890f967558e991a7201b40378e37062e2f645ea8463084a3a8c59183e504210fc612f8eab1d3208fc69c83e307e23a8c231836317ca0e4c7378bd9087a301c2788eb30f520c8c355929c89e31aa4374923304d9097e7558b8b04be3a8c137823f158e12b440c88f910be3a6423184f1251a39fa278c23f05920b1c37480c71d6638dc1918bdc84bf13c45c58eab04be0dc474c8eaf1d6a1d742348c0508fa393a278c23f17163aac12f92951d6234dc73f8eaf1d3211a43af84f1056e393c23e8ca09a6f1b8c16444f19d563a642348b8b04be3abc3af8e4f08fa310a12fc26f1d3208fc0068e63054239bc1c984f12532097c751846907861d6c1b88eb484bf08fc2788e99072600347318231158e12b440a89051042097c12c8e7f0d323acc37482c897173aac74c823f001a398c5c58273051a4a5c7378eaf1cfe274471b83171a6e3a8c56383cf17ad34de74c800d1cc609cc737828d1d5e487c94d8eb097173aac11f800d1cc634dc69c929f1cfe2e2c75192a305ba0b6c7588e311c9e053c94280eea5473a64727847d08d22e325c5cac7079e2e2a94fceab047e0034731929f058e0b2406086e31c620bd475852a1801a398c118837106de3ad471e8675007e092294fc23f170e0b1c16484f10036194c1348e6ea52f3a6411f800d252e398a94ec8411c6d4a5e13982c91cde194c94b4ac7801a2b1c731529b8cf21a9415086c6a53308c44278853120a239c410881b04b2095c31c80010491487e0068e631d32))) (q (q (ReplayFast.packedGroup 6 0xd7e11b835e86bb08dc1ae4361846e0d821adc23706b5096e119825a84b308cc12c42c1846a0b02161c23505850b1611a82c4893b122c24e449f8916127a250c48b094115ee2af857a848b08c4122424b8462092a28ec61b0a3915e62af85788aeb157c2ba41fd8c3e07f20fac61f03e907ee30f81fa8f3718743cd45238c36148a290c61b0a41146e30d851a8a3f186c28f424984620922121c23104851fae46387ea900b231c40247bb91f21eea3e7c8f90f9d22ee48388ee90eb241c43a47ef920e1fba40bc907102d22e648388dc912323ac448483591d620d23f3c8eb0fcd21fe480887e916f240447f48ab921222aa446c909111922b648688ac82db24340b64857921a215a432c86511d122d643288d890fb219443e44b3917612ca3e8c8bb0fa1214e47388528fe3239c3f84647920a191a3d9c9050f6522ce48288e28fb724143ed46479196191a458c8cd0c8d179e45c85e6915f22dc2f348ad9166179a455c8b50bcd164e4568592915322c42c9487f9156164a3f5c8af0b251f164548592896721fc259416d8fd605b2007c7c5001d1eee3dd800ea6571a4c12ec23304b94ca60ce81f78c3e07da935c5bf0c57186431545d58c3e175246fc62511bd234e31288d2a463010491842bf84760afa929c23d24a547f611d926a8fe708f43f951bf847a47f23bdc23d0ef53a4e31291be8e2f08f438b44a5891e1292255c48f09551c8e2b4872287cf08f41f341758ad605d2128c23904a109ae11d826a84db08ec13642c7847a0b1a31ac6210c6918ce31086328c631884318462f8c4218ba134c23b04d1099e11d826684cb08ec13245858aca16122c0c5650b0113f624984fc894f123c25344a9891e12a2296c6230a5918de3108636859308f416442cd847a0b32165c23d059514be311852e8a57188c29545318c4614c2299c6230a651ea631287a88f4318943d047a58c4a1e92731c00d1cc503ce0798e9286d708fc1b5420f8c4e083a104c6270411082e313820a841b189c10647a38c4a1e8a3d3c6250f4d4b2e22892ca93a308ec4e8521d847a48728ddc627237508463138210a64f075c20c930ea64b12dc2d8532383ea178c28e5321896a1534277482d8b7e18640e0929710594c7e02280a29d33115c74c48df8e9a237a98ec76b0819076e31381daa5131bdc43bd28910ed301625891cb09ae3014446531b834a072a98cc89f09a94aee95d8760a62f040c083802ca62b06848d95313a43e06e2988c2171c6d4c3e30f819703ed4c36307817d245d4c2e525817d18314c2660192fba5f6309a442c76f0eda1982436c901110915de2af817d245e474c2bb4811902221b423a4871a5fe11d2403c871100d4c1e307817d0372486c91752d587fe1e32610d2d51841210e47c8842a4af189c25a854d24ad160e2e58582881b189c22b840ca60b157c2bb530381b607b2980c17d17254bfe3ff8868a5fb1b749584fe99fd23cbc0f29154a5f71eb461252f98d66302297bc4b109b14bd644987e0874b18441d252f38d0a1e2a563c60f158d4bc611c8382a5cf0e0c9738384a5df2034426839aa5db4bb461247c1801e22ec3e0484188a621022c1c73b0b054bb63d88c02a5d7065c0de4be9939a036c5f451af8c3e10fc8d744438c4a110a974c55f02ee15e2973c05304a14b9630f843b235d4b8e3ff87e28fd321c43f44893921a224a970c771082a3ac296fc0db18194b76301878d0f1e1a0496dc6e10dfd48a61a69038838708f491441b98386162c0dc52d98c2a4ace31082172565272e94a886a867b0cf419889caa5af036c29d8130a5ab1ebc614484186c62102969c0c11e4d49fe2b286170e7649fa956c5bb25594b4687a85071e11160e2b286170b051c6687182970e314b3e12a839a906f23ac41b52cd82fa07aa8e8c1bb0ff3184406d87f923a207a2965c6270356077410843a581b607a21d1c3a30b5e0e92964c60f02fa065c5c952c78e9e3aca962c5ef0be20fda71bc6271c6d4b0e31092b2a583149c0884e998be217a474c52bf88a638f295ec09d23b54aee35f88fc811b0254046802ca57318943b5874f089a1e8a95bc5d1039121664848858a56b157c24b85749097243442552b38b9e18ca453c90d114e164a958c7490e9a1982437c87110dd243e487889991d62262957c07d038148de39d9236a55b05f40de52ab8c42234a954c417091146ce31384552365160e0c68582a54f0d8c1c252a58d4a1b22946c41325194a8e03e81baa53f189c94f52a1882e1e2a94fc4472365498e2b29262902721c4409529d8c021e3294cc80d072e2136480884ca52f230494ac9010ff14a3e30a928d8ee21e32478c8f911e13ab6312844f041618043d14eab8c32075c31588bd121a065c21a8eaa90133ab440452858eea1dcc330527b804603c2934c31b22b1499e312877708aa1ea292bc1090a5948fe2b285828aff15942bf52338dba0b3a917c1d5080607aa90fc1eb24371ffc3fb483f83a6065c41f81f6a42f073c0de40ad832e38c2055c0ab002202b2904c76b23ff18543c651f780fa135a8f5c17d158f157c56351e186c60fca759c6250ed61e8a758c36307ed3ab648688bc9d5720240fb4e9d8c4e112c74cc1ab0415076e0ed810304112e4e2dd855f17252316462886d918e21b2485c90d121539be08c81e89c7b0d8c1d34e3788a2) (ReplayFast.packedGroup 6 0x4f8e9f18eed05d64252a00c2d105d20b9489453ff85b20b748ab53e385aa0b4c77a4cbba2b63cd416f910a94df29bc65d8441086e2cfa65dcb31087230aa537c8fd086610fc59948fd887610bc21e8b528af716f49ff44c78f5632ea0dfc55f0af6227445286bf114e1f2447e81bf098e1d82481c7ab14dd23ee0cb9217261d161e02a926e8af7157c2c3857b11f606fc3fa87c9114e240c9f148fb898a133c45388fb0ec1243603e890ca7ff16e42e28a928ba7174c9fec6a30d4216c29fcc6070af1344654b85bf1a214fd633d888497132234288467b8cf64fd2207c2451712103a9fbc6270c4a117a9f4c19b03794d3e24b9304a5fb004c16552df832e2d12103c20710751d2e3a58c18a523104c9fb4a498a7223e23a5ca4b180629243a58acaa517065c60b880d0eb64a549564bd5887e11045ea474b82fa0874112860f13aa2cac0e989d70e4a18549468bfd0e96305c40587ff25be07a23a5cc2725721d2a524ca49149539be2f8844525c12016402885a981f20249f04a4994924fa460f4a4995962924601817d0c1e307c61392b917da30949bf87f7252a1ffc35f88c1260a18ac60685470a0a27540f4821903a62caa605c6a504d92fbe0e7938c97d71dac209844925fa4a325f3c0130149275e0cb81d30b7605f4307928b0af22274452920f100e39bc0fa49cd915a1ff2487c7252669142e2db850a8e9705f430a860f043a1d2c5928b2f03361dac59683b717261c949ef474b8b7605f430a860f044a074c0cb89d70e9627345f8890f0ed62f9c03e928b0e4a1d6c3c683ff262527360cb81d302fa183c1db937f17261fd43fb8725241e1ffc946938d03d630041ff92908e9705f430793f9139a27645c987f70ed61d2a487c19703a617343178be90a9607a44878bea8e971c943ff874a93af065c2dd817d0c2a183c4eb8bef181e302c03e928b03761c943fa928d241e4e345ff4c0f83a617343178c0f0a96036c9a78c14921f03e448749d7844a275a069c0db01a64fee24e800f90fa003a474c0c711d127364e6937f13ad4fe64e683b713ad4fde2228480a7eb19e43c553f386921202965c44b08220774965836307e60fdc063877aa7e31ba416553ef8bda18ba9f6c7390f154fae06082caa7d31eac612531f80d64c7a9f3c4930c054f9607e81f4a7c7130c3b053d988824f629f0c6070c554f7e20b878ca7bb125c8c653db88764f6607b81fa9c7b16742cd84451c794f5e21a81f88d87077497046c18d821b0c33052fd8f1e1a0475992fd0f494f569078c16a7a748d41f9538b81f24e2c28f53d18bc614429e7c0f9025d4f3607c81f4a6f713748be4c1783ae4dea524ca49148e16fc60b4a498b7616d452453cb90fa207a9e4c7110e1e19829e3c68309514efe3d087a30e0210649df8520a35f074c8d753c583a607da9a7c0f9269d4f0e07c9358a69b15d49a68512a78318348e5934d0ae94efe44d881303f14ef63fe920f11264e469c881f4a7771a1c25253b982ee072a9dbc4b50a554ed60e981eaa767014425353b18b5e07229d7c687095548562589214a75b01b413653ab8eba41729d4c8cf0d6d4d5e26486b1099e4d5a9d3c8090c554e9604d81c6a747026c0e653a18de21e229cfc68b24dd4e7605091dca737151c31553999132230a9cbc1a103994e4e9c98578a72b4c149c9c6bf117e18aa9c8c58f0a394e3e29c9214a71b10c40eb9328a717178c0fa5389896a155a9c3c61526e54e163ff81e8a7071dc43c75297a52e4812391c0db0e454e0603a812ca6ff066c1db92aca6fb115c1054d39892e183469c9304a6f710e4987537980a212a2486c19701f206ec94a890ca6ef02f407653758b5e082a945d28b0af14dce2e68632a6e31d3c22b87a8a6df14449b6c8911005497e92f81b8a6d701a4052536988aa4d9e3bb87a2a6cb1e8c3d084190e0207ec28f93639132203a974c72525d11d2e96a81ea8e4718443ff888d03d2178c28644a38e960d9439140998132128c274536183ba084244fc0470149136e26d889f0ae92436406889712194d7e2c784d6a6bb0114076801b014914a68ef852909f94d6e25a852c8383066c1db81c0a6b312c428e5357801a0ad29aac04b094d4d4e05e80f0a6a3065c0e981f48eff1dfc301534f83d2243e41781f48a37243c28d450b892e4c14285934d9122228a98cc60d092e4c64982534b8b8e4aaa9a4c1a700594d1e067802ca68b1a1c25453438c2a18d2185d1a906160d1a9a0c5e30a394cfe0d38174a67b227c26b533b8d5209b299cc73b0afd4cde2c2925507114cd6378878aa6671dac3d251eb8c2205f4956849723d522c63e088b0a6631854997c5cd0c5d4cb633e84a8a647172491f528b971606ea932c6130b8e18ba92fc75b0af1489620c92c6a4331dac3d0521589ea146a902c60b24d547ce1b183a2a3e3015425451eb97164c128f3c8850f41475633e84a4a39f093c126926e9d57011c02585809a6f142c28d88931115243630d9322921319bc90a483f8c3e20fa483c60f23d5241631391e69203157c8ea48ff8c32473a47cc5bf1d550aee34782ba867b0cdc19e42478cee091a477c23b1a6d23ae11e926491d308f494548e7847a34da471c66f244913c611e84f091bb09ec8f848d9866a47ca466c2372431232e1419204918f08f492f41f98c3e07e212bc23304ad)) (q (ReplayFast.packedGroup 6 0x258c4b08cc3197a16e406f93c9195e14e444793c1194a125427684e702b2055c24245d98c8643641e690d6872b1d3413340298ed6105c1ab8eb30f4a4ae40148e970f1e1e2c30a92c50e7239841ca874d0bb21c3c49280ef0aae31cc1e983cd2252449478a8507190924961ca93f30d8e31cc1ca825307a60f34a2e8ba717da32146178add04fa037ca2691008bb30e543a685d912960f4c1e68925129a42549f986c728ba09dc5d3494da7e60942492c3cd07a603bc8528f1504722b0c4f589252561252e4a5894d2561429607783d3079a3c54894909505ea2b0a74bc76b0f4a1b7420b8357234a1dac3d286dd06ae105c7598f5f17c70e0c42fc7390dfd092e13b827d214500a6014885f04961dac3d286dd06ae105c8a78be30dfd2b160ff8ac497c719ec3428e9684971dac3d286dd082e0d5c230914f17c619ec3428683049644ca5f1c76b23d21e92562c0c50215217e0148357082e3acc3a6876b0f4a4ae43c7878b258a1ce4730885f09022b141a49453172251745f1825517ad217e759876b0f4a105c1ab878f258a1e2c39c8e610e9a425c077885f27e6514c1288e9690bf105c84b8eb30e9a013c42f834928a63a5e89990cd05b2461a730c23d0dd251841664ac5882e1dac3c780ef06ae4b143d292b91d2e2594730896515893a5e0778417257242d2014c357082e1dac3d292b900521e3c96289651d2e03bc84b90a5216b3d3c561838f22f142960778ac51cc3398478b4ac595860e3c4e783d1222d273e4e78ac501b62fd284bd097214a44d416f8f62a14b0b8417b8f16a12f462489082e31e9d3a5e3b587a528ae105c1ab80290f1e4b144b2878b0e724ae41a48e97214a42d486790bd05c2425a85ac251009e45741c78281174d3a5e5c88281050609dc85a825100923a5a85ad0bd212e39861e88bfc8053515c759876b0f4a1b7401491a706923d7c5c8828104ee42d2014c76b0f4a105c1ab94570dba453c01483f30d623acc3a6859b0e2a469c1a48f5f217a425c16f83d11dee052c0a993211cc2432c2688ca4a34f1dac3d294570dba105c1ab834f234b1bfc8d1c24f0e720e0a8aed11722f20b7c7a1514fa86a259200fc01f00424ac2014c2410ed61e94a2b86dd0d62094c1ab84171d6642941a783810706120c15887390e76071402380290321429620b90a522420b6c7a7814f20c1429617882d91e2e053c8144f5f8d0a1764128485f90be3d7c86782ed21793d7e17282e92311217e852915d05e6453a42ec68504a1092e12590cc8c870f441e990ec8497461c8d2867704950b0e293871484970f44205864310be2174910924b0496000c16146438c8618ec1e8840b10be4884421824b000a0d82484c237234e3d7c8d1918522620f4448454638f020e0aa30c02725614e4e2da939297d31d7c7a04ac397d22b0aa2fc75f22295176a2e83d3079a449aa2ed18707a244caa2dc2150415303e2da8c0ea8b3036c0995457882e1202a2ac223255526ce4d989f381be03644f954538cf61b1aa28c17d01ad2b9676982d91d9d26ce4d980dd15c927ae06f80d913d5513e17a9094a89b0adc8908f1521ae04e418e8f9aa8972bac06c89f6a8934e9c0fa520d8c2e1cdc906857ea88f1fdc3ff81e6a75b47340f643e7a43a1ba41f38602a21f0b747e950b18506421279fc1ed25c604c24b2c6e9059125664ac896505ba0b6c79f4965a1620b8c7784959a226424417a8f10929325944ac910f12913cde79b875f1e7900a6014802b2561176600b8019256107be30880df03dd07c635493ac83cf079c2ec81f0a88b175c31554438f4a1e9c3a69284a88301449bb51bb80fa46ea348c48d0d2212cca1fc8d70d7150f60298584a877195c32d8714a873192c38a543784da1d3435487a8873308cc11b839897132e2445f543587e60fdc0f082caa70b4e1440554338b8a06f2a18c5ef0be20fe2a17c839068946ee06d8545025d12f68dd942f042224142ff84bd0a5950be2d681a90a5a13ec016542d8bfe0842a15c5c909dd509e32986c48a371c1c25884f50a361e6a0d3c1a7284d50a644c8592a84f4c5c8f2c1a7041e08340d491e4a84b02f40875297a52e4ab2a11c6b9116a207a447c4970962181c4475421888e07741fb47dd83ba083228bc59d0b5a13b2032c19b0e7e181c2af85bf0c3205f49bf81d3242e1fd43fb92950876483c45387ff0d7e23040fa81e9260a4f8428b8065016200f408e84c10a0a040424e88750fb9069e0ec81a70415507e9e5849ca67f076499f541d888e083247fc5b50c16202c90787ff0d7e22f40f493050a0a18aa06bc5b50c1e151c06d862b11fe22fc2f1888d0d7e1444487857881a7035c069541b8d720214a0cc7d111ad505e2938556a82b0304a09c04501d550461978f28a81f1eac550540d8ee20fda96fc19b25bd4d260d49348a42f05f42dd81d3242d4dd62a7863494fb16e42e08a7c9d5b4dd4319859b0b3a3ab29bac5f10bde113c9ba844f0f45223e8e593c1111e502e43684d58eb21352a04c5cd0aa218da95dc5b9257615e2980c60f03364c02a03c1d3261d50162e2807d0381500e32c86fea69b183424b934ca65313d46445217833a485c994510f885e0adc887510ba2161d6488253e3a7c65014a01910105e23c3aa02c2d105ce0b9478a540385b20b6c79453e3a7c6428c77782df211d) (q (ReplayFast.packedGroup 6 0x4dda5fdcbfb19be14f46754bfb8a72150c67049598a5614cc0a0855a89c3138433e804b0955252629d93ce928315e48e983a4927716dc9a6493980da50da2c4c5890b1e18ac40481f692473ca485182f522ad244638f927c8e93012c33e84e109510096371801f8d0a1bfa00eceb30e92105c5fd8025003a1dac3c7801f2572244400c865b0056009c32780f104a20b2ca18836b12b22502488ceb30e92105c5fd878b004a00743b5878f0c2e1c9432d802b004e007c95c846109060b2ca18836b12221d2c4b089489223009400e802b25723acc3a484170ed62fec3c786170cb6009c24082cb28620dac3a687a50e2a006407893f30c2a17c424784930042007c2d585af28b6042c296855b2362028415391dd12b205dc49c8923127624f406b891097f7009400e865b0c9e1bfa5fcc417090525864ab891f076e25825fbcbf7216e422c13f8e6497ef2fdc139828b1ce12fde74d827521d525864c28957123e4c04498493f8c2e49ba012c93f047a105c11f8239003e258400bc017004a03c25fac017004a03a200ec417003a12025f9c6830d0e1e2a4f5c9eb051209f414a8e5893d727ac14782771cd127ae8588e5c924b42b41788f34911f47ec0754485890a449c86182d122a9121624282d305ca426a242d0a705b244121cac39521863d541739154872b0e5479782e51df50e5617882eb214d023e4f180db189d00761ca801d011e1dac759859b241a105c242848287df2e4497c8c24872b007475984170e924ae41ca83ef07e61ce43c5868512490fbe1ca801d0ed63acc20b874925721ce43c6878b28621a144844395872a00743b58eb3082e19ec32585af0f4a453c4b2925307de0d3c5f582110c2a120c39c824f04520e240e282b08c8714b438a408f803a192c1ca84171d661d342d5876b0f4a190c340878d0bda223c04780ee92c325844f5910d05e23c424f5c2d905b63ce24b0d091215e0b7c778488f8ed6105c32186810f1a192c33d8eb30b3648343428683111e17b43a685ab0f4a258438a89eb0a9a139a4f5c9eb1587056c24149eb8a5a04fc561894b17e62fd41788e79225a27ac8934bf59c463c744f58f2297e7426c84f89eb1cb52b0e4a68ac305be0b6477d8e1f13d63c02561cac32192430c4f58e5e95870b6c7158f5b1eaa27ae3ac9202929b253486082db1ea5258695c8eb30e92105c3b5859b241a190c34286810f1a192c33d8683111e50c4492c925069d253616f82d91df1252e8928f1b05e24262492d1a312130e240b9836a911f1dac20b878d0c2a17b4759874d0b561e9492982cb0e2a004c01180c10a5a223c1a7855b236206441c4488fa7e6056c0ac8909202641847fd8f8320ce223c836490992120bc47f890031ffa3de471f831d05062e7c3ac900892133ba47678ed11dba3b8c75b888f84ee0c743ac8b9e8c87105c9f6408f92121c5200ec01f082e3acc3a685ab0b361dac3d292b10dba1ba43c7878b0c2e0074363808f09060d3c0a784850c86217e42f888f1e2a0b7477a488f85c6513a42fcf57218a0b6c89446438c861ef63de82df05e242723decf1f05b23bf2321c64305c20bcc776448588c21212321c46105ee0d3c242c21f0e95023e230837509060d3c10f814f02b605543a584ef011e190c2428e271e7a3cdc90146439d2245bc8b4875f2405121617b82df222500767598749082e1dac3d292b10dba1e3c30b878b0c2a17c4374943127920e5400f85ab0b5e166c95c84610692155c0778483003a0dd41bf82a5054e13bc0e592070e96023e8b68f3b05ee45da00ec48301de1ba436e86e708c2007424289590702023c0c5874a890b03bc2ab826f0dd21b741bb836b004646e41088229039602849038485212e190c3de885f224a0b8c8ca485f85ee0bc41e7909c8f7b3dac78d82e11ea5190e07789b30c863d1c1c98c72890b217c3de848517fe2fd45fc89cf17ee2fec5f985b9111d1ef607791851ea645f43de90f090bf03bc88d8f1b21b644c43dec393158512161e790f921961ef47dd408f88c225641c0874b042a06240889346803b118400e836b12b21d2c10a808f022201ca1cac01f082e3acc2d5859b0ed61e9495c84850e1e1b7437483950f1e50c4a1b88f70c2a004400d806b27e603c4240855705420a642778959240e45b479d917522220f3c4e744859d664ac43b58eb30f4a4ae420b874d0e9213c41339437003a1ce48d1878d28620daa00fc357082e1dac3d28eb3003e121436e8f5f10be0e0a484c13902a614b242fc76b0f4a007c2ecc6dd10bd12163b587a5003e1b7420b8357234900a6008801d0321007e3b5841706ae1e3c962892517fa105c3b59237124a12043c792b91d661e94014878b0c2a0d5c9628739090a03bc730874908c2176411d839505320a841c094370906161c010801f0e9646c49e486cf0ab2481c48483d3079a4492492c4170ed61e3c95c8eb30f4a48dc014878b0c2a0d5c9628739090a03bc7309097124a26cc2ec83d3079a0e5489482f509020a6484a4925882e1dac3c792b91d661e9491b80290f1618541ab92c50e7212140778e610be21d242d78643047607c41ca821109061204114829905420e04a1b8587004246c49e48559240e3dac77c82f31ea5190e7858f0305c23c22242ce610e4a1d343a485ab0b364fcc1ca85d917fa1b1c6548cb715d2) (ReplayFast.packedGroup 6 0x3582086cb5308d604346af8d931b1e30842398d8c984311842d386250b52189c898845d06c60ea44e88c20821b118431086271bd20434697c14304590436086846b16a611846978d709bd304342358de89ad335b42398d689bd311846f48d2f1bdd37a62308d2f1bd139a61568b90821b11ac5a98461234651a46408f3d219a17d42f986250c4e04346dcc37322620fec7348d279b721172086cc811a4e2e440868f36a8d335b46b7846d1ad1468e230917716a6050c6b6846f1add11ae5a991a308d618843138461045a050c2348d6c9aef350c6c182f11b210f7e17882f505b635bc6bb83df1acd436e35282669be71c7c1b04db3a8d2436c6f98da505de0b546d983df1b4137ce17a82e705b637cc1ef8dc6a8d3353c6a382e505d20b446aa8d5b1a960f7e37183df0591457686d8d4f1aaa0b946a350dba1b636941758daaa1b70b9c1788dec8f6f1edc40f433f867e09225a9d3cf16a645745ae4b53a79e118486d8461279e2d4c69794689c233844124546988c22d4c69d85f30bd23cf4a34946b86ee1e32a34c4610bea17cc898838307f617cc2f4878f28cf1ce49234d3b8bea17cc69d917702aa3cf41b9913107f648d48b6515da2ba2d4a69dc6210b52189c2cb83791a7551960eb930ea8c319fca304f3d8c4216a431385971e795186154945d809209429f6d3ed05ea0bc47044d3b8456436c0e54d319a7634c46d34b5396a6355c2348d5096a72d4ca2bc46b1bde37a62398df888d711ac2348de89c23016c6fed45d10392d4e230917708c218842d486270b2e045c0aa944f1bfa00ec7088f3d289e11842d385a906de0e9c20a8b529c23513c6fe84610c42189c6fc8d350516016ca2b8e110cea0924115881d035e51763e88080a8af18842d486270b2e0df479e544fa89e380c2378df8a89f11942348df69bfb11842d386210b52189c2cb84150456072c1bc836f1b5a0e9c5a94d319a620a3c6fe544d8fa22072a11c6530dfd4fb66d582f71b6502d616a80b49843365c31286211b1e1d7c61053e185560d529e7d17522ba364c8d1c4691b1d45762308d2f882a44c2693d15d1a4e36941458d2e9a4f0a441428d26a2bb37a46d382871a6144d639a8660a22f37e41428dac990304f48bb4b5da34645725acc22d0292072a5aacb59092e2d525a9c6250c4e2d4c6409135222e2d72640cb530c4a189c5a08c81087231ba9a6c39f070d4d1e035826aa2671b4c1605113a1b6364a86ccb15161a1eac5894db98b4e16a41d583a923723cda622c6250c4e2cf46229113187d362e35482669aeb11ec6c54d3d84de37fc146828b1c2a480c69e4d2384de35b46b0828d051635d49018d229ac7358c19083151acd358e6b1831b1b7142d62d385a907553ac60368264994704f42444c45988a2cf686c8b3c988b18943138c3f169211046514c3f8c4a189c62291331b6230fa6dec6230c4e278c59c80f918a930fe61f8b35084e2cc261fc42d087e30b259ec6250c4e2cf461f842d16652cf63128627083e108459e4c338c4a189c5378b3d216a30ca6d8c5f50be63ac269dcd3b052e0a2c6d84d3b9a760a346934dbb8d4a45a26cecdf11b3a36f46f48273051636ea6cecdf104de36946d38279052236749018d269b7b09bc1388285050e36f49018d309b7709bc6f88dbb240634ba97cc06b04d149b60358264a40701ac858c6a504d12eae08d8346972b016c042410d818e04323dac7b51d2d2c863d58ab89637046402d80809633189c5908b1b163210fc5ca4b218c4a189c5908ba108762eaa58dc441087a2c6a5dac6252162480c22084351769480e3128627164210dc58e4d799af2359c1918de49af30c6418b8d78a3f70dd43c6410d8c46189c73482ad027a04325efcbdf219546e6312862707d2116a8d8d1771b25469e33a91a58e3e1caa5a9c62716a610b42138421167d2d4e312862716a631dc20f8b4696a71894313841b084a2d4a866d0cd1bdd468e23784711bd145de3108627045945d66c8846f1b1d45b62fa85f30b4e18942d4862707ee0ea422e516984d20084330515d9bee11cc6f6514f827a072a89ac43f08662d22899c6250c4e30d459a8439188944c6312862708b5446e02f909ea22f10c46515113886a10dc5ae51118d5209a287cc6230c4e04fc08850db8c42189c0aa822ca1b31894313842b085210745a950cf80be0972866c4711c050916335868f28460912865c0630642427a79bc6250c4e3cdc22e50b5886230fa858c6250c4e2e5c5d084391631429609c8110a13f1a6412d50998c4618941fa4f379e6e116a4f2c6230c4a189c59e8c5901f22792537c6250c4e29ba61bc1490569276e3118627166630dc07c89daa12318e431f926c8e37188c31286e90d521c6a830c14905593eee06387169ed7074c30581e89e7b072c1154f378bea17cc79b4f3b8b6a4f8279bc36307f53c6e1ba87909df317cc2f4878e977b140c5de4ef18d723b7645a882a821b01a40864eb78d5247f274bc03b048539a63118627018e01b408a4df19be237f46f482891b4d37c67348df1051a3692734c285052636c2593c43708822c9a730c6e324a502d605a8e6085871b7435482c289534954254804b0569399626f92549cc31b641818343040e0b0237bc6390c7e1bda72ec08510fa1f4a72dc5af0f421e8c35483a104d939660228bff826a))))) (q (q (q (ReplayFast.packedGroup 6 0x3cea461c891118525e62e884e892ef25dc3d887af133125de4bb87ab12f12cb629b93dc964f3da43ac8f66964b27ac74790a704ea438a591c607275a3cea58cc2a7190129be0ea85e893cb06942d849db889e0072483cc0f03ed23f60d583aa919721c498644fb877a50ca082c10509f614b23dac6130b010f5e2be84aa87ab0f5c2f283d48bd316ec48345a98d3e1b9433045a78b9e234a2acc0c727e10fc61f885591ba20b946d0455985a62d721f8cded1b4a0b646e343cf803603b21b2c05103931a0c937410d8c4617d42f98625021a072420c8b2307f231143da90b50ab20d941a4829907ea35e41e78dbd1ade0b646b043cf8c4618941fa8d791b7a359a1b2c1c90bea17cc086841907f231143da90b50ab208ec2d385a9074e0d945918bb50bd2348c1e78dcd1b420a2c465828d1a5a37741f886791b750f3e2fa85f308320fe45da831711fa01ac13486a513ca0b641e782df13b6052c6a349e59bee381c1468daa91fb23f416c8d33051637da47ecdab079e30ea2f4c1c90bea17cc086841907f22ed43da90b50b4e16a41d38b230bd20da41ba88fd16a6094247ec04f009223f44f28a6f052e37dc16f8d5094df348416f8d3293cb356416f8e0691fb34b46ee82971b991566311862721f204441a48bb50ab247f44e8864904a234c23dac6250c4e29bc6198be311fa10d463b45598c46189c0088013022907260868b19039204343da8f3708f627942ac8d5e93cb27946a182df1b21279631186271abe363c87c81111a4a0d245c8829704fe365c4e88d848f6b188c3138d710222050c6c941c9839204343da909913ca0c6c58ccdd51aea3cda4f2cde51c160c4c16f82d905c2370c6ae8db51c320a6459e47b58c4a188438dcc6b08d7318c1efc7ab18d107260868bdd01ea188c312909903920c6c6b18dcd07be37743af8c150e0e30a21efc6a505420da41348b911b4201ac1458d2c839337941898dc303920da41508db51a7a2e421b4c6a5053219fc128801104d107266ff86230c4e38543af8c1501fa2cb2086c10d0be6072477c8e610dc64264164943505960f2c6d883690036004c01380c1164a0f7c6d68e031ae2383c6ab82f117ba0c846e0826504de1ed21efcef921321b8c16481c90be650d41b482cb0026009c59280c11cc22c8c38d83df1ac20bc469f43df9df2426437182cb01820b240e485f3286a0da40098027164a2c8c38d846b06460f7a235cd5d05e236d21efc1c916463be484c86e3059217cca1a83690596004c0138b250182006c6d8846b0c4618943cc89e518b24fcc28c8d77163209940aa815b07be2d646d74b258d0a349c15382508e3742647308d6f1c161c6c3cc86230c4a279462c85191b22056c702471b86460c74705871b1b7d2c8e3128627164a2c8c5f08bd5087236c45eb4b258c4a189c5f88b2f164a36c45934bf18c4a110421a843b180236c45f84be38c4a189c61988fd14de2d1a592c6250c4e2cbc591843d164911ae0e4846b17c61fcc2ac810d1b26366c6af8323187d334e3838cd29a4f1b8c11e85a50b4e48d434286af0cc12f8e23581c90be617d45f183f71a4e426437182cb004e0da411e85a50b4e0d346c68685054e198491a86ae9a4f17a40868c030be63c6c6ad4be3821a2f8c601446b821a300c0e49177029e11ac5f1cc450592355c70186e305ee3832235d17702aa07242fa85f30bd20fdca358f3c88bb0b1c164801308d507263128627039211ec22d91b922da072423d91b90c4e189422e810d180608f491a838322ee053c6ad86e30596009c1a6868104c644d20e4cef917c648d40e4810d11ce1b8c165801b018209942228d6c87bf0f7c6fb4be383920d3c6938da71df2239c37183e917c5356e9f68d551a8e0bcc6ad4da79df2365611e86850dc646f2693c6250c4e116c8dc916c8ab3188c31390a4839307240128ef8839318943138db91a4e0d240e483491bd20fa41c08db31b4e028431086230ab236526d3c0470bd217cc3c786e31b4e0b2a6d9c3810c46189c08885f30b52165c0e68d431b6637826f4c8e71df137869f68d251abe04644ea4db9853e36e41cf83e927ed36e62d48597039a17cc1c08ef91b671b8c16580131b4f008c91b81909b2b481c6ca41c9847a4a4c1f481c9070136360868d6d9aee300a0e4c04d23dd04360e4810d22e935a606081c2821b072408648cb9196374416e8e0891970b641798de0839310540e442338466232a69ac14b263d34be32982ca96bb0b446d541c98c4e1894230845b03912d4e3428790821b2d74230810d029e45da0e4c1c9289d2cf6027885c88d7192c12841c9821a118459e8d2f035e07241bc837d031a36346fc8dad16a611ac6b481171b26052409b8d351ada35c26c6c6270c4a118422d4d6d806a38426b4c6630cee19d47098d3b80a249ba697cb3d08c21884313822b2262364a694c0c1058d11ae88b846a990319fc610c04f04a111ae6d68def051611ac69a4b59851609cc69441c98c4216a4313859716b207225a9c461236111ae230911287bf35441788da6821b2d4c1ef8d6907be4f3c086846128ae17d42f986250c4e36cc2358c811b723cf2235c6210b52189c2cb83790456453c11643dfa79e2d4c23086210c4e0f7c6978d3e87bf4f3c23086210c4e34bc9e7810d16a611846b683df08d235c21efc3df1a76) (ReplayFast.packedGroup 6 0x86c31853f98b6a4fe29edc5b527b5350e2db8d428f8f0e7c1f487c711ee0b320dfc5c3037d50fe01e8bda9283183c4a04065876e019228dc5370a35136e2db84daa3d716ec8f54c058a6e3012a1ac9fd0f5e284aa19c6a908cd4c0e07c93030a3d3bd61778ef4a807322407e8c2ea4c7498c39553ff9126483c07c81fb03f2163c9a053f7866a27b29f8c0a10a2d3ec607b8fb0820b153408253ed809e47ba28bc5d10a2e072a9f3c43518dd4f762b393e6a343468489682d722b5366e11f8d9a812302448ee53db8c0e15d29c8c33b17d91786449920f0bca17849c853d790ea23429c5c0f92716163c29053bd83ae4ef29eac075263520de407920f113222f4a22851c864f07e41938837101d4e6e304939aa7a71d3c22687a6a79f13d49e1c0f927214ef607b93d6a76b12ec2d853b1a7fa1b1a045c76701154eb62028c02a74305f42bc416581a205929cac40524294e4e91f85850b9249529c4c2dd204d4df65f99378a6df237c70691b70f110f5e02a83d6a6db0bd4821534594aa0cb45254c2b884a30aa432c68b095520ae432882a8b0316049a2923e91cb22e447253638e4a4e820bac18902e905960ae816501ea14d428e535b8e763cd29a7c8d30b363aca99bc27b22354cb69078e309b43185c6d05325880e485298fc4b10a6e135a967c19d08764b3a977c19d08764b9412a92eea63301340c853039136204c0fa485999ca1acc5e5406980d200b2192c80b101e216441b83d5064a0d5c12983a8a57f4bfc0f6529381b6125c48041df806a09220bac1df02e9175e2eb81ec812f025c0c581c6a4c7191c47652158c22037c0f64e199c3207e2615c429185536162a58c88867b0cf46c289c8a40f03640f651f780da042a702c4971c0a473e29b9214a37b47d44d351b989ea4db428651b1877a23ea8d1c0f909ea4ef40f6516d81b64dbc69f4e059c0a45b28bbc49722d945d62a58ccaa2db16e43068574870b0e141cb51698ea24c928a7c5831a252e961dd83b1174944d634184a4a2631dac22c87a2a22f12d42a68d58a22706949ce50f98e7244d2866c8df0d891f5641287d4a16b173470750a58dda13f27f3c53b23953ec619a81309ed346342848f529ecf151427a93c29e7b16843d04f378c921c5279ac5c724c53c6e2e684b50a9613a2560c49115813be62a281329d5b1bc42874e5b8a8a47da273c6830cf2139a70cd2110261384e30f8e129c2b1d3c3d04e1389ea03e429d8d7903ea1634708c8ab1015383e2a5862e9c1b19e43624e0b89ea022a704cc63065a307a198cc6306622f2a703c54d2389381644c88a28bcf22642f347538852107c61c465f8cae197c3a98d708c9f193c32b86c49c070ab415f82b497af195c248865b09262f5a6ffc0bd1bed37e61528dbe9bef01a40854d6789be13746b34def894e129492a804b0cfa0ad26f4cbf30949379646f94529bc3192c32986c69bbb027c159490992120e0a6eac0bd02151946328865d0dfd0fc61f891aa80df0994133806f0e39373632694028a271b8c166450f8a1e175c2894da18e76368225cc4dd265909862ce859b0752357c13040938972024c2764dc38a9e13f2051c069014534ee69d905c9b8316e42e28a949b7f1a246104d3b9fa606d472946878d0e34ea6dec74f0f4d165e2cb86029b771a0434185849b7336e421c8441187136e6660843518cd0e161ab83849b6b1dac3c7426184c200b2246c48d287d36ce2248e929b5f10d4a324dad81ee0cbc0984dab8a7233426d3c4ed271213aa2c3c6830b0d041625a81049b4b14bc29984b50ab536866d0923e874711141b1848107464f4c1c04da18b924cda6cdc2390701365e2a18a029b2703dc0fc4d91856e0f6a6c7cd591b1b0044009810a9b0b0cf419d8b909af313d407c81f51aef4d8c28e4d75a15234d48834d718922159c2d84d6f95e61acc55d4d6d8c4a159430b876b2355359e8e782b486cf0bfc33c942282eb0d9c0ba4d639e6a15cc7624175833e05d26b0c59b2761357e11f823b075135768a8915b0ae63f9a6add15122a6140c8ab4d5989de13a433e926e8117157c30688aa81130224000808a9aaf06949d1472187120e04390836a9aa3107c21289e69a8f15349ad46318a9e18c42cc859d0a5a17fc1044d438c1a4d3a4e7c23b22d109161448244936726cc4e74d3f8c224c0a69cc5b71a7134f62db93189a6f181c9c94d3585a24ffa688c57b1a21158e0ce93da8133172404c41c18b8a0702259c60b276905b62b1816c891b123425943d78d0e0f5a699c29f1a6934c634f82fe9a5b0684a2d4d2780de396a53ec5c514f9349606382c68d8706ac9be445188a21b0a123c231048d238e01e88e29a4716d43039394987f068461f47b58b8e1ed2690c5cf28a931de10e8eac98b31dc420a9236988b088c9a54c3f842a4a7a294c603019214a2619c74f257d30a627a8d369187151c28988c31e7530560ee8208981f46047a0850922f530063d5899697e30d242444be38b8e184c2bf4be18926196c24886570a9e1c4c2954bd78e2614ca592c2a504a127ae300878e91bb27ac59288dd21160a1c738494d8a2e476a4a5c94d12952f569ea889c976b090442f82f30f790fae1f5860297132e2488e82e921fd2e2616882dd229527963a789e496bb1dc43014b59a2a23ec418091229333182429c84f51712)) (q (ReplayFast.packedGroup 6 0x53c630b8602a9cf32344f694e915ba484452f860b0b7e18ac45f87ff08c208bca788c7303ba083422a94e6a9e32b740ea84031a7e3212908d4f12422539464954fb8342084c60a4637844218daa78cc7d29f653c2a82c40517d9540ea7e89eca9ff03dca7f5501892a05dc39154ff888207e2045c6bf15ba022c98254fda9c22b72a7dd2112807324c3d58c90a4234844a0189db18f9500ea0194dd1919523e0d0821303b6523c04654f586d60e1aa01d2112723085c2d35211a806323490894f713d94846a018c8d0b9e484429a94d0a4232b74a7a8c7d1686074c61794e11f63364c9088fb09e7f2b745f6939101b23cfa8d1c1d301b614ec8d154f9a79e1ff2a7bc2210b4d53d6a0194f19a423232a01cb4315ba182ca0194ef185e53c4a5c8417243231cca7a89ed29e63212a7acc73185e2b7410f8bed12ca101415b9026a9e74ef42a393a6a9e316f464854efa9ba31f2a76c2ef1d4d500ea0185831915538606d8c84a80718a45a1940329da045ca70822ca9db500c64889ed043e537aa75c09b0395500e64885ab15ba182c0e987b118fa0074a5c84190f3e31cca75880b117e07e479d80f5280614d429854eb95ba1ffc6b08bed02ee10140f554e1a9c2483c45e8f3b29d3151c6424d938852364aa70d4b929c1539e3d78c92a9cb1eb464844fd8dce13f2a71c7ab1925538663993bd185d537e3d88c7ca9bb1ec4648450195ba182c2ff92571912140431594db8a723212280c1dd18e62b7445e88bf12161ffc9178c7d13b630bc64984370e0e1d9c3cd408b8ffe07540f489db190a324c280808aa76319fc9d84ba1863e1e645d054558cd25152a6cc1dd0eee11541fc54d78016001c1c7835f29ab190412e549b8d321b6418a949aa9a7449c87983131f6944e612d8edd0d6d39fe89c84cf1cfd4fde2a18f3aa3b702848ed528f882e1cec30b8be30f161e34341876f0dfd30ae20a928e967f109420f8c74966731a419a8a10867b4fdc6174339867a300c5dc833913f92cc66158b33167e10745984b338836108c5994c3590fa1f4c04149e58c4a2792615c41f185530b6171908e83bf19d40ef4b35986a2cd42188c2ca7ab05dc9ea54d18c2a18baa67c55f261a22a640388a8a99b185496154cb888651a44b287a0a993053c09c82089a6b5324a008d352201532685190c505ae4252a63c0ef1e81531600a836aa33b1d7c8ce54c3851609fc84454c1a1e209cc8604de58ed637928cec75b233952fe730878aa65b162c99687fca97b084c98a5249878e4924a5048d590a623529ebc0330cce133c2b9849f27ae1aea5d6cbaf17661ec45d654bb86121c32a0ec21d283952e6224801ca96f0b2c1fd5367882e18543b59209243217643c7452383aa10146c8451b9016203c45588990b1a148a0fec61f096203f40fe851a8a5311549b387a50b5e168429493609d5701c413441bd83360edc0de45819d561602a59c341107a209486554b1a0a652c481c82d305da0baca5954b1a9623fe417982d905e252ce82e90251ad23b62a58d4b329623b6416f82f7204a009482e54b1809e52c41288299069240449bb91ef1f020c4c81254b3a9663f240f28ed9009e52c412894b5869203baa59c05306fe417ca58825106e60a6415282a7208e4044724905b0e3e08cc333882311761d6439554b18c961a1482e82e105ee40949f58ed8a75b100c9d654af8d4a47f293ac67324e912ae33e84aaa95b140c265849c8c6f173c31b52758ae624dc93a8730a95715cc49b92750e5952a67bc8ffd062e3fcaa53c15301dd5216a41948497bf2f7c12454a59d821cbc76b54a38036004c053485fa07609c480947bd90be1ef417b82e11dd9528638f835ea89b00dca268084a93f19ac1244e17871e385aa4ec2730491526e12d80070581177e0d585df293318041085497885a20fa9f4c3af27d1525610d940883f703f40ce81faa65f1544997549384424b0a957c5c3255d5246304854724d5523e0a081d90411523611192c2a79f224c90781d3279d46e63088f3517c605dc24a91b903cd16b62a785ac9aef03f421481f90b1235da3c9c1a30426041c104472f82d215cc38f81830f261cbaa45c169030101860308086a913369c2ad548789f214caa42ccdb1a321ebc68e5483a90233743d58cd8a9031eb43d88d1aa8ff181c304860b15e95136a268246a8fb031c166544983a616f43059448a8f72f3ca3ccbcb0f562f42a3bc21b0d9951d615a82af00d609b2a1bc45503ba4d9c74985af0ab2084270bd25d0ff6433c320835e9bf737ec3ad8e168eff1e1c3bf44878896121a945c05b006204640424ef58cca1a4c26886b89247248c77a41a9a86e24e40d4821097ab16ec307928b17aa4e82a39c6eb059951c605880e2a8df018c183825a815301ac14d80a8a8db428485b827d210d248ea36892305ca0b9c7ab4923a8da3cc41788922a8db0bcc17a82e91e513bd6a368ef51dde0bdc4914ef585da3bd2a36d0a91dfa0bac862546b8e8e0e6aa34c6eb05914bd6449920f27854b3e27a853b01f6147c97a92d68c63185c3b587888ac7151c9d385628bcb1cfc1da92ce8bbf1d3c3d445ad821218c410d85ed0be214b42d6820883fb17942ef811303f9516e3bb87a0a8af00c4332850928ab133c24e46ed8dda0b2aa27c17d11f551160be883ea717224c907938a8c63) (q (ReplayFast.packedGroup 6 0x3fe6a18c84817302c405c84f68133157c56e8077022e484452f895512a21eec3ef809901fe22c43938c9081ff182c30c86d50e0622b40e980fe813316fc30c87050d2a03fc0cb887e80ef27b404c85351e7e02644f68c8b067a484452f85bb00ee2b74307817d0af2229440389ed13ae2d0c04c85350c2a118c648862f18fa1eb42cd930d19264da4639457d8c1e4e82231c615013214d42be4099992227b456e921114be20b403e8c83013205dc0be927f1915026656e809918fa4b544f6921114be20b403e8c830b8a2b7464280db0c22118c03b81e7100222849d08c8b24ca152c39d9512905b026463e921114be0ef42e28add190a18442318077105a06e43fb87ff0d7e48bc9d08c7318b2322a416d21114be2b740bb817d26b6322a40cc73b17c515f603b89ed2422297c56e92650c6a322c10e89d71685026656e809918e6075423180772422297c4f68c8509e6322c2be87fd241e54445a18daf185d15f656e81d51cb60e92279c17d0b76250204ccadd13da484452f8077105a2d0c4eb8c8b03a6065c2318c850132320c2e1807d1cb6474204cc82d168627b46428add2422297c03b89d71916118c30985c7013213cc7078c8889e7036c9e787e1129102664168b431b0a3ad49088a5f13da01ec5d38075190a2b7403b89d71916118c27980db03a60e943fe93cf1912152c40c8f1b096a0264075857d1d953ad69088a5f13da20b45a18add00ee275c64584631cb705dc9ad4d8593da2b7464280db0c22484452f807713ae322c0e9819708c603d40fa880b101e1ffc44687e7074a04bc0bb81b50f6a1254a2091cb1b0a3d1a416c46309f7087494f859d22d9118e64280772422297c56e8c8d0c1616fc90288bf0d7e4e84645873b13da2b7406d8c8d00ee484452f84631906156c03e8f6d26ba3ad2231c0772422297c56e860b0b7e481445f86bf2742322c4f685c90c2e48fca80857e80ef2b749088a5f13da1c9403b8b43032e074c27d846300fa320c4168c8d0c16481445e88bf241e1ffc0fa811909ee07a464581770b92185c91f482d93da484452f846300fa320c03a84fb00ee2d0c3928c8515ba074c9088a5f01b613cc645817d0b76240427b84950ffa3c6c9e78c8889e72b7406d861103a6484452f819717c63cd424a81770e460e944058803265207d44488c8901ea143427991c288c713ec56e80771686074c9088a5f032e1c944f691c71916321430880db08c62f8c79a849502ee1c8c1d2880b11061fdc401932903ea06ec4488c8901ea170c2868e5b190613cc8e0446393da2b7464280db0c2213ec03b8b4303a6484452f8197191a08a4902882d117a22fc464920f0ffe1fa498781ed28b210641ff8463065211fc63e51c795ba074c9088a5f032e05f42dd81bb0fee1ffca8644fb95ba01dc5a181d32422297c0cb872513da13ec8e38c8b02fa16ec0dd87f50fee483c3ff81f5023a13da8e3c9ed0a6a3cfea749265191913ee56e81d32422297c0cb8127024207d440587ff09ee322ca74950f191913de307817d03d101de4f6921114be01dc27b807d190614d427d9331191913ee64887b10f5631f44ed8c9289ef01dc29a89ed09ee31f4a748c8d0c2a087431a44f7a422297c8e38c8b15ba13dc6399307077a324227bc07713da022c19ed4e91919022e3928c2a80ef27b427d91c7191650746468077011631f407a872513da0cf46158c72867b2b7430781d508063cfa045c0f50e4a31dc649861d0c2a4a34639808b29fa04ba045d21114be16ec56e817d0c1e022c3f140798b9a45b203bd41d191a27b49088a5f00fa320c2e694e713da484452f807d190601dc03a941d191a471c64585bb15ba05f430784fb01ea25544a88079067a1f843f187e511261afc94a930529c21254339858f032a3c6c0698c89268207a203cd21114be01f4641807700f201d42dd8add02fa183c4aa89510ffa2004449929511425384982858f032a13da19ec4fb01ea0cf227bc4950ce63c6c644851d09ea13dc9fd433d93da0cf456e54e1a422297c56e817d2a1550766428add2422297c4f691c719163cec45f87ff02fa036c0f383ff01ad471e27d80f513da471c6468c2f29d2507219ec33d29c204c2a0ed21114be2b7490288c90fd2321406d8131065e2fb28e3c5c7238e5074a73d16d18f9507656e92d5880e2fb28e3c7251e6a05dc30985c709f603d456e89ed2a06079c40187e72a2231f419e81310a6a18ba8b6c21d255513ee39289ed29ce45b4648951518e613ec79a81770c262b744f6877129fa4b540f344fba422297ca8a8c7303ba507463e83bd1e6a05dc5f1849510024ca494a8c8909f606e40c9807500fa4d846418455238d54565f18f3500aa184c2e38add2a2231f420187ad192618c431793c70a6a32142a580db2a2746e46445511843a4d2aa87cf3502ee54361d28c849cb7484452f84af096a320c2e18e5aa653200c4488add190a3f9e30880db1fcd45b6a73861522da32424e6c61d0c1e157c0ea930d0ece27328b6d4e71916543463e921114be16ec56e817d0c1e1c944f683bd185631cc0ea930d08064c1c3d6880100ea01f464988a119061dac98285cd0f1212543178c850de23c6c29a932922d95436392821d0c2a4aac20b859d0f1a1804104550b89f63242a84d2ad2a0f1d6c64854e7991a539c63e89db2805) (ReplayFast.packedGroup 6 0x1b0e36182f327111b0e81882d920d1198e3499138807300e44a082db12a20bd481887830072250416d833d12a21b0c72188b10cc51f8e2b6872c8cc700e44a082db139500e6361833d00721f7c50e9461054a268c1bd922b06f20db433187e305c640d481589ed9f86408c8128573007a1efc47147e3a0e6420c7e9905120ba1f8c01e89ec943b394c1718e4280731b0c19e86851346390c16f8e4b1c9200e41538e491ca21d7c416403986f238e401c922b1c9a0dec1b68e5717b6391a4f6c5730e3e05a43df872d094223d406f87c30309268e0248b2492831b0c19e89511c7e3fcc4a0900311630aac458494185c6268c80246c38d8625444a082e305b627b480249a38f06268c80449ed9ff21e0c52f900892ab281406f89b8928301d44aa8fc3128240924aac6c31fe60bd481889510f0625523dbc7b703bd272e81a902f13471d644164955a06a1b0c4a88ff3204a0a2c3ad81df103649cc8d3836f204525464a88ff305e2409a4a8c2df05b63fea4a0c1c7134522c620b83548e4f1aeca0c80868d8722c403a833d13961c9c4a8902712aa40d41bf8fc3038e25040f281b50d8525563939025067a272c3938a1d205e1d744164951a49a40ac50e902f00ea0de43c18fc3038e409481a8573036a1d7454b4727867a272c50e88b1249a01d416f89510e4e418c83b907106f23f340e39057036a1d744f64951867a28743c1882d12aa419a393c2df067a272c50e868511621c9c029895106f20944836906706e609bc14c8673099e41244a09013071e1a4c8678a819dba1aea393c7271faa3f2452fc75b10592876153836693db2a1c06e89a88e4f01d439381c720be268e0da89a301ba037c4cd49a39346036450e49cb9162493403a87df13960de40e389ed05c6420c69d90731fa615cc50580dd150127b603a81c720623f0c81a9025205606d42848573150122c639d88b093970dec3ef49558ebe2502458c8b1105b20b406c80dd15f5254e1bc939291630cf4458895180a60de43ef868504a20a9c4a089490eba40d416f906c929340bc16f90669283409416f90529163185c9c948118eba40923f1d083275641f23efc7df20620b7c83447df85ee0b8c81347938f26417c3af90808f271d6c3ac905a867b1c0c07787050fbe20443c9837900ae01243f182d51f8640ac72181250f0640d42b9833d141520b650380df13751f8e07787050fbe1c0c3f187831dd11f8e077870510221f7c3c980570e061c943f1433d8f0e0cf2408c8111da60b44767481185ce0b547f947df8fbe0bac16a90268fbf3b6c1698ed28f271c0c38280ef06f60de43ef87930fc73ba41bc8ec11db23b7c2b984170f0e16143ad847319ad1f7e1b6837906f61c1416a9035204640947e1943f20561e4e92a927f273d1c16077870320423b5416f903b0f0e3b5416d8ff505be40ec3c1868506f23f143c9836d206e40e4382926f26464952382d0451f8a00e481e85850e091e4e822833d00ae40f4393c5731416036406e8af48e0b15cc33987bf1416037491847038daa03bc34a46d58daa0bbc17190208dab40c416a90428d87266c06e8a1c8d2b3b5477282d71da5175e07c81d301b20cec09887e10fc64bd43ff85d68c03084c0ed8793012e00b22c8c9cb08e914062008d90894717342a593ef276d118e33b849f2796091a19ec057287908363618601081907d6361860126e106ee117822d03424d820ccc425075e485a0b2c60f02fa107c201883e82c7107c1d888112719057625884f502ca472a07fc76d094502e6203832d08e902660be930480ef01dc0bb8add2422297c0be8c8b19224d6c64694df2422297c56e8077082e05dc0be8c8b26b6323464892370ed6538a03bc07715ba02646468615017231f4112932f25564d2c31a8c91190616cc64585350a9e32143078c891a86125c27a84b1113a228c69e8893110e2244359851d263e472c5d380f500ea03441a4815c81730264646861500ee484452f8add29ca324c9978c8301722d0c10d934f269611546458c8518e6350c8e9930c817302e42148c2e81732b740e9921114be0264646861500ee4cbc64185c32362324204cd4ef0132322c07f87fd241e02e463994032422297c4ed801d264e2d0a07fcadd0c16058c04c8c8b0173185c4ab895317d6500a04cd21114be16fc56e860b01321fdc94a87ff0d7e2304982920501722d0c7b58505190902e604c87f70d7e4fe4392807729ba31f410c80b918e64a34209844703ba0834a5f943081732b7430580990fee1ffc07f4099a422297c56e860b00ee026440080b90326065c5a194dd18fa086494f816398e603fe0ea950503d502e69088a5f15ba026446092050172536c64440b98132230405c8c8327ee321205cc6232422297c56e85bf037601d404c88c1240a14d403b80b91686042492b85ed0bee17f42ff80ff2a1631f207fc219041a058c23b92dc817312d4311921114be2b7446092050a6a200440681d303ea12cc07a83ff0a5a17b42fb85fd0bfe4b7204cd21114be2b7445093f901323224a8480b901fe320a05cc0772422297c0cb8b43021216440c985bf0a02082410c94ee813322849fc8add0c16484452f85bf260a118c45f87ff117a224c19e8673190a14e424d9507252e163c0ca8199271e147405c809888c72b749088a5f29b6481219ec4f51909)))) (q (q (ReplayFast.packedGroup 6 0x3fc4803813900da509429390010a0621dca5640618d2601821acc6411fea176c246837b207204c64f6904480bb09bc5a1881105c60b5c0b78b9500ba3fd42ed848d06f640e4822875d27ae0de47e2405d972a13fc40882e300ba018614c8ed106b23dea02ec16f172a13fc3a1826f0cde204417186d305ae08d47678f791fe204e40368add284a017424e887b11ae1d7c35d405d8a2a3b3c7bc80bd1afa3604337848b0a060f8c80086b91f7e149c46788d111ae06d480388b30c8e21d43e8808900c21c2424f808702621d042b7805d114e1f825cac26f0a3e2044171816f2426320c46b87d1172a1d0c02d8085022e322414c8c8b81de3b3a644c0ef1da12e56137881105ae05bc7fa900d0e0a0a6c08b8b951c89320e1378c8297ff0a64808875d06f6407a3a1c7431c820a6471f4743853e0a947f8451f8cde3bc227fc26f0a3e2e3c40882e305ae05bc24684ff0bb73fd476a8f7f0ac301245ff451f84de19bc40882e30da60b5c11a816f05720c4c18a816d091a1ae44688875093a140c27f87051daa053481f44ff854a3b3c7bc804502964dda246ce3f1c8a38747198359809e097a0b6c66f0916017c64188cf11a2235c92e86470f6621d43e890cf0ac252b4a2a849f010e02140cd83590e8613fc2dd817902621f843f3889302da147c2ed848d0b25320e33786b89687204416b82e102de1bc450e87df2076013c5a1826f054a0a9c14c8e4b20ce404c5c7831304be3e0a5c7c693099e19bc778823296871bc40b78a1d0fbe013c40882e105ae40ec6408dbf20ce2d0c7e5905320da1d745c78c7d808249d25a1c2e105ae40ec6df906d009e09443248c8120ce0dcc829904916862e3e25f84cf1396392a5a1c71f0eba0b844f68e4b16861af414092f920252d0e38f875d0cde2c9646888bb0e5527b63ae866f052e1cac94186bc902340945a1902b0cde27b425f816f1fe62e3c378816f1fe627b425f8b43205619bc63e8c83206a1f7c0278c8104a240bc324875d10223f0c1b990230e3e1cac47688f524ba1fec43d923920162c9424e8005006e5284721838b268d2c963788b4320561f7c81382ed2042140c5924811990240bc020881099071a245c78251009e1f7a63ecb43205627b425f816f1fe609bc63e902705da408415282991c86402c01b805f191a4cd463ecb43205619bc4f684bf02de2e3c7f94937808224da5c7cc7d06f201047e14b4393da12fc0b78ff30d1648ac13790251686390ca3089a3053640bc810900b0cca1a4c17686b9204e233c1bd836d24ba1fec81a90230e3e48e25a1d02502de3fcc915826f13da12fc5a1903506fe0dec1ba8fc3204e408c01981b505da05a481082992016017c6454b4382de3fcc02b922b04de27b425f86f1171e402c14c829d0daa4084817869505da1d7481386bd06f2235c7e187d1006606d45a14b8f8cda05bc7f9922b04de27b425f805f19063f0c01981b5010e1f2c3e988b5190a408c1b6902705da4084153902f0eba2e3a642c1691c2d320e336816f1fe648ac13789ed097e0de41b9902720460bb41c79021054e40bc3ae869315024caa4f6c16f1fe627b46414c2fa4ba23b24f6cc2f02de3fcc64282a7205e0a64805869313da390c02f902504de00dc2678c89206a32361bf83751f86408c0da81691917021c70b87ca9913133c332875d27ae1aec7e188d106e622ec8d2902298fb0de41bd8fc3206a31f449b4c8593da390c0b78ff30de248ac815866f006e3214817867f190209443ef8ed300a60dec2848fc3206a31f49184c8582de3fcc3788c8506fe0de43c54c8593da390c0b78ff3245640ac26780370cde1bc47e188110fbe3b4ca2b8c7d86f640d42b98c7c902348ac815866f1b7e40d42b9893710f249cc4088730985f05bc7f9902105da409c1bc816f1fe627b47218fc3185e320e92a902a98fb40943df836d204530be019816f1fe64084176902706f640d4336902506da06d4397902293db05bc7f986f100925184817866513da1b54810869505da409c1bd9035185e09bc14d900b204a1a4c3ae86b7119e4974a378bff1ef930be1bd90350daa1a54a30902f245640ac1b6837920463f0c812871f00821d74a5584c9205a1c0e0a6870293db05bc7f99461205e199402486f113460a94344868b206a40ac4e587df1da60db41bc89ec9397052ca5180e882df0ba416e902105ea3b4c0b78e431283052c077416f85ba0bd476982e9204219c43788241006a05bc4e58add0516529c81684cb128203ba5edc46106a12e9e15092a490ef21dc3794941822e04e40a98f7d205a016c72e94ac82df1bc416e8bdb174e05bc4a08beb836a40920b8c1691be505be37886c305d20b7417a8ed317b62e9c0288035204219c41208249102a206c9398add02de0df481a416f8ff606bc1b790230e3e2fac2b681910046059c0b8816f01d252841b094c907160e341e5902908ee11625f5c71f24892e9e16e82f51da60ba4810867100a200d45d3824897b70a2c8124ba7903a1f445d38af501012e9e02d8f7d04bf02f412f4b43810e022402d811726ee3df2592d4a720592bd608b80ee9397272c7ff4add9ff20b748124a5f90fa1f4c04347df8fbe3b6c76982e11dc928767f9900505c23fea4e5d07305ba40aa4a0d10f1f8522c633a84cf051e077c40d881f24e622d439586410d75) (ReplayFast.packedGroup 6 0x2140da80e91f7e3fc41b789111fed001600280331f7e0dbc6f98ff6846b1d7426882970d7905c605580e902e2021480187d30eba22d435e423381761b4c4248845116a20cc16283131fe202ac07481712502400a0b8c2a1069903a625f84d1200619f45d340ab84de0d32041c0bb00b608d41b8837d1fee3efc0b481b5006603a441882c506360c4c8038ff10156211c3e887c30102020c0c18297097e15b425590028157016c1ad8361071619146c580ab04de1f2c04040e990861eec3228360814f1a4c1408063062644e2030c16f102201741718c8a80bb003c40882e305ae0184053903d1dbe0174a53906e80bb0de416b903d05c63b7c58c9071009e0dec83b90570eba19b47e6805d04a20db4324904b0e3e05a40748e4d04d640543498281046503a614b80e880bb0b8c76f837b05ae40f458c907104de0a9414c8e4d202a0db402e40a780c2204416b816f00ae48ac1bc837b04de0db40539039208a3f1481b866d0e3e05a40b8903f04be4104154829d1c8a40340da8033190a017c3e587ed010e060c25f856d10c9097e0b4871f0cda09bc3ae80e91c8a0a6c806869304670e3c35b835f247a2342074c75d01d105c602b922b04de12e492a939f1cca1c1482084bf0ada391408b875d0e5a06d404487d111e9029e345836d245609bc1bd837905c6268c1538299014e08cca538e1d1db23b8c7748ec11dae05c47684233a0f24164826907b1cc63f3c80b8171871e1d740da81692491029e9158299054e1a2c4d1836d04de0dec1bc86d3014e3f44840904f1ca2416c80c81b5006619b4642805f11b61f2c04080870a8a1bca053d22b05321a2c4d1836d04de0dec1bc8665014e1d0c5ff901f201e03a626886bd0e3e2c92053c66504de1a4c02e8e491c72395c723875d05764ea202ec69309a2017c77a88cf11ae49743fd87d10466097415b805d071e3f240b8905e80bb411c02e8fc680c3003c40882d705c21bc43ef90632076414c345922b134609bc15382991c96419c809869300be529c83284d11dea233c46b925d0fa209741c7904906e63f2c02ec1b50066021a007c06100ba204417182d702de029c7fa8ecf15ba400c0078fbf036a03a47f882a113a23de412f900102a60d3a12fc05b006e19bc26594ad024230d2074cfbf036a0b8c76782d71fea00dc337805f04fe529c80084cb14be52b2007c16f014e2b74408806116860dbc1be900905ae3fd41718ecf009a097c7bc805b001e3fdc38f80e901dd059e45d927881d3013401b866f022e054c80084cb295a21e443e92730fa6020c04281af077e1f8c0c840ab846a02ec02d87b2801f00dc337848b046a008c0b380e90272054c7bc90010176016c00794ac814f018402e8b43014e0de41bd908120b600dc7e881b501560db482740ab8cde1cba053c061006e2d0c337881105c60b5c1bc80a71db23b040da837b06da529477440a786f200dc3378c8106f60a9c1b690391f8a411481b81b50e5d018602e881105c60b5c03080a71c8a387458c8e50814f518482089411dc501860b78e3f02de204416b8ff505c62504767405d9686204417182d702de017426784c900c20de415c406180ba133c25f8b4310220b8c16b816f00c23efc71c8fc91d823f1415280491bf2052c05580a706da3f546b0806b03463f1c3ae8fc107520a041c78ba885771fec92e826f0e861a4c1c78259056e2332030c16f10220b8c030805d099e132416b82b99fea0ae4767406180ba133c25f8b4310220b8c16b837b00c2411472b8ee9054a01244e5406196860db4020805d0992133c25f866f10220b8c03082b91c3a3b841528159015606bca5242b981de052c0a98e4e80c3017426484cf10220b8c16b86f11daa3914381903e80bb2d0c40882d702de01747fa837b06f241147e281312071017602e8b4310220ae4030426b829601ac699826b014e069495b42b985c60ae41bc837b1d823ba40988ed885731ac43378495091608d46df837906da03bc0a5813902a6071c15c84eb057602ec72490591f92411c01b805b295a05a400742bb85763f5472b81b5052e28da15dc75d18fa38e47e3871f13d90ae67c38f751f0204c63ae8c7c80c301743588b43092a2044171816f1d9e04c47f8816d00c252a423b834b0296054c56e8e3f200213ac14b8bbc80c31ac424a82bb04d21aa403084770696052c15c42bb892a004400d806b01da0ae60a9900109d6140c62340619ffa018480382b90a06127a15cc66f093a1b4c43988b3057505b609c80ee8263204417186d305ae08d40b7869302620d6471f82830a3e2e3c90982b9062a05b21acc16f10220b8c767814b1ff20b8c76780450d260a0428f921326ee3de2098c16f10220b8c7678061806e0d6202ecb4310220b8c0b7805d006e01840988ecf06b3250471f413180c21d0c349826f0cde0b8c16b82a506f639242468e5724261d74540406184de19bc17182d71fea39141bd829b0bb6411480690390eba1a4c540921280bb2d0c40882d702de0174320869300c23fd4806829b06f640e40988e4480c301743498641168605bc3a18061053240441bd89ed203d01860b7881105ae1b4c1718b4300ba0184349874300b61904137866f1d9e2b741ac94ad093f529c800435990fa1f4c04381b51f7e0df44f6900880c31a3c349866f06b21d0c0308ecf1ef2)) (q (ReplayFast.packedGroup 6 0x42dc1738f4891032204441875f21760b9c7a64883a1a60b9c7b84881a2ca1d7c8a6487d8d02198243cc13701dd21de2408489027a21d61018df68f8b04a41a341cd889e073410e871a839b0734227871a839b4e1c62488750f8a07344f18d2114aa313c1d98ad490eb4d2c62e47c5888e30ea26acf271de60b4478943df81be03744d843b383aa170c24b80db02fa24020e6c44f18d60ecc631821928124d2c2d6861d039a112c8b686150b6618d429a807718d2315462e8c49189e066c3a3855f0962125c3e288a70d7e220426a9176839b073452a43b3882e08645f883df039a086422780e907661eac63543b394ae2e7c56b83b32961211697892e687bf112c03b41cd839a0f7c2278c6a839b318c4a281a10896113c31385cf0cbe08640d085cf039a523c31b47979cbe09ec844474ba0a63f2c0da8e4a8c8b0ab460582b48a4309b4900447f869211fa28ec44709af104c24144a588aa4d3a24fd1df25610fbe3b5936e874b09cc8a440ff8e6a03fa15dc57d013219cc93142b9911614420aec04d24f60642074c2b90c2a03a461283a50f5a300c69082bb1812292c9b9932f181a275456583ef032e1632074c0e925f60ae424f81af02ba1d2c601449f8572185452580e905725234984415d8572057430a82b92586292a0aec2b90c2a0ae431a8c250a6a0ae49a5815d097e2b2c60c8c1302fa153c4ea8c0d00fa125c69c884509490e960748c2682bb12c461285c101d221dc1d2815d0a7e01f426b888111262f7407d85210a3a1c1c27a8c1087df127c15c415d81d2309c61287ad18060e940d78877096212fc15c86150c8a14d45658c0d13aa1844112934b2616306469e8d430f2e0fbc44e88a300ea0d24449889102b90e961d28a4b184a0ae444180e905722764259c61529250e9643a8877184a170407482b9074a05dc52585cf11122b3430880db1fce301444580751126072c7b384b2874b309407482b9074a21e49a5887d149a289c3d6821d180521f615c934b184a03a4622821718061eb459748798a7e21d443b84b1184a1704074887d11122b3443c8c1c9113309415c88838f5a3484601487d8a7e21d443b84b1184a17045238a1910f334f406d875927810e9643b83a510f221d643a8a4490f33d9c44a888d0d7e3f9c6a18ac8874b14fc0748879159a29340e983a510e921e615c934b24ca184c29f8877184a1eb443c8c031ece523444a8723143121de15c8495103221da43cc8750a6a12c461285c105721eb4601821d044a2914594890d13a521d615c8c2501d221e41118875180521e6a6682b890ef306424b8c0c90eb1eb467d487382fa183c2e0887325ee1d7c3ac81b917164e82439c88311121afc3e4925e8f2f183c2e1933d0131163630881d30c3a13d429d8d79279a4c0c2c6880b0f2e22aa1d2d4f9074921962e192a290c7115c6de4849914e22748bb44a5a0ae4eec252867d0f2521163af8c2490871b7479b91e881d30ae40748c031a421d2c15c80e918064aac2cd93668e974a3c3a54645857249943a5863485770ae460490b5182503a6565876b05721854421949301d2103410d8bed26964d3c22a82ba81d30ae430a88432926292c61283bd08c22cac4228a4b01d248943224843984a212452583bd17b6275460680ef01b6210c793484993aa0ae430a85cf0c5e14d496c8b2b03a6303406d8fb117b9211e3c48d5f21f1211660c88338b8e20ca421c33517b920ce30a862f11a61cec318858326b6063c2bf82270aa24f1a418c64508de0d623e9c6dd0e29186610181108c0f0d4479345e5875e4c02259c1a1165d07de0e984b3105e07da260c4e50ab50e162258bf885730e1415c44af8826111424143859062300c00e841913b64ae43e98077165630941c28a4b076e19145654385983e1f4c4188c25180652e44ed8bdd257201dc00e841915961cfc595819d17fa181c2da855f0c321f8c20b938d1016203435f884d10fe17945c884af260a4f6c0bb87250eb60e12257c4af0a6a12542608c09014225e2418cc1f0f623092408c3b726011f4e3e9873b1831158e30485628fc7182c0e993a725c91f4e60f8c1925da1dac30b93de8f0b0ebc3c247bba816225a3c2c19b0e874c343a0d21b25591cbe1a48ddc8e5b087c9d14705876e1912318c73b0c611c0ea1b86f3882a53622c8c591255d1b4e875828921b91b36a618e6c83f710ec0fd46b188ea218c8da466da1be3e8418991008c8f066c957464583a616eca2745db84ce362c2b7c74d2431147e013802b03c64f7227fc7252411127e10e8b2a891b08949ba43598c1e5112162c61123450aee6128a4b17fa3064565937f24364c3215ccc25183e1eac613426b83a623ea12fc725260108d623a88c51e7508ce17e847482e31824315416f866a1c1c96740e994962fb40cc8aca815712fc89a8b2c8107016c267808528321af2030cc4100bb318c007c7b118d100160b7881105c60174767800f1ffe014456e82d71fea1bc450e94a72002018408b814b027238fc7bc8417000a0adc04180e9015603c2074d0030cca02ec02d86d30f0a18548048793046a233c46887db11720404379853918c902ae6c18d7f23561dac31a94848107014433e893f01e24de493786cd1ada5212002c0bb00b61b4c04190090466001405580e90f96492c162831302e23fc2074c0050102) (q (ReplayFast.packedGroup 6 0xb8c8804b439e62441c16f9156966b2cd417382ef05aa427259acb351dfa0b4478f4b3585ae0ba47764b2f8c92192c38945498a92337a596cdfb0ebe3802595c021004e042a594c2b71e312c962db92b4963716ac3cf852a96330fdc1164acd8286116e23d835087db116470a845a87d70fb41f54ac1824e02124b1c29f12c52a067ac90c705ea467a526cd631e59135626a8a4d21420b548494a4d85ce0b6c87f489f8de236d21e7c1c5079e227a513cb311669091e021824693db00c458d41bd8b8a06f2439d4b910e5118e0218462813316ec04c49eb8e9e532a4ecc66f295902ee16b80ba939704d46ff457d8b7615f249bc673126d02a602480a8930f2f5c015498397c200aa066c0cd21491bb606686ec930347f4329925281a7122c069497f8b8a46c2461c6091185142e6b38dee8823183428543a388220e8a4bbc65304d925c630589d892db101c9034969924603a24b3c1b5010d091e33b941f048d258e035911092c301441b2942b278d257e33891a881770c0405d91328e330ba41778ece8da71b4c4af871905260a44738495f8da639ac86e829521d51b4e369895f04f609f474d495f8da63a1c14191488da709e4140827f1d1d0e9636983a528da09e414090a68da7257c3698285051a438a4afd087210a0a4c84543a584e209dc1d2495d8c4e180c2d1820a92af14e4504494f847a004c01380c723c9250e4a190fb061e3e5a4a1c309060e3ef24a0c2ef12820c241838ebe92833c341878eb8925b24b417482f5127b3c1479983211d7524b64968935a1ca459c1908fa4925b0b9c78583091ee5246e48d8935125a03a249ad08521560c847c4492d85de3bac1848efe923742a484683071f19245e48b901d0606402a48bc30905fa40ca435d01320760c248354849a36616bc933465fa69200b4560807283f303f421481f88caf16e42af861b096221221fbc6150c6a53442e78226805729344ca802b07ee52e432f898887ef00ac4ca8c01131100ae0158a4d132a0fdc51386568cb70edc96446578c2a25d49558d21251a4d2c3928e3d12c10fde015865b0cae234c38a83e18b364862015ca4d10d6110c4ab893107ee2654526886b13d62b3401583e128763a4a015c3f7132a0ec40158a4d10d627ac56681d10baa483c43384251302245c23a873f033a2034426839b005607cc4c0865b004e195c0108115128e1c5407e83091f71245e56681d10baa203c3f3861508860ffc23892090e4a31644b0897d128e524c07e92d7122921ae51383f787ee25d232fc7b112e90fde4ca83f70f562934a5c899687ef293420987710056262430a8d21044a1e3440c891f1262245439289d7130900ae0158963122e197c4a08935132a0fdc4b88451125a246c1de8921130605f42e2894f037a4a544358943084602e449e43f7932a245c32f8941123624d4490892d130605f4228894f076e066c0ee8771088e104c1fb835713b6263439e85c5037a1fd44258397087a250a4a0ca81126924ce2d793688cbf24d431381a1126625044ae85cf2622197a4aec941126a24cc61f8917132a272c4b84941926a24cc0d0802700421154a5e810f26c124ce49a89170056257c2e7821711a600ac4b3899512661eb44ae49338c4e173c10b89ed0be2523248bc9171269248630b8940837706ec3ee4917932a00ac4c0848f0922009c01087b1122e25744bb81dd0ee2250422a93690f4a25b430b859b0b5e1c0429c91b30422043c09e8969028a13a248bc9950f5600ac48b89db12cd245e4ca87ab187e276c49989210a3a2504209897f122e185ca28898695bb0894a044acd8c42124c2b3861516b92b2e0e981f88baf101c2eb4a818c2a25024b7c09d23b925a64b4896f239e4e6479d4a5f91921fa40974a4d8056258a525c419278929160be93e8922340c480d831305fa3e1409c90428c9f065c0e993e4805700ac4ca45c1844a4d2a015c5c11302193c015490d8c164b32439c6251219193e2de87ab1262265c4ed92b9126a251c03b87e30a7225f2015c5c113022624690891f12620f2c24780190056206430a8911032226144cb8bd5126a087431a93730a6a193c4bd817d1f9a3f442678872922318543108910921b276c4864a1d843e4aa24f6c9ed089e34b24f6ce9d1489272e3d6898c91f7084c0d092bc8b8326542e08975149628644988567092217344e588fb123e279450e48fb82ca1eb449a89970e9e23ea4e5c0770f5a265c4f6891f0336272a525c9850b8217242478617267117062e08a4792ea28664ca89eb8f6226222e0c975148e0f2c4bd899513d624c42e0891f1032261450c897c948f289c4ba4a458342197a51bc3af255d289e4ca8a1d8f5a265a50cc611092e15da3dac7b506fe2f8a2efc4570bbd27b61e589eb8c4a18543b592d90a3d20de22b840d0356526229ec4b10a7a20da3dec0e9176a1ef24ecd3a7278927560cb8e1293a74c7403b49cb926225e403b41718a7205c24bcc3af0e8525063b88940928b01f471749418c4e07749ee491198ee24363b5851e9033123c40c49018cae008448046c38d862872480c34904d1147610c851c91f7189c0d58d7091eb101490348db8be227aa444c7711111235e660841d18cd23169fa878e9177107c66248a3885231aa449cf9d0ebe3e62444d2c50f1d220e0a880ee910322043ac875b2292) (ReplayFast.packedGroup 6 0xec121881d0fa221ec3eb881b0fe220543fd800b036a0204003800901c6125c0c1400b899612fc1ff8d1f0aba35ec05b837d06de379c6e4800b11c638346ef400b898a13342b8849701c6001c00580b3010252840f581b3072222a2044c125251602240428d65036a00246bd837d06de379c6e494a107160afa072cdc51a920b9c1518b90815f352401d8dc5050a0b9c121881b10a6376c0c28ddb1b8a0a1412085650ad6167c2ca81af015e34ac15a81b51af60df40c88de700aa1d746eb84ed01c3133c5e040af835e35240178db7047617ec2fb85670aca15ac03580af01c2375c025802d019e04f49b58a0b09be04a46ec40e18cd6352401d828505ce090c40e887b0aca118c25084c91bb2055c50580db159102be2088d7b036206dc0d7866b00760a141738243102e20ec40f88b5103a1f5c40a87fb07fe00bc6db8d1f0aba05f40bc87b91aca04f4057804b1bae15cc6f383711b9203846f1868f048a1adc2618497076e0ef43ab80e506b60d7c1a087eb01661da4186885b07b503862d085a303e20e9c1018d8c815f00ec14282e7048620743eb87b91aca00bc6db806b0476159c2b5802d26d602bc25f80e101ca09140948de31bb2137c1618dd70a12377a0c2c75f08e60f22023c56500a212ac25c84bf007f37640958088805f00fc1398565005e20743e880470cee19c433a866b1bae377c6f38ddb06ca13846a48d2b0076017c1ae8085010212fc0da83d71af5021e5668d88808f09cc017881d0fa2021c6eb8043008e35240c2838f1b9208fc0c380691a56017c20780bd007e3624101888e830f011c6a48187041605246c4420b9b1200bc01f8185071e37242b4838b0ad60dac1ee8dcf0796206c430820b1b8a11b4172840a8417116c01f4187805e021c6eb80431aca018c01f80471a9220743e88d2b030e082c08f8d8908b63712105c273172a0c14040418784e615942b58117172a02046bd81af263106160238d49005e021c6eb8043103a1f4440a87fb24ba00fc1398253048206146e78187041634ac02f90cf04ae1a646f183771aca0c1c6e2847706a2045c0a9825886ef34ac6eb840f06ee371423b835086ef0ca4156847906ee4b0223ccd2b1bae167c2ca8dd909d2132c09589c4881f045c09d8259810a132c6ec420b84163714207825904ae1904004806306be35946e4823f00d1103e1838d6513960dde1018d88841711dc0a593e0830f376c349932b219e018c6958d6500d204d45fa41859b120ffc0238d49005e206c429881524ba00fc139846f078206bc5cf8d7b1b3606d4695814900d23594031932b04ae376c1838dc508f64f82023cd89041608c4139803f005e207440a925d0ff6206c3f880871bae010c0c283ff0482061c2b58389008e15945da4187848209cc01f802f102a49743fd881d010e375c021820b0462206c3f8818505e2061c6e483771af60794237840e830f0ffc12985fb0bf215942b585a10b460d5c1d483fb030e35ec0238191038a36220c3c3ff0ad605dc39041859b9e362403a848b10f6347c2b4855d0ad611e42088d7b094e0f741b8836b1bce0e2c9188573086a036c2828187030a06c40db800904ba4cac34e869b0b26221c26c8936894f094c2d085a3075237241c794d702d223343e083cb00c64a1c6b244358aca48c42b985051416055c6ec44118aca15ac0238bb4841700bc0438dd7008620743e887d7103649cc01f827304a634ac02f835d172a02146bd8d8904160df41b78de71b921c7c93c420b9a56132c6ec835d008609042b28dcf05e239a40ad8acd1416359424b9470816f37642b280e101ce02c405b8509082235940a28a0a810f20743e880871a9210d42b2820b094e34ac26f9354894f00ec01f82730aca15ac02f835d172a02046bd81af03210d7608c835c886b00fc139804b00aa34ac6bd805f036a2e544f6835d824a35946c48acd1b89082e0438d49007609cc6ec820b009601546958d7b00be049c5ca420b9bb2352440f88b5103a1f442b2820b1bb61a4c35c84bf094d082e2b284e1095634ac25f805f1581021e40f88b5103a1f44139856500a2082c6ed84e1095634ac25f803500be021c4b38305835e2e7c6bd420b8aca014434986b90d6e12fc3ae93af1bcd00be01782730aca0c1201fc2730aca082c4118817007e0c1633b86710cea375c6ef8de706ca352474b82f10f06373a01fc20b1046205c017d49d005e00d401f8d2b1af62ef46c4420b9ba60e4c139856504161fec40a8305265609746ed8639293a010c01a8dd709c234aa182c2730aca000402f949d293e34ac33b8ddb09c2375a105cdd3072609cc1058259060a37145eb8d8884170d746e78dd3072616842d18253075609cc2fd85f90bee17ac3208bdb1b920d7c93e800904ae0c1418e8437083a10d46e28d65041611f43d1895d168d082e2fd85a3168248ec1054bdb8b42168c12983ab0ad215ac20a836a97af0d746e7847d1ba60e4c13990cf1a5605541a8435d9ba60e4c2d085a304a60eac13985fb0bf215a42b583ff07f20dac6e483cd06b60d7400494d480d301142b3856b017a01a25dec5650ad62ed60e28190974f527c40f88b5180d2e7e2b2856b2631165e2ca8596972b09d401a81b51bfa5272386c699219620ac3864b8f990a1f2a5aec2d31ead2d0e5a18b5d1e1e0b847944b5d85ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15cc3df84351b11011e019800b008235246c484111af600fc6eb803d1bb619a40038d9f0aca0dec1b68de71b9637242b9875d0f7e48c406e8c1a80832bd40038d9f0066002c1bd8de71bb600fc6eb86690aca0de41b68dcb1af637243ae857300821c7c50594ab029a13246ec403f8aca001c9268d9e8067372c0198ddb1a56001c6cf800b06f235ec0da85950b46072c2b2837b1bce1d740348a96806734ac0038d9f00160de46bd81b50b2a168c0e580471b8a0a442b280331a9200fc14e8a3906f6379c034c573249a375a01fcdb700be00c40238dc5024a0a440da80810f96011c6e282910016001c6cf836d190a3722019c0071b3e34ac0238dc50522002c2d085a30b2a32041bc829d06da35ec0e58db70752372401981b5190a017c1c787cb109e290c040833b0781002e0038d9f011217e42f5878f015e001c6cf8b3d0016373c0238dc50b42168c6e5846d007e0dd46e4806928c20a6c6ed8db707520e3c3af8c7e80d335ec0038d9f007e0dd46e481690bf217ec1fd800b015e373c0238dc51b9611b4601856506ca375c0208b3d04de168c2ca8d2b039606d45328405030229e43f6875f190a376c14e8db6807f373c0238dc51b9611b4057856506ca375c0038d9f167a002c6bd85a30b2a379c04385730ce629d401f81ca8017001c6cf85f90bd647ec005403f84de02bc0238dc5000e367c11c806928c20a6c6b28ddb1b6e1d7401f8c2f0e61021e6e580af0bf215942f580871bae0d943c840879bce001c6cf80af036a34ac6c48149035e51849ae8ddb097e04c2005cd7b1b9202c4005826f1b96118405780471b8a001c6cf8239036a34ac034829b055235946db8ddb071e00fc41388530ebe0f0a005c0b104de002c6bd8dc902d2372c23080871b6e0e3c1e0884f10a249743fd87ef06be522c320800104b9021e058826f001637246bd8dcb008e37140038d9f05360a746958ddb0066522c3e188550309002e05880071b3e35ec6e785f90bf60fec6e48dcb015e168c2ca80e9080a02cc1c78db705360a7469581cb1bb6021c0da800b14cd02ce0038d9f04de372c2308dcf008e371446687fb109e0f0c8f1875f036a376ca308d2a8163001c6cf80af0bf217ac59e878e815f011c6e28dcf1a920bac07440898bf20dfc2f5878c810f15942cf8595249a13b2023c0471a56001c6cf85a30b2a02241bf8d7b015e0dec6df8dcf1a9207946e581cb036a021c50b40af808e34ac0038d9f01120dfc6bd803304de0a641538db71b96376c02f8693015e375c26789670f96497412e838f06ea3722057c05f000e367c1bf8d7b0066159492884bf06ea259c5c78dc88113011c0038d9f0aca379c04480af04de0a641538db71b96376c333875d249a376c3498d2b00be001c6cf8dd7099e1aec467925d04ba0e3c1b98dc8815f001c6cf80531bce34ac2cf8595245609446eb8dcb0cfe376c276875d052e0382044cdcb008e34ac6bd8033000e367c2b285a30b2a06d40e5808904de0a641538db71bb6017c34986670eba4f5c6eb9251097e1c9a044c0471a5606d40038d9f0aca48ac6eb85731472021e13f82971b6e0da46ed4047800e367c2fc85eb008e0dfc4d1837916a5011e6bd8dcb000e367c15285651346518491586490d12376c6eb8de70ae61d745e4828125f236da01fc69328dd00ee1849336805f19f4274400b8aca011a004c7ab15d9001e6e580091b8a001c6e782e501d100260178db7047615a42b380091bc61aa44b18d2b00161b7433086790d021a0c6ed8de71bae1d74458400b800e17e42f5878e801300240058701005e36dc2fc85a10f4200ec97c86a51bb60a343af8bd280771c042fc85a10f4234ac1458bd0801700bc6db826f053e0a846958ddb006a19ac3478ba68013002400580071b9e00bc6db846f007600fc35282a125f234ac1458b990e0e2eda01fcddb0ebe334c621403b8e0217dc2cf80870a65002e3cc8dd308f63622004c7991ba5001e6c48007171a001c0178db70b4616546a4803b001234ac145800b1bb6527c40d881d10a61f4401f8d7b039606d44f68d651b1211f45668dd301120dc46f3875d07920f1c2118a568113374c2fc85a10b4637241d3838d1272298c527842b14b900fe6ed8d2b06fa0dbc6f3875d007e35946c48dc90bf617e42d085a308fa2b346e983a707fa0e3463a8c31083a31fa01fc5650ad64a2c4f684cf035e375c02a819080170024695828b1a9200ec003802f1b6e159435282a113a2359402d80b1001627b40d781b51af600a4134400b84621f2c3e688170492077c31e8de70f660dc41be8dc902d235ea004c007005e36dc6c4847d02aa0a7c1aa40079b12001c004814901dd00260038dc5050a09042b28d2b007e00246ed82b50016011e25f84cf2766375a005c035050a090c40e87d1005e36dc122800b1bc63adc6b2403f806a15941748ddf06ca220c6eb8dd90cee132c124881d0fa2002c43c8d64801334ac01a8285005e36dc11d85670ad6090c40e87d10012002c6b2806d017a00b40268d7b110606d401f400b80b6047c04240099a56159425f800b1af601342558008801734ac01a8285048620743e881b5008e00266eb84cb11063762003cdc5050a00bc6db85651a9200ec1738243102a20743fd87d1015e03946958125011212fc00391d51bad001e0178db70d4a) (ReplayFast.packedGroup 6 0x73c68a485b8c2a12346804511996e2a54466888f0c2a33bc3088887141614444718d168a2314ec06d84f50c22216c3fe888b1a7e14441ff889e90b7483c42d488799de223c47c8d1716ea221c60b48f9844a5024677801d07ae10646718701239e226c409946516e923d63838c5c8cbb197438a48e38ece27545ba48cd83a607545a5481da9722072447c88f297222d640e8d0e9163037c07448ad9b4a155a454c5ed0bfa1e32447cb09196e343c54a8cef103a276c00e8b750832065c9e2888790161ffc074887b83aa4e52192c2b7064921e607c84b10a7e4efa0e7c077109e073ca024871876a4bba225c44b090121860f392e302650846293821090b72dd49de8c5c90ab20bc9de4851879603a40658479856e11e2427c077271a2dd240fc1d511e9207668b87ab1a29206e1d780b8902f084c71b4337865a0cda40ac5330055202622194848ff3065c21493c488ff086423f47f1a86e53623f7c0d903cd1fb649991b28a530774313852886e302741b847eb842e3a6495947d78fae1fac86182f71df51fae17982f51ea91f5e7b790d105e246621f5c0cd07d51f36196866c8f973b1c7f782e31fbd1f0e88a83131f551f063e08f9f062643723e0c2fd06023e3a3d7c7c10f621ebc63647c198ce1eb463243fb8be20fea3dfc7bf0f820b941738f5a8f8324948ad47bfa19242b41758f008013002426347b9848a03a23dbc011003603c23d9c05f0d26506a3c8c14909111d5e895830f1f351d067628e25036a3c9a399c77107f5020e01b80828e63441479782df22a91c9e8a88f2d05be440a390c75918f91c6616a82eb224d1bee73c912b0dab00ec86b46bb9c563d6401d8f088d7310145d7469b8922124c295802a8d2b0544244467581d234d433a869505a60bb484e4695a1520b8484746759a6a50041798d748c7b131407445f78bee18f479382ed1e9518f617b82eb229517de8a38f4105de46022d1d4730f1d167e3b894688b274bf412845859e9e3cac1728ef68827104c9c1457b832e15f444e8481241e292a2b8c60d1649159e47394690f1d010e021867717bd146e28d90b3222a0b448a3451b8a3643fc17290928a370b6416990a089c3185c3b687330f19135e0e981970e8213da23ec47d1b722cdc21b8b7e898f135c26384e118b6344c65a8ced16e633fc383864f0c3a1d9c0ea861101fa13d428d44e18abe15f4307889d241e501c5b58b63169a2dfc26fc61b09ea07543b388ac898f2b9c26f8b06801351fc27080090f56131c2b8856719e631846828a4916f115c65178a8914b22a4407e817110122b2a2b3c57d113a1afc90788bf28ca2dc40b88b6889c351fc27085671a0632c46868a8f16062dbc60b817d03aa23fa270ca8719e22bec2708b668acf05c429c88bf0d7e15742b8856715ae288c47c8ab08ae3317c54b88f916ed159e0ea86bf0afa13643b38aa28abb32e4575857d14d9131e5828ad915fa2acc29c88f91449002648184c7001205f43d58d37196614e465644e18afa2e1ca0344df95fe2ab458881d7182e1d9c4058af709b3186c70544d794a62a4c5458a8314d2287c5158a9d0abe183c30d80fd09ea07543b38e111595135665d84d51eb60b5489644d585d60b4c79144cd899a37b46a782df1b8d13362668dd105d6352a266c2d505a63552262cb43098a133416a8b5c899b131489482eb1e3d131617682ef05ae3c52255c30721ad129e52087ab147d12862b294f0893b24b448d447d9b722d3223bc00508f211dc8214479800a40c223bc2d1200911be694846f0e3240141738ee488df3fd49b68ed486ab2cd41aa40cb858e3494065820888db185c2c2446388720d621aac35508c60bd461644639dde0b74787445ba2962e2417a92d3058d10d645f926a882348548e68170881f1edc8d3440b8f562b9a1f0c4970a86348a1eec67f0d8d0f5e1f092aa879301d4a2c43c7a0a6392c14b9066877348dc5e343ab8e9e06ac1d581f583ea3adc107418d831a071a1d3c1dd07f10e4632a91f8871b27242a38bc283472f3c00e9478812b087c04a81c68123068c04843778bfa1e7429943718ba24c821b2c445043e135a1aec17d0ff24ab21adca5f1e750cde19b8b9c86ab2cd4854910705b63cc2186d2bf08e90c16438896c84bb2cfc5a2841b16a1078616586ed059207843014259a9720b22122c6d50d2909065988a27048210bc21d8b4884834f9c5a041df83be28c41204243869a0e940ef84d484830ee41d68a6084632f8c8f88f348417474c6a142078cde00f424e410f818e043a0efc1df146a28c451f41df83be2e8c1db8bba83bf0ebc5188ba8836f1924a1141b399ca125c68741b18cfe0a9c363400f801e31020c3c2d7023e0c0405d8207068506169e98076830734442bd85b50b762a6a0c0ce9f1cf20f4c748402f805e1b2a057c0af1cd905e634280e082d3018c3498307227102be05790f282634cbc11340e586260c6c87b40e3a1be0c848ac40e1a7c603a205bcd3501d102ce0d5821081633a241419154815f0a3c8444089803625da043c38f00ed01a636886fa809736a41428df4808f006c38b4041855e0e945c8403f8aca167c2ca81c9226a012c277403385364be2005c5f91e79001e0038d9f006651840038d9f001600cc1bd8de7008e00fc6eb80411a9200f46ed86691b960de41b68d7b1b92)) (q (ReplayFast.packedGroup 6 0x106c618410588c200be3f6822f02861b9a014c02f08c200a411781050322115c1d5419188c208bc2b6818303be330c0c89038805f1184014822f005e0a7410287ed08c208bc2b6818301d2330c2038191207640e4806837906da3f1481b817d071e2982102c74f08ae23f20c8d1bd02fa4c34400929527d201da017c461005208bc0c88849005e239c230822f104100be2308029045e0644424802f08de03a20eccfcb20c615cc8364191805248cc0828461045e2594017410588c202ce11787ec805f11dc0744029805200bc33f92770ade1b1a017c0290d9600bc08492570bfe041422b80b2820b00a401781090dce0642017c029020a040c0178863032100be93388490b3616ac3a6813d028a00ba082c029020a177c083819188c2077c07483372142116c3b588df05fd041e32e9266820b00a4081c69f287249da014c4bd132200a40848103020a1a8c262837711bd040e4c88029097a042470381031c1a1d3435187a706ee1e82081c991005212f40848e07048a03a490c83ef08ee0d542d585ed02a214aa014c02b097a18940c886790052041c0818205049a00b42b581d901d2101c3b592190f4a4ac410186e10efe223a102c4bd020619e431284610386218c15f80e9080e09843c3876b24321e942d092b1040a4962130d3e300c204dc4354029832219e401584bd0c4a00a414e824d28c21b9c07488e7080e09841bc836d0f0e4cfc3b5921907de168495892230dc2197a130c6e711ce1f32014c02b032219e425e80290dc64ac493382c8805312f42ef86790ada1b9c074840704c248643c1878725620fbc04f802884c31184030832d034f3e8493491008323069c1308190893b11547494261a86e34920c8c1a7097a11842b685df048a093c14e824d28c21b9c0749469058e34a446f802302c21b140c884dd093a0dec030832d149a037c5438cf704c2321a24ec40708c217dc030847301c7038c7d04245897a1b9c2ef846128d203a41638d2911be006c136849d00c1069e01584bd0c4a15b4326824f053a0934a30889b020e040c9a4802d0ad6069c3ba8773250a1b042e941a78ada069c10180e9000a09144888c68834f1ea40d3859b0b561d340a28d592401226e07484070f9a0dec3b592190f124ac42f686ee8f9b11843e647d39cb20ab2326c4bd10c61f4a262c7a70f4a16bca4c44bd932248cc34f84c5021204142b6889b0dce487438b92570026008c8db86c50322193425e845729e912f60138013003604244a78905097a06ac0ab826d05590416127824d28c21b142a6810501e2058244dc76b081a1f4e074847706aa052444b46e7a6d2197622a85af26c1131634f865d0d3e1f4c015869f08c2131438a91ed0c961b9c362809f11360de41b6829d049a4cfc32f80e926a6018419683fd02fa2a7a1fecf771fb60c4c7ec438788aa07741fe4029855a191447b8029070d226e34f91ed0e2a1dd432586c501d20d54206809f112f1edc32244c58d3e11848f68675053a03a420384c5111e04dc3e6c7cd00c1197e98b91d70cbd0ae629d82b8911f414c239903a8a7b03f429e81f89117036c5b2486f859202da42dc3351671207620d881c90430cf4074481d884630ea409c44300ed1d0e0e9860f03d64cb4563458f81b62a121cfc4971ea109860be85bb0c1e066c1d793e926021d0c94b87f7252a1c943ff86bf11821dac04c8ca902e20f842828caf194a079c92b83ff0bda1e32129c4f501fa4efc2c79364846704bc04bc23319aa345440982532722025a129cc5d16ea33540e985cf29a2185429a949314163ec406d8cee812f1eb468b40738426355c2cc93a5013606940ed80970312069c130802d073e041c03941bb88aa06ea119c64f1026345412987ad1a2e14a468a876b081a01dc39f8a9503360ef46e08cb703aa100c20d8c5d0466282c19a847510d21ffc40e423398ba1dac2068077196e106c30a9477043616b467188d307ae3404258859d0e0233bc30d81db239e1c5c44b889b109a21fc437839b0466361a2ead2ff03cd094e3278a951a2a0ef44098615025e2dd40e981970f5a345c42d80770e7e1754212880d241e4a54426886710420e6c03a82530262338c1f7807f178e0acc1948475110f101c074413182624dca42dcd150f5a345c1de8443258e32dc20c8c5d015a213e9078867017203a240ecd3f19dd14a63b886150a51204e3278d150f62343a327c12f19a9179e2cd9130805f00bc363458d84e24302097c12f161107f601180ea825f07f440e812e8a23174404e9116825f04bc6908d0e812b062c04a41fd825e07f469089db116907f60fe8795025e348445a41fd996e33bc68b92b9109e202c3ff887b183104be584812f111e13ec0fe8a948573036c30884f5279e0ae20fec88f025e1854a5c8cef03fa282c5ba8d1718ba065c07b93d90b1a203c68087e7216a46ec67141fd8c2a52e41129409091a07f46718d01239e317444d88130c9e2dd20fecd1711ea34020e7c44103f904be65b888f025e087430a937319c645b42ce8cef039e282c06d8c5d01d203bc06582b71da5073e6778c77043a16b468084f50c360fd40ea86111a2e1d9c47a91cf1b32179a097ccb7152a1444447885b1416073c30a8d01216a2dd45058cef01b6345c6718c170a8a01f440787e7025e03dc62e41cf8c2a4ae468090b519c6) (ReplayFast.packedGroup 6 0x5bc280c403198513fe2148076897b2a7c3238ce6893f036c08385c70c2618bc29a849e8853003c1198887097a05be0b78583020e11849ad8177098a2e1467e8611154610a463644c58e762f8c9ad818f0c2a18c409893c6897b05bc98e8d1c82df160c0b78887020e33e45c08a9f0c22396ca4b416f820e4d6c0b781070b8e1854508821b0c6505be2c18117166631a408386150b8e05dc443810719f22a7c06d816f1a1218bc85a853519ce01f4430449f8e7646e2249c6230ea24ed2215c4f50855124624884931029119630b849e820f003c119858308c2521408384bd08d2003c119846108ca2a7c2df8b81143201846618631032e185c39d841d0ff2100c4c881f7241e05dc433927f247e36ec0748ce70b36206c29e921900ee342407f93c888cb041c25e8a9b16fa32fc056880b0ffe119407444bd801e12ce62c8232820f1184a4289d31a32182c007823308c20e2c259810700c2330c54f81d508060ebc074832d061a037c67c44b38c4e15940ee87770c2e105430186ed29b1122e8c1911506363eaa214c429107d116e21286b0885714dc9ac43db9f560c848c143d984364d2a0cac0df0baa02e2020ccc118ce0adc611400f88b61184020819509660fdc29a8b33001e10ac6348b81142203dc0e983791c31003e0078d1c832b065454f420f8a46201443d41df8c1e083a0cac041075a2e02020c45b001e4b640208d1d03be0e2c661898f1326065454f404188b64b641ec8041153d0f6622d800f25b20f645518a15046a114464a43d988b616b41ec845b001e4b6468e8cc31a1233e454f84f513990f6622d82bb83ba086c2d686210c2a1dc495586350b2a16742cb8c1503b6370c066813b028e49643dc4195939a10843b381d508064c343fe885707b61b6c2f483d90e3e2004450890b0c1e16ec2bb86730c3a1cac15d88ed0e8a1fec3cd94a10d2e0654a674041875a01045c0845100ed11de2f8929c88df125c673438187020e0a215c42b085a2cea234c1d303aa2d42232c87b19ed01063c28040875705f41d5445b801e1184a4243ad82fa0eb20b5c0db02d5109e0778f2687930bd476d439983aa207c4028500872f151c1e4420b991e2f3412a8c6682d7082c0f340418c3a16ec2af85e5033607d41d78747084e01043fa87f7252a229c24586731096242c35f946b073205ac1cb440f8856108461c43f9882a03bc79441fd803609b2026d319009a07f20b5c69d02d505965508b8302ca331211ac17d03ea486c11a43ad906211941d5c1d30c1e07ac40092950b7620fc23492ea87034ba41c043618b621c74755416b8e3e16ec30e860f0abe0aec395876511da1e6c3fd86d706c205ac4574235910e1fbc074420f91e6350a102c7470c3a46bc0ce811283eb16ec522402983360ebc8f5400f80521184007884103ea1fac2d38221163214d41028cc303aa083c11a8fb106f3036c67c42358052003c0d281f508c2169c11085cf0fd62c645998205108214d4661820f03aa221c30a8c511a7e0b143fe880318ae483c3f390b51c625164625858b00ea4ee4949420f8052003c0fa87eb170108162d38221142107d60078029108207d408b876b081a2e046618403046a074c67b8c6510aa34fa0faca110052003c0fa8b810c1e210466181d5034a11842b680611a3233e41028d09041e1ffc45f93f719ce174404e896f0316445a107c1d5264a03a2102c4f50a7235da0fac1a50e9e357c22b82050426083c0fa8109005601ca1b7c82f12d9003e00780290b9e534429a85a70442085c1b7437781b203bc1a88f2886df28445c08cf903a6036c7d88c68866f08842e781a1041205049cb4261a0260c4c813425d8b6e4a4a122c2172629090e2cd85af29d5003e03b80e9001e2e040e991b510161ffc9928cf8846b28446618cf903aa100c0ddc54701b62c8a0c8c8b90de9003e01481a101d23464381800f166606440ea840714220364591854719f1064608385b5080e00a4230860f18ea27dca258cab0a8e18ac11a8b23117e0eb42f187ff111a2eb40f391ad02ee125c9ce8ca6801f03a42038029198603a4230800f065a03a415b87030342084c06588512042409c3c1834d206a09bc04d93a51c860de41b78ff3081e408a0b8c4b10a6e34f2083c19118ea108c61e402f93de106c4fb4029953e16ec017802908c2183c08381bb0c2a4b1c098841902e20d645a88b610aee125c5b34171805215b41ff840324122d443928171170e15720ddc443005d05c60b287f91879041e98e802e8117086c106402f953e00a40b8802f25be09741218359020d00be0b8802901162d14618802f0ff20ffc40586bf24121c942be408b875e022c980417182e206ea121c3ff080631d41d784ff260106ee03b8785198505c6294802882074da4081849c820f2d144bc8b50820b22fc0b8402f88520d62014c029153e00bc20c8831170100be963802900ee2a7c0cc8b8080534c740ef8461005e00a2020c60f255a2e2c04c4029888611543bb87a508c200a402081050ab206ea082c4610052010437393690212040e3a691ec808311540ee877703521fb41fc8387045e0db402082af048604dc373402988c200a4081886303be21240838143045d040e0148461020a077c22b81ab048a1b2c1a98103021250b492b4245854208120efccc300ee1e1454f4191883a))) (q (q (ReplayFast.packedGroup 6 0x5d4660840f008207540fa83bb07622f346478073229e283c2dc860f01b20e6440f87690ffa20040bf880283eb00a40ba81df881e330463380b910d21ffc43d8cfa82eb00a44c6898b034207740ef81750c0211440148a0f01b2101c0078c8f07621054a6341df8052101c0ef821329f6205c758820b082a404a0efc02918ce0cb42038461141e0d2c06c83f8833300a4a40800e82f738143dd91ce82cb1ffc69f8cf482c743e43c54133a02209d47fc402f8052003c3d88a988053003c3d6826b005208cc1d6813304d6003c0148615005e524c11981d3265e03a45358aa1123a247c53f841f0ed60fbc0b1807701fe385452a934513d61c0415b832701fa2a342a793c90c6a1ce43c4910b150a1a0c0a780df092e2c9a0b1c00f005218540179493026629ac443934502c504ce00787ad0c2a00bca4980e9110e04cc9978c2b0e4a0594099826b001e00a430a802f292608cc30785b90abe074c30f873f076246d40ce880b101a1ffc35f88b710fe48542ba8761098629ea0b2c07708862a82099c26b00520eac119402f801e1eb401741078b563562017c02f0052074c0f9861504d618840078461020e282c099876b098a0fdc28f88310a6a05943a78e152582244c4d389e30b9e28141298a0923921c3c388852507de43e44f28b2d0eb237ea0b2c02903a627d403b8403236a202c3ff8a05242a03a2099ca13020f041c099802903e611841fb85350ed638540e980e913d603bc1a8833b01b2175c19e8fb11a9a089c3168c550a4a2792099c02f0bc6041c017802903a607cc135800f08c208cc0b28cc50c1e173c20f80e90676036440f82fb10061d6c1fb87e70e8614d49ea8132820f00a40748887067601dc069c00f0762116a017c00f005e041c0698066820f00a40e9826b020e110c119860f18d6364c1b780e8820f003c0178067876201da017c02f00ce034e2218a1280cf00bc0148077236a109442789e2805f00bc2e794d10a6a019c221802903a631ac67d80db1f61019e01785cf29a214d401481d30c3e09ac0078c2b0e4a08cc03b855f0b72183c39f91b5084a041c0ce880b101a203c11b87ff0d7e22dc426887f0fce15e42ba87610736019c0bd86690986034c0f684711c3204cc07c82830d2100be017826b046600a44d38a130332204a017c461005207cc113826b04661dc40e98615075a04c461587390e6a4aac2cd891d123e2a841eb93c9151a21e453f4029805e18540fa9493046a0754201861503ea4cbc014826b04662d7c516817d03be2d9211ac029046a09ac119800f169e28b42218c2b077a097c03b4235970600a630a81f528ee16b401482350ed6103410d83d70e0218d429a826b0466183c30a800f00ee1e1453f8a8d150a12c424b8e0526c630a211ac61528ee09ac1198cfb154233a424b84fe805307d410d82350ed61034252861528ee09ac1198a6b00ee32940148ca8846b331415d81f58c2a0ddc17c81f508520be41bb81f525b21dac30a826b001e08d420181d50466183c18292c71c2a106442d870116722d9406d92cf1a7e0c345b688010eb642d4450857116bd0c16135837705f208d420181d50466183c0fa92d9001e2cc442d80770762222c186423585f20ddc0fa92d9169d07d611a81f5263a270a0fac1f5046a09ac119833f134d07d611a826b04661dac007899f137e05f41de840d13ce4c040fa87250fee48243ff83ff1366079a17dc33b060908d611a840304d608cc00782fb258e4c7420c885b0baa28b217dc26b04660bec19fc78500ed0bee0ea840304d608cc307800f23ea01dc40e83b10b1e0c3211ac235263a2d3a11ac26b046608d453542f98be215fa0bfc75b10ae228441a8ac707aa15d417c82fb02fe05ec1af866f067d15fe509837704d608cc2f28cfb01b615fc2f1c403198915fe307800f198a31ac55081d5083a0ef41864235846a01da1bbc5e30c2a11842bf8429082a03a444383768be34b645c1457f8bfe15fc30485290be201dc11a89c28c1315fc2f88077046a284a2ffc44308a22e0a2f8ca2d0a522a822f2ca13066a31aa2f1c0e9065a0cec4f14337a92618dc2f883368bbf058c03b45d5877a232a2bfc26b0465131620c92c71aa110ae0fc80fd0856203a214d2b3138509ae2c1802f001e17542e283bd26b605dc2308429098a2e0c451826a8853171c214857f0bc6284a2bfc5d526b605dc007842919f6184462c8cc5245e200c44881d5077a100c98986130b8e1cec2bf849500fa3f9c2ef90b51a15175600784610bca13142ea45e5801e10a42ea45e384364aaa2efc02f19d117563d68aa08ba71cec11843cf808a0f3a2dfc2ef0f89168630494f28b171a64a5d4577828e505a27fc60f09fd15be29d93ce870f1ddc1c342078a12081a04cc60f013115ae01b89d88abb014425c453d8f62003a291c0c710ed140618394b2881f103c46b44ff8b7615da25ed0e71f4e0c848b9449f8a320c84386442b913210aa017c7ad001f003c0178232820f067494c91b4805f160c01784ff18b2041c93285350c261cec9ad8be302ee125467c87230fee12f485a8d090a02127a25eca9f075e12f2214d34b02df184c2e385650c421dac318920d0dfe47a492c82010f4900be2c184ff18b2041c9a5842902de086c4fb802f1352281c20183af0c222ccc23a88690ffe396c917416f98b2) (ReplayFast.packedGroup 6 0x1eac50943419cf23aa473682fd068220f441c88252496526a1eac03b0612493a1e4c3c91d4a0a448bf43c9852a0a4c74a43bd8002013c8f780eb017a0eee1818ad4861f3a547d59181030e4452181c75706060c047dc4191a24e3a948cc81871f69000e893830323350006000830f12d206444b4800300010e6e8aa828d228d000618790a300023a241459146868709e4859430f800202dc4b480c1061e0e6c86283432112092c8618749217e0f541dd90c086870c3c1cd80010686430c14990b28737000405b896901820a24138839b21e643d43a490ef07aa43c41ddc50315f10e6e0008285051245fc1a1c00104de480a143c2871cbe0a54861428785120a1c752430f80020c3c72f829121650c3e0008287050a3a52123c33315a900de3cb828704e239b2000c03700023a244b48045016e47bc0c8c1492075016e10191f6800300dc05b896900020ef41dd81491ff60ba48344001806e25a405b80011cbe0644a0a4001800225a402d819182920406244888f15e1016e4b48003808a0e6a000c3c9006e3a8c7538ea900b638d418781230a320d0c41e883924421f6c4af80010006040202dc03712d2016c09b8e4a80b700dc1e48ea31d4e3aa402d8e6d12d202dc0c88ea5048e510475042bf93c6151c63142478992091a0c8c0c123ee0afc225808080b719c4368830900b6257c0008191213d0fe6291808087ab01140a680ea879300dc4b483c902a2053472543c9806e02dc4b483bd81d247bc02283bb9cbe0ba475343b186120c3c7c8432d8f420af6355826c80b71b4415e4037806e01d415a8aba806f25a402d80b7018200dc8a9915701e22be4028850322a100de4b480b701820cb40788051006d0cb607480ef15aa04dc196848915e10eb6095811f1f650eae09b9012866b04dc24442498da20cfa0c8c1911045016e2ae83ab076200de05b80c1049242fc8638f8b216600dc02d424981d209241d6408193722b5419a8af080b7016c08f830f08e60d1441e87cf010206d41f18fd68763220c81d4249806a03a408f82e92302467c8c88473061e19dc1a2883d244209221d6cfa105d23eda1d5c13b01dd0e6e8f780b68733239c3b881e086fb18fc12d4377a46e49321b7c4dd24a90c962728324848f140c1234327864e0d862a3854886bf00dc72e856a8697255c502433f807620ac2c543318d0a268a01ec03d05de1424103922d01cd0c9e6cb8a04864b05642ad430d8d064de2182c0dd15f10bee224846685f326e4579807d1441011e023933a859b18546da42bb8dd651f2108c1ab10c6115c108426b84be26dc07e89b084bf03dc07c8ad284a71b8c90e824f97b20b320f5c4f503d508de127823711763372127cb5b170610845a74237885a10e464f42359d823b7c2b98ee8845f0dec4a9422b801e336a0fccb5516ad00be03e85c310da4a5401741eb8c3e22ac405889527850016002906883bf3d0485982db222906be83483c91ff506967a090b305ea46020cccd9d06c106566658497199d05fe00780d901be27e20b2d0c71eb20b6c89540d3a4b21bfa05cc509231d01066688707188100be9af8864805305f40b5400f8a7a00bc020819703a6003c1de802901a605943b5874f01d21e8c20c93c51016483c3ff8867264a02e462641658082074c017800f00521eb40748165198202b440587ff264a33ea0b2c02f0082065c0b240d381a600a401781af08c201040f9822b001e0ef4598845920a9034e0178041075a12ca020c53d01a601020b2c00f01d2101c3d6802f077a31641198cfb02fa4ab406f944681a700bc00783bd00521ec43d680e901a6114498e81de81a7003c3d8802901a6318c074800f0f6200bc1de802902ca02e44348cbd0ffe21ec67a416582fe107463840d3805e00a420a8c59046605f43f887af01d2101c00787ad0f6200bc1de8029191e108c0ca8cfa813741ac18a902680cf08bc809402f8a7a00ba02ece8922a6132c8a8402f910e00ba020c02916f500be033802901a601040cc8e0900521184030823502ca00bc2c18233046e074c014875303d605dc88980ff034a1d3c04d805d274a357c3b58a191c2a1e8c65e8ce527921c4439c824f19ea4d3460f89eb092e480415880df056e053c33e8f1883d7183c00785b9158e07ac3ff88690eb611d202ec0290ea607e4014805c83f3074c0148d07197a307c0fc80fd064908de014823682cb074c01781a50052003c2c182330c1e30cc3a9816507762f2a0b2c0290662003c230847510d21ffc0f5817712de1b2c42c8164846f11844044235805228320b2c34d2291034e020807703a600a48da80d310161ffc074832d264a3132033c06702ca100c0148cbc82cb010403380290ea6074c0148235159605944054041805201045bd423581ee318a033c887008200a42308117045a00bc20a905300ce0694619948480cf019c0074041801e1eb4020420d9d1204647d040418a7a0102105c6d900be1a6418a81f584b620ac385417f8836108c61c40738d663392020c0e9005e01040398213041a0684a5e821301960014203800f02fe4e948ed806720a641741be878707de1e4a0bfc00f0052084c2308331174a48a2039c04101d24c740148a0d001e00a4039846106a20364033842682eb2fa47aa4073865a0cec4f0404181d200a4633832d131a262c203802f001e)) (q (ReplayFast.packedGroup 6 0x45fc13990c28d6342cc13a90e88d5f3a8c715811d1c691a768cf90f5063e462234bc3cf21e1029e3af80a68d230c5c345c47b0fbd19c68cc912705c63d52326c4d11d41140e28191910a06193218bc3170ce119f626484cb1d4919de3e190e88ce70c74304466b8cca19ac862426184c23e0a13bcffb202609dc8334005829e001218bc3171f220c447cd4317863a0c5c86b42dd9cbe3a9c16e8e788ce33ebc876831322410a0614085a0881f103c8ca466f8cde430c72f8297216519be337828b051a3a92337d17f051e3a52334d19b224e0c6c7da4281850209dc859453d8a7a3c222d4c26704ca1924008825087773d6478483151e290a0e2d48283077643d232fc0e50cbb1664566809a8b1f140c8ca858f1ead19362828f568c8f46447a882e322450a0e2d48429050646642848f548b87466c18f9186815f170c057463fa3360c847da46338c1218c623d81ae8c3b3edc75e82f51f15182685e918905ea3d3a300c15b035d17fe1328267003634ba2c5c53d0b160bd48cf83211f6d17de3d0945b28d117c674994690f49179656681ae8bc7160487a45c38b8609dc1418e5e8baf3edc7c582dd1f35175673c8ea9063638d22e1d0c31d4a09d487945a9a31e3a8414190ee8137026c80945998b52166487b8311225516a6890918b062a43b2037c59b00dd16868799089051a43a22ccc31f0632435a2c7c5052321162e86383211f15160678482f5211114f67ac83211d79140e7b485070a063d42072c0e521ee435c18d8f9081cb14f407283151f7114f689583211f35103e89282dd21810f3e8cb83211f650006000840f0a7a18543c7876d0ed61e2c8ab84f50b1e1a242c5915515f20f3c9978af324aa454428184cf0a12454c744814d1e510f3e20780010a7a18543c7878b0b1e1a2427a91570ed61db42c59155079e42d41fa43cf95f22bcc92a9151092e133c2848b091d123ca49a585c7079e16022c5c5a9004e24ac2c582911e51163e000853d0c2a1e3c3b884b28b1700644c180ea8aff09d4744420d841a3ca22bad1550ad70a048a3455d82423e82207c53d0842103c4dc8ad50a930cbc074453d961a1e2c27a8001084243644ed801d29724ae46da8aaf083212cc57480770c2e2be43448b09033a075c49889070a721cd49e48b008a330284114419183221d7c18744ff888e08a227ac239047a02da278cabd156e1ec455c44c5a0d2418c281906489872af45908abe895712ac07544b3816e1ba443743eb8d3e119a1ddc5091e11093e06683eb049d00361dd800c8957011415644a58566120443a848885130a24138827d21850a26844828921e511d6878850321dd11c6667818514ed116e2218fba830b06146074005800a03a2213c01b0595108e4f584f087f30fe47cd82fd1f210fe618084aa877704ac0928f52875b0eb475181231c6900f615786a928e9000601e800108422c4c1dd8b0d0c2a34843c78a210eda1dbc1fc8abb077e451a1fcc9310472451c244875f044a455436082a905f23a221ddc03d22ae2c4c4988af9000208e43d58b150ed61e2c90c8db50d124ac42f686170dde493493891510a123ca2148c5090a0e45441b79152848f2a9c12f89b083eb1a640fa4101839a080c18140699d2651cc3d2403d80020eec034803d048e26e42108abb15f20124080821f044a28845868b130f560efc58a8c0f1b6a1a2c49f424780d2091c55d4069877600f431e810100d204f41fc4069800200f414d83b115a900f601e80690845016e063805a84c7098c22f406988420eec31e80010522045c589840f161a1eac58a862527a636cc90c876b11b601dc90e859b0b5e1284396924d14420edc034440f844a0402042c03101090aee7ac83091e110a4621083bb0c7a26e457c8b13023e0a4458686150f1e104c15d42918f5616f458a8db313b62ba456a85a1155d081e2cc859b0d5e479a073c0c723ed00f6000946100020eec1038117007a2be49158abb00d20a4421440699e8217dc74a91832302303c8bd803101ce19bc3ec88e100d106160c281b5085106167f78ec70a123fb201ec207022e0eec20784bf0842122457c81851e82460401e850726f5108657884211625103e000829d040e045c1dd9255081e109c2448185843e08945868a2116261eac1db818516290ec61d890f7060e3ee2213c3bb040e045c000829d24aa103c2398af0883f4864a42440f9d2a3d042fb9183181e43a4018803b0faa039a103c427000248ac04084890902107c25f84270776081c207803d052226ba216c2491c563a9c75484251d4239b4368866f0b162394034441f8002495404084270cfe0eec2408489081e1b244e486a5083d103e08f94af081d107e20f82910859103e08f86190a2a09242078e2b1d4e3aa47508e6d0a120c245cd44579bca5212103ce2b1d4e3aa42128ea1040e1b44284866f251100f67a09181007a45ea216d0e9181e09ec4e344299c563a9c2848ea0801b38ac094800c884f000414e83bb1372040408f80810902186428a8ad504923aa41848e6c849304947ac8f5704923c2208fc11f1c56046c71a4425a9da38aa08fc11f024a3af2211c3c9157510863d887ad161a0b3458a43bd9cf20b5c75343bb877a00049388101026e0eea14ac29504f643ca207c40f083f39b420ec2791d29103e13d8407852243a2201ca0d1422) (q (ReplayFast.packedGroup 6 0x1a4c33284bd12ca15d42bb805f0b1600c420784d302323eac7d7875f07261adc76e932a89a72554074440f92ca11ec22384450892103c03b86a7141a26e43d989c30a6a134c3f1458b9d7a3d0418e8f4f0bca111404345779d2a38d418e8e9f07d211140438e908aeb0e342ba805f1c5512f6332869301d2162c02f857507b61d7c35b88cf24ba12f49954575871a2fa433144b381d23ed47aa8ea502322552210c57501d1011606091ef244e011415842939c963aa456682928627036c667431184561082053c0af01de1ef4152816d04de029c074831322523d5c1c68311096646221c6cad501b2278a189c6710d2610741ef82ab0cca1adc467925d219e0e4c3459096814f0c7c05380af01de1ef415283170cba0e341898acd0aee19cc1888f15024e4492339d185024e3d3a189c5770e59029e05780ef0f7a0a9405391291eae3edc75381190626278a053c0ef02da02bc1a880e90ce21ef4152826f014e0f7c332805f0d22198a336c05f05ba2b34829464d8f6612fc267925522f509f633286931eb23d045f4827d0d6e1794467838f24ba4caa2f2cf3907d23d3a2f1c38f1d2112f61c784bd0baf0dd43c5458b9d4a38d474a8ea90cca018c3af857f8642198a2bac26f0fae0bd424fc0e90c3a018c33586930ebe198c35b86f50b16233c304896524ba0fa4995838f0d910aae1558f40883b38ac1718e7887bf1d7c5f482ab85c64452053cea51cf238d40538e9482db02bc153816d055603a42f1814f20250aae057816d054e03a407785e282db03a405782a7083a05b4155834907be050c83443df8f7a460418b86f50b16462434f846712ca0fa44f580870d910aae05782a7083a1ef40b68f5705563a9c1ef85591a4a0d446d9849e896711ec834449f9eae0fae201830581b20c121efc2a70f7a187408c835107d60f7c4ef43eb8b1619cc1f5441d82da03bc0a7906882db05b4074440f9db604647c1412182423d4c08c8fb28243049c0908ebc871b19345668e4a862f2b540078c4083ef197c030416d815e05b415382f50f7a07dc34f846712ca27ac03b838f07261b241f4860885eb42cc17a8f4083ef0a9c15581f700be09bc540827d0c121794153858b071a2b5403080d908f63b6a0b6d4a702d90b768c1827d22f105b60b680af04de0a9c15582dd083a1fcc20785d70242127c1a4831713c5127e361814f063d1076057826f054e0aac16e94b5083a0f3c030441d87f23e0c0a7835087f304841c6832106a2053c835438d80c20d244f1431f9372003c4fe42dd9d460b743f98ea90da2127c0b68e3485270c7c74f427b8bca18220fbce5f05ea38aa057c29304f602bc00083f9179607dc5e7947b0f164ae4a5c89db0b7a2e7403b84b3163e1f8c5e1872b0a6a0e3424481490b1d0fe636b800086870fe433640a78cca029a149c0af04f60a4c0fb8bcb0002003c5dc8bcf28f616f43c592b92972276c5ce807709662c7c39587e3178614d42a184eb177d07de13d8bcb015e00040078bb9179e51ec0d185bd27a6276c6da841900ee2e7458f8617033a1f8c0fb8233071a21ac0be821f14790a4e13d8de528f509f63688799063e07d213dc0af04fa437c13d8285a1e60a4c874427b84fa09ec05790df21d20a14a30908884fb02bc1a1857504f309f413c917e868709eca30834284e309c4851427b815e107420340b1816209f413d8ea4880f437c2038e6c883b02bc1a9c35304f610721a9ce8904fe451a1a1c0af04e20d0c851427184e609c48a34325806e15fc851408580be0212057c6db06a60c94057869703460d3c224813f02b21d0c915858f17851d0e07487950f7a18742f182c912ca018c33986cf03ea2a0236dc353064a1b6c386c9a30d121e2a36dcde505010d4e19280af0d2e0d4c36d80e9034611ec38646db864a02bc00e8de50db50d4e34b8325015e0d4c00e46db88f60f1a300c71d21b2036c20143258f160c9434489a3245603a434b871d28f6436406f86da864b03a434b83250c020d3a396cedb024e4192395c73b24990c9634b83252456163c38eccf919ea1eac67d46ed8f3231aa192c0e90d2e1bb430485e30f7a1a9c1928a808e2f2fa468c46ed815e11ec3c586970dda48ac344837f0b1e268c0e3874b15091bb634b8353015d1a9e37683f508ce1564353470d889211743ef46f5863e0c7454085590c390c965d08799063e0c946294631871e41221a9c63101d10a0e0078a20815f02bc34b948508ae1dac3c78617249a1bd41a981590842003c667828317711bd62c7827715f102be1a98457015e13c213bc00f199d02be057815504ed1b1e0a187de8d2f1bd43f980ef0272054c0a7814b27d61bb4325852f18421b1c5ce8bcb178a1a5c29c8bc28e172ee40078aba8deb00141a746ef99b2003c58644f189e21b5e0078bb88ce71b5c4b285590ce51bae35581fd058d1b963548d8b04d2006c22187168db7303c214827f1e111b268b88f3905ea42ba192c2810d820c943a485030d9119ce22486730c391b5e6d98d250b151b366fb82b08c871aa475b8d8b04d211343a780710f4617f43728642857f0afc62746c9a98245f2363d0131c9609d47fd46a78d4e14b2360c6c10d9a43a2360c6c104ea530c85946c19cbe09cc74a410f80da043a18bc3170cfb11ec361464d9cf20c4474f45a18cfa1932140c5a10502) (ReplayFast.packedGroup 6 0xca031c031000a1ef414c834e80bb0e2c23080e90f7a48ac32384cf0cca1924346825100a61f2c15583df036a0f1446a86b4808b192c0b1403b8e9e176a002c00501dd00c601d90f50062437c000800f015e09bc03180450c7a25a478482ef00ce43cc332808f21d2148c3af8f91175620f441d924111721af435b84bf00ba1bda047c03b015e00c402282b300cf43d486f8f0905de25a4000800f04de0aa47368125068e20ec45c811f25a2142402e90f109ba43ba022c063007643d40188001001e02bc1378045011e029c244814927da095c03340a7814e023e0228063006205b40574067a1be435c16b8f91068612b405d40638486018c01d90f50062000400780af290a1dac3c5878f0c2e333c119868721de11d40ca814d0142019a031c04504850176284925521dd0116057803b1cda00c4156804f008a02f41d580ea808b00ec87a803121be02bc1378f91030e49c486b403b811e00c402289690c7a0924000800f015e09bc01d82a90a46027c244848102ae06940b4805d060e3ed47db8fab1f661a4c3af866524b616fa02ed2550b1e313a01dc031015e0acc01880450c7a0924240806300761a7c17d8fba807702bc0188249008a023c08b848900c6051402e8001001e09bc149803b01d1047e37c863b0df901764b4867f04de455c794805d22a6015c283811e83eb24fc3c7411fa4de096c38e4063815e00c4022863d011e058414881170002003c13781f505260ec401d8345107a209408f80630a0209ea0fad1571d123e840fa915885231a7c900854d23d907d602f826f06421b4423581f4823f38d41ea8fb8811f00c4022863d0492023c291811e841b185c209408f811e00c40228249015e09bc10641a584de455c8a391551f4206943af866500c615fc8ac420d890225a400082bb041a05a408d80db1f6a3eac3af8cf8841b451c8aa8f290ebe0de20d2c63d04de455c8a391551f421a4c3af866500c61adc467925d26560e3c8a283e912c9047e0d2808f806201144b48249000202bc1548489011e120208cc11f0419023e4b482bb023218641018515011e00341b794170859023e4b482bb22ae3a2479482910c02023c0938cf919ea2d9422685bd0fc601da08cc11f02310aee5088a0d080628142de844d13b636d403b89c313c6185c3f1924d0a6a140a08cd1571d123ca47d082910232281212bc0bd09490176744805f00b90116022824900621e44077416d855202dc24480c10292504a022c0ef049200c434a80ef049200c40578045091204dc08b8001001e09bc93883430f1603a40b682570e76017c926805c84b7185c6da425781d205b402f8345061e20f441288f104b6095c31c8641071e0aec1ba9279234101768ab915322a201741af42bb9f4e45c40c3910c84930aec121c03112d2000400780af290a1dac3c78617249a090c15483110172333a121c03112d252143b5878f0c2e4934000863d001e13d40578ccf0b1e10a412482b3290a1dac3c78617249a003c667858f0a6a1bbc119878b0e4a237c69b800f12ea1e2c0bb8471048643e4374841e849300040078ccf063e155c06d85151e5209242ac811e857700c4000800f290a1dac3c5878f0c2e1a1c07782bb029a05242628cce857700c405782b301de00c400094850ed61e3c30b82330f161a1c2f680af04de237c8db82bb24e2013c9a98343062d0aee3928001022e034400786ef199e16d415d853502a2153466893c10932126c8348ffb20760ba418542bb81a2356c15d813709890aee2da84bf022e351c668853913324f0475190c100be0ba4a26403b85de00ec8cf925d061250ba149c2bb24860a4a13dc27b233d00ee149842505de00ec8cf42939c5600ec7ac41699eaa3d5c75e8be90cca05a205ccc0f0ebe466405c8f5484fb017c0fa427ba122096a0d2c031056602ba0b6c3bd1d11029e01882af015d01a62ae9152808b02bc1568031815e05b401890f521e601141a480e9014e3c242c082e3054a435c73690e90ebe284406c811920263e4423d80c70ab243b403490f70f322c52053c0af296a01160b6803121e6021c8744031814e02bc02280e90692045c0b6826f062e09ec0d2813f028e050c06385591a4a1dec0d79067052641a402f866504fa00c43d984d1099e0ddc8c641a5815e01141a4816d034a46640439180834b02bc0b68045022e0d24053827b034a0a9418b826f05ba25944048077063a19941c680871e8200c4326438d9d2a12f41c983e91d3d0c767da917f063a0e3c8c383e922dd0b7618b863f010e0f6a0d2c0e904de1f5c24f81a484f70d2418b814b0272054c0a787f3079e392c1fc8f82814f02bc02280e9069205b418b80050d8e03a43388677010f1d7c1884045815e05b40538351008a03a420785591a4a36cc13d808723023d5c1c6869d07d211142104087854a34942ac80e904de12cc04386930cca134c149805f05ba1d7c35b88cf24ba4cac1c9838f0bae45aa269c2a50ab23494137847b07d2111403b84bd0c6219b225ec5e31d29021e8bf85c307d21114043916e89670e347aa86650ae909ee6928559018e03a4540827b0dea182422386cc84f731ac3cc827a881f02bc0b680a706a20114074840f1eae3edc1c68321063a467c8c4896507d211148c08421810e45c2207c0af02da029c1a8804501d209bc21082a50966))))) (q (q (q (ReplayFast.packedGroup 6 0xcfa006c00d1d123ca40939152829b3d647848f15041638aa0a3c18721bd047e03183bb05aa0662072cf2905263c22053c00100121a1411c80a701ca051c34d81f7069209440088013029a510c227811525b60642072c0010012029c198868504721244072806106922cf491581690e364ccc90c820708f616ac7af84ed02be0446a438552814f0024000868504720d44053814d022211ec32e894728850446004834f054e0d4400080a7029a1a1411c8483089e04445958207023d06462958b1b0976479a08fc3310d0a1bfc3b592190dc20ddc2d58b1b09da156a053c00901de000419880e513c6010e05780a6801300240c8811f01c2010c8308488834b0d0c38d4199a1ae0c2489541918086047c0708009015204d41564187a20245641058e888087047c070800904de061c15682af090206440e689cb0e92130415f8042830f002408f80e1030e02a20c8c3430b32018c48b810113960ab20c3c0bd0955047e004811f069207da08fc1f701de047c0749333030b11ec0b6418381ba1c720a6c65d0e35010e87890c1232e3ecc021918c816f50d450640af915a02bc2f685fd07c902be37f86e1115901be4fe8a110f622832004c009015e038405b806f173902de0578009173a018c2a489c8815f002432f8b9c8137430c7aa82db224d00de85e912105b63d3a004c14d01c2002405b80af029a038400480310912120404d810113960d0c26082bf006d05b64a88eda82d3379438d4163a8621e320a6c2811bca047e32f871a8173503c54f40b78292217c7fd40af89e207dc22b803081530d0c030409b84e2437a037c343026e026a031d0df22020c548ac4037a2a6163487840318512437c125915480130c9401b90de800b04dc057400180de0014018800900021204224844d008e0004018806f000a00242408449089a016e3759218800302dc002863d001201bc02d8117006202a4137829d0536122410f8219026e1204224863d009e00043c5876b1b6a1c9434481f50c2e018c097819108d217a454f40a9800a00240378031090211342ed4009823e01bc05b80b924e2016c00280310012122410f829b053a1e2c3448001049a51a40fa80a8823f01bc05b80b924e2016c00280310012122410f829b053a1e2c000820d249a02a638e837f01d2061406f8175153d002601880b9286651ec0188067016e1e2c392806f00b600142448481010e04f410f8219083249b4054873b088a381c00440b9816e1e2c34488db00de016c08b8005006208ec31e804f1b7e09bc14e829b091204dc38d8987021e1aa41fa87132132221427c8d47094207d438e812f00c62d640c8846e816f00140378969016e02e424084491a5102e6002896900de016c01880b9023e30dc244411f8062001405b943300de016c4b480b90f161c9411d86a5236e0a8c2448481026e087c10c84190922381c462861700124a4444b40098306002205cd47b00ce1e44034406f823e521402d8117000a0004007803106221dac3c78617249a333c037829d053602e4137804f24e24d4c0c8806280df047c3c594850ed61e3c2f580310c4a00146df863d0dca107c70a806e823f00144b480b7290a00040078cd900b600c4188878b11b61dac2de87250f1e17b430b868704661fcc0078ccf0ed6349c0688cd9083e38542cd85ab0d5601dc620826d00da01ac2998cd10a724f043f1819516b613a40a8820880b70014000803101de18f44b4811f029a058c14d84890902016c08c82ba82c71b946d993d311d505360028001023e1dac3c78617046603bc4b4924d11b6003c0188cd913fa333c06d858f03763b6c2ab81d5045a084464f84550351048600880492162021a08fc005006203bc31e948512d2100c08f829b0232122402d8480823f001407784030e3651ec19986011e51043e18181a681d74f4c2ed40bb8e3651ec2018333034d02be03682031ba9021e1e49155228e0a5c74440838e3651ec20183330736428a034c28721463a241479154809706640258dea80c73a247d0914722a245543af808280bb0eb40348e88806b116c0f840058062001401a86a90846119a01ac03100ba0a7c150826f000a48d407480af15021f5c347866b006a00c4002923500c6017407482a1069202bc3eb808705e902be018800527d6194c05789eb0f6e09b2057c05d00c60d24a42406380620174150829f04de001491a80e901de2a043eb866b0d1e018c01ad0c523023a9c01a8ba680c700c4002923500ba0d4407482a101de2a043eb868f0cd609bc17a86d10ebe1adc46788b3015e187403187950be2113c3848515241502be07488e91a4a043c22285150c121e6438440638062001407780e9246a018c30e40a782421aba02ec031000a0174047c6a90dca119a033c6a528a501760188005246a2604074834d0bfe4f4c02e861d1502018e31983230dd901760188005118e4982022c6490c96109c1344005806200143de8299008a1aa46c58269069e0d34008805d04a10116074800500621ef414c922b0c8e011403191992252467c2d4834f069a4f4c0198ea7099e1c6c18d82b706323edc84b8147088a13ac6524063806200141b487bc80bb2cbc321844d1585011601880050f7a018c1b48067053208ec07486710b520d3402e890104d20044022825080cf00c400287bd01d21074019c9a30c92) (ReplayFast.packedGroup 6 0xb2c40481fc8277024c1a480e900120a8414c81df0276026a072c0e51295048e0918f50829b460c7a080b52229048e8c980b52245028e7da8301224d024e051811d001200043b592191c2a1aac049811180c209b4087801b0385024e00080090146047490c86ab01d216ac2cd876b1c2a36cc473826d0022006c078806b27c60584342829d06ee1bfc0498110823b002405184230002047407481230a3647a49198681233a02a20a3c0a90dde1ec40a0c19519a9047600480a300021b7435492b926760084038823b0e2a52e402384890062054429690f911510406087871a814752140008009130e007c38d810f0dc6120405182cb0036017e0db826c803f08ec36e86a9165e0e4433040098012007c02f834c806305e48f440098002002402f801f246647a434280310e15007e00f805f06a2007c0808143023a017c09e4101803e017c1a8811d003e017c0808155027b419c829813b8ebe02a2080c101023a000401282b08203017c030811d29a602a43af86768153336c0078b12813f13ac2d08ccb19ce1ec4672401f8002002436e809f003e1f4c000809f1ad2017c054409f829a038400485590202027c02f806300dd040604f805f00120534a0b806f0232130415740e597f6339467a85371a0d02ae1198b0880bf017c07780e480bf000400480ab00be048c1a486dd003a096423d80e50272052c36082611739039602f80ab003a11ec0008009024603a436e825902d9017e000800901ca34c402f80ab13b64ae403b814d00622e744e48bcf17962f0c58f85bd0ac5039605580092572053401e800100121a7c706814d0156017c4ed84890a320ab202fc0e501560024000809f1a62017c01881a30832113c3ce8b1f0912087c09d8aba80bf00046988b3d004a1dac4ed801d29724ae420c80770912087c080813d00be2aec58f813b947a0d641dc4101868605846348c3b14aa2ce403a8bef0381027e04f800902820aba04fc00100121a7c706809f029a0ab2072c00901ca02aca0b813b0002040436e84810892053401881471739053600481418246000209dc0e50002002405581010ab6120424482b3089e1462072c0010012210c00080090156040436e87110a4e04ec0a0803101ca2e74224814785920d0a0a0c0010012040409d8527004a0d0c5ce81cd00bd04ee15781238d0a47a2080c6dd0d3e0bfc70684e50201047600492330001040600f82ac8157000400486dd036e1c4a031c1010156018a08dc0dd282101260248f288203040475e40e583460bfc01840639f4204748a9400980c60004004811b0d0a039208dce6109221b8c11e92b128b6239a072c00100121b8c031800b0c4a4ccc473877707d2518c0f040638002002401280e500c60abc08d411f8dc60e6208dc06301ca00c4a3d41019e52048c7a940e581ca00240008063290a0d246ca828128f5039600080090dc64fac0748e6108061c6c0c1853c81631a1405840d580362f9a058c6e30b2502ae094811b1f65029e24080a3888a0b22042cda91bd60b9c6a940638002002437182ce80bf02c406a90de80934544282915280130004053805f00c6021405180e500121cbc244813d02ae0d0c3b592190b5614c491b8c55189e31740558c4880130004004805f00922172072c0a3010a002402f8049014e00043428239015204f40a0876b2432094434d85ab2562027c91b86e112b2223c6688ccf199602ac66a40a3814e03bc031811f13c603a46278c6901ba05d2042c05f014e52140d28ca30012029c02f8063290a06942b080f5010a12242408203080601d407480a30a6a08a486c858301b208cc7aa835b0e2d028e074840304524364050858301b249447aa8f511ea62fa42648ce6810b0024053805f00c652140d28561009251ec05192a9038a05a486c406380be5184004405f80be029c15980a700c6017c3ca808501aa00240008b3d023e2e72042d0df2202456474480b10415018e02f80a7010a018c06ac0b10351021686f80b100c70acca3d405f814e053408b805f00c6061c06a8461091212040808419010a087c053813706862ce452a8ad50ed60d6491b812e81ab0024053814d00be061c0318117015213c43b588df240207dc09d8145111e02160c880e880c7017c0a68117014e000486f915900c63a2406a8f291bca09bc88d88290fa2021425f8e0d0d42486206ac05f0f2a029c0048001028e2cf202fc14d022e029ca4281a508c20cd4103815f01ca06441a3805f068220f4412819921ee0bf4895405fa90a11840728191068a43641a0883d10722094925871d0332035487b912b0582017c1be415f814e061a0a6c20d0412057c00481f5014e120422793d301de1e54137876b11be48040fb8535023e05341088076823f047c074421193c62ce46348c6302360674a248ad4841b029c0af879503ea051e1378146841303bc0af879503ea09bc053814700de05340928e791d2a0b54239834083ef48642d5859b0ed60ddc274415f83ea09bc0538009080606940fb800d040e521423084030aae14540af812507d60d02103c0a700c61c6a0fbc04f26ed07d60538de5030e51ea0e6c157091106a614a8e6c834f3b1c7a885731eb5066605a86d48323047c1a2883d104a1aec16a86fa830f0d4c203416982d209e41424169a1be15ac7f4415f9eb23c2478a8e2b0db2)) (q (ReplayFast.packedGroup 6 0x1dac310861507ae0f9c20b801b01d1021e04387888127066c39f8656811f023c10d8aae811f2abc20b8af1042e03bc20b831f144203a419d8af901ba002498e841700ee0ebc30340678b8e1cec033408786f60d52041c57d114a201c0be800f07fe079c0bf8c0280e336b456a400d83aa01b2004c4170012003c0068071046649942a78ccf001e020c6684071801a002413b8615265e524c0078a771996003c1ff841500e2327a006c00d063d020e932853507fe1cec07480df237101c607481d5092e01b60be809900d7474c0f7402f896230a2004c4170152105c0048af0801b105c054800d19ba003401783ff25b22bc40358b5b03a634fc3fe920f29fe3102035c00d199d00be054806914ee01b430a8069082a045c1ff8c0301de0374041926526b61cec117853502ee063c5f1849509722204194802f15e218440f387fd1006224428685dd00e100be01787e500d5020e60180dd0c9e157c3068af102fa05ac0f387fd00e3332c30a90b519ba327c26f8cd080db01a4667406b80fa3be2034c00d0151019e906823080c7187c0ce873f02264e3202fc61b037d016e9c5879927fd01261d7819b08361642023c96b001e24a2022c441062d00d60f681e70c1e00d201ecb1715d610e4558403b8c96509a01bc19703a6183c0be921f255900d672d8232806705f4a2392ac803f1c1c546401b86a20cf2006c00f00131eb458a400587520db41584003808a491a000c0030012001400d80011cc203a41a88139028605b2004c009003600348fe81b700010036002801b0002000c730800913a20d24074801f257200f407781df013605943af8d1d0f32003200fc00900360004036805e801b061401b40058012006c0018001053206dc8fe40038012000c00d8eb700760034a4291fd000a1924a2e400d8012006c0018eb700da42c401d80868007002400d800100060a6c002806d290a1dac006801f01c2011c4e5401fa37e007c073400d9cc200ca001c009003601b400680351baa000ca42876b008f10340234003801a002400d806d006a3754001844b1c05011e0f8832c806b00d4a42876b0036000400182b51c0648cc70a403580360cd4006401f806a1272006c01b0002000c73080e08007000c00d80bd00120a74913801b026e122409e40038006002400d806d0002007ca42806f0ed600341618048803f000c000800900360a74342806d047612242408619158a080c02d86231b1a042c595801f0192100c00680470a1624fc2b284e109424964330877104c5011e201800d0ab6024c6d340038012006c0368003290a1dac0238049a432385415e40478006002414e80010d0a006c11d86dd0d520b0c523866109c249342758147231e027c8c640038002002400d8e61053a09bc03684890902051410c805b0d36007c001868500ae24fc14e806d047612a401f924d0b92138499084ef022a169435680c524b21982001c117008e13ac001401f889a0af490c4003803e1c6c38e8049029a000c3af84cf19cd016e36e86a90e2611340f840479d1239e475480b51c5500162408523091200140704043801e2bca01ec6dd17c900ce09a829b01c1007e09191508037002400d8033053e007c1a740338012006c035801f000200cc97c90b10d5200ec05d80b1010500ce0048001006600f4a42876b243238543558110807b00cc00d800905360a8c01e921927a61aaca3a403d803612242408033007a007c000871b021e35a403188ad0ab6487405084fe807b007c00489e3080601bc08794b927a6016a019c01b00120a6c151801f00021b74354803d0e264ae4221883700de01840198d69011e03a446c851b1f4244043af80f7056e2d42019c29b11ce038200dc01f00360d3c000801f003600240338043008e00cc0348d8b28f64ae42784047869e0462021c06f08064ae42ed401b803e03bc00d4033800235a400f810f0066278a00dc01f00360d44004801b0532007c00080470086011c074801f0012100c95c801d2972016c0c2404781d2002400086dd0d521c4c00e82590309006e00f80010232278c03784032972006c473810e80370004004801f023201bc20192b92972006c3b58d27003a18944f1823b0dba1aa438a879f2676011c008802100e2038434293c9091215a427085b1011e028c0e484eb16b24d5c50140a3823201bc20189db0ab6024e2e88228811f028c8aa401b8d4a0a7413680e10036144a034c119167a01a202ec34b141900ce057805c803f000400480930066007c0a5929b167a0d3407f803b0cde51ea00fc0930012007c08e803a803f00cc0008d690012261c00f81008067023c0498009007600ca025ccdd001e2c52019c04b01260d34025808f0126002400080e9253651ec38d80331b2a23bc2ff866f02aa12ba019c66909160a5c14685d5006605947c5831b2129012e04780930012012c01dc03b2431012ea42808f0126002407584890902023c04980090002048437187c7059e0094a3d83831be219bc3c0877d25f2055c93686ad0d5614c41d080cd049e012c2fd859682430024000810f01c22e74342812104a1021e043947a811f00240008093011e0d3407fc6a90dba1c4c95c8d8a811f00240498001011e038434286dd0d52362c07f89ce8127024c09d834900120a840a7813c827700040048093069204ec0db86e311de) (q (ReplayFast.packedGroup 6 0x182c68e8aa102fa065c0018077076e01943948b9281af52e45c140878012044409785b50abe00cc30586290f2a1eac5c081d3000601dc0ce8747040a46bc21f8589101620343ff86bf109a035c04a821f0e3612241a4947b04aa0e741ab80870247094439c92f281af00cc5c081d301ad000e0048363088a47cc05a88890176000a08ad3f723b215c2088c1130012017c08892b913ea330c03b821f255203a41a494b1076a2ec2088c05f022604bc01992b9003a10640888c73169e1c145354111806611a45a88a6d02fa501c47f8caa81af2a7c67c84f70a0a026202fc629022100ce091811500be189c0078135006604dc0ee84550eee035c2b285cb26664da4906892108c9035e007811519b6035c09a805f026e045431494bd00dd03ae0c580ea826f048c08a800f193d04d608a8135001e337209ac7ab022a08aa06bc1170b7a002408a805f034218a400794830466333c06d80d7273605dc45f88c9111a1afc3f481350ba24e746f2813b0f161c9409b93da8277017c2e8854701b6045408b86290de2143c09bc49506720e5c6d34135999606542b8890f1185048e08a862900124eb40004121a702071a08ac9db0229047612a8ed0822b017c61f81138c5200a4088c0e9021f105c006410186924aa202fc05f001218a408087f1290904363b580a28203017c0078c030202101464f4101801218a400040ff84aa10f487040eb849a028202fc9db0c52017a00dc5370035039e0048908819b0024422402f8a6e00ba065c00908fd032600492a6817b00246d040bb80124fca05ac00923c102be0048db08147002491b40a180120e2204fc0090705026e0029208811f0024086408b88fa131a043c0090701017e00480b9010e100c02f8c59011604ba02fc00900be000202ac0550001022e0be80d70e39021e00480010a3a017e0148055880a03a2014ccc50f56330a006c4050001002620b8009000a1bba004c009001e1ec458940098012105c5784009882e105464f80090c16105c60183ff03aa05fc0f687ff117e333c18f9491037600d42c18cd48013105c20a8c9f0012105c60183ff03aa00342c18b5b199e335406f887b0b6a2c8c3fe84110a6a150c9078cd119964e3425a85d1013a13a403b8d5900aa4c6a006c009082e300c00294850ed6333c43d87fd241e00d4006874f16b64c9c3d14009882e105464f81d50052160c20b800507fe0024119806f0376333a004c029082e300c20a800511f6084c036806100120adc23c87870f060fbc81a902f0eb2017a036c417000a5212014c417082a327c0368417000a52143b5840d199e00360ea860b082e300c43d87ff086a182c20b83ff0a8601dc66d8ccb03360edc014800d02ee49fc66a408380ee4dfc66d406d882e00d2033c3ed2665017e20b80a8806f003c5574035850629da019c23f047a0e1c4ad4029a43e06f2006d2ad24362432004c965019616bc2fb4005882e0024115800480130014004800d03e600a441982328053001400681d3001e0ffc01485cf0c2a5344a4980e90a6a05fc01a88030fce0c7c6d68c408053001400681d303e600241ff8615026203a402f800f14e200dc1ac83b700cd0036002800f001a08cc5ad934b02de0022006c009005253dc002800f005200cc5ab856d07fe28a430a841502622d2407481f9001900ce19b94950012022c10d85ad000a0ffc30a876b11a60f5c074859d1086076c3c484fd0e4a165c0e8803300bf003c53b819500d900ce0078a7118f63334663817d0e7e0edc0cd805e805300140078b5b25b20014007800907fe4c74074817f0052268401989e88053002498e8087000a003c53b800501d205fc20a80090ed6185430783ff02fa00a404181e70b9a1c9440194d10f12224429a86f127a24854400929526fe01da043c005001e00241ff8a71263a03a463d817f006500a60078029192e31e40ea819b076e0d72019c19b076e00ca033d22518f5018e29d8b008037125c2db84b102f5001657c80090c42023c002934b0c2a1dac20b92ab082a169c1eb93730c6a16542d980e90e020f9c00d854f00c500be24b860d005d018e30f8b1316122bcc5808a210abe12c470291cf032e1d54a144005882e2bc40048615013e4cbc0478417082a08843b58067000a021c2a780a915d22c245798b0100ee29f42af84b100c5021e0f985e729a10016004809f01d21dac30a89eb1c2a00140a8815b0a9e210c04340058012023c0f98415013e08843b58e15258e1d3c30a932f07de019c310851f29a2167404d870f0e22211c3c191e9000a1a140a4814f02ba0ad49a680a0800b027ca68859d082e03a4004808f082a08843b58e15258e10643a78615265e0fbc3c191e90d0a028c0aa834d000a4d340bb80a914422ba40eb897e81472204054409b80121dac70a8615013e4cbc04784150442019c57c88430f121c9404d409f81d2105420b808f03e60ffc1fb822701de18b404f8af1015e0d4422c82411e56028c41640af867626e2051c5df15d1028646e8aba813f002404781f3082e0fdc074876b0c2a27ac0408351010e00243b58e1501d21e0c42191e90d0a48cc292888113ca20b46a6409b94422ba45848af3015a2e1c2b8408f8012023c30a86350136153c9558595082a1dac31083d707ce03a420b884315d211e418b409b811e4aac2ca84150012) (ReplayFast.packedGroup 6 0x4d60748001027a101486c40d78162002401586891842117431e40cd80061ae2058c00900561a24128801328ba0dd41bf94b9074616a405888db0826054c30a8de10da651ea058c0e9001200ac3448251002612040e1873b06ea1ccc1bf83a30b52111ca5c8489025e0054008945d0e4a02c4111801f035a042c06686d3157628f40b28b9d02fa0cbc1fe40cd8bea17ec36585cd276102c6015868906fe0e8c2d494b928ba51ec1b386d2805748ac00480e902b21a1459e8251019a004c029846d00561204097813f07d2144a015c0e9001248ac0ac8b3d0d0a094402980130162144c236812f029a00ac23d801d003e0d3a015c1590d0a03a4004922b167a094402980130162144c236812f029a000406b876d0056044c23d801d02b5035e00481590d0a02c4074922b167a094402980130a2611b4097814d08f60074a2e80e7000247a409a815b0006044c015865505fe035c7b08ec91eba38b47b284cf0e41056e07490d9080a32f209ac47b003a11b407482df026a3f847f28fe31fba1e643ad8b170006043c660413588da04bc07482df003a07940ad911f1d0a44dc8a181b50f322c445768a250226085409a415b803a15cc8979119227a1d6c3cc8b16816348ac0ac868504a2014c2368b3d001203a43b8812f0162053423d8162816302c40acc0090f15054e3b894b6829b076411a82df20563f0c2b99034827f135409f8d5d034e0b547ef8573224505166f086fe827f05ec0bf8a4c820301cca3d40218ee20082072ca3b0006043425340198032056a067c01921f1027600c93c8812b0064442408d80324ac203fc0190ef100b600c802c803f0894002805900e60d2404a8add013a007c04680cf19c22f1403f86cb1a121acc752815926850236074808d080a1704097805900e6025404e801f02fa2b743078349019e33846858d09178a32bc3598615077e1cf494687252575033e04685c1025e01640398095013a007c0be8add0692033c3838ce917a23474359817119f5033e6248c69173a1acc0b88c4e803f007c550409d95ba01cc04a83f5011a0d2436580e90b82089400293431bd2054c0ac907f20ea395477384cf01be337a04ac22501290236112809515ba2c542e0812f15aa2c4c5798af9011a2c0204ac54f26850236383801a80e708940a24059843e040407480591a4201cc55c808d2972043c5d7408d80b23484a3d40738b0601640018aba80b3023410f818d012a039420b8d21000205343c5809d038e0164039409d843e023420b84831a42051c0c68095143a039413786cb21b6514c2e880cf0d4604fa039c0e9129a01cc3eb92610139053610f808d082e120c6908147038e0634072826f0b0e06dc1b3894d04ce01cc5fb414781d211342578123a1b2043c09e40e5812a09bc20b8122819f033c07294c31cbe09cc73640e584de03a4072828b04fe3bac17b83672119039613780e901ca0bc417b83671ccd039670f82731c41033e13780e9028e066407280cf1c5104fe0a98d5881cb09bc0748199019e3bcc13a8f06819f03a417883672171027604e90d105b2450204ec2f305c2426a039c19d000601ca046ca1d0296105c10f80e9011a1c340c1407380e63462046c019082e19446e681b7011a1b8443e88a8811b2874328833102b218dc10f8417090604fc04e814b01ca1a04046809f91ce0fa404f408d8032105c23b8a1d027e052c067814d0119039607491e9248e14bc072419d84de35bc589419985e60bdc7794183830606ba076c30512a90176076805d0a76150467a40ed9a0e0d2c2a38cea81cf00148ff40a5847a08e4070402b81ce0334a628250803326540158819003100ae00c8a4713121eac30b8873132d009e30a90b48043111c1d3401992fa0664015848f0032009c0108989130a185485a897b092e24c4007897501d2123469080ed01be24540528945123d06663148a47000624c20c8c0090c79063e650800f15d5062e4b9800f125d061e29f8cca830b000c86c418383060bcc1788ee483073b3c17b900482ff0b4c76185731e3105ee17582df1fb615cc881411382264ae40b6c62921b1044e05792b9022504464a88ae502d9035e08880d715b504d609a8ae108622aca0bcc1d3270a501a0b9ca2102df2aec03d89b882d705541938a0c81f7091c12f80fb155505a67d68fa9071e3e4a0b2c9bd135e15ec4ce4161a28e1d7c8aa401f803e2952090c17703ca04820afc0f702be1d7c6b98f951f46094c17e889282bf35ac3e08253112505762018d21134d056e2fc85f327fa22120aac36119ca151467a414d814205cc04f41478d623a520a2c0050911050e39f887080cb01945bd413d805232f209dc9db21b104de576840b15d504d621c84331551044606b8acf086e2b8206bc0d7085e10f457640d795a210cc56c40b981722a6205ac5bb0af1017e0048000800700cc02f94b900ca074c001812f0b6a18a438d80d70f5602bc03b856319f502be004844525c239bc05a80af0bf6047c46d40d7a97218a438d80650b6a3474a7f920f117a4e6c38e405f800604bc2da803300be00a45a792b9003a1064639819d12e2151c654406580ca2e0a043c5350fc501963d58b808007044431480032972100a001c009022204bc31480870006087c1b28483091203a4224834900ee51ec68e83b52961000ea5c803301ae)))) (q (q (ReplayFast.packedGroup 6 0x3bc07480ed00aa001455089a7150a029c0978615004e28b410e84fb26e629ac53f8de9080a0e7a013ca8501d200140e98075151a009c6f48a7f04ba1514050849702ee483c7a891af080a01dc1d18a6a814f269c9a59265043a14d451681d30142483ca7f8a54814303a43f08dad14a901d62b782b9058a03e43f082ed25ad01c60578b4f043a0e12031c17d0c1e079c40088a1016a1d6c7a0804d1fd5016e508928f014e08cc5ea89f480ab007c4dc8b1501d22be40768055155e01d40138b0100c6016c3f0807080eb2be46908b131372001417c8af30a8a4a3c07780e901da11843278de90c1a125c7a2875f0eb6136a02ac01f01de03a40768af90c2a1184002821d09f64d2c9b98ae90c9e2bcc6f4849715aa159c594402193ae4c041db8b80801b318c377802108322c3402a8d1b19ea03a40068077088a32f43b3820e801b1bbc0068b7b161a074c0108cf50c2203a406f80551a360e2c8d7845f1016203c3ff87e703da07a462c8d0f02fa2a6402c8a0d01de0cbc07b8dad024204b429a815500ba11ec03a85d1096a363c75d400d80422c34377841701d2111c0068cbc8043015468d86ef01d2028401080ef0f6e08640658bcb18c60cac058848700ee099407f40b181421bbc01080ef043202c409c87dc8043028437780e919ea2c3406f8417019a3d3c2028cbd0ee230fc0109421153203940808ef705e63d8c37182cf28ce3d847b28d190eba3d0a080c01106e60a947a18ec9036a38b2072cf4f1e56161417680251ec5033605886ef0142015468d92cb00ee10f463140a180aa346c3778b7b014210e421f80cd1979028605081770dde03a45868cf501be039420b8f4f080a32f45bd81d30c22015468d81e90ffa483c8d780cd815e01da050c6ef01d22c3467a80df01ca105c5bd80551a363b2405e8d0f02fa2a6402c8a0d014200449268f5d03664fc415380cd18c502867a78ef701420bcc16c87391ec6491c78b40e596f633d458686110dde03a406f841701de016454c80e502f205dc0be8d0f0e7611b493f937c81cb015468d844118c5034e1ba8373027d01563778417297232f402a8b0c819b0cbc2208f2a816332f437780e9021e2c32053cc59251a02bc09787250cb601da047c007011e0b4c1688da8811f37ac16c8da280f701ec0748009002203449f189230dc60964080813c80f703a4004801101a24f8c49186e3014e004403d83a5001203a400880d10bfe4f8a03dc0e90022002406889230cf2491c9f1403d80563c941698f1080570bac16f90fc8027004c00ac0cd05d60b4c711401380260bac16f80e480271d041698136802300ac3448c2128ba0dfc008803d002a004c23d8ed91c3a06d47604013802602c401583750012042a00ac013016200ac1ba8009021601ec01e80b100561a24610801108f63b4c1ba8ed707a251741bf81c7002602e40a394b90bb6296c519811d14a1004e01e801100561a24610945d0c2a004c23d8ed91c3a4dcc3658ee3052e04d2009c6151a4201ec01e80b100560044047873b025e1a24128801500263084a2e837506fe0024074801d09060fcc10e81e301a628842028a6a81a7034c7138e231c360f440be8ae881a7007c074813705c2034c0be816e81a73b346a080d2826f3c4c0da8ec280f700f4058801100561a24610945d06ea0dfc00480011db63c5479c8f411d8e38ac690847b036a0fcc7a783d314d500f6058801100561a24a2e800901d200f4000861500f611ec9b990530d9625241e381358ebe2f3a03dcd2100561cec097868928ba0dd4392800901d200741f9801f027a01ec06c89f514de057203dc3f3136626e4510807b030100f6058801100560dd41bf800901d20b7c09a803d080a07947e1847b044a0fcc4f9403d807a04d430a8d2101d20b7c058801100560dfc09b847b26e6054c3658a231ade40ba09bc03d026a348400e801f02e500f609a80e905be0bdc058801100561a24a2e837506fe00247218e771c763a0c23d821d03ca007473d83f3007a1d7c0a28e80826b03a416f80b1002200ac344945d06ea0dfc00481351c8638ec73a847b03ca007473d83f3079a04da09ac0e905be02c4008802b06ea0dfc004814d026a054e5f58fc2829b03a416f80b100561a24a2e837f029a071c7e1902503ca288c50f8a17076a044c50d414d816200440158375001204d623d810b803a0fcc09a40b180561a240048251002602c430a810b0386104a09ecabb01b22722058c011246a00ac3448251002651741ba837f001203a4000845d297204f417b81c3111211ec0e3905d1ca63f4c058901a827b00ac22e94b9002248d40478375001204f423d940d258a22242fd811e827b00ac3448c2128ba0dfc0e38ed91c3a3b0476880b184fe02c2085c5130b45039687f81b51fb5035e79782df2209033609e8e24816300ac39d812f098605f4072401181620024244801113b6087409a401181d2002401586891842094400980b101ae1e043be873b025e0044a2e8725029a189495c85db1bca1b4c0858001019a2aea085c6d301d21224111822502ca042c08c8153080a2ad4552815f1579054e5cb8bb302be2c720a6c0b100561a2412880091842035c244873b025e0044a2e837f0e4a04d4111801f06ce053436981b704d105360748b9d157628f40b2832f01b21d0209ec2df1ce5) (ReplayFast.packedGroup 6 0xb546f5403980ca0212015c03900e600aa018c72705aa0bac891402b8062013c02d800901c21a140528055007206dc04a802b012e01ec03f826f001203a40518083000204bc41682eb05be027c01e80590432035c884868f004e2e04589808b0af5025e02a805b0072013c0748225012d00ae027805b00aa00240708685036e00c4015803880ff002407080e906e602f4097924d014100ae00480e100f60a740749461014a02541378377014604bc01580a100fe0004112882c80ff038407482eb05be027c01e910921aa1a6403f40a18012034c070402b81d2038414e946104de48040508add00020bac16f809f221243543ad869909aa01fc1ba802a814303b4074409f85d60b7c87f4031809e016c0048030812f020c416408b8cce102438f816711a101fe074801508c20e3c867882710a60f041e180130eb60dfc26a40798e4e0b4c78c406d9e3a01e47aa405580fe08e404580e9036e025400891e90dfe105c02d8039009e01b423d837700aa000404b808316260064006810d0005025e13786cf28c20a7400a80190f2a025c1698f211e060c2413e40979e1e3ccc1058f0480ab11ec112821d0446039c3da8725025e027c70684a301d251841bf847b012e006401393d300aa004c03b861906060edc634409f81d2020c0138b130af62e02045c68500ff016c01c804f082e0384039c47b00db007400c40659a9a0b946a2405b8dc6096400c403980721b8c37f8681004a105c04f8482807300e420b84890142006201cc0e9036e194420b804f00b61a1400891e9012a0ddc00c9219091206c42cd8331069252246d3816b00723b8202dc41701d20444027c04f01de05240a592a8809f01b459e8685082e06dc8f48017012a03bc1a48073009e03c405f80c326a649c402c87b701a202ec24480a311060864297805b25724864290859b020d016e04a80a3025e10640c280950146016c392837500fe022a02dc78d0c0a436405c805b00c901b603681132572007a036cd6901d201b420b87b70a3606dc322826906ce1214369813480db03a40db80ef082e1edca538349029e09a49a180af297201b45d8810f157502be20b80e9294e03bc0a793430f6e0d240db826900da51ea02ec53500ba47140b5406d8d8201b4099828b1fe209fc71f40a781de1f7a050c01d08f60f5c8f4868101362cba04bcf131e4e0b4c7a04083810601d603a82eb05be035c3af90fe810705840ba82d528be449a03ac0751e4e0b4c789407580ea1d7c03cc2d31e5d01d63af8f1c80e31e0408f406d9c860b6471f406b822e03ea022c461008901a62f783fa80c7332403e8a7280b705f40bc405586fe51843a0404d93f600cc4da404b811a516a022c00d0f6202a2020c00d0a8e27f201ac5b509b20412010c02115e100a664e800f15cd009e01a8009004e2a8407494b9003a04345358a551442000c202800d00520f5c112847b01de269c08d8a848053009c5508009021a2884001800d0c2a36d42ec809a804f1e5400cc019003e05b400c80e9004e101400f800318b200a2013c019003e18a40368000803301a40258cdb0f56007c006801b009601546678117003207cc1fb85350c2a012c02a8af103a6062c0028611004e1c9402085cf009a01142af805b0de21e3c2fc87630ede1dc40f5823719a2152c6658571113a033c90791af278a01dc0c9849280b7036c29a82b9127645d4668404d83e62bc40e987250b06010608b8035044e13cc0204027822e07cc1fb8af1000a039c3c587710de2327c15c8cd10a96332c0138035044e0ecc020d34b0089009e08b80a901ce1dc464f800507ee14d4665878b0de22bc406d8583008a37a449d81950eb64eb48bd4019809601545788b5b004e0c4c0028af10c2a4b6401a806302fa02a4307818b022e01040f48801252a228402d80830afa01340d587250eb21d6c7a480e7037219ec00c807d0b9a332a031c1d5193e1dc43c687250afa22943e484510105016e57892951142020c2be872501924eb464f404d8ada0132020caf125b200d40be80a9022e00140f38801114215f43ad94c6804f011466780270c264acc01a80a924ca14d42e3856515e2062c3108041199649fc39d80a302ee2f8c04a849500b61c8c03b87f70379016e0d591688083009c25f85d2804f00145f9873717c5006e00f800d004e0c7c025805500362d6c1ec8044803701545ad85ad292a33446658ccf0152010400d40558f5a02a2013c04b063e015402280a90c2a1eb4a498af114ee2f5464f8c2b0e4a15f444e920f004d01560f9861324ca524c098854f006a065c05487ad0e7a17146678ccb19a2073c6204045812e2c22013c045280d00862008ae8803f003400f80e9000a015407680ef1a42009c0108edb043a016c002928f025e018c5c0405b8c2a008402a801f1a42009c02d80e901da0014947812f00d6018c2318d1c8043015400f8d21004e016c07480ed251e04bc30a80e9080a01ac038802100ee087427d819b26e6330c6528ca9076e47aa035c9d709ae1c943ad928d1985008630a80e9080a01c45a78077251a1c94010405b803e03a4509806b080a27d430a84fb00b6270a035d28f01d203b4502800501de01ac30a812f02fa3b1c2c38f5100b6125c4e18079140501ae30a80e9000a1e2c209872513ea0754947812f02fa01ac2be4027803e)) (q (ReplayFast.packedGroup 6 0x9c000801b001a055c31780290b2a047c04140158006010c92a8025002900ae8b18e8f09964582013c00d004701a43b58018803b1a1401286ff0076019200dc00900f20062008c59f00d1003630a80088017457c26791628003000402540038002012c0014005812a488a001c00101de0004005808f00060644063800500bd000e005808f0006398403740038016000c006805d024a01b2006c6850016006c37f86df036e027c008808f012e017c30a80e724b2016c062802d07ba1b141269373001a07fc024401b8016398404740038006008c19d80d901ba00d2008c01b003a01640938010803b04ac092802a8037000c00e81290045003e03780850072047a005c0550003002400c876b005e185400d9493265e00c4013801f0832002c01994071016028c35f80ab00020262005c019005e007c005804d08a6185499780432926009c00d803101361c94023800f15d2075c056842b1016010435f854f0ae24994055401f807a026c3408eb3003e4cca005c04d00321854997804301361c94023800b113a15c408680aa801701dc00c8615003600c421d9493004e00f404d86810ed600bc907930f03f60744020804f001500c601b8030808301cc020401ba8ee006a023caf9001e011a000c00102810156000831e809b000418b404b80020d42024c001044d011e0008cce80830004668403580022bba019c00115e100c60008b5a802b00542678030805b020c014c0010151006e00d800880431dac03d90cc80371dac00d821b00e1006e000802125b2043432780290086006c019802d0002013401e86f10c2a0fbc96c809b0ed60f2c312804327761554a6886350b2a166c1298eb3243208043808603006a13f406a80f31d5e00741e88e7e8067000448c89270766011a016c09b007a1a0430a876b1b9a02741eb93330402002a010c10d0156000404d80430e4a00b400792d9263a00a41e5802700ee066c39f8033010226e4024802101d100ce2d68b010cae2be2017c001031500a63818029001e2ba2014c0010086010400d802f15c600cc014821b0b5a4c7404d818f0b4e4d2c64d8c6f0e4a2994327809319310106020804b048a0022025c001022e14a405940418002327a017c6f30dce0424081402d801e010c0168b0f263a00f496c8adf0de2288c02089bb043616b41eb934b15f62c0c380802f1615010604d8725001e01043fb86bf0e762bec2b88b0a8087010c0008cca808b17342a894d08083066c51b4035800201f4031802f14e100b63148008801b138c0068091005900360cf81890395002602280088017189400587a124b20232004c00119b6000400c876b00122bc4020800d12e616f43058033199e2d6c0e980a30e6a1ce41198061006a027470a805500ee021c0254035800236ac668862b006a03f42f088bc80ab0004033404b8e6a1ce404e93b709f2012a020c00d00022bc400c876b00d6185c119805502b200240198ccf16b6074c05085351b5601049db8d4701ea0294013817d11fe4d42052c4b50ba20dc428884e701d649da050c76b00d6185c11985b90c0a17ac0ac86f10c5622fc3ff88b1000200cc5ad81d309ee26640138cd10ba212d44f280770fc60c5a004c00100be0114006800915e208cc0a08ccb199e4fdc1f081150a8622fc0f28725111a3ab40ac404f8e1e1c440674009821a0062000c04f000252e400c40078012001a032c00900c900e6004803880630024018409f80121332041c0090105025e00480a4811f002408c408b80121efa044c00912d10216004915c80ff00241ca407b801219ea037c00901c101b60048d5280d700243c6406980121e3a02ec0091bd501660049152805700247a94023801238aa00ec0091d4500460048f28800700247444001805600240008ae90f161cec0018cbc8003000409180e88003002400080e9080a2c4c004800101d2101400892b913b6007403b8aaf03ae050c55d40118056002400080e9080a048c09d801d257236d403b8011058e349403685ed1a5209644b280230cb217dc037836b0b560d2402e8533115a05a4135806b13590076004800101d2101456a4011801203a40348123021a04bc00e844f257200043c5872500f6004403f863d01de01640428ae900ee2b5415b8b1301120edc0134089a1fe0bb488e408581d2043c0018cbf18e62d3432d8a6880ff0024074847b0692029a03dc009003a01ec0744069801203a401584130f1650c4034837500f719f433a40798ed601c603883d680e7003c580404f809e0062038c0090c2a039c2ec8db480b700241bf805b01c200e48ae807080b71e043be837f00b600241f180c107e1016e0048d69011d0016002861500b501be037894101c60bdc49e406f928624d2036c2c701120b22032c06d0e321cc202ac009115101360c38cd0803f1b74046401b80aa006c02689b513fe4b6400f401b80362804026873b0135007e505806f003e026c392857d113a483c40889e908864c744ee89f11b5e2702018c03100f1016e3bd878e80ab006c500404f800a18540158db4807300e404282eb05e2368a01ec0050599007e00f801b13561dac004803d134a1854015878e807b006c4d5810d0006266a00fc9a1001e266a00dc01f0f2a02dc31487950035007e01592a10e7626e40018795003d001e003803d1aa60b4c6a6403d85be) (q (ReplayFast.packedGroup 3 0x1e0008017001206443428007013e08e4002800d04a21bfc8f4876f24b201ac02d801526e6006400f9219040216bc9ce8048802b005400e4011800200340088190802f0014077400ba8c2003a002c005001a0024997802100310016013801b005e05440a4800b061a01443418961007e169425b8017001a0012005c01b005e05240018151004e0004275804300160b4c0158d691cfe13242688e7c8057000c000800b05a613ac0218d69227e44ec2658e80801713ac021802b0062002c746403189921344745402b89d600ac021402f804e0004017800d001d00be0048045005e009c0008025002a0192017c0090c42) (ReplayFast.packedGroup 2 0x1d200140778011000e1b8c0018001002e1bfc012868100fe022c3ac8028800f005c000802d0007000400b8003001a002a001c0170002000c006800f0111000e001800d004a008a001c001002e001c02b80530322000c00a8013049a0d9c03a8517153d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34638 : (runProg 6 (evenMask 217) (s34638,get4 s34638 0) p34638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h86 h87 h90 h92 h102 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,(R Z7301 u16 16),(R u1 Z3 1)⟩,⟨Z753,Z4867,Z753,Z753⟩,⟨Z1521,(R Z5463 u86 86),Z1521,Z1521⟩,⟨(R u109 Z2327 109),(R Z6562 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z162,Z3652,(R Z7390 u16 16),Z162⟩,⟨Z998,(R Z5030 u102 102),Z998,Z998⟩,⟨(R (R Z1673 u92 92) u128 128),Z5671,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2553 113),Z6813,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z323,Z3861,Z7569,Z323⟩,⟨Z1151,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1151,Z1151⟩,⟨Z1950,(R (R Z5839 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2787,Z6944,Z2787,Z2787⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4660 u56 56) u120 120),(R Z7737 u92 92),(R Z480 u26 26)⟩,⟨(R (R u90 Z1354 90) u92 92),(R (R (R Z5307 u56 56) u120 120) u124 124),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨Z2203,(R Z6235 u16 16),Z2203,Z2203⟩,⟨(R u126 Z3201 126),(R (R Z7058 u16 16) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,(R Z7320 u16 16),(R u65 Z27 65)⟩,⟨Z821,(R (R (R Z4917 u56 56) u78 78) u120 120),Z821,Z821⟩,⟨Z1576,(R (R Z5500 u86 86) u124 124),Z1576,Z1576⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6717,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z187,Z3710,(R Z7424 u92 92),Z187⟩,⟨Z1022,(R (R Z5053 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1756,(R Z5714 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z6849,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z360,Z4120,Z7597,Z360⟩,⟨Z1167,Z5207,Z1167,Z1167⟩,⟨Z2021,Z5956,Z2021,Z2021⟩,⟨(R u113 Z2928 113),Z6968,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4741,Z7792,(R u107 Z545 107)⟩,⟨Z1403,(R Z5339 u87 87),Z1403,Z1403⟩,⟨(R u107 Z2233 107),Z6300,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3258 u128 128),Z7109,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3555,(R Z7338 u16 16),(R u1 Z44 1)⟩,⟨Z883,Z4951,Z883,Z883⟩,⟨Z1592,(R (R (R Z5547 u56 56) u87 87) u120 120),Z1592,Z1592⟩,⟨(R u49 Z2496 49),(R Z6765 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,Z7455,(R u65 Z226 65)⟩,⟨Z1065,(R (R (R Z5088 u78 78) u86 86) u87 87),Z1065,Z1065⟩,⟨Z1838,Z5746,Z1838,Z1838⟩,⟨Z2664,(R Z6901 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z386,(R (R (R Z4356 u56 56) u86 86) u120 120),Z7623,Z386⟩,⟨(R Z1223 u56 56),Z5248,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2058,Z6034,Z2058,Z2058⟩,⟨(R u43 Z3011 43),(R Z6992 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z590 u16 16),Z4774,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1434 u26 26),(R Z5387 u124 124),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2250 43),Z6372,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3325,(R Z7174 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3602,(R Z7362 u16 16),(R u1 Z92 1)⟩,⟨Z970,(R Z4999 u124 124),Z970,Z970⟩,⟨Z1625,(R Z5576 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2521 113),Z6785,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z268,Z3817,Z7504,Z268⟩,⟨Z1104,(R Z5137 u78 78),Z1104,Z1104⟩,⟨Z1879,(R (R Z5798 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u113 Z2713 113),(R Z6926 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z402,(R (R Z4538 u56 56) u120 120),Z7668,Z402⟩,⟨(R Z1279 u26 26),(R Z5282 u124 124),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6112,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3076,Z7011,Z3076,Z3076⟩⟩,⟨⟨(R u109 Z664 109),(R Z4821 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1495,(R (R Z5430 u86 86) u87 87),Z1495,Z1495⟩,⟨(R u45 Z2309 45),Z6436,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3392,Z7219,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R Z7305 u16 16),(R u1 Z9 1)⟩,⟨Z772,(R (R Z4885 u56 56) u120 120),Z772,Z772⟩,⟨(R Z1540 u26 26),(R (R (R Z5477 u56 56) u86 86) u120 120),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u45 Z2331 45),Z6588,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z166,Z3660,Z7402,Z166⟩,⟨Z1002,(R Z5035 u102 102),Z1002,Z1002⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5689 u56 56) u120 120),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2557 113),Z6820,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z335,Z3875,Z7575,Z335⟩,⟨Z1155,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1155,Z1155⟩,⟨Z1962,(R (R (R Z5847 u56 56) u120 120) u124 124),Z1962,Z1962⟩,⟨(R Z2808 u56 56),Z6950,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4696 u56 56) u120 120),Z7772,(R u90 Z488 90)⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z5315 u86 86),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u43 Z2212 43),(R Z6242 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R u126 Z3205 126) u128 128),Z7070,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z7324 u16 16),(R u65 Z31 65)⟩,⟨(R Z825 u78 78),Z4927,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1580,(R (R Z5507 u86 86) u124 124),Z1580,Z1580⟩,⟨Z2435,(R Z6721 u92 92),Z2435,Z2435⟩⟩,⟨⟨Z191,Z3718,Z7430,Z191⟩,⟨Z1031,(R Z5061 u78 78),Z1031,Z1031⟩,⟨(R Z1780 u102 102),(R (R (R Z5728 u56 56) u102 102) u120 120),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2614 113),Z6853,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z369,(R (R Z4158 u78 78) u102 102),Z7601,Z369⟩,⟨Z1201,(R (R Z5214 u86 86) u102 102),Z1201,Z1201⟩,⟨Z2038,Z5976,Z2038,Z2038⟩,⟨Z2960,Z6973,Z2960,Z2960⟩⟩,⟨⟨(R u107 Z556 107),(R Z4748 u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1410 u92 92),(R Z5360 u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2237 107),Z6314,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3263,Z7122,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3561,(R Z7344 u16 16),(R u65 Z64 65)⟩,⟨(R Z907 u26 26),(R Z4961 u86 86),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1602,(R (R (R Z5555 u56 56) u87 87) u120 120),Z1602,Z1602⟩,⟨(R u113 Z2506 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,Z7459,(R u65 Z233 65)⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R Z5096 u78 78) u86 86),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1849,Z5754,Z1849,Z1849⟩,⟨(R Z2677 u120 120),Z6909,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z390,(R (R Z4412 u87 87) u124 124),(R Z7647 u92 92),Z390⟩,⟨Z1244,Z5258,Z1244,Z1244⟩,⟨Z2067,Z6050,Z2067,Z2067⟩,⟨(R u107 Z3037 107),(R Z6996 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4795 u56 56) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1439 u26 26),(R Z5405 u124 124),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2270 107),Z6406,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3339,(R (R Z7178 u16 16) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R Z7366 u16 16),(R u65 Z115 65)⟩,⟨(R Z985 u87 87),Z5007,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u64 Z1632 64),(R (R (R (R Z5581 u56 56) u87 87) u120 120) u124 124),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2525 49),Z6794,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3825,(R Z7522 u92 92),(R (R Z294 u78 78) u86 86)⟩,⟨Z1108,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1108,Z1108⟩,⟨Z1885,(R (R Z5813 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2720 113),(R Z6930 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4556,(R Z7688 u92 92),(R u1 Z414 1)⟩,⟨(R u90 Z1287 90),(R Z5291 u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6124,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u45 Z3124 45),Z7020,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z693 u16 16),Z4839,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1503,(R (R Z5446 u86 86) u102 102),Z1503,Z1503⟩,⟨(R u109 Z2313 109),(R Z6456 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3399,Z7233,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R (R Z7310 u16 16) u92 92),(R u65 Z19 65)⟩,⟨Z776,(R (R (R Z4898 u56 56) u120 120) u124 124),Z776,Z776⟩,⟨(R u90 Z1546 90),(R (R Z5487 u86 86) u102 102),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2338 45),Z6624,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z176,Z3675,Z7412,Z176⟩,⟨Z1006,Z5041,Z1006,Z1006⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5702 u56 56) u120 120) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2578 49),Z6830,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z350 u87 87),(R Z3992 u86 86),Z7582,(R Z350 u87 87)⟩,⟨Z1159,(R Z5186 u78 78),Z1159,Z1159⟩,⟨Z1967,(R Z5854 u124 124),Z1967,Z1967⟩,⟨Z2830,Z6960,Z2830,Z2830⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4710 u56 56) u120 120) u124 124),Z7778,(R Z507 u78 78)⟩,⟨Z1364,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1364,Z1364⟩,⟨(R u43 Z2224 43),(R Z6260 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3209 126),Z7086,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,(R Z7328 u16 16),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4940,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1584,(R (R Z5529 u87 87) u124 124),Z1584,Z1584⟩,⟨Z2483,Z6725,Z2483,Z2483⟩⟩,⟨⟨(R u1 Z195 1),Z3724,Z7440,(R u1 Z195 1)⟩,⟨(R Z1039 u92 92),(R (R Z5070 u78 78) u124 124),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u43 Z1789 43),(R Z5735 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,Z6870,Z2628,Z2628⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4176 u56 56) u78 78) u120 120),Z7606,(R Z377 u16 16)⟩,⟨Z1206,(R Z5223 u87 87),Z1206,Z1206⟩,⟨Z2047,(R Z5992 u92 92),Z2047,Z2047⟩,⟨(R (R Z2972 u26 26) u62 62),Z6978,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z568,(R (R Z4754 u78 78) u87 87),Z568,Z568⟩,⟨Z1420,(R (R Z5369 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u107 Z2241 107),Z6332,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3283 64),Z7138,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,(R Z7349 u16 16),(R u65 Z68 65)⟩,⟨(R Z932 u86 86),(R Z4968 u87 87),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1610,(R (R (R Z5563 u87 87) u102 102) u124 124),Z1610,Z1610⟩,⟨(R u113 Z2510 113),(R Z6774 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3794,Z7479,Z247⟩,⟨Z1096,(R (R Z5104 u78 78) u87 87),Z1096,Z1096⟩,⟨Z1856,(R (R Z5770 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R Z6918 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z394,(R (R Z4497 u56 56) u120 120),Z7653,Z394⟩,⟨(R (R (R Z1251 u86 86) u87 87) u120 120),(R Z5265 u124 124),(R (R (R Z1251 u86 86) u87 87) u120 120),(R (R (R Z1251 u86 86) u87 87) u120 120)⟩,⟨Z2093,(R Z6064 u92 92),Z2093,Z2093⟩,⟨(R u107 Z3045 107),Z7002,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z618,(R Z4803 u86 86),Z618,Z618⟩,⟨Z1471,(R (R Z5414 u56 56) u120 120),Z1471,Z1471⟩,⟨(R u107 Z2277 107),Z6416,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3357,(R Z7183 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z7378 u16 16),(R u65 Z130 65)⟩,⟨Z990,(R Z5013 u102 102),Z990,Z990⟩,⟨(R u64 Z1640 64),Z5658,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2529 49),Z6801,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3845,Z7533,(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1112,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1112,Z1112⟩,⟨Z1889,(R (R Z5825 u102 102) u124 124),Z1889,Z1889⟩,⟨Z2734,Z6935,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z437 65),Z4572,Z7701,(R u65 Z437 65)⟩,⟨(R u90 Z1340 90),Z5297,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2172,Z6140,Z2172,Z2172⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7029,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z697 u16 16),Z4849,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1510,(R Z5453 u86 86),Z1510,Z1510⟩,⟨(R u109 Z2317 109),Z6476,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R Z7293 u16 16),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R Z7315 u16 16),(R u65 Z23 65)⟩,⟨Z811,(R (R Z4906 u78 78) u86 86),Z811,Z811⟩,⟨Z1572,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6692,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z183,Z3684,Z7417,Z183⟩,⟨Z1016,(R (R Z5047 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1748,(R Z5709 u102 102),Z1748,Z1748⟩,⟨(R u49 Z2588 49),(R Z6842 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,Z4082,(R Z7590 u92 92),Z354⟩,⟨Z1163,(R Z5194 u87 87),Z1163,Z1163⟩,⟨Z2006,(R (R (R Z5863 u56 56) u120 120) u124 124),Z2006,Z2006⟩,⟨(R (R Z2838 u87 87) u120 120),Z6964,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4728 u124 124),Z7787,(R u43 Z521 43)⟩,⟨Z1384,(R Z5330 u87 87),Z1384,Z1384⟩,⟨(R u107 Z2228 107),(R Z6281 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3220 64),(R Z7097 u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R (R Z7333 u16 16) u92 92),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4946,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1588,(R Z5537 u87 87),Z1588,Z1588⟩,⟨(R u49 Z2490 49),(R Z6748 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3738,(R Z7449 u92 92),(R u1 Z205 1)⟩,⟨Z1045,(R Z5083 u78 78),Z1045,Z1045⟩,⟨(R u107 Z1819 107),(R Z5740 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2651 u56 56),Z6887,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z382,(R (R Z4340 u86 86) u102 102),Z7612,Z382⟩,⟨Z1213,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1213,Z1213⟩,⟨Z2051,Z6008,Z2051,Z2051⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6983,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4764 u56 56) u78 78) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1430,(R (R Z5378 u56 56) u120 120),Z1430,Z1430⟩,⟨(R u43 Z2245 43),Z6352,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3320,Z7142,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R (R Z7356 u16 16) u92 92),Z88⟩,⟨Z958,(R Z4978 u87 87),Z958,Z958⟩,⟨(R Z1619 u87 87),(R Z5571 u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2515 113),Z6779,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3800,Z7493,Z261⟩,⟨Z1100,(R (R Z5114 u78 78) u87 87),Z1100,Z1100⟩,⟨Z1862,(R (R Z5779 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u49 Z2694 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z398,(R Z4504 u124 124),Z7657,Z398⟩,⟨Z1270,Z5271,Z1270,Z1270⟩,⟨(R Z2100 u120 120),Z6084,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u64 Z3063 64),Z7006,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4812 u86 86),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1489,(R (R Z5421 u86 86) u87 87),Z1489,Z1489⟩,⟨(R u45 Z2301 45),Z6426,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3380,Z7203,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z152,Z3637,(R Z7383 u16 16),Z152⟩,⟨Z994,(R Z5018 u124 124),Z994,Z994⟩,⟨Z1654,Z5663,Z1654,Z1654⟩,⟨(R u113 Z2549 113),Z6809,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z309,Z3854,Z7540,Z309⟩,⟨Z1116,(R (R (R (R Z5168 u56 56) u78 78) u102 102) u120 120),Z1116,Z1116⟩,⟨(R u109 Z1930 109),(R (R (R (R Z5832 u56 56) u102 102) u120 120) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2758 u56 56) u62 62),Z6940,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z463,Z4588,(R Z7733 u92 92),Z463⟩,⟨(R u90 Z1350 90),Z5302,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2178,Z6160,Z2178,Z2178⟩,⟨(R u109 Z3150 109),(R Z7053 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4860 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1516,(R Z5458 u86 86),Z1516,Z1516⟩,⟨(R u109 Z2323 109),(R Z6540 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3434,(R (R Z7297 u16 16) u92 92),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R Z7302 u16 16),(R u1 Z4 1)⟩,⟨Z758,(R (R Z4872 u56 56) u120 120),Z758,Z758⟩,⟨Z1522,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1522,Z1522⟩,⟨(R u109 Z2328 109),Z6572,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z163,Z3653,(R Z7393 u16 16),Z163⟩,⟨Z999,(R Z5031 u102 102),Z999,Z999⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5676 u56 56) u120 120),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2554 113),Z6814,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,Z3864,Z7571,Z328⟩,⟨Z1152,(R (R Z5175 u78 78) u124 124),Z1152,Z1152⟩,⟨Z1955,(R Z5840 u124 124),Z1955,Z1955⟩,⟨Z2803,Z6946,Z2803,Z2803⟩⟩,⟨⟨(R Z483 u26 26),Z4676,(R Z7738 u92 92),(R Z483 u26 26)⟩,⟨(R (R u90 Z1355 90) u92 92),(R (R Z5309 u56 56) u120 120),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨Z2204,(R Z6236 u16 16),Z2204,Z2204⟩,⟨(R u126 Z3202 126),(R Z7059 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R Z7321 u16 16),(R u65 Z28 65)⟩,⟨Z822,(R (R Z4918 u78 78) u124 124),Z822,Z822⟩,⟨Z1577,(R Z5502 u86 86),Z1577,Z1577⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6718,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z188,Z3712,Z7425,Z188⟩,⟨Z1025,(R Z5055 u124 124),Z1025,Z1025⟩,⟨Z1772,Z5716,Z1772,Z1772⟩,⟨(R u113 Z2604 113),Z6850,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z363,(R (R Z4132 u78 78) u86 86),Z7598,Z363⟩,⟨Z1168,(R (R Z5208 u86 86) u87 87),Z1168,Z1168⟩,⟨Z2022,Z5960,Z2022,Z2022⟩,⟨Z2942,Z6969,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z547 107),(R Z4743 u102 102),Z7797,(R u107 Z547 107)⟩,⟨(R Z1407 u92 92),Z5353,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2234 107),Z6302,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3260 u128 128),Z7113,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3557,(R Z7339 u16 16),(R u1 Z45 1)⟩,⟨(R Z904 u26 26),(R Z4954 u86 86),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1598,(R (R Z5548 u87 87) u124 124),Z1598,Z1598⟩,⟨(R u49 Z2499 49),(R Z6766 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,Z7456,(R u65 Z227 65)⟩,⟨Z1067,(R (R Z5090 u78 78) u86 86),Z1067,Z1067⟩,⟨Z1840,(R (R (R Z5747 u56 56) u120 120) u124 124),Z1840,Z1840⟩,⟨Z2670,Z6904,Z2670,Z2670⟩⟩,⟨⟨Z387,(R Z4404 u87 87),Z7630,Z387⟩,⟨(R Z1224 u56 56),(R (R Z5254 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2060,(R Z6040 u16 16),Z2060,Z2060⟩,⟨(R u43 Z3015 43),(R Z6993 u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4780 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1435 u26 26),(R (R (R Z5393 u56 56) u102 102) u120 120),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2251 43),Z6392,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3326,(R Z7175 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3606,(R Z7363 u16 16),(R u1 Z100 1)⟩,⟨Z971,Z5001,Z971,Z971⟩,⟨Z1626,(R (R (R Z5577 u56 56) u87 87) u120 120),Z1626,Z1626⟩,⟨Z2522,Z6787,Z2522,Z2522⟩⟩,⟨⟨Z270,Z3818,Z7507,Z270⟩,⟨Z1105,(R Z5138 u78 78),Z1105,Z1105⟩,⟨Z1880,(R (R Z5803 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2714 113),(R Z6927 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z404,(R (R Z4540 u56 56) u120 120),Z7673,Z404⟩,⟨(R u90 Z1281 90),(R Z5287 u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6116,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3105,Z7012,Z3105,Z3105⟩⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4822 u56 56) u87 87) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1497,(R Z5443 u86 86),Z1497,Z1497⟩,⟨(R u45 Z2310 45),Z6438,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3393,Z7224,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,(R Z7307 u16 16),(R u1 Z12 1)⟩,⟨Z773,(R (R Z4890 u56 56) u120 120),Z773,Z773⟩,⟨(R (R Z1541 u26 26) u62 62),(R (R Z5478 u86 86) u124 124),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 Z2333 45),Z6592,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z167,Z3671,Z7406,Z167⟩,⟨Z1003,Z5037,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5694 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2558 113),Z6822,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3880,Z7576,(R Z347 u87 87)⟩,⟨Z1156,(R (R Z5180 u78 78) u124 124),Z1156,Z1156⟩,⟨Z1964,(R (R Z5849 u56 56) u120 120),Z1964,Z1964⟩,⟨(R Z2809 u56 56),Z6955,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u90 Z499 90),Z4706,Z7773,(R u90 Z499 90)⟩,⟨Z1360,(R Z5316 u86 86),Z1360,Z1360⟩,⟨(R u43 Z2214 43),(R Z6244 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u126 Z3206 126) u128 128),Z7073,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R Z7325 u16 16),(R u65 Z32 65)⟩,⟨(R Z826 u78 78),Z4932,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1581,(R Z5521 u87 87),Z1581,Z1581⟩,⟨(R Z2457 u16 16),Z6722,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z192,Z3719,Z7431,Z192⟩,⟨Z1034,(R Z5066 u78 78),Z1034,Z1034⟩,⟨Z1781,(R (R Z5729 u102 102) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2616 113),Z6857,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z372,(R (R Z4160 u78 78) u102 102),Z7602,Z372⟩,⟨Z1202,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1202,Z1202⟩,⟨Z2043,Z5978,Z2043,Z2043⟩,⟨(R (R Z2968 u26 26) u62 62),Z6974,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4750,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1411 u92 92),Z5362,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2238 107),Z6316,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3270 64),(R Z7128 u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7346 u16 16),(R u65 Z65 65)⟩,⟨(R Z908 u26 26),(R (R (R Z4962 u56 56) u86 86) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1604,(R (R Z5556 u87 87) u124 124),Z1604,Z1604⟩,⟨(R u113 Z2507 113),(R Z6770 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7462,(R u65 Z237 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1850,(R (R Z5757 u56 56) u120 120),Z1850,Z1850⟩,⟨(R (R Z2679 u120 120) u124 124),Z6911,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z391,Z4470,(R Z7648 u92 92),Z391⟩,⟨(R (R Z1248 u86 86) u87 87),Z5262,(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨Z2080,Z6052,Z2080,Z2080⟩,⟨(R u107 Z3041 107),(R Z6997 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4799 u86 86) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1466,(R (R Z5408 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2272 107),(R Z6410 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3351,(R Z7179 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R Z7367 u16 16),(R u65 Z117 65)⟩,⟨Z986,(R (R Z5008 u56 56) u120 120),Z986,Z986⟩,⟨(R u64 Z1634 64),(R (R (R Z5583 u56 56) u87 87) u120 120),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2526 49),(R Z6796 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3830,(R Z7526 u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨Z1109,(R (R Z5145 u78 78) u124 124),Z1109,Z1109⟩,⟨Z1886,(R (R (R Z5819 u56 56) u102 102) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2725 113),Z6932,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4558 u102 102),Z7697,(R u1 Z423 1)⟩,⟨Z1306,Z5293,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6130 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7023,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4841 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1506,(R Z5447 u86 86),Z1506,Z1506⟩,⟨(R u109 Z2314 109),Z6458,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3401,(R Z7248 u92 92),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R Z7311 u16 16),(R u65 Z20 65)⟩,⟨Z808,(R (R Z4900 u56 56) u120 120),Z808,Z808⟩,⟨(R u126 Z1549 126),(R (R (R Z5490 u56 56) u86 86) u120 120),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u109 Z2356 109),Z6648,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z177,Z3680,(R Z7413 u92 92),Z177⟩,⟨Z1007,Z5042,Z1007,Z1007⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5704 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),Z6833,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4034 u56 56) u120 120),Z7584,(R Z351 u87 87)⟩,⟨Z1160,(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124),Z1160,Z1160⟩,⟨Z1969,Z5856,Z1969,Z1969⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z6961 u92 92),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z512,(R (R (R Z4711 u56 56) u120 120) u124 124),Z7779,Z512⟩,⟨Z1365,(R (R Z5324 u86 86) u124 124),Z1365,Z1365⟩,⟨(R u43 Z2225 43),(R Z6264 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7089,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3522,(R Z7329 u16 16),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4941,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1585,(R Z5531 u87 87),Z1585,Z1585⟩,⟨(R Z2484 u128 128),(R Z6732 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u1 Z199 1),Z3733,(R Z7444 u92 92),(R u1 Z199 1)⟩,⟨(R Z1040 u92 92),(R Z5072 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1807,Z5737,Z1807,Z1807⟩,⟨Z2648,Z6871,Z2648,Z2648⟩⟩,⟨⟨(R Z379 u16 16),(R Z4188 u78 78),Z7607,(R Z379 u16 16)⟩,⟨Z1207,(R Z5224 u87 87),Z1207,Z1207⟩,⟨Z2048,Z5996,Z2048,Z2048⟩,⟨(R u126 Z2978 126),Z6979,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z573,(R Z4757 u78 78),Z573,Z573⟩,⟨Z1421,(R Z5370 u124 124),Z1421,Z1421⟩,⟨Z2242,Z6336,Z2242,Z2242⟩,⟨Z3317,Z7139,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,(R (R Z7353 u16 16) u92 92),(R u65 Z69 65)⟩,⟨Z936,(R Z4974 u87 87),Z936,Z936⟩,⟨Z1611,(R (R Z5565 u87 87) u102 102),Z1611,Z1611⟩,⟨(R u113 Z2511 113),(R Z6775 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z249,Z3795,Z7481,Z249⟩,⟨Z1097,(R (R Z5108 u78 78) u87 87),Z1097,Z1097⟩,⟨Z1857,(R Z5771 u124 124),Z1857,Z1857⟩,⟨(R u49 Z2688 49),(R Z6919 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z395,(R (R Z4498 u56 56) u120 120),Z7654,Z395⟩,⟨(R (R Z1252 u87 87) u120 120),Z5267,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R (R Z2096 u102 102) u120 120),Z6066,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R Z3047 u124 124),Z7003,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4805 u86 86) u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1477,(R Z5416 u124 124),Z1477,Z1477⟩,⟨(R Z2294 u124 124),Z6418,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3359,(R Z7184 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3632,(R Z7379 u16 16),Z139⟩,⟨Z991,Z5014,Z991,Z991⟩,⟨(R u64 Z1643 64),(R (R Z5659 u56 56) u120 120),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2530 49),Z6806,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z3847,Z7534,(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1113,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1113,Z1113⟩,⟨Z1890,(R Z5827 u102 102),Z1890,Z1890⟩,⟨(R (R Z2755 u56 56) u62 62),(R Z6936 u92 92),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4574 u56 56) u120 120),Z7702,(R u65 Z440 65)⟩,⟨(R u90 Z1341 90),Z5298,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2175,Z6150,Z2175,Z2175⟩,⟨(R u109 Z3143 109),Z7031,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z724,(R Z4851 u102 102),Z724,Z724⟩,⟨Z1513,(R Z5455 u86 86),Z1513,Z1513⟩,⟨(R u109 Z2320 109),Z6480,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3418,(R Z7294 u16 16),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R Z7316 u16 16),(R u65 Z24 65)⟩,⟨Z812,(R Z4909 u78 78),Z812,Z812⟩,⟨Z1573,(R (R Z5496 u86 86) u124 124),Z1573,Z1573⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6714,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z184,Z3688,Z7418,Z184⟩,⟨Z1018,(R Z5048 u124 124),Z1018,Z1018⟩,⟨Z1749,Z5710,Z1749,Z1749⟩,⟨(R u49 Z2590 49),(R Z6843 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z356,Z4104,(R Z7591 u92 92),Z356⟩,⟨Z1164,Z5196,Z1164,Z1164⟩,⟨Z2017,(R (R Z5865 u56 56) u120 120),Z2017,Z2017⟩,⟨(R Z2839 u87 87),Z6965,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4733 u78 78),Z7788,(R u43 Z522 43)⟩,⟨Z1385,(R (R Z5332 u87 87) u102 102),Z1385,Z1385⟩,⟨(R u107 Z2229 107),(R Z6284 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3237,Z7098,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R Z7334 u16 16),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4947,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1589,(R (R (R Z5538 u56 56) u87 87) u120 120),Z1589,Z1589⟩,⟨(R u49 Z2491 49),Z6751,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,(R Z7451 u92 92),(R u1 Z206 1)⟩,⟨Z1057,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1057,Z1057⟩,⟨(R u107 Z1827 107),Z5742,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,Z6889,Z2652,Z2652⟩⟩,⟨⟨Z383,(R Z4348 u86 86),Z7613,Z383⟩,⟨Z1215,(R (R Z5232 u87 87) u124 124),Z1215,Z1215⟩,⟨Z2053,Z6012,Z2053,Z2053⟩,⟨(R u126 (R u90 Z2991 90) 126),Z6986,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4765 u78 78) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1431,(R Z5379 u124 124),Z1431,Z1431⟩,⟨(R u43 Z2246 43),Z6356,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3321,Z7146,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R (R Z7357 u16 16) u92 92),(R u1 Z89 1)⟩,⟨Z959,Z4991,Z959,Z959⟩,⟨(R Z1622 u87 87),(R Z5572 u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2516 113),Z6780,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z262,Z3810,Z7495,Z262⟩,⟨Z1101,(R Z5127 u78 78),Z1101,Z1101⟩,⟨Z1863,(R (R (R Z5783 u56 56) u120 120) u124 124),Z1863,Z1863⟩,⟨(R u49 Z2700 49),(R Z6923 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z399,Z4514,Z7658,Z399⟩,⟨(R Z1275 u26 26),(R (R Z5273 u56 56) u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R (R Z2101 u102 102) u120 120),Z6088,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨(R u64 Z3065 64),Z7007,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4815 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1490,(R (R (R Z5423 u86 86) u87 87) u102 102),Z1490,Z1490⟩,⟨(R u45 Z2305 45),Z6430,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3382,Z7215,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z158,Z3639,(R Z7386 u16 16),Z158⟩,⟨Z995,(R Z5021 u102 102),Z995,Z995⟩,⟨Z1659,(R Z5664 u102 102),Z1659,Z1659⟩,⟨(R u113 Z2550 113),Z6810,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z310,Z3858,Z7561,Z310⟩,⟨Z1119,(R (R (R Z5169 u78 78) u102 102) u124 124),Z1119,Z1119⟩,⟨(R u109 Z1931 109),(R (R (R Z5834 u56 56) u102 102) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2759 u62 62),Z6941,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z466,(R (R Z4608 u56 56) u120 120),(R Z7734 u92 92),Z466⟩,⟨(R u90 Z1351 90),(R (R Z5303 u56 56) u120 120),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2179,Z6182,Z2179,Z2179⟩,⟨(R u109 Z3151 109),(R Z7054 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4863,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1517,(R Z5459 u86 86),Z1517,Z1517⟩,⟨(R u109 Z2324 109),(R Z6550 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3439,(R Z7298 u16 16),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R Z7303 u16 16),(R u1 Z5 1)⟩,⟨Z764,(R (R (R Z4879 u56 56) u102 102) u120 120),Z764,Z764⟩,⟨Z1527,(R (R Z5470 u86 86) u124 124),Z1527,Z1527⟩,⟨Z2329,Z6580,Z2329,Z2329⟩⟩,⟨⟨Z164,Z3654,Z7399,Z164⟩,⟨Z1000,(R (R (R Z5032 u56 56) u102 102) u120 120),Z1000,Z1000⟩,⟨(R Z1675 u128 128),(R (R (R Z5683 u56 56) u102 102) u120 120),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2555 113),Z6816,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z330,Z3866,Z7573,Z330⟩,⟨Z1153,(R Z5177 u78 78),Z1153,Z1153⟩,⟨Z1956,Z5842,Z1956,Z1956⟩,⟨Z2806,Z6947,Z2806,Z2806⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4680 u56 56) u120 120),Z7770,(R Z484 u26 26)⟩,⟨(R (R u90 Z1356 90) u92 92),(R Z5311 u124 124),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨Z2206,(R Z6240 u16 16),Z2206,Z2206⟩,⟨(R u126 Z3203 126),(R Z7064 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R (R Z7322 u16 16) u92 92),(R u65 Z29 65)⟩,⟨Z823,(R Z4920 u78 78),Z823,Z823⟩,⟨Z1578,(R (R (R (R Z5503 u56 56) u86 86) u120 120) u124 124),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6719,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z189,Z3715,Z7426,Z189⟩,⟨Z1027,(R Z5057 u78 78),Z1027,Z1027⟩,⟨(R Z1778 u102 102),(R (R Z5721 u56 56) u120 120),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2605 113),Z6851,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z365,(R Z4144 u78 78),Z7599,Z365⟩,⟨Z1169,(R Z5210 u86 86),Z1169,Z1169⟩,⟨Z2028,(R Z5968 u16 16),Z2028,Z2028⟩,⟨Z2946,Z6971,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z548 107),Z4746,Z7798,(R u107 Z548 107)⟩,⟨(R Z1408 u92 92),Z5358,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2235 107),Z6304,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3261 u128 128),Z7114,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3559,(R Z7341 u16 16),(R u65 Z62 65)⟩,⟨(R Z905 u26 26),(R (R Z4958 u86 86) u102 102),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1599,(R Z5550 u87 87),Z1599,Z1599⟩,⟨(R u49 Z2502 49),(R Z6767 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3762,Z7457,(R u65 Z231 65)⟩,⟨Z1068,(R (R Z5091 u78 78) u86 86),Z1068,Z1068⟩,⟨Z1841,(R (R Z5749 u56 56) u120 120),Z1841,Z1841⟩,⟨(R (R Z2675 u120 120) u124 124),Z6905,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z388,(R (R (R Z4406 u56 56) u87 87) u120 120),Z7634,Z388⟩,⟨(R Z1226 u56 56),(R Z5255 u124 124),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2062,Z6042,Z2062,Z2062⟩,⟨(R u43 Z3016 43),(R Z6994 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z602,Z4790,Z602,Z602⟩,⟨(R Z1436 u26 26),(R (R Z5399 u56 56) u120 120),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u43 Z2252 43),Z6402,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3327,(R Z7176 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R Z7364 u16 16),(R u1 Z101 1)⟩,⟨(R Z983 u87 87),Z5002,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u64 Z1629 64),(R (R Z5578 u87 87) u124 124),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2523 49),Z6788,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z272,Z3820,Z7508,Z272⟩,⟨Z1106,(R (R Z5140 u78 78) u102 102),Z1106,Z1106⟩,⟨Z1882,(R (R Z5807 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u113 Z2718 113),(R Z6928 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z405,(R Z4544 u124 124),Z7680,Z405⟩,⟨(R u90 Z1284 90),(R (R (R Z5288 u56 56) u102 102) u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6118,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u45 Z3119 45),Z7014,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z688,(R Z4825 u87 87),Z688,Z688⟩,⟨Z1498,(R Z5444 u86 86),Z1498,Z1498⟩,⟨(R u45 Z2311 45),Z6440,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3394,Z7225,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3463,(R Z7308 u16 16),(R u1 Z14 1)⟩,⟨Z774,(R (R Z4894 u56 56) u120 120),Z774,Z774⟩,⟨(R (R Z1542 u26 26) u62 62),(R (R (R (R Z5484 u56 56) u86 86) u102 102) u120 120),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u45 Z2334 45),Z6616,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z172,Z3672,Z7407,Z172⟩,⟨Z1004,(R (R Z5038 u56 56) u120 120),Z1004,Z1004⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5698 u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2575,Z6823,Z2575,Z2575⟩⟩,⟨⟨Z348,Z3881,Z7579,Z348⟩,⟨Z1157,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1157,Z1157⟩,⟨Z1965,(R Z5851 u124 124),Z1965,Z1965⟩,⟨(R Z2810 u56 56),Z6956,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u90 Z501 90),Z4708,Z7776,(R u90 Z501 90)⟩,⟨Z1361,(R Z5317 u86 86),Z1361,Z1361⟩,⟨(R u43 Z2216 43),(R Z6248 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R u126 Z3207 126) u128 128),Z7078,(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,(R Z7326 u16 16),(R u65 Z34 65)⟩,⟨(R Z827 u78 78),(R (R Z4933 u56 56) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1582,(R Z5522 u87 87),Z1582,Z1582⟩,⟨Z2479,Z6723,Z2479,Z2479⟩⟩,⟨⟨Z193,Z3721,Z7432,Z193⟩,⟨(R Z1036 u92 92),(R Z5068 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1782 u102 102),(R Z5731 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2617 113),Z6863,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4172 u78 78),Z7603,(R Z374 u16 16)⟩,⟨Z1203,(R (R Z5219 u86 86) u124 124),Z1203,Z1203⟩,⟨Z2044,Z5980,Z2044,Z2044⟩,⟨(R Z2970 u26 26),Z6975,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z559,(R Z4751 u78 78),Z559,Z559⟩,⟨Z1418,Z5363,Z1418,Z1418⟩,⟨(R u107 Z2239 107),Z6320,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3271 64),(R Z7131 u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z7347 u16 16),(R u65 Z66 65)⟩,⟨(R u90 Z923 90),(R Z4965 u86 86),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1605,(R (R Z5561 u87 87) u102 102),Z1605,Z1605⟩,⟨(R u113 Z2508 113),(R Z6772 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7463,(R u65 Z239 65)⟩,⟨(R Z1093 u86 86),(R (R Z5101 u78 78) u86 86),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1852,(R Z5761 u102 102),Z1852,Z1852⟩,⟨(R (R Z2680 u120 120) u124 124),Z6913,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z392,Z4472,(R Z7650 u92 92),Z392⟩,⟨(R (R (R Z1249 u86 86) u87 87) u120 120),Z5263,(R (R (R Z1249 u86 86) u87 87) u120 120),(R (R (R Z1249 u86 86) u87 87) u120 120)⟩,⟨Z2082,Z6054,Z2082,Z2082⟩,⟨(R u107 Z3042 107),(R Z6999 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4801 u86 86),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1467,Z5411,Z1467,Z1467⟩,⟨(R u107 Z2273 107),(R Z6412 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3352,(R Z7181 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R Z7368 u16 16),(R u65 Z126 65)⟩,⟨(R Z988 u87 87),(R Z5009 u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1636,(R (R Z5585 u87 87) u124 124),Z1636,Z1636⟩,⟨(R u49 Z2527 49),Z6797,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3842,Z7531,(R (R Z296 u86 86) u102 102)⟩,⟨Z1110,(R Z5147 u78 78),Z1110,Z1110⟩,⟨Z1887,(R Z5823 u102 102),Z1887,Z1887⟩,⟨(R u113 Z2726 113),Z6933,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z429,(R Z4560 u102 102),Z7699,Z429⟩,⟨(R u90 Z1338 90),(R (R Z5294 u56 56) u120 120),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2155,(R Z6132 u92 92),Z2155,Z2155⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7025,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4845 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1507,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1507,Z1507⟩,⟨(R u109 Z2315 109),Z6460,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3412,Z7258,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R Z7313 u16 16),(R u65 Z21 65)⟩,⟨Z809,(R Z4902 u124 124),Z809,Z809⟩,⟨(R u126 (R u90 Z1552 90) 126),(R (R Z5491 u86 86) u124 124),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6680,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z178,Z3682,Z7414,Z178⟩,⟨Z1008,(R (R Z5043 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1731,(R Z5706 u124 124),Z1731,Z1731⟩,⟨(R u49 Z2586 49),(R Z6839 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4036 u56 56) u120 120),(R Z7588 u92 92),(R Z352 u87 87)⟩,⟨Z1161,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1161,Z1161⟩,⟨Z1996,(R (R (R Z5857 u56 56) u120 120) u124 124),Z1996,Z1996⟩,⟨(R (R Z2836 u87 87) u120 120),Z6962,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4712 u56 56) u120 120) u124 124),Z7783,(R u43 Z516 43)⟩,⟨Z1371,(R Z5328 u87 87),Z1371,Z1371⟩,⟨(R u107 Z2226 107),(R Z6272 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3211,Z7090,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R Z7330 u16 16),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4942,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1586,(R Z5532 u87 87),Z1586,Z1586⟩,⟨(R Z2485 u128 128),Z6739,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R Z7445 u92 92),(R u1 Z200 1)⟩,⟨(R Z1041 u92 92),(R (R Z5074 u78 78) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u107 Z1815 107),Z5738,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2649 u56 56),Z6872,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z380,(R (R Z4240 u56 56) u120 120),Z7608,Z380⟩,⟨Z1209,(R Z5225 u87 87),Z1209,Z1209⟩,⟨Z2049,Z6000,Z2049,Z2049⟩,⟨(R u126 (R u90 Z2979 90) 126),Z6980,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z579,(R Z4758 u78 78),Z579,Z579⟩,⟨Z1422,Z5372,Z1422,Z1422⟩,⟨(R u43 Z2243 43),Z6340,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3318,Z7140,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3586,(R (R Z7354 u16 16) u92 92),(R u65 Z70 65)⟩,⟨Z941,(R (R (R Z4975 u56 56) u87 87) u120 120),Z941,Z941⟩,⟨Z1614,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1614,Z1614⟩,⟨(R u113 Z2512 113),(R Z6776 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z256,Z3797,Z7489,Z256⟩,⟨Z1098,(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),Z1098,Z1098⟩,⟨Z1858,(R (R Z5775 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2692 49),(R Z6920 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z396,(R (R Z4499 u56 56) u120 120),Z7655,Z396⟩,⟨(R (R Z1253 u86 86) u120 120),Z5268,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R (R Z2098 u102 102) u120 120),Z6068,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R u64 Z3053 64),Z7004,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4809 u56 56) u86 86) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1487,(R (R Z5419 u86 86) u87 87),Z1487,Z1487⟩,⟨(R u45 Z2297 45),Z6420,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3375,(R Z7186 u16 16),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R Z7380 u16 16),Z141⟩,⟨Z992,Z5015,Z992,Z992⟩,⟨(R Z1646 u16 16),(R Z5660 u124 124),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2531 49),Z6807,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,Z3848,Z7535,Z300⟩,⟨Z1114,(R (R Z5166 u78 78) u102 102),Z1114,Z1114⟩,⟨(R u45 Z1892 45),(R (R (R Z5828 u56 56) u102 102) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6937,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z455,(R (R Z4576 u56 56) u120 120),Z7706,Z455⟩,⟨(R u90 Z1342 90),(R (R Z5299 u56 56) u120 120),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2176,Z6152,Z2176,Z2176⟩,⟨(R u109 Z3145 109),(R Z7037 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4855 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1514,(R (R Z5456 u86 86) u102 102),Z1514,Z1514⟩,⟨(R u109 Z2321 109),(R Z6534 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3432,(R Z7295 u16 16),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R Z7317 u16 16),(R u65 Z25 65)⟩,⟨Z813,(R (R Z4913 u78 78) u102 102),Z813,Z813⟩,⟨Z1574,(R Z5498 u86 86),Z1574,Z1574⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z185,Z3707,Z7419,Z185⟩,⟨Z1019,Z5050,Z1019,Z1019⟩,⟨Z1754,Z5712,Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R Z6846 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z357,(R (R Z4106 u56 56) u120 120),(R Z7593 u92 92),Z357⟩,⟨Z1165,Z5197,Z1165,Z1165⟩,⟨Z2018,(R (R (R Z5870 u56 56) u120 120) u124 124),Z2018,Z2018⟩,⟨Z2893,Z6966,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z531 43),Z4735,Z7789,(R u43 Z531 43)⟩,⟨Z1386,(R (R (R Z5336 u56 56) u87 87) u120 120),Z1386,Z1386⟩,⟨(R u107 Z2230 107),Z6296,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3252,Z7102,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R Z7336 u16 16),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4948 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1590,(R (R Z5539 u87 87) u124 124),Z1590,Z1590⟩,⟨(R u49 Z2493 49),Z6758,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,Z7453,(R u65 Z221 65)⟩,⟨Z1063,(R (R Z5085 u78 78) u124 124),Z1063,Z1063⟩,⟨(R u107 Z1828 107),(R (R Z5743 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2653 u56 56),Z6892,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z384,(R Z4352 u86 86),Z7615,Z384⟩,⟨Z1218,(R Z5234 u87 87),Z1218,Z1218⟩,⟨Z2054,Z6020,Z2054,Z2054⟩,⟨(R u43 Z3005 43),Z6987,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z588 u16 16),Z4768,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1432,(R Z5382 u102 102),Z1432,Z1432⟩,⟨(R u43 Z2248 43),(R Z6364 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3322,Z7167,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3598,(R (R Z7358 u16 16) u92 92),(R u1 Z90 1)⟩,⟨Z960,Z4992,Z960,Z960⟩,⟨(R Z1623 u87 87),(R (R (R Z5573 u56 56) u87 87) u120 120),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2517 113),Z6781,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z263,Z3811,(R Z7502 u92 92),Z263⟩,⟨Z1102,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1102,Z1102⟩,⟨Z1875,(R (R Z5785 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u113 Z2708 113),(R Z6924 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z400,Z4516,Z7663,Z400⟩,⟨(R Z1276 u26 26),Z5276,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2102,Z6092,Z2102,Z2102⟩,⟨Z3067,Z7009,Z3067,Z3067⟩⟩,⟨⟨(R u109 Z660 109),(R Z4816 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1493,(R (R (R (R Z5427 u56 56) u86 86) u87 87) u120 120),Z1493,Z1493⟩,⟨(R u45 Z2306 45),Z6432,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3384,(R Z7217 u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z159,Z3641,(R Z7388 u16 16),Z159⟩,⟨Z996,Z5023,Z996,Z996⟩,⟨Z1665,(R (R Z5668 u56 56) u120 120),Z1665,Z1665⟩,⟨(R u113 Z2551 113),Z6811,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z320,Z3859,Z7567,Z320⟩,⟨Z1149,(R (R Z5171 u78 78) u102 102),Z1149,Z1149⟩,⟨(R Z1939 u102 102),(R (R Z5836 u102 102) u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R Z2760 u56 56) u62 62),Z6942,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z472,(R (R (R Z4636 u56 56) u102 102) u120 120),(R Z7735 u92 92),Z472⟩,⟨(R u90 Z1352 90),(R Z5304 u124 124),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2201,(R Z6233 u16 16),Z2201,Z2201⟩,⟨(R u126 Z3189 126),(R Z7055 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z750,(R (R Z4864 u56 56) u120 120),Z750,Z750⟩,⟨Z1518,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1518,Z1518⟩,⟨(R u109 Z2325 109),(R Z6552 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3451,(R Z7299 u16 16),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R Z7304 u16 16),(R u1 Z8 1)⟩,⟨Z767,(R (R Z4880 u102 102) u124 124),Z767,Z767⟩,⟨Z1533,(R Z5472 u86 86),Z1533,Z1533⟩,⟨(R u45 Z2330 45),Z6584,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z165,Z3656,(R Z7401 u92 92),Z165⟩,⟨Z1001,(R (R Z5033 u102 102) u124 124),Z1001,Z1001⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5684 u102 102) u124 124),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2556 113),(R Z6819 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z331,Z3868,Z7574,Z331⟩,⟨Z1154,(R Z5178 u78 78),Z1154,Z1154⟩,⟨Z1959,(R (R Z5843 u56 56) u120 120),Z1959,Z1959⟩,⟨Z2807,(R Z6949 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R Z485 u26 26),Z4692,Z7771,(R Z485 u26 26)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R Z5313 u86 86) u87 87),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2211 43),(R Z6241 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u126 Z3204 126),(R Z7066 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R Z7323 u16 16),(R u65 Z30 65)⟩,⟨(R Z824 u78 78),(R Z4922 u86 86),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1579,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1579,Z1579⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6720,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z190,Z3716,Z7429,Z190⟩,⟨Z1028,(R (R Z5059 u78 78) u87 87),Z1028,Z1028⟩,⟨(R Z1779 u102 102),(R Z5722 u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2613 113),Z6852,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z366,(R Z4150 u78 78),Z7600,Z366⟩,⟨Z1172,(R Z5211 u86 86),Z1172,Z1172⟩,⟨Z2032,Z5972,Z2032,Z2032⟩,⟨Z2949,(R Z6972 u92 92),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4747 u56 56) u120 120),Z7804,(R u107 Z551 107)⟩,⟨(R Z1409 u92 92),(R (R Z5359 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2236 107),(R Z6312 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3262 u128 128),Z7119,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3560,(R (R Z7343 u16 16) u92 92),(R u65 Z63 65)⟩,⟨Z906,(R Z4960 u86 86),Z906,Z906⟩,⟨Z1601,(R (R Z5551 u87 87) u102 102),Z1601,Z1601⟩,⟨(R u49 Z2505 49),(R Z6768 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7458,(R u65 Z232 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R (R (R Z5094 u78 78) u86 86) u102 102),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1847,(R Z5753 u102 102),Z1847,Z1847⟩,⟨(R (R Z2676 u120 120) u124 124),Z6908,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z389,(R (R (R Z4408 u56 56) u87 87) u120 120),(R Z7643 u92 92),Z389⟩,⟨(R Z1227 u56 56),Z5257,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2064,Z6044,Z2064,Z2064⟩,⟨(R u43 Z3018 43),(R Z6995 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4791 u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1437 u26 26),(R (R Z5404 u56 56) u120 120),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u107 Z2269 107),Z6404,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3328,(R Z7177 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R Z7365 u16 16),(R u1 Z104 1)⟩,⟨(R Z984 u87 87),Z5003,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1630,(R Z5580 u87 87),Z1630,Z1630⟩,⟨(R u49 Z2524 49),Z6789,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z273,Z3823,Z7513,Z273⟩,⟨Z1107,(R Z5143 u78 78),Z1107,Z1107⟩,⟨Z1884,(R (R (R Z5811 u56 56) u120 120) u124 124),Z1884,Z1884⟩,⟨(R u113 Z2719 113),(R Z6929 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,Z4552,Z7682,Z406⟩,⟨(R u90 Z1286 90),(R (R Z5289 u102 102) u124 124),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6120,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u45 Z3121 45),Z7017,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z692 u16 16),Z4838,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1500,(R Z5445 u86 86),Z1500,Z1500⟩,⟨(R u45 Z2312 45),Z6442,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3395,Z7229,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R Z7309 u16 16),(R u1 Z18 1)⟩,⟨Z775,Z4897,Z775,Z775⟩,⟨(R (R Z1545 u26 26) u62 62),(R (R (R Z5485 u86 86) u102 102) u124 124),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u45 Z2336 45),Z6620,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z175,Z3674,Z7411,Z175⟩,⟨Z1005,(R Z5039 u124 124),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5701,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2576 49),Z6824,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3884,Z7580,(R Z349 u87 87)⟩,⟨Z1158,(R (R Z5184 u78 78) u124 124),Z1158,Z1158⟩,⟨Z1966,(R (R Z5853 u56 56) u120 120),Z1966,Z1966⟩,⟨Z2827,Z6959,Z2827,Z2827⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4709 u56 56) u120 120) u124 124),Z7777,(R u90 Z505 90)⟩,⟨Z1362,(R (R Z5319 u86 86) u102 102),Z1362,Z1362⟩,⟨(R u43 Z2223 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z7085 u92 92),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3519,(R Z7327 u16 16),Z35⟩,⟨(R Z829 u78 78),Z4936,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1583,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1583,Z1583⟩,⟨(R Z2482 u128 128),Z6724,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z194,Z3722,Z7435,Z194⟩,⟨(R Z1037 u92 92),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1784,(R (R Z5734 u56 56) u120 120),Z1784,Z1784⟩,⟨Z2626,Z6869,Z2626,Z2626⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4174 u56 56) u78 78) u120 120),Z7605,(R Z375 u16 16)⟩,⟨Z1204,(R Z5221 u86 86),Z1204,Z1204⟩,⟨Z2046,Z5984,Z2046,Z2046⟩,⟨(R (R Z2971 u26 26) u62 62),Z6977,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z565,(R Z4752 u78 78),Z565,Z565⟩,⟨Z1419,Z5368,Z1419,Z1419⟩,⟨(R u107 Z2240 107),Z6328,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3274 64),Z7137,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,(R Z7348 u16 16),(R u65 Z67 65)⟩,⟨(R u90 Z924 90),(R Z4967 u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1608,(R (R (R (R Z5562 u56 56) u87 87) u102 102) u120 120),Z1608,Z1608⟩,⟨(R u113 Z2509 113),(R Z6773 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3793,Z7464,Z244⟩,⟨(R Z1094 u87 87),(R (R Z5103 u78 78) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1853,(R (R (R Z5764 u56 56) u102 102) u120 120),Z1853,Z1853⟩,⟨Z2681,(R Z6917 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z393,Z4496,Z7652,Z393⟩,⟨(R (R (R Z1250 u86 86) u87 87) u120 120),(R (R Z5264 u56 56) u120 120),(R (R (R Z1250 u86 86) u87 87) u120 120),(R (R (R Z1250 u86 86) u87 87) u120 120)⟩,⟨Z2084,Z6056,Z2084,Z2084⟩,⟨(R u107 Z3044 107),Z7001,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4802 u86 86),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1468,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1468,Z1468⟩,⟨(R u107 Z2275 107),Z6414,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3353,(R Z7182 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R Z7377 u16 16),(R u65 Z128 65)⟩,⟨Z989,Z5011,Z989,Z989⟩,⟨(R u64 Z1638 64),Z5653,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2528 49),Z6800,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z3843,Z7532,(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1111,(R (R Z5149 u78 78) u102 102),Z1111,Z1111⟩,⟨Z1888,(R (R (R Z5824 u56 56) u102 102) u120 120),Z1888,Z1888⟩,⟨Z2731,Z6934,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z4568,Z7700,(R u65 Z434 65)⟩,⟨(R u90 Z1339 90),(R Z5295 u124 124),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2170,Z6136,Z2170,Z2170⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7027,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z696,(R Z4846 u124 124),Z696,Z696⟩,⟨Z1509,(R (R Z5451 u86 86) u124 124),Z1509,Z1509⟩,⟨(R u109 Z2316 109),Z6464,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3413,Z7261,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7314 u16 16),(R u65 Z22 65)⟩,⟨Z810,(R Z4905 u78 78),Z810,Z810⟩,⟨(R u126 (R u90 Z1558 90) 126),(R Z5494 u86 86),(R u126 (R u90 Z1558 90) 126),(R u126 (R u90 Z1558 90) 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6682,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z181,Z3683,Z7415,Z181⟩,⟨Z1009,(R Z5044 u124 124),Z1009,Z1009⟩,⟨Z1742,Z5708,Z1742,Z1742⟩,⟨(R u49 Z2587 49),(R Z6840 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z353,Z4048,(R Z7589 u92 92),Z353⟩,⟨Z1162,(R (R Z5191 u78 78) u124 124),Z1162,Z1162⟩,⟨Z2003,(R (R Z5859 u56 56) u120 120),Z2003,Z2003⟩,⟨(R (R Z2837 u87 87) u120 120),Z6963,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4720 u56 56) u120 120),Z7784,(R u43 Z519 43)⟩,⟨Z1383,(R Z5329 u87 87),Z1383,Z1383⟩,⟨(R u107 Z2227 107),(R Z6276 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3213 64),Z7091,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R Z7332 u16 16),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4943,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1587,(R Z5535 u87 87),Z1587,Z1587⟩,⟨(R Z2486 u128 128),Z6742,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u1 Z201 1),Z3737,(R Z7448 u92 92),(R u1 Z201 1)⟩,⟨Z1044,(R Z5078 u78 78),Z1044,Z1044⟩,⟨(R u107 Z1818 107),(R (R Z5739 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2650 u56 56),(R Z6885 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z381,(R Z4332 u86 86),Z7610,Z381⟩,⟨Z1212,(R Z5230 u87 87),Z1212,Z1212⟩,⟨Z2050,Z6006,Z2050,Z2050⟩,⟨(R u126 Z2989 126),(R Z6982 u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z581,(R Z4761 u78 78),Z581,Z581⟩,⟨Z1423,Z5375,Z1423,Z1423⟩,⟨(R u43 Z2244 43),Z6350,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3319,Z7141,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R (R Z7355 u16 16) u92 92),(R u65 Z71 65)⟩,⟨Z957,(R (R Z4976 u87 87) u124 124),Z957,Z957⟩,⟨Z1617,(R (R Z5569 u87 87) u124 124),Z1617,Z1617⟩,⟨(R u113 Z2513 113),(R Z6777 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z258,Z3799,Z7492,Z258⟩,⟨Z1099,(R (R (R Z5112 u78 78) u87 87) u124 124),Z1099,Z1099⟩,⟨Z1859,(R Z5776 u124 124),Z1859,Z1859⟩,⟨(R u49 Z2693 49),(R Z6921 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z397,(R (R Z4500 u56 56) u120 120),Z7656,Z397⟩,⟨Z1254,(R Z5269 u102 102),Z1254,Z1254⟩,⟨(R (R Z2099 u102 102) u120 120),Z6072,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨Z3061,Z7005,Z3061,Z3061⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4810 u86 86) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1488,(R (R Z5420 u86 86) u87 87),Z1488,Z1488⟩,⟨(R u45 Z2299 45),Z6422,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3378,Z7193,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z146,Z3635,(R Z7381 u16 16),Z146⟩,⟨Z993,(R (R Z5017 u56 56) u120 120),Z993,Z993⟩,⟨Z1653,Z5662,Z1653,Z1653⟩,⟨(R u49 Z2532 49),(R Z6808 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z308,Z3849,Z7536,Z308⟩,⟨Z1115,(R (R Z5167 u78 78) u102 102),Z1115,Z1115⟩,⟨(R u45 Z1905 45),(R (R Z5829 u102 102) u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2757 u56 56),Z6938,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z459,(R Z4580 u124 124),Z7719,Z459⟩,⟨(R u90 Z1343 90),(R Z5300 u124 124),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2177,Z6156,Z2177,Z2177⟩,⟨(R u109 Z3147 109),Z7041,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4856 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1515,(R Z5457 u86 86),Z1515,Z1515⟩,⟨(R u109 Z2322 109),(R Z6536 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,(R Z7296 u16 16),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R Z7318 u16 16),(R u65 Z26 65)⟩,⟨Z820,(R Z4916 u78 78),Z820,Z820⟩,⟨Z1575,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6716,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z186,Z3708,Z7421,Z186⟩,⟨Z1021,(R (R (R Z5051 u56 56) u120 120) u124 124),Z1021,Z1021⟩,⟨Z1755,(R (R Z5713 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z6848,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z359,(R (R Z4108 u56 56) u120 120),(R Z7595 u92 92),Z359⟩,⟨Z1166,(R (R Z5204 u56 56) u120 120),Z1166,Z1166⟩,⟨Z2020,Z5903,Z2020,Z2020⟩,⟨(R u49 Z2902 49),Z6967,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z542 107),Z4740,Z7791,(R u107 Z542 107)⟩,⟨Z1397,(R (R Z5337 u87 87) u124 124),Z1397,Z1397⟩,⟨(R u107 Z2232 107),Z6298,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3255,(R Z7108 u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R Z7337 u16 16),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4949 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,(R Z5541 u87 87),Z1591,Z1591⟩,⟨(R u49 Z2495 49),(R Z6764 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,Z7454,(R u65 Z225 65)⟩,⟨Z1064,(R Z5087 u78 78),Z1064,Z1064⟩,⟨Z1837,(R Z5744 u124 124),Z1837,Z1837⟩,⟨(R Z2654 u56 56),Z6898,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z385,(R (R (R Z4354 u56 56) u86 86) u120 120),Z7618,Z385⟩,⟨Z1222,Z5247,Z1222,Z1222⟩,⟨Z2056,Z6032,Z2056,Z2056⟩,⟨(R u43 Z3009 43),Z6988,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z589,Z4773,Z589,Z589⟩,⟨Z1433,(R (R Z5386 u56 56) u120 120),Z1433,Z1433⟩,⟨(R u43 Z2249 43),Z6368,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3324,(R Z7173 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3601,(R (R Z7360 u16 16) u92 92),(R u1 Z91 1)⟩,⟨Z962,(R (R Z4998 u56 56) u120 120),Z962,Z962⟩,⟨(R Z1624 u87 87),(R (R Z5574 u87 87) u124 124),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2518 113),Z6784,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,Z3813,Z7503,Z267⟩,⟨Z1103,(R (R Z5135 u78 78) u124 124),Z1103,Z1103⟩,⟨Z1876,(R (R (R Z5792 u56 56) u102 102) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2712 113),(R Z6925 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z401,Z4536,Z7667,Z401⟩,⟨(R Z1278 u26 26),(R (R Z5281 u56 56) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6108 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z3070 64),Z7010,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4818 u87 87) u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1494,(R (R (R Z5428 u86 86) u87 87) u124 124),Z1494,Z1494⟩,⟨(R u45 Z2307 45),Z6434,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3385,Z7218,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z161,Z3649,(R Z7389 u16 16),Z161⟩,⟨Z997,(R (R Z5025 u56 56) u120 120),Z997,Z997⟩,⟨(R Z1672 u92 92),(R Z5669 u124 124),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2552 113),Z6812,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z321,Z3860,(R Z7568 u92 92),Z321⟩,⟨Z1150,(R Z5173 u78 78),Z1150,Z1150⟩,⟨Z1949,Z5838,Z1949,Z1949⟩,⟨(R (R (R Z2783 u86 86) u102 102) u120 120),Z6943,(R (R (R Z2783 u86 86) u102 102) u120 120),(R (R (R Z2783 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z477,(R Z4648 u102 102),(R Z7736 u92 92),Z477⟩,⟨(R u90 Z1353 90),Z5306,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2202,(R Z6234 u16 16),Z2202,Z2202⟩,⟨(R u126 Z3193 126),(R Z7056 u16 16),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z752,(R Z4865 u124 124),Z752,Z752⟩,⟨Z1519,(R (R Z5461 u86 86) u124 124),Z1519,Z1519⟩,⟨(R u109 Z2326 109),(R Z6560 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3452,(R Z7300 u16 16),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34638 ok34638)
