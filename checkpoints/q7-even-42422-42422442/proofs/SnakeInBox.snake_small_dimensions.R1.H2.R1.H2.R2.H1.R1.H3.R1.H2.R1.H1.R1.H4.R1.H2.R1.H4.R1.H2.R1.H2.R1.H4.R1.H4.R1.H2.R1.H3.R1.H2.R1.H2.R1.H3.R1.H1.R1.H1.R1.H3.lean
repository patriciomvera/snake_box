import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s25956 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 123708011454623) (lf 1008908577555300380) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047702576) (lf 7600977398250670227520) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 1098971778305130538) (lf 876647) (lf 876647))) (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416811) (lf 8264979101420431556638) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 116009215361044) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 7010609522600271380530) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842271574514024582) (lf 9371810759746200797200) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106114751733905) (lf 12214255660) (lf 106114751733905) (lf 106114751733905)) (node (lf 123709085573325) (lf 7674647250169005228040) (lf 123709085573325) (lf 123709085573325)) (lf 8121147497)) (node (node (lf 3691192343) (lf 112160387203096) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 1144019866924613684) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288921) (lf 7674692288364302270476) (lf 6510288921) (lf 6510288921)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 15302197380) (lf 954875276826345500) (lf 15302197380) (lf 15302197380)) (node (lf 46734412161093) (lf 1008916275747618888) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1062963872007028816) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 139651063988276) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060943) (lf 1008893186003435550) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 950367284923760682) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307833233612) (lf 9003074060844199149628) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 79724190736521) (lf 864774695634042904) (lf 79724190736521) (lf 79724190736521)) (node (lf 133053390700723) (lf 112158239719468) (lf 133053390700723) (lf 133053390700723)) (node (lf 679955) (lf 6272532573176966791180) (lf 679955) (lf 679955)) (lf 16443613373)) (node (node (lf 1261056275853262856) (lf 819741997224149020) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 35738221912093) (lf 1144037459110920244) (lf 35738221912093) (lf 35738221912093)) (node (lf 680011) (lf 6936723447322287325198) (lf 680011) (lf 680011)) (lf 3391773))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663433) (lf 139646433427484) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 123159530176596) (lf 5302198343) (lf 5302198343)) (node (lf 7986864231) (lf 8781496947082539794470) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000833945388945089052676) (lf 783705503086903312) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458762415) (lf 102265856147496) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898083468) (lf 720652915320127496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1144045712696983726)) (node (node (lf 114910844690577) (lf 92369177608216) (lf 114910844690577) (lf 114910844690577)) (node (lf 11437512784544503480342) (lf 1144009971319865390) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9002984002601856041108) (lf 765699906978791436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1148555360443547838)) (node (node (lf 10671579275) (lf 105557411594268) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705591) (lf 113261912113206) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 1044923084413141012) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162411))) (node (node (node (lf 40134926082057) (lf 3309929) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 95668115193886) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 950340894631034892) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757233557544) (lf 8707746001783609655338) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 43433863667727) (lf 819734300642934800) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416622125) (lf 139649252048936) (lf 35737416622125) (lf 35737416622125)) (node (lf 8191291231262545068174) (lf 792721504474628104) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 64328208916533)) (node (node (lf 29139004497941) (lf 819738703118647320) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565331456152) (lf 9371900848231422787630) (lf 105565331456152) (lf 105565331456152)) (node (lf 1728711) (lf 6936741460621285212172) (lf 1728711) (lf 1728711)) (lf 3350935)) (node (node (lf 10551960982613777367054) (lf 102258474123292) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117023) (lf 112162668904506) (lf 140200686117023) (lf 140200686117023)) (node (lf 1040479) (lf 8560136008302017871892) (lf 1040479) (lf 1040479)) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 900825483422728220) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575585) (lf 8265096213702441074752) (lf 12953575585) (lf 12953575585)) (node (lf 1990885) (lf 936845490254381104) (lf 1990885) (lf 1990885))) (node (node (lf 7379454317793767399558) (lf 3359103) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538393350157) (lf 7527136360068471586846) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 93469226459178) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 7231979464182001549372) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898509) (lf 8265060158517142978576) (lf 44531361898509) (lf 44531361898509)) (node (lf 105564995911824) (lf 1008908577555300396) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085573265) (lf 8560136001704948105224) (lf 123709085573265) (lf 123709085573265)) (lf 8523833403)) (node (node (lf 3691175943) (lf 116558433779736) (lf 3691175943) (lf 3691175943)) (node (lf 9224227824150620029082) (lf 109959216431156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272277) (lf 8707718963693170966540) (lf 15101272277) (lf 15101272277)) (lf 3457297))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 1144026463994478620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 113263388508236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 6936741474914936373286) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476885643) (lf 12482723875) (lf 11476885643) (lf 11476885643)) (node (lf 34637770743823) (lf 11274649640) (lf 34637770743823) (lf 34637770743823)) (node (lf 130305886871693) (lf 1098994318964588586) (lf 130305886871693) (lf 130305886871693)) (lf 69826438094895)) (node (node (lf 88520417992841) (lf 83570937004056) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325524299827) (lf 1008922871206674476) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728659) (lf 720657313635139596) (lf 1728659) (lf 1728659)) (lf 137455329968316)) (node (node (lf 10805780629) (lf 927828389891653660) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 7379535399074901999670) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 6936768483318561112078) (lf 1007643) (lf 1007643)) (lf 3522845))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 11879653543) (lf 7600815249972386922526) (lf 11879653543) (lf 11879653543)) (node (lf 13490512007) (lf 139652204838996) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 7231916403891613597738) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 7084261372214724771856) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015105904783) (lf 864783495485456424) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028331806735) (lf 7674476113383164837896) (lf 61028331806735) (lf 61028331806735)) (lf 1990771)) (node (node (lf 7674638256168252850316) (lf 1143997876691894296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292327) (lf 9371765740242601426990) (lf 12819292327) (lf 12819292327)) (node (lf 974937) (lf 882793497290637324) (lf 974937) (lf 974937)) (lf 8523817057)) (node (node (lf 837756402512576650) (lf 360476) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638307647519) (lf 954863184614424630) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321693) (lf 7010510426915794632724) (lf 6510321693) (lf 6510321693)) (lf 3178801))) (node (node (node (lf 79791760605869320014209030) (lf 3244397) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 32438747488267) (lf 10603626526) (lf 32438747488267) (lf 32438747488267)) (node (lf 99135754527527676485861384) (lf 950356287794053132) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108541542568) (lf 7010564485504485965872) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 113809185431691) (lf 7084369458605781860368) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416622097) (lf 102258474123308) (lf 35737416622097) (lf 35737416622097)) (node (lf 1712209) (lf 6936723444023752441864) (lf 1712209) (lf 1712209)) (lf 16443547861)) (node (node (lf 83418980840616371454885892) (lf 7822257240352062128152) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638710399019) (lf 11677925422) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826967) (lf 9002776796880513089548) (lf 1826967) (lf 1826967)) (lf 3457287)) (node (node (lf 87421577519247) (lf 426012) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551866543) (lf 8265096210403906191418) (lf 140200551866543) (lf 140200551866543)) (node (lf 2089183) (lf 765703206855852070) (lf 2089183) (lf 2089183)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079184) (lf 12885426204) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953460897) (lf 123158187999296) (lf 12953460897) (lf 12953460897)) (node (lf 1892547) (lf 1098975076840013872) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3539327) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 864777997927317534) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 129756533358700) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 7674728343549600366652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 116557896908816) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439284424723) (lf 12885426220) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709085524113) (lf 8560145008904202862600) (lf 123709085524113) (lf 123709085524113)) (lf 2056379)) (node (node (lf 10671546515) (lf 1008889887468552216) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 112158239719476) (lf 1548349) (lf 1548349)) (node (lf 15101272217) (lf 8707908114877520871436) (lf 15101272217) (lf 15101272217)) (lf 3195157))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 14227767324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 13691191372) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 8707655927592038826022) (lf 15906676933) (lf 15906676933))) (node (node (lf 42332338626571) (lf 983107) (lf 42332338626571) (lf 42332338626571)) (node (lf 61027123585063) (lf 9371729708147047514152) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306155323533) (lf 1004410480854859824) (lf 130306155323533) (lf 130306155323533)) (lf 13503584176538181550126)) (node (node (lf 88520417976457) (lf 6862900447727854010392) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716799950764785684) (lf 123153356161068) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 102762089264516544363790356) (lf 6567707499954620760076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134156258083004)) (node (node (lf 7969714099905612644488) (lf 86869471903772) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823350956091) (lf 837769594302578742) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 7674692289463813898254) (lf 2056413) (lf 2056413)) (lf 3473695))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 1450153) (lf 837756396002181150) (lf 1450153) (lf 1450153)) (node (lf 44535120453701) (lf 1144037459111116896) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 7010564482205951082538) (lf 16577781927) (lf 16577781927))) (node (node (lf 112159850864778) (lf 92368640737296) (lf 112159850864778) (lf 112159850864778)) (node (lf 131403384938639) (lf 7822338313941447966760) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 6936615357632695353352) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880243)) (node (node (lf 82814444134824463330082835) (lf 783709906099617816) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 9371783754641110941742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 1098966279404814348) (lf 581655) (lf 581655)) (lf 3162371)) (node (node (lf 10478164998020038606868) (lf 819750793317302300) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115691405495) (lf 12214796342) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 8707628896098669903892) (lf 15101305045) (lf 15101305045)) (lf 3195187))) (node (node (node (lf 110511187370119) (lf 3178869) (lf 110511187370119) (lf 110511187370119)) (node (lf 129205167055019) (lf 7379517371482252951582) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107132035209) (lf 1004407179904008204) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925227) (lf 7674692308155511570480) (lf 1925227) (lf 1925227))) (node (node (lf 113810124972175) (lf 9371765723749927010320) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416572945) (lf 426028) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412361) (lf 7674611221371986198536) (lf 53331750412361) (lf 53331750412361)) (lf 8121147447)) (node (node (lf 954846693886673028) (lf 9371783742546483036184) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550665754) (lf 12214255668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002143725928598) (lf 7674638245168773726220) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3293449)) (node (node (lf 8191210140627843104910) (lf 900819985864507420) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551833759) (lf 123157785346106) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709622460577) (lf 792727003643379754) (lf 123709622460577) (lf 123709622460577)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 954873077803057180) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 112163608428616) (lf 1614019) (lf 1614019)) (node (lf 1089999768121016514) (lf 1062953976402378814) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 80396297311661228071944203) (lf 123158389325852) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 61026184060971) (lf 116558836432926) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 950356289807319082) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 8707800054874742849596) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389073414974177288) (lf 139647641436176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031319405306755432466) (lf 13422362668) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1008921229322158224) (lf 8707800026287440527368) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16846250171)) (node (node (lf 1261021641035644936) (lf 1143997876692516888) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33539064504365) (lf 14227767348) (lf 33539064504365) (lf 33539064504365)) (node (lf 761931) (lf 747685508603494414) (lf 761931) (lf 761931)) (lf 3473689))) (node (node (node (lf 1220741) (lf 3539287) (lf 1220741) (lf 1220741)) (node (lf 1035923583082487942) (lf 123153356161052) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8412634141899923931268) (lf 1008919574282502222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876165) (lf 7231970444888118886438) (lf 1876165) (lf 1876165))) (node (node (lf 24740957921293) (lf 7822104113566684741648) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403519221931) (lf 11274715176) (lf 131403519221931) (lf 131403519221931)) (node (lf 8117504253868195217548) (lf 950367286131720252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140203773452463)) (node (node (lf 114910844559501) (lf 86871619387416) (lf 114910844559501) (lf 114910844559501)) (node (lf 11437260579116744491030) (lf 139646433427500) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134704470204565) (lf 7674512144379207122956) (lf 134704470204565) (lf 134704470204565)) (lf 115457101795695841518534718)) (node (node (lf 1946378251) (lf 11274616860) (lf 1946378251) (lf 1946378251)) (node (lf 69823350956079) (lf 109963377180726) (lf 69823350956079) (lf 69823350956079)) (node (lf 1728667) (lf 792721505279934484) (lf 1728667) (lf 1728667)) (lf 3211559))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 13745036271621) (lf 13745036271621)) (node (lf 1908905) (lf 86869472018462) (lf 1908905) (lf 1908905)) (node (lf 57729259986953) (lf 950352988990685192) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500509225) (lf 7674692304856976687146) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25840603766799) (lf 1143993478645383184) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715651726) (lf 123156577386536) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967695) (lf 7674512142180183867400) (lf 131405666967695) (lf 131405666967695)) (lf 66528306159701)) (node (node (lf 12013756563) (lf 83570937200664) (lf 12013756563) (lf 12013756563)) (node (lf 12953395353) (lf 112161863598126) (lf 12953395353) (lf 12953395353)) (node (lf 1827033) (lf 7674593209172499939340) (lf 1827033) (lf 1827033)) (lf 3227907)) (node (node (lf 1302559) (lf 11677319196) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 105565599039546) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810645) (lf 7674638249566820237332) (lf 1810645) (lf 1810645)) (lf 3506485))) (node (node (node (lf 110511187370117) (lf 3424633) (lf 110511187370117) (lf 110511187370117)) (node (lf 128655344099466) (lf 819742001653530654) (lf 128655344099466) (lf 128655344099466)) (node (lf 8560262138234951729288) (lf 1044957718492545036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960523) (lf 8707718983484380266544) (lf 7449960523) (lf 7449960523))) (node (node (lf 7600770206283894702214) (lf 7527136352371890192400) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11215908654132547092496) (lf 900819985864507436) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 44535388905489) (lf 7674638242969750470664) (lf 44535388905489) (lf 44535388905489)) (lf 17114783987)) (node (node (lf 1237015) (lf 864774699392434200) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 102262634922036) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120901717) (lf 8560090967907697573900) (lf 8120901717) (lf 8120901717)) (lf 3195149)) (node (node (lf 106113677910169) (lf 12214255644) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 139650460008506) (lf 1581121) (lf 1581121)) (node (lf 1013431976714698912) (lf 882798996190953514) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473729))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 12482723868) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575613) (lf 112163071557696) (lf 12953575613) (lf 12953575613)) (node (lf 106994141370981130044981282) (lf 846773497706807344) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124898317) (lf 102265185058846) (lf 33538124898317) (lf 33538124898317)) (node (lf 5167996939) (lf 950352989795991572) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 8560136024794692288562) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 7822320286348798918672) (lf 1187857) (lf 1187857)) (node (lf 864788446912512144) (lf 100063611633708) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 114912858316945) (lf 7010609499510527197192) (lf 114912858316945) (lf 114912858316945)) (lf 8121131113)) (node (node (lf 3691175955) (lf 918817894920978456) (lf 3691175955) (lf 3691175955)) (node (lf 105015911276715) (lf 918844280247222324) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 8560136003903971360780) (lf 8120901705) (lf 8120901705)) (lf 3375377))) (node (node (node (lf 1409359877) (lf 3539279) (lf 1409359877) (lf 1409359877)) (node (lf 1867908) (lf 1008918473160097820) (lf 1867908) (lf 1867908)) (node (lf 46734143692805) (lf 13422755912) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852630117) (lf 1071984265401319528) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403045515) (lf 12214255651) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743847) (lf 10604183582) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114897932) (lf 950373881993625642) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 8707746012778725933118) (lf 1957999) (lf 1957999))) (node (node (lf 88520417992845) (lf 918817891967795224) (lf 88520417992845) (lf 88520417992845)) (node (lf 133053122240658) (lf 1144026463994478636) (lf 133053122240658) (lf 133053122240658)) (node (lf 1745107) (lf 6493893502061884063756) (lf 1745107) (lf 1745107)) (lf 16443482301)) (node (node (lf 1261056275853246472) (lf 864777994168942620) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 33538661785629) (lf 983092) (lf 33538661785629) (lf 33538661785629)) (node (lf 679963) (lf 6494019603950962294798) (lf 679963) (lf 679963)) (lf 3440925))) (node (node (node (lf 2617368583) (lf 3539291) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128487) (lf 6420223629252828135454) (lf 57727649128487) (lf 57727649128487)) (node (lf 98531217785703672605851654) (lf 1008922872817385556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 8707718977986822127654) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 864770297587531792) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 7527136365566029725736) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 6272523563778688778248) (lf 1695823) (lf 1695823)) (lf 1076488969238724782)) (node (node (lf 6493974569610265067656) (lf 1008889885857513496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819292339) (lf 8264961095818015064110) (lf 12819292339) (lf 12819292339)) (node (lf 9003002017000365523092) (lf 792721504743063564) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555359906676926)) (node (node (lf 12550660251) (lf 109955994976284) (lf 12550660251) (lf 12550660251)) (node (lf 34638576082975) (lf 927841586850152502) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810525) (lf 1062937482922655764) (lf 1810525) (lf 1810525)) (lf 3195179))) (node (node (node (lf 79790579942186610048679940) (lf 3342697) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 783713204634501150) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485877828) (lf 950350790235832332) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 8707908131370195288106) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81604190059559036492267526) (lf 9664102416) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189365777) (lf 1144006672785539112) (lf 26941189365777) (lf 26941189365777)) (node (lf 8781650092566125297806) (lf 846764700003172360) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13724918087124272316500)) (node (node (lf 46731190542357) (lf 9371765728147973521432) (lf 46731190542357) (lf 46731190542357)) (node (lf 12886278296) (lf 123156980039726) (lf 12886278296) (lf 12886278296)) (node (lf 2023635) (lf 7231889365801174908940) (lf 2023635) (lf 2023635)) (lf 3482023)) (node (node (lf 86441664369572064459407374) (lf 105557411659804) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911309471) (lf 918836586618650682) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 8707709960891962720276) (lf 778271) (lf 778271)) (lf 3506487)))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1138821) (lf 1138821)) (node (lf 864779649745617040) (lf 918839882200645660) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691323553) (lf 116561118134336) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876163) (lf 1044931881311469616) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793767399556) (lf 3383707) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59927477755949) (lf 7600923336363444011038) (lf 59927477755949) (lf 59927477755949)) (node (lf 15772278987) (lf 116009886548010) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 7674701321951836094524) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854089) (lf 112159850332176) (lf 26939175854089) (lf 26939175854089)) (node (lf 32439284441139) (lf 12482723884) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085556937) (lf 8707709954294892953608) (lf 123709085556937) (lf 123709085556937)) (lf 2089211)) (node (node (lf 10671562903) (lf 954846691940007960) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150619963546) (lf 1144024264971190324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368585) (lf 7674728317161321299980) (lf 14564368585) (lf 14564368585)) (lf 3522833))) (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 954876376337989660) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115943859833552900) (lf 116561923440716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 8707628905994274553894) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 15033983072) (lf 13624500363) (lf 13624500363)) (node (lf 61027123585067) (lf 6862972514117985091624) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306155323589) (lf 950362887279837232) (lf 130306155323589) (lf 130306155323589)) (lf 13503584176538450182190)) (node (node (lf 97317584773263) (lf 1143997876691763224) (lf 97317584773263) (lf 97317584773263)) (node (lf 64324987412501) (lf 14227767340) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 6124985642184786214924) (lf 1744981) (lf 1744981)) (lf 137455329837244)) (node (node (lf 10268876937) (lf 954849988058529820) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244535) (lf 7822257256844736544822) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 7674638246268285353998) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3440993) (lf 11208302727) (lf 11208302727)) (node (lf 1384615) (lf 92369580261406) (lf 1384615) (lf 1384615)) (node (lf 13893165191) (lf 1144030862041350228) (lf 13893165191) (lf 13893165191)) (node (lf 16577847527) (lf 8560081977201117233194) (lf 16577847527) (lf 16577847527))) (node (node (lf 79174300680324) (lf 86871082516496) (lf 79174300680324) (lf 79174300680324)) (node (lf 131404458746027) (lf 9371810772940340330536) (lf 131404458746027) (lf 131404458746027)) (node (lf 100949364644900102929465414) (lf 8707493781512778776584) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852679219)) (node (node (lf 7674638256168252850312) (lf 6715398552731947221016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292311) (lf 8264979110216524578862) (lf 12819292311) (lf 12819292311)) (node (lf 729111) (lf 1044923083876270092) (lf 729111) (lf 729111)) (lf 8523817025)) (node (node (lf 33537050976269) (lf 8053424156) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216672815) (lf 9371900852629469298742) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 8707610881700160389140) (lf 6241820749) (lf 6241820749)) (lf 3211569))) (node (node (node (lf 79791760605869320014209028) (lf 3162479) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 90067113590792198824411146) (lf 86869472083998) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 950357387305697292) (lf 114912455614661) (lf 114912455614661)) (node (lf 1049465172316979368) (lf 8707664940288851722288) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365063) (lf 7822239221555506102288) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605737) (lf 109955995041836) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 7674593206973476683784) (lf 44535523156041) (lf 44535523156041)) (lf 134706416615636)) (node (node (lf 117108257235091) (lf 8264979098121896673304) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115755) (lf 139649654702126) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 6567833600744187363340) (lf 2023623) (lf 2023623)) (lf 3178761)) (node (node (lf 105014032031887) (lf 8053489692) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551866527) (lf 116560715481146) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826975) (lf 792724804620124198) (lf 1826975) (lf 1826975)) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 1008911880453030032) (lf 105561169854492) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 869299194305052832) (lf 12885884992) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1990891) (lf 936852087324147772) (lf 1990891) (lf 1990891))) (node (node (lf 1812062219) (lf 83570937061400) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349415) (lf 109961766567966) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551710789) (lf 130852622024787) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 8560172059089269456956) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 9371900831738748370960) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225610002451) (lf 918844280247222316) (lf 63225610002451) (lf 63225610002451)) (node (lf 1008921229322191048) (lf 8707718961494147710984) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114816755)) (node (node (lf 10671546503) (lf 9371954879332323426328) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026805) (lf 13825065012) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564270233) (lf 9003056020057410568204) (lf 14564270233) (lf 14564270233)) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 100617059377319) (lf 116556286296092) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377247941) (lf 139651667968076) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941733) (lf 6936777503711955402790) (lf 1941733) (lf 1941733))) (node (node (lf 24740957888523) (lf 1597560) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049777679) (lf 900812289283096616) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 1044951123838697520) (lf 121509793800333) (lf 121509793800333)) (lf 140203773485263)) (node (node (lf 114908697043081) (lf 7084261376612771282968) (lf 114908697043081) (lf 114908697043081)) (node (lf 1387172460931489812) (lf 1144037459110920236) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 102762974726248130400632852) (lf 6936642381429482881036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089087)) (node (node (lf 1269787) (lf 1144001175226662940) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 9371783759039157452854) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810587) (lf 8560136005003482988558) (lf 1810587) (lf 1810587)) (lf 3490079))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 11879653513) (lf 954849988058644510) (lf 11879653513) (lf 11879653513)) (node (lf 57729259987013) (lf 17046683768) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 8707664936990316838954) (lf 15503777959) (lf 15503777959))) (node (node (lf 112159649513604) (lf 819734300642869264) (lf 112159649513604) (lf 112159649513604)) (node (lf 131404458745999) (lf 112161460944936) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967755) (lf 7674485120582419595272) (lf 131405666967755) (lf 131405666967755)) (lf 16846315699)) (node (node (lf 10403094675) (lf 864774695634239512) (lf 10403094675) (lf 10403094675)) (node (lf 12953510057) (lf 7600923345159537033262) (lf 12953510057) (lf 12953510057)) (node (lf 974871) (lf 6272640659568023879692) (lf 974871) (lf 974871)) (lf 3187075)) (node (node (lf 10478164998020038606860) (lf 837765192095219740) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115691405487) (lf 139650191573046) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305037) (lf 6936768486617095995412) (lf 15101305037) (lf 15101305037)) (lf 3375413))) (node (node (node (lf 84122371432581) (lf 3252619) (lf 84122371432581) (lf 84122371432581)) (node (lf 102266259726474) (lf 7822239229252087496734) (lf 102266259726474) (lf 102266259726474)) (node (lf 8560262142083443769540) (lf 950367282910494732) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 8560136023695180660784) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 7084387473004291375120) (lf 96217938911367) (lf 96217938911367)) (node (lf 11215908654132681343016) (lf 8053489708) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 44535523123217) (lf 8560054936911655288840) (lf 44535523123217) (lf 44535523123217)) (lf 7986896951)) (node (node (lf 116558434312338) (lf 7527136356769936703512) (lf 116558434312338) (lf 116558434312338)) (node (lf 94905178124558541550600218) (lf 100063611633716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 8560081960708442816524) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 8191210140627843072142) (lf 918834384642424860) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551768223) (lf 1008908579166224442) (lf 140200551768223) (lf 140200551768223)) (node (lf 1013431976714764496) (lf 801734202898137130) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 1597587) (lf 1597587)) (node (lf 15369314437) (lf 13422362652) (lf 15369314437) (lf 15369314437)) (node (lf 1630403) (lf 113263120072776) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1071961175657136190) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 1597468) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 954849990474891294) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551661581) (lf 950357389318963242) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 8707908141265799938108) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389090457605750796) (lf 1143993478646005776) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92487031319406406267060242) (lf 109959216431148) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1008921229187940496) (lf 8781587002582412951560) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16846332141)) (node (node (lf 10330573011789929414664) (lf 86864371630108) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064504349) (lf 116556286296116) (lf 33539064504349) (lf 33539064504349)) (node (lf 1007709) (lf 792721504877281294) (lf 1007709) (lf 1007709)) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981128999046) (lf 1144037459110920220) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8412670170696942895236) (lf 13825409102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 7674692302657953431590) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 83572547584016) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155303) (lf 100066832859176) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 1044951124644003900) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 131407143362735)) (node (node (lf 97317584773257) (lf 711652312061558808) (lf 97317584773257) (lf 97317584773257)) (node (lf 11437512784544503578662) (lf 1008901980485484590) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834406084) (lf 8559955859918876213260) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204578824383)) (node (node (lf 3959660571) (lf 92367030124572) (lf 3959660571) (lf 3959660571)) (node (lf 69823350956063) (lf 900819989085880374) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 801728704534691860) (lf 2056395) (lf 2056395)) (lf 3227943))) (node (node (node (lf 22541666230281) (lf 3342691) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749897) (lf 1144001175226777630) (lf 15637749897) (lf 15637749897)) (node (lf 57729796874309) (lf 950356287525617672) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196222757368004648) (lf 8560136020396645777450) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 43432789811215) (lf 7084333429808762830864) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715618958) (lf 1008898683561574440) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717255) (lf 8707529810309797806088) (lf 131405532717255) (lf 131405532717255)) (lf 64329148440629)) (node (node (lf 7748434236364146507923) (lf 1143997876691959832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886393000) (lf 113261375242286) (lf 12886393000) (lf 12886393000)) (node (lf 1777863) (lf 8707610877302113878028) (lf 1777863) (lf 1777863)) (lf 3252619)) (node (node (lf 10551960965571011592206) (lf 95665565057052) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117047) (lf 109963645616186) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810637) (lf 8560081965106489327636) (lf 1810637) (lf 1810637)) (lf 3522869))) (node (node (node (lf 110512261111941) (lf 3449251) (lf 110512261111941) (lf 110512261111941)) (node (lf 1053944579064422538) (lf 9371765731446508404766) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8560262142083443769480) (lf 1098994316951322636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 8707746005082144538672) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842263877932630150) (lf 7600923328666862616592) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106114751783081) (lf 918834384642424876) (lf 106114751783081) (lf 106114751783081)) (node (lf 53331750395921) (lf 8560081958509419560968) (lf 53331750395921) (lf 53331750395921)) (lf 17114783975)) (node (node (lf 1677910035) (lf 7822320290746845429784) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648939) (lf 1008911876090232884) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 8707664920497642422284) (lf 5973385241) (lf 5973385241)) (lf 3244301)) (node (node (lf 123705863954585) (lf 100063611633692) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356260913) (lf 1144016568390189114) (lf 35738356260913) (lf 35738356260913)) (node (lf 1013431976446263456) (lf 1044928582776586282) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506497))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 123705863905425) (lf 102262634922012) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421873) (lf 918839885153534016) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892581) (lf 855780696961564720) (lf 1892581) (lf 1892581))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723179) (lf 837756400163045406) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893214411) (lf 950356288330924052) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 8707709977384637136946) (lf 15906726059) (lf 15906726059))) (node (node (lf 9346855575561) (lf 109960827043856) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995961000) (lf 1144014369366392876) (lf 105564995961000) (lf 105564995961000)) (node (lf 123709085573321) (lf 7231970428395444469768) (lf 123709085573321) (lf 123709085573321)) (lf 13872496543863466164312)) (node (node (lf 2080563207) (lf 113259898847256) (lf 2080563207) (lf 2080563207)) (node (lf 105015911211163) (lf 954873077803057204) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973286937) (lf 8707709956493916209164) (lf 5973286937) (lf 5973286937)) (lf 3408145))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 13690830876) (lf 30239724216359) (lf 30239724216359)) (node (lf 46734412128261) (lf 139651399532616) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 6494019617145101828134) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 139648580960286) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323595) (lf 1044951123436044330) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076637231) (lf 8707908142365311565886) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 97316511015053) (lf 1008889885857382424) (lf 97316511015053) (lf 97316511015053)) (node (lf 133053390676114) (lf 13825065004) (lf 133053390676114) (lf 133053390676114)) (node (lf 1728707) (lf 6936615359831718608908) (lf 1728707) (lf 1728707)) (lf 15906611389)) (node (node (lf 10805780631) (lf 900806791724777500) (lf 10805780631) (lf 10805780631)) (node (lf 12953559227) (lf 17046683700) (lf 12953559227) (lf 12953559227)) (node (lf 1007691) (lf 6936741461720796839950) (lf 1007691) (lf 1007691)) (lf 3473693))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241161) (lf 7379454321087469649950) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 9371954912317672259668) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 6567833617236861780010) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136196747268) (lf 9663905808) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 96218744414351) (lf 8265006128515753967656) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806795) (lf 6493884492663606050824) (lf 61028331806795) (lf 61028331806795)) (lf 1144045712696787118)) (node (node (lf 7674566190327676371080) (lf 10200907800) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12282388647) (lf 100067235512366) (lf 12282388647) (lf 12282388647)) (node (lf 778329) (lf 846764700271607820) (lf 778329) (lf 778329)) (lf 1148553160883421374)) (node (node (lf 12550627475) (lf 116553870049308) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705583) (lf 8265096208204882935862) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321749) (lf 6494001592850987663380) (lf 6510321749) (lf 6510321749)) (lf 3244331))) (node (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 25841543503883) (lf 819741997224329246) (lf 25841543503883) (lf 25841543503883)) (node (lf 99135164195684672269221896) (lf 1004393985764278284) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108474212521) (lf 9003074050948594499626) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81605370723237347941498886) (lf 79172890689552) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737416622121) (lf 11677319212) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125265038) (lf 1044923083607834632) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13724918087124272316468)) (node (node (lf 46732801155093) (lf 7379535382582227583000) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 1008901982096457774) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 8560054939110678544396) (lf 1728663) (lf 1728663)) (lf 3514795)) (node (node (lf 88521357615247) (lf 113254932578332) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551866551) (lf 113262180548666) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843423) (lf 9002857866071852417044) (lf 1843423) (lf 1843423)) (lf 3522871)))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (node (lf 1008894837821472912) (lf 954868679756480540) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953559217) (lf 954868682172563520) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 1062946279820984368) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416781) (lf 7822284265248361283614) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893197963) (lf 104464342736958) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 8707718990081450033212) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898505) (lf 918813496874467344) (lf 44531361898505) (lf 44531361898505)) (node (lf 63225610018867) (lf 102262634922028) (lf 63225610018867) (lf 63225610018867)) (node (lf 114912724066449) (lf 8781496930589865377800) (lf 114912724066449) (lf 114912724066449)) (lf 2056435)) (node (node (lf 10268893319) (lf 9371900836136794882072) (lf 10268893319) (lf 10268893319)) (node (lf 9224218816401005428890) (lf 954875276826345524) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368537) (lf 8707745985290935238668) (lf 14564368537) (lf 14564368537)) (lf 3358995))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 13825064988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747322053) (lf 123158993305676) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908965) (lf 6567833615037838524454) (lf 1908965) (lf 1908965))) (node (node (lf 1155085) (lf 123158389522528) (lf 1155085) (lf 1155085)) (node (lf 61026049810447) (lf 95668786282536) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724033677) (lf 1004406082808283184) (lf 114912724033677) (lf 114912724033677)) (lf 13503516619794991923246)) (node (node (lf 114909770817679) (lf 6420178589958019465240) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325524299797) (lf 1144030862041055276) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327135043605) (lf 6272559594774731063308) (lf 64327135043605) (lf 64327135043605)) (lf 137454792966332)) (node (node (lf 10805780617) (lf 1008893184392282140) (lf 10805780617) (lf 10805780617)) (node (lf 35738356244527) (lf 8264979114614571089974) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810643) (lf 7010609502809062080526) (lf 1810643) (lf 1810643)) (lf 3408159))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 11342766217) (lf 86864908615710) (lf 11342766217) (lf 11342766217)) (node (lf 8486430125394151096454) (lf 15033368672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 8707655929791062081578) (lf 16040911047) (lf 16040911047))) (node (node (lf 918813498284261508) (lf 7084306408210998558736) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403384971407) (lf 7822320299542938452008) (lf 131403384971407) (lf 131403384971407)) (node (lf 100948774286038799349235726) (lf 720654014831771656) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577896691)) (node (node (lf 7674638256168252833928) (lf 6862972505321892069400) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16577454263) (lf 102266258800686) (lf 16577454263) (lf 16577454263)) (node (lf 680007) (lf 1062937482385784844) (lf 680007) (lf 680007)) (lf 8523620417)) (node (node (lf 10478020865789331144716) (lf 139646432804892) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823216672799) (lf 123157516910646) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820701) (lf 6494019607249497178132) (lf 6241820701) (lf 6241820701)) (lf 3244337))) (node (node (node (lf 84122371432583) (lf 3342703) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884532267570048622626) (lf 6863008537417445982238) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114912455598217) (lf 950362884863918092) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541313192) (lf 7010609521500759752752) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 113809185431687) (lf 100065222246416) (lf 113809185431687) (lf 113809185431687)) (node (lf 26941055115281) (lf 116553870114860) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412365) (lf 6494019600652427411464) (lf 53331750412365) (lf 53331750412365)) (lf 2023543)) (node (node (lf 117108257235077) (lf 102264782405656) (lf 117108257235077) (lf 117108257235077)) (node (lf 94902964506261946789871642) (lf 1144009971320422446) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1630359) (lf 6936768482219049484300) (lf 1630359) (lf 1630359)) (lf 3211529)) (node (node (lf 8191075032088930599054) (lf 139646432870428) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015642808479) (lf 954865383637680186) (lf 105015642808479) (lf 105015642808479)) (node (lf 1843297) (lf 846768000148668454) (lf 1843297) (lf 1843297)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 1144019866924613660) (lf 319523) (lf 319523)) (node (lf 565315) (lf 139650862661696) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1044938478381236284) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 83570937323544) (lf 2885804043) (lf 2885804043)) (node (lf 34637904994347) (lf 112160789856286) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162629) (lf 950352991003951142) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930564993069) (lf 8707746011679214305340) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 44533509398541) (lf 123154966773776) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031319406406334308386) (lf 954873077803057196) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 941365585509941392) (lf 7674728314962298044424) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114816747)) (node (node (lf 12282224791) (lf 10201530392) (lf 12282224791) (lf 12282224791)) (node (lf 35738222026797) (lf 113257751363636) (lf 35738222026797) (lf 35738222026797)) (node (lf 778333) (lf 9003074034455920082956) (lf 778333) (lf 778333)) (lf 3408153))) (node (node (node (lf 1155205) (lf 3424599) (lf 1155205) (lf 1155205)) (node (lf 819750800968704134) (lf 1144030862041055260) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8412670172896167502018) (lf 116562057658446) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 7010564480006927826982) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932939) (lf 17047249022) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524510375) (lf 918826688061014056) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 1044957720908464176) (lf 130305886822541) (lf 130305886822541)) (lf 140203773485231)) (node (node (lf 97317584773261) (lf 7822131139562495524888) (lf 97317584773261) (lf 97317584773261)) (node (lf 1499191) (lf 983084) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 7010429357724455305228) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8523833455)) (node (node (lf 2080612379) (lf 864783491727163420) (lf 2080612379) (lf 2080612379)) (node (lf 35738356211743) (lf 105565330604086) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 8707709957593427836942) (lf 1728715) (lf 1728715)) (lf 3522847))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637815465) (lf 1008893184392396830) (lf 15637815465) (lf 15637815465)) (node (lf 40136939708425) (lf 950336496316022792) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 7010609518202224869418) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112159850864772) (lf 9664036880) (lf 112159850864772) (lf 112159850864772)) (node (lf 7010555477762724118670) (lf 113260972589096) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300559) (lf 720657313366704136) (lf 114912858300559) (lf 114912858300559)) (lf 9224480056519836713138)) (node (node (lf 12013707411) (lf 1008889885857579032) (lf 12013707411) (lf 12013707411)) (node (lf 12953510041) (lf 105564793733166) (lf 12953510041) (lf 12953510041)) (node (lf 103367511432038938879508502) (lf 6494001588452941152268) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3195139)) (node (node (lf 85837127663780156267462668) (lf 954858784151683100) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115691405471) (lf 1144014369366933558) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843421) (lf 7010555462912068419604) (lf 1843421) (lf 1843421)) (lf 3391797))) (node (node (node (lf 92918464454789) (lf 3375481) (lf 92918464454789) (lf 92918464454789)) (node (lf 128655344124075) (lf 8264961087021922041886) (lf 128655344124075) (lf 128655344124075)) (node (lf 7969930299079227113608) (lf 1004410478438940684) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 8707709976285125509168) (lf 7315742763) (lf 7315742763))) (node (node (lf 113811198828687) (lf 102264245534736) (lf 113811198828687) (lf 113811198828687)) (node (lf 11215841098488869093392) (lf 139646432870444) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412305) (lf 8707628889501600137224) (lf 53331750412305) (lf 53331750412305)) (lf 8523800679)) (node (node (lf 116558232961156) (lf 7822284261949826400280) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559987) (lf 1008908577555300404) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288981) (lf 8707655913298387664908) (lf 6510288981) (lf 6510288981)) (lf 3457291)) (node (node (lf 8191210140077751713934) (lf 954863182198259740) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7084410014100092207262) (lf 9371954898024021098554) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8302034753247350751392) (lf 846770199171924010) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408193)))) (node (node (node (node (lf 873778601320824964) (lf 3408207) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1376388) (lf 109959216431132) (lf 1376388) (lf 1376388)) (node (lf 1663171) (lf 927851482454802504) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1044942876427747396) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403029131) (lf 1597492) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 9371900839435329765406) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 950362886877184042) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726093) (lf 8781695117560772362300) (lf 15906726093) (lf 15906726093))) (node (node (lf 10035389090457605750792) (lf 711652306021744664) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 133603213631667) (lf 1144024264971190316) (lf 133603213631667) (lf 133603213631667)) (node (lf 696403) (lf 9002947931467330224136) (lf 696403) (lf 696403)) (lf 16846332093)) (node (node (lf 1261056275853262868) (lf 783713199668314140) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 33539064438813) (lf 15033172020) (lf 33539064438813) (lf 33539064438813)) (node (lf 761883) (lf 846764700405825550) (lf 761883) (lf 761883)) (lf 3522841))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (node (lf 1035927981531652230) (lf 983068) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412670172895966150788) (lf 139651802185806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 8560136018197622521894) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217707533) (lf 684626316250775568) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221927) (lf 7379535391378320605224) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 5239505895649074839560) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203773255855)) (node (node (lf 114909770817673) (lf 9371657641756916432920) (lf 114909770817673) (lf 114909770817673)) (node (lf 11437512784544503578646) (lf 11677368366) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8117540287063797563540) (lf 8707529812508821061644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204310388927)) (node (node (lf 3959676955) (lf 3490021404) (lf 3959676955) (lf 3959676955)) (node (lf 34638576148527) (lf 112162400469046) (lf 34638576148527) (lf 34638576148527)) (node (lf 1663131) (lf 846764700808478740) (lf 1663131) (lf 1663131)) (lf 3309863))) (node (node (node (lf 40133852274697) (lf 3178857) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637815465) (lf 7084333437505344225310) (lf 15637815465) (lf 15637815465)) (node (lf 44535120437257) (lf 1004399483054063624) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 8707709972986590625834) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43433863553039) (lf 8264925050528321617936) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450033) (lf 9371954888128416448552) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 747685508200841224) (lf 131405532717199) (lf 131405532717199)) (lf 66528306045013)) (node (node (lf 1220629) (lf 8264961083723387158552) (lf 1220629) (lf 1220629)) (node (lf 12886392984) (lf 116559910174766) (lf 12886392984) (lf 12886392984)) (node (lf 2023641) (lf 6494019602851450667020) (lf 2023641) (lf 2023641)) (lf 3293443)) (node (node (lf 10551960982613777399830) (lf 1144009971319816220) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691307167) (lf 900822188109135930) (lf 106115691307167) (lf 106115691307167)) (node (lf 794719) (lf 8707655917696434176020) (lf 794719) (lf 794719)) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538393350187) (lf 7084387480700872769566) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443753096) (lf 950352989393338382) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7181262891) (lf 8707908134668730171440) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600842271574581174410) (lf 8265006115321614434320) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 97318524493969) (lf 927841584031383596) (lf 97318524493969) (lf 97318524493969)) (node (lf 53331750363153) (lf 8707655911099364409352) (lf 53331750363153) (lf 53331750363153)) (lf 17114783927)) (node (node (lf 2080579607) (lf 109961363914776) (lf 2080579607) (lf 2080579607)) (node (lf 103916399648923) (lf 12885426228) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288969) (lf 7010609501709550452748) (lf 6510288969) (lf 6510288969)) (lf 3211535)) (node (node (lf 106113677910161) (lf 1144014369366392860) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592317) (lf 7822320312737077985344) (lf 4362592317) (lf 4362592317)) (node (lf 843877) (lf 1062942981286101034) (lf 843877) (lf 843877)) (lf 3522881))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454617) (lf 1144016568389681180) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575601) (lf 113262583201856) (lf 12953575601) (lf 12953575601)) (node (lf 1925349) (lf 882802294725836848) (lf 1925349) (lf 1925349))) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403964941) (lf 7379562407478526738462) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 1004399483859370004) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 8707718984583891894322) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854093) (lf 900799098364952592) (lf 26939175854093) (lf 26939175854093)) (node (lf 105564995960976) (lf 954865381221548076) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912858284177) (lf 7674692286165279014920) (lf 114912858284177) (lf 114912858284177)) (lf 2056315)) (node (node (lf 3691241495) (lf 8265096191712208519192) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610987) (lf 13422362676) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901657) (lf 8781496932788888633356) (lf 8120901657) (lf 8120901657)) (lf 3440913))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 112158239719452) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 1144024264971583560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 6567806593440074252326) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 1144001175227400222) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 1062965521945559082) (lf 112713566560397) (lf 112713566560397)) (lf 61029808201775)) (node (node (lf 114908697059469) (lf 10200776728) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661834773) (lf 1144027563506122796) (lf 33538661834773) (lf 33538661834773)) (node (lf 1990867) (lf 7674485122781442850828) (lf 1990867) (lf 1990867)) (lf 137455329968348)) (node (node (lf 88520954912905) (lf 918821190502694940) (lf 88520954912905) (lf 88520954912905)) (node (lf 12886450362) (lf 139646433427508) (lf 12886450362) (lf 12886450362)) (node (lf 614427) (lf 7010528438015769264142) (lf 614427) (lf 614427)) (lf 3490077))) (node (node (node (lf 79187223900077411688054791) (lf 3375457) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57727649128457) (lf 7527028273677414498334) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503794375) (lf 14228062292) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 6936768498711723900970) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 79172890492944) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971431) (lf 105564391079976) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523106831) (lf 6936606350433440595976) (lf 44535523106831) (lf 44535523106831)) (lf 1144045712428351662)) (node (node (lf 7674638247921714299016) (lf 83570937135128) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282388631) (lf 819750797746552878) (lf 12282388631) (lf 12282388631)) (node (lf 729159) (lf 855771899526365196) (lf 729159) (lf 729159)) (lf 9408965512754617893054)) (node (node (lf 12550627467) (lf 123151745122332) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705567) (lf 116560447045686) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321741) (lf 6936723450620822208532) (lf 6510321741) (lf 6510321741)) (lf 3326251))) (node (node (node (lf 79791760605869319544422404) (lf 3195245) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 58827026571307) (lf 864777994169122846) (lf 58827026571307) (lf 58827026571307)) (node (lf 99135754527527676485877768) (lf 950352989259120652) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108541542600) (lf 6936777509209513541680) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365067) (lf 1143993478645448720) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189333009) (lf 100059182432300) (lf 26941189333009) (lf 26941189333009)) (node (lf 8781650092016033906830) (lf 1071944681372106760) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662549)) (node (node (lf 46732801187861) (lf 7527109335172172431384) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638710399027) (lf 9371954891426951331886) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827015) (lf 8707628891700623392780) (lf 1827015) (lf 1827015)) (lf 3547567)) (node (node (lf 105014166282383) (lf 123151745187868) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911243935) (lf 927843785873408058) (lf 105015911243935) (lf 105015911243935)) (node (lf 1827023) (lf 8707908119275567382548) (lf 1827023) (lf 1827023)) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079192) (lf 1008911876090232860) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953559201) (lf 9371900858127027437632) (lf 12953559201) (lf 12953559201)) (node (lf 1990887) (lf 1071953479075741744) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 105563719991326) (lf 59927477723149) (lf 59927477723149)) (node (lf 8634004080183119200394) (lf 127554087092307) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 8781505966376422457404) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398543) (lf 113259361976336) (lf 44533509398543) (lf 44533509398543)) (node (lf 63225878454323) (lf 1144016568389681196) (lf 63225878454323) (lf 63225878454323)) (node (lf 123709085556881) (lf 7674701293364533772296) (lf 123709085556881) (lf 123709085556881)) (lf 2056427)) (node (node (lf 12282175639) (lf 123155503644696) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 13690830900) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272265) (lf 8560226075896518934540) (lf 15101272265) (lf 15101272265)) (lf 3178773))) (node (node (node (lf 1122437) (lf 3539285) (lf 1122437) (lf 1122437)) (node (lf 88859811120682653817520134) (lf 1008922871206674460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 112713432342661) (lf 1008918474770874444) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 6936768496512700645414) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559947) (lf 983075) (lf 15944059559947) (lf 15944059559947)) (node (lf 34637770711055) (lf 783718702192640040) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960662733) (lf 950367285326413872) (lf 130306960662733) (lf 130306960662733)) (lf 13503584176538449985582)) (node (node (lf 114910844559503) (lf 6715326495137909162008) (lf 114910844559503) (lf 114910844559503)) (node (lf 1387141674136125460) (lf 15033172012) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 102762974726248130400632900) (lf 6493920523659648335884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1126034063100707004)) (node (node (lf 14563942553) (lf 10603446300) (lf 14563942553) (lf 14563942553)) (node (lf 35738356244511) (lf 102266795671606) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 7231970431693979353102) (lf 1810635) (lf 1810635)) (lf 3440927))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 15637749927) (lf 819741997224263710) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 139653010145376) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 9002803834970951778346) (lf 16040911015) (lf 16040911015))) (node (node (lf 918813498284261508) (lf 7822176171160722800656) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015105872015) (lf 109962437656616) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 6493893499862860808200) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443662515)) (node (node (lf 3422724115) (lf 95667712540696) (lf 3422724115) (lf 3422724115)) (node (lf 12282290327) (lf 837765196256067630) (lf 12282290327) (lf 12282290327)) (node (lf 974919) (lf 1071944681640542220) (lf 974919) (lf 974919)) (lf 8120967233)) (node (node (lf 10478164980977407000588) (lf 95661001654300) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216607263) (lf 1008906380142968886) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241755165) (lf 6936741465019331723284) (lf 6241755165) (lf 6241755165)) (lf 3162419))) (node (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (node (lf 90068884478223274941366282) (lf 7084369466302363254814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668971721) (lf 950363984375562252) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108407095464) (lf 7231970450385677025328) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 96217938927759) (lf 819734305072136208) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416605713) (lf 123151745187884) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523155985) (lf 6936741458422261956616) (lf 44535523155985) (lf 44535523155985)) (lf 8523817079)) (node (node (lf 83572884127876) (lf 837753101628162072) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550665770) (lf 1008906378532012084) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023575) (lf 7231916387398939181068) (lf 2023575) (lf 2023575)) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 864791188308672540) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833775) (lf 9371900854828492554298) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944728738600517712) (lf 1071947981517602854) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522875)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 352291) (lf 918844280247222300) (lf 352291) (lf 352291)) (node (lf 581699) (lf 7822338331533634011208) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1062952876890751036) (lf 1990851) (lf 1990851))) (node (node (lf 5033517067) (lf 107212585238552) (lf 5033517067) (lf 5033517067)) (node (lf 26941189349391) (lf 8265096195010743402526) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 950362886608748582) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639370194860933164) (lf 8560226102284798001212) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 44533509398537) (lf 9664659472) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031301390908245950482) (lf 1008916274136809516) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1008921229322190992) (lf 8560226073697495678984) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114816699)) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 1144027563506122804) (lf 35738222026781) (lf 35738222026781)) (node (lf 761939) (lf 6493920524759159963662) (lf 761939) (lf 761939)) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531660455) (lf 15033171996) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7822338331541218279556) (lf 123159127523406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2007269) (lf 7010609516003201613862) (lf 2007269) (lf 2007269))) (node (node (lf 15944059559941) (lf 7379382255796850196496) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318524510351) (lf 954855485616848936) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 950363987596787772) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773452495)) (node (node (lf 114909770817677) (lf 8264852997332330070040) (lf 114909770817677) (lf 114909770817677)) (node (lf 34638307680295) (lf 17046683692) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771141) (lf 7231790286609372577804) (lf 134704738771141) (lf 134704738771141)) (lf 8523735103)) (node (node (lf 1946378259) (lf 1008898681950502940) (lf 1946378259) (lf 1946378259)) (node (lf 35738356146207) (lf 864791192066850870) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056403) (lf 765699907515662356) (lf 2056403) (lf 2056403)) (lf 3162407))) (node (node (node (lf 40133315338247) (lf 3195235) (lf 40133315338247) (lf 40133315338247)) (node (lf 1384585) (lf 10603560990) (lf 1384585) (lf 1384585)) (node (lf 44535120453641) (lf 1004379691844468744) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 7231970447087142141994) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 79172890624016) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651750) (lf 116559507521576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967751) (lf 6493920521460625080328) (lf 131405666967751) (lf 131405666967751)) (lf 2007157)) (node (node (lf 12013723795) (lf 10200973336) (lf 12013723795) (lf 12013723795)) (node (lf 12282306713) (lf 109962840309806) (lf 12282306713) (lf 12282306713)) (node (lf 1777875) (lf 6936723446222775697420) (lf 1777875) (lf 1777875)) (lf 3219847)) (node (node (lf 10478164998020038557708) (lf 1008901980485435420) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140200686117051) (lf 7379562422871689527354) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832804045) (lf 7231916391796985692180) (lf 14832804045) (lf 14832804045)) (lf 3424565))) (node (node (node (lf 110510650499205) (lf 3408249) (lf 110510650499205) (lf 110510650499205)) (node (lf 128654538793098) (lf 100066161770526) (lf 128654538793098) (lf 128654538793098)) (node (lf 8560226109437932765320) (lf 1044951121422778380) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8255299691) (lf 8781496952580097933360) (lf 8255299691) (lf 8255299691))) (node (node (lf 6420178585566483398790) (lf 837748703581650960) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11215908654132681310224) (lf 837769590141796396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53331750395977) (lf 6936768480020026228744) (lf 53331750395977) (lf 53331750395977)) (lf 8523800631)) (node (node (lf 116558434312324) (lf 105563317338136) (lf 116558434312324) (lf 116558434312324)) (node (lf 105016045559979) (lf 12482723892) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385289) (lf 9002803818478277361676) (lf 5973385289) (lf 5973385289)) (lf 3178765)) (node (node (lf 88521357598865) (lf 1008906378532012060) (lf 88521357598865) (lf 88521357598865)) (node (lf 9371810785588483047582) (lf 12483231802) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1013431976714764448) (lf 855777398426681386) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440961)))) (node (node (node (node (lf 1089541) (lf 3440975) (lf 1089541) (lf 1089541)) (node (lf 1867944) (lf 1144024264971190300) (lf 1867944) (lf 1867944)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1071964474192019524) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 13087211572) (lf 11476770955) (lf 11476770955)) (node (lf 61026184060967) (lf 123155906297886) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344237589254090412032012) (lf 950363986388828202) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 8781713131959281877052) (lf 15906676941) (lf 15906676941))) (node (node (lf 10035389090457605734408) (lf 819738698689249304) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102266796662930) (lf 13690830892) (lf 102266796662930) (lf 102266796662930)) (node (lf 942163) (lf 720654015100207116) (lf 942163) (lf 942163)) (lf 16846266557)) (node (node (lf 10330573011789929414664) (lf 86864908501020) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738221977629) (lf 123153356161076) (lf 35738221977629) (lf 35738221977629)) (node (lf 778267) (lf 1071944681774759950) (lf 778267) (lf 778267)) (lf 3375389))) (node (node (node (lf 1006706695) (lf 3473755) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 17046683676) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1144027563506466894) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 8707709970787567370278) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 711647907975233552) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155279) (lf 7600896320263237877800) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854107422429315212) (lf 5460866824533992112136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1144045712696983758)) (node (node (lf 114910844559497) (lf 7822176175558769311768) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437512780695877238806) (lf 95665565106222) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834406036) (lf 747685508469276684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1148555360443678942)) (node (node (lf 10671579283) (lf 102258474057756) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148511) (lf 918834387595395126) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 855771900063236116) (lf 2056347) (lf 2056347)) (lf 3326247))) (node (node (node (lf 40134926016521) (lf 3211625) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749897) (lf 8264925058224903012382) (lf 15637749897) (lf 15637749897)) (node (lf 57729259970569) (lf 950362884595482632) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757367775272) (lf 8781496949281563050026) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 25840603750411) (lf 95667175669776) (lf 25840603750411) (lf 25840603750411)) (node (lf 26941189365801) (lf 11275272232) (lf 26941189365801) (lf 26941189365801)) (node (lf 8781650092566125297862) (lf 765699906710355976) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 66528305913909)) (node (node (lf 46730922074131) (lf 100065759117336) (lf 46730922074131) (lf 46730922074131)) (node (lf 12215189656) (lf 954858786567913518) (lf 12215189656) (lf 12215189656)) (node (lf 1777815) (lf 6567806579146423091212) (lf 1777815) (lf 1777815)) (lf 3326211)) (node (node (lf 10551960982613777399822) (lf 100059182432284) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117039) (lf 9371846811632964010042) (lf 140200686117039) (lf 140200686117039)) (node (lf 778319) (lf 7010609506107596963860) (lf 778319) (lf 778319)) (lf 3408183))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 7822257243650597011486) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 950362884998135822) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 9003074054247129382960) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842271574581174406) (lf 105562780467216) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 106114751783057) (lf 1008906378532012076) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912858317001) (lf 6936777487219280986120) (lf 114912858317001) (lf 114912858317001)) (lf 1144050111280365750)) (node (node (lf 1677910023) (lf 900803496411463704) (lf 1677910023) (lf 1677910023)) (node (lf 103916399583387) (lf 105561169854516) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120967257) (lf 7231970430594467725324) (lf 8120967257) (lf 8120967257)) (lf 3244303)) (node (node (lf 123705863954577) (lf 954865381221548060) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592305) (lf 109964048269376) (lf 4362592305) (lf 4362592305)) (node (lf 827459) (lf 1071950180540858410) (lf 827459) (lf 827459)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p25956 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c1188cf904f21a1468c828d063508ae16580031a3a08ac68087611a0e1d6c1968cf10cb63362115c2591a2e187c1258ceb0c7e08fc165800304620c3c185832b19b200e411186330c72346468a84150cb633c478086750456180c3dc888510ad196e75580390596000c1b28279013e3c4432d47618596000c1b28f0d0596000c1b28353074d1d6e1b283691a1e0d0c190831f0d9e055468e832d19b11d5e44187b685970854675824b05960e0c13642cb8432340410b8cf10dc60872001c23119f2000c165821f043a18cc01a8d190d930a3466442cb80060b2c1c1c633043d0b2e001826d9a323c5c10e8d15006a0b2a10dc637043d000e001821b1a0209b401a803d00723364193832b1a0e0e0c68e40c5818a126c3908d1887071c8418dc31b1a2909b600182591a2e092c675863f0706086c680823f046233e411186070c3618cc31c86371a32345468e84150d960ca4683826d19e2196c04f827901960ddc0818d0f05ea0cdc3e6822b0d2b1d6c3dd465b844618e468a863306373464165ccc90976126c58f426d84da19d43e386030ec2216a001c23119f2000c3648cf08007096468b824b19d618fc1c1821b1a0208fc1188cf91e22000c68d82cb0446181c30d86330c7218dc13c8d191a2a34741458673082a1b2c683860306ee215c6878757066e1ee411542cb843634041188cf9006a00e46648cd9051a0a241958d191a0e08a63908d1c80073c441258ceb0706086c680823f0d1609dc16682cb19a6343c021833704521edc3dc87530eae200442e87550fa2215c0018223003e00d401e80391992345466c808d082a053c003400384b2345c1258ceb0c7e086c680823f0c3618cc31c86371a32345468e84150d96196c301831b0dbe1a54001842a9e2308c467c800b013e088c6648633051a34621c1c2310706092c7804383852208c467c824b1e2233aa10dc21b19b200e4111860907063a9a4e0c28105163c4c678438382aa0e0a136c67504d9219634086830b811f0e3db88830f910e0e1ab816e8437086c67883830c0e182431b8d1d065a341c1bd8325002e09e21c1c223001600341c187c1864a184c13c438384461b8c01a8cc9046233e41c1837b1a1e341c0e5832d07f63474792835313811b8e01a8cc9001608c467c8289051a341c68c837b1e39086e1188cf904361b2613f828119923464135c03504c318cc111421b8f860cd412c8d1704c208c41258f01047e33e413586090c6618e410d88650646346468a8491002e19d424d826d19921f04067875302061f2417a426b9e4a347430f823119f2088c0068035007a0c8c6648d150d9209ac29687c10ea621c438186e29e4b18dc3678223001a0c8a3e1c261047e08c467c824b04b233ac7808d170c7e08ac3dc87570f8609ac6648035044618cc68c8675050209b2135c08f04fe09aa791c7b9098322143e142b584920ad479182210c0a181c2604f238012002c11c860d04ed3c8620c803d0c7210e278fc419007a18e421d4f1d8d0a09e278dc8830f810c5611583150f7222143e844c18472004413b44bb898216bc25d477b8ef63c6643988048d371b3c192423184a23c5c68a8f19043e00e466c80351992007c006800b082a181c304861b0c5a18cc31b8d171a32347424d852d0856200440287530eb61edc42a8869046233c433a82870d3508c613b829105720adc15a8d1b19a633ac339863d0086085430182310d960cd41918d009e33094410e4f17807a18e41104f158d1e02ac13c4f1386f6341a3bbc6370d9e0c940068222818b023c06287530f6e1f04115826b066a0c2c1b2831f1a0103163bb8801018a059c2154f11853a0a7c6698d1b014a3c3e345827690cb186c3198d190cea09b434c87c111062192786c31f0642003430482229e17085c02182a504593c263c18f0791161eaa07fc6310e4d03f607e801101fd3c1636786ea98533c14614890b09d6243a782c905183213bc60d4c2989f213cc614487f91ca256402e8b8890fb010431f822c902702ac2e04765814a1a1413d466f8cde2a4a3b1c87d10fe1d8c3b288130f36119c2a8819e9e0721bc4094f0199d633e41498cf09dff17942c785110be919be5258659154519b633786050cd93bf6174894e9df70b8c5884ef98bca148c2c485709def1794280848509c13b7e2f38ede8d131a2c361447d8382007223bc47d0ab611da330c6890d0e170232fc887104d17f633085fd0cbd3bd62e685311de7073c778c8291ddf21ec3d14eed8b92073c2f78eeb8f42221c4244ee9873e1002773c481093d3b961288e069dc709446a14ee18b1e17942828edd0b5e17ca245c58f0a0a111476e8ee108f6122c32386c089ff179c222848509fe1382770c5e50a0a3b7e22284e49dbb111476dc5e50a0a138276cc7170e853b5e2f2850b0ba617ca363c68b04f51b16363860d0d893b560d08ed38f56222c3c94ed18f6621444474ecf83760e6c1b84ecd8d1e1702765c37f015209e2764c2211d8f002c13b4ec5832206fc0fa42d185a208f2761c62b0ccd3b0634e8ebf8d3e186275ec5e3036a3aca75dc1c303dd3ae61d58eb786160cf275ac18102ca067a040c56b0aba020423c4eb3876a3aba2cac1b100fa0d6a2a2c51d0a8a16542994eb189f6245a757c18703b93ab604e80a10b813aae3038ea98072088a753c1550645) (q (ReplayFast.packedGroup 6 0x46a808c8571615403e3a78b34a01b05740cc500183fe144452b90011631402e58890099fc22cda799c70f0e1a1862408c87b102114c628e81631e9e3bc429847b38f663ccc2004fe59fca10023d4c7ff0f51401e03090058b9a058c0cc8f4b1e9d400e1c8872aa0031614030817d03423b4c7944fff831607dc03f81b09ffb1e8c7b581989ff70e9c3954ff98e120f047674ff790260d827acc5eb088a141c7ac48138bd60fc44094ff5819200727f9c51d0a613fc605d81d29fdf05f47f6c1610b9a3fae36f8f009fd317347f3c1631e01047e02f811e9fcb1e843fa4fe38cfe3e3242bcfd50bca3f8c59b885706b533ee55481a30cda2c6446a865900be06b467d4fe396223f863a58b349fbf196458c4fdd872207427d4c5cf1f51345e2e68d169fb7059c68b4fd982ce07427ebc32b065207427eacfd1165d3f4e3d787e106813f467e88b348ebb001c422875c9fa31d3c5884fcf82fa067229fc5230bb214fa7e6c1c7091217027e5c05b03412bee46980bb15f53abe2f183cd1d5d3f262f488569f8f178c1e48eae9f8b1e843c2482d90a220b23c5c7ff0f151e1e7b587869037222c40d4fc38dae1c120d1c2f111a906660d1854b03310f2e1e58fb09f8317547c9c5e503f63e4a7dfc5a90b3607427dec51d0af2059c36f85cd0a6514ee291853a9f7702ec277811a90b7148c42d4fb98cb2160c02f844109e6119a7dbc5db0e4d3ed60d981d09f6703bc1094f858af63e127d8c22506813bbe7a5819c8f2f066c2e780bb0f2e3bbc0e74faf8dae1caa7d6c5eb032a070c0fa4fab83760e6c0b081d09f5302ec0e74fa7890a17027d2c79f03a53e8e0b385cd0dbe345a7d0c6fd1e793cae2f58f2a9f3f17947c94f9d89b203f2039c65f10ed01b6039806d00393e6e2f4870b0dfa0f6c3a04f99837a3e5e19e83710fbf1f7c3f4c8870fd13e5628e84210a5d1f7644587dc9f2716442fb4f918d6a3e327c7c4411063222c41885549f1b1be437d86189f171cac396867f1f1318bc350453f8b1a14fa3fec7ff0ff92236446882190de20827c3c05d03413e160b1819c9f0717946804eb78de23ada7c0c3d7074a104a767c30b1d9d3dfe2f583eb1d753da61d28f689efb01740cd4f7b8c5a087a7bac5eb1ee93de60df801c9eef15f427e85ee9eeb0f5475d47678a461d9a3dac7ff0f693dce2e9850f0be93dc62df872a8fc321ec3f04f6f833a3db64258f6b90f61e5a7b4c7110e553d9e194888b0fba0cf27b2c5e907c207bc2df87409e7706041df8f648f573cec3d54f658b0217740de8f4903b93d8e38a87130c313d862018dbc9ebf005c0694f5d8a4e1c4c36a4f5b8bd21c5c1f587469eb303c42704f578a4614fa29dc42d0a753d56281848509713d4e291853a909f21444274f5182fa15ec0ce415582aa0c7a7a7c1bb072e07427a6c1d11e971e843ca4ceb836a05f467581dc9e933b4c0ce408b82fa3ca2044c0890012022a7a3c70b1e8b17543954f438d6a1ae430c4f4180ba119279fc1631a2f147468b4f3d8bd21c2c3a04e8186163a0279dc88b108d3ce62f583d9032a07ba79bc1c101ce07b2780c57b0a3a3c023f2c7ff0fc93cd64278f3390a21fea798c51d0af605f40b2819d0f261e5444588870f56209c0ee859d0a653cbe34282769113222c4444f2d820a073a795c3e3032a3aea42bc3e510ad3ca62f183af037a0772793c30b066111a62348f13904e3c46443880e905321ec4144f018a66067468ec827110e1e5268dc5e907ae1d0268cc827110e1eb268bc533105221ec3d181d09a2b191c39f4d0f90a21eca3d0c8870f4134062ea85f699f31eac44587f299e306d475e8ceb83a233663d5888b0f3d334e0c58eba9993110423249c18b0217ba434c1c103dd216e2eb842d0a791ede2468edc8ca701943db88830ed5194632986510ae1215e38b88138dfa1d02028c65300a1201e765881304ed1f4601980d28f3721443cd47cf8c5219a23ddc7370d55049609280ca8f3b02a42e040d58d0a09d2068c0d1001603523c7c70b0e551de632286aa8ecf174429f475b814a1d6a3b0c845100d1d6e15b82768eab182419147538c12184c3504751832e08a2253c4a70b810c0e20383028e63112400e4729882a14b421446978ce61a5a028c05104751b260e381c500390c56442877884631d4400340c58eaa001a001c0c500062bc2114c3f906b90316062823f000608c467c82290c0e18b431986371a2e346468e828d05020a2c6648cf11a0e027c13b827905220d944e083771a02343c10c86cb049633ac31f8337062908a61188cf90452341c14486c8845308a400f8222845308c467c82291a320a3436446e390e621a2114c2290d93332421ec035044510ae3e182f68633106425a843c84533aa466c8229046233e413f8cf10d0a088c1188cf904fe33c4001800b007a1b8c13c8d151a020d9420a86270a5a0864365814f06321f3c3a9878f100205a405f842a8cb7220c3e7432d8ece1e7218dc63304410c3e39485b10e610b2e20c843c84db00d410e422b809a08e2001c003018b08c467c821f043a18cc01a8d190d9209b2001c23f0596000c1b2823119f2092c12c8ceb1a2e18fc11586370446003400f8035007a00e434d8cc91a2a336468084150c420c9c683830f19e23c0413f80c4861f0b2c00183650c6e088c01a8cc9007a) (ReplayFast.packedGroup 6 0x15bc0fa50bf879242f606c81e0a177029413b50b98786077a85bc17d02ca067478087930b3a3c1c7574fe38e5a18bc79e8fe30e8542d631786eaa1671d2457a50b18c5e19fc30c50af9da24192856c717071141ce06d9073099d42ae2d384a0a153036c08c50a781b6076a832c1bd20c9429602d8f6ca1471adc3598618a1433d5c7a9872702da427e31884389f5f0e447d7509d8842059c42c509b82ce209a84bc73f0e821a8c1d4909709a142660da8eaea05f06d40ee44a38a5e40bc251509790461ed40ef50958f3e3c1c40d9079a0f2076a75dc3a91d75424e04d80caa1231c5c3a3508f888a137a846c1b503a1422e1668688a113120440550878aba15bc0d84437806e10da842c6350875420e2208eb4897b10ec31884bc85a30134168486f888221ba7dac3911f6942063d58346a0ff1c1c83ec6930e4d0b2e31c82ca909b2084426507b90920d1a83cc551099941de2768eb4a0eb0efc0de9018a0e7169c0ed50718baa416a837c7a1039d41b602e8198a0d71c4439650698ad6139a218c0bb0861419e1f881ee88d310842e584691fe53dbe7b78346a0cb0f1c805506382fa036c0cd90619ed640fa82fc09b019d41762b781ee9a3b3474299505b8b1e17da81ec5850dae150c20f903d08c941662dd84bea0af128482ac8190f4921be06d886ea0a70fac828c7170e81413e3a0873f07521a8c0f084cf209b20843d8504b9e661702824c4b7006e10ea823d00303a110c62e787a1102e073c2d3849e80f701ec2188474a08b15547818466a087070c0fa4085805a0212820c01702dd40fe3d7881f10dd40f62a881a0a077198426e848e8913122425c50398302068281bc441099900c60188436a06b21e4042471f8e3e1702819cf0703b540c666c81daa05f206441548278b9610844138ff2911f20cc447502d8b123e0a815c191003940a622a8ff2a04f18d421c5025890a137a811c5d50bf140862d384cca03f1984361501d8d260c3a808c70b0e8533ae2e7816319d53f6e3ae88369eef1bf43a04f3f8b1e17ca68ecd1d03353cc62e885890be53bee34582789deb00f431c82229ddb1c2c39f4eb58902132a2f7c5c90bdd33ae210888b9fe620bc1968f84910f12942e048858ba617ca441c1811f0921f62e685ef109621ee7b58f8490f300b4018853c90e7111423a449d893a132c40d881490df177c808486d8cfe1a82435c5cd1fb5219e2f18cea90c7173479f47638b0a1d8a42cc51d1de921562ee8eec87971bdc1e548518bc63cc23ddc63d0f7521162bd8eb483470bac0d148438bba3dda34bc61d0d2d21061748efa8fff091443e41df8bc6077a18bc219062d08b610a822c84df085c1374427882a109a214c415085114d628e8534899b177c26645338a3a14ca297c51d0a5d078e2f181e283b7178c0ed41e18bc6078239cc5e10e7113462ef84d08997177c26544cf8bbe133a3f7c7ff0fdd1f6e3ff87da9067214441947a790a21e9a3acc8730eb11dbe439876e818b22140624803910a200a3c8c8850f2120fe4428866813321bc04c404790de011a40cc86f10311e2643787888ed321ec3b4483d90f621e23ebc87b0fad1e36443878c902f221c40b47d5910e1f52405c88b1015054644581508fcf222c3f347f18fe221b241dc7f110c520263f88808888721142214781908a1e023b8c8450ee1180e44186028463220c1184839910621aa301c8550c0520de42c86028b57210c2d54835907e16aa419c8410b55202e41d85aa8f1b20f42d54555906e15523bac8390aa91da641a85548ebf20cc2aa44439016110a0a8c78d02a102663ba8098808f1da402340078ebe001a3acc759000d406e31f822f842a08ba80cc18703bb178c0ee45ef8b020d1e2ee85ee82af1b3c0ab8347064514ee2c585d70a753ace2f18eb29a2b17a468a4f738bca3dca7ffc5931ffd21a62f588689a0317a468050178c6e3c1276cc5e91db110d620c84348877106421d46d58a4e1b520adc52902b517e62f285f88bef17942fb45f58bca17d22f9c5e50be5150e29185428a7b148c29e45418a461502247c41d091d10de20c84368873106421c44e18bce13822fdc5e50bf5113620d844c89c7179c27144df8bce137a272c5e709c9139e2f384e68e8f17a43a3473f8bd21cfa3a1c5e90e8507ce2f581f283db17ac0f64ebb8bd63aea0f7c5eb03dd07c62f581f08e8317a43a047458bd21d127d6c3e31f593d7637c8f5c9daf163c76b4ec58bd63b120fac5eb03e940562e28f00a02706f41d4900aa023076c2d384cc9edb06044e0c5810bba06847b689c0a00f121425e4d158df634527f5c70b10253cde0b28fea9e27179c2228570900b17ac79b46e383023c0234cc6990dc62012788c4411dce119478888168cd718b433548279e26118a075c8270aa6221c3ca819e80e701cc38240e781ce03ac00e4ff783163dfa67dcf4d0331334e2f281fb19a5215e7e88cfb1622215c5548b0b1fee2cbc2c78589200d402e2f1817d03b940062e681631e9d3fde55488571622402c67d8fd116161c2c2f48b2f128a175468085f320023fdc1055007928a2cac8038b18a01f058c5954cfb962233ec2c8900f165d33ee5889011072e402c80785e915522cd459785d51a0207ec10285f314ae068c18488d509d20ebc67d84011dae14143fc8b1f164a21bc05d80db0f12))) (q (q (ReplayFast.packedGroup 6 0x416c2bd851d03122f7429a8ceb17c514d682d8bdd0dee06042fc85010a6a2f9a36dc6f70bc206042bd851d1ed620a43b490291089062637b818886631bdc0c090f703062a140c4c30b208d060e0b1857b036a3d22048c98b125225840489117125225644c581670b9a225c2ea8f831e5a157c2b989991eea14cc49d8fe3104902464ac896112de0c2c1cd81bb02ce173428e8893112a0cc436b86db0dc217547c1905b0aba15cc4bf8a711332178437b8ff90e120f043f787eb0fda20cc448882f0fc21e9c39c8ff306760cf40ea86450cf2108c0c1818901223f6a198c96f06160e6c0b385cd06621f6441685330ae63e0a12ec35906a609743ef911111e226240b386df1f7a20bc3ed896d07360cc4185895e91e30d643ef88f11f06157c7ba893891e31f7c1ac8989222209747de88251e0e0d643ef835311e2257c84c8996a23714242fc51198af2160c4bd51178dae44562ea8f68a2273dd42af8f82a2231f7c887c359124d23c638b83d70e8215747c147df8fbe23c45184a718e16443a478c35304ba1f7c36f816511e228fc5ef8a70a13706040be89a094e3161c4fc89af0de206042f1819f1436416c2e18f0091e3175437785e10b0e416c4fc8a1b0302067a3efca7111e209741a98bdf178e31240c08f830abe3dd43ef8beaa08b0f747b2c0ef03e52f7e6e085f70aba157c7b24a7191e22a640da858704ba05847e787931e0e402c1d488f106a63e0c2ae8f3d178e426462448f184ba05842c383531f7a20bc19688f11f9e220c53b48f184ba0d4c5ef844f1f7a20bc19686df02c2161c2ea85f90bee15742af8f651eea23c453881812212067c2f085df1232142461e4a719f7a20bc3d4832d104a173436f851d14e223b45e98baf0a1e14242f081bb0e122ef48448bc091e313a42278fbd105e1ea419686df0b0e153c37886ef0e0229c4478909b0a1e2ef25efc25d02c20d4c2ea8fbd105e1f6c41287e70dbe416c2fb855d0abe3d947ba8bb9208a2f7c82ec30b07360cc2822cff917b537062d985b107c241745d4c3e10e8129c62e6816115f606647d5805d17523dd453847dfa1b21f7c7fc4b978bbe3e3a5c5c81108c71c0c23145fb8b1e14442fd425d84ba27a257ec5df0882411212ec5d5173244041ac835322222dc44ab85cd1f0615742ea905b0bf206040b18afd1716220c780879516ee1c0c3d081bb1b82073c12e825f1b72044466a4b8b82c617342bc851d17162e945cb87030a652e5e0c086f1222a20925c5c1810de213a42bc851d22263fcc412882b1e0644545c588e708c614242208b96a22b17844188b8711c611042848b92a2272e1c47184210a1e2e3a039c57900e614ca57ec1630b9a1c2c79e840315fa1caa888cf690dae2dc44ab8fe78b9a06047f3510f8e5644362018f3ca217143c2fc51098b0e017481c5107863e36ea87fc18721fd1f8e68787e2a20b0384868510394d62564879887f1daa41d2868d0d103c5128e2e58421094544061ac8172a1ff0efc75b4f49830e3d2480c50fda1b60cc287dcbe906162f1287cc55f0bed43de1e083cd150943d630786eaa1e300e45d9c63704452dbe59e8b7704c62bc24b8cbc50dbe2dba49ec57f21e121de5f484538e922fba0cfc51d08a62094417865f10620cb443b819f08b21c1249bc93d0e9224da4b1c96b0e9225c243ac95d0e92258a3f2cbad0e922eca2a2c17d1e92402a29ac5e108821dd43f2833d08ab0c2c5fb44538a3a151429a8455033e1e4c19688311102114a22ac45508be20c443a8704a1e7061c0c0893aa1e315e42c38986a1df172c29950ed8b8a14ca793c3991e4d43ae31b86eaa1d3438c5d150d58c564352873c99717a61b8c62450e583024052871cb9d0e922e92870c1810339437e2108ff2a1bb05f453c50db905a1f6286cc3c11d6d1e6e3f1879b033943260c0906386160f0437b90479ff21f7c19e44c189821f2a80ec95911062dca7c5cd1f199a04446cd417782ee2caa3c7c161033905de4a28b1102ee27242bd8163040208242e688d514ae06d40be8afb0dae17547b48b0b0f1e41943d687af0f423dac0e7819b0176017458f8ed716311e3e59b8f9b0f1d05de7c5894482e705dc00681729fc73c1c84c4f8b9f1643245974f8b93922c440b185cd166e3e6c5808181166a3c0436f8af09e5b1c2c1d283d71fc63da268ec70b0812103c7c58f3d0e561cb434e862f1f192bee0be81b50af6058c2e68d1d0a6620944178f070f523cb40ed4af990161e7a469c6d720391e3e0b185cd04021e3c527818114b23c0436f8a4c8f1f15ec0b185d50b9a08240da817d11a61e3c5828afb0e162be402e8d1d0dae1cac1c88cfa8f1f05f40da81630b9a220c78087930f2a1b5c78387a11ed241d40e88b0f07221e3a469c1630b9a234c46c8f010f2a1c2c8234afd8dae3c0257dc17d036a163c2f98afb0a0a073c8318afca08f1b5c3d09046a0c7036c8184d1983ba34642994afb95f6174c76b85f315f213a4280805d15fa11048314809817602bc21380079012001a86bc0350195234e44188d2a1ab18a418750d38d160b1c13b50d1a09a1342867c5af0be53c163178f04a19b3dac0cd50cb813e09da864c7491669431e3ee8792883b10742e050bd81c2076a229c4530e090f3e1e790bca18b17141a350c38dae3da27c5c70b0812103c7c58742a183) (ReplayFast.packedGroup 6 0x2fcc18587e50dae0cbc0dd88ad0fa61f643f387a71ff2075462880bf1e7a1c2c6e08743185e1bec37c87270cfe3afa3f2c53321b63c9a3b2c80908061034207845306b2062429a910106a616041c88db911e20e943b288ef0fca23da3b2c76502f20604448904510d22c0c5d88b4704e6098c6db47659b7216042e488eb033a2a1458687951ed61e8442581d70bde02b413f828d09d205246db8dc301de1d92404c1891546114c048818906b214d440488d303fa31340c085810f1e3dac42585ef11d62fdc7588c471862224c2ed90c291a744040c483590a6a21d66de83a3166920261a99101012206241ac853508a62f3c5e4857510120e8c58148099b7a10440fe8dd311e223ba229c18908a51f6e2ba85cd09f602ec1a388551092169c40b865f0942234c299445386b2265212fc0b7101106261ac8091127a0d4c0c4825f08a60f841eb87db152e29fc53987e5830223aa3edc5cd1f7a20bc19687a91f56220c536445386a60d64048818904be1024201893d22021f941ea84530b9a3ef43ed882f065a1ea47d588831759114e2298bc512262fa2229c1611b7a0e6c22947e581221f9454e8749152d1f961a983590122062412f84091f7a20bc19687db110629d23edcfbd105e0cb444187e484bf24bc12f83d5126d097e12f86df1f7a059c43a882f12c61f6c82e492f87c20f5c49a892f126224ee36f8fbd02ce0e6c18590fc923f197403288458ee221820c4c18907220d4c1ac91010122103c206884511cf059c36f8fbd10ef20bc3ed83328fcb3ef441787a902ce173436f88931f561d240bc87e51eea29ea422c8e7108a097c49e8913074a21da489c18111d6418c62248eb82c2172444b48e7872224f479e83a50df20c844c4816111ce43ec6dd48e782c21c2c3a18f3d0ade36fc6dc8dbb11e2239c53988eb175621a4822836b0d8e36da473c30b17d5225e7778faa8313225c0c4835913110626048889718820d4c1ac80910312225c0b0893d0b92239c3f785db1225247626c851692272f1c615818109f63dba473c89711ce24440fe8a9891e317244788199022e04441a38eeb03ad23c62e487951ed61e8442581d7022a17ba473c897031244041ac88e702c236f445bc3a31655225e0c4910106a622dc44b910106b21b7c0b383f91e7a1be487588f0916f06241ac809122021b7c2e6816711ce3ef432f884907f21fbc79e855d0ad61bb437c8073116e23c64168de4916f195c2ed893d0dd618d44c790c51272260427484f703fa13ec23988b691cf24e46e087ee912f3ef4417832d1106059c6de83a3160106261ac809106a6062442286df02ce17345e6874921cd21165e28749179506261ac8091031120ce3a48996831324f40c481810f1e1e5432f8fbd18921d24620425f930e1d244c64189932e1d244c74091a2020d641a980910822103c20482010312097c422883314ee24e42c381810f1e1e5432f8fbd153120ce4198189112e257c470c58702fa05840ce87950cbe3ef45e348978312225c0da83f911c242643d6865f1f7a2622470c98d0af21b7c0b3882d1a2d225e0c381b504120fe42c3878f02c23d243ca83cd0f42197c7de891302ee0e8c05c81cc908b097c1a9835922020244208840f081206241008845112e24744d589a11366161c84d86df02ca1bc42f08f01033e172c4d28ed7134d225e2f1889713ea247c4fe85790dbe059484d86ef1e02067c2e589f11dae27ca44bc89511c2225c49348e18dae1b7c88a89fe912f161c0c386f10bc628c40b290b71e02067c2e58a1f1dae28a244ad0ff0fc641d212fc9e906b2097c4ab43318b761d0a12fc35301220804198825f173121160488409081e20ce2ea87ee866306040be8a6484bf058c2e6835306b244040488411081e10240c485870402067478087930f2a3c1c3d08a6906a60d6488080910822103c2048189041206d40ed81cf04be238484c85d50fde239a12fc105020e335c381825f1bb506261048201031225645cd89eb203a29ac47288910b9a058c3c98795036a3c1c3d081db039e036c08480bb020e2e545c885011bb1062610083f90a6a17543f78189146627ec4948a411362426c2bd86f7079a067485b8ddf1ece1e4a0c4c845112220cc38881890b9a3e143ca87a11f562ec41988bfa83132f246258a9b17da0f340c4483391221cac36b88931792312c4198a9a91271734780489183024372422c96112762664419c3cd1bbe20b61d181768fdf3cf438586f90e5642d439645358a6a28cc0b289288a6b05840b3898a84bb064c815409184ba28f41a9835904ba024429a87ef105a41c42bd81630b9a14cc417832d0dc62eec83688ee905b0d4c1ac825d01221fbc2bd81630a6a1734299882f065a3f3c412851d0bf620b45518bdf17a206042ef8c5318461bdc7c7482da046142461d47ef84ba311a3f5c509204514d612e8535188d1f7e07781f08a6b0d4c1ac910104ba14d404846db8ba6442a29ac1630b9a1b5c2ea8f8320b63da42ae855f14e214d45ea8bbb17622dcc0dd839b19f61f7c02e83c5078e23bc5a3904514f114d636b8ba30baa3e0c2ae8a710abe3da40b1853517f60e6c18586db0fbf3d846df46db97f60ea41df8aa703de06fc88345359f06157c2ea8f6920b6058c2e683310a6a0ea41e081ef17ba06cc2df86db0e561e8c7ee45358302)) (q (ReplayFast.packedGroup 6 0x1141ac80b50036003c20c889f0e9222841f08f3d0bb215740b7853c816b02d45d14183899e16641a340b590de2e743a480b507c22e9205ac86f06a601145b890e90bb23cf4385855d0e8602d433f8f8d0dd218c47a940b58e161d0c2ec80b51e5a3cf40c1872d1f1a103c35a868b16de2cf41de8df688b3098c6fb41838dd2060a22bc3e101cd0cfe01b905e867b017442d4311813e0332134c8610cb908f601c854282d300e401e853c81bf08f437d864f0e8d026604c886f21d1026622b8459008a176443f8ba310de2e7411f8099016b22747968b768133171c0c386f10afe14ac79d83bf037a41d40ae87af0f623c1c41e8f6b0fc2211c0d0833f06820cf41a3802300820c4427d84f700ca1dac3b687730eae1e4441d81690fa61b5c382863f0ffe19742ff823101be09a405a8483013111661ac895688af0d644ab886f173a01142ec887f030e2e8c378889d171e3cb45bb8f3b077e41d40ae87af1e0e211c22b87ef170d115e2bf8f6b034220f42ec889d1e5a1c2c2ee84570e5a1cac34f869d0dae1b9c68e8f8d0c321c1439f86b908b22dbc13a8c890ed1115e7b581a10bba103c2018c8d13d21da422b85ee90ff0d4c5b8433f842a086419f486f808a0d641a985d10b122264204820104123cc427488f112b22dcc4f58a6b112223940da886f1dae14144898b91172a107c06d853d03b60574492486f91ca29ac4ac8b8910fe16140d091030f262de4783881b217e3abc4378b3f174e24bc5ca4913836a13a476b850517222e5405d85cf0902127c06d9033102923c644c820114d223c41a98359008a226410485d10b12244c0ae853d083e2dc479884091262238c3d78f6b0f5a205c0c38935170e160c7c389568b431ec441087af0bc6168249ac4e91dae14145c789e9172602ec2e78ee692633abc498491391320824100840906b20d4c48945a181b611043b485a10999244e5b8891314d2255c0c38587033a1e4c78388f1126341d40c38fc703b624c406d88e292632ddc5d28b3d172624be35e8ed8922729a44898956924b1eb405d85cf20dd244e1e685871e9223c60da89e891a7161c0ce4899a05a0112369cf5311323d5a368c3210da61b443a048b78712070c1064899807605ba449c5b10b660e2a445cd4704d6386243ac7c905ed21a62ec8f5690b702ec27c8118905b14643f78516901316f40fa47ef8b16216a3f2c29d1bdd1f6630686668fa71764538855d1ead11f601980370a79039e29a80e7032714d40f981f1032611f23becf8d0e891d967b186e38e823e443a141898e2e346a022c18906b201144ab46dd83fa0f5420945c3883e222a048c1c303e10116022809103122e72263c3e121c511462af856d08f101160c48ba3008a06245cc432f909617ba022c18906a601145b841838e161d94187404583120cbc36e85c313d2060437885c50a3a16042ee8163110606d40c187930f2a3dac1e48f0710621e8432f884b03b6073c7f990c5098e011404680270212114424b80e5084e200c3be45c38dc6170c0c48a688b8706242e283e10b86058c44187950f421f4c20781fd0fde176c47187db171d1f4e3858ba90ade0f846e081ef1f6a1fba3b2c727081e3702076c44b01da1382371c189012243a2197c32f02c6170e0c489e8865f06241a990e516e1062619785c30eca1b7c2e287d302ca1b8c1a9818913f11f4e0c4910e8f37184c3754765831228c22e1c189147914d60df819103dd114e2ed8f68865f06240488a39031202441ac892503120244880835906a60cbc29a8a2f0dbe059438883a513ee26b40c083d503863c041c485c308a63da229aca2f02ca24f429a8765033a1e4c3ee89f7147643645004765830227da29ac6df02ca14d41d483e114ea2a040c0879b1d6d14d60b28f3d13ee280437c818106160c847808dbb0b86103c3f7432f812206241a9832f13ee2254500432f81220d4c1ac8189065e28ba229cf050e590cbe4fb816502fa1b7c780893d0b8642dc51d88991e590626048835906a606240da832f127a114c3ec87d30a6a061c3b28161033a3d243ca83cd0cbe3ef46224765830e264c4c385cd02ce1d923ecc535030e22544b58fed17d11f4e1eb8453065e0624048835906a60e943f785c3127a06d429a87d3130e1b7c43583a312851f4e0c381b502c206743ca87a10cbe07447de83a3165114d64ae8bc512e205f40b0889288a70d641978453031214d4048893d036a262443583a3128914d636f898888a706242e4835901220cbc49e81b502fa05840ce87950f42197c0e88fbd116d0cbe0c481b506b20d4c29a832f0b92114c4b08bc902fa1604475819d202a2ec43ca8f6b0dae3da43d0865f1096176c0e78ff30bde125c5df445386b206240ec90f3065e172429a81b52202114c3e98581033a1e5443a87a11fb91f4e229835903120764879832f0b9214d40da898b0aea1d944cc870b0fb21eb43e987a10cbe260c0e885330bb63eba3ecc35920ea3f1c4b7895105f63e02229c35908a626523e9c5750b921eb478387a10cbe211c0e78ff3092e0d1a3b2c1b50dee0f3484c87ad0f5e1e8432f87e10a663f5c19e4453831207641ac90f3065e172429a81b507f216040ce87950f4220b40e8432f812231320c4c09106b20d4c0c4853508a620241c8840f08061d945508bcf188617342bd83a51662) (ReplayFast.packedGroup 6 0x3922034c383043e18dc393400180d200040354071831a01c40d84c0987ce02425f6c1f103e616cc87c4be98e161d04371855d01fd2f8e37e86f906452f7e0ca83ed03e517d628485f50ab6157c27085bd03d92f562e590de929b090c4a64bcb8b9e3fc23c7c1810f1d11a62bb8468904f15dc413407b8b1601ea290c5872071110e2e4908c82a314840a84417882e110a5e4c6470f9d20f62e9883c83f3062c0fc48eb813e23aa20cc02f08312f162c39118977f07f48224bbb832a419a2d4c5890b511e462c88790975b08045ef44cb89e2110426540a78b82029c81d449d890212725d5c1c30bd61c442ed85c09737070c0f64b918902250a45ac74911692e262c485d11ea52dd6129822096e716fc3964385870a17020eac7a903a92a5e2e68a9696271bf45894b6f80fe164c23a436b8b8a0dac4ae4b538376218a589c18f0ae12b6e1cd81bb03a12a761f08014953717bc7758faa952f059c0da8d1894f70e7c0b385cd19e129e67f29000891b0f4c20940e981d2123427045a98ba214f21b7c3e920a10db61b785a906d9218e2bd886294eb191c343861894e716446804951814a1a2c4a840cf8022033a18cc0370c620c6232acc0f18121d24606400f801e1952538c749182129b63a48aa294d70024005810094cb2dac5b18a338e922da232ac6550c311f0e02187c28fff08543ff461584f2185400e4a2f806a0c6a50fc09f04e528063168035044127fe3a68ada93fb06f480549fb80fa083a12dc62d04b600bc11049f78c1a1a824f8c9cd0e96272a17ac27f05e9274e24d8b129363283c5098749142926b6365814f062d267651f8a370e9228f24c9cb5301b6236a4c6c04b0471262e01f806480c7041401f8062930f3b4439c49838afa2ff24b7c04112dd25fe020822e8c7b18f432e497180860acc4b7c645045925ae2f385e90d89258e05286c692c306d42e481ce92bb15d4862433b8cba20ec3df422b8c9e08aa19cc33b0aa60ce23bdc027084e1dec060475b8d0a1d6a17ac08f05e913062368f2085eb19ec14c82f5098209ba4a6c043129925461668276929b18fc3e1c29d05ea1f0c11647df87ba1f7a4a5c591040a3dca4a1c44109e213323efc1fd0fbd24f607a8fac926f176c825493589de42a2498c5331de23ea2251c57709451eae2a38551068e1eac0ee492d832a0f640fe81f292271a14478c6330d4123ae01a80d2802b0054305c00f0c16088a239c56b0aba11ca31ac6310c6a0c3a239c47908e604f428b48a18d16432a44fc5db0d3e1cb244ecaa91fbe2cd200ac89d0c66005431b830e913b005479e86f90e161d0c7c6867f0e5a0c3c2ec86ea90ff12c406844838c66120c110486f805e0c6a0fcc1f903dd21ae1cd886a907b14042f94791840e3e0a3a3d0d50cd11ad6022835e88fb02641af445995e60c2c58643bd8cfe18cc3e94015881e005207fc5d90dd203fc7a9436b9dd6074a06fc7a120f500567cd8f3d002a037a0a5cf150d163b2c2e04015829611f479e83a50e161d0c7cd801506d60d6402288a70d6a19fc3458e051bee0a0470c436b85f6129c5d78459168900567cd8f3d0296026400a83a50e161d0c1ac8045114e2ebc4fc895f0d6a0dac0b086070d163aa46db414b877a02640a546d39676098c5ba44a78d1609d21dec3bd002a0c2c79e83a50aba3e0c5f843bd802a0e941de84a68d6b17643858f8d0dd21b4c39344a78616280a1decf3d1f36037c1de857f002a0c2c1d283911e7a15bc1ac85c912da06040b0878f0f2a1e840e8908d036607bc541447d88fa0e94585447d9f360054580830b15e111560e98fc502350ef67cd83a5077a005220cc25304390ef65e884551745005679e83a50ac61c2c3a185e9002a3c5434582791d96002c2e085d9008a087214ac18103af1604475414b9e7a3e6c06fc0df06bd02d600b8174802b005479e80b501bf15bc2ae821d005e00e40d840b5802a3e6c1af40158f223cf42ae8f9b074a1b443858743081a0d6402285d90e4e1ba400a8e511c8a092c713829b016a106423e8222802b3e6c3858743074a1b4479e87910ade103402285d90e4e1ba41ac814b05220a540eb80df03e6004c00885630bd200540e48660852b0ef414a82a31c590ef673482931c69052e7cd870b0e860e943688f3d0aba3e0c3c8840d008a176439386e901320d641c885630bd220f405a84191d5a129c00a86150d66198423e814b1cd20a04743414b8366034c07381c90026054c080853d095a052c02983bd14be2d0c1df8b4a877b1ad44e883bd12951ad635a83bd133a0efc4e946b5925a0efc4a643bd8b92058467d40158aba120c3a38f8d002a0ef2253c5e90ac63ab42b7855d208a1ad4241874701a605bc0e484a70a7902d637485d90aba2b9435a84830e8e3e340b780b4907b3e6c38583a50da23cf42ae8791081a01142ec87270dd2158c2f4885b083220f4572485b9d5a11f4065483d9e7a1c2c3a186b50fa7120c11146d38aba1b4a3c8c7250e421c2c3a1867f1e7a15741c18359008a1b4e3698f530c621d1a3b9c5791f451d1e00d8f8c8bff1b7c0394483801e3e3220cc4831abe35ac14084191af5120e241827f050e106473544839c8a0a3472984198c6605a411142d18b9e02fc0ea41d78c9e0b420e6c1cd0b3a075a1dec16f003a02d620c853c81330264534886f173a)))) (q (q (ReplayFast.packedGroup 6 0x42560ff85fa83c303840c381e09e7f144479f502b840a3e7a7c3c5851f0d3d0606d85471e8134761038f9e8f57206c78381b521951cc62e787671712057420f902b039915b6284856c891303841db81df0f5634720b5c07f0b26175c21687ef0a1a425423a816b0e62031c24440a78e16029c39f431f86860c7a223c44708f144f6009801701f544ee6098c4d0e9a314a538d13b14e2305289dc74b0e9e313a038c009002605d403841d583aa20ba2e2c5c50b8e17245105139830e418a818c1b52062258289bc0a504f5037e2bf85c901be110a89acadf15b32b643a48ae0a26707fc77f513187d6070c8288ed90ade25440fa50e38c5a0882263c4c7002a438a859d0b315dd44be3f4836c9b830294139471f8a52148c0ba46cf8e4a1c7a0b6c58d02da3702190c6cf064144b601f8021020a01923dcc6210ffe109c40187b8a257044467151299f7a059c41787a90399430605390c0a24f070c38b8f5b12a20e2a892c58b02d1448e3468278a243004411c511f8936030e04680c2a23b010c14e822c8097012c1268086a2331a3413a511782c2219a86dc81b1e0e41e27d8c5d90e161c9a0a9c15302dd17d63788fb088fb11f41ae456d81e217d40ff85af0b6613842b681eca12313d48488183108e436a88ac7170e7d0b3e1a482ce818b019c0b28428816310543dc87bd100603143b88427016201923e0c00d00160dec3e051118042187424d910f88be109a167c2cf049608d2435c1bb10d5442e3478276a1771a1485d510782c61512882c16310cd43b60de83af03bd436e0f081df0a96436a2a3c81b1e0e41ca0c1c7b1030620842a384d08d6b1ad41ae45f583fe17d2850c57521d92f562bb8bd480e3164c0384ecb8d1e3b2a0cfc585033d24c62e6893090b7148c42d509d8bb242822d0c4f30b4133ae2bd8ceaa0d315dc84e4f1189d63c423a2d0690e89440e27a8c3a9d833b04396505581b641542675101a2020e22827c7410752036c27a859d0a96151c82785a721a1424627a9020a06b000c22590349b570fa484848cf919e01745664433976610cc1114d279a4e04446d551018a52149c19150ff978203845a2503ba0761b92657ccaf0b81408640d8f0701b607840ef8551204143f617488ec9eef03647bb50fb806a0c4287cc55f06a11076292841c863b0c741c450f7897e12ec2428518a1df149c37550e785de2c02872c4f517813e9e2f38fa6a1bf200c42f507381b641cc2a884d0a17306f485c50dd87d21b8a426c6df1fb9167639f87410d460ea40c181df0b3a169c1a3884d099d436e2ce8346a1b31bf41ed8744a197120483cc0db20f1060e3d88f071042211c0c150b981b242e2862c441037a4412861c3a305a13b4676881e2a17f0e7458850b782c614ca565cf570a86162c7904ac5958a1d2456550b5807205d2428c6df10a110ee31c843aa04f1fc43df453d8a7a409c7ab49678072087231ac63512cd41f636b907ca153061c1da81e0a12b164c0b4508d87d2420e680855d1e7941ee0da81610a8941be120896ea0cf3c1c794505f93da059451a505d81da1b2282bc7a905a1119622084eb08c928561f48ed893df28547e489ee9f63061c1e48fb09fa7061c1e48fc7044a3f4a82ac8230f6a076a826cf4b1f9d412e0be8ed503b5411e05d842110b112f625e84b8a08b16640e94437895a10da81dc60310e13d267a481de9b7f1bf4468c3ef0e8110ce21985428347068c6df88d0a07302e40e949d1876e0ed44e8452f884214bc819c4eb210540ae2409055093d40a660c865915a53afe2878ebea03b036c240909503a540563d488229fe3196456b4fe38af21b7c7f14fed8176415c5e54fe3836a059c1cf8d16927f0ed45d7452f927e14ba7eec4210a5d3f5e2408f6e9f8b14145ff452f8af2172c2974faf81b612047d74d158dfa0f9484846679a2a199a7dac58f1e4d3ebe0f0904d1edd3e46347848e9f1f13bc7734f7785d2046a7b9ce91093636027b7c4ef09993d9e2b1873e9ec7181436147678b121d9a7b0c58f088a141423a473188361cc2138c711071609c4350411d8f0604727a0c783023513e627c8f408edb0c543b64f499e12046a79bc5e31e6d3cee37e873e9e6f120406d84ef1b76076c2a6878d0f593c9e28285f28c5318a43334f058ffe01043294f0196c60b8459742e596c60b9456c4edf8dd23d5a70ec75d0f7932262838ede927f20844154835904220d230bc3b7075e2d2a308c6110c2e1bfc64448b9927e017c45c42cb807a0b2a4b4c4211c3918d62108968886b18d421a47479a2a1d1a3c3c78702393bbe01c82209dd700e41304651846a08dc02786509d9702ac13d4ebf8a12123a041c0db0999012602480829d630f6c7bb4eaf8af2161c4c44e878ab21702734c63704413986385872c882f1a4c2514269882e09a2728c3d71db10f0e1e189fc863b0c743754e35914e0072716c0db212d389e02e903c8f37181c3cd4e1981b2077a6efc3df0029376613183729b8321e40d840f78012002c07b4dbf83460bbc5544dbb8902036c0ed8d1da09a133268dc5cb1e6d34661f78fa099af296c59380db11b1323613c86070445322620d85250ae1312e50d86591371310e3e7862913ed303e2ae856f0dfa1652606c5570aca06c243bc87721dd06366bb852d1a5d01ae035828d04fe3982035ce7b050e) (q (ReplayFast.packedGroup 6 0x11c4af85c90b020d1c4258f6b04261f1c5cd493f89ca2f1c3e28baf13f2011c4af85c90b020d1c4258f6b07aa410c3e3c1791f091f164fc804712be058c2c081bb01062152176cbcd05da1cf45da477997720174806903c8e7b2a742244679977a14ec5dc45998bb21702176cbcd11da13944fc804712be17242c0834710963dac40888490f420fe410982ed175e070c0f883eb18110bb636b89f9008e257c0dd83971e9e2f2c0ae8bbd0a76175c7138bb8808f0bb402386c917a513962cc84fd17710bb65da818509c9047e176811e8b3313ec87284ff177911262248bd289cf020c4fc445582ba3ea2224c74917a106165e88449008f011c0c28a9d1769061606f8ba91799037e02380b783f629ca023c0df179a011c76088ec808f037c5e68591008e13a4057c5d50be5011e4fc873d176a3bfc5d7839714ee24fc06f8bcd0b2206d402380af168a22145de85cf0176074c80e879f17823c1c35e81df01ae433c27140af93f206d478480bb1ffd011e4fc873d176a29dc0da80471e12020e05c8b00808f27e439e8bb51dfe2ebc1cb8a77127e037c5e681b50e6622944518455016e02e405d80af177a142c2808bb91782110406d902121da1e7c3d687b10fd2208426880830cf216942cc837306e23d3c137814f0f8a1f1c3ac87f100ae06143bc804688ab2d14580873d176a0bbc08189f91dfe2ebc1cb8a77127e037c5e685910bd2229c38585d508aa439c5e380ff10b60e9c3968d6d05820afc39f8d250ad63e3406d868309ce2f02873c2ef13f20e5c0da85cd1eef3f940e944558e1627e40da88a70e862fa435e8bc71782173406d84549dff27e453b873d176a037c5e68591036a229c38b8eff11da17542f984e9160202e47848b4521ba03fc5e88bc71fc62dc2784ce191e123dda827c7891eed11564fc8b0121ce02e422a501d836a02ec277901c9fff17cc2e98bbc9eb33b5c5de4eff81be2f34760c20514e51cf606f84e58f222f3206fca7701be13948b246d584c637d22ced0b909f64202272ceed0e7a2dc46ef89f9036a229c351818917a215fc3858fa3178e163407f86d521462f0487f904f0b3a139447646d58bb21b9c36a81551ead139627884e48e7b2dc44fc839b22762eba272c4ed177205ac5de425d873e2dc20a9c28d1a15037e53b8bd11dfe2f1c0a984e511da037c4fc85c9036a2dc489d825d175e1eb4783839b0f42211c0e9884301762ee43f78bbc89cb2f443a78bb51d82037e0ae8b7117a215ac4fc81b5002a44ec1d483df0e7a2ebc1cd844301be1e7c2748f0703be035c27290fe9d8315742b78bd10e9e2ed410186f90df6229c0d8807f0e16176400a853d08063b0277fca7717a215ac4fc81b50e9e2ed400a83a907be1cf477f87ad1092077c4ae80d721fe13a42724eff93f2197c7de8b709c330edc70c425d802a44ec12e4cf9880233e40454c098e9a2f4a364c74b17a1170e0778c0888931d245e9425d975e0f7c85c8b4482a71d3c5da4071885e054c12e895f12962f340388a77037e05d47ff425d914e054c5e385cd085e06cc28681630af611245e6807114ee07040e1825d175e01dc8ae855310f511262bd81630b9a16cc4538eff2266163c1048a77176a05f47ac86c900de11242e184749eb317345d7893f072e4412038c15300e22f1a0a9c42f0fde05ac0a9407180e2059c5b8407180e2257c0be8f5910f721ec3d14f598b9206cc0e88b0107462dc2038c52b085e01c48b2445786f20e9a038c203178e15d44538b7100e21b245d7886b0dbe2f42217c5bd0b661434217845680ef27e42e481c3175e16f40d98f591782458c1a384e909da2ef48ae879f111201dc8b2cbb517531d3c5e84457819212e203bc5bd1eb22f040e18baf0b7e229c5df81fd168a45845e98ba908ae15742b5842f00ee11d28aed15d03a1458e0e18baf13f2211c42488890f423d3c5da8bbf153a2d145e99161878a1aa43848738a2bf1e84221915d873a2c0219fc4ad067d456e26c86c4a2b318dc777510f8c42443a8abc1c30e2e0fac1c540058c8a19ec1538004a2ab06d406d904aa2a740b40d48766a15702ec8558854a2a33c54342879d04f1453e28b853b0a3145363788187077e160c06d81bd03c716840f1514b96d20ba448b50fda1fa2d120d1c1a316222b1c17688fea293350c0828ce0927f0ebc49f4b138bd22c4a3bac51d20021ea43ba4f9f8baa3e7a8a3cfc92232129c39f492d81e224b28a2c0d10bb63ab23a3c70b0e8d095612a8f7aa2871d6c18750d1888213cc06d90d0a0cf152c833879e9fb317347ec514183ee3fda678c39f0b9233c20d2c1af034a15c2356c29f0d5944fe22085870eea0cb47c3513b87ae0052016c02d02e9432e3788fd2a17f102400a501983760e746ec50158fc23ae27d9ceb7218e1e3a707d0151f5507861d9840119f2078244bc161112d25ee3d990188a7b21e429e41f583de3ecc0fa490384ee0f4c13c48cf872e42fa45cc8b9119e018402d8902917322e44bd4ba1892a1174213434f8abe0d3c0274a7194e244ea028c0090441013e028823b009e15c25c0cba717021d3c5d04d9f8aba15bc0d8835e9b332d0459f874916751f966cc8e0f0fca367a6cccd9905420acc6f54d999b360a7c6cc49e793da27ac3a489e682b706fc0ad446f88de19b218bc6cb062d0016116800504dd) (ReplayFast.packedGroup 6 0x112e4fc8007008e257c476902d178e2f442e690b710563c0c0228fb915750cc62e98501033b001c476804712be27e479885f9178e080457d8a7680f727e40ce8baf0376020c003804712be23b45de80bb03722f1c03d844b0f3e1e9478387890232389c06b8a7708aa402c1e1906517820ea45a28bd30d7a0cc43a2444b93f2173c023895f065f3eac5b8407b93f2011c4af8055010623b4023895f00ba2ee44fc8007033a2ebc0dd8bbd03722f1c7138a77089601ea0dcc1630af624c20cec1b90106011c4af819d14ee05f427c848b1daa0cba245c8ed008e257c02e848a89f3011c4af858509173b5c5dc432f810627e4476804712be001c57d8bc70ba216240da817d214e076c5e080d70a0213fc81a8ef6837327e4476804712be067453b81b502fa2ef40dc8bb90b0a017419787968373067453b88ed177a27e4023895f000e2bec5e380830ba216240dc84551e4e2f0222ac0bb0f561e0c49a44318ba2162479341b9833a29dc22588ed008e257c4fc805b157606e403dc04712be23b402d8abb00a62ef44fc800715f62f1c0418431017606d47d4879f0f562f0428287b71ec2111403d80cd0a7234e2225c8ed13f22ef4023895f036a05f406b81db0f5a1e8402a8fa8833b020c00389f9008e257c1008f7502f206747f48bc6833b389c041c00713f2011c4af88ed179a17242c085ef10921e8432f90b7178e112c5de8455033a2dc40b08a9b175e070c1ea848b177214ec3f7808307221b9c3888ea70711122e2f7884b1ed641b20cec455008e2f344768bb504262dc4023895f13f217bc42987fd10963dac42487a10b0217241cf8161153607345d7819d033204440bc8ebb080111562258bbd008e257c4fc8bcd0bde212c7b588471e0e23b453b817d036a429c0ed8bc101ae13fc7c38bb88897011c4af89f9179a17bc42487a111da02ec225805512c1112e023895f13f22f342f788490f4223b453b844b175e06ec39e8bcb072e2ed2225c04712be27e45e685c90b0217bc42488ed0176205c3d0832f21560734349839120d627e4023895f179a17bc42485810b92001c32f90b70bb22f1a197c04712be27e402ac16116e1001e4fc804712be23b436b800714ee05f40da8055065e01745dc844b179a17242f7884710923c1c3d081db020a0bb40e78bc702ba162c434444b91da011c4af832f00ba2ee40298055000e29dc36b8f5913f206d4023895f017610c45e381630af62164176841f0f3e3d843d58bc0886327e405d85cf036a011c4af817d17121d9c20f815d08623ea43d687a515f2076c40c8bc101ae127c23f8edc865f01544fc800714ee06d4023895f02fa1b5c4768455178e0cbc5de85cf0176112c5c48767083e05742188fa90f5a203c3ca87a515f2076c0cd88191782035c2c2849f09f22ee423f8eda889727e41978bbd0b9e01540038a77008e257c0be89c117990cbe476800714ee015422a8bc7008e257c0be86d713f214ec5dc85850896066c0ae876709162f34408832e889723b40038a7700aa11545e386d70a7627e40da804712be05f43c98f6b1e0e212c85381db0bde2f0406b8bcd1dee14043b3844b010a000a22ac9f9036a011c4af817d0b9a058c2bd819b0f261e547b58f070f42197c42590a705da3ea47f985ef178202b45de841f179a12142e98501097101564fc800714ee06d4023895f02fa1b5c476845500aa2f1c0b1857b03361e4c3ca8f070f42076c08482ec80ab23b436b84e900aa3cc45e6445593f206d4023895f02fa0174089810d1772076c3d687a105da2f1c02a853b179a2ef422a876685db17340b181ce800f001c3e2425d808e257c7c289f880b302ec0e683910fb5001e17680d70dae27e4023895f11da09745e6873101ea2d1402a85ef000e212c4298bb510223dac3c590fd0916046c05d8bbc80ab13f427d8678800f011c4af85810a5627e445288a30bde2124425885310223dac3c5848b177a02ec08d811905ce016402e80551576001c0dcc1610131001e40b87a10b9242ac2188fa90c4610a40db81b9000d1cc6023895f179a1b5c4fc88ed178243948a785ef10963dac398815d0ef22ef429d8cc88ef3011c4af89f90bde214c3c58849102e211c40d80bb090229cc7b78b910232107c21f8bb900a6162c23a4731808e257c4fc90e50bde212c7b588111092205c423881b17821b5c2458bbd14e62e4420f8bb90b161502245c6d7008e257c29d85d70ef109762c4848b04ba139c5da448b8dae2e243b3815d083e17442c482ed01ae27e4476848b039a1e9457c8789178203d47138bb521fa046c27485f289cf08047c1448b89ce23b2176c6d711da0bb43e28bd10e622ebc245876702ba17444fc88ed0e22139c80181cc8917011c4af8731175e1d9c0ae8b89083e1e8c57c8f6b1782234c0cc817900a601748218bb907d60f9c245473197121d9c01d85d10b1227e47138bb5072e1d2c5e98fb10be612ac84f84e9177a141405d87311781389e100902c999341b45dc40838106073212ec25d13f113e6023895f087e11145dc858509f12be63d288190f462044023895f13f229cc5de853b1772161402e84f3199129ce2e780bb1f1d1f163e28bd0927f17842e6851d037640043848af88f8b1f145e347c780ba40123e2c6df16e10bb64768bcd05da2f1c49f88ed179a13943e28baf13f2))) (q (q (ReplayFast.packedGroup 6 0x14b421d822f865637cc1918335068a37a4020863f048a08ba21dcb85170608f62eb823c88671a4c2458475006a0874349848b08ea00d45d98e010c461cc466f84331d5218b431c8dfb1bf21d840bac02508be10a4887852b092205d400b87d088671a4c2458475006a1cc466f8db70e7a37e4790843b096610ca39ec693091611d401a8bb31c02188c39e87618ec221843a247598c5a10f23a2c23f049609646f48dfb0c7e117c32e473d80461a4c2458475006a2ecc70086230e52117c12c8dfa8e63095c36c41218242424a36cc02f0439049604d81248d93086c31b843d0d92094424546c984a211d227cc4f91a8a35041428d4c8d4f17a453846a5805e2dd233cc90b017e231233bc2510705190635280b9017a289a27cc4f91bfa0a0c70b44f9851e0a1c6fa44cb8996034426886410c6613e4754803d005e19e413f8db71bf2337c08887211c0214b433b89108d4b243405f88c68cf303442688641099619e43908d508cf30344268864109f200f46a484cb0c663aa4694852d070619e448882ef008a302a33cc6d70cef1c9411e46418b4a0a242fec27f1be916966a2827d1a8113e613084ca89a303442658df11a86134414187251c05139686f85fc89a3350c1418e030e4218cc7548db904c2384411e803d1c0e14b448880b9017a2882265c48b01a211d2245c48b051a0a1c6f8448b9bfa09fc70644759a8635341408d4088cb036c0da80b905de046c3c1878521b61e84822445383fe0cba224c1ff1e550e561ca8dd8884b163c28290cf211d108e4ff8ae2847b00f411e4333977616fc409432f81de2f7a12ec2130422062c82141e38b9a058c1d7839710cd046602e84f3023105e60c386f7079a078a049c44109e61342041c74d0e962e7a03dc74916fd01de1f38cd280e30ed41df8bd880df0e84170840080ab058c7f94047808e257c4fc8055000e27e40378bcd0baa01c45da82091e7e3e0c81685f90db62f445dc8573178e13a42848bbd0b9a2f045ea842109021104412882b104e206c78188190cb213342328ee71576035c02980ad0602050a038c06f179a1754003804712be27e43648bd31e7e2ee40388a7703fe420c81686db07d62f1c5de8baf17aa3bc480040718d922f4c023895f13f2229c03883a9076e2d145e88be911c22dc2038c9f9036a011c4af806f179a17540038f3f177216142a2406fa2ca01bc5e380710f3e3c1c03b8baf0892011c4af8a9d002a404c53b4071808e257c4fc85c900e201bc5e380778bb2229c796844880df011c4af858113f2172403787951ed61e8432f884b21423fcc2f786d700ee29dc4b08ba9092e2ed48af8bbd08a62eba03bc06f0f2a197c85086d7000e2ea45da81fd00ee2ebc7b483a507aa1b740e181f12286224a03bc9f90b9201bc3ca87a109f101be023895f13f21724003806f0f4609740bc817d14ee2ea45da81fd1eea01c61978bae80df011c4af89f9105201bc5e08f850bce27e42e4804712be16047f9841f000e229c0be8a7701e201c45dc8bd5177a176c281848509c6138407684b9096e19342b080c9018e1a7c7998f790b8101c6003804712be05f453b80f10aa605e42c0807703da07f48b2406f93f21724023895f0b0220a47f9841f21421b5c28e85dd000e01ec5dc806f00e22f4c0418bb504ba05e42a9817d14ee07f45df8f75168a2ebc0dd8709111e4582041cc0900e301ec5dc882921421b5c4fc85c9008e257c2c08ff3083e01c442487a1108e206c037862706662ef4276842510fa15440bd817f20ee1334049808286671c2c4fc85c9114e176c393872b0d3e1a741c88f8d03a2110c0dd833314ed01c638589f90b92011c4af88a70bde13b45de85db0e4e1cac34f869d07223e343a083a9220a29dc54e916480df011c4af89f9000e169c2d2847f09022ef42ed850d00e212e405680c9018e2c04176879f1e0e1f9c2118bd30bd21c2c2e085570ac214a423a806f1c69108e023895f13f2001c3a68bb51ed22ebc8328a770fbe2d140cdc3c5203101ee4fc85c9008e257c41490a10dae2f542788bbd0bde176c42487a100f6169c0e88b0107420e745da8f69175d01ee023895f13f213c42f788490f42211c40d84410b9216044148ff30846428431384cb128601ec049808302f621f2049c08d01260bb2041c51d13f2001c081804712be229445187590efe020c0cd8fdb0db22f420cdc5c90bba19dc352880b036a038a041c5810bba1a9c32080e302fa1da203dc03f02fe066a003c8ed00f613a40038f31179a139427e84fb21ca2ee45de8485088a10b42c585d708ea12e443c9092800f01ec4768bc701062f3427d8bbd21ca12144fc804712be001c57d8a7702c619e45d781c3175605cc2458213190119e6023895f0af6001c4fc85cd02c614cc41787a909f306ec8ae448b8e222eac1d283d52201020e023895f0af6001c4fc85cd02c614cc41787a911da2bec53b807b09d217540418bd10be62ed43a5855d20022f4c199d053175d06762e690b68107175403d84e9033901ee5b888ed008e257c03d8bb513f2020c5de80bb000e0e7c0b081cd0f461f5c199445582c2112e7fe81cc810701ec5da8083000e27e4023895f11da3b5c5dc8b7100ba0e7c0b0819906631e543ea833280f7020c4fc804712be23b403d84f906622f0476b8bb900ba112c100915514ed) (ReplayFast.packedGroup 6 0x1b7c38241a18402295a0bbc3f106aa25144e4817703420fc459a80df1552076c3a486ef04a62bc4377817d0b0e0584469832d11022c2c2ea8f690dae2274382425382fa161c5778b09162e05847f7865911a62ca419685d911023f0c7b441db82fa2cd42c383f11f36037c5548af5163a2c3c0b08fef0cb201844698b2d0f320cb42ec8f0311023da436b87050a9e119c2748f3104d105de4e48b350b0e0fc41aa8f9b01be2aa413483f90baa3cfc82d88d502ee016c8aa8431164906861f88f9b166a0fdc0d089c902fa06f40ec825315ea05847f781d711a62cb459987930ba210c479f8f0719ae076a129c587037a0f1c2a2816115e1068659a83f70b0e07641f88f9b03422c7457589c3078e094a0d0c3f707e23e6c59a80df155201844e4817d0b0e06843c987951e0e1e848328af51fde075c7d58b2d1666173c81685891646082441e831287ef0fc41aa894487e3037c42b89c88697082488d411d81b6151c08e4227837a412a06fc0df044e0d4c5888fa120110aee2e69104844f0d2c1ac8b111fc2037c15d834b07ee334c1ac8b1107e2402452b8b0120a21bb42b18ed90d460e442c885d50be640ac3888b110bca08fc1da8187044e124c76b89c911aa2c6459281b521a1124e4e488d5163e2c941a0c5cf2039089e0c38b11076a0e4435e84d90d66134c57288070b8206cc75987af1e0e1f843f983410802089c14988410f86369a1f8c2bb0696037c1ac8b1107e240221fbc34b05762c041fb8b3915ea2c3c7e0889514b50fde06f82bb06960d641d383f18b2217547c18f471e7a1c2c2f981a90df21d0c396867f0c5e1bac35084ab0b510f361d58e80869b0c2c7cc434b8576037c1ae86b508fa00548168f310402082452b834b16722c0c4a389cb11ae0f348798161205e06d412987ad0b0a1e8458d8fa90a162c821a5c047128a40b41008a57030e08242c485870696273446c8161036a3f3c3c987951e0e1e848538fa9164e20f4591434b8b0e295c1e6825313910c4e58e89cd11b22c9c02e9154857b220c7a5900085772cbc7e880df002a09a2132cb030e922c1206fc0df01320d641a982170812101c1328269966a2cbc3a48b3684cb25147c08a9d04ca2cc4586889103ae272a132ca9d008e295c44a8b0a84a7058452b822b836a15120bac05d0f0e3e1a06fcfd504560d740ba8b1105220ea42ea8fc120560fdc06f8af114ae272446a839f036a0ba44bd422b9faa2c440ba835706960d3459a874b128a08ac77c8b3707520f941f88eed14ae3cc426b843f09d205f4129850b0a222c7c5928faf11a9094e3518b0b16324314592422b8b0e0ea41298aed165a0f941f88b0714a606f4115854484a72c441298af507ca0fc45748a4d03c626f2129c58707521b7c428825314b60f8c587886b1399094e1f283f114a221ac4cd424988023cd44ae42399fb21e7c3d087dd0fce1fd419c836d05261002118c5491f2d08ae0b28161138905d65728175166a08c41158b10846302641a983dd07be0f4c1188aff14aa225458442318e922c1452d822f912a2c3a115c74f165d05d610b8b111fc205d210bc045081240b20bac3f902ea0d741f78b3682eb0d5c59b83a907d2037c0ba8217137e26f444a89ca842f061c75e87af0fc22cd45788eb7161505d652b83f3166d057e5aa8b6302a31d3c5b4406780ce05d4143828102a235247718f1682a310f413686391dc9046e25680d080cf05d4143828100ce046c6a187591c15046e128825504da352a04ac217012a00fc118406782ea0a1c140806708be046c136821d005e330208dc251023504862c68f5280cf05d4143828100ce04841368d428243019c1368175045e019c09082910c4a0a1c33a86930d92087420c8d5100723304694843b10021d5c41c87ff1a7e0aec15e8d470f76353a090c287024209b410e8419043e00246608605047234fc092c24508650486143826d0242351c202830482430a8c15582a91a7e353c1158d1e80cf05d4033802504a20a0408dc25719c1019e0ba828100ce18fc090406782ea0a0408d8067024309441258dea823708fc08d862502ea0a1c785812510be21844018771084e12440a88121007e0194081824901a234fa0a8c23f02ea0a046f584d1049a040c4c58ce0824b08fc259412184a6092466e411b8c4a0cea033c23f00ce10cc0ba82870502046c1298d431b3600bc0904067847e18940ba82870cea0a0410b8265054a0a9c033811b0cba217c40184270922125412984d11a8604cc704411b99c2330466680350249019e3128415008212cc42e885f10c21d5c301823110061dc44bf851f1742443c214806700ca060418986f3092615ec0af811b0f061e2440d8151099e167c13485548967189432e422f82ea0a041428e0304a208ba219c63f08be189411dc33b0ffd08be349826d09f105d677a8df90c4a10cc34986c9045e095c128825919be122c6fd873d08ea05d43a2422f9c021894227821d04da087c004800d007200bc6a086050c1218b46db8cdf093637ec296843b10021d5c32d822f1c0212cc1228de904760cd41a289ad1be512ce55a853b156d05d642f8db7006a05d221dc0290e5110ce2198251087505d64018174887710cc21d82551bf510ee4b3873119be3c5c6fc845f1b6e09b46a0849b222220043ab821d001a086c10f8e010c12)) (q (ReplayFast.packedGroup 6 0x660058019014a064a0e0c21f043a181c005827881e7370413981c103e103be78a877f0a6a1e146e080a501ea03cc0778291056e448c13c86150c1a184c3428787113200542f58353008a1bfc29185d90b821c9c89281e9089a15c429b91251d8620b425b80d1185200bc00180df1c4210cc1468e088867363c6ac84331b151e2e05e80b914491e1e3c280a504f2181c10f40798b2601e40d847858efe17ac0f885b30b7216fc0e0814b04e6103416d477f880a056c1ee8dc1094e1f923bcc2cd12c50a663bc8def053237a23bcc29f052637fa118cf7f0ade3d6a115c39b06160efc0de8187222e08ac2cd823083bf03841db81de8ed30f4c17f84128ecf17543b1c5f9015e164410546b18d6222ca3b0c55d1dd91d7e1d080de8e8b15bc829473d8de2060441847358bb2107212ec25d01211ca610485fa8e0b06d40ef446587421192380c6a91c351bce0be81b521791b7610091128d93082481646b384121b6a358c8b511551abe0fb818b07e63d9233ac8b30e9e22aa266c1ff0db5106e2e78fec8567149420d858d16250ab62758481088240cc26682b305420ab471242058b2208147c146518b5243c45c4462388060052197c1fd065d18460be8f368c1306d47a68fce883b1c4420e460383f6340220ec5eb03861072075c1fd01d518060da8925205d17fe1ce90388b8716cc5b945a396ce0eb45fa45858d5e180435844678b922a6a231d04d039910ee2ec8f5287ab187c22f843a86430dec64642d984ae39a20adc409000e0f741f082d902b62d8a16cc3dd16d101b61cd8ecf02ce3efa003d071000e0f745ab400787ba0f845b583210a3a0b6403683d907ba178400388df0dee2da43c885d5129e17e40c083d516b2140489f8b5a87ab05544ec4321a05a0f745ae42d987aa0f745a641d7820e33020aac1bb0b0a108405d816310b101b61ee83e116d605541ee8b6303fa1b6c2fd902d0ada178403683d907ba139c2ea85730bf213a40238b6916b62d745ab8b5903021bdc28e844108421d7c418865f101a118c7ee406d80da0f744a7415580da0f744a7815507aa0f741f082d9064206045a881d716810c865a690c916790b661ee89d882b71d245b5415587b2011a036c3d507ba0f840368b51169e1d243c88b4a80db0f641ee83e100da2d245a387910e922d0a036c3dd02aa2cfc1f083dd00da0b644ed415587ba05540ad87911675056e0aa83dd07c21d245a0415580da0f741f0893b13ba01b449d83dd0e921e444eb406d87b20f741f0846700da2d243a48b4680db0f841ee83d508ce01b45a88749169d01b62e1835907ba0f641f083d503fa119c2d185230bd61634328818b0c22100c20388050bb217fc5a08ab106160e6c0aa81b11eae01b4190815a82ab06ac0aa8cff1cce090471945ff88ce0f7451945c387c20f7423389dd0e92276a2d1cb610e922d7a233c3dd0f222d8a16cc93b08ce2db2027c1fd0bd603bc2e187df177e0bfc2d185b90382157c2b7804f0c1a193c13c82d88b4707f407785c30fbe0bfc16a82db03823bea2d0c5db1f4d03ae0e187111eea0f541d281f107120e2c07586dc8b3f0fac84144d19ed613422bcc6611f1915560ce80550c4e40ea2a7c00b044515360b286df033d152640a84a082e300cc7af81708a7705847d48f4b09a105e606d81788a3f16843b485a3214d13e60b28fce89a7173c0da85e1090213bc6dd90a720aa15343d687350f1913462c28f7c899f036c279844102fa41847c344b38ba63472249c67f1ec621b2234c1691765116637890a9030e16820bac0dd02e90fde0f380fc87e306d443143cb836a110c66c81dc86c33b341c7435f83020f2a134c5c9036a42047e342659716207a129c025221d08be7178da9054a391a112c4211e2105b60da857b220d055e0c08fca81d7055c8a140df86c209a41f8816d01d6037c5548b350e02377c89d8ae5044a2c0458581bd1fa508961f88a9d14ad05b60b689c88343343c83a416d844a037c1b0885707ee03ac59585d904a6100c1d2801506be09940d0818b02da08720d0c1a115de2ccc5849063030e29520d0c1a115e62ce452c9139161906863a481a1045e2bd2129c0df02ed089606f836110ae03ac55484930af21164573826504a6154c1124459892615e406f836110ae03ac55486f108b2094c54e84690449124e06f836110ae03ac5548269166215d45818a9d09260892132c26515fd116637882532165089600a8a9d22760ea41ef8ae5044a293452c8a4f0de2094a112c1b5044a2c0c5738af707363e8a112c1b5044a432c22c83390fc640ba249c18714b111a657381871499119e7fc81bb07361fb43d38fd8886301840b1846884a7059c129436187ee03ac06f843107f23e7c1b04431962203ac06f879106bd0fde4e480df10ae42fc21883f713e22c421fbc3f701d6037c1af8207138d10c606f885701d60d7c103826887ef17b4134431389f642920d0ca53205a0c4a0bbc38304360c3a075c3f11f3605dc07581a104d10c4e52d874914a9076e02d8cfa834317540d0905a81d727240bb83f106aa3e6c59a80df1552076c4a48af5163a161c0b0865900c209a40d0902d165a3ef4075825283b705dc1f883551f362cd406f86ef03b609a2129c5cd0bfd076e55485d5128a161c0d0902d0bf213a48078af11fbe2c6459580610ec6) (ReplayFast.packedGroup 6 0x2e943849065078e1eb470287e906e609fc140888a81e72e748168b988033100c00c85d5081e0d3a00cc7fd153a07c454e89e7173a1f7c0dd80f3081a1ff420783a50722172424588490f4207440e9815d070e0064077448b881e17bc23e8bdf065e03d42458749098d122e3f288e4870f103c2458099070503ce54e87df081e0e941c385b901e6366413187e28b73103c26383878baa0d3e273855f013207bc0f9c5bf00d107c64aa879912b500661c385eb003207c40f9809904f216e4306834e8ffb1e4454e90e8898f2a742638ba683db09cc6e080a903d91f9627a8b948fc70f146fb47df874a2dda3edc5d90f833bd43e045438bb2150a3ebcdcd051a34b23eace4f1ad20a3473247d1850236523e2c7c504fe0a1c6ee47c59a5e0a0469e47c188d23d4a3ddc0352125005e00b800d01951e663a48958816b002c05a477d81ea146221ec63708791dae05c912888c705842c384628ecb103c81642dd85ba045c0858d268ec31ae437d8daa8e7f1d847c1472f95be005456c41e983d2426226fc4df09c21a8c06b8ed10e711c7e05c811e80b313ec4ae816710921e8402c47138e2e0e3a202cfe503250e4e202839f07262812202c9eb072e2de2178c2f1122d09d62028014838f09dc29a8275038e1702332cddf227609d232bc1b50ee511d624584748103199404046538ac6430230dc5d91dbd16de7788bd488530fac21444278c4a009c21340fb814a03ea2dac73f14e1159630289f68ac30084782415182a22d52294c5db0971149630586c30eca1afa011c0410ffe11840118652896f1c4c38a8f430ef9076e0b081da88f7059c0b0897488db002c820444b82c20174225443782ca28320d0c3bf03423b3a20cc5c910850fee0b084b687ab1f9c3f941a183421fb21c6ccf7048a39ca1c5c501090a41248034387858a3702018c46d00610d9e29385250d0a18cc30c434984861ee21a1c10712990cee33f88f08653149c29290b0863709344c640338b6e3d9a016c03304b600cc0178419193216d429385230a5216b46528ef519420ca463382d9195200b412b8c83063614b465384bf09362b445c682430656325464d834506450ca6019825704d900ce01981cb84b23dea019cca50066072c62c85610aae3bd4650847908be0cec3908eeb19520ca4641433b9942319c20c8c990b6a16b465384bf051a274a194cc591dea328422f84191932091c291852d07aa2b3458a8801008a092c3ab8bfd192a0b843ff40338832326462c8247006a10dc136803304462ecc77a824b1906186c6548ca1192a0f5431f8129a1be1972024c12900910c9612b8f16839714a429385b70b72072c1a1838c8397327420c8c990a4e14a41928c9b0652327c1fd83670396159462c803508323264291871f194a11ec1238437157a01145eb41cb8a52148c85a8c67193a149c294832519360ca464f83671906072c19389e08653149c29483251936327420c8c9906520cd419d8c6705120d2464a83870072320c0e5832713790e1e63384191932087438f8257194a3164088802107150cee2b28c5904d6329c01a83350832326438f8349194a3254123861d086e010431f833b20350ca62938529064a326c64e852306520e1c6338565006a195c38fc25921c5195e62c8ca5086e2e1c23dc5230ac2155c23c847b095a0b2a2b2c26b0b6e16b416c872e870f0e1c3988c58870f149c2948325193632741c38c950aca092c4b38419193232741448c83039626f22b2c24b0ac90e1e01084191932044464e85270a520c9464d8523070e0ca619490eb19510e1e20c8c990482148c1c38657008a3bd4652863f0832326412080411942117c032876b19161d5c38f4657994a014c2b085571e2e328423c845f15650e1e291862d1dea09641c38eef19422adc3cc8ca88717106464c82410082148c80d87bd0ee20194227845f1e3e32821a1c32306860e2a2b2c3270652320c8ac8ca888331064128821a883332a420c825112cd106620c82551949106664182511e2e3284296841918b215842b285570cae117c23c87bb036210443e0826d18cd1f062918b150b6a16b405687c1182e12e40a083088f8302fc50c47bb8ac2155c20c865708f23164650845f0b6a148c2d688b9191604d40a08c67194612e424b8c168f7318fc88e47b7853e41ba21bc523086d00b629185290059185622f8614870f149c29183868f4f27a40b18b988f3314b4641471fa23a08b43cc8c7c886f113c22f8461194210dc651403f807e042c032403380661c7a3ccc1e705220fd23cbc5571d0d0a3e13e8d84850b1e5c1478d5d050a35b2147c28f050e391a3cbcd751c9a0a0c73a47959e4245647a947878c0a181c360478584c6358a15fc2bf081604ac183477f8aee3e52315c76704210e1e31586ea84df19ec153896f1e4609ba1c2c387070906360c68d6e8853070c85641a78d263982067c45f085102160d380cf01090d3e2b7834e8dff1c5c86e469b87d6449a30ac0250f71018e01080628ae3161c87043138b8e0c4a02ac57b00a9151637e91468a6f036c84840078402001a190c7c1064106762bd819c809700bc02542d9805e0b62055c0ab1f2114d6055910a84bf105412f44b78b0e1512219c58d21390df62c08fce8127223404941e999b22f2a0c9c3a1207105661be81590d3503be077823f0381))))) (q (q (q (ReplayFast.packedGroup 6 0x222e0ff833290f7174c2809006845321ec4ca8229075222160b68aa284533e84114487d84260cca43dcfeb045121e65fb8047057a2652434c3ad07562d1a27fc4ff0c511c563a18715226d215e1f58ed890a701bc0af44ff89fe21b2425d05307d615bc82148359b2e37341528dc4871f0fac0e1838e84e313bc13846118c1e1842411c60b1e8520561748a6090130eac404433986720a4c1b6480987662d323dac1b50b9a07448338d168ed30ea420046f3884235fa308c6130d85180603780de8a93143c442453b82fa06d40b185cd10f60742269cfe515b50fee15e8046867b03cc05bc3fb1816311c269833d0a9202dc29d454996ba2a6460581b50b2202bc2ea84e9205624444338f0889a7311c0798c0b0a760fec19e84d3016e2a62269c33d188e03cc60583fb09a614ee3a58c4889a7302c0da85d51a3240ac0238911076a2cac43c82ef12f512f617780de834f311c0d38c0a84bb0fac12e43fb81e6061462383fb0e963124250c70b08f7204c1ae43fb830a26246238a99036a11ec02383b507f511ee623874b189206d47d083a907f70fec5cc441d83861c442ea85e507d63cf423d8ed90aba158c37d883d203d0f4e38885d5083a11ec37f869f0e4d0f3e07a88091db90cf60c28c47034f1d3c620418581e6302a07bc0f509fd03ce079886901ed03ce0798791188103de07980f70f222a7425e40f781ee1ccc0798791097903de5f580f30f2203dc54c8c4916ba31047cd8185111e1ebc3f0804515ae17d462340f781e6377c3c88853188903ce51881a701ee1b74079898884e302ec2e784810f561522079c0f7034e175489d80f3185612844888271153231245ae817d01b20f3c26987b1186a1e247da833d183d09c60798c2b01ee069c25089110e2217541d2872d0e5618bc89d83d304e206cc54c8c4902fa134c61a8fb5183e14ec5cc44a18baa0e9489d82090bf60d2c3b484a1183e30d48198b5d10461ed43798a98894331244458c34834f2fac07b81a70402175482d8c1f13121284488805d008a19b40448ce51fe2311a250c0f318562eb4100856d186a12042ef84e70abe2efc36281bb0b9e3124384888b2066324c41a41a797d626240d380f701e612844888611153205f44888c2b18920f1c42b86008c2317547cd8c351f6a307c43e8c46894317541a58c34834f2fac4c4884b01ee17540798c2b0b9e228c48881a70c2231220d3c4ef017612042e78ddf11321e7c40a8bcb09420e440d348999e0e2262451c0f3185612042ef884b01ee173c10485fb1f06408c4518c490e122a6483287ad0f1a011460f8c4708de2b5c32c8c8e914708242fd80f31856005439f83a9183e1a8c81988230f6a27f454c489384020f7407a8bec91171aa45ae46118e12184454c484b836a06ec53f44bd90a631021c4c5bb0b7a0e221eac295008d0d7e2d785bb0e5503de5188c4101ee26244298a9d002a377c54c83a916ba05f481787af0fc2311c02385f5008a2b5a0abc157218e0d7a07bc84b188103ce24883d501e612cc62040f3931228c444580f70db6244476b849107aa307c02e817301e605844498cd4800f001c5f640f781ee222c76b8c1e81ef03dc4458201153103de451848501ee222c2e98209107a24442ad85731dee035c4c4805d044f1c443cb81b3209503de4458ed7183e222c10082091dae228c2808485107a156c2b98ef701ae03dc4c48a99122201740be8227097a2fac26fc1bd0e120f1c26f44bd8dde311a113c22717dd03de2ed8ddf01ee424c25e48a3911608244888201131230d42678a98913b036c22084f3212d024e8b086a901ba024a449c0450111222e24883d5188121f6023888f1da644221eac87d14610e561ea839491030bbc202487d90fa222c44088931855226654c90b916b9224e2e4836510a6176c6ef8a9d16ba037c131839d1532224c48885ff19b242e2449c0151bbe080c201860d1be922463f38ece911f011c83a8a988bff06ec2ff488b90fa212c445888090a7214c624488b9116011a446d07504c644bc3d6488b93120a545cc488197d621a443ecc0b0e9e311a43cc3a1073e2bb2434c85322763122433c0b901bd21767e48a7090af05845cc484b9096214e3a48c4690973e6c62443b782fa0edc81740c7818e3fd2423d13122ad20e67a584428f2b02e40e641d381720e8c0e947458e8a3dfa329c71708f7070c2f583eb20a6194c76c443787b2039a0b4c1690f2a39a4565442388f610dc49040839072108a03dcb81010601ec5bd4843958a2b2241cc74f0e962b72418c47501bd20b61308bb3061d1ee614e842b0f71207e020863f123d205e7258d73050639ca408ce6f1ade0a0c724480f84fe0a2472d480799de397c3fec7b71c511f966638d870f6e355a142c28501bd1f8e891872c8fbf006406f4799874a41aa3bfc5cb0efd18d62c3907a8c4718d44b2460d81aa446439645ef8bb21c34373872a8b731b5c43542ed836a05f443d82ec8b33177c24081bb0e12202a263c39d16a50a3e1ce83f0850b0a14263859904fe0a3a2ccc4c71cba0a246b344c785160a341408d60869f09ac1a7826089170a7471443878a4616621a7c02f028500664f48019069e255c3c88b9d0e922e8a1a7c623174907560b385cd03aa3ef20f8c58d0fb5006600c8a69032e11f47cd840d08061f7c0dd840f0722) (q (ReplayFast.packedGroup 6 0x14dc6188183122e05ac27d42f18e162fdc1fc804707ea061c75e87410f5e1bb480a417b84722fdc1fc8059067a03c42c68ba303c6057c1d68c4d0b920e5c0dd870b1026011c0bd815d05e2452c48b84011eee02ec3fd8c31109e1fbc20c8c2282f70c2c1d68397067205ea0f1cc4d00b20cf438580ff0bb219d45f481e307de2a8c02381871d7a33c43d7815d0fc23d5c75c86e70dda208c77641198e163cec37e818f0b1a03fc2918f1321461b9c08c42f1831607dc2ca426f896e1b8a11cc059067a03c42c683f90e2e08e4551867510ba03fc02383b51d7a3c1c3f986ff0c02057a11cc7170bd2016419e80f10b1a148c0e1867520a6215c07f822b8bb215e2078c3f914e208ac078823907f22654551815f17ee0eb41db8f070fe61802115c23901e20e4c11585c915462fdc1d78995222e2e8a115c059067a22b44c88aa117e62e7c0b0822b17d20fbc5e7423987f208ce42e835c81e30fe453883f901e2084c199835c81e30fe45388c4d0e1603c45fb8813132a0f545d140f18466016419e85d90e1617ac29181c307d6212c3a1874101e2198437d86c28467016419e83f30cea2fa20f1c3f317d1077641c837c8157263c0558c4e832b13ac81b417fa27a3b120bdc3ab080206dc3f9859b112104be5fc82951749049e0ff902c8233164c21940ab808e2e748648bf080ef011c5f883cd1739016622183f900b202ac102876709d201dc8a587f50b6e2da4551891701b206d44338f488157265402c836b15450166055844300b23f0408c8c5310f20cd403b914b0fba2fdc45788b1132a245c0b1817f02f5046622180591f8201dc055914b0a560fe41838c5316d2265448b83b902c60e2c02383e302e63752055c4430ada07fc36d80ab088601647e08c5317ee30ec6188995090224fa055c443012f070c0ff86db0ada17942ea87111f0617e42ab855f0f2e2e6c4028ebf0156049c0978865106101de03b84430b9a077404b85911f8202bc26984e90fea13dc5fb8aa3122e0e5c5d181671fb21e7c3d18f07204220a411c8f28812f01dc08c807710f20cd40ee85cd0a560fb40ca8bf7115e22c44ca891703760e5c38483b102c615ec800893f0f3e1f9c4448373012e05ec0bf889703b605cc17782f10aa64014119873904de37220bdc93f07621c240dd839720021e7c3f383730cfa218c1b886cb0f4620a444485cd0af614c431385e10dca155443886f50cb61ce418b864302f61dd20cac07710f206541f681dd00b2110c2e6851d17f6266448d81bb072e4004431879f0dae078c3e38c2683c717542c783cf1dae02bc61f8c3309d212043b4907f0835077622185d5205601dc221887908a6046608c84f7110a265208cc05917f626640f18aa680ef1fd422185cd0baa2e8c0b3839f0232164403b902b015e2a8c48b84e9036a0eec7ec879f0f463c1c810882903ba08e661d854b107a14147f985b9186104665d1816708860fe44ca836b1546112448b80df071608e425e80b9008e1e9449e8fad0f1230ec06b8fbb0232228a3fac05918a51f761dc83b1169d1ed62ae8350889311241ae47698bbe4222370c5b31ee116e62108c228b6f0ee41dd8a6289ef0ec41dd8a8489a706d40dd8a848887016420fc3f914e10dae0b1836a845302ec11443fd893638e21f3c0bf121108a62db81cc836f0e5c269419987720ec45a5417f873e173420087f50fee1e8432f8f6b20023f640e6819d00aa3e140cc88a9036e1b840bf82288327064c06f43b382ce058c4ab438b82c6220c7a5823886d705b41fe81b50b9a07443d18f6b1ea10b0e2ed8f5484bf174c1c542498a02409211cc75f0f2a037a114c05d04bd05460c08cea80ff070c1f381f480b32e8c11c839300fe01640da8fd90f421fd40a88d191f42452c3b441519746054402cc22900b23f04551423997460e7c03f822900b207ec1fc8fc90ece13a411c81b514f63f64477879f1e0e206c70c8b4707d23b6435186bd20e62f0a11cc059045207ec551407f84523b0402cc05904722e8c1cf8c4d02ce01fc38583f915462fdc1b587b50dae164a03fc07f00b22e8c1cf823902ce15d438582290b9a0fe45518bf714f6110c1d7886b008e1e7c3d187a107961b5c79d881b105221242a885930d463fcc1a38c3120ee107c27484f71876308c2228b6e84732e8c02c83f9154621740a8ca7b008d01fe02c870b045217341fc8b9f1542059c1cf8a7b036a2f3c7ec879f0f463c1c414815117e61ed479486d70a9636fc5b281df187201fc2c98c2e82a32e7c02c8aa114f63f245e7405980b208e4626857517461c2c1fc836b17ee16e42c940599746059c626823907f2097416190530ac6070c3858813073e245c023914b02a201641d98c310492176c7d391028587414c37c88570e16204c16182cd122e037c1c782ef01722f8c75380171a5d08e6626870b10262e8c11486af228221a41fc804717ee054418582388b27176c7fd423983760e7c11c433995b61e7c3ee87e7067101fe5ea8ff300fe3082244c48109da122203fc41f0b2601fc2838872832706d475e8cd90325228e6188ed718451ece75e83b50f6522662bb904683f707ec7fb48539e0e1fcc42944fb89e2308a1b5c91717ee30c40dd839709f602ec1b5488f83da37d2413c44109d6209a434c86917620ecc5a748819102037a178c2f115bd) (ReplayFast.packedGroup 6 0x9046ab83fd1c7d0e7e1cf8a10875b1d1c538436b998e342c68681531a0a0dac339849b0c4a1a621d5ccc7022a000a1bec1111b0e36141be8d5687430e84663810719a1054e0a98cc68743042c0888d24872f00d40688397073e284402286c90bb228f451b8e610e9228fa1cfca3d0e9e1d2c51b80e1147d0e5e734830e872b091c1208e3c85e7245448b8749123100166778d0d19d20a4c17987cd0f921a5478d80048717042c671434d88be0d321c4c117021636c21bec67306650ba646289d905d228421b8c67f0572035606a8711038d04a6094825281830084046912d0eda03021a6c0250c4200fc422863c86671edc813837c862f18cc35242e5811a042422d84970c421dea15ec8c51436017449342b38c9219aa024c02f009103862ea8e6081bb1a3489b40d981ba264c06c80e111f503764648a8b01ba297213dc6851d961e7413d41ed890207b2114c01b182507d60338dc283db178c3c687ad103a41e20efc01b119202ec54441bf890e3c544818388836f163477a846902410666281848520ba3e9a0c9cbff0842300a0a8c01b017202fc47c4119a256351203dcc070d522d5203bc163045101be1ee80598402104a00dc01b00b205f40a883f902320e2c38586fd01be1d041d483ef10a640ba02cc3170036065c0a883f9057a01641c5870b00de0e9c54f83f3102601da037c36f0ade01fc54f405982a201643a581bf00de2cec52f8b4b16ce1c2c4098193168501be1fc81bf074e037c15e801b032e0544037870b02321514409820f0daa2a02037c0df05c201643a5801b02a20fe403d819917ea05840db859b00dd06fe00d819707f202141c5406f875a01ba0c9c3ab0036060402c85871f6506460c881bf03e904663a8801b862e01643a582bd03260ccc00d81ed06ae1bf438588d10326054408c833d069a2e7208cc151173a054417281b5072a185c77487f31e0e2d8c0ef8c3705660fe408c433380360e2c1cb833306e10e5e02381511e021eca1b8c04700b205445f888951739006e0a8801b153d0cce0a883e90cea2e745f483ba857b0e7c0a88b9c803701643a5801a83ef33dc0828da880370c5c00d819303da07dc3578151122907de0c980df017205440f882bd067907b60a88c4e80ef1b4403b401b862e006a0c5c67b00821914153817f845a409c355401b81be064c1c5801b03ee0ccc0c5914103ee0e840f6806707f20e9c4478e1706b605fc1288e0282ff09fc1358d4480370e2c06f85eb03261c2c00d8151076e0e841fc8307074e380c0d481af1ba605fc6b680b9122905fe1fc83a7060e05441db83a1143e0e5c723833d02ce1b4a00dcfc902a20e841db83f9060e09740bf8ff7035206bc00d417f8852455c655869b17c614d400b8bab076a35b200dc3eb03861c2c1fc815104ba0c1c1db85eb10ae414c89885630df20dc4191801b02fe005c85184dd0c362eac2e0833d076a1c8c77a818c876f0b8417788dc876b02e41f3439781a2175c42d439587f22172132c52f04ca40ca1c5c151083d0af65ce8059073e44a20c9c15100b21d3c4c741518ebe05442ea819320560edc4ab41518306054429d833c832701643a58192847317342e78c2a83c71e1c12f4193876e238c0c983ed02a207641fc876709d21c2c79d8d19036a078c06f854501a20c1c17780b908ca132c7848c69041617c45ad84d71625078e2748151036a140406f80b908ca3c245ad419382a2060c19e80470b9a064a0a8c1e30baa0e2c8158151076e29a20a8c5d5071644cc2b6815104721c2c40981ff0db61cfc35185f909d2060c19e85cd0baa016402382bd12fa26144c08441084214bc83e849c847317548998183067a13346198997184a108411c4151871607fc1ca870b1026167c2ea913303fe1b6c0c1833d12da011c5ed815117c10e565fc809707170fb41da838b076e0e521c5c38b072e3fac4654397872e0e2c0c1833d07f622ea1cbc8f507170e2c1e78d1903760e5c0c1833d0b9a011c1d58880879f0e2c1cb8183067a0f3c7d08feb0752205453c8938879f060c19e83fb03760e5c0c1833d0b9a3bf40238809080a037a1c5c38b1fd62a0a1c5c183067a0e2c4b643b5876e0e541da43cd8dae105a1dac3b50e22060c1fc83ed07d21d84846874304161af41e981c31096422c80b871287170e2c02343b5876e0e541db83cf076a0fd420e83cd008e0e2c46543f5876a0f34023838b12310fb61db8ba4879f3f245d243cd927210744cb43bb869a0cf21dccfeb0d690ede02c8183067a0e7c47343b583060cf21d8d14d113a1bf402343959f8229a20bdc1df01c205ec3d841e185c207821c9ce0f206502167e4835c805700ac042438f8b8e16721bec6450d59033e31080ce809f0f7402742398b9a08e21b9c4ef0f550dc638b838e86d7126c21340558b9a0152167c04d059d0d367f18058867303cc50643178e9e0162058c02101610bc61df834c814f17a4053426f8b0e1cf2027c32f009d06660cc85a2847315ec29841d79f16452408581d682f720840bd41e38e9601620eec0d71fad06562c4854881e30fcc137405980b20cf407881838b121f6a0bdc481032905ae0b081dc80df06ec1ca806e81e30fe45388059067a03c42c683f9047219d45fb870b037631345d185c903c6057c1d6817b15460bc479d81190d4630ec24481df01c2))) (q (q (ReplayFast.packedGroup 6 0x21c2668103005608fc03283a0810f05dc12b839f096e12f4142815302ee01141ac83db010e0b2c1d58119041a175c3cc872d083e0374216877c810f05dc25b8153097a0a141cf835907b600ac0438413041a0f741d58517123a130c07a837d04be119466343dda17e0bca043c4090232021a1edc045047e0fb41dac7790bb21e621cfc4cd096e12f4015817704ae07dc165839e874307dc77a848a873f08fc0fb839f00cb3bd4032439f9cea33dc7398d6d091618740108f21089e207a0fbc3a103ed0b2e1da82f2810f245c48a82f3121615fc1ed8a9d1bbe398402388cb11be176413482cb09d2021a1a1cdb505023692054c5c1070a02a43634153896e00ac538870b0e5a176419e801b073e239c5be40658912006c0a983dd05f2009c3e687cb0ede0c541a1806508be3a6c88f8db2868734241a18cd082a7054c14680bf1d3636d474a829d0c2912266c18d85198e12246bf442b851a13bc74f8757053e21d21dbc3b708561392277c4e502a60a343db8e9e89cb331c3db8d86899b09640bb44c1808205fa25ec0351059026e04d8e7087170e2c701425388be1394129439f84520e7a04fc09f21ad0a8e25e82a31ac2044c72c44bd9d16044c6be44b784a205da095c12b1c2d12760a08e16826b04d470b449991b6006c46042bf9a8a04146ce42a985520afc671449593b2006c5aa4297918a006c47f422f852e08ba1efcac7226a0f7c397448b9cea33dc7398e6f0913187422f8025103d0fb673a8cf71cee01041f682b18ce61cdc158817e890f399c19b8e6c88d304c470b438d871a090c1208d0880cb010403243fd87fa37b2232c433133a02ec1794449883e1cb2221cce31a8a044c7094433986230b43a48c32884f087c10e86071d8d0b061608740883f16c482c441d8846254a20dc01b124d10666198c030e9a30b220bc01b1805101e6ab8ce9022638ea1fece15048a338a1facac7003626e21e0cc110557006c51b40fb880e0052066c0cd00362b1a026c04d01f50aa667782a31a0504a631f845f02510a961548e9308c23412043c0871d2a021c1554237854a08da154c45b08ba3422152c2a51b420a8c6d242a5855e0aa471442379b5a38dc1528e54846b342c68686971a11020e041884280a308dc11a860500a10dae6c38d57054e3582155c4971b09097e76c8714823b097c08e8e410546397a12fce551d1e0a9c71b411d85620aac71440879ee6126424a8d7e80570ff401580870d660e7a043c08706d60ff42ea872d0056182c20b8e730e16097c2e18cab195a16ec1878637126e1aec5168ed714361a8c46284f31ce20f0425f803d210a40b408e839e878312b41fa8e6e80570dac04383fd0baa1cb4386830f1cea18dc20c8e73144a00ac79f8a1b1e4239bc24a845f093639c467b81331ad900ae043836b07fa1754396830f0c6e39d4385870d083239cc51288c50056163c7da80af0d8a03446b6828509360b347378da909820f02015ca2514363c84737842108be126c5188cf71ada40b42c4802b0a7910663058a74882f1c3486a8a74823b231476b84b304020af408e89ae82d316240b443ed87da39b2202c2590e8d0fb62048e02877739b415183ba83ef07dc6b643c1820a33da1ddc24b1c5d026e0868da8810f0ff42ea872d0e161c44383836b0d46280c51f839f147a1bbc3c88927010e26e404d806f135e0f1c85787388137276436282e706962312043c3fd073e28f42ea872d0e1628fc377871114061c1c1b586a301360d4c0378047135e0f04043409b87fa0e7c1dd85d50e5a1c2c51f871114060dac34389d904be1b1436083c5144a3ed43278f210136085c1f643fd873e28f44ce8a9d22763e6c4d78a03008e22544f443cf93620f3c3a7874d14810f3e51c874b147503364dd89b50e9e26da043c98720e90046008800b010d026e01a88a1019a026c14b43ab879e0eaa1fdc1a506b9097e76b86c50f0e1404798825e87db3a24746849b1af90f767498daf129a38e214bc2971b4a0a4c6d04297852e122a1e7c117022236021c4c3891a0e043c668438b871636721b5c36b1cee0fb41e785d3049228b4396870b147e1cdc35483dd1cd90fd622f83f487bb3b5c50d839f09661acc0ad83dd124d0f3e1f68a3d079e28da1fac2d919ed0fb61b58e77073e0fb451b830f0baa1cb4730870d147e1cdc7368409205a43aa1f6c36b1cea28f444d8a250e9228fc385830f1dda398431b8f8d0b5e176434882cb11d639bc24d8d6c87cf1d3c511417f8c8a05fa1b5c36b073e28f41e78a370ba63b5c2598a1b124e092451683e70db6104c2fb85f9057a085c2378c4b011234221f3c20904020f7646283d3899e26ba124c2490ab620f21e7c749147e0ed62ed8e60872f00d401e84be871f3b64891874286d70ed41b542f1830e0bc21b5c36b072e0f3c1c789b9144a0e7c1e98a370d9208242fd82cb01e6050c2098a1b059e10841ca8d0487a70c3c8ac8a3d0e9228fc86c8eed217e367a1e7c39f072e0a141c78a3d077628dc3a48a3f0bd239446ef870b0b863b2c1c3804487771b240224065804201921dbcd87053e355a1c7c39f072e0a144628a25147a0e84052838f146e1754396879922450e3e3a4857f147e39446ef8a9d140627641c789ae86d70dac1dac2d9061d0dae1cb862d04b228944dc866d0cd2113c3248f1706d6) (ReplayFast.packedGroup 6 0x182c0a3822f00ea244c1b385db0332129a01fc0270e160014000867f002600fc361864b0e82183c007815f0bd202a411784930bb6129439590eb105a0e1c0f58a6a81670cf451840a98e1619fc48985db04ee1cac0058bb2807f004c007815f0002001428184d90165004e0078027000a000400980dd0d721af401f82d3013607da009c005004e1af435c800f0002004c01f83f305a601260a489fb028d004e00280270d7a182c35c800f0bd2000433f8633007e208c7c682d307de149c436850d105a0d3c004844d07f5003e01380fb0092054c007812d004e000400280a90cfe199434f8a9d145e004a054c02702a6000454e8049001e04b434f8a2f1e2e0884161802f14d6051a024c00f025a009c54e804902a60014000867f0cca1a7c1358013802603f4043c4dd0239012600780270002095c85f826b0299004e117810711bd003e09680270002001433f8087002602a40c484130e5e003c08081ad00910626043867f07c23e74080c6330cca0884117802f001e2ab2054c01300020014013812d02a612bc25280450a46095c2f4870b153a005485f80a91f3a0e2c11788de802705dc0138005000219fc09681530a061b0c3258189094a12bc25885e9008a148c0c584130e7617041f082570286028c08080130391062e2048f3c82a7000419d8004810f17a433f86470f9e18a4361847109b2141c38580152276021c02288df0a46176413d822e825b377c013403f8cfe18cc292402780020014013803f0d8a1e1c8ad84dd04d6047677a852910d900fe013803f14e20fe40a9823f0002001433f829105a60b3420980450bde08b4319825904ae088c35d8237020604b408e82f70f9a1a540c580df1dd6083413f8e2919de39640118dce846f0bcc165891d0a3212ac2c58446845b09ac000402782a6095c01342238d621862013c03f14e2054c11f8005000208dc1358353008a07dc29585ef05e6051c0a18409004e1b1453285030167244c117402784d607dc17981470cfe0a4416a891304c2037c7758ef50922140c006801f04461afc191863b14e20fe4023899d045a02cc17b87cd0d2a3c64013825f0ffe033c71c425f99a20d246744027804e36ca11bc6330cfe191c27f86be807f29c40a98001000a19fc17d83010d8a1b0453282f30c9a159401f875b22b60c5c3dd840708860aa420582a2807f12142ed82fb12d613842588317007e102c11b8371192e31fc1578cb6846b3a5c683845f1d21088e6ab8d83198e18546bf4153800a00045e4913502a606fe437800e82a744d45388bc9062e054a0c5cd571b061ffc663411d9ce639c47238cf708c20eec0c54107823a041c0df40279c7a3a4c7418de1042a010c88e8415004e053c70e420d9cb609fc6c1418b801e38bc6b68e730ac233da08ec18b1a49001608e80330bd2001400090111226176c38580d507d245420dfcda9021239c208ec001000a1a1408e8a711226176c1358383046a083405289031e3a0d4c2098f69025a3bd479281bf0a51083611a8001000a0474538863304460d3c0058409041908d60008005023a29c448985db07061a1411a80a512063c7420983530e223da41ac8f25116d08d608e8001070609ac179825703ed08b62438e2e81ab1a1406a420d85b63cba0c5cd6d021e360208ec001000a18cc538811d05f6153c797411d8002001418b863307f204743428ec907be054e20883fc823b000412c8382820f04540838db082330e0c000409b84ae21ba007c38d001e38ba002c005005e000431982570441001608e825f000a1ccc04d800f000209ac15381531dda1ccc00086330c163e3415f80de813738bc7238e7719ee0e340c54005823a097c0008a7107f20014081809b001e09ac199800f05ea0a62007c38d05f10016538811d04be000431982f3023208fc022826b0bde0b2c04d80050d3a1f6c416855b0aba003a08ec405023a096489a411d846a000412f8a71041a1d6416b8a65045a047216bc23f0cda0b5c204814d0a1a310a11ac25f0135054e11a80de800b29c41fc82f30a2e130c18a811102a60012106c25904be00043a38119945e44d453882f301360b9c08c8a64813729c404d8e03041a299217cc39519d10bd617c80050f9a1a5417a8e411cbe3a7414987fe85eb0bd43fe4333846a0bdc3e686950fca09fc403411985ae102408c43159b0e355c6b08cc70cf60cca165c3ab19ee35b40898e70857f09fc3388e291cbe130467742a79b0e355c6b0818b198d08d604d836b04fe08d214ccd6d076e355a12fc677000108d6714829f1cbd08b62048298841b102416b415385e602f421940dd91fe245c3a78914818720cc4ca409b9c5e391c1538e76800300041258176810f10241c540658712026c67b403f857e338a015d12121a500861078e16800305dc12b806502ee12dc0a984bd04b238f471f8e2f1aae0a34015801b047e33a4088804506b2026417c87cd0f963c643b78315222238e40108da1061e14e46e381611bda22ec000812d08c238ea010c02102220a34061803f089e124424d8f211c7101960bb825702ee12dc0a984bd00ca011414283b502a612dc0bb84cd010e12f4032820d050a0114081802b003608fc30583b708560be418786e90bb21e6439687cd0f9603747998695107e0a4431d8235008208b2106c3db050901960bb84b7097a)) (q (ReplayFast.packedGroup 6 0x28b20f4c05d074e03d42ea8653135d078e1d78cf883bb10842bb844104c905d617788c482cb0fa4497412d970e43245ed411d8036305208cc5770231025e07a8a2480bb03d41c8811d012e059402e872904121b2407982390a3a04b42ea83a520460d2c06f84e9003202fc0b381dd08422f54415882f10321ea47738175218507766138c1d17ba178424081bb0e12415c2d541758376134c2b68be6825b03d404b8c3080bb059402e812d0eca2442096c0f5012e01744868165023a0e442ea83a50f22103c82d88f701be22f4096890682cb02a404bc11d0722078c2ea811d003603d40ba902b012e0cf481681ff1806173c00d839112ee2a3c2c3816516f9025e0ba811d003603d420b8c150b9a14742ea8f3f2056006c07a8977032601544128b7d1fde2a3c2b680970419067e295801b02c610720bac05d052d04b60dd812c82cb0584304412d8842058c02a8ef105a1047651e811d01ea0e443c8840f1f0627a4816857301e61b7c512819f124d047608e8a1080bb04b43b2812d0f2204b40ba803101e603d40818173081e034406f80190c82059c69440318f2203d451381030baa103c81189e901a2272c079892902e6416c3208165143a01742108cbf006234da0bac12d0f2204b407a839102ea0e942ea840f1f06408c06f80f320b615cc2748019017a172c0e689271f7a075441585a703762064311849e839b006436f8391033f059443b4175825a03d41c88c2b03d603d4615812d0baa27a4207905b0dbe248c5148a1702ca1784377819f030205f44f989a702ea3ce2096c0a9025a305409681cd0b220e447e080af142207741118a8f036a2f2c0f487a50f12164405784e916222ffc023871f0441077609681dc844b299c89481ac844714145478341180d07360e683a6841b2f642cc8c0683bb03d460141cd815207cc4bb81f301ea0e442ea8b11180602f4508858716fa058422a8463039a0174547879f0f462ffc40d8f6b1f6a1e3c4698c07008e15440ee8fac83e704b405440f583e603d425980a883e703d42c8883d0ba617cc27484b320563b5c0f9801b044608940da870b052e2ffc603822d01b63f241068046845b0a5c5ff8c0707622f62112c1f3003603d42e98f9309662a3a111c1f31dae174c07a902b09663e4c2c8883d03ea06d400d85f309d20a5c60a8bff180e160c0bc804703de20347dc822186ae2b1a0f9c0f5096607cc508420d8882160c2f181870de2147c81f41f38ba603d42c8883d1f2612cc8158ed7023a1c2c14b89af143628b40f980470dfa3f2444e81bd140507ce2c180db08b1078632b895281eb03d40f981e10db608240df41f3924e078607a81e10db6082405441e181ea143c798820d01ea1b6c10483a701ea143c79885490ae615742ab86db03fe08242e98ed701be07840c289e3134628240b286df0bc605f40cf86ef0de227ba0f0c711072208847e4836f20a20ea41bc8fa703e6088c42889f513aa0784515422393be273c0f089e483e7426c0c5899f035a26840f989a884430e4411082230e9628d2111c2230dbe1d2c4f642238e9627b482f833109f108863a589b2841b0cf436d820903fe0e4429d81f580362a3a0f9c6f10bbe15320f7c5470e6e40820f3c927037f006c4bb40f5837e03d42e98501081e17e20dfc1bf03ce26520f5c0df0ed600620dfc1bf01ea174c0f3840f01be17e4816801902e6058448b80b91a5212c404f81f483cf06fc07a839103c7103c06f902d0032239c07940078402001a0dfc927147a03d42e98ed7074a27a42078f83205a15742af80f31436443451688c5099e177c0b286df147e26bc50186ef0126067c0ad818103de011c0bac35303e503d62e98ed70bca05d41248501090a20f42fc8f310c56155c2ad855d1dee079c0f280f51e7a1b3c0f1417582ea006c4bb82971dae05d40df805d00360e445888b7d017211520dfc01b17fd05d6508892702ea3b5c4628a1b07a628b20bac927118a06fc0548ed71e62286c2748589025a3fac38580ff0c1628b402380f103020ba40ba8494837f249c46281bf015201740968feb145a28c402385df0882147413787930a4106fe76b8a1a81271bbc04941ad951a006c4d541999192006c45f418b950e006c4d24189836a29f20a9c6070fb102464a8809082931aa44c2412d803604763a58a3e8233172c1124107821e045465e40cf8226348a066c2a5046900ae00d8a1a804f305400d8a3e8003000408c40138186263a007c64f058e00aa002c025019d00061258001000a009c00780130e16033433f830509060b02066c013001e033400041019372006c46640cd875a06fc066401384a2004a054cc13003628f2043c269176d004e116801280eb006c3a78a3c807f304c5478bd9112a2df2009c075007e004c013870b001e0004002867f0c66021c3058f8d0e8202a41fb8495052e210470140a9820e0a5a043c0010c6601d40028153090a047203ac03f0026009c385800f0bd20004002867f0c6621b42ed84a500ea182c7c687410152057c06e822f108203f465581eb0b8101d6013870b000a000443685db0e56003c2f4867f0d6e136419481c7045e057a01fc03f0026009c3858001000a19fc31980870c163e343a0807504ae05340f38a6b105901d60a3807504c1021e0008633007e004c007815f004e1c2c00286b7010e) (ReplayFast.packedGroup 6 0x2e720b5c9e901be06d40b589570446238c05c82ed1731088e4f480df01ea2e7436482090e522e643d386db170e15ec5c78421017e21620b5c0f50f222e720abc0f5173a05ac5be879102d62df47cd847c81eb08140ab8b7701be17b407a89e882af05ac0ab8b7c840b2df40b5c01b13d104b61c1821d006a0a12075c1f101d601b44f440eb840a2e72042c5d51f69004e1aa8f9b0bda004c042899c8027037c2f680eb000200647cd899d002605ac07f40eb81d63e6c2f6812c81d703ac2f68f9b133903ae1d28f9b0bda03aa110ca03073227a20efc1df18a104862eb8120829305244a741d18baa408c82d8514825b2674874812d03a108362e68fbd02ce3bca061c0c3131d07f607f8a9e83f3291c522866f104e29220fac98112fa19644b441eb95fa28b20f0c749112a2e920efc7090dee0bc20a5c14b17e107461cd8bf080b300c41ec8058830f082420941759f1a4142036c17503c201b20bac06d02af44ec0f5406d81e615d402d81570e163ac4036801507522a0c0ba8baf16ee061c36f8a9682eb00541d4870b1d622de45d88167030e04bc1e5406d82ae1c2c75880f300b605d402381d120ea0efc6ef87ad0f5e1e843f487e100da2e8c59e85f506b22ae20e8ca6912762a8a0bac1570e163ac407983b3008e05d483a8187077e1ebc1e58f6b07362e8c2b8895682eb016c53482951271055e0a580f30376055c5d2839b0ee6314a0abc157037614742e485dd0e120f1c3a48ba3025a059c56d817507961e7c3d080d70aa6222440588490e7211fc4ae86a3098a13a42718c3a82af016c07fca6d1549016e02d85eb023a055c0e183eb0e2e0744291858d2022414c07f8735045507460e8808500360cf46098b7d1f7a20bc3d481df1621074608e805b02ae02142f6914101b904760e8808502390746042801b0e92304a0abc157010a07420efc16703d1076e1718b5483a3006c5ec41578bda02141b283a7119e0002042ca9d010904b60fa81ea810b016c1ac808481ef0e8c5bb408580b6037c04285ed080600041d181ea810b07e42df85b300d1016e0ab80f70bda021402d821303b604b43a281d083b7055c2f6808500b621f20abc5ed00b629c2096c05b03cd03de00d8b7d00b72a742f6805b074a03ae000812f03d5016e061805b02c2076c04280f701d607a406f40eb8b021e8c7b580ea81ef0f5447a405b810a030c0ed88e3008e02645d285810b922ae402d8f6d0626055c27e84f5171e2cf409680f71725076e0f585ed03be07ac06180850bda0bcc0ed800103eb0e6c0a541db8b9217b41c8840f1e7206cc0ed8353226903d600c80f483d717b487441e987461e520f0c5ed03bf0e940eec001025f0e8c06f40c3953a030a042c0850e1604bc23d41d180360f545ec412f953a02162f6808514e103ae3c78046810b030c04280eb008e04bc04280c301d6011c3a48ba3052a052a042c1fd0bda0f641978f2b125a3ce430586c5018629940a581d1174a30f4233808509e213b4612842f086507463a483c50e0230ea048c2310122455a0dfc4eb03b9030608280c083371c240cd41698ba205a20d6c247069901be018806e833f03cc0d6404d858a01320ccc0311e8d062e122881e83131c641b0415d848a1582011c2450045052e5fc874917ed03d61ce8000802337041398a1f0022050a04bc01b135d02160fe843680ef0bac4dc405d8aea260a018c03100ba03d403b82090d921754385809680ef017401880f50bca175438583a5081e09d406f85f70e7e155c0a584ca80631754018805d0e16006c07a839100ee3f04815808502ba062401fc03f008d062607a8077006201741c885d520561644057818b033206220c5c07700623f040fa418981ea105c018415d8a46164405784e90baa40ac00d85e50dfa34647d08f3b16260ea4351843f09ae193428a80d90d8611ac33085a9036605740c485cf03a21e7c783881b0e0a3ad4545418991f22a247168c00810b006c19e8085036a08a43b98b7c810b006c54881df044901de2ea803100ba03d41c880771e7e0214798902d0a1207fc1ae870b00363f247d08f3b07521a8c0c4819f0b9e06fc88b8a7d03160e4c545419f803625cc60286351511062600d8b7c810b175479f833d03c202145e2835d033e3f247d083a903d21b7c00d8d1710d606220f4c01b14ce0aec4a941e191160d7203bc0310036017407a839103d2082c8169083067a0ea403b8085057607820f4c4a100b906660da8fc9052e06640238bcb0a2a1e7c0b28f071f8e12520ccc591036a006c14b83411796301c3cf8fb5084a3b842228f070b5a1af406b8b13092a1c141e4804680ef066400d8a89041624cc03b818b0b1e34020e6c883008d05d60da8fd919b21c12042c01b152214ec4bc403180ba03d43858031010a082436485d5012f377c39f834b09261c9c3cd86c30c0a43d2042ca11010a017401880f5012e1754815835c812f175479f902b111634644f489af144a280c4938a1b13b206f40be809702f63cc42848a2c810b017401885d52056021204bc9270152346c518403181be025c0ba840f205a00c44634097812e05d43c8840f205a175482d8bc507f20ce40e6892682eb0a5c5088097017a03d402e83a70baa194c3b384e91f920e440ba81e903d6274420087f9209e27620f5c0bd07d2059476c86a31e82)))) (q (q (ReplayFast.packedGroup 6 0x37c2e8902d1e6208042748939012626147da897d01323c1c84c804706a605a204cc1b50b9e037c3c1879f023e074c04c894081270dcc138834101b61e0c1458fba8113001c00884b31dae02244cb88bb12fa26542c180930b123cc441e84e709d2261449c81b502f207bc023880d06a63ee44a04093800e12cc19e80df0022022445d80b9132a024c4c285012046080449c81b5015708340b54093800e037c06480110966022445d8ed712fa13cc00385cd01be02e44cb809312da1b7449c81b503de3e92049c00701be00442598089117602e44ca81bb03aa05aa044ced7000e037c044809302d605f405c8161074607a423187a309a2308a049c0df000e022405c8ed7096605ac0b083a303d21e8c41480930b12139c2258a928127037c0b583a300620cf40b98fbd1b7a08045514089800e004406f8919122e022446582010dba40b447a833d03760e743b9816a8113245c3778ed7120a160c06f817d02d605841d18fef11a6182407987930b2e16245cb883d121d01be0b0816a800f00444628a3f006228f43c880ab1dae0af406b820109ce1b7481690231406024c4ec815b000e01bc15b804508de312c0448cf31a220da468440d79dae286c3c882bd124e161c2ea86ef118a26bc0be84cf145a20f428084850ab6138426f80d7044e280a055c791124e02ac4d7817d144a1e4449385d5147a03c407dc5890f8103c61fc81851a3605aa055c01101a2037c1148a250baa0fe401882010dba40b482d81d11406061450d8435112610844ec860d0f0901ce06f816b146e0e8c00083c108060f0406f816b146e0e8c00a8001074a01cc1ac83530155024e280850b145a024c50d40eb8536049201cc251008a02641a98f0d0306000401c80fb105a176400580eb006a03c41938dcd050634ba07dd0f11dd60c3a01cc183000209f4144882d0bb2002c01a803901d603c41938d2c81e303c46b5827d1abd03c614482831c89039e073828904fa330a075cf1d0fc5039e662828319d9031e0bb8073874a103c20680df070609b40e0847480db182c0ba40698c1603c2030c60b018d016630586fe80a3182c851404f8c163cca00ec60b0039004610480310032004417f830100a21ca402c8069009e01b460d8ad500c219b461d86591a1204fc811404f81be013c1ce86c901e6006400882ff00a2016403481630e521734180806d183630f461d8ad517ca19642ea86ef1ed21b5c039406d809e1b24079801900220bfc028805900d2058c394830100da1aa46128ae118a619643598827186501b65ab8b69155a1964359882716b101a60a4899680b31ca400882ff00a21b1402783010cda037c36482090062408c3598435027204fc7118e1f19ce353c22f80bf1831014610487ea809f08243f586b30e5228fc00882ff0d9203cc4ec8a3d143628940368a2c802300440278a410d92011400c892b01e600c40b989ed20be1b7c028821b1bc90146008804f13da1b2400c86b50062037c1cc8a0707a2061a027c0110d9201144dc8729002205bc10486c9008a19b4705801102de1b2402280f30a3a082400c80df05be276451e89271d5e286c02786ef00c226bc0be902309d214240f540118d92011407982090062006406f8f8320461acc0c3858f0cda13a421a83a9002201440b6805905be056c5498a950cde10c202cc0310d9203cc00c82090d663e0c2c780450cda408c2848435002201440b180df00b201a481489671bb501a6079816301be02fc03480c9874605aa02ccc31184630ec05f8061023101460fa8994802300c40c383a90d9208247c1858f0d66408c284804501e6006406f894102c605b40fc86dd009e01640ad801100a22b4c5708acf17aa20943f3881b03360ab455f406d8d5206fa034cdd302e235b200cc359003226e4075806d0bda006402d8069226901b600c879101d626dc89a8a9d00d33e6c0238ddf227601a45218aaf112a2aaa034c015075244ec56080df07460c2c131836d0fda343c83a8a4a803303ac03480190f22077407d899c80d3103400cc20301be0d540968391006203bc201806900320e943908015019201b429f8121035612ac0a6406d933a03cc03688e718990326305899d0406032425a80e7024207f4079806d11ce2f3c0ef8bf080d304b40c680ef047e176c78b841f00d1063611f826c825b04b411f820303821234213416f847e312c51e412d847e04b201dc16f02e600ec21d40ef846a037c20780ef016a00e41d28c8d00cd03be0c6804501de3bd42a1418d81de3bd44b38543046a09b44b3840d01de3bd411580df01e606341d281c0831b06343ea82050a5a1f5a0c6c281050e0632077c40f046a0e9406f80ef00cd08de1408287198908d61d2840f046a08ac21e80df081a072623a80ef8436092c0228bb3001a002c8788f15224603bc39187db03921e5a0aec45f02b908d611587df046a0e942018015081a3bd401880df0a86267402280f302ce0704136822c846b0e9401c840f0456037c05a80d3191a103423a40b5816a07c423642319cd635ec13f8e52845b1f146e8422b87061c8439280451dd62b2a114c78b0cf108960188f44844738941468d52840b01ac6b1416b840a088c4ab816b14d203d45ce803101be080481686dd16ee27a40b987a7073a36f2111c16b14d203d47e08b9c82d708140b580f50306) (q (ReplayFast.packedGroup 6 0x47c05880bb1dea00c414380610082392c7128e491e4a3f2403d80b9079d0186047863721e210f45d9800b003e00bc10d823f00da1c8403c824b04b203ec38e8723023e02c477a832106ee01ac030810502d501ae6428c871bae37146ed8189024a0a4413b40618c6e43c421e8bb30016007c017821b047e01b439080790496096407d871d0e46047c058806b014e0182035c01b011e10f4390863721e22ecc005801f005e086c11f806d00f2092c12c80fb0e3a1c8c08f80b101763bd401880a7072e01ac24d83e704a5029e31b80a6811f18dc878843d1766002c00f802f043608fc036872100f2092c12c80fb0e3a1c8c08f80b119fa08dc04780a719d902c677a816b02320c841bb80c501d60a3405380b081d7344c0938cda818b3bd408c837701d6048408880c502520a6c09687ff0eae1f241ff82f6825b05ac0938de6825305ac6e5812787fe041621187db020a0d72090cd891b1a356c6c8862108be18fc14d823a81d7048407585c1014f029c00840eb851a31dc6398c6301d631ba090c28d18e2319463a80eb18f1047e391871d00da2ecc0058777008209e478a86130f2e1f6c87540b198aa315c2e0408f98ba316c2e0406b996232ba030ccb3196a1702020c0fb043609641258721047e2ecc017801f1dea10f408c80bb00c201ac02082870446189424d8e4b025233b2020c7211dea10f405d806b082a086410d8259049608fc5d9802f003e05ac878822d1c9a33f47188e7d029e023c22f80410c7e188408e875d01620c343ff8267106d046608c828d04fe047c0888cf4823304646b38ccb1b1a356c6c8829308be188431f823a82330a0411182051aca330c092884100f504162ae90f881f71c8421e840f0e461e640e440a78d1e3c54082853480f318dc0f890ef00f206bc10d835904b201b45d9802f0016002477a80310c6e1c7439181f10f361bac30786cd014e03ec2f381a50b82136c2da40fb889a1a9c0d240a788ee11e422285670b82123c2868031074e08448298a7080f3086c1ac82590e4201b45d9802f1dea10f48788c0d01f6421c38e872303e217043cd8079074e00bc0058ef50062029c2d0802f006243dc0a1801122820dbc53540a7891e04640a68a7101ba029c0eb41198a3613540a1410785ba041a036c721176616cc2de83970c6e04640db879b01de00c41d3837900da29c203cc45100f104665d985b30b7a0e5c07781590436092c1ae81190f82157c3da8bb30b6616f41cb80ef08ad04665d985b30b7a0e5c0778118823f09fc0358e631c5601ec67a411d843608fc5d9802f1dea10f405d8cfd1cf638c473e80412036188422f80b082331b5c1d381c3023103166898ea31d4a01ec72140bb9dea35bc6ba8625176600bc66290f11a5e007c10d823f02d609641258d731aaa117c02080bb10be21844018771018902461f5809080b723f402d88c282330e4403a8027012628441f88a8e8093144c024410f8fa64452084c10f0212331205bc10d016d033e6938117019d036e06d8072820b1f4c1b740ff895e221a07dc5590ad206c207ac075141d03ce0188a7081e300c410740db8e9e02a2007cd150dfa003c389407580ea00c415540d79dea12fa007c18f06a20d5c00740c38fa61d0205dc61d0c7e091432e40b785ba349c0828d70815706240e340398072037a04cc7d51cfe0a1c6bb40619c8a08c41438d6a803b0074030803d097101ee310845f0315009e01389390026265c0f38bad0185009e009899702ae009c023841b12ee037c89d8ddf002a25b44a783a907320c2c44640278026265c7cd81e680271ccc008c013004e00442f6899c8027037c0648027002217b40008027002203d408e8013008e17b41d280ff029606840f0870918a5009e0f9802718261d2402ac01100e6015403d8027016e28440ec810300621d9c27480991806140460381ef0f3e20940558225061e1c442558bd901be2e242ff85cd012502ae08181d91dae2ffc0558093205a07c410540ab8dae28442e685770a66059c0b54099820601ec0ec876709d2175401380b7142206d401880bb0b9e02ac36b80d70126147406d86930e5a1c1c0f68c070a0a02645ff40db817613a413884a31f8a301a06bc1d9142206d436b81f10206079c10581b901ad02ae08181d90ece28440da8031044a0c3c388869317b209c4603850517fe02ac0f3820b02aa035e8168092815702a450880bb22a602ac0494099a0d205aa03dc027016e2844547807b10ce00c450885d51f82079c06b81630b9a073c04c87a281af14ac0d981bb17b21c44395872d0dae18bc0ce882f065a07341f1831c8133284405488291f7a05aa03dc18301250156008807301320a5c01380b700aa2a3c093809280ab14742f080b714222a3c0ff856d212a1b6c6038bff0326300c22080a91f8206fc0f3807b00aa114c412826f008d02de3a580a88133009c14b8183012602a42ea874b205628444bb8fef02d5024e05b8a308113170c1e686e0802301cc003c0d7000e0044044809901261754068803101be08a404c816b02c234cc07d817281af001c06480de8133081c06f80c901a208a40188d448127004404480d101be08a40038031132e22ec4c0809901e61754049893904021b7482d896d12fa10d41ce86f28127260406f81b501262614042897d0766226204cc9811176) (ReplayFast.packedGroup 6 0x5a011c003007236d41a487bf1076090c31f829d020604dc74c802308c2378c32e861f21e23a8201cc003007239d40188123050a001c4a880030022029474f838f05921254167829f1c7d00e6001812a806704f470b40318006385a017c4691a1500960018e9b004a3bd474a40218276385a00bc0030042001e00180070001004e00185d51cc200bc680870b044a18bc00b81a30026082c1ab801b007d004e00d801300d2076a017c01b0b1216440c2802f0e16089436b801b17b2131c013402f8006005c38b85d5044a398481588470c5e035c1d481830125005e01787170bd200c400b821100ce451486b40178006005c12e842917c61a6a018c003108e000c017821101ba02e40648d44805f000c01787170b2207ec2ea8225015e3984317805910fe000c11285d51cc218bc08c8003015e13a42ea8e61003617a40188085107a060c05e80b7067a17045ff8089180500c6001801b060e036407e80d501f6049c05c80bb093100be00187170bd200bc01881d9041617541128767211a3e0c39f90831cc218bc2ab808f10da0c1c25881248063000c017801b0e2e3f2411288470dae082c4998a6f205a06047f4819e805f000c00d821301222a3c013807302fa06d406e80b90b92160403781cf206221543d1810d219900b62ec87970f81007e00183431b51003e0018000801b0c3c001c0110092000c06f801f001a098401c8382801b1c2c024800301be007c7db80ee8007037c00180490062007c7d8806114220cf40548049003e003c0b583910dbe44a4056805c8007000c80883bd1e79000e1d386330bd20fa41f58379000600cc094810e800717a439080df0e160984006803b1eba0e0c1258ef51dd6150c017863304d60124007816b006221b40288a6b000603fc01680db02be011413f883480772f8c01d83751e7901763ea809904fe1f42024c40d00220e9c7e4825106b501160b58031009100e601c823d0089003e00780de80772f8c18f8740801f00ec035805d081a003a02ec03b00ea01ac1bb82b91db2017203ac06b0e4601741c083770bd202ac3a0405d80ba03ca035c3a700bb103401dc01f00750126030807f142100ee01d800f074d00ee2018014801f020c489800f01be0e0439385d900620174082400f91d6072c0078d4b018e02a2007c377001e3aac05a8277035200ea007c0df1dea0ddc0188075015a020c0078427018640447e4905122621a2c4a8855d0fa61504078821100d6020403e814709d2012202ec16b0722006c05f8c2b11ce3012024c16b00620e44030815f0782069c5088a8f00ba239c043400f810601d405680df1dea0dfc1bd83770062030c8089051226201640b289510572018431680bd08e6012400740c38062106405f83ce81070e041bb8031010501d61c08377006201d4041c0c31f6d01d6018823302d60dec47587311dea150c1bf83770062020c1e7901120a2003c34589510fa6020407a8251000604742e284e90afa0d1c424865f00ea282c509884d0671020e1bd837701060d6c12580b3003605ac1c8816711ce34c469a8d2b066e2eda041c01b06f605ac0e5811f0e620ddc0188fc906ae1954041842702ce03a465f8247024103a615c810880d70ddc17e8011202241440358f0f0ad61bec0a080e90d1104fe1288304827312b401b8310820f00c42ea8106808300c42ea8040800f0314003412d8a22143c21c41298e4a2192061c63314e21a7438580c2824f03ec6d182831b51029e053880f102d0496092812705120a0c6f841278bfa380a092c5a51a8503d601880f480ff059c19e403b8062083c0c8803b00fd003e1b1800f06b504866b58d77065634ba08fcd791a760cac6c9403b8abe00ea03ec07d0db1047603a8a088233148c87740ab8ac602aa001c147000601d447f4077803601da03dc345049601ea084d011002104160308a1081570ddc1bd837f0155035e76c874100b719fc3e94013820a004c02d88c31f82035a009c05b0b12004c48081090c06009a084c1091fd623a2084c197066a0d7206bc91101ba009c0cc86d7033a20947838fe711d234647e48feb11b623cc1e188c8819f035c06740bd82a202f2083c72d0e22448a05ec8c3017a282a082c0131201031601c90bf0ba617dc2ae902d008a1b6c0188f3d1bbe0c0c06240fb9a46349413e8d2081c339bc67b8e730c2a38ba049c01b0125025601880e081272a3c013816d012500a61048000800b10540148005012a2002075c24f1401036e6308c7b065631aa033c26b013e019c64840d7902209fc1448e56819f204413e8d62814f35940538d82818f1c0c6a840c58826085c063403981de031c008913b0071005600a801081770b8447f40798a6a01e406b40b78d063e241af408f8a6a0e1404740b18baa1e5c05740a784fa35ca047c53522321e74139407b843a087c006875480f33cbc0058260801f0f94007406d84861ee2035c019181d0096012807a80c30fe406d4041809e1cb2001c061000601040848cce80c302dc0674041820e0b74001401f81f6086c12c824b00f21c84036823f176600bc00f800b087a43c431b871d0e46047c05880611bba38c410a804106420ddc7358e79066e053c08e404181f6047c018804110ba3c92030c08f087a1c8431b90f11766002c00f802f043608fc03680790496096407d871d0e46))) (q (q (ReplayFast.packedGroup 6 0x86011801b0236001200fc005005203ac011801b003a008419f84ad0272007c08580308053001401a801b01a2027c8498005004612b400e849100f61d64002802101090096002802300360344285800e8047006c00e80050f760192002c01b0009005e2ea800e8013011402e845f00d9001600e807f000a003c2f680090d0a02944a890bb04f2285402a4009803a01fc0118033000a009401484af094a003c2f285010112005c04980a303ca03e40048260802f003c2f6819900a9001600e807f00fa25440028025004600cc014800f0bca142c43d85d30056013402f8057005e005c164808e802f00e4088805100d21cdc00b403980a60ac40244025803a01fc012807d014a041c00740338096044403740258c661a843408753001e3bd4112865121d5008e012803905de02e405d40218206000c01180d109620014140809f004100c6002828121f60082011c1030f76003c085810300ce008c22f802b1dae0342013c025004e010a017c031008204440394029805e00cc01f8113005100ce08b8111007500be0128033022a00e2013c45f00c5000e23b800300550076063801b802a00442ea80a9014e40ac02d83a900e2004402d804707de03141f285d51e7e00ac8158027014e01dc0cc86d7003a02fc00d8a03037a022c0bd87ad005e197c284877f1e6202ca02dc095033218bc79e805b202101c60138077017618d40b540478baa40ac060401d802200540538077003a025c02380710152252c0138195016621440b54097803a004400a80a700ee252c01380970166066468c80df0dae031404c801b05c2280c11081e2813302ec1478098812f065400a4077812e02da00ec015003a0654059401d80221c5c00a852b012202540cc80770d3a00743758611021d0076242850f01da1c5c2e985e90a92155c3cb8fcd038a0072017c02f017902fe512801b017d004e12880c28003000400940c780020a5a062c001092901c600080708187000418440c180020d7205fc001180502f60008c068177000450840b780022a3a05ac0010ec502b604e80ca81573b5c01540a9800202a2053c0a7002901d638580750ccd029e7e08183077102660008bd8805700ac0008bfe81230fa404a81990c5e0242030c03f004a1174031401580c205ac0078001025e2842000c015002203141eb800081271c6c2e040918e2e035a001c0030199023600184488113000c09240878006029a042c00301c1020e00180ce80cb000c0324081800620b203fc00303ed01f6001828480f7000c11740778006227a03ac00321a901ce0018d5680df000c636406d800632ea035c0030e5501a60018d7c80cf000c6d74063800639ba02ec00319710166001872c80a7000c73b40518006361a025c003195501260018e6c808b000c62f4043800639ca020c0031c5d00fe0018e708077000c6c040398006331a019c0031a0d00c60018ce88053000c6b64025800633da011c0031b6500860018cee8003000c0008021140603dc06f40218006000406f8399073a27a200cc70b0021005e339829f02fd001e0018e610021001600180191a16008473a8007022236140858db5006a0014849400780060064685800704b2092c0128e3e800f001c00b800502010066003825700310086128800700330fd400bc01700060064685823f0db100660018e75047e091c7bd8e9a802f08fc00280070611001600180170046000c0108d0b002e00e400c84e9028a00a409f800309d2001400c8d85002e00e46da82fd1e2e3a5425d849708ba2b0c00d80c08043000c0108016800b000c00b80050042342a002c003000a3a6c12a8016800b000c11f80391b6a005c1228e3f056a001472e4023893a3a62002c0031e2e086c4b38e951d42378c2968005029e01ec7424019800604d400bc0031cea006471f80170482090c685825b1d35005e00180391b6a005c74f89710f7a1e040218e750542040c01180311b0a023407284c91d32096401d80331a1500ee08180248063000c3df87f1007236d473a80171d3e0a8470b81371d32004426487330b09008e0018e75007236d400b8e9f12e21d5c3e4810305420bdc32280770f85006600180310076008c56782b31d3600fc685804b00320fd201fc00308be3c5c74a40238006008c01c8db51cea005c74f824f049a3a6c6858147035a3a5401e8639025a000201dc0310496000c01c8017191236d474f8ad5099200ec74c4031800608fc73a803105663a6c1238d0b00960b6400c8ea10e0602a2018c003002e00e464480310077144400040318006005c74f80391b6a3a642648007180e00be00d8a2c8047000c73a80231d3600c4123802e8063000c00b80231d3600e46da8e751d3e00c401d8d0b035a3a541258f168077000c099824d1d322b3c78b845b1d2900c6001801700463a6c74f8e75007236d4644824b1e2e2b5474a84c9035a3a640998d0a804718b43248030802f000c00b8e3f0c9e008c316803180060104000402380063a6c73a80171c7e00c40118d0b048e001c12583f48047000c327813106360b1c14240178396000c70b80031d36005c6858e75007236d4081813d02623a646c2806d00360b941928e94802f000c73a80391b6a0d243de87810ee2090c14e80430206014c70b80231b0a051c046912d02ba018c071844f1d2a065c0ec8f210a1e) (ReplayFast.packedGroup 3 0x43ac03540018006003c00a85ed0002039c03e869d1dae00ac00880090106117c01080868023005400d80050022029c05a400f802a00d400d80050032016406884b1095202b405840098c6212ac35040058baa0052001c01b0025000600d8013000a007c0008037096a18c418c80d3013a02842b2804f0059000600785e50002007c00280350c66000c25885110aca1a84069802b002e013c0a980091d59000e002801f145e17b4001801d0cc6008603a8054803b000c00f80af0b1e18a2000c00f000a0084068800100c202aa000c01d05de02ec00080108043007c43f8004803f007c0108005005203ac01380250055)) (q (ReplayFast.packedGroup 1 0x400280031226001a001c001002a17b400280791dea0204046800b1e3a024402a40018002000c0078015010200f4328807d0c66001435087530e1e) (ReplayFast.packedGroup 0 0x6f800300020b6400640038136000600d8001013e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25956 : (runProg 6 (evenMask 217) (s25956,get4 s25956 0) p25956).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h82 h86 h90 h92 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s25956 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z813,(R Z5143 u78 78),Z813,Z813⟩,⟨(R (R Z1646 u16 16) u28 28),Z5761,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2495 49),(R Z7330 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z187,Z3864,Z187,Z187⟩,⟨Z1099,Z5263,Z1099,Z1099⟩,⟨(R u45 Z1892 45),(R Z6170 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),Z7697,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z352,Z4867,Z352,Z352⟩,⟨Z1244,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1244,Z1244⟩,⟨Z2077,Z6833,Z2077,Z2077⟩,(R u64 Z3057 64)⟩,⟨⟨(R u43 Z522 43),(R (R Z5032 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1501,(R Z5616 u90 90),Z1501,Z1501⟩,⟨(R u43 Z2249 43),Z7003,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u82 (R Z932 u81 81) 82) u86 86),(R Z5166 u78 78),(R (R u82 (R Z932 u81 81) 82) u86 86),(R (R u82 (R Z932 u81 81) 82) u86 86)⟩,⟨Z1742,(R Z5808 u124 124),Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R Z7384 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4468 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1158,(R Z5304 u124 124),Z1158,Z1158⟩,⟨Z1967,Z6422,Z1967,Z1967⟩,⟨(R (R Z2783 u86 86) u120 120),Z7792,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z380,(R Z4911 u78 78),Z380,Z380⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5485 u86 86) u124 124),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6888,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5061 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1533,(R Z5646 u90 90),Z1533,Z1533⟩,⟨(R u45 Z2306 45),Z7086,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z995,(R (R Z5191 u78 78) u124 124),Z995,Z995⟩,⟨(R u43 Z1789 43),(R (R Z5853 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2586 49),Z7536,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z269,(R Z4754 u78 78),Z269,Z269⟩,⟨Z1183,(R (R Z5369 u56 56) u120 120),Z1183,Z1183⟩,⟨Z1995,(R Z6715 u16 16),Z1995,Z1995⟩,(R Z2835 u120 120)⟩,⟨⟨Z399,(R (R Z4948 u56 56) u120 120),Z399,Z399⟩,⟨(R Z1385 u28 28),(R Z5520 u90 90),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2205,(R Z6919 u16 16),Z2205,Z2205⟩,(R Z3260 u128 128)⟩,⟨⟨(R u109 Z659 109),(R (R Z5092 u78 78) u86 86),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1585,(R (R Z5689 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u109 Z2328 109),(R Z7183 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3517⟩⟩,⟨⟨⟨Z161,Z3799,Z161,Z161⟩,⟨Z1042,(R (R Z5231 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1856,Z6034,Z1856,Z1856⟩,⟨(R Z2654 u56 56),Z7614,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z320,(R Z4826 u90 90),Z320,Z320⟩,⟨Z1203,(R (R Z5414 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2044,(R Z6767 u16 16),Z2044,Z2044⟩,Z2966⟩,⟨⟨Z471,(R Z4999 u124 124),Z471,Z471⟩,⟨(R (R u92 Z1464 92) u124 124),Z5576,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨(R u107 Z2232 107),Z6962,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3328⟩,⟨⟨(R Z749 u16 16),(R (R Z5116 u78 78) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1608,(R (R Z5728 u56 56) u120 120),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7260,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z823,(R Z5148 u78 78),Z823,Z823⟩,⟨(R u92 Z1657 92),Z5774,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2508 113),(R Z7337 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z192,Z3880,Z192,Z192⟩,⟨Z1109,Z5269,Z1109,Z1109⟩,⟨(R u109 Z1925 109),(R Z6241 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),Z7769,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z357,Z4878,Z357,Z357⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z5459 u86 86),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2084,Z6851,Z2084,Z2084⟩,(R u45 Z3121 45)⟩,⟨⟨(R u43 Z532 43),(R (R Z5043 u56 56) u120 120),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1515,(R (R Z5622 u90 90) u124 124),Z1515,Z1515⟩,⟨(R u107 Z2269 107),Z7012,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z957,(R Z5171 u78 78),Z957,Z957⟩,⟨Z1755,(R (R Z5819 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z7492,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4537 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1162,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1162,Z1162⟩,⟨Z1979,Z6442,Z1979,Z1979⟩,Z2807⟩,⟨⟨Z384,(R (R Z4918 u78 78) u124 124),Z384,Z384⟩,⟨Z1314,(R Z5494 u86 86),Z1314,Z1314⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6901 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R u92 Z603 92),(R Z5066 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1572,Z5654,Z1572,Z1572⟩,⟨(R u45 Z2311 45),Z7109,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1016 82),Z5201,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u107 Z1819 107),(R (R Z5859 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),Z7571,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,Z4774,Z286,Z286⟩,⟨Z1188,(R Z5379 u124 124),Z1188,Z1188⟩,⟨Z2006,Z6725,Z2006,Z2006⟩,Z2893⟩,⟨⟨Z403,(R Z4965 u86 86),Z403,Z403⟩,⟨(R u92 Z1391 92),Z5531,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2213 43),(R Z6925 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z665 u78 78),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1589,(R Z5695 u124 124),Z1589,Z1589⟩,⟨(R u45 Z2333 45),Z7207,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3545⟩⟩,⟨⟨⟨Z166,Z3813,Z166,Z166⟩,⟨Z1056,(R (R (R Z5243 u56 56) u90 90) u120 120),Z1056,Z1056⟩,⟨Z1863,Z6054,Z1863,Z1863⟩,⟨(R (R Z2676 u120 120) u124 124),Z7635,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z330,Z4839,Z330,Z330⟩,⟨Z1209,(R (R Z5432 u86 86) u90 90),Z1209,Z1209⟩,⟨Z2049,Z6797,Z2049,Z2049⟩,(R u126 Z2989 126)⟩,⟨⟨Z484,Z5006,Z484,Z484⟩,⟨Z1468,(R (R (R Z5581 u56 56) u120 120) u124 124),Z1468,Z1468⟩,⟨(R u107 Z2237 107),Z6969,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3345⟩,⟨⟨Z761,(R (R (R (R Z5123 u56 56) u78 78) u90 90) u120 120),Z761,Z761⟩,⟨Z1613,Z5738,Z1613,Z1613⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7307 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z827 u78 78),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u92 Z1668 92),(R (R Z5779 u56 56) u120 120),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2513 113),(R Z7341 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3886,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1148,(R Z5274 u124 124),Z1148,Z1148⟩,⟨Z1943,(R Z6278 u16 16),Z1943,Z1943⟩,⟨Z2731,Z7776,Z2731,Z2731⟩⟩,⟨⟨Z365,(R (R Z4890 u56 56) u120 120),Z365,Z365⟩,⟨Z1266,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1266,Z1266⟩,⟨Z2093,Z6858,Z2093,Z2093⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u107 Z551 107),(R Z5048 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1519,(R (R Z5629 u90 90) u124 124),Z1519,Z1519⟩,⟨(R u107 Z2275 107),Z7027,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z962,(R (R (R Z5179 u56 56) u78 78) u120 120),Z962,Z962⟩,⟨Z1772,(R (R (R Z5832 u56 56) u120 120) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2554 113),Z7508,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z251,(R (R (R Z4711 u56 56) u120 120) u124 124),Z251,Z251⟩,⟨Z1166,Z5339,Z1166,Z1166⟩,⟨Z1985,Z6468,Z1985,Z1985⟩,(R Z2812 u56 56)⟩,⟨⟨Z390,Z4926,Z390,Z390⟩,⟨(R Z1330 u28 28),(R (R Z5500 u86 86) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2177,Z6906,Z2177,Z2177⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z613,(R (R Z5070 u78 78) u124 124),Z613,Z613⟩,⟨Z1576,(R Z5660 u124 124),Z1576,Z1576⟩,⟨(R u109 Z2316 109),Z7139,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 (R u82 Z1026 82) 92),(R Z5211 u86 86),(R u92 (R u82 Z1026 82) 92),(R u92 (R u82 Z1026 82) 92)⟩,⟨Z1838,(R Z5867 u124 124),Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z7580,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4795 u56 56) u120 120),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1193,Z5391,Z1193,Z1193⟩,⟨Z2021,Z6739,Z2021,Z2021⟩,(R u113 Z2934 113)⟩,⟨⟨Z429,(R Z4976 u124 124),Z429,Z429⟩,⟨Z1412,Z5541,Z1412,Z1412⟩,⟨(R u43 Z2223 43),(R Z6930 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3317⟩,⟨⟨(R Z694 u16 16),(R Z5103 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1599,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1599,Z1599⟩,⟨(R u109 Z2356 109),Z7223,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3555⟩⟩,⟨⟨⟨Z176,Z3842,Z176,Z176⟩,⟨Z1083,Z5249,Z1083,Z1083⟩,⟨Z1882,Z6072,Z1882,Z1882⟩,⟨Z2681,Z7654,Z2681,Z2681⟩⟩,⟨⟨Z335,Z4848,Z335,Z335⟩,⟨Z1218,(R (R (R (R Z5439 u56 56) u86 86) u90 90) u120 120),Z1218,Z1218⟩,⟨Z2054,Z6812,Z2054,Z2054⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z507 u78 78),Z5011,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1489,(R (R (R Z5594 u56 56) u90 90) u120 120),Z1489,Z1489⟩,⟨(R u107 Z2241 107),Z6976,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3357⟩,⟨⟨Z774,(R Z5129 u78 78),Z774,Z774⟩,⟨Z1617,(R (R Z5743 u56 56) u120 120),Z1617,Z1617⟩,⟨Z2479,(R Z7320 u16 16),Z2479,Z2479⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5792 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7373 u16 16),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z218,(R Z4172 u78 78),Z218,Z218⟩,⟨Z1152,(R (R Z5299 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1959,Z6402,Z1959,Z1959⟩,⟨(R Z2757 u56 56),Z7783,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4900 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1279,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1279,Z1279⟩,⟨(R Z2100 u120 120),Z6870,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5055 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1524,(R (R (R Z5639 u56 56) u90 90) u120 120),Z1524,Z1524⟩,⟨(R u45 Z2299 45),(R Z7054 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3724,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z985 u81 81),(R (R Z5184 u78 78) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1780,(R Z5844 u124 124),Z1780,Z1780⟩,⟨(R u113 (R u82 Z2558 82) 113),Z7532,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩⟩,⟨⟨Z261,Z4745,Z261,Z261⟩,⟨Z1178,(R (R (R Z5348 u56 56) u90 90) u120 120),Z1178,Z1178⟩,⟨Z1991,Z6574,Z1991,Z1991⟩,Z2831⟩,⟨⟨Z395,(R (R Z4933 u56 56) u120 120),Z395,Z395⟩,⟨(R Z1381 u28 28),(R (R Z5507 u86 86) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2201,Z6911,Z2201,Z2201⟩,Z3237⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1581,(R (R Z5676 u56 56) u120 120),Z1581,Z1581⟩,⟨(R u109 Z2324 109),(R Z7176 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3500⟩⟩,⟨⟨⟨Z152,Z3773,Z152,Z152⟩,⟨(R u92 (R u82 Z1030 82) 92),(R (R Z5219 u86 86) u124 124),(R u92 (R u82 Z1030 82) 92),(R u92 (R u82 Z1030 82) 92)⟩,⟨Z1847,Z5978,Z1847,Z1847⟩,⟨Z2648,Z7599,Z2648,Z2648⟩⟩,⟨⟨Z308,(R Z4812 u86 86),Z308,Z308⟩,⟨Z1198,(R (R Z5408 u56 56) u120 120),Z1198,Z1198⟩,⟨Z2032,Z6758,Z2032,Z2032⟩,Z2949⟩,⟨⟨(R u65 Z449 65),(R (R Z4988 u90 90) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1456 92),(R (R Z5562 u56 56) u120 120),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2227 107),Z6953,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3321⟩,⟨⟨Z724,(R (R (R Z5111 u56 56) u78 78) u120 120),Z724,Z724⟩,⟨Z1604,(R (R Z5713 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7232,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3569⟩⟩,⟨⟨⟨Z182,Z3860,Z182,Z182⟩,⟨(R (R Z1093 u81 81) u86 86),(R Z5255 u124 124),(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,⟨Z1887,Z6084,Z1887,Z1887⟩,⟨(R u49 Z2693 49),Z7663,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z348,Z4860,Z348,Z348⟩,⟨(R Z1227 u56 56),(R Z5445 u86 86),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2062,Z6823,Z2062,Z2062⟩,(R u107 Z3037 107)⟩,⟨⟨Z512,(R Z5018 u124 124),Z512,Z512⟩,⟨Z1495,(R (R Z5605 u90 90) u124 124),Z1495,Z1495⟩,⟨(R u43 Z2245 43),Z6987,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3373⟩,⟨⟨Z809,(R (R (R Z5134 u56 56) u78 78) u120 120),Z809,Z809⟩,⟨Z1625,(R (R Z5749 u56 56) u120 120),Z1625,Z1625⟩,⟨(R Z2485 u128 128),(R Z7325 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z820,(R (R (R Z5144 u56 56) u78 78) u120 120),Z820,Z820⟩,⟨(R u92 Z1652 92),(R (R Z5764 u56 56) u120 120),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2505 49),(R Z7334 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z188,Z3866,Z188,Z188⟩,⟨Z1103,(R (R Z5264 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u45 Z1899 45),Z6182,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2713 113),Z7700,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z4870,Z353,Z353⟩,⟨(R Z1248 u86 86),(R (R Z5451 u86 86) u124 124),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2079,Z6848,Z2079,Z2079⟩,(R u64 Z3063 64)⟩,⟨⟨(R u43 Z528 43),(R Z5033 u124 124),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1503,(R Z5617 u90 90),Z1503,Z1503⟩,⟨(R u43 Z2250 43),Z7004,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u82 (R Z934 u81 81) 82) u86 86) u90 90),(R Z5167 u78 78),(R (R (R u82 (R Z934 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z934 u81 81) 82) u86 86) u90 90)⟩,⟨Z1746,(R (R (R Z5811 u56 56) u120 120) u124 124),Z1746,Z1746⟩,⟨(R u49 Z2527 49),(R Z7389 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4497 u56 56) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1159,(R (R (R Z5307 u56 56) u120 120) u124 124),Z1159,Z1159⟩,⟨Z1969,Z6426,Z1969,Z1969⟩,⟨Z2787,Z7799,Z2787,Z2787⟩⟩,⟨⟨Z381,(R Z4913 u78 78),Z381,Z381⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5487 u86 86),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6889,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z5063 u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1536,(R (R (R (R Z5647 u56 56) u90 90) u120 120) u124 124),Z1536,Z1536⟩,⟨(R u45 Z2308 45),Z7095,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z996,Z5194,Z996,Z996⟩,⟨Z1807,(R Z5854 u124 124),Z1807,Z1807⟩,⟨(R u49 Z2587 49),Z7542,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z270,(R Z4758 u78 78),Z270,Z270⟩,⟨Z1184,Z5374,Z1184,Z1184⟩,⟨Z1996,Z6718,Z1996,Z1996⟩,(R Z2836 u120 120)⟩,⟨⟨Z400,(R Z4961 u86 86),Z400,Z400⟩,⟨(R u92 Z1387 92),Z5527,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2206,(R Z6920 u16 16),Z2206,Z2206⟩,(R Z3261 u128 128)⟩,⟨⟨(R u109 Z660 109),(R (R Z5093 u78 78) u86 86),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1586,(R Z5690 u124 124),Z1586,Z1586⟩,⟨Z2329,(R Z7184 u16 16),Z2329,Z2329⟩,Z3519⟩⟩,⟨⟨⟨Z162,Z3800,Z162,Z162⟩,⟨Z1044,(R Z5232 u124 124),Z1044,Z1044⟩,⟨Z1858,Z6046,Z1858,Z1858⟩,⟨Z2664,Z7623,Z2664,Z2664⟩⟩,⟨⟨Z321,(R (R (R Z4834 u56 56) u90 90) u120 120),Z321,Z321⟩,⟨Z1204,(R Z5416 u124 124),Z1204,Z1204⟩,⟨Z2046,(R Z6770 u16 16),Z2046,Z2046⟩,(R Z2967 u62 62)⟩,⟨⟨Z472,Z5001,Z472,Z472⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R Z5577 u56 56) u120 120),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨(R u107 Z2233 107),Z6964,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3335⟩,⟨⟨Z750,(R (R Z5117 u78 78) u90 90),Z750,Z750⟩,⟨Z1610,(R Z5729 u124 124),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7261,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z824 u78 78),(R Z5149 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1659,(R (R Z5775 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2509 113),(R Z7338 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z193,Z3881,Z193,Z193⟩,⟨Z1110,Z5270,Z1110,Z1110⟩,⟨(R u109 Z1930 109),(R Z6242 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),Z7770,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z359,(R (R Z4879 u56 56) u120 120),Z359,Z359⟩,⟨Z1255,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1255,Z1255⟩,⟨Z2086,Z6852,Z2086,Z2086⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u107 Z545 107),(R Z5044 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1516,(R Z5624 u90 90),Z1516,Z1516⟩,⟨(R u107 Z2270 107),Z7016,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R Z5172 u78 78),Z958,Z958⟩,⟨Z1756,(R (R Z5824 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z7497,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4696 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1163,Z5329,Z1163,Z1163⟩,⟨Z1981,Z6458,Z1981,Z1981⟩,(R Z2809 u56 56)⟩,⟨⟨Z387,(R Z4920 u78 78),Z387,Z387⟩,⟨Z1317,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1317,Z1317⟩,⟨Z2155,Z6903,Z2155,Z2155⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨(R u92 Z605 92),(R Z5067 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1573,Z5657,Z1573,Z1573⟩,⟨(R u45 Z2312 45),Z7112,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 (R u82 Z1017 82) 92),(R (R Z5204 u56 56) u120 120),(R u92 (R u82 Z1017 82) 92),(R u92 (R u82 Z1017 82) 92)⟩,⟨(R u107 Z1828 107),(R Z5861 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2612 113),Z7573,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4780 u56 56) u120 120),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1189,Z5381,Z1189,Z1189⟩,⟨Z2017,Z6727,Z2017,Z2017⟩,(R u49 Z2902 49)⟩,⟨⟨Z404,Z4967,Z404,Z404⟩,⟨(R u92 Z1392 92),Z5537,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2214 43),(R Z6927 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 Z3271 64)⟩,⟨⟨Z688,(R (R (R Z5099 u78 78) u86 86) u124 124),Z688,Z688⟩,⟨Z1590,Z5697,Z1590,Z1590⟩,⟨(R u45 Z2334 45),Z7211,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3546⟩⟩,⟨⟨⟨Z167,Z3818,Z167,Z167⟩,⟨Z1063,(R (R Z5244 u90 90) u124 124),Z1063,Z1063⟩,⟨Z1864,Z6058,Z1864,Z1864⟩,⟨(R Z2677 u120 120),Z7639,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z331,Z4843,Z331,Z331⟩,⟨Z1212,(R (R Z5434 u86 86) u90 90),Z1212,Z1212⟩,⟨Z2050,Z6800,Z2050,Z2050⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z489,Z5007,Z489,Z489⟩,⟨Z1477,(R (R Z5583 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u107 Z2238 107),Z6971,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3351⟩,⟨⟨Z764,(R (R (R Z5124 u78 78) u90 90) u124 124),Z764,Z764⟩,⟨Z1614,(R (R Z5739 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7308 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z829 u78 78),(R (R Z5154 u78 78) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1675 u128 128),(R (R (R Z5783 u56 56) u120 120) u124 124),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2515 113),(R Z7364 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z205 1),(R Z4109 u124 124),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1149,(R (R Z5281 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1949,(R Z6281 u16 16),Z1949,Z1949⟩,⟨Z2734,Z7777,Z2734,Z2734⟩⟩,⟨⟨Z366,Z4893,Z366,Z366⟩,⟨Z1270,(R Z5473 u86 86),Z1270,Z1270⟩,⟨(R Z2096 u120 120),Z6859,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z556 107),Z5050,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1520,(R (R (R Z5634 u56 56) u90 90) u120 120),Z1520,Z1520⟩,⟨(R u107 Z2277 107),Z7029,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z967,(R (R Z5180 u78 78) u124 124),Z967,Z967⟩,⟨Z1774,(R (R Z5834 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u113 (R u82 Z2555 82) 113),Z7513,(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩⟩,⟨⟨Z255,(R (R (R Z4712 u56 56) u120 120) u124 124),Z255,Z255⟩,⟨Z1167,(R Z5343 u90 90),Z1167,Z1167⟩,⟨Z1987,Z6474,Z1987,Z1987⟩,Z2827⟩,⟨⟨Z392,Z4927,Z392,Z392⟩,⟨(R (R Z1333 u18 18) u28 28),(R Z5502 u86 86),(R (R Z1333 u18 18) u28 28),(R (R Z1333 u18 18) u28 28)⟩,⟨Z2178,Z6908,Z2178,Z2178⟩,Z3211⟩,⟨⟨Z618,(R Z5072 u78 78),Z618,Z618⟩,⟨Z1577,Z5662,Z1577,Z1577⟩,⟨(R u109 Z2317 109),Z7140,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3465⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨(R u82 Z1027 82),(R Z5216 u86 86),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1840,(R (R (R Z5870 u56 56) u120 120) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2617 113),Z7584,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4801 u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1194,(R (R Z5393 u56 56) u120 120),Z1194,Z1194⟩,⟨Z2025,Z6742,Z2025,Z2025⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z437 65),(R Z4981 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1444 92),Z5544,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2224 43),Z6946,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3318⟩,⟨⟨(R Z695 u16 16),(R Z5104 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1600,(R (R Z5704 u56 56) u120 120),Z1600,Z1600⟩,⟨(R u109 Z2357 109),Z7229,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3563⟩⟩,⟨⟨⟨Z178,Z3854,Z178,Z178⟩,⟨(R (R Z1089 u81 81) u86 86),Z5252,(R (R Z1089 u81 81) u86 86),(R (R Z1089 u81 81) u86 86)⟩,⟨Z1884,Z6074,Z1884,Z1884⟩,⟨(R u49 Z2682 49),Z7655,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z4849,Z343,Z343⟩,⟨(R Z1223 u56 56),(R (R (R Z5440 u86 86) u90 90) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2056,Z6813,Z2056,Z2056⟩,(R u43 Z3015 43)⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z5013,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1490,(R (R Z5595 u90 90) u124 124),Z1490,Z1490⟩,⟨Z2242,Z6977,Z2242,Z2242⟩,Z3359⟩,⟨⟨Z775,(R Z5130 u78 78),Z775,Z775⟩,⟨Z1618,(R Z5744 u124 124),Z1618,Z1618⟩,⟨(R Z2482 u128 128),(R Z7321 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z925 82),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5798 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R Z7374 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1153,(R Z5300 u124 124),Z1153,Z1153⟩,⟨Z1962,Z6406,Z1962,Z1962⟩,⟨(R Z2759 u62 62),Z7787,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4902 u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1280,(R (R Z5478 u86 86) u124 124),Z1280,Z1280⟩,⟨(R Z2101 u120 120),Z6871,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z587 u16 16),(R (R Z5058 u78 78) u86 86),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1525,(R (R Z5640 u90 90) u124 124),Z1525,Z1525⟩,⟨(R u45 Z2300 45),(R Z7056 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z986 u81 81),(R Z5186 u78 78),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1781,(R (R (R Z5847 u56 56) u120 120) u124 124),Z1781,Z1781⟩,⟨Z2575,Z7533,Z2575,Z2575⟩⟩,⟨⟨Z262,(R (R Z4747 u56 56) u120 120),Z262,Z262⟩,⟨Z1179,(R (R Z5359 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1992,Z6582,Z1992,Z1992⟩,Z2832⟩,⟨⟨Z396,(R Z4934 u124 124),Z396,Z396⟩,⟨(R Z1382 u28 28),(R Z5516 u90 90),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2202,Z6912,Z2202,Z2202⟩,Z3252⟩,⟨⟨(R u45 Z628 45),(R (R Z5085 u78 78) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1582,(R Z5677 u124 124),Z1582,Z1582⟩,⟨(R u109 Z2325 109),(R Z7177 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3501⟩⟩,⟨⟨⟨Z158,Z3774,Z158,Z158⟩,⟨(R u82 Z1031 82),(R Z5221 u86 86),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1849,Z5982,Z1849,Z1849⟩,⟨(R Z2650 u56 56),Z7600,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z309,Z4816,Z309,Z309⟩,⟨Z1199,(R Z5409 u124 124),Z1199,Z1199⟩,⟨Z2034,Z6760,Z2034,Z2034⟩,Z2956⟩,⟨⟨Z455,(R Z4990 u90 90),Z455,Z455⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R Z5568 u56 56) u120 120),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨(R u107 Z2228 107),Z6955,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3322⟩,⟨⟨(R Z746 u16 16),(R (R Z5112 u78 78) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1605,(R (R Z5721 u56 56) u120 120),Z1605,Z1605⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7233,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3570⟩⟩,⟨⟨⟨Z183,Z3861,Z183,Z183⟩,⟨(R Z1094 u81 81),Z5257,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1888,Z6094,Z1888,Z1888⟩,⟨(R u49 Z2694 49),Z7669,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z349,Z4861,Z349,Z349⟩,⟨Z1232,(R Z5446 u86 86),Z1232,Z1232⟩,⟨Z2064,Z6824,Z2064,Z2064⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z516 43),Z5023,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1497,(R Z5612 u90 90),Z1497,Z1497⟩,⟨(R u43 Z2246 43),Z6988,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3375⟩,⟨⟨Z810,(R (R Z5135 u78 78) u124 124),Z810,Z810⟩,⟨Z1627,(R Z5751 u124 124),Z1627,Z1627⟩,⟨(R Z2486 u128 128),(R Z7327 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z821,(R (R Z5145 u78 78) u124 124),Z821,Z821⟩,⟨Z1653,(R Z5765 u124 124),Z1653,Z1653⟩,⟨(R u113 Z2506 113),(R Z7335 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z189,Z3868,Z189,Z189⟩,⟨Z1104,(R Z5265 u124 124),Z1104,Z1104⟩,⟨(R u109 Z1918 109),Z6186,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),Z7701,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z354,(R (R Z4872 u56 56) u120 120),Z354,Z354⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5453 u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2080,Z6849,Z2080,Z2080⟩,(R Z3076 u28 28)⟩,⟨⟨(R u43 Z530 43),(R (R Z5038 u56 56) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1506,(R Z5619 u90 90),Z1506,Z1506⟩,⟨(R u43 Z2251 43),Z7005,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R (R (R Z5168 u56 56) u78 78) u120 120),Z941,Z941⟩,⟨Z1749,(R (R Z5813 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2528 49),Z7489,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4499 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,(R (R Z5309 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1972,Z6430,Z1972,Z1972⟩,⟨Z2803,Z7808,Z2803,Z2803⟩⟩,⟨⟨Z382,(R Z4916 u78 78),Z382,Z382⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R (R Z5490 u56 56) u86 86) u120 120),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6892,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u92 Z597 92),(R Z5064 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u126 Z1549 126),(R (R (R Z5649 u56 56) u90 90) u120 120),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 Z2309 45),Z7098,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z999,Z5199,Z999,Z999⟩,⟨(R u107 Z1815 107),Z5856,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),Z7567,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z272,(R (R (R Z4764 u56 56) u78 78) u120 120),Z272,Z272⟩,⟨Z1186,Z5377,Z1186,Z1186⟩,⟨Z1999,Z6719,Z1999,Z1999⟩,(R Z2837 u120 120)⟩,⟨⟨Z401,(R (R (R Z4962 u56 56) u86 86) u120 120),Z401,Z401⟩,⟨(R u92 Z1388 92),(R (R Z5528 u56 56) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2211 43),(R Z6923 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u109 Z663 109),(R (R Z5096 u78 78) u86 86),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1587,Z5693,Z1587,Z1587⟩,⟨(R u45 Z2330 45),Z7203,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3521⟩⟩,⟨⟨⟨Z164,Z3810,Z164,Z164⟩,⟨Z1045,(R Z5235 u90 90),Z1045,Z1045⟩,⟨Z1859,Z6048,Z1859,Z1859⟩,⟨Z2670,Z7628,Z2670,Z2670⟩⟩,⟨⟨Z323,(R (R Z4835 u90 90) u124 124),Z323,Z323⟩,⟨Z1206,(R (R (R Z5427 u56 56) u86 86) u120 120),Z1206,Z1206⟩,⟨Z2047,(R Z6774 u16 16),Z2047,Z2047⟩,(R Z2968 u62 62)⟩,⟨⟨Z475,Z5003,Z475,Z475⟩,⟨Z1466,(R Z5578 u124 124),Z1466,Z1466⟩,⟨(R u107 Z2234 107),Z6966,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3337⟩,⟨⟨Z752,(R (R Z5120 u78 78) u90 90),Z752,Z752⟩,⟨Z1611,(R (R Z5734 u56 56) u120 120),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7263,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z825 u78 78),(R Z5151 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u92 Z1662 92),(R Z5776 u124 124),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2511 113),(R Z7339 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3884,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1111,Z5271,Z1111,Z1111⟩,⟨(R u109 Z1931 109),(R Z6261 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),Z7772,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z360,(R Z4880 u124 124),Z360,Z360⟩,⟨Z1258,(R (R Z5461 u86 86) u124 124),Z1258,Z1258⟩,⟨Z2088,Z6853,Z2088,Z2088⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u107 Z547 107),Z5046,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1517,(R Z5626 u90 90),Z1517,Z1517⟩,⟨(R u107 Z2272 107),Z7018,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z959,(R (R (R Z5174 u56 56) u78 78) u120 120),Z959,Z959⟩,⟨Z1768,(R (R Z5828 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u113 (R u82 Z2552 82) 113),Z7501,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩⟩,⟨⟨Z247,(R Z4700 u124 124),Z247,Z247⟩,⟨Z1164,(R (R Z5336 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1982,Z6460,Z1982,Z1982⟩,(R Z2810 u56 56)⟩,⟨⟨Z388,Z4923,Z388,Z388⟩,⟨Z1326,(R Z5498 u86 86),Z1326,Z1326⟩,⟨Z2175,Z6904,Z2175,Z2175⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R u92 Z608 92),(R Z5068 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1574,Z5658,Z1574,Z1574⟩,⟨(R u109 Z2314 109),Z7137,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z1018 82),(R (R Z5209 u86 86) u90 90),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1833,(R (R (R Z5863 u56 56) u120 120) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z7574,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4789,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1190,Z5384,Z1190,Z1190⟩,⟨Z2018,(R Z6732 u16 16),Z2018,Z2018⟩,(R u113 Z2921 113)⟩,⟨⟨Z405,Z4968,Z405,Z405⟩,⟨(R u92 Z1393 92),(R (R Z5538 u56 56) u120 120),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2216 43),(R Z6928 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z692 u16 16),(R (R Z5101 u78 78) u86 86),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1591,(R (R Z5698 u56 56) u120 120),Z1591,Z1591⟩,⟨(R u45 Z2336 45),Z7215,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3547⟩⟩,⟨⟨⟨Z172,Z3825,Z172,Z172⟩,⟨Z1064,Z5247,Z1064,Z1064⟩,⟨Z1876,Z6066,Z1876,Z1876⟩,⟨(R (R Z2679 u120 120) u124 124),Z7652,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z333,(R (R Z4845 u56 56) u120 120),Z333,Z333⟩,⟨Z1213,(R (R Z5437 u86 86) u90 90),Z1213,Z1213⟩,⟨Z2051,Z6806,Z2051,Z2051⟩,Z2999⟩,⟨⟨Z500,(R (R Z5008 u56 56) u120 120),Z500,Z500⟩,⟨Z1487,(R Z5585 u124 124),Z1487,Z1487⟩,⟨(R u107 Z2239 107),Z6973,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3352⟩,⟨⟨Z772,(R (R Z5126 u78 78) u90 90),Z772,Z772⟩,⟨Z1615,(R Z5740 u124 124),Z1615,Z1615⟩,⟨Z2435,(R Z7311 u16 16),Z2435,Z2435⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5156 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5785 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7365 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4111 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1150,(R (R Z5288 u56 56) u120 120),Z1150,Z1150⟩,⟨Z1955,Z6350,Z1955,Z1955⟩,⟨Z2744,Z7778,Z2744,Z2744⟩⟩,⟨⟨Z369,(R (R Z4894 u56 56) u120 120),Z369,Z369⟩,⟨Z1276,(R Z5475 u86 86),Z1276,Z1276⟩,⟨(R Z2098 u120 120),Z6863,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5051 u56 56) u120 120) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1521,(R (R Z5635 u90 90) u124 124),Z1521,Z1521⟩,⟨(R u45 Z2297 45),Z7032,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3719,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z983 u81 81),(R Z5182 u78 78),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1778,(R (R Z5839 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u113 Z2556 113),Z7514,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z256,(R (R Z4720 u56 56) u120 120),Z256,Z256⟩,⟨Z1175,(R Z5344 u90 90),Z1175,Z1175⟩,⟨Z1988,Z6476,Z1988,Z1988⟩,Z2828⟩,⟨⟨Z393,Z4931,Z393,Z393⟩,⟨Z1360,(R (R (R (R Z5503 u56 56) u86 86) u120 120) u124 124),Z1360,Z1360⟩,⟨Z2179,Z6909,Z2179,Z2179⟩,(R u64 Z3213 64)⟩,⟨⟨(R u45 Z622 45),(R Z5078 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1578,(R (R Z5668 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u109 Z2322 109),Z7141,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩⟩,⟨⟨⟨Z146,Z3765,Z146,Z146⟩,⟨(R u82 Z1028 82),(R Z5217 u86 86),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1841,Z5954,Z1841,Z1841⟩,⟨Z2626,Z7597,Z2626,Z2626⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R Z4809 u56 56) u86 86) u120 120),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1195,(R (R Z5399 u56 56) u120 120),Z1195,Z1195⟩,⟨Z2026,(R Z6748 u16 16),Z2026,Z2026⟩,Z2942⟩,⟨⟨(R u65 Z440 65),(R Z4986 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1445 92),(R (R Z5547 u56 56) u120 120),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u43 Z2225 43),Z6947,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3319⟩,⟨⟨Z696,(R Z5109 u78 78),Z696,Z696⟩,⟨Z1601,(R Z5706 u124 124),Z1601,Z1601⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7230,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3564⟩⟩,⟨⟨⟨Z179,Z3858,Z179,Z179⟩,⟨(R (R Z1090 u81 81) u86 86),Z5253,(R (R Z1090 u81 81) u86 86),(R (R Z1090 u81 81) u86 86)⟩,⟨Z1885,Z6076,Z1885,Z1885⟩,⟨(R u49 Z2688 49),Z7656,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z346,(R (R Z4855 u56 56) u120 120),Z346,Z346⟩,⟨(R Z1224 u56 56),(R (R Z5442 u86 86) u90 90),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2058,Z6814,Z2058,Z2058⟩,(R u43 Z3016 43)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z5015,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1493,(R Z5603 u90 90),Z1493,Z1493⟩,⟨(R u43 Z2243 43),Z6978,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3366⟩,⟨⟨Z776,(R Z5132 u78 78),Z776,Z776⟩,⟨Z1619,Z5746,Z1619,Z1619⟩,⟨Z2483,(R Z7323 u16 16),Z2483,Z2483⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3682,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R (R u82 (R Z930 u81 81) 82) u86 86) u90 90),(R (R Z5162 u78 78) u124 124),(R (R (R u82 (R Z930 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z930 u81 81) 82) u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5799 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7378 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4456 u56 56) u90 90) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1154,Z5302,Z1154,Z1154⟩,⟨Z1964,Z6414,Z1964,Z1964⟩,⟨(R u126 Z2768 126),Z7788,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4904 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1293,(R Z5480 u86 86),Z1293,Z1293⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6872,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z3191 126)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5059 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1527,(R (R (R Z5643 u56 56) u90 90) u120 120),Z1527,Z1527⟩,⟨(R u45 Z2301 45),(R Z7059 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3735,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z988 u81 81),(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1782,(R (R Z5849 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2576 49),Z7534,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z263,(R Z4748 u124 124),Z263,Z263⟩,⟨Z1181,Z5364,Z1181,Z1181⟩,⟨Z1993,Z6713,Z1993,Z1993⟩,Z2833⟩,⟨⟨Z397,Z4936,Z397,Z397⟩,⟨(R Z1383 u28 28),(R (R (R Z5517 u56 56) u90 90) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2203,Z6913,Z2203,Z2203⟩,Z3255⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5089 u78 78) u86 86) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1583,(R (R Z5683 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u109 Z2326 109),(R Z7179 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3505⟩⟩,⟨⟨⟨Z159,Z3793,Z159,Z159⟩,⟨(R u92 Z1033 92),Z5225,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1850,Z5984,Z1850,Z1850⟩,⟨(R Z2651 u56 56),Z7601,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z310,Z4821,Z310,Z310⟩,⟨Z1201,Z5411,Z1201,Z1201⟩,⟨Z2038,(R Z6765 u16 16),Z2038,Z2038⟩,Z2960⟩,⟨⟨Z459,Z4997,Z459,Z459⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R Z5573 u56 56) u120 120),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨(R u107 Z2229 107),Z6959,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3325⟩,⟨⟨(R Z747 u16 16),(R Z5114 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,(R Z5722 u124 124),Z1606,Z1606⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7234,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3572⟩⟩,⟨⟨⟨Z184,Z3862,Z184,Z184⟩,⟨Z1097,Z5258,Z1097,Z1097⟩,⟨Z1889,Z6118,Z1889,Z1889⟩,⟨(R u49 Z2700 49),Z7678,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z350,Z4863,Z350,Z350⟩,⟨Z1233,(R Z5447 u86 86),Z1233,Z1233⟩,⟨Z2067,Z6825,Z2067,Z2067⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z519 43),(R (R Z5025 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1498,(R (R (R Z5613 u56 56) u90 90) u120 120),Z1498,Z1498⟩,⟨(R u43 Z2247 43),Z7001,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3384⟩,⟨⟨Z811,(R Z5137 u78 78),Z811,Z811⟩,⟨(R u64 Z1629 64),Z5755,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2490 49),(R Z7328 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z822,(R Z5147 u78 78),Z822,Z822⟩,⟨(R u92 Z1656 92),(R (R Z5770 u56 56) u120 120),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2507 113),(R Z7336 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z191,Z3875,Z191,Z191⟩,⟨Z1105,Z5268,Z1105,Z1105⟩,⟨(R u109 Z1924 109),Z6188,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),Z7708,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z356,(R Z4873 u124 124),Z356,Z356⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z5458 u86 86),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2082,Z6850,Z2082,Z2082⟩,Z3105⟩,⟨⟨(R u43 Z531 43),Z5042,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1507,(R (R (R Z5621 u56 56) u90 90) u120 120),Z1507,Z1507⟩,⟨(R u43 Z2252 43),Z7006,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z954,(R (R Z5169 u78 78) u124 124),Z954,Z954⟩,⟨Z1754,(R Z5815 u124 124),Z1754,Z1754⟩,⟨(R u49 Z2530 49),Z7490,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4500 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,(R Z5311 u124 124),Z1161,Z1161⟩,⟨Z1976,Z6434,Z1976,Z1976⟩,Z2806⟩,⟨⟨Z383,(R (R (R Z4917 u56 56) u78 78) u120 120),Z383,Z383⟩,⟨Z1313,(R Z5493 u86 86),Z1313,Z1313⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6895,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨Z602,(R Z5065 u78 78),Z602,Z602⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R Z5651 u90 90) u124 124),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u45 Z2310 45),Z7099,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3456⟩⟩,⟨⟨⟨Z113,Z3758,Z113,Z113⟩,⟨Z1008,Z5200,Z1008,Z1008⟩,⟨(R u107 Z1818 107),(R (R (R Z5857 u56 56) u120 120) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),Z7569,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,(R (R Z4765 u78 78) u124 124),Z277,Z277⟩,⟨Z1187,(R (R Z5378 u56 56) u120 120),Z1187,Z1187⟩,⟨Z2003,Z6722,Z2003,Z2003⟩,(R Z2838 u120 120)⟩,⟨⟨Z402,(R (R Z4963 u86 86) u124 124),Z402,Z402⟩,⟨(R u92 Z1389 92),(R Z5529 u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2212 43),(R Z6924 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3263⟩,⟨⟨(R u109 Z664 109),(R (R Z5097 u78 78) u86 86),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1588,(R (R Z5694 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u45 Z2331 45),Z7206,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3525⟩⟩,⟨⟨⟨Z165,Z3811,Z165,Z165⟩,⟨Z1046,(R Z5237 u90 90),Z1046,Z1046⟩,⟨Z1862,Z6050,Z1862,Z1862⟩,⟨(R (R Z2675 u120 120) u124 124),Z7634,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z328,(R Z4837 u90 90),Z328,Z328⟩,⟨Z1207,(R (R Z5431 u86 86) u90 90),Z1207,Z1207⟩,⟨Z2048,(R Z6776 u16 16),Z2048,Z2048⟩,(R u126 Z2978 126)⟩,⟨⟨Z478,Z5004,Z478,Z478⟩,⟨Z1467,Z5580,Z1467,Z1467⟩,⟨(R u107 Z2235 107),Z6967,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3339⟩,⟨⟨Z758,(R (R Z5122 u78 78) u90 90),Z758,Z758⟩,⟨Z1612,(R Z5735 u124 124),Z1612,Z1612⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7283,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z826 u78 78),(R Z5152 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u92 Z1663 92),Z5778,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u113 Z2512 113),(R Z7340 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1115,(R (R Z5273 u56 56) u120 120),Z1115,Z1115⟩,⟨Z1939,(R Z6273 u16 16),Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z7773,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z363,(R (R Z4885 u56 56) u120 120),Z363,Z363⟩,⟨Z1261,(R Z5463 u86 86),Z1261,Z1261⟩,⟨Z2090,Z6857,Z2090,Z2090⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u107 Z548 107),(R (R Z5047 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1518,(R (R (R Z5628 u56 56) u90 90) u120 120),Z1518,Z1518⟩,⟨(R u107 Z2273 107),Z7022,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3412⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3715,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z960,(R Z5178 u78 78),Z960,Z960⟩,⟨Z1770,(R Z5829 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z7503,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z249,(R (R (R Z4709 u56 56) u120 120) u124 124),Z249,Z249⟩,⟨Z1165,(R Z5337 u124 124),Z1165,Z1165⟩,⟨Z1983,Z6466,Z1983,Z1983⟩,(R Z2811 u56 56)⟩,⟨⟨Z389,Z4925,Z389,Z389⟩,⟨(R (R Z1328 u18 18) u28 28),(R (R (R Z5499 u56 56) u86 86) u120 120),(R (R Z1328 u18 18) u28 28),(R (R Z1328 u18 18) u28 28)⟩,⟨Z2176,Z6905,Z2176,Z2176⟩,(R u126 Z3209 126)⟩,⟨⟨(R u92 Z610 92),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1575,(R (R Z5659 u56 56) u120 120),Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z7138,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z1019 82),(R Z5210 u86 86),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1837,(R (R Z5865 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z7576,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4793,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1191,(R (R Z5386 u56 56) u120 120),Z1191,Z1191⟩,⟨Z2020,Z6736,Z2020,Z2020⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z414 1),(R (R Z4975 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1394 92),(R Z5539 u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2222 43),(R Z6929 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z5102 u78 78) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1592,(R Z5699 u124 124),Z1592,Z1592⟩,⟨(R u45 Z2338 45),Z7218,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3553⟩⟩,⟨⟨⟨Z174,Z3830,Z174,Z174⟩,⟨Z1065,Z5248,Z1065,Z1065⟩,⟨Z1880,Z6070,Z1880,Z1880⟩,⟨(R (R Z2680 u120 120) u124 124),Z7653,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z334,(R Z4846 u124 124),Z334,Z334⟩,⟨Z1215,(R (R Z5438 u86 86) u90 90),Z1215,Z1215⟩,⟨Z2053,Z6809,Z2053,Z2053⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5009 u124 124),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1488,(R Z5593 u90 90),Z1488,Z1488⟩,⟨(R u107 Z2240 107),Z6975,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3353⟩,⟨⟨Z773,(R Z5128 u78 78),Z773,Z773⟩,⟨Z1616,Z5742,Z1616,Z1616⟩,⟨(R Z2457 u16 16),(R Z7317 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5157 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5790,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7366 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4112 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1151,Z5298,Z1151,Z1151⟩,⟨Z1956,Z6366,Z1956,Z1956⟩,⟨(R (R Z2756 u56 56) u62 62),Z7782,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z372,(R (R (R Z4898 u56 56) u120 120) u124 124),Z372,Z372⟩,⟨Z1278,(R Z5476 u86 86),Z1278,Z1278⟩,⟨(R Z2099 u120 120),Z6869,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3147 109)⟩,⟨⟨Z565,(R (R Z5053 u56 56) u120 120),Z565,Z565⟩,⟨Z1522,(R Z5637 u90 90),Z1522,Z1522⟩,⟨(R u45 Z2298 45),Z7041,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z984 u81 81),(R (R (R Z5183 u56 56) u78 78) u120 120),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1779,(R (R Z5843 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u113 (R u82 Z2557 82) 113),Z7531,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩⟩,⟨⟨Z258,Z4742,Z258,Z258⟩,⟨Z1177,(R Z5346 u90 90),Z1177,Z1177⟩,⟨Z1990,Z6570,Z1990,Z1990⟩,Z2830⟩,⟨⟨Z394,Z4932,Z394,Z394⟩,⟨Z1371,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1371,Z1371⟩,⟨Z2195,Z6910,Z2195,Z2195⟩,(R u64 Z3220 64)⟩,⟨⟨(R u45 Z625 45),(R Z5083 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1580,(R Z5669 u124 124),Z1580,Z1580⟩,⟨(R u109 Z2323 109),(R Z7175 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩⟩,⟨⟨⟨Z148,Z3767,Z148,Z148⟩,⟨(R u92 (R u82 Z1029 82) 92),(R (R (R Z5218 u56 56) u86 86) u120 120),(R u92 (R u82 Z1029 82) 92),(R u92 (R u82 Z1029 82) 92)⟩,⟨Z1844,Z5956,Z1844,Z1844⟩,⟨Z2628,Z7598,Z2628,Z2628⟩⟩,⟨⟨Z300,(R (R Z4810 u86 86) u124 124),Z300,Z300⟩,⟨Z1196,(R (R Z5404 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2028,Z6752,Z2028,Z2028⟩,Z2946⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4987 u56 56) u90 90) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1447 92),(R (R Z5555 u56 56) u120 120),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2226 107),Z6950,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3320⟩,⟨⟨(R Z697 u16 16),(R Z5110 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1602,Z5708,Z1602,Z1602⟩,⟨(R u109 Z2360 109),Z7231,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3566⟩⟩,⟨⟨⟨Z180,Z3859,Z180,Z180⟩,⟨(R (R Z1091 u81 81) u86 86),(R (R Z5254 u56 56) u120 120),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1886,Z6082,Z1886,Z1886⟩,⟨(R u49 Z2692 49),Z7657,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z347,(R Z4856 u124 124),Z347,Z347⟩,⟨(R Z1226 u56 56),(R Z5443 u86 86),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2060,Z6820,Z2060,Z2060⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5017 u56 56) u120 120),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1494,(R (R (R Z5604 u56 56) u90 90) u120 120),Z1494,Z1494⟩,⟨(R u43 Z2244 43),Z6980,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3372⟩,⟨⟨Z808,(R Z5133 u78 78),Z808,Z808⟩,⟨Z1623,(R (R (R Z5747 u56 56) u120 120) u124 124),Z1623,Z1623⟩,⟨(R Z2484 u128 128),(R Z7324 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨Z35,Z3683,Z35,Z35⟩,⟨(R (R (R u82 (R Z931 u81 81) 82) u86 86) u90 90),(R Z5164 u78 78),(R (R (R u82 (R Z931 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z931 u81 81) 82) u86 86) u90 90)⟩,⟨Z1731,(R (R Z5803 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u49 Z2524 49),(R Z7380 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4460 u90 90) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1155,(R (R Z5303 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1965,Z6418,Z1965,Z1965⟩,⟨(R u126 Z2777 126),Z7791,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4909 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R (R Z5484 u56 56) u86 86) u120 120),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6885 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u126 Z3193 126)⟩,⟨⟨(R Z589 u28 28),(R (R Z5060 u78 78) u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1531,(R (R Z5644 u90 90) u124 124),Z1531,Z1531⟩,⟨(R u45 Z2305 45),(R Z7065 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3738,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,(R (R (R Z5189 u56 56) u78 78) u120 120),Z989,Z989⟩,⟨Z1784,(R Z5851 u124 124),Z1784,Z1784⟩,⟨(R u49 Z2579 49),Z7535,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,(R Z4751 u78 78),Z267,Z267⟩,⟨Z1182,Z5366,Z1182,Z1182⟩,⟨Z1994,Z6714,Z1994,Z1994⟩,(R Z2834 u120 120)⟩,⟨⟨Z398,Z4946,Z398,Z398⟩,⟨(R Z1384 u28 28),(R (R Z5518 u90 90) u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2204,(R Z6918 u16 16),Z2204,Z2204⟩,(R Z3258 u128 128)⟩,⟨⟨(R u109 Z657 109),(R (R Z5091 u78 78) u86 86),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1584,(R Z5684 u124 124),Z1584,Z1584⟩,⟨(R u109 Z2327 109),(R Z7180 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3506⟩⟩,⟨⟨⟨Z160,Z3794,Z160,Z160⟩,⟨(R u92 Z1035 92),Z5230,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1853,Z5994,Z1853,Z1853⟩,⟨(R Z2653 u56 56),Z7602,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z314,(R (R Z4822 u56 56) u120 120),Z314,Z314⟩,⟨Z1202,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1202,Z1202⟩,⟨Z2043,(R Z6766 u16 16),Z2043,Z2043⟩,Z2962⟩,⟨⟨Z463,(R (R Z4998 u56 56) u120 120),Z463,Z463⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R Z5574 u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨(R u107 Z2230 107),Z6960,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3327⟩,⟨⟨(R Z748 u16 16),(R (R Z5115 u78 78) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1607,Z5724,Z1607,Z1607⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7257,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3574⟩⟩,⟨⟨⟨Z185,Z3863,Z185,Z185⟩,⟨Z1098,Z5262,Z1098,Z1098⟩,⟨Z1890,Z6134,Z1890,Z1890⟩,⟨(R u113 Z2708 113),Z7683,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z351,(R (R Z4864 u56 56) u120 120),Z351,Z351⟩,⟨Z1235,(R Z5449 u86 86),Z1235,Z1235⟩,⟨Z2076,Z6830,Z2076,Z2076⟩,(R Z3047 u124 124)⟩,⟨⟨(R u43 Z521 43),(R Z5026 u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1500,(R (R Z5614 u90 90) u124 124),Z1500,Z1500⟩,⟨(R u43 Z2248 43),Z7002,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3385⟩,⟨⟨Z812,(R Z5142 u78 78),Z812,Z812⟩,⟨(R u64 Z1634 64),(R (R Z5757 u56 56) u120 120),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2493 49),(R Z7329 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25956 ok25956)
