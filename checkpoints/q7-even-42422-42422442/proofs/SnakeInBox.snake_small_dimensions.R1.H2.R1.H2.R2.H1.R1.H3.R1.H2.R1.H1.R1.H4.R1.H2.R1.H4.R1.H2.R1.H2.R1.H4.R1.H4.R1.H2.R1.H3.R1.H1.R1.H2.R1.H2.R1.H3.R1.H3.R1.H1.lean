import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s26944 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 57349) (lf 57349)) (node (lf 1026913085091496068) (lf 6862900447727854010392) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 105015911309471) (lf 1080987068354396218) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638257831) (lf 1900648) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111943) (lf 123155503407128) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403964941) (lf 1008922874964770840) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 134149546344456) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 8560081977201117233194) (lf 1957999) (lf 1957999))) (node (node (lf 711647915559436422) (lf 1116999922186387510) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 62125695639569) (lf 9150666011339979096094) (lf 62125695639569) (lf 62125695639569)) (node (lf 44535388905489) (lf 6936768482219049484300) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023655) (lf 107764756545596) (lf 2023655) (lf 2023655))) (node (node (lf 12282159239) (lf 7379409277394614468624) (lf 12282159239) (lf 12282159239)) (node (lf 12282306713) (lf 123157785034798) (lf 12282306713) (lf 12282306713)) (node (lf 14564368585) (lf 9002812830075578630164) (lf 14564368585) (lf 14564368585)) (lf 3227943))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 9150359763266782461976) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624304816) (lf 8855365002464456196160) (lf 106115624304816) (lf 106115624304816)) (node (lf 136905372803303) (lf 8560054952304818077732) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 900827138461597726) (lf 2885804043) (lf 2885804043)) (node (lf 130303739125925) (lf 837756396002197534) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 6936768480020026228744) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722695761) (lf 7674728333653995716650) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389090457605750796) (lf 918839888039215168) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1080969475564863632) (lf 7527136365566029725736) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353741) (lf 127552744914956) (lf 132506252353741) (lf 132506252353741)) (lf 1933500)) (node (node (lf 2080595987) (lf 1008900884195016720) (lf 2080595987) (lf 2080595987)) (node (lf 34638576115755) (lf 131956428636206) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 134151425392676) (lf 1663131) (lf 1663131)) (lf 3211569))) (node (node (node (lf 10000375941) (lf 878285499884830736) (lf 10000375941) (lf 10000375941)) (node (lf 11879653541) (lf 8855256894083166552088) (lf 11879653541) (lf 11879653541)) (node (lf 117111747289221) (lf 1080987069293920328) (lf 117111747289221) (lf 117111747289221)) (node (lf 8855486620552901755048) (lf 8707709969688055742500) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731940491) (lf 878301994438541356) (lf 9731940491) (lf 9731940491)) (node (lf 34637904994347) (lf 7600896314765679738910) (lf 34637904994347) (lf 34637904994347)) (node (lf 130305886822541) (lf 8707908112678497615880) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856689) (lf 103365904662576) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1543675923) (lf 123158725681224) (lf 1543675923) (lf 1543675923)) (node (lf 7852236851) (lf 123156845412396) (lf 7852236851) (lf 7852236851)) (node (lf 12544308438262711230484) (lf 7674638246268285353998) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3514795)) (node (node (lf 12617728148) (lf 9150404794865009737744) (lf 12617728148) (lf 12617728148)) (node (lf 855786745484361882) (lf 8855337975369133785142) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892547) (lf 1392682) (lf 1892547) (lf 1892547)) (lf 3440961))) (node (node (node (lf 11208417415) (lf 123156242235408) (lf 11208417415) (lf 11208417415)) (node (lf 102815948431499) (lf 9150449835259330035736) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535120437257) (lf 1117015867118256212) (lf 44535120437257) (lf 44535120437257)) (node (lf 110016382146554406048989228) (lf 7010555472807673069606) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17043571204103) (lf 15033720878) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941189365777) (lf 8855337962174994251806) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405532717255) (lf 130851279847436) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114405) (lf 9002857882564526833714) (lf 16712114405) (lf 16712114405))) (node (node (lf 14295408773) (lf 6715299469142098378768) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 7600959372857044434988) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1540295949652901910) (lf 93468420816916) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 3408153)) (node (node (lf 1335331) (lf 1008916277358034960) (lf 1335331) (lf 1335331)) (node (lf 35738356244535) (lf 7822320309438543102010) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778560549) (lf 104466221613116) (lf 6778560549) (lf 6778560549)) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 30239724199943) (lf 7600770210677578252312) (lf 30239724199943) (lf 30239724199943)) (node (lf 864796144299327646) (lf 7600959383852160712768) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16577781927) (lf 1998964) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370117) (lf 1116982327987077144) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538393350157) (lf 1117015863091724312) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262138234951729288) (lf 7231862342004387381256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194343) (lf 96768432144426) (lf 16175194343) (lf 16175194343))) (node (node (lf 927828394321764486) (lf 918841538850160698) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751766697) (lf 7527046293573482151976) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573325) (lf 7010564465713276665868) (lf 123709085573325) (lf 123709085573325)) (node (lf 13872496543863466164312) (lf 129754989428796) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573011789929414664) (lf 1008893187613507600) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711688361) (lf 918839882200645678) (lf 16711688361) (lf 16711688361)) (node (lf 16711950553) (lf 127553281785876) (lf 16711950553) (lf 16711950553)) (lf 3162411))) (node (node (node (lf 872488965) (lf 3375481) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 900803493190025240) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 9150539929242110165056) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 8560081973902582349860) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624254603) (lf 123156242350110) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 123155905888286) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 97865662087176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577312605488510992464) (lf 8707800044979138199594) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 97316511015053) (lf 954868685058244672) (lf 97316511015053) (lf 97316511015053)) (node (lf 3959873587) (lf 1008916278968647720) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 7674512145478718750734) (lf 123709085524113) (lf 123709085524113)) (lf 2015470)) (node (node (lf 1269907) (lf 864770297587679248) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550600218) (lf 7527109351664846848054) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101264080) (lf 97867675353126) (lf 15101264080) (lf 15101264080)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 819744752043212816) (lf 13221666949) (lf 13221666949)) (node (lf 15637749925) (lf 7527109335172172431384) (lf 15637749925) (lf 15637749925)) (node (lf 8412670170696942895236) (lf 1008922878454431820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976939) (lf 7674728330355460833316) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758472331) (lf 900814494413422636) (lf 13758472331) (lf 13758472331)) (node (lf 34637770743847) (lf 9150422816960100646942) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062962225558880396) (lf 78074720927756) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8892402629997261095088) (lf 8707800048277673082928) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12013756563) (lf 1080976073842098252) (lf 12013756563) (lf 12013756563)) (node (lf 4093943829) (lf 1008906383632285740) (lf 4093943829) (lf 4093943829)) (node (lf 134704738771093) (lf 7231970431693979353102) (lf 134704738771093) (lf 134704738771093)) (lf 3326217)) (node (node (lf 1302559) (lf 7822257235954015617040) (lf 1302559) (lf 1302559)) (node (lf 4094124077) (lf 9150503894947532996662) (lf 4094124077) (lf 4094124077)) (node (lf 1925283) (lf 107763951239216) (lf 1925283) (lf 1925283)) (lf 3547567))) (node (node (node (lf 13745036271621) (lf 734173610880778264) (lf 13745036271621) (lf 13745036271621)) (node (lf 8633913990596238000266) (lf 1008916277894905880) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 76974940848136) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726061) (lf 6936777503711955402790) (lf 15906726061) (lf 15906726061))) (node (node (lf 43433863536651) (lf 136352529055790) (lf 43433863536651) (lf 43433863536651)) (node (lf 62125695688745) (lf 1008918477320847390) (lf 62125695688745) (lf 62125695688745)) (node (lf 936862535504150670) (lf 6567779557548658819084) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 8707718984583891894322) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 7526956208386795044880) (lf 3691192343) (lf 3691192343)) (node (lf 12282388631) (lf 1008918478260371500) (lf 12282388631) (lf 12282388631)) (node (lf 2023623) (lf 127553281785876) (lf 2023623) (lf 2023623)) (lf 3359007)) (node (node (lf 417827) (lf 8855355968876922372112) (lf 417827) (lf 417827)) (node (lf 35738356211743) (lf 7600977394952135344186) (lf 35738356211743) (lf 35738356211743)) (node (lf 15638241445) (lf 129754989428796) (lf 15638241445) (lf 15638241445)) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 819747502366670982) (lf 9150296712871999160344) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 175926223028284) (lf 9150485886046581620800) (lf 175926223028284) (lf 175926223028284)) (node (lf 66528037642343) (lf 6936723459416915230756) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 110512261243017) (lf 89620801241118) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723173) (lf 7084324430306089467934) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302231115) (lf 6567788562548890320904) (lf 5302231115) (lf 5302231115)) (node (lf 1080995317913796814) (lf 8707664936990316838954) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 26939175854093) (lf 123157785108538) (lf 26939175854093) (lf 26939175854093)) (node (lf 132504104607917) (lf 819747494782418984) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595529) (lf 8560136003903971360780) (lf 132505178595529) (lf 132505178595529)) (node (lf 1693419988130267224) (lf 8707908145663846449220) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1261056275853246472) (lf 1008898685171728400) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 136352328237224) (lf 1116998268757737518) (lf 136352328237224) (lf 136352328237224)) (node (lf 16711884953) (lf 93469494558756) (lf 16711884953) (lf 16711884953)) (lf 3391789))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 10920940892388331929636) (lf 123155503235096) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 55530505183301) (lf 7600977402648716738632) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789388457) (lf 7010564478907416199204) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 1116999920575774750) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 7084369466302363254814) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 103363220307976) (lf 130306155323595) (lf 130306155323595)) (node (lf 13577312604388730732592) (lf 7010564485504485965872) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 97316510998665) (lf 1080969474624847936) (lf 97316510998665) (lf 97316510998665)) (node (lf 133603213631667) (lf 1080987067146436648) (lf 133603213631667) (lf 133603213631667)) (node (lf 8855378520966094717072) (lf 1163278) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16510730430)) (node (node (lf 10671579275) (lf 123154966364176) (lf 10671579275) (lf 10671579275)) (node (lf 103916399648939) (lf 7379562420672666271798) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 96768432144426) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035))) (node (node (node (lf 2617368583) (lf 878307490117713936) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289417) (lf 8855274908481676066840) (lf 128104984289417) (lf 128104984289417)) (node (lf 98531217785703672605851654) (lf 1117015866581385292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 127554355527716) (lf 15906726091) (lf 15906726091))) (node (node (lf 11611021453) (lf 1080958479508570156) (lf 11611021453) (lf 11611021453)) (node (lf 61027123585067) (lf 7822284265248361283614) (lf 61027123585067) (lf 61027123585067)) (node (lf 12322785372643846045710) (lf 93467883945996) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16577896691) (lf 127555160834096) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704458261) (lf 123159530987604) (lf 5704458261) (lf 5704458261)) (node (lf 1387141673934684180) (lf 7379562415175108132908) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 134154915848340) (lf 104463134605326) (lf 134154915848340) (lf 134154915848340)) (lf 3293455)) (node (node (lf 1288063580368977934) (lf 7379562399781945344016) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953559227) (lf 1080987068085960758) (lf 12953559227) (lf 12953559227)) (node (lf 7315726437) (lf 130853695766576) (lf 7315726437) (lf 7315726437)) (lf 3293509))) (node (node (node (lf 40134926082057) (lf 864780748853870616) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350187) (lf 7822338305145354944536) (lf 33538393350187) (lf 33538393350187)) (node (lf 110514274869385) (lf 81372987424776) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177933) (lf 103365233573926) (lf 16175177933) (lf 16175177933))) (node (node (lf 81605370723237347941498886) (lf 900819991971561526) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737416605737) (lf 1008919576832491550) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 91268860657676) (lf 1712209) (lf 1712209)) (node (lf 7986896951) (lf 127555295051826) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268893331) (lf 8855121781696298680336) (lf 10268893331) (lf 10268893331)) (node (lf 16577454263) (lf 1117015864433901612) (lf 16577454263) (lf 16577454263)) (node (lf 1777753) (lf 7674584206371291693076) (lf 1777753) (lf 1777753)) (lf 3490079)) (node (node (lf 1466531) (lf 9150512881256066826256) (lf 1466531) (lf 1466531)) (node (lf 34638576082975) (lf 9150503897146556252218) (lf 34638576082975) (lf 34638576082975)) (node (lf 16443547845) (lf 114362363281476) (lf 16443547845) (lf 16443547845)) (lf 3490127)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 7084324427007554584600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575613) (lf 8855355995265201438784) (lf 12953575613) (lf 12953575613)) (node (lf 62129453998121) (lf 6567806592340562624548) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7379454317793767399558) (lf 837759151492251678) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318390292621) (lf 1008900885134540830) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 7231889363602151653384) (lf 13893197963) (lf 13893197963)) (node (lf 62129856946225) (lf 8560136020396645777450) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175837705) (lf 1116994973108994106) (lf 26939175837705) (lf 26939175837705)) (node (lf 132503030800529) (lf 123156576976936) (lf 132503030800529) (lf 132503030800529)) (node (lf 132505178595473) (lf 104463000387596) (lf 132505178595473) (lf 132505178595473)) (node (lf 1121531563521933528) (lf 127557308317776) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563877013) (lf 7084324422609508073488) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 954875276826345518) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 107763145932836) (lf 761883) (lf 761883)) (lf 3457327))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289447) (lf 7084369463003828371480) (lf 128104984289447) (lf 128104984289447)) (node (lf 125907840344261) (lf 8855365006862502707272) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803241) (lf 97867541135396) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 42334217707533) (lf 123156577935400) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486540) (lf 1008906382692761630) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886871693) (lf 8560172030501967134728) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192074449) (lf 7231970450385677025328) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936828446616682632) (lf 918844288233209928) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1089973376418857106) (lf 900814488306303020) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 91268994875406) (lf 1744981) (lf 1744981)) (lf 3293443)) (node (node (lf 12684845205) (lf 7084369458605781860368) (lf 12684845205) (lf 12684845205)) (node (lf 855787295844221098) (lf 8855301946572114755638) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1876163) (lf 114360618450986) (lf 1876163) (lf 1876163)) (lf 3195197))) (node (node (node (lf 13355786375) (lf 954842291477176336) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 7600923333064909127704) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893165191) (lf 1080987069696573518) (lf 13893165191) (lf 13893165191)) (node (lf 15772246187) (lf 6936741474914936373286) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472325) (lf 105564055535662) (lf 13758472325) (lf 13758472325)) (node (lf 91277957943850287122137102) (lf 7527172388865490616350) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967755) (lf 107761535320076) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 134152230699056) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 136354475827320) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 1008911881190506540) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 127552879132686) (lf 729111) (lf 729111)) (lf 3490065)) (node (node (lf 104464276209814) (lf 1008911879311458320) (lf 104464276209814) (lf 104464276209814)) (node (lf 12953559213) (lf 7822284280641524072506) (lf 12953559213) (lf 12953559213)) (node (lf 7852630117) (lf 104465550524466) (lf 7852630117) (lf 7852630117)) (lf 3408201))) (node (node (node (lf 92918464454791) (lf 927848735823216664) (lf 92918464454791) (lf 92918464454791)) (node (lf 24741897609229) (lf 7822347312344609701912) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 96766150443016) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676909) (lf 6567833617236861780010) (lf 15906676909) (lf 15906676909))) (node (node (lf 113809185431687) (lf 123158390030390) (lf 113809185431687) (lf 113809185431687)) (node (lf 62126769446957) (lf 8855392005370522796062) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 7010528436916257636364) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130791) (lf 8707718990081450033212) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546515) (lf 711647909048991760) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322675) (lf 123157516566574) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901705) (lf 93468420816916) (lf 8120901705) (lf 8120901705)) (lf 3227941)) (node (node (lf 88255274378863047984037892) (lf 1080987065535823888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575611) (lf 9150512904345811009594) (lf 12953575611) (lf 12953575611)) (node (lf 7449927719) (lf 1704016) (lf 7449927719) (lf 7449927719)) (lf 3473749))))) (node (node (node (node (node (lf 90117) (lf 3490135) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 7084261376612771282968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819325111) (lf 1117015865373425722) (lf 12819325111) (lf 12819325111)) (node (lf 16577847527) (lf 130857722298476) (lf 16577847527) (lf 16577847527))) (node (node (lf 84122371432581) (lf 123158389784600) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350181) (lf 8855392002071987912728) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769540) (lf 1114120) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856929839) (lf 8707655929791062081578) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7600770206283894702214) (lf 864793393975787578) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62126769446929) (lf 6862963506918730334248) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418129) (lf 8707655913298387664908) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023607) (lf 8560226102284798001212) (lf 2023607) (lf 2023607))) (node (node (lf 6715326495144419672198) (lf 7526983229984559317008) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16711606441) (lf 1080966172666970158) (lf 16711606441) (lf 16711606441)) (node (lf 16711885013) (lf 97866467393556) (lf 16711885013) (lf 16711885013)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 819738698689396760) (lf 26940786663433) (lf 26940786663433)) (node (lf 565315) (lf 9150512907644345892928) (lf 565315) (lf 565315)) (node (lf 132506789404873) (lf 8707628904894762926116) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 918823944785068062) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884139) (lf 864777994169073694) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162573) (lf 8560081958509419560968) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722695729) (lf 8560172049193664806954) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035389090457605750792) (lf 918841539252813888) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1080969475564830864) (lf 7822284270745919422504) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 123709085556881) (lf 129751768203276) (lf 123709085556881) (lf 123709085556881)) (lf 16376496316)) (node (node (lf 2080595979) (lf 8855211853688846254096) (lf 2080595979) (lf 2080595979)) (node (lf 94902964506261946789871642) (lf 136354475212846) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1654938) (lf 1343524) (lf 1654938) (lf 1654938)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 734173610343907344) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 9150404799263056248856) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172896167502018) (lf 1117015866312949832) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9150634525732254580904) (lf 9002857874867945439268) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 95117487743115) (lf 837764099630121004) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189349391) (lf 7822257243650597011486) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062963875027697860) (lf 127552476479496) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057660081) (lf 7674728336952530599984) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 1117002671837872200) (lf 10134659219) (lf 10134659219)) (node (lf 3422855189) (lf 1080958476085477420) (lf 3422855189) (lf 3422855189)) (node (lf 12544308436063486509076) (lf 96766553096206) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3178761)) (node (node (lf 12617728140) (lf 7084387473004291375120) (lf 12617728140) (lf 12617728140)) (node (lf 1548349) (lf 7822338321638029361206) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 97868346441776) (lf 1892515) (lf 1892515)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 123158389719056) (lf 13356032135) (lf 13356032135)) (node (lf 837764100167843978) (lf 7527172385566955733016) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259970569) (lf 9150666041026793046100) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177963) (lf 8560081975002093977638) (lf 16175177963) (lf 16175177963))) (node (node (lf 25840603766799) (lf 15033983022) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695688749) (lf 9150485867354883948574) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405532717199) (lf 1146892) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114389) (lf 103366038880306) (lf 16712114389) (lf 16712114389))) (node (node (lf 954846693886673028) (lf 6862873421732043227152) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503480342) (lf 1008916279237083180) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777863) (lf 96766955749396) (lf 1777863) (lf 1777863)) (lf 3424537)) (node (node (lf 303139) (lf 8855337954478412857360) (lf 303139) (lf 303139)) (node (lf 35738356244527) (lf 1008916280176607290) (lf 35738356244527) (lf 35738356244527)) (node (lf 15906709733) (lf 107764756545596) (lf 15906709733) (lf 15906709733)) (lf 3457357)))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 7822131139562495524888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 7822320312737077985344) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 6272640672762163413028) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001391241) (lf 1116999920173121560) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477755949) (lf 9150666008041444212760) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443769480) (lf 8560027915313891016712) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175194319) (lf 6936777505910978658346) (lf 16175194319) (lf 16175194319))) (node (node (lf 927828394254614662) (lf 927848738104918074) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97318390276241) (lf 7822194198753371848744) (lf 97318390276241) (lf 97318390276241)) (node (lf 132505178595533) (lf 97865930522636) (lf 132505178595533) (lf 132505178595533)) (node (lf 1693419988264583272) (lf 8560172060188781084734) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1261056275853262868) (lf 8855148803294062952464) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 16711688345) (lf 927847081589604398) (lf 16711688345) (lf 16711688345)) (node (lf 15101272217) (lf 129752305074196) (lf 15101272217) (lf 15101272217)) (lf 3244331))) (node (node (node (lf 1409359877) (lf 3408249) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 918817891967942680) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663171) (lf 1080987068757049408) (lf 1663171) (lf 1663171)) (node (lf 128108608430249) (lf 8707655926492527198244) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403045515) (lf 123158389833758) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577765) (lf 1080950779504082974) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 7231970428395444469768) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111225344864161882050265136) (lf 127554758180906) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 114908697059469) (lf 954870336271843392) (lf 114908697059469) (lf 114908697059469)) (node (lf 7718002739) (lf 1008918477991936040) (lf 7718002739) (lf 7718002739)) (node (lf 132505178546321) (lf 90169483231246) (lf 132505178546321) (lf 132505178546321)) (lf 2015422)) (node (node (lf 1269899) (lf 900799095143514128) (lf 1269899) (lf 1269899)) (node (lf 105016045559987) (lf 1008908583326662710) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843416) (lf 127554489745446) (lf 1843416) (lf 1843416)) (lf 3408183))) (node (node (node (lf 13221798021) (lf 837759150552727568) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 7600896311467144855576) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172895966150788) (lf 8855392030659290234956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742763) (lf 8560172045895129923620) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940485) (lf 918828892922937388) (lf 9731940485) (lf 9731940485)) (node (lf 25841409253391) (lf 7379562407478526738462) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027648652) (lf 81373255860236) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1085498367919390896) (lf 8781587024572645507120) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 801725406134829203) (lf 123159128334414) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7852236837) (lf 7379535393577343860780) (lf 7852236837) (lf 7852236837)) (node (lf 134704470204565) (lf 7674692289463813898254) (lf 134704470204565) (lf 134704470204565)) (lf 3178765)) (node (node (lf 1288046537603203086) (lf 1008908580776525840) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4362575917) (lf 1008919578443104310) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 114361021104176) (lf 1990851) (lf 1990851)) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 878288798956634136) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578863022218) (lf 8855337958876459368472) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485877768) (lf 78074452492296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175177957) (lf 7010564480006927826982) (lf 16175177957) (lf 16175177957))) (node (node (lf 25840603750407) (lf 837769597188259894) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737416622097) (lf 8855355976573503766558) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071971074416656526) (lf 6936714439023520940044) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8121147507) (lf 104465550524466) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080563207) (lf 7600743184681767469072) (lf 2080563207) (lf 2080563207)) (node (lf 16577388723) (lf 1008919577772015660) (lf 16577388723) (lf 16577388723)) (node (lf 1630359) (lf 1212436) (lf 1630359) (lf 1630359)) (lf 3408159)) (node (node (lf 1351843) (lf 7822347307946563190800) (lf 1351843) (lf 1351843)) (node (lf 35738356146207) (lf 7822338323837052616762) (lf 35738356146207) (lf 35738356146207)) (node (lf 16443613413) (lf 134153036005436) (lf 16443613413) (lf 16443613413)) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 1035927981128999074) (lf 6346436649659320827928) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1441187619047702576) (lf 7600977398250670227520) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66528037642341) (lf 8560036937906308562980) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6198790635083801870468) (lf 107212987285534) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403915789) (lf 7379472335485979164702) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893214411) (lf 8560036922513145774088) (lf 13893214411) (lf 13893214411)) (node (lf 1974385) (lf 97867943788586) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898509) (lf 123158390063162) (lf 44531361898509) (lf 44531361898509)) (node (lf 132503030833297) (lf 864783491727212584) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858284177) (lf 8707709956493916209164) (lf 114912858284177) (lf 114912858284177)) (node (lf 16712130805) (lf 127556503011396) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268893333) (lf 8855193839290336739344) (lf 10268893333) (lf 10268893333)) (node (lf 136352328237208) (lf 927851479636181038) (lf 136352328237208) (lf 136352328237208)) (node (lf 9150593986187708924056) (lf 96768029491236) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3457325))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 11342766245) (lf 1080947480969199640) (lf 11342766245) (lf 11342766245)) (node (lf 97926681079912863791333380) (lf 1008918480139419720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899561) (lf 7674647265562168016932) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624500363) (lf 92369915854888) (lf 13624500363) (lf 13624500363)) (node (lf 6936768500368374268044) (lf 7379517371482252951582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 7231979435594699227144) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192107241) (lf 7674647272159237783600) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114908697043081) (lf 1080971125838446656) (lf 114908697043081) (lf 114908697043081)) (node (lf 837769598262853778) (lf 1117015864165466152) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8855446076609906966672) (lf 6936714440123032567822) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3162371)) (node (node (lf 12550660251) (lf 1080943082922688528) (lf 12550660251) (lf 12550660251)) (node (lf 103916399648923) (lf 7527136373262611120182) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 97867943788586) (lf 1892581) (lf 1892581)) (lf 3391803))) (node (node (node (lf 9597689991) (lf 900827137522073616) (lf 9597689991) (lf 9597689991)) (node (lf 15637749897) (lf 9150422813661565763608) (lf 15637749897) (lf 15637749897)) (node (lf 13893181639) (lf 9150666036628746534988) (lf 13893181639) (lf 13893181639)) (node (lf 15906726059) (lf 129753378816036) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758505101) (lf 1116987276527599660) (lf 13758505101) (lf 13758505101)) (node (lf 61026049810447) (lf 1008911880250982430) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920481182758551566) (lf 96766418878476) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16443662515) (lf 8781713125362212110384) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981044251920580612) (lf 131956429054064) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1387172460931465252) (lf 7527136367765052981292) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 134154714382484) (lf 7674728318260832927758) (lf 134154714382484) (lf 134154714382484)) (lf 3375377)) (node (node (lf 10551816850382935736334) (lf 7527136352371890192400) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685107373) (lf 1117015865104990262) (lf 12685107373) (lf 12685107373)) (node (lf 7852597349) (lf 134152230699056) (lf 7852597349) (lf 7852597349)) (lf 3342661))) (node (node (node (lf 79791760605864921497911300) (lf 878307490654584856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 1008918476918194200) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 90169080578056) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177901) (lf 8560145025396877279270) (lf 16175177901) (lf 16175177901))) (node (node (lf 87420906365067) (lf 918841538581725238) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055115281) (lf 8855364983772758523934) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523156041) (lf 6494019602851450667020) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986798647) (lf 129754318340146) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671562903) (lf 9150269686876188377104) (lf 10671562903) (lf 10671562903)) (node (lf 12282290327) (lf 837769590141796398) (lf 12282290327) (lf 12282290327)) (node (lf 5973385289) (lf 9002749779680795328532) (lf 5973385289) (lf 5973385289)) (lf 3522847)) (node (node (lf 1351717) (lf 1008922874427899920) (lf 1351717) (lf 1351717)) (node (lf 34638307647519) (lf 7822347331036307374138) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443547813) (lf 127556503011396) (lf 16443547813) (lf 16443547813)) (lf 3539279)))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 7379472332187444281368) (lf 1384489) (lf 1384489)) (node (lf 106115691421873) (lf 9150503900445091135552) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500509225) (lf 6936741473815424745508) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7379454317793767399556) (lf 878304192522305566) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304007577771) (lf 8855211861385427648542) (lf 130304007577771) (lf 130304007577771)) (node (lf 8634004080183119200394) (lf 7674611221371986198536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856913489) (lf 8707709972986590625834) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361882121) (lf 1116999922454822970) (lf 44531361882121) (lf 44531361882121)) (node (lf 132504104607889) (lf 1008906383363850280) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085556937) (lf 107761535320076) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443613373) (lf 8781713142954398154832) (lf 16443613373) (lf 16443613373))) (node (node (lf 14563877001) (lf 7379472327789397770256) (lf 14563877001) (lf 14563877001)) (node (lf 34638710399027) (lf 123158993141806) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007691) (lf 114360215797796) (lf 1007691) (lf 1007691)) (lf 3506479))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 11342766217) (lf 7379517368183718068248) (lf 11342766217) (lf 11342766217)) (node (lf 125908377215173) (lf 9150512912042392404040) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789159081) (lf 7010609514903689986084) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887652990688889487364) (lf 123158389915688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 8855256897381701435422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 8707745983091911983112) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192074417) (lf 7674692308155511570480) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 936845489248256140) (lf 927851485340483656) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8929061901273685835922) (lf 918828887084220460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 6494019603950962294798) (lf 64327135043605) (lf 64327135043605)) (lf 3326211)) (node (node (lf 12684845197) (lf 7822239221555506102288) (lf 12684845197) (lf 12684845197)) (node (lf 855787295844221082) (lf 9150449851752004452406) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1876131) (lf 127554758180906) (lf 1876131) (lf 1876131)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 954852740864573456) (lf 10134610055) (lf 10134610055)) (node (lf 25841543503883) (lf 7822284261949826400280) (lf 25841543503883) (lf 25841543503883)) (node (lf 8486430125394151096454) (lf 1117015866715603022) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 93469628776486) (lf 1941613) (lf 1941613))) (node (node (lf 13758734477) (lf 109964249595950) (lf 13758734477) (lf 13758734477)) (node (lf 1450033) (lf 7600959365160463040542) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 114358605185036) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121131093) (lf 7010609522600271380530) (lf 8121131093) (lf 8121131093))) (node (node (lf 10268876933) (lf 1117024662070427760) (lf 10268876933) (lf 10268876933)) (node (lf 34638307680295) (lf 8855301941074556616748) (lf 34638307680295) (lf 34638307680295)) (node (lf 974919) (lf 130851414065166) (lf 974919) (lf 974919)) (lf 3522833)) (node (node (lf 104464276209806) (lf 8855301925681393827856) (lf 104464276209806) (lf 104464276209806)) (node (lf 1581245) (lf 1008911882130030650) (lf 1581245) (lf 1581245)) (node (lf 7315693637) (lf 127555295051826) (lf 7315693637) (lf 7315693637)) (lf 3424585))) (node (node (node (lf 110510650499207) (lf 954870333587488792) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964965) (lf 1008919576429838360) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 97865662087176) (lf 114912455598217) (lf 114912455598217)) (node (lf 130307497500845) (lf 6936768498711723900970) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113810124972175) (lf 1080963977066709046) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695672337) (lf 9150539910550412492830) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523123217) (lf 7674611223571009454092) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712130743) (lf 104466221613116) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 6715326490739862650896) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 864793387331960878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973286937) (lf 96766955749396) (lf 5973286937) (lf 5973286937)) (lf 3309861)) (node (node (lf 774711505958748292) (lf 1117015862554853392) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691372703) (lf 1008922877246472250) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040927463) (lf 129757942218856) (lf 16040927463) (lf 16040927463)) (lf 3539285))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 7379409281792660979736) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 9150666026733141884986) (lf 12819325087) (lf 12819325087)) (node (lf 16040911047) (lf 1933420) (lf 16040911047) (lf 16040911047))) (node (node (lf 92918464454789) (lf 1080953530968047640) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055082509) (lf 9150539907251877609496) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 6125057697579801018376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856700463) (lf 8781442906086034505770) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927820697673220230) (lf 900822190994817082) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 91882494649641645491159056) (lf 7084324435803647606824) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62127843385361) (lf 96766418878476) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781943) (lf 8707800054874742849596) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 7600770206279531741200) (lf 1253401) (lf 1253401)) (node (lf 16711606425) (lf 1116994970222805038) (lf 16711606425) (lf 16711606425)) (node (lf 14564368537) (lf 7674692292762348781588) (lf 14564368537) (lf 14564368537)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 837753097467314200) (lf 57727649128487) (lf 57727649128487)) (node (lf 581699) (lf 1008922877649125440) (lf 581699) (lf 581699)) (node (lf 132506789404841) (lf 93469494558756) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403029131) (lf 918841536971112478) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 918821190502826014) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 96766150443016) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722499121) (lf 107763548586026) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10035389090457605734408) (lf 927847087293972544) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8855301943827363070096) (lf 1008911880922071080) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178579089) (lf 134149814779916) (lf 132505178579089) (lf 132505178579089)) (lf 16376496316)) (node (node (lf 3959676955) (lf 819734300642885648) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550665770) (lf 1117024657037197358) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 93469628776486) (lf 6241820749) (lf 6241820749)) (lf 3424565))) (node (node (node (lf 13221601413) (lf 878288798419763216) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289445) (lf 7084387477402337886232) (lf 128104984289445) (lf 128104984289445)) (node (lf 7822338331541218279556) (lf 9150666034429723279432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9150666052579047833768) (lf 103365099356196) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 112709673787531) (lf 878304193461829676) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637904994343) (lf 1008908581716049950) (lf 34637904994343) (lf 34637904994343)) (node (lf 936861435992506508) (lf 134149546344456) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132506789224625) (lf 107763951239216) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 123158993854540) (lf 12013707411) (lf 12013707411)) (node (lf 7852154917) (lf 1116987273641312300) (lf 7852154917) (lf 7852154917)) (node (lf 134704738771141) (lf 7674647253467540111374) (lf 134704738771141) (lf 134704738771141)) (lf 3227913)) (node (node (lf 103364428988556) (lf 7379535378184181071888) (lf 103364428988556) (lf 103364428988556)) (node (lf 4362575931) (lf 1008918478931460150) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 103365904662576) (lf 1990891) (lf 1990891)) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 1080971122617221136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944578930204834) (lf 7600959361861928157208) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729796874249) (lf 1117024664016584816) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 8781442903887011250214) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43432789811215) (lf 131954482479150) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416622121) (lf 7600977379558972555294) (lf 35737416622121) (lf 35737416622121)) (node (lf 131405532684431) (lf 6272631652368769122316) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443547861) (lf 7231979458684443410482) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 7084234350616960499728) (lf 1237015) (lf 1237015)) (node (lf 12819292339) (lf 8855337969871575646252) (lf 12819292339) (lf 12819292339)) (node (lf 2023641) (lf 97866467393556) (lf 2023641) (lf 2023641)) (lf 3473689)) (node (node (lf 319523) (lf 7822338300747308433424) (lf 319523) (lf 319523)) (node (lf 35738356244511) (lf 8855337977568157040698) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443580645) (lf 114361826410556) (lf 16443580645) (lf 16443580645)) (lf 3490125)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1008893188150378520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702576) (lf 1008916280579260480) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9076870068535266164902) (lf 6494001601647080685604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187435657) (lf 774708756708950046) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 6346436652957855711262) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443753096) (lf 90169080578056) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943823) (lf 7010564482205951082538) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 123157785034787) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 1008900885805629480) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858316945) (lf 7010609501709550452748) (lf 114912858316945) (lf 114912858316945)) (node (lf 1693419988264583256) (lf 8707800059272789360708) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10330573011789929414664) (lf 9150296708473952649232) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16711491737) (lf 954868679756480558) (lf 16711491737) (lf 16711491737)) (node (lf 16711885001) (lf 134150351650836) (lf 16711885001) (lf 16711885001)) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3424633) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 927825091356901400) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 1117015865776078912) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 96768029491236) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 1080953531370700830) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 1116979577059917854) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 7674692286165279014920) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510795824) (lf 129753781469226) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 97316511015049) (lf 123158188548160) (lf 97316511015049) (lf 97316511015049)) (node (lf 63225610002451) (lf 1008919577503580200) (lf 63225610002451) (lf 63225610002451)) (node (lf 132506252353681) (lf 96766553096206) (lf 132506252353681) (lf 132506252353681)) (lf 1949886)) (node (node (lf 1532059) (lf 918813493921431568) (lf 1532059) (lf 1532059)) (node (lf 105016045559979) (lf 8855274924974350483510) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843408) (lf 134151559610406) (lf 1843408) (lf 1843408)) (lf 3424567))) (node (node (node (lf 7231862348606289805445) (lf 878304191582781456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879653513) (lf 7822257240352062128152) (lf 11879653513) (lf 11879653513)) (node (lf 1630279) (lf 9150539935839179931724) (lf 1630279) (lf 1630279)) (node (lf 7449960491) (lf 8560226089090658467876) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743109) (lf 123156846370860) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049810471) (lf 7527136360068471586846) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806735) (lf 90169349013516) (lf 61028331806735) (lf 61028331806735)) (node (lf 1085498367650955440) (lf 8707908134668730171440) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1220629) (lf 1117005970372755534) (lf 1220629) (lf 1220629)) (node (lf 7852236821) (lf 1008908582655574060) (lf 7852236821) (lf 7852236821)) (node (lf 134154915848388) (lf 7674701296663068655630) (lf 134154915848388) (lf 134154915848388)) (lf 3244301)) (node (node (lf 1288063580369010710) (lf 8855274904083629555728) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1423172670715281452) (lf 1008922876978036790) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1990819) (lf 127555160834096) (lf 1990819) (lf 1990819)) (lf 3195205))) (node (node (node (lf 40133852274697) (lf 107212584632344) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 9150485864056349065240) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 7674485120582419595272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507057823949) (lf 8560090982201348735014) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43433863667727) (lf 878304194132918326) (lf 43433863667727) (lf 43433863667727)) (node (lf 62126769446959) (lf 9150503881753393463326) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071971074416623758) (lf 8707601870102859120652) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8121147495) (lf 107764085456946) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691241495) (lf 7822104113566684741648) (lf 3691241495) (lf 3691241495)) (node (lf 12819292327) (lf 1008922876306948140) (lf 12819292327) (lf 12819292327)) (node (lf 2023575) (lf 6567779561946705330196) (lf 2023575) (lf 2023575)) (lf 3440927)) (node (node (lf 1368227) (lf 1008919575892967440) (lf 1368227) (lf 1368227)) (node (lf 34638576148527) (lf 1008918479199895610) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906676933) (lf 1540156) (lf 15906676933) (lf 15906676933)) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 1204359) (lf 1204359)) (node (lf 1035920284480454790) (lf 1008898685708599320) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 175926223028272) (lf 7822338327135587500096) (lf 175926223028272) (lf 175926223028272)) (node (lf 66528037642313) (lf 91270471270436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379382255801213173892) (lf 819744752982736926) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723149) (lf 7527046288075924013086) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772262603) (lf 91268592222216) (lf 15772262603) (lf 15772262603)) (node (lf 62129856946281) (lf 7231970447087142141994) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 26939175854089) (lf 1080966176089964602) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751733905) (lf 918826688060964904) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353743) (lf 103363488743436) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712114409) (lf 8707908152260916215888) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893321) (lf 774698303832293392) (lf 10268893321) (lf 10268893321)) (node (lf 136351657033880) (lf 123158724673582) (lf 136351657033880) (lf 136351657033880)) (node (lf 761931) (lf 97867541135396) (lf 761931) (lf 761931)) (lf 3359023))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 11879653543) (lf 1116976278525034520) (lf 11879653543) (lf 11879653543)) (node (lf 97926681115941660810297348) (lf 7822347338732888768584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474212521) (lf 8560090981101837107236) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1155085) (lf 819747502097350696) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 7527091324072197799966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 8560145008904202862600) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192107217) (lf 97868346441776) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114910844559501) (lf 1116998271643877440) (lf 114910844559501) (lf 114910844559501)) (node (lf 1089973376620322978) (lf 837764092583591980) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8855446076609906933904) (lf 7674584203072756809742) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3219847)) (node (node (lf 12550627467) (lf 1116971880478523408) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 7600923349557583544374) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 103365502009386) (lf 1925349) (lf 1925349)) (lf 3440955))) (node (node (node (lf 10134560903) (lf 918823943845543952) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 7379562404179991855128) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503794375) (lf 1008922878588649550) (lf 15503794375) (lf 15503794375)) (node (lf 16040943819) (lf 6494019617145101828134) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552868493) (lf 100066497314862) (lf 112711552868493) (lf 112711552868493)) (node (lf 91276186993368266130636814) (lf 8855301933377975222302) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920481182758518798) (lf 103363488743436) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880243) (lf 129754184122416) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876947) (lf 131956429316208) (lf 10268876947) (lf 10268876947)) (node (lf 1387172460931465236) (lf 7600923344060025405484) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 729159) (lf 8560226076996030562318) (lf 729159) (lf 729159)) (lf 3440913)) (node (node (lf 105014031999119) (lf 7600923328666862616592) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548475) (lf 9150666024534118629430) (lf 1548475) (lf 1548475)) (node (lf 7047258181) (lf 1441840) (lf 7047258181) (lf 7047258181)) (lf 3293511))) (node (node (node (lf 79791760605869319544422404) (lf 900827138058944536) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 8855355973274968883224) (lf 59926672416811) (lf 59926672416811)) (node (lf 128106595147913) (lf 91268592222216) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057627309) (lf 104464745218086) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113809185431691) (lf 927848737836482614) (lf 113809185431691) (lf 113809185431691)) (node (lf 62125695672361) (lf 9150512888952648220702) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 6567806579146423091212) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130803) (lf 130853829984306) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 6198817656675055681552) (lf 10268893319) (lf 10268893319)) (node (lf 16577388711) (lf 864791188308672558) (lf 16577388711) (lf 16577388711)) (node (lf 8120901717) (lf 90169885884436) (lf 8120901717) (lf 8120901717)) (lf 3178789)) (node (node (lf 3020234789) (lf 8855391997673941401616) (lf 3020234789) (lf 3020234789)) (node (lf 106115691405495) (lf 1008919578711539770) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369543845) (lf 1605700) (lf 15369543845) (lf 15369543845)) (lf 3375445)))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 1008900884731887640) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575601) (lf 7822347334334842257472) (lf 12953575601) (lf 12953575601)) (node (lf 108807456308923179341512744) (lf 7010528450110397169700) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1006739467) (lf 864780749256523806) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059301) (lf 9150359766565317345310) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 8560054936911655288840) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 103365502009386) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44533509398541) (lf 900825489529700416) (lf 44533509398541) (lf 44533509398541)) (node (lf 864788446778294416) (lf 8855256902879259574312) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 132505178579145) (lf 8707800028486463782924) (lf 132505178579145) (lf 132505178579145)) (node (lf 1999084) (lf 8781713156148537688168) (lf 1999084) (lf 1999084))) (node (node (lf 972861642219094152) (lf 7600833256674315042832) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638710399019) (lf 123159127375918) (lf 34638710399019) (lf 34638710399019)) (node (lf 614427) (lf 127554355527716) (lf 614427) (lf 614427)) (lf 3522863))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 15637749927) (lf 7527091320773662916632) (lf 15637749927) (lf 15637749927)) (node (lf 117111478853765) (lf 1008922878185996360) (lf 117111478853765) (lf 117111478853765)) (node (lf 9150666052579048063176) (lf 7674692301558441803812) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9887797121270329483274) (lf 94568939110444) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8707709976289488437388) (lf 7084387480700872769566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 107761266884616) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 8560136023695180660784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 936845489248256136) (lf 954873085252239432) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4094058533) (lf 927836086473179180) (lf 4094058533) (lf 4094058533)) (node (lf 12544308438262711230532) (lf 6936768483318561112078) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3350935)) (node (node (lf 12684796045) (lf 1008906381753237520) (lf 12684796045) (lf 12684796045)) (node (lf 855787295844155546) (lf 7600959378354602573878) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1925351) (lf 129753781469226) (lf 1925351) (lf 1925351)) (lf 3375425))) (node (node (node (lf 11208351879) (lf 954842291477438480) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 1008911879848329240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 9150666037728258162766) (lf 1646665) (lf 1646665)) (node (lf 62129722662989) (lf 6567833615037838524454) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 7527046280383705464964) (lf 112163272884270) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365801) (lf 7822320294045380313118) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405666967751) (lf 127552744914956) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712114419) (lf 7674692309255023198258) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295441557) (lf 5829855753602429288464) (lf 14295441557) (lf 14295441557)) (node (lf 11437260579116744491030) (lf 9150449846254446313516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 581655) (lf 90169885884436) (lf 581655) (lf 581655)) (lf 3178773)) (node (node (lf 104464276177038) (lf 9150449830861283524624) (lf 104464276177038) (lf 104464276177038)) (node (lf 1548461) (lf 9150449853951027707962) (lf 1548461) (lf 1548461)) (node (lf 7315693605) (lf 134152364916786) (lf 7315693605) (lf 7315693605)) (lf 3457353))) (node (node (node (lf 92919001325703) (lf 123155503144984) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124898317) (lf 8855364980474223640600) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595131529) (lf 114358336749576) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 7010555475006696325162) (lf 15906480301) (lf 15906480301))) (node (node (lf 113810124955787) (lf 1080971125167358006) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416572945) (lf 1080987066475347998) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843434513) (lf 8707628891700623392780) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023667) (lf 7674728343549600366652) (lf 2023667) (lf 2023667))) (node (node (lf 10671546503) (lf 6862900443329807499280) (lf 10671546503) (lf 10671546503)) (node (lf 12953510057) (lf 900822184887795758) (lf 12953510057) (lf 12953510057)) (node (lf 8120901657) (lf 6936777493816350752788) (lf 8120901657) (lf 8120901657)) (lf 3162407)) (node (node (lf 1026915284316102818) (lf 9150666003643397701648) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575607) (lf 8855392020763685584954) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 130857453863016) (lf 16577798375) (lf 16577798375)) (lf 3359063))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 7526983234382605828120) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 7527172407557188288576) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 1949806) (lf 16040911015) (lf 16040911015))) (node (node (lf 110510650499205) (lf 1080971123154092056) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416805) (lf 1080987066072694808) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560226109437932765320) (lf 6493992579054663139336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175194347) (lf 9002803834970951778346) (lf 16175194347) (lf 16175194347))) (node (node (lf 927828394321764490) (lf 900827140340645946) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 91882494649641645356941328) (lf 7379472340983537303592) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 114912858317001) (lf 6936777489418304241676) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 127555966140476) (lf 2039929) (lf 2039929))) (node (node (lf 1261021641035644936) (lf 7822131135164449013776) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953395353) (lf 900825483422728238) (lf 12953395353) (lf 12953395353)) (node (lf 15101272265) (lf 9002857866071852417044) (lf 15101272265) (lf 15101272265)) (lf 3424553))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 864774695634190360) (lf 57727112241161) (lf 57727112241161)) (node (lf 1614019) (lf 8855392024062220468288) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 6936768495413189017636) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476770955) (lf 927848736225869854) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 954849988058660894) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 8560090965708674318344) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454063665) (lf 8560226092389193351210) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 79724190736521) (lf 927848738507571264) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 8855301938875533361192) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 6493920524759159963662) (lf 132506252353737) (lf 132506252353737)) (lf 16577847487)) (node (node (lf 1302683) (lf 837748699420803088) (lf 1302683) (lf 1302683)) (node (lf 94905178124558541550665754) (lf 7084387493895012302902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101264080) (lf 96768163708966) (lf 15101264080) (lf 15101264080)) (lf 3522869))) (node (node (node (lf 11074183301) (lf 107212047761424) (lf 11074183301) (lf 11074183301)) (node (lf 11342749833) (lf 7379535382582227583000) (lf 11342749833) (lf 11342749833)) (node (lf 8412634141899923931268) (lf 1008919579919499340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052578913616040) (lf 104464611000356) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11610988683) (lf 878307491996762156) (lf 11610988683) (lf 11610988683)) (node (lf 26941189316623) (lf 8855274911780210950174) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697804) (lf 5460875833932270125068) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1085498367919587536) (lf 8560226095687728234544) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 123158994116684) (lf 12013723795) (lf 12013723795)) (node (lf 7852154901) (lf 7084369473998944649260) (lf 7852154901) (lf 7852154901)) (node (lf 119311307415701) (lf 97866064740366) (lf 119311307415701) (lf 119311307415701)) (lf 3293449)) (node (node (lf 12617678988) (lf 7527109330774125920272) (lf 12617678988) (lf 12617678988)) (node (lf 35738222026797) (lf 8855355989767643299894) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925315) (lf 104465416306736) (lf 1925315) (lf 1925315)) (lf 3522881))) (node (node (node (lf 1122313) (lf 1116982327450206224) (lf 1122313) (lf 1122313)) (node (lf 1053936882281627786) (lf 7822320290746845429784) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877828) (lf 76974940848136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726093) (lf 96768163708966) (lf 15906726093) (lf 15906726093))) (node (node (lf 43433863553039) (lf 136350381572142) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189333009) (lf 7822338308443889827870) (lf 26941189333009) (lf 26941189333009)) (node (lf 1071971074416656582) (lf 6493992581253686394892) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1117027414004498644) (lf 8560145031993947045938) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2080579607) (lf 7379382255796850196496) (lf 2080579607) (lf 2080579607)) (node (lf 12282388647) (lf 9150485875051465343020) (lf 12282388647) (lf 12282388647)) (node (lf 1777815) (lf 103364025614356) (lf 1777815) (lf 1777815)) (lf 3490073)) (node (node (lf 352291) (lf 1008918476381323280) (lf 352291) (lf 352291)) (node (lf 35738356211759) (lf 9150485882748046737466) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638241477) (lf 127555966140476) (lf 15638241477) (lf 15638241477)) (lf 3539277)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 127004935774343) (lf 8855148807692109463576) (lf 127004935774343) (lf 127004935774343)) (node (lf 1441187619047702576) (lf 8855337980866691924032) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1908841) (lf 6567788577942053109796) (lf 1908841) (lf 1908841))) (node (node (lf 110512261177481) (lf 878296495940796446) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538124849165) (lf 774706000413687838) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 6494001586253917896712) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 8560090984400371990570) (lf 16040911055) (lf 16040911055))) (node (node (lf 9346855575561) (lf 123157785894970) (lf 9346855575561) (lf 9346855575561)) (node (lf 106114751766673) (lf 9150359772062875484200) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 7674692288364302270476) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264484952) (lf 114362363281476) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1261056275853262856) (lf 7084306408210998558736) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105565331456152) (lf 123158187737134) (lf 105565331456152) (lf 105565331456152)) (node (lf 14564270233) (lf 91270471270436) (lf 14564270233) (lf 14564270233)) (lf 3326251))) (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 954846689523777560) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734412161093) (lf 9150666030031676768320) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789388489) (lf 6936777502612443775012) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 1080971123556745246) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 6863008537417445982238) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114897932) (lf 8560136001704948105224) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312605488242360368) (lf 134151828045866) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 114910844559503) (lf 123158390112320) (lf 114910844559503) (lf 114910844559503)) (node (lf 102816619585683) (lf 1008922876038512680) (lf 102816619585683) (lf 102816619585683)) (node (lf 8855446076609906966728) (lf 104463134605326) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16510730430)) (node (node (lf 10671579283) (lf 954842291477266448) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559963) (lf 9150422830154240180278) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101264080) (lf 1359910) (lf 15101264080) (lf 15101264080)) (lf 3506487))) (node (node (node (lf 2617319431) (lf 864780748316999696) (lf 2617319431) (lf 2617319431)) (node (lf 15637815465) (lf 1008908581313396760) (lf 15637815465) (lf 15637815465)) (node (lf 5302198343) (lf 1080987069562355788) (lf 5302198343) (lf 5302198343)) (node (lf 16040960235) (lf 8707800041680603316260) (lf 16040960235) (lf 16040960235))) (node (node (lf 112709673787525) (lf 123158389948460) (lf 112709673787525) (lf 112709673787525)) (node (lf 34637770743823) (lf 7600923336363444011038) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920481182758551622) (lf 91268860657676) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1085497268139327664) (lf 8781695110963702595632) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1677893637) (lf 123159530725460) (lf 1677893637) (lf 1677893637)) (node (lf 7852040213) (lf 9150422824656682041388) (lf 7852040213) (lf 7852040213)) (node (lf 118761551593620) (lf 8560145012202737745934) (lf 118761551593620) (lf 118761551593620)) (lf 3293453)) (node (node (lf 1288063580369010702) (lf 9150422809263519252496) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12953559227) (lf 8855392018564662329398) (lf 12953559227) (lf 12953559227)) (node (lf 8929278100447367282850) (lf 129754184122416) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 878304192119652376) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131685) (lf 7600977376260437671960) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 78074452492296) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057823917) (lf 97867675353126) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81604190059559036492267526) (lf 864791194952532022) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688721) (lf 7822347315643144585246) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071970524325265550) (lf 90169349013516) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147447) (lf 114361155321906) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175943) (lf 1008889889078575120) (lf 3691175943) (lf 3691175943)) (node (lf 12819292311) (lf 1080987067414872108) (lf 12819292311) (lf 12819292311)) (node (lf 135254427353238) (lf 6936714443421567451156) (lf 135254427353238) (lf 135254427353238)) (lf 3473695)) (node (node (lf 1400995) (lf 8855364976076177129488) (lf 1400995) (lf 1400995)) (node (lf 34638576148511) (lf 8855355991966666555450) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906676901) (lf 1556542) (lf 15906676901) (lf 15906676901)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 774702701878804504) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223011888) (lf 1008918479602548800) (lf 175926223011888) (lf 175926223011888)) (node (lf 66528037642281) (lf 6494019616045590200356) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454313395251101828) (lf 878301993499017246) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90673421238059478307651620) (lf 7600833264370896437278) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 6494019600652427411464) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946257) (lf 7674692304856976687146) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898505) (lf 1080971125435793466) (lf 44531361898505) (lf 44531361898505)) (node (lf 132504104607913) (lf 954855485616799784) (lf 132504104607913) (lf 132504104607913)) (node (lf 123709085573265) (lf 7674701295563557027852) (lf 123709085573265) (lf 123709085573265)) (node (lf 16712114393) (lf 8781695128555888640080) (lf 16712114393) (lf 16712114393))) (node (node (lf 10268876937) (lf 6862963493724590800912) (lf 10268876937) (lf 10268876937)) (node (lf 136352328122520) (lf 1080973869248479278) (lf 136352328122520) (lf 136352328122520)) (node (lf 1007709) (lf 103365099356196) (lf 1007709) (lf 1007709)) (lf 3408175))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824393) (lf 6863008534118911098904) (lf 97318121824393) (lf 97318121824393)) (node (lf 117111747322053) (lf 1008919579651063880) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803273) (lf 9002812838871671652388) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42332338626565) (lf 837761900606865448) (lf 42332338626565) (lf 42332338626565)) (node (lf 8707655931444491223180) (lf 7822239229252087496734) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 104462731952136) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192107185) (lf 7010609521500759752752) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 792713258540826760) (lf 1116999922857476160) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1089971177395601554) (lf 864785690750468140) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8855446076609772716176) (lf 6494001589552452780046) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3252619)) (node (node (lf 10403094669) (lf 6863008529720864587792) (lf 10403094669) (lf 10403094669)) (node (lf 105015911211163) (lf 1008911881861595190) (lf 105015911211163) (lf 105015911211163)) (node (lf 1990885) (lf 107763548586026) (lf 1990885) (lf 1990885)) (lf 3473723))) (node (node (node (lf 11208302727) (lf 918841536031588368) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 7527136356769936703512) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 8855392031758801862734) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 6567806593440074252326) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988677) (lf 102265520603182) (lf 11610988677) (lf 11610988677)) (node (lf 91277957943850287122169870) (lf 9150449838557864919070) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920480632667160590) (lf 104463000387596) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 135256306770098) (lf 130853695766576) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 117108257235091) (lf 136354475565176) (lf 117108257235091) (lf 117108257235091)) (node (lf 1387172460931350548) (lf 7822284272944942678060) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 974937) (lf 9002947934765865107470) (lf 974937) (lf 974937)) (lf 3457297)) (node (node (lf 87421510402190) (lf 7822284257551779889168) (lf 87421510402190) (lf 87421510402190)) (node (lf 12953559213) (lf 7527136375461634375738) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 103366038880306) (lf 7047258149) (lf 7047258149)) (lf 3375433))) (node (node (node (lf 84122371432583) (lf 918841536568459288) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124898341) (lf 9150503878454858579992) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013061) (lf 93467615510536) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676941) (lf 127554489745446) (lf 15906676941) (lf 15906676941))) (node (node (lf 87420906365063) (lf 123157517459510) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605713) (lf 1008922875367424030) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523155985) (lf 6936741460621285212172) (lf 44535523155985) (lf 44535523155985)) (node (lf 2040055) (lf 134152364916786) (lf 2040055) (lf 2040055))) (node (node (lf 12282175639) (lf 6346391609265000529936) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841239) (lf 918834384642424878) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385241) (lf 6567788569145960087572) (lf 5973385241) (lf 5973385241)) (lf 3195173)) (node (node (lf 3020201989) (lf 9150539902853831098384) (lf 3020201989) (lf 3020201989)) (node (lf 106115691405471) (lf 8855364999165921312826) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047274535) (lf 127557308317776) (lf 7047274535) (lf 7047274535)) (lf 3391829)))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 8855211858086892765208) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559217) (lf 1008919579114192960) (lf 12953559217) (lf 12953559217)) (node (lf 108807751456828358694338600) (lf 7674611236765148987428) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885787659) (lf 878307491057238046) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 819741997224280094) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710789) (lf 93467615510536) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856716849) (lf 104465013653546) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44533509398537) (lf 900827140743299136) (lf 44533509398537) (lf 44533509398537)) (node (lf 1080969475564863656) (lf 1008908582387138600) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 114912724066449) (lf 114358605185036) (lf 114912724066449) (lf 114912724066449)) (node (lf 1999036) (lf 134156257230956) (lf 1999036) (lf 1999036))) (node (node (lf 1269787) (lf 7822194185559232315408) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 123159530078254) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007643) (lf 129753378816036) (lf 1007643) (lf 1007643)) (lf 3178801))) (node (node (node (lf 13221568645) (lf 734170311808974864) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 1008906382290108440) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377247941) (lf 8855392028460266979400) (lf 125908377247941) (lf 125908377247941)) (node (lf 9150666052579048063144) (lf 8560136017098110894116) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9887797121270329483268) (lf 819749701120606252) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 26941189349415) (lf 7527109338470707314718) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 8707800026287440527368) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057856721) (lf 8707709976285125509168) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 936845489248239752) (lf 123158725419080) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4094058517) (lf 954857684640055340) (lf 4094058517) (lf 4094058517)) (node (lf 12544200349672429617172) (lf 7010555459613533536270) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3482023)) (node (node (lf 10335977612) (lf 8855256889685120040976) (lf 10335977612) (lf 10335977612)) (node (lf 846779546229620890) (lf 1008916279908171830) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990887) (lf 134151828045866) (lf 1990887) (lf 1990887)) (lf 3408193))) (node (node (node (lf 13355835527) (lf 954870333050617872) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 8855301930079440338968) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874309) (lf 1080987070099226708) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722466349) (lf 6936768496512700645414) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 116561319460910) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 1008916278297559070) (lf 35737416622125) (lf 35737416622125)) (node (lf 131405666967695) (lf 129751768203276) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662549) (lf 8560136024794692288562) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235077) (lf 684626311284719632) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578662) (lf 7527172396562072010796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 974871) (lf 91269397528596) (lf 974871) (lf 974871)) (lf 3375385)) (node (node (lf 855771350710796430) (lf 7600959357463881646096) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564735) (lf 7527172404258653405242) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 1458226) (lf 7852564549) (lf 7852564549)) (lf 3375437))) (node (node (node (lf 110511187370119) (lf 123156242300952) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723179) (lf 9150512885654113337368) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311039013001) (lf 127552476479496) (lf 119311039013001) (lf 119311039013001)) (node (lf 8855504637150434525356) (lf 7231916403891613597738) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113810124955783) (lf 1116992774085738550) (lf 113810124955783) (lf 113810124955783)) (node (lf 62126769446953) (lf 1117015863494377502) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843418185) (lf 93467883945996) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880247) (lf 8560172059089269456956) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282224791) (lf 7084261372214724771856) (lf 12282224791) (lf 12282224791)) (node (lf 12953510041) (lf 918836583665713198) (lf 12953510041) (lf 12953510041)) (node (lf 15101272277) (lf 7674647256766074994708) (lf 15101272277) (lf 15101272277)) (lf 3211559)) (node (node (lf 8412490009117514285188) (lf 711652307095502872) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 9150539925943575281722) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 134155988795496) (lf 15638257863) (lf 15638257863)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p26944 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x284c8098b0f0afa423c5468167160a12cc58190110ed220f43af818b161a42642bf8151161512ce58690990afe2c2c2c38b07035a423c546909b1426059c1ea81c10386168c0a687f70b4a2c2425985ac8fef404c587857d03161d8441d87f7201a14fc36c842f0e463f64584509d88063f3284dcb0d0b1642662d58b0ca12f05fc2038f2aa11f420c0bf908f1e5542560e690939ff21052848c4df020d423e2039082a11b3d840df508b9ebe20aa844c0d3027d421e041807700491ece41d87b2a10b10bc29e4815902a0d823d4c83d0f51420e8098b0d0b56162c1ca50818e1a205640a87a88ffb20f43fe8560a0ff1bf438085cea0fb41041ff856d0e5541ee1ea83baa0f305742c28550a0ef1b6438650758a4e41ce2c385a68f8f1f243e350718b1616aa837c6db0e1941b617584148fdf20843f7506b81a641a63388525098d419e036818ea0cb1bbc79a50638a5a16b27d0cfa107793cde2028f36a0c315e430a870e87f7069c1fd505f814a009282ec03b00ee3d8480a905b8182070a82cc51909d9415e1e8871ea0ab01b40c450538cc61c72828c3f71e6d1dce3e48772a09f148c2d4504d87b61c7a825c34b1c711eb641787ac8ec720bc3b146f98df21bd42e7504987aa1c7a7fdcffb0399411e1a0883d0f520d82822c3d51bd940663de875f0822062c1e19018a0871a2c273504187fe3caa80fd02f03991dc63b8901f082540fe2028730a07b10dc2a6503b81a6143424984c4a0731f147fe81cea06f1ca4359871ca06b05742a850338c9e1acc7f65031828a0cca817cf470315400e0b390108137115c2b740998132002404d462d8c5a400a816c1510a8140ae1768414a0471bdc36e86e1204540a637b902787fe1caa812c3291db5408e39490218d0e1a242e743fb87f605fc0ec464782fa191a0d8c1b101e6075a806c5772019407e40387c4a03b15dc0b3815103161d7c3b0883d10761da43fb81cd0b32150280dc6710e4140660a681c0a02f05740e04401880205fc79b501582b6055401250139ede2c32808c3e5034a0732807c46d0fb31fdc41d87d8a01b15040c5900b8fee20ec3b050098dee0fe439550078fee20ec3b550058bf61ca2801c6f70c42173c3438728a00303940914fff8dba1b842e74ffd900e1dc27fdc4111ff31da441e87bc83f300dc0fc4ff78b02153a7fac57d031d3fce0538f9e8efb01cc3be88370e85182e30586090add3f36381872a80c707b47e683750ade182c0314fcd83da084c1c886f91f993fc64198767900e1d9a7f7c5e30c7d3fb62f1867e9fd7194c05382a504d11e863d087769fd302c42d14fe78ca6099240bc1f1102d3f9632682d30142097211cc60104723f127f1c05b0add3f8605082cb04b9018e03182149fbf02b41334fdd83e21b4c19b47d1900a1f427edc1f10b6e0cda7ecc4b90b453f5e11a8216896f12dc2d14fd588ae00927e9c4230a7610d27e8c1f1002a0cda7e7c5810add3f36305856e9ed301247b44fcb8bd23eea40ac83d10511e2e3c587371f311cce39980068f3f209c40a43058f3e0c12225c4270982112a792c1eb1e4912d625a85a2840307ac2f482009f9317bc7e3c1eb04010abe213844a83f707ac02182af03f53f1602e82148f4320e43d04fc38be607f60f581fc9f3b07ac7ce4817828a3eaa39ec73d102d3f0641b877c8f0307ac02585f504011cde39b878089cb10a402f84e50c0a116a3dcc6510b451e7e3be88370f3d1cd621585a2879b1e8439a87b907993efe3298266840707ac00582029f7b06b41dd4fbb83d6080a7dcc427009617d42234fb783d617a40fe4789906e1e227dac497098d3ece00a845702c6163c2454fb19ec207123a7c8050e9d3ebe2c085509f5b209c3e74fab8da60ce27d4c2411f4f07ac0fd4fa583d6012c2fa81fe8ef3209c3bc4fa38cb202cc1344fa1815a3e7e32b82669f3b0ccc19a800d0b6e080a7cdc57f0b513e660f380510596082a7cbc7531f2b20f43b441098bda1c72083c107002604227c9c36507253e460f881a9035a0ce27c7c04f0bee082a7c6c9730db625b27c5c1ab1f1302cc2d14f878c9e10ac25c85cf0d1e126a7c2c0ad0ca609aa7c1c4151f0320b441787c08e83285c0a88b3e8e7f20c4419873f0e821f743b3846b0aba06327bfc8210fb93df62c385290b513dee5028a0f0c2a28427bcc019001217c4224464781ee3db2322c6470b6619127bbc30305d628ca7bac2ef05c22d6a7b9c57f0add3dc6112821d19153dbe2c485aa9edb069c0eb4f6b8cae1a42246c1b10049121e2468563090d3da6213854b0be2112a7b3c1eb0bea080a7b1c0e31ec53d9632a85a29ec727fc0738a089ec306a40d580249ebf20ec3fb4f5d892212a27adcd99048237227accccd0482334a3f8c7410fe13d5e22984930a0e13a27aac45309d93d4e229850f09d13d4628d85a69e9f124c2614f4d8cae09aa7a5c3dd038d3d262be816703a2063c7a3c769107a1d7a7a2c7050b9d3d0e1318267035a19642d143b5876a02c41344f418bca18f279fc3c508213cf606980d10cfd3cee33386770b9d3ce633486790b9d3cde0d981d89e6b0ca41b04f33812212221aac329078a0d52798c57d0e193cbe0ae8f2d833a022c1c84f2b834e0762794c16d0399029605280a90b453c9e2e485b51e4b011c1014f23828a0cda790c1e303f1) (q (ReplayFast.packedGroup 6 0x156c8a7d0770aa145360d683d5228543de0b380e521ed452e202872aa2931cac39483df0d02074426991478fde1dba04dc05b013545160a8900ca2871c8438f85a30bd6194433f51419ebe1b6c29e513f831644f62af870ca277183c244500ba016061a89cc4950b9d44de05280dca26b00ec04a47d98fb214f2899c0ad1f3d44c63b687ed21ed44be8938ff1218d44b683f8728a257157423444e39eca138c24d512988a613a2893c169031d448622784d0a23f00fc222417b830205ea548cb591522446627885aca11b034c846510b885e14fc25387e38fc61fe2871c5a5085e438c29f4a919432442c5ac852916a215ec88c91210a462d4c2968b5b0a2e2d545ae8615223e2a440c5511f889e1d947bf8467085e447a892c4cf0d52448e3f88822a243054488fcb57223b15fc2d5511b8196071a88ccf6f16b1445e0bc8024a22b168427751138ace3db2888c5f1088d422e845853ca21f124c273510d8d0a1352885c5ad16b144262c485a88f433c843d08306a20f175c79050dd835a0f540e050c382f2052a851c7d908d1426e30382189fcf3d9434847099fce1c223aec7330eb941ee0b390faa0b3195c1344f6780963d9a7f3c55b08cd3f860d6907a9faf1a2c3944fb39f7e1ca27c7c491099d3e1e02484469eeb123c05a84a89ee3402c29f4f438dc61532797c5e7088520f601d803f0a9d20ee02c856e82f705ec01247df894e133c3f487de907316147974837a0b2430a054c0a91f0d1cfe2bd873e905f00247d9482d83de3d0a413c58f21b9208628890a290270bc484d41f98bc207e2405c1ef1fcd20260f28fe0900f07b47eb480584463dc2401c2eb1ee91f261138f8e84170794105425d83ce097212fc1e704bd10ce2118432886b108c21a47a78f921e9a39dc8070e751d6640387588e8b209c3a247cd90721f323bbc8390eed1f8e41087e28f2720843c9475790421d5a3eac82f0fa91e1e4178786900320bc41647a5905e1e923f0c83b0fc11e8e41d87a28f2320ec3c847b1907a1ec23cac83d0f291eee3dd88128fa71eec3e94451900a11423a8c8050ea11d1e40287468b6320dc2d84733906e1cca2d8c8090b611ffe40585b08ac320042b047d58ffe158239dc8030ac111463ea8450800f1cec003420d83ca0832882c6d3028e0da419b503d8b0240f2881c1a702e60762863c6ef1e6142662c790c6a06307c48184fe583ce3f927efc1ef1fbd3f160f68fc49fe707bc7f94f8583de3e127d5c1f11f553dae3038f6a9e9b07bc7a64443884e110a224c42708910ed60f783b483ff07ac0ff421783da085a10cc1ed0431098e0f78262842b07b410a421383da084a108c1ed0421126e215849a888b109c2224447884e111a22dc42908b509ae0f7826a84cb07bc132426983de09a2133c1ef04cd0ce60f88338867707c419d433783e20cda199c1f106650cd60f883349e4707c47914feb8dfa1b5a7d1c1ef1fd508e60f682389ea307bc7d14f138b0e3d42463c0cb0182169e0129015090305c40ce432596b22864259832520c6266403590750132320a192cf6f16ba28642598b5b0c2e231c4cc832500d60c0484c8ca51da2161c24085a6918f2d742598b5b0c2e231c2d58f7d0b5a15fc5a886450a462d5c0388cc316a610bc789803f088944060a681bea1ff034c0e150fd834a0f7c86b50fb82a2062a548c16702d22a4287cc0d3037d43de0e590f58b3a1342879c491094d43c600a8162a1df16fc31f4b0d8dca2c32802c70120093efe37286df20412d1e0a88fbe95232d1c84b8a90a1db032c0b081bea1d707040e1816102b2439a874c66320fd439e0608024a1cb114c2b747cf8cc21e7e3cf87ce8fcb201c3f250e38fb2119a870d08b0e211f76410855b0fba11aa07bc0f301ee009286fc1731e6d4376295808d033a15ac24550db831e3fc438750d98a12130a86bc1670399207e3e087c3105e2084416881f0e1e1abc86ac6e921a71a0439450d19f02103a867c55921751f6e41787daa19b414c0c750c98cd64322865d0bd08cd432633185cea18f05cc046819ca18b13cc5b450c38d164306394872d0e06102285fc6ef0e1d416634580fb0e5215a482c50bd8fd21f5a067c0cf004910ee2a6903d087619fa841d083082d3efe36d900c8ed33efc3b450bb882a1ef43e0883d105e1da441681cd0abe1c3a85cc64f20fd42de2178f12a16b113c23550b38fd21d4a584c583161142c6359867ea15f0f7c5854739800e201439c50ad877206d47cfc1ef1f3d42ae0b3818aa1530234295813ca14f1b6438850a5833a05dc1c850a388a6410a850c56b0339427e7bf8764a0234044418475b8f921d6a84cc4b30132426465247e9907a1fa284dc2ff05fa268a84cc06b00de286a7dfc83d103106460f78fbe830f06442ac81868c5b1c6436b862ca11f1ea43de50838316414e3b187c0a073186c2bc806f089e13ec23550138f8e105a808c6af1f43208440f4e658ce21c7269bc5a30e3a414c338849a961f395469b82d31cc92c3621d854c96171bdc3954a8d8e062a3481f4b098dc615423cec7c90f391e664108798960f0f940b384111ff24042582c2eb01c6104e81c8412951b100c0d98fa115191fde2be87f69607422c38643fd87fa3f32546c17f0366077a509c4930b451fde0c58ff10e1912ce8418fcd09660ff484144b3a136) (ReplayFast.packedGroup 6 0x204430e4007800e10d22b5c60f0ad54956023804b0a9d494e2e085c70d2148de2859236a4a33efc24686caa49f3e84356509fa49e1db2236c57d0c2a01b40c7909f08d9493e22787d4a49b15f40c5524b835a070a924c42d08d9472e37791caa48f3ce4390514f866a1b54395502f8dde15f45a981a50eda40bc400814d229d491624c8024a487194424d52418b02122a88dc041008a153a875c16122353ece0d381c281ef48c407b448da1d23eca0eecf6121d503de07b923103ba076c0be848ca47f06ac0d4923d810a01e401251e9808647a291dc0a3020948e604790898a3e422291bc68b0926139c2b48728a40f16dc19a51f7873e36c28e8c1b303b515ae2b3856b091147362e286e6a097023c9034dd781a23d2a6b3d04b06fa47348fb4d659aca359c1a1833f1b2d35966b28dd7069236528e6c41921ba07040e381a923a20ccc8e651f7871247da8e8c04323a1439e06590e6a46b14ac09f50c3835e430a3d7c3ef02da28640d287af1ffa074a919c17920a148c60bc8f2aa45f0f6c916c1a7038148ae33e8720a45319f426452278c3a01cc3a38810a44b137c29952238922134a910c6730e41484e50c921316a5411e823875ea22f05f488b521f8a2e16b290ec5750af2299a813c5ab0aca409a39dc73b0e1d486e30a8e00a433148c2d64b03960614f250cc16d1431485e2e2867ea42b06a424d85a2a4273ff43d751b7a36e074a908c1a90381483e0768d3ca41b06b41e781c09ebb16942178f5c9acf359c19e8d5ca417034415e502f82da40bc7944189889e06227c2c2b31f0a0af2904c3ed04b23a32903c63b0a56121a900d2012412481c73d828f19e548261378285050633da903c27704f23402900d2011c4e339c13e8e16a403480467282891c354816137828705063a6a901c27704f63afa900c27304e233aa8ffc143030543c600490f0a3fb011c8fdc5f31f75412e1c4904b23ed47e6005801b02c547de1ed919fa09a1cac39086d1233d47d61ed8420a3e7023c24351f18db62f328f7c0df03a547b60b3901ea3d70124157418980da06228f2c16d02d228428eac5750afa2a022ffc5a50a8117f62ff85fd0add47468f487208fc7169425587e30a8146ee2f291baa39b377c8ea8deca09710741ed91cd07120df48f28009001600ec0208049008e070c2d0871f0e4217ac37385bf0b8a1b4410c826b0e52095415986b30cfe1a447a08507098937766ee91d10682412a8f4c5ef23d147961c3816306fa4734818838923c940362d2900ca3d30ac47dd51e587b61c840d4871f0bd61b9c00a85bf043247940e151e782d241928f2cfa3083a37b46e08dd51bbe36bc138839f057e2cd415891d5867a368a6f5c169031537766f591d51bb947361c383892399478e0b18041038547862ba91df8db616948ae453f885e14fa8eec57d10021d8c387855f0315476e3698f22a3b3002c13351d78e42473c1df51d5867a36828e8d1d11bad474e28a85aca3a30d146cb51cf854a06428e6c1ad079e070c0208163028a473439082a5077d47360d683cf038601040b18145003647341df82670b8a194c373871ca39b0f3c0d685b504ce0efa8e5c1690fed472629085ac98d7332463581191a59471e229851109153fde21e81611fed3d3e3388f4ea38b12440769148a38719c426151c18b1a18dc24151bf80160252885c5732215001e3e98006a37b02b401251bb8bc61c928dcc2ef024546de8a384d4a36b1b6440090c6a367029c13351b186c21ea43af51afa09a0f6c39085eb035a0fe439683bd0e56193c0f7873520fd46b617780e3024546ae2b681dea3530fcc8d3c0e303a1469632c80b304cd468e1f881ce8c6b010c7dd462b8c5618d42e750b9a09a0f6c39085eb0e5642e439651a18db241328cfc5eb0dcd467632785cea3371ffc3e884329523039454884d2a33303940e551979d8a14ec6bd51958d1e1a342e751938bda111a8c5c7290e561a041ef918b09a9464622d856ea31f03948904f5d8a7a1f8c2574b598b4a3d743f1853c864b0c948388b58a31b2004387518b8fe61dcc0e7473b8e7620ca5aecb5d039546262f88442a30f1dcc41a518588a6139a03ec07d230705d40ce51818c2e1c42874c66b21d145fe2b2856d033945f633885250d9d45ee0228444a2f316842635177889e3e3a8bac0f9004945ce0248448a2e311242f684c6a2df408c732516d9ec207027a7c50b1e9d45ae811871ca2d3100c398516782e606c43239014a2cb1bdc394516386621b5a319c6330b9d45862fa82ae9f6b19c428e80c91f6943860b98f6c96bb15742684b5b8db643842a04b5781da074a5aac42d09112d4e1f781a51e512d460ba85a6952316740e54a1987de41924ccc64f0cfd200e21686d90a990c9654889991432200c1928b591ede41d45ae8b510b5616b4036857f09e214845ab8b530b4a1b6c5aa4b378e060e4a401ca190afa2d647b78b5c864b2d6c5ac8f6f16ba457c5a8861514322a444cc806d064a320c700825110062cda807c42f0b4a403c29f515f8b0e16aa8aecb030a81456e0228446a20302d4880418982ce03940c491598ec644c2851c0ff1ed92d56290851516a62d54217844f214614f2401c8031ba9455e3ed846aa2ab1b6429e51538e06101c398515182ce15f424880e503961db43b788010ec61fbc0c584d1029a))) (q (q (ReplayFast.packedGroup 6 0x3d7245ac5e30bd61c62459c0db0389057e2c2808302be0672448c15d0b0a153c2a885f121da06fc87c80c1088e02342f0cb51033911f66808e2705263afa1adc26504d6029c15e4311807e179c23e84468613185c30a8b288583380c6e886a31bf907861ed872103c242e421383db0e56159458582c1233e0b160ae854e85830b040f090b90b8e16e43968b0b07fa47d435b867f06120e52160c1e12172171c00f867d04ce19f40f090b9002216e47dd867d25020f6c0f090b90e56008c1ad86fd07fa0b041628ce88583078485c872b00461bf41fe82c1058b46bc19d42c183c242e41ad83db077223147498ee3073a3baa0f0c35b07b607c40f581ef03c20b042f082c519d222f2162c00f003a0374260872085830d6c58582c50582224447342c5858a0f6c395870116160c24188927d116522460f783db03e20ee41ad83fd058241f446b88d524262242162c3db19f10b060f781ed03e20b047468e57058a39e20f0c3db03c233e42f0c8bd062e07bc1ed81f10b9207ac2dd835b19d21c84069867e862f0f6c18d842083c30f6c39587010e5a2c2c18b81e11a9e1c820f0c31703de0f6c0f883b90b9207ac0f085bb06b61cac380872d1616086c46488bf19d2230c45a8e311dca3b6c68480370bc207e43bd87d111a6232c25290b11c8d234e24e901b0866234622e863c917f003c00e928101b922f60f8835b1dd622d61ed81ef03e20ee446183fd117e0fb445e431783de0f6c0f883b903d60d6c4598317119222d471a8edf1dce3a3c13b839d118523261ed830908410c5e1ed8317084122d62e485bb07b622d433f8720916b07bc0f581f106b60f6c585928119d2234c468861511923c4c46648b387b60d6c0f781f1077207ac0f688b3191e38647178e311c1e0b2473988d6916707bc1ed81f107720ff445a88b7116607c41ad8eea91670fb44594c8f991e003c0f681f1002e08846488e690126065c67a4c8f83de07c41dc81ed1cda3b7c7738e8f073a0b2446b4c878bda17c43924c85990e08ac112822f1909321e643822d0442323a677ccef1a0e3b02643d26b190d341e716828f1a0933be6778e45050a3452677c283051233ba67fccff1d3238fc1378ebc99ff33fc13882831c4133fe71482771d0133d61a48d76994f19dc3904c91994e08b41108c90994f39b410f8ca699d333a467f8e8b051e33d267fc27704f2341a674ce191c5e09f46744807900e389467f828f1d39201e403827d1df1201e4038e449d3f3a7c7748cf704f633aa774c28124f53a7e6898e4104f23a6a748ce9104fa0a3c7114e9199fa09dc6764e739c620e7470c4e479dd20e747484e1d85023c12476c129026a13a2475c8eb11da41fa6a7c6b31fdd34364ac861512812456927876e91ff17bc0ff4849873e3a7a283c955128213e44a5435b864e0f6c396872106b647d414d90ad24d90d6e1fe8b0b0e5615941ed835b233e0c9c1dc8e1d2172007400b907d0a0e1c843808d0d0ce6245447f88eb109223ec44a84210612040446a8fef116a038c1f886171a9d24561ed872107fa0d6c19383b916161cac2b2919f1c3a42e4686867320fa1c0419489151132108448c81ed0612235c7f788b7040e0fcc30b8e729c3b109c2a7815d08420e5418488c506522302686c8bf0652230a283c3db0a0e33e618784208a0f1cac39683db0e42193c2b28b0b233e042438f87010ad2141a1adc3db0e561c042b485650e5a2c2c136919f0e421c7c084864f06b6141e21086b70cfe1a44286849309d204a4262854b038d0d6e395872d07b60d6c1368327215a1c842b28b0b233e0424939864f24c649fc94085071a1a3a7439683db0e42193c0f78269003e42e2283c26d07360e7c283828f24da33e2283c26d24da38721adc26d0e5a1cac1ed8327215a1c8493983fd0a0e42e40f688eb06b60cf4723435b864e09b485683fd0a0e42e4475872d0e560f6c39085651616467c08492730c9e498c93f928103de480400b8701100e0d6a71dc5090b5d201e68a82791d39141e193826d215a0f6c396872b0e421594585919f021249cc327926324fe406c48a92810e3e49e4380842b084e131494186910a0e3d0448386151e0d0d6e71d880706b63842941c3db0e5609b439687210c9e0c9c856801f04d249cc19e928304fa364248ac915122e42e2941c26d0e5a1cac1ed8327215a1c842b28b0b233e0424939864f24c649fc94083fd25060574210839505b6335419e8f58a5070f6c0e3528187b61c84585919f0e5615942608fd9036e153a93fc64f04da19fc35b926d226e480293ed1bb0c7d3be613b8ccc9a1b09b41d08d0d050209e477c92731c7549ee1498e1aa4f32c2c1fe927911fe240485c5279864e09b48568b0b0652246448d90b8a4ef010c7d352759ace0e52856c3db0e5a42b41dd5059814e4162939c64f0bde498c7dd41098dca04242a647a78ff61e9c1ab42dd84b20b726c6c3451b19394e7168cef051a394a938c2591b8149be7a88657076a168a936c65704c9391e723835b1c2949ae1138e0c85bb0b7470b526984863e9a930cc0306522f4a735c1a514320fbc93042c19cd60b041648e5c9cd73ac415f8e6aa4cf17bc79252658bde07f2931c00f002241fa930c7ab0f660e8a92fc48d0e41497633586e50e3903fe07f80fd0049496e08a8d30a4b3037c0b281d6a4af) (ReplayFast.packedGroup 6 0x4be296acfaf25a94bee74e8e890506389297cc16d0dde0f6c97c888310fe293c1f790650f5220a497b906f15014be61ed86ef2426244c487929317f64bde92f904ca5eb4b2c38383fd11f223dc1ed904d0e42123493a52f397c6186c58f52f18a02113c95e52578c3616942179080884b109492b52ef87ae232a83bd07720914bb61eb920aa5b71bfc2e692daa5d7054436d85fea5d31a2c39490e90e4128de1ef8e6d155e28dc5b991a782ce469a965d2cb25d230ac0b99040a133459c84c52e9a5964ba43838393212e4b2a974c3fb150e2f44377922f2526317c0b091a107f62f440b4895312aa431c41487a907b63ecc0be83df07ee419460052e78dde4a4a0bec1a702fa3caa972c0fb1ed905f60ed80a302f94b2e9658c2aa5c70e0485252e181ca462a7bac1ad07aa07147ba85a2a5bf17b48f552dd8dde1c3296dc45321ca18ce319817aa5b33e241de52d7a5862ff296acfb90aa54b4e046858f038e4a7446352d181c6073a965d2cb15f94b3e22b92a2a59b09641d4443b8b0210ea8dacb530eda46d482652cb87fa46bc600921317a14b267918fdd0b6e171433f8722a58f06b406883d303851d0e17683e30d0a103c35782d59f421f0a12fc0ed258905ae36d908a816f038c28182ed07d6424c20a85590abe05b40b587bd0f821f0c7ca879510021d5c0e7870f20c2048409181a30c2e184405c80b700ea1d0c7e0878919d20b6416a868304bd4b1634292c122461ab2961d2930abe2d1a960c6852445424e07183eb2126074286ac7c10f8620047d0870d21aa1ab2867c1a507ca433c95952bf90260bdc25952bd892203940e5914709a14aee17f82f909654ae620a908f06c14ade1e28b06a56b0f2c17b8416a25f0fa40b3912f218e20a441a8f950f8e074408a8414a56706941f29094968f16945a34e3182b2058401248238afa38c23f2c1a507ca0f1c20944af8a0602e432f84af0d621f9441151e3a3c60702958ce2b23523a0a957c1ab018e070a90ac4290add120600d9214819b197c35640c38186033401241578b0a055c24050818aea4202956c2c50b0a444481a4b518ace2d42955c4590a5d0136124847900993cb62b2856d0e063cb23d3c7a70bfd4aa60b8814aa54f05d4032456b8aea1dac3b68f5f100215aa852c58f011a4292952d26503fa17cc38e50a18ac64282941c45700c949ce046928324e54a8e24584852543179c157506f8aea41ba3ecc50309ea27b2385d22322461aba32ec7d908cd10c627f865d0862129a2abc70b0aae1c42845c5a50aea422a808d0112301422e30a842f2103422c38848978dde420450c415f858a40d40af91108ad714f4388842d0ad5225644a889700494a7e1f283e9136d4a760ba807f03392c0e2bc85a5085e1b6c58151cd8b6a4732894c51322514a6e1ee871ea5330f1c94bc2f9081d4a562c3850f0b514a4e2be815123bd4a4617b928f878e103a934c5a50a7d05f60be8143004923ae38188ea9cd70ca4735512f8afa44ba922c57d2301403e2b9900ea1c715cc871520387d62c128d4c26f2405449e0b691a8a17f15f485f44518afa449a212c42508a1167e2f8859e9a9f17ec6a7521d807a49a2828c57d243907e6056826283c7078c0fc4b0d82e64142275c57f0a9d138e2c08b0c88b713b42758459248902be2d180af09c5016602c847108b51f7e24887dea37301b48dc528d88524a2e2c892898dee15ba943c30f250d383e1ee8e0ea50f0f5c06882b8a50b15dc4a8520b861e482a941c5c10b72190c642863ea503160c2a650d9884e10ac86c527f8afe153293dc427085217042dc85870a52120c242808f0c7d49e610b88049e2f3c5476386991e2d3cf628f84c49c27090c0ff4d0d8b8e16e479e4ca3a4a61ca2649cd0d12a9321629590d6900b321465188051c2608a46495273884e10a42c78488a4d710a438b87130add493e29291c083e707cc74f82911d210ede1db85a29e67163c21384290c763cca8fac4291df31c0c77c51cf8856470e0d685a2a383109c21591c2858b1614162519f8856436e0d385a2a1af109c214808d0b1e121285cc5191c51398e213842b0ce21322714c42b0852410a651cc85194638a410f8e62a163109c21491c0a15b09147474f5da3d235927a1c59108521bec77cc1770add18ce07a849909d1167e2a58448874b1b8c82443a3874a167c1d146298c5218ca4cecef9167a038c4ce4ef981da03944ca444b808a17b42254eeb81ca2e72774c26304ca002c75e4ee783e207bc1df4ee5814e473a3e4c1e50f913b7e1df80a723ad3b6e0f782690b8e009247fc04311fd3af62da81fe9d33029c1314e8f8bd2010c0ff4e8d80ae04e2739c601042539b60d290d69cd317a41258e3f807a07fa11fc23f1c7d1dee3a3877a9caf16f433f4e4795a210bc5654e3f8c0238d602b82169c63059c86d4e218c0e084a707c0d10385380e02e82109bfb2e2c07289a88c9319243304dd180ae08526bbc0570421345622e852e9a0f1dec3a780ba99f316d41354237846e015c67ac607042933a6027820c992304340834c8f8146040a473c0ad1e99235e10587bb8c3a1e163dd878491ab181c7e2435f815a0174085435d86be157c1ae48d38ca60a6c7ef48cb81a2071a2c5c58b209d23261ea924a918b051c1bb8336918713d427c8c32917f160c7a148bd8ae6)) (q (ReplayFast.packedGroup 6 0x28741ee90eb06f1033632f82591036033414b83a30752185430886130d0607dc19585970b361ffc25387d1086918ce43f888309e213fc53484531fee18cc7e7501f89ea03b49604ead8d021a349a18ead019a1abc3568a1d0cb60f7406882b90c2e0c2c50a4ead90fe220c27884ff14d23fdc271858125b646523c3c821256e0f140d28a31240625bc38188370e5229ec340849101da1e1c540881d09ae15742ad81d3230e41ba40ec7ed0fe620043b9920b20dd1e1e38187290e5621fc44184eda4ba3efc81083650dad08c64108a5d02ce15f40d292630462053480f437987ba077470780f908b2445212bcf690e4508c6410926314ba2e3c1bc92cb02ce069411889d90a060bbc07181cd0ede1d5c09080b501723d2c1924231904206940b38b8f06f24b2c9a38c1f0e0615f47568231184a1b6c0b581510bfe30343fa84530a263e548f784ec846320840d2816706f24b2c9a38c1f2696095c592861705d207343b5876d0ede1ecc400878723ba3e842ab834d069e0d1c3578231059a0e8a12bc821034a059c9a38c1f093a4a4c40d832507ba034418581cd0ed61db43d9880123ba155c1a683470db20e8c96a82570565206e32f83c904b20b8c3588819103620743d8879110020e8c14b83450aad4d2e497892d09e213fc606918508a63fdc24c934982f63f3a756c82102ce3ab49618c249d5b20840d28b8f25964d1c60f892f125a3ab29a3c4f501da074c8a392c09d5b1a3c34693431d5a0f749a2c7210e3e1b7c79c4ead893a0c9432f82591d5a4c2433f53439e9a4cb40d585a2a527183c30a8c0d0a2616042298faf811e122a1bcc1670afa06944108379029a1c0c39486810d16307c24880ed03a61db43b788010ec61fbc0c6922309ae019c27884f3089a156c606870f2526183c9208c2486f3059c0d288210e061ca4340868b183e124407681d30ede1fbc91184d709e6156c606929306f2309436c8faea6231aa4892881d0ab64632969c4910afa4a4c36d81510ab617fc267927d8fde1fe293cc3e91755498e4109056a42f30941f28bfaa417157c0e95057a0ae42a61f583e51701415e5ed8edf87e22e3a038c071031d3626979861b07ca303251bc17b2655208651b90711041182e30582169a9f16e42e0863c90430f6c51b83fd104205546a781ad20ae23247ee8ede9a9f28dc410815b02ba0f6c205849d0e0e3624965904d0e4217ac37385bf0b9a17142e586d1242e1ca46b392af1a9e1a4497e901508b2482c0ba856f0b1e0c2429b93111e31362651b882102b605741fe83db093a1c1c8268f690e4217ac3398fbb0dce16fc36887290d6e1ad435983870332064c0cb82130ade121c40284e5027a4d12410c3fd07b628dc205870721ba07040d483870666208496590a924fa362430b88b911764b4c9a250a98e0e0c243228d899b123c1c19f8ef090430f6c51b81c10e3e1c842f581ab0b4212740e381c90ce6198c0f0841d24f2163c94e8821021642a406e8039008a498c85087290d6a121293cc49d146e078420e83db03821c8433981c723d21c7c2f58387035606a486e83fd0e0e456c16286e70b7e17342e586d10c861ca435a82132686037493c934593222c7c58c8b1b01c61eba9a1d087027a201406f8b1f0f5e2c6a93cc009007249e29a0c0a3267d205619f8814a67f014c0805235811a48d299ec6a9103a4cee4008556895f0bec25751618096458285bc615216d4ce635a8728a28345043f5533780da320a99acc8708854cce2d2842f0c361b6c840527da00a49f2998c41d03c128de51b870707fa49d2990c0471f8d4c6e32f86b0a5eb0d8419383bea34301140e25143828a0ce2382c7050dfe3ce2817c5bb0b9219fa51bd1a1146d3d7609b80df0f5d28de88e8a3680c3084410980610c1520f623d883d088d28de8d78f5d0816072497a849d07b6078420e814d07fa41342a481e107be40bc34981c922864c842be816703161fdc3af86ef1f2a28dc4de502f910623e48178912a2871c840f083df209a1b942a48f690e0e0ff41ca816122860344957920b03d6091c12481dd027e04dc98b80f90a5d450e0ac81612602450c33f819f035606dc2e4864f0ca60094394920100f21ba498d8a1ca65f15f40b3818ca65b02cc135532b88ae3f3a90bc5b7242d4c6e98d8136a653194c134532783d607bc1594f5da41a4c8c1ed83fd209a1b7c7ae530ba6161c7a7aec3351eba071a992d0c7230e2d4a991c3db0e414c865279213147d4c7e0218fbb0dca17d42a9531d8c2a3c6298dc0df06f14c660d683bca4170344187920b0566194c135525b9906496c6ea531788ae0204244531582ce1fda989c053012545d614c9174a62313fc986530f808a0aba8ccc16723310de62be81670e1a461c0e9437786f20ddc2b7530d8a062782985cfab1ac94c262f585ed0aa54c1e7b080c1037d4c0e2ba857918794be622b848aa5ef1bfc2e752f5a5ea4be4965930325ee41241ed8721035a1bbc1ac814d23c22a040ac8fdd260b0efc77288c8a5ef05b40a68a4f07de06941ed887f11064bdc82692e923aa2a0436c8a7b146217fc07687f51f2a074a981d2f525f205340b686ef23421fda980c5ef1f754bfe7ee91d6a2eb029c06e40f581ea45d297ec5f31f8d4be696592f525f2283445588a90dde0f6c97b929315ed4be697a92cb241a) (ReplayFast.packedGroup 6 0x210441f837912c6069490989610e06257c076918a903b03b44af44cf86ee12747be90630b5644742d685650ae213c4395872907be1a042678a6b14ca299c4db881d148d26de83192c72299097e176825e903b26dc0d2881d01da28a2267cdf70c2a434c248844f2622133c32d87ed0e3a200485350d382d629e26fbca7d1506124422785a5085e133c3ef87eb0cb63d7c8aa871c90470f54391446786ee127490f883f1082474c4b8846712c60f5484e914d20921c844af89610cd217ac1f582ed0dde41fc20a87290f82465440086df20de25b2233c46712da05ac94a896688cf0f940d2857f1f3613c428783c51e7e259c7fd87c10af218542ae8466903720840668377093a25947be906314aa297c30a84ff1bee296440d85171046296a6fbcf7d14aa418c52f84ff0c2a124422785ab184e159486991248eb7140c05c875b1bed412e0e89147132d1c2629e87f91ebe3dfc4158708a01b185c2ab4f839f061c32511ca41016e288a7faca51016e28927ead2d9077a3ef632c849a9f130c0c20b4bb985d604825dac7e9203e257a51dd09d145228ec5d8c2eb02da424a5c6ca4d149610bc48a927d0a792e2e400913c904710bc41149b7a03e28a24d3c0e51006289a4cbc4f709a124562808491231d165e16d813686ef0ddc84e859686d30da42b748eb882a414c926487d88523f5240fc2f90796105a092c50102491f9e1f582df08291d6e090875b0fcd200e28182ef258914fe05c832489c3169430a853f21c63d7c2ad882b20c1123640a83be88db1a047c743778afa0ddc236848d100613847be85870b5e1c7c39084f10db217ac32d881f10fa43547c4841490fb0bb44d3481f8cb615f4181912f21aa10541ef872b0e5a193c47544e1891a1a4c0b3871f0e421b642f5881f10fa12748258f9b0dbe1384298487d82ce10c488a44e1909621348ca84e10e521c0c4db481f8cb61a4c24e85ab223a16b42b284f10e521a04327933d0cfe18544658be1029a4032401d15f02ce0ddc1e183dd08da1234349857d093a200c48a89c5132e185427f82f9103e105a401c3c30b56487c88e85650e521cac1ef92531ff6067c2d18f650936004c005801d23f24c1a246c167091a3df483a8fbc891b200c43e871f0e4212340b38431122a48845c1448da096212c426848d139921f61ee887d122b059c2188b35256a1f043b18ff500da2df243ed11d2095200e831911d25ad11b695b837786ee4b0c88e8bd886ef059c383880306ee21f42368503122a161c2d7850f171612440728b3722912e2e9618c1c922b140c0b3857d2586302c036818f171a1d940718757237121f643e907508da06940b38bb925e24b0c605446da586275a1bbc8031f3613c48a891d5184e0ddc28789d524262ed4381872b0e522e2c1ef868105de245473643779f3613c42bf810902ce43f48f7846d123e24749098377176147be2bf81091f36213c428921313720dde381872b0e5213748ca83770dbe1b5a8eacbb920ea143c6104bb99772474c87e51519f3613c42bf8803034a059c2489151242626e4381914901da26a287ec1670afa2754604921300da43f45da4bb982ce15f44ed8c0f242601b45dc90fd831e1c0c3af872b1f2a43f2401c57d1efa418c90f85ab223a16b42b284f10e521a044018c2723aa4b4c0b58c08a3ab302c60e861509224c42613c65b0cbe1c841ee83249007309c9698c2088cf20043ed87111006119a8d8c7c10829461e063817aa22b22045be504ba58627227dec9cd08622e0a7c4c3eb134d3ab61f58b829bef140c05c865f095524467cb8120904737c47978df68fbb208c3ee8764921b1c0c394446d88da220421686d924fd22062be806d0c2a063c7f8855690fb4b0c613481b8a2e3e6a40acf8910591ffe2f1863c8f230bfc30b90ce8f0f0f9493c473996f210c44de46ed8dda0bb417c8b408ddb2e8416f8b6e8d071a0c5d082ff16311a0e17282ed166118ce216842f20962efa309cb1905be12ca308c5a10389165e3838392819b03343838821072513861f484e089db1d8c92644e182ce07dc20886ef02ce13841a6834123624932270c6ef02ce431c40a9314894f3c8c1df437987aa497c824432f87d60fa45bc40cd819a12741ea84030e061cc47de8331065e0f547de81f1035a473c1bc91e288630bac84943a987aa06b41ef83bb066224bc49687030e620de61ea81ad077a195c96c85a3105a126c8ca832b8dca19e439140cd90421c1c066839283ef1bbc2be87bd0f821ea4400876306c2431c1a3818a829f0f0c20840eba4262eda066d263019a293c5c0882117b61c0c9618bfb02ce15f4486891103ee30041769093082a42544e587bd0f7e1f043e1819f0b3216740d081a31f2a1fa43f088010ec63e842d181d1203e062c06f80eb17ea053c39c832b06f22f8c2898f5486f310c483082310dda1bac34187fe8657126448789130d0213841188be31fee4d22118c61509fe1aba0fbc703121e244c39484ed0e55033611883c5256e06949318a31240625bc3c38a8705da103c3de87bf0f821fa47af8801203e29ec06691d51502169436d816b0a7a46042ab8a69085a2854307851323e5033611892b71462498c3c38a87078a0bb420787bd0fd2407c53d87030f863e843df87e10f221ec40d2920312de21fc440887d110614e47568633019a)))) (q (q (ReplayFast.packedGroup 6 0x138c7fb886310c205dc3818fcf265611547b084670b9e168c4e58659091f0f5420183bc86a3208402689d9016e097c2c790350db20b14216815d10c621841c089bd07d205b490989cb035a0de441385a313f202d424789b105da105484a87bf0f8216643f088011eea12b4350855684bf013441089d9016e12744f083511322097c99989f28a2b17b4221425f8b0a0574956911b104e097c4e54351809a278441089d9016e12741a889f3070226f43778b02899f15e4384435193c215e42c2815d206a4ab436c911b070226f437783e902da1c3441487a920ca25b216ad0371475057e2c7815d1fee4a7416a404d90421c1c0268391016e1c1c410815f009a42940ae814d0a2a023424e870306a215d42d286db23be15042af8f5f1056155c3078a3b099e15ac0d683d51192100c96385978e623fcc1de44cf8b4a15043fd87c70fea3e540d283e5078a133c0e9840f01a2037c2cb456b963e460460044cf8b4a15043fd87c707ca0f143d3840f04564aec59843518e0602dc0bb849d02be02343838821009a42940ae858f02b6265c0aa814d0a2a253c62a84cf06a242745fd44cf87ba4abc43e856e86a30f145978b6d05e207d44d387bf0f861e8c7d083570db22e3462f861709ea4c6a026c515016e057c046858f104212741c08351009a05340aa815b099e15d48ef86e90dde23dc47c8a671192030443e8b510add133e046858f132e0e044a78bcd18aa133c5fd83d511924b1c0608b6d10fa0f2c951852b026a04ac5cf86ed241d133e3d780ed173d013641080b70a2a057c1c08351011a163c3838dd721ba06742988a390f0e05942ba85a50db615ac02686ef20de478441488350f521f1c8328361169a300419f9296809b163c046819d02ca0e043c390a1253a23dc47c8b4917562f4446381a5253206fc0e987bf1ec2037c7af81390a7a01345aa43518b1e1c1c0ae8ff71072375c86e929d0a6205943c382d5121e23dc466895320ca423c94c42d5858a109c267415f816e057c0ae9303029a145431982d506a21b6c8ef86ef177e495c58d4351a60630f45e68b2f0dde0fa40b683510c361c3c5b68829258e1ea48328bfa85ab18cc28a80b702be0574981814d10420b542d286db0a821fec7af87c71056155c1848a45213a1eac596c3dd24412916598925718811eae36d8b2d25e6495c6c483c516c60bc420742d58c66145424e80b702be05740ad844510421c1c61e8b2f0c361eac1ee80d1258e488490b8bfb0c8a317c1e28eff1a2213fc17f84a50d620b5420747ab8e0642745da46338a2a127405b815f02ba056c2229303029a022c5ab87ab23be1bbc52286331be91eae9818bcd06a22db406892c706163d745fd435187d21bbc1e5835117f641dc41a87c7081e0b7c5cf4351879605b41f49065065239ac3d587a90f461ef41a8826f081d2d5e1c080b682bf02dc86e8dd70a2a20840e4849d0e0e3cb40af930314ce0e045da86db165a495c5b18be305e206941f289a70f7a1f047ca880120de46042af8c4103a620dc5ca80ed186d2cb636d85a516522c7c2178b0302d606941f2853d0abe2cc43fa88371f2a2c645ab8b2c976b30f45b68bfb165e07d430d82f1134e1f043e188011f42155c36c8b8d18be13fc98d4b8d8e524a9471686b70e39299e0e48a22948b2efc0b58bd094732db45fd8bcd079239ac12c8b9e8a2b02dc4108a390a2a057461285a50aea053436d85411ebe20ac046849d23c2155c377860f176e0e045928617185628ee295848723d63da4335871c8a2b02342c7892f125a437494e819d17b6231c0b28177037e2edc7b086ef07de3fdc8328c250f52145251cc821016e07246068a3b029a057461291e10b4a1b6c2178a3894774374606849d0e0e3cb40af8c250b4a1b6c2178b0314734204377861b176e28be1c08b2482bf16140af81771447102439549a787ca4a3a189c3132469265e2298513254525b64e58827835a0f540e2481b90fa1222298d0a50c76209a267cf611121097e2c29035019b1b6423340b79042033405b825e895f038c25741098c2a433a05bd11d02120ddc38384cf016e14c429f8ff48a6341d451d8a46816f0ddc084911d099e1c1c05b91d30a6214fe84e83928a6315e452685a50db62e3205bc4cf0a6202dc0b58a2e8a63133c5288a83213a2c0c3778a228a2b20a483744cf834a0f1423392030db628ba257c0e51459119e0d283e5078a119c2ac8ffa88db1244072899688cf0f940d283c51e7e3fec5c587c082130ddc0848a550b0e41d423385ae82130ddc0848a5b0b4a15d421784af23a611b452c44af94b610bc22e85a5093a1c1c52f8615095e0c941ee871f0e424cd42f584cf216d04261bb8f9b0212295483a84678a1e297c52c8c27134d04261bb8f9b09e221c4439810d093a11740848a590a6203942278379148a0694909918b0e0628e2084c45d06ee1c1c2338a5f0c2a04241c944cfa00a18f2084c57f02123e6c3818a270e52038c34784df0c7a3562236d1411229119e24e90750a2a29547cd850114b610bc787933522f60f7429f8d1e84bf208406683771036119c267896b08da25c412f896d12c5097e4b884f507aa1c844af865b04bd25b61f28f3f176a1ef2236c70720ea259c2bc84f3089e299c4b68f8d0b4a10bc581853d0dd21fd439487e908d9299e83a8967089e) (q (ReplayFast.packedGroup 6 0x3cb60d68f5c8117022c7964f7581a20c4a1dac65307693d761e790fe9e5b0c6409f4eeb8b42070a75ec3f10d0a46da6fbc78109913626227910c888316847b084410989347e02f8fe289c313fc27040859e26413c069852321fe15fc09f85a1010a34468b884c498ab0fa40b69094984f148c7cd4bb58086029c14f8ebd04cd244648881ce840b08142084b8d85d6048a5b9c3eb16e52e2e21f855293271e1c2048dee9027204c95f92bb13252d5e069831921f248fc09f4b5581ca041c6984b1ba0a6105a581c0e50fc9299e18180e507ca104a05bc42f016e29120e6c77103992916279917694773ddc4af82ed12e110de21b82c4947322442c2815d058a06ac0d48441004a421c8c14a37a1a2155a517c0d5027d26462948f9a92db091c0fd48399fee28dc718482187d24b747c084108fdb036c0e147398cea036c26347118db6119a384d33b0f811abe357912309a915560cf853d87d60bb484a44e3a02620d226ec4dd09fa141453244dd92ce13e44b544ad8ab244f2102c2051ff5126638181770e6213742b7444d829a42aa1b1c55f23190d460718d2e865f375464182291b4508163e085591715053e1f5906c81d70bf420a40b7a4fa0cba026c04d20e202da037c3d30381013605b806f0db241e40a7804d01d608145fd81a5173e1c7c1e19202840b013405b806f0db241e40a780eb213a2f340b68431173d053e36d806f840a013407580b7093a01bc37783e902da10c41a8814f06c615e43868829106a12b47ca87c71e5210440cf83c310710d8e2338be2829f12740d6814f07a620e45cf414f835a12741b185791f061c3417b883516da1f1c0a7883886c712743f6435187d21262037c06f009a138c075406f86c602dc102804d01d61134102804d01d602dc10d82fd099e2f8c97985010af2495c037871106a22fea1b1c403016e1c0c10280eb009a0d8c226c44d05d60e0458c444d87022ca458c8579145d0d8e3988205009a03ac05b849d12da0fac1b1870913210d8e92b8b94865f15d42d2853c840b113402680eb016e08141b1832f02da10c49098b8086c70814226804d01d60d8c0b685550862133c5c04555809a03ac10282f7060603ac2338b4d165a3002256c46717f512660b686ef0aea16948ae84ad0e190d8e2338baa840b113402680eb016e081436c907906c605b421886db173d0d8e05b832f8db241e48f84205835a208422680b7009a03ac0868a3b065e28e4271816d08622c645cf80911fee05742d1820505ee0c0c5a08ba107a64882102c16d0862238c47084151f061ef42aa8f950f5211b40e8836306c22e7406f8205064e114c24c92a725520092271c10d14720cbc5bc873905d6138a51dc821089a02dc2c7804d01d604342ba832f14723e0c38682eb060620a458c8b7917423e54048816d0c76471c77581d09473157c37787389043086c226882114331c1c1c847ab8dde3e0a226d09d01d6013405b844d0db241e436d8bfb034a2e7c1e29202889b427407580b7089a119c4d3444d809a03ac17e844d099f1eac2ac92b2889b013407582fd099e427438180b70b1e05dc4108bfb1f9e43942268bf501ca13dc24884d10fe61f1c20a83df14321cc2267d09d009a03ac05b8821099d28be1f586338c66424a3d5c3e50f55133e23384cf134f0e0458f44cf88ce14e438182fd14321cc41ef8b81134e133a50cd05712d926464b683eb173d25b617e841513221f042ac855512d9269e2af909293230bf420a8f830f82157c2ad896d900210c423685570c2e24565d0868b173920e616292ad02ba46823f6c70918791eae95986338abe3e0a271c5591f05133e5fd85751f060e0417e8b1e88db0394248904a87530bac17e8b1881d7013405b8821093a03ac1ea86332596140c23685590aea30940ae8827016a2e3c07182ef02421d4c7ca912703a20ea45db446d809a208426780eb07aa18cc9658503016e163c27187ab176e1bbc236870c8f57163c271870308061cc43408a2f0c2e0c048084633925e24b408681c9244218cc39092e9171e041c19290e905c2350c3d3c6b70e511c3e13691368d633da4824463381c62e3a236c633105103ae4108bdb0d62309407580b7099e163c41084e3009a05dc381838108da2c943f6870f10020f7491085570c2e4b2a358c821016e133c2c784e317b615d43588897176d1ac605b8381016e16942ba8821099e163c271804d164a1c3c1ee92212596140c18091810c2e20c484087571f421ac42528b8f01c60482387c10d064a07d417992a5063a38b2271c6d90db640d461244cf809a208460685010af224bc49680b7093a138c1ea8709184a169421786db099e14f430a87f518561fa448a92e9183d138e410804d181a14042bc8bdb09c630942d2842f0db6133c29e86150fea30ac3d487e9143224545db8c1f0e063f5a271c82117b6303402680b70b0a40d436c84e3164a0e0407547098b0a0574956911b104d11b67e790e5089a11b460f46339f2a449c5c7454187a60712271c5010af201bc30d92570e2230941a8c831058a3dfc924425f8e0645a2026c04d06a226f40b6882113b20fa4377825f13e641bc8f084ad905220d43d487c706c20cfc2084351809a0d4484e89ca86a3013412f89f30db6208423389d884bf02dc12f804d1042276438383510722163c81a86df0db2) (ReplayFast.packedGroup 6 0x59c03c851f011e422409c82db01be2f6c82b8b8f034a074c12c876f0f320b5c3408685183e114c88740798afa01642cf8109064a303430a8079184a054436d8557105620cc7af87670a864cbc2168461207603e203cc109064a01e4278850d01f3307c5c782e31fad01e6496892f01a6110403c8139027e2e3c07c82db1fc6307a2cfc059106a1a0a18cc53f00b207242cf86830d72034c4968c2b06321494835923716ae225c09d84970ee522de1ef8fcc912f0c6444b46b9a49e24ca220c0d3088243e435c85a28d07016434148359efa16ac3f389b7009a16b490f856507be2f5c52b8c0709e2304c39481a502ce113c3408faf236d20862f682ae8fff42e441b92e90f0f06b4773444d9efa1132384c27b1b691a0e0268c168213042428f82d48b3f016483192191f1913966d1821d1b5d0c2680287ff1e821c72031c42f1501016602c830900c615e422e9071009a139430a859f0f0e437446492c702ba034c5b48c49178a0f2c36d88208b3f0134341890f12262fb451c837117f62d3436d8709103d1396026895512a6313c51c80d318be232436d846718011136069852321fe168468843638db60be451b410981a6383c6eb83dd0cfa168439184c9010b01242cf4059861201641ea90dd11924b1c0698085080620d40a292c8810b06b41ea904a80b3018c02c82db009a02141b188b7021228621b1c4150f7a3e543e0804d0af2059c59892b30c2a11342728b7f23ba07440a8911d243e03b45f940859eba415a02cc0630af2013402c88b7143206941f2861506c5016602c8dd5009a2cc417c82ed256e2cd45c08b7f07ba0212598cb311eba447490c8c4b16e71b6c80e4b31a56e300250cca87243229d245bca4f2432292244bc52524a23992045c52501a6022a184c897116e0c224c9c5f5089122de84e90dd119206b41ea904902aa030497f489780b20c2483181c90702264a41ac1ad258e123235cc4971c6113968368a7286131c1c1c980590632418c03187070392427438188370e560d941b78ddf061245f427284670b2701345f644e58db20d1c1a2871d1ad6368c339926686131ca418c906308ba094c35c86b3027e04f405184e5021615bc00b80190b26494438e412b8a9e44442a8405980b21e1c50c405980b204ac29f80630af211748388b31163e0c24341c1a507ca0d8a02cca19213a14fc09580630e0e1c0c41b87290d121a0c700817720c601646fc8525009a2caa02cc46508be320c6fa819b00b215ba341c45d0d050d8e1e28f3f1ff60d8c3e04791808e3e9a1b8c0d31c1e375c1ee867d0b42056c391859f099104ae383812b0f0e0e42095c0630c36117438388350c8a04ac3c890cf05ca0bc45a183c507ba379a095c0630c36117438388350c8a15e445b82ff1b9a04ac1ef8897217504ae031861b08ba1c1c41a86450a7e22dc17f8dcd07221c0c0bb90710af204ac026891306e22fb436d8a3917f522de031861b08ba1c1c32285791d5a2e0c17290bb1b9a225e0cf8e0f063d20d67008683a00a190c33585e50e3914fe383839680c7018c838853e84af320c6d1821f1b5d04ae0f881ed06f5018e031853f0e0e232406988350d06232486e815d01a6056c2c783d5035a3b9c060815510fa4a8c095852b132e4b1c8e7901516a24a0c44b92c907220efc11e8ee504ae4c5a44bc3671ed520d61ea81ad1dce43748e7905c8f0f23241ea92c7035a100c38185968ad70fa45b945318aea1b6c44b42d581a6383c33e917880c7018c1f2804d0e0e14fc7a481c905aa14c49098467178a23dc47c86db14722f32298c70725c60e040ae84670db6317c3c88b2e80c70134383853f1e9202340e4890f17da057c8448bfb05b615d436d806306e20e045d587870f550dc616d856b106a1f1c82b841485ab163c04685311bde05740ad8155032610241b887290ade404c2dd85cd0dce399416a40638a56018c1c08f771445018e298819302aa056c0468c830b1e0e4403187031b5e1ca42b7901303d622dc10f8da2a027115c2958c850b1e023443e88c71ec23ed405781389feb034c83586710a4a39942d084cb0be245cc87c4f4997c614fc4a0893f0d0628e423386db18791a0e0268c328a7f1a0c29f8f7d2432298e0268a628a7f1c1c29f86831efa3d247aec3df0fcd3d262be804d2026034c291844d05b604ec09f80df00ce3d223f3c5ab0aca1caa341c68320ee1a0c2be804d21ba2324963814d01a642ac5b48b9b0ec61f043f346839fea1a0c52781a51462415c0268a73078a40f47ae840f0f7a1f047ca8801095a074c06f80ed1eae29ea7aec2db05ca42240478a148d07415c7fa857d03920134836851f01a6113416d8683211204ec8358fb500f63d72226c167212a10540cf87c121f21d8c226468385b648e434150818dbe458a83bc04d1192034c539461785fe185c51b503d8db21b6c81e8a80a0db4adc5f6504f83e207bc1dc504b877a232406092c7105940de02392fca06b0f749574a2f8a3e28ba809d2b717bd40461f5902a9feb29a40268c3301a6232495b8be29ed71c0c201873106f63dac1e04469889e13cc2344ff380ba085a7f1c4f91faf113c07686ae8ee743c408546af8d0a1aba0e5c7f30ee6072a75ec4f9089e03b475e4faf81da2e227c6c04d18311cee2be86ef0e753dde2b485650c763eba7aec4930215))) (q (q (ReplayFast.packedGroup 6 0xc8412c8e84888303b42204e9f8ee23ca2404c42323351e2e3c588089d234c242a98551098216048ad4e438c023f1271bc4a108c210ca717c26d0cfd361e1a183471b4136064248de107360e861d08db49afb179c9874849873621226b9c34f1ba535be3608fee9adb35b47488d7d06960cf46c04d6d9ada35bc72183471c5d35be19f834d1c6d35b66b68d6f068235ca6bece911afa0d146c34e91869e0d241a18ee0984f004c00580928c933a7c748829504fe339212ec6970c91078e01781e300e503c60508fe501e21d443c640058416001412e43f59bda37bc20d8dd4862f404c8248317241a0fd48ed904a945f15ec83347ff8ffe0f5441b444d984e11324c8c05324751ce63f08f5f0e71206e8058f3e8ef702bc394463f843e08a473346139ad60d0c6ef45fd803e004406e43138be2456a178c3332062051c0ce40c38186184c6b340c38ef602342c7927305e205c40ba80c3061e04dc97783d702b617f42d342f1811a163c0ce815b24e61dec309808d061e28bc2c7831305e22084244845701a20f5c2d381370bfb02b46eb42f18ef602342c7819d061e0344976928702aa04dc17880ad10f90c4e18985e90bc64bb2189c08d0b1e0674309830f145e47ac1898455091203441eb85fc862702341878a2f0b1e067430991eb0ef603441eb8155062604dc6eb863f015a206a3bdc30f03d607bc06883d70565184e7ba808d061e057c1c3899103d607b42e185bb117218fc40241e38ef6078a178c7811f8e17a424442e58c260b941788b40a103007c00e801303b941de7e482b91f4d41b63d983a2a0d71b4c19a4739885e3cfc88084a88a17124c28587389faf440c0d383db245e48c47eb45d18ba217dc23286a10c39417e2ea87c908661f343bf50579b2e09bc6da50519f0a011c7e48fc7057216d4675c0ad04d511f623e8cea8ab302bc8d5446b8ab2157423545fd8b8617040e181c7035640540ba85fca0970f6c0d69304a08709641e483291d1540f610382d8a0571a2c8b25021807a0802163c051058e082a0edc1a703b511f6810847d05060a14689447da042340c147847ca0430a4414982871a0133ae8108ceb19ce0a5423e4ceb851633aa810ce2b19da0a247204d999b42357429d8d98a0270f54390475d834e383a0a9c75d02a510fe3f48f95087d403628291b89feb102c03c4feb87ce40aa7f1c1a707ee48cc1e7920d1faf478c7d9816102f91cc638187309f6b0db47da44a5805217442528fd588c610ca7dac23304213ebe02d805f0ade0664878858307253e365a18b3b20e216ac88e8f7d20a215942d68b3f16721ca427885170c2a10bc3408b3d148a113c8654f798d0202da7bbc16903ee10427b5c403102a0f541de41cf834a0f940e74f5d8cfa0f74391472f88122c2a286c0e51f2a1fa45ae83df0e5e1a042864f49802e00740804f45a4ea0e4a7a0c4f525811bfe37f91629e7f15cc9344ee78b1e4a7232cc659265934de39a8d369d5b15f489f41dda1d6077237ed1cf035a0f5477386fd0e023cec390459f835a05742cf4e8182ba2c220e5c0e50396134a33ac675099119b633686ce9baf0ae47e482b299d70a346754d11804600440b14cb7a3fa499c3914c4b81a6209a5c5d1fb17163eea612c42b084e13225e6c3cf20352ee61ea901a976f1bdc38c8639071d28de0768a36974f160c2a84b838032007c214810109d12d763f48f9501ca07440e7855d21e90de60b381d086e306b41ea8ee7239e0de41b84b57a1ce3ec259ac1ad0b460f5477391cf08061c0c12f83bd25b23f548409195065620b2598c0e317712a462c791f49503043c65b4a3787d6074250cc0d10a8126de1f88ba6912f0fa420a48358cfa0aea417c27d1d1120760b392b28ee70bdc090459f8b3e209a35cc3dd24551aa630286908d07185435446238b72172c373451d8ce2147426146118db64b722a5c54b0e4515060d685408ad70f942b5459f896e0b122c5c81d12d5150e31d8482897312fc25c84e68a7f15a4032450d9522157426a442d834a10b2220c1cf05ae1e643b7443f81ca2d7221bc4930a16410a216c0e323450dc6824922106ae1b4c24643578e421c7c33586e682131844262409ba3d2209a045cc0b02ce2d1a03cc07901160164084808300ee065c2c5892d125e4232045c0790212162c02c843f184a022c21b8bb6811710b402c80790212162c21f8c250db6026c0458c2b0c2a11743838645164a403441587a301a623241b88bdb064a0f240fa82f506ae053487c81ab171e20b418f82591d0110fe084805900f2162c496892f147110b61c08078811701e4084808b0e0e0e440848525238219c404d845d00f2072421681390996131c2498497092a042c00b805f087e3de4732443f82ee161421f856f0dfe3d12216c0d30211026e03c81090b160164216809b176e309421bc53117b60b5606988c8813701e421b8109013602341c0851f21120b5418f443780f204242c580591819026e08480790e0e026c0458390813710b403c8109039205dc21b808d0b1e067429291c10ce241ac7da80d30926125426581390872042c00b882f0136188c97b443782123fd4216c079021210dc03c810900b2247c48e8a38863305d482f410980f201640269071182d03e67f5902080f314fc18c859f2432016452e80590b3e042419280d31192) (ReplayFast.packedGroup 6 0x196c5bd8b75008647ec6df85d91fa6118c7e58dba9b93354c6c8824704da00f47d34da1849a0c726ccc055032a024a46bc2210bee014446b4d63826a0c826a9c27b1b8134de1368fc30be618d469b824116f534de1208b7497832f0466a8cd104fe337a695cd911b3e09fc6cb4cdb8a7637d2384ccdb05221c2266dcdbd04ee37a2653c6c11fd9326e1268197072d31b60de8d60979f00f47094bc7807e464a2b4c5690e312f065e08dbd04fa37a25e0c295050236d25dcc26d17722f045e38bd117aa17bc5e78f25009600f463682731ac236dc63b81190e3636fc29d92d5006531b65e08ce297ab2f54668826f19992f5614282731b212f465e8828904e636d25e8ccd504e233425e7c26d26022ee25e3cbc1177236c466982791b2609f46e2826d0bde3c940df81ab034e358c38d8fbb25aa374c004804b007a372429d8033130e04046964bc1977209b45e08bc713ea06f40dd8bcf0f7219fc052871b01ba34dc2d18e91007201146ea826f1b3231cc0198115023e34ac26d8d9a93eb27d41389056979f09b40de8bcf0bd616dc1ea80a501ba003419c8bd104de2eb25e8cda1068e36525e7cd6304de35725e3cbc1177236c46c882831b6a06f46b0871b069e36fa5e0d1e9177309b45bd8b7517822f1c6de826f1772367a5e3c26d050e09d45dc8d90978309b45bd8b751b62373c13d8d931773010c89b4bad9b860d1c6e94b7b96f60a341408db096f736f41398dce96eb334c66f827519a11f760b3857d0c2a141403687dd145d11ae2358a2e83ef05a40fb4b578c8e439a5a2d05308192d0e1e392cc96830f940d287c4967f4ab42224b3da26a025401c81be95772aec79f4b3b87b248820e8c505235a038c3a987551f2a1f6c23581d09673113c27d84d48c5b1bdc3164b31a55212043f9c5c506691e763ce87f2964f3db400c801f02092c7603d808716ad12d658486e3117e1c7402484b523252aee3fa87e914892a7e829818694831174217850119b645ec6f849bf937e3e5c59849bf87d64b4247ec1ad0f72404a47dc42f1d850fe61fc8bd08f8b05448f643f987f219568388f6f0725126e32a849a8eb31d8c8d8464587be103a30dc7590f890fe65e883f9137e3dbc7be8bd517820f6c90c911d178e4cd45e78d67085e2c74322861b1be50fe65e88a9f148223ec55d81e107be0fe45d68e6d0eda1d8c0b3915f145e2f0247dc3ff11f623f47eb4a9fa0e22f42547c0d3034e459c0df4a399472057c956464d8b1a122a264ceeb099117562ea8fd48bf306cc20283bc800b17e432682cd00092a366aa8c6d08c6354a50bcea108c6326a4fbc4631c9127d66d88dc504ee364a4f9c405161527ae173903c85b30ba434282d893cb05d485149d782da4aca4e4c24d033926ee0a691e08d5f039c35749af93ba30bc1778b90933f0bb418189b4931f2e9417589fc90cb056c06581be90270bdc43242f598322b540268c2e85e7204c19282f3164e0bec4c742f385e60bd44ed406f835a01ba4cac97f009a274a4c3ccd3021e31e22b5c56b130e2abc1f18a9e930f0f841f38aa090bf069c44f889d1ec1217605581a70205216642c8d9290b70a0470b48599b6209e466943ef96f62a8c1f78b748d5315bc7b286a88faf05dc0b98408863305c418c4741968241c450b87411e262ce42bd8859168648642d585ad132a1624278850900da2d1459e8615089e42d43eb8f950fd243dc5479027064a0c841818dd490b347243a0c7411ede2d123a0c74120ea2ce488e8b3f167616ac8e985ad0aca2cf439493390d021c7436c80b68e832cec8388a1716863dbc5a28f8d132a140c88e915f167e2ce430a806d0e82403a3d3d09d24da1ca23d2c7a5240a46a473d47a59c4e390413a8e1a894f09147db4497889e13ec07291b6892b065c24a42a7854e487224ac03b049a04b4989417d808205f2220d0e90f4d00ce4f98441130e00cc4f2804d1ede27da0b7c16f221111060198353834e16ac2b285670ef63db20b7c6f7267245aa0a9d023209105060d688c91fb2404a019c85f10b600cc4fb916f0d72267c4d781411392096424a926d092e054c4eb4141806627dc1ea81ad213a404c8248fd90dba205425381c48067125c4eb89af092a00cc4dd86b90282425c0b781ad1ed505be4c389af13ae267c16f8681139249b412c81a502de1a2c22089ea82df26bc4eb899f02a70b7c1908e888283216c1f183eb1392261c1ea8a8c81d347e4878810480671ae424b8495006627d493681ad102900ce4cf849713ae12541e589af05be0f9c340885910ba39945dc868b0db227244f5825906520e8c3da87b70f4a1eb43cc835506a6419416b8141006605a40b780e902a527d64cf89d7079626bc16f83211d823a241ea82591391125e4d7849507b641f48d7904d07fa1c844c389c9137619f44cf926d04b2125c4fb86fd879239aa24bc9bb13921b7419a9042892b217c42d849507b6329c3338720892b125437e87290e5a1c0c86d8408892b26bc42f885b092a125c65389f50dfa406c73289c904d61ca41ee87030da2267c4dd83351d0b09641948e92994f0f6c653912c93eb1bf44fa89c88dfb1bf439449f5892627ac4d789f50d0a125c24a85a1073209ac74283dd0cfa22cc06d8ee105760ae412093209dc319dc1ee8f5d01b617cc15d4e8593ea275c4d782ed133e)) (q (ReplayFast.packedGroup 6 0x1096485894b123e2a5c4398879084e248c45f916512561a04212494b92962a72593c42708563cf254ed25322c919266f68dc1073e377a0f9c1f30c912a6e0b98b26952f3dbc485838b125d2a560368c6e92173dbc4858883152e2a540d283e51e8623e40b683c51ff52a5e4858a931ede220a54ac8ab121641c44354a9382e64a3250fc17f164d252e29590b0924f109c45f89509217467c7b788f5a56e22aa453c407161521e64858879233e229a43cc94b10f223d495b8926929b14848e0490ba39e242a4a5d071129523d68d7890b11ea287c4a6921320fa229a47ac3fd11e9092e1259020944304147b64a1f9ede252a384c7091a55286e37d89a382fe48522e9c5d308c62e2a4cec24725f918462ba86108223044463340e981d206fa234c44f085e124423490bd09a1266e3d487d29327109c45f4977a40e3f1a3e4c3db23c5106610383ed1cde396c73a839f083239c23a4c1690e911d6621887408e9301b42bd8759031d08c611890711ede44747a24231a12e0ff419289930e821d248319219243e1f2402c8a95153608c454b4749921a425c38187a707fa42744c987410e92474c08389768e9341c4192874106421d2450f89a310622a6a3a4d0710e820bb44cd899d0b0e16bc848850f0e92350a4ceca93143620745a5499b8e0e117430a83091da1264e84b83fd213a41c41928f6f1442264c54e483182ce10c2235c06d0c2a1414830883110663dfc3b3846a93274adc5a745d580da17524bbc5ad1b8234c416982c31c0e1af46ea481b82fe3db23e9c1691e6908c622784f305da1a1411891231f1d1f268af87c91ede2d9a3e4d15f0f922d948e487d316bd20460fb84148fa314242d647c9a2be1f2419287d113360c0c3498809864237523e8d15f0fa212748af8f6f16ce1f4e02683531525076e06f83df03b51f268af8f6f16ce1f244cd9027152601343e8d21916bd1f263e4902715251f267b78b67009a2d7c0e4810d0b5a14245aa8b608f7715ec82a478581ca13ec227816722b228ba336c16701c619b40e94783a4aa47ea32ec573085e13cc227865c8cdb3e5c8064371a68e13d42ae918a82a7054c1b8462f8c5e19b226ac0190046060c90a412380da113c07384fb024642cc26a4751968a28ba3a4c99d12ee039c54b47479c424592380cd8f045636aa378c2291b1d1bae103861f9caa397c1cf8e5c8c3700ec0b145f58c3610322eac1511035174622a90dd032e3da424445b18426388438087288ac30f6c90681c103524c2a269d2651f861c9225bc3e12049127e2bb8b40884b054455d42d1a18a2d8a167d11d1acd03be1d5833480a30b2c0288f9901de1d443c140758c9e1adc33f402b80ea00ac140827504fe354c32d826d059e34ac6f18dc504823e92167cda3059e33647ac8fa4859f18d40fd85f51eb5096e2b783750c1508d62fb861d0f0a3e620f3c045096e44da03ac02b050209d46a9826d0f9201d46d181e719a637cc6e641e78482129c0fd8cdc80eb1f24015828104ea354c136807508c6117c0f3823503f63e9c01e8c66846b09041238c7883cf364c6668c73083e079c6d042158b0a15320f3c131026a31f203ac7c900560a0413a8d53046a01d46c981fb19a501d611a87c9005616c4140826d00ea07ec7d382a703fa002463385b3042a333c11387ba80eb096c140864b04ea079c13681fb059e335c20d831d063e0b4466785f705960b34664812d18ce00bc113807485a30b3c66b82d119920b4c67086070d7a3a3410a42d186da380a167c2c905a20b3c6678ce111aa3322196c36d1c4108d63e4802b0502354c11a802f006a1584212827504860cb2212c27509a631e211ac02b04ea354c21285f7093e09046a984250bee08d46c74425805609d46a98425093e09042d8cd531b45158666681bd1ab9127e6c982331b4d109610d849f0f7600ac13a8d530849134e1238d92893f086c01582810c9609d40f38d5304b60b2c16682c900ea10961968dd50486368a196cc73048231e203ac5db0846013c196880d101e20447e085b10f9a1d1c6748e370baa10d403a807302d21bc432f849f0aee04843a987570fd2134c2128560865b013c2ed84230c3e18742e8865f0baa20243e587d30dd63f04399874919d201d40398169065a04841b087ad0ea91f26015827504fe354c32d8d2b1b8a09043e847bb8bee118c01785db20be1f2432f87ba8fa3196c6a98da51a5512961368fa68057354c32d826d1b2200ac5e08db500860a2c7d48db08057264c6db84a51aa6364432d826d1a6e1f44123824118ee2dec0158c6d16e91f466df85db08ba3e9c0fe800d008e00f42db85e91ac231dc6dd8b8b0f963f043e84da584da49dc5e04b8b806a3f4a4c9cd531b2217661368f66894b354c6c885d9048217646a98d9104da12942538dba894b354c6c8826d0f22372463b8d531b2209b47d28db71ac249dc66884a50f963f047d3800d1f8607f46df85b70fa30d1c6d9833706b20d9c6d2820d809e17dc113820c8bb3354c6c8865b04da2dec5ba80431f4e196c5bd8b751b620a2c6da81bd04da354c6c8865b16f62dd40218dc918ee35840158db71f722e2c4c9402b84da354c6c8865b16f62dd40218db123f636fc2ec802b0fa220446f84df38bd218d26f8c21b046609246d28dbb0bee118c351861c805700ac1368d531b22) (ReplayFast.packedGroup 6 0x3afa46fc8df050a0a341398e2291bf237c676826f19f9237e13a828719c923767cb91ac91b7006400f8100918315cc84248bba61a30ca458c90d081117d62fa8b8c915f1794373485997aa2162436c1b30775211e8ca91648d17467c02c884710da14642158429003e0064080868b09dd21b642b884780b2238c42387d111b9211e47188e500b2109c00880191ede16ac83888e9252a15fc18485ad10da236c46f85170c2a10bc423809500da32e2452c463197d0b4e35e922481e30b4c07843ef8ad60fba14ec29d1dd122862be8dea8cbb169432e410b8af6042a3d3c7030f4d227e2ed8e3681df0d940774893824e4d0234cc42b0d31221e01e899c90f30aa485643b585460ed242ec2b111fd02ce0598fbc90af38a402c4853a1b20162170c2eb05c20c92426cfc50b7a3f7a24cc40309311d6e17d875a89c315d4270484589ea4b12385c4f50e15200e07388028ffb1694885469997060162330c5010a0a19821d9c04508961304920919282930ecc0a48faa8a87465c76c45279b1a35d2160c2c10a4e1a6434e8dfa8a4f373c34a8dcc8a3b381c6fc86971c090ce62db90ee83133cdc2b6903e821713ec0c44059a39e0162081c5650e51016602c89130216418c08590750672072402c8879003e00640819071120e21340728011003221bc04a8a948217042c02c851d00b2457c489451d922e1c1c4838d4f24350ce68cf833888a31bbc0b487fc8673016419c410b82163dbc02c91cf12250dbe0158dce8673473c44d418387ce1052085c059239e246a02cc18306de0164085907d1161042e0e4818306de0ce44ad88790b8e007c2e080190d2223a4085868501da356a1b7c36f0673016459d83db0732171c2e58023003e09a419c864886df214c228836f00b2220c26ad04d07fa1b6499288f888a3109c162818300b20fee2e585b90dce41321b7c3fb06de01641cc85c70b96008c00f83db07fa2cb42a1833b04d6224c821888e87f701641ed801f07f6171c1cc826b0046172c19d864886df01641fe8879233e22bc1cc80110b8e172c011801f0b82006419d889506521a4444986851de9073e3738d6c80b3147442e805909aa073c228810d0a4e07244228a9106dd2116789804d12920c0c838881d10ed149e02c915f08a204340e78a1f115511460e7851d10ba01640c1852708a2425c4554451a4f6287c42241cf8a3a217402c84d5030621e422881cf0a4f013442b88630a4e251a42bd27b1e26215a0e7c1cf24260fe20e7c0e5039e3e543de81a507ca013427e83032532244444b80b5113d11462a1851d10ba016426a81830dde0f84452810d08a222bc0d38a9b110e15f40b4899b203111460c184d500b2217428e88a507c2217c3e088010ec6467c21384291156161c838886b217e228422848a5a33e22ac93d884490bf0c0c20a45438022008c00f80190a85149e0698b268a3b147442e805910be149c452924f128e425c02688aa914b016442f85270a3a425c1b7c05906de16044a884d5110621742be8b4111550dbe26a886310f2007c00c870313464854455810307ca03941b78d2e90bf147454880588a3b217402c84d50a3a41d47998c8511f222ec43182fd1536275c455451d8a4e109c215851d123e251a293cf7d0a4d150e8cf88948a4f109c00884290032161c2a1852710bd2286033913a913f109c21588f32452230242ec18312b2457c02c482b87ca1e8e0d280e5082514d695b919f11610d5641587a306a9141e455804d128d04168cf886a80b3227c450889f030604146a784d51926467c455873500b2141c43c801910c6217429a80e51aa922860c189588e7705a439d489f820a214e44f85aa820b135443c80110856007c00c810510a6418c83880951246253459680dd0462168c0cf88a51142250c422806d0172319a4a1c4f30af610ac2d1819f089e109c1f2849723da053427587c500652296420886b10ee13ec17b83e501ca02e448848a190ae1e144524853820a2284831885291430434450810492730f940d280e501720bdc48848a18306250c49188a1009a253449c4923803e00642d585671441041608289408ceb3a7476082751e1104164918947249e0412268c3e3168504164a3818312b221e422784d510c613ec54b86750f7a1f043d887e90fb6134459c90390b3a166c45d868110c60e642e3801f0b82006413588e3020a0f8c1758a9d168622ac4679153061a086469d82cd161d19d643188e307c619d254ec1a5153a26fa33ad2910cea233a491c18312452a5e07388e29247256448fc04d1217467c455485f8126121226ac18309aa217c428489f8aca328a42fc937233e01e444f463d834a3af226ac4d5125e10ac2d18933021a060c49b8879002217042dc8019123e217c42e890b01ca248c6ac8f130c79247e21585a30c2a247c78989231217004400c804d10bd19d6213842b01b619d22a1c4270852150a26ac4d5125d150e2c385270a85125e0d2849689ab21e4008842b003241d44a685a3123e248c0cf844f09f641c442f8873092f059c95e41838dee060c54b8f6f121621e4585916507be1a04497888307fa40a447c88ab09aa05a40d2858d092e250254ec0b51cc5252e6f0884990923762495c1a5233110962e080190431060e2128a97004600641fe904d233e060c935442592162144212924f1539))))) (q (q (q (ReplayFast.packedGroup 6 0x15b48a5413d827a409c7b783fd235e2b9c6268bc324262faa09ecc15027a0d4c57341b3836610148a585590e5904f609e8c4884030f140d29202827b3dbc626907114e2102c03c803310622e62095c0b3076d03567f183cf07ee413a061c0430401020e11a820f06360f6c991813d0d7e020c09f83870716030c33586430ce6499406a812b1bb908d61079323027a0e2c1c380c30cd6190c2df837f062e0cd2095c66b046a2d12041c13d041e0f6c1c5838701864c8c33586430b7e03540418197033604ac1ab413d841e0e1c9918673058604f418d837f047e2a72161c13d264619cc10783db070e0c6c9328cee827b4c8c339820f07b60e1c18d926506fe3b9409e40f981f244b211ac313058904f64fa82c281ab083c1c5838701860c6c292917d0ce22c9c32185e51cc9030e107831b246a030c06a852b0c5e18d4365867106fe45f431d813d11be2a72061c20f0716083c18d9235011a14ac2c7837f190a030c18b83db01960bc411a815f0b76173418290a102ba1b9c6ee4305841e0c6c1bf80c3062e0f6c2959235019608d42c7808d05e24a8c0ae8d6482bf032c046858f118e057c967420f9676083a163cda31bbe41ac81882659c120d3c6b5423f9c0635dc09b420f87b609941078043046b4c048fd8724841f083c11a831b1b25083e1078b41046a3642107c23f04ca0ff410782c3046a09c46cb4235847e2d041fe8265041e0b0c11a826f050636d211ac23f06362d041fe8265041e0b0c67f87a50cd645f41828235058e0c1c296852b22b60cb42318b28865b3ae413b8e7e860f0c6c5a083fd047e099410782c3046a0b1c0168cff060a175c3d2866b22fa1a4c08686cd065a0c1c71088e4865b1174232846322b63b0a183c04f0bee489a11ac3fd16820c6c67f83050f4a19ac8be86930266049c21086cd065a23946d885d704ee34f4312823508ba117c8ad8eb8860b0c6c110822d11ca35dc163cca104ee325a161c31b09660b1c1828ed1044208b473382c319490c1618d822b0452087466182c31ced0b1e18d8e511c5a08bc1128c8d1c2a0b0e099805721361b32107c265063608fc8be8b4107fa102c349810d0436359c5878317066a15840ac820f1bba3da41618e251c8a38b471c8307073e0f32161c2c7067a3b0478382c31e010b1e75a8ef11dda0b0e2eb87a0841f0ff46b38b0f062e0cd4840911d063645f45a086930f4a33fc335820f04aa0b0c099808f024e456c471923d0aa6175c312890f15360b1c13782591d7234f422f88d6858f3a2c74a832908be23c2107c1ed084a432410781dc85870c6c67f821b08161a4c08682551562049c471923d0aa6389c69982c705860c122a9c3c9121d0b0e6998e270586386a132c1c716820c6c1329201047e45f41fe81c31f6606a438f8f690aa622fc1c4871721e2058c25991ff0076182c402455396820c6c1329201046208fc8be855316d201345b8455387fa070c7a28b0f072a06a439086630cd606ac7d98b4106360994900823f111a223c91e860904a9099639085530be63eec01e801109a607ac11f831b0cc604fc6b382330d6a2c3c13285cf0ac615943064609884a173c30486070e51154e7b3872524ce154a417cbd11d8220bc682455389a6154c6b348e38856238a11fc31b169608fc7348df3027d189674b826f1d7508fe18d8b4113ea189209ec601047e3fcc09e49f593ea4bea312cb4b0e421acc33183fd0636189425984e5047e0cba312c23109ce46ec6b38625161e23342e744e7885210ac27380588f4b1e945a78b5504e20a2c7114b559c5609fc70b4b4f8f4a481414892b096971afc3904b458b7e18843734b4187b62d0439046cb86362f3429286711ea21b2c82c90689687029c13445698ac615a25a0cb3b0cc63b94058c2670162070a1e8c3d10e4123062d288c09673202c3904b278d9617ec3674b0f8dbe1c7a168c2d116d52ac67058e0d04e23842472c8e5153739641378e5e91cb0a0c13b8e5491c710a454d805884eb238c13a8ab104e62392558c2751d360a2467e427585160a3413a8cf6953b12cc6ea8daf09ca08947db8e0089cb13946ea42dd83ea0b7254dc51909d1237e01589b711be373a4dbc02b1b79237e1378d9e850b0a1454d8d9290b7237c42d478384c607e405881d684cb3d9c3c1420384ca098c2da82028f071e0c2a6485b936e2a74149885a953b339c13d8cf295373b541498d04952f17cc31a4a959ea23fa41314a91866a0ccc2e2801b04d11ff624887fc850b0b6c7298287050a348a081c1030b55288688e907102c5287e40c86ac929716841548df68743252c6c083a1073a36ca4ebc1a721d926de46f8e2b1d0609e468149a385d626761f392b88ad7099c8d28265036a168a1f7cb7b16e90fb62b583ef133a0fb41f98abc933b26dc558499b815e077a0c7cb1b031d21b6202886c92b7175c1168f20929b16cc72b46d78dba1b5a355cfa10d5525262c1856e8bd317a412286408f1717dc3c543a19df60e8477147a1806e1e824a1c38511ed248e843819c85470a8c405491f88f6447a48bc151006524461248200858f17dc1634821807e208230ec5d7044217dc30e490788ba026247fc1970c3523ce1b68d7691d3193c348414b837a00940dd814a91cb09c468948e391c62394679827f1a01239614a82811cf5238e6818e8304fa) (q (ReplayFast.packedGroup 6 0x69c2c485ad01d2063c3498f13041e2e1c17783dd09620dbc19240e99ede07e4074818f07860edc3e8855f15ea1d44556455f82ce01b42bd90cd1f110ede036857b076d07e6074818f06063c4c1e18f890f8220043b183d5223a07e40e68be717c215f483d41f995c62f4456e40e9831e16ac2b381a703b20f7c0eb80df0afe16b428484f106060f0c20687c30eae048405a80e8831f3c4c0fc91c9031e303c56a87d10f0a30820c7d1c903f2063c88485091e260f0c5178c770abe1e1495b8bf68abf3c4c1e18a2f0abe31de5708c6fa56e2f92517cb0b213a0f7c1fc816908221f043b18a2f15c22c9e4188b968abf0f7411882f707aa0f0c56385f507f22434555832124da09646d8418fa23a07e48e48f1307860f5459383dd04620bdc20b87c110021d8c636806d145e063c2af906f15f131b66368ae098172b2c6088c091816059c36d914502a216648558f47233131b661f849f17c907e62d685ab0ace069c0eb83d507ba08c40fc802b1c0a12c625885a298d70bec652475185de1a1409145f582d20f843a843b78a0a3e242358615076e1f02073c0e70be9313631e8b8892572f74611892b1f2e313259ecf1316792e660b4857d031a3fc496e44cf8db6133a59ec1a71732006459e4b99834e2cf45cc8009002e014c0ef4c4d89fa4002366c6cd15d9312631e89a8986b31e46e6822d1b2526564ca89dc982b44cc8e84a2794b20c5c5134c05a0223fe451b474395de2b7427c86150e862a9a366caf50d9a43ca5eacbd515152c9e5938b0097d715f49754bd5941e013453a4bd18db605447564a67834a299a271d0830abe138a5e7c151210507360b381cc86df0e4c0bf83210f060dba586cb0d14052f0688985a8831f15f40b3818e8f132774608850118350dd63c48bc086e70dcc1ba4537897e14da4c8c12713212f366208c4f09e631625e1c1a90b45156637b8558828f051c1994bc19e0632b42318efc89d310a421584e88ad7194c2b54b99802646fa5c6c00d06652e2e24090e682c7003c0108162970743a43944ab1819240548b646318cf218c229fc56d0a7d24ce74b8e1d1a1d20ee22e853680ab015441d420b8002082a45dc1fd1f4e16d48ec4813a4964abc7a6480f8a0a22ea406c31f01a20c8a3cfc39920d51e263c48eff08ca32aa3c4c45f08c232ba13dcf051d2e09ec71e4777816604ac55843439dba38f41a18d8483bf445c7b640bfa22e077a05ec57516b1000e05e8003017d195e37d838e8c3b204c4994073805201ca2ebc11d18f911fe0d48162800b1e24002425b80ae00e4099825a888f11742234433821a040212ec657053246ca01bc25d006e1e7c219402d805a341c37a42bf84560afc2eb85f70c3a20344078fc10eee082c0008f2086eb0dd42b7425b9b32025c239847f04b52dee2f782ab179d2dd6136930096cf19641594b65832e071a5b0c5ed22b52d7e10d8e4294c7298c5024b558aee41ea5a7c0392625230e4618c3709fe311a5a5c4ff13cd298e5318a6c968b281c2808a0495472a8c6fe80e301da2752551c97f159e039c5514b4194a60134524406394e6018c5344b29809a279a593d2b7180907360d281cc8d9b2bb43668afa96372b3c94a8aca961b295c0268a6095cf26044c68615131517fe0a885770bfd1966329865915633fa413548c79806231c5d14a9d940e282c2178a04953719642d14a7194e628340268a888fb7391c56647bb80da15ec3ed87630f7529060158de8852737a41498d96935f09b419049a384463852440c46b0abe22023ddd12b0f751b2e4bc82ed131513b620886cb0f82157c276491581c6039448a499f87c20f9c5c0498fa6564aac2b745638ac620a2386d0d125b90c5e27e8615062d138e271870c930f0f7c7e6929e91cb23943b7495b8afe38ec02c46cb88223e0479844e78d9626ba22dc4e708b50b4e09782d28fff020c3ff46f5805a256a36bc6f50dad227e017889e91af01747da4687a2ca1a1c344902b00b23ffa2e8c58f0ba11ce62d287388f8b14e452044978aee1f121bbc18506ed11462be8450814313dc24b40518142014208ac5d711ad04466358987022a0442491c9ff062e2822478c70708160e4a472c7ef1009238e8618856900b1244402485782e606c4491444188821b0c42b48df94263f9a0e6c3e50399231e12c8b70911f451c522488d82ce3fea402c4f322411e865cd8bc5040e2caa274c4e900b111a62b984f308d10a4e1498cd48e77132c26384392271158e3d487b10ac50dc639583df06e10e9e2cd83a68d9b10bc57146cb933e263a161c4f905851abe58d8dea87ef0c341fb46438bda121a318c7290cd241fa317cda71b9a089c63c4625870a01642c886f70c6e1c5431686090665182e15a80c30571182600a81712321154e2df85528bcb4654083456386ba0afc1d1456187d23a7a2acc58d0e31154e2e286908a4b0fac5d044258f7e10321b8c0ed06e110866f590531fd50fde33786310d9d0f66175857d07ce05a4377841513463e0c3e08763068e37aa1e6c615089e1cea18bc44f062d0ede2ad9156873f163c046899686af38141568ce2865b13dc2808c348637170c2e48690862f0bbc357430796a60964836876a860b0f6491542c381da362211fccef019f3b944fa40c5818a033a11ac4bd0579035658680d4827b04f4624420f9e6e) (ReplayFast.packedGroup 6 0x137618084dc865b164434386f720560cb438c41af835e215a26ec2ef1625133e34a8eca835f05cc0d790c303ae0cd407d85bf0daa182225bd051026d12760c48c150bf1096e11d825a857f09bc15f415f81a6057a234c83d123d0c5e279831688a3230c5e6444d821a203a0a9d1cf02a510fe0938b4e884b022c22643b78116232a1b7c4c116c10d8e045871e826704cc09384e9019603040ef432d8c4218920fccc250e75057e86b815e82df12743e2416b8556252a092c3c5096d048e3d9842481f31c6c335866301f1039e2b687d70e5502f63d384090abd02e61b08347249901c62be8070816f09b442c9329050902862039102813303b416b402b80563812045c3db223a02dc1ee823107aa02640458f6f06a641c40508a571406298452f8a5b0db602e44b28f7d243e040c52a8f7914b102e632f90710172140c45e8a55252a039c52c40a186a6028405e812302ce04941bb89dd18523044617921f02a213fc32f87fd184504967be8033168e2772091c97f15aa2b5c5688f7d243e1b6c5658acf0c2a197205ec3531832274c5668bd71efa487c0b38c07189a304a050c353021a028405c80bd22be0ddc6148c110f1230bc0a8842f05f60492073c2fb0172039424881210eb61d4c2cc843e817b02e456a8ad715a2140c32f857d02a21b6c3f188bd09222c6a050cacd183604f45eb857d02a2069490991ed116e2eca045c0b707ba08c41ea809906a641c483191d320ea3dbc0458a5712ca298452a8a5914b602e42ba8501085e07e2045c995017a02e4073808b18460284608408b82ce022c5a387851839039e05e8acf15962b5c56887db09ee15ec0fc40bd959a301c3c28c12816f44741ee823107aa026407380bd016e3dbc1a99071024605ac0b78f7d243e16b408184f10d022f5432f804d150a29b418b8a7e82df01344b9416b92ba3df40b5412394ee281c7fa8968816f0d4c838906323a641d40198967108225a441f896b02de25cc36d80b702171a0486040bd81ce02f47b783dd04620bdc1ea809906a641c48af8123017205ac08581a5065a140c02689bf14690cb6535850109b905ae5088a0b140a05ac5074123827a29dc50384cf1491042e0268a52817b039c1ee823107aa02641a990710786474c83a8f6f05ee042c05c80bd024614041968a7912722932196c501017215cc217832d07ca069423489bf14590cb65298a4b03f31b6c5ac4123948e0f940fc40bd942228245058b45153a1b6c05e410b940e29bc4158a4881cf039c8af8f6f078602641ea83dd0462048c1b1835302160cb490f81030d020dbc1db82f9009a07345ff43b798da2ff42c48c5686df059c5a3849f06122f9a196c32d0065042e09183c301320f541a9810b00662bec57c8ac3243e1d0a085c09906a60f74118812307860f541b181510aee042c90f85ad0fce040c27883df0d0249bc015836f0f7e1d843f5840d03160be42ae8f8f15e50dbe2d287e11ebe2fac366436386a604f41b182f91ede138a091c3d501320d4c83191d300660dbc7b78123065b0c242904123931a26144c086db17d6113c05b87f508a21a04486897a82174b0c4c640e787ba08c41ea80990786457c7b782f706a6039c271810b02ce07341968be117fa1f745ff410b8eaa048c57d83b715b9039e17b91d30216039c0b381cd065a2f843c28bf2865b17545a38be681cf474c0858123065a2b7456180e70bea2ada091c5d515c62d1c5f581690ff62acc3e386451f99042e09e8123039a05445ef810b17d1048e5728abf15b217d455a890d154a1a0409147718aee40b2271c13d0aee138c0b38bce89c715dc57686db02a2138a3aacae10baa2be2073c06d23a62bbc84e8ac30eaa2a9c1f180e68eab17541758aa68ea3096437e473f8ee2449a18bc42f0b4a0c5a2c4c88f200515e627f88fa8abf49b439645159e5e145436745219302127c4e244dd937e28ca234c0e516ba1d4c05c8772861315ec18440a180da113c07280a108d22f62258c22119290dbe4e3849f13050d8e575849f17dd0c5e22787de861316940a8842f1ee241ea107cd6b19b63822092c7bb0eaa01b4092418f9682280204cd071013103a6227857902da1bbc3ea9130813348641ed8f6f013203a41ea87d1138627548e489db1e2627444b2818f12fe059c62440e99ede02641e180e912e60f541ee823112c6083c88e80330db625741f281a50409083e78989670b5a16ac0d385210ace15fc0ec897100660f7c30a836281d30f540c78099041e026488e803307ba08c41ea818f1e260f0c8e480e906120be418b898716e50c5e57383211da1083e4e792b71319063e84b839281d3262c58389cc81333dbc789809901d22954530818f0b5a1424513418f81d202648e48a5e81d33dbc0c78f1301321f4426e83dd04620f541e180e9223a0dbc18b820f149629fc3888a78841f0c0c072820f0fca294a1b7c693140a3dec491431794ca299c523420f862e299c51241f994ca1e8c523418f9ede0f7411882f70fa20f5404c80e9239229f45288b03141d03a688e90971e8902667b787d1031e03a41ee832505f60f540fc86931e26083c0368505061244741b7892b00da18546618ed1049a02621b7cad715a218540a886db0e7e155a107cf13182215f488e8c0a83f32cf4074818f03f201b41ee8693064a0c8463541f98b56))) (q (q (ReplayFast.packedGroup 6 0x7240ea80f316de10141ff8741169a051c19282ed06520f1420787bd0f521ec43e9835d07461bcc10380511a8d03ce06a89a1119a233c07b856700ce0b1c1ff8687176d019e5b880f316920b1c0338133953210441fe832481e70b1c0338a9908220c9406a89a1009a2da47968b4d236a2872033c2c7143a03544d088cd119e191c0a5814d01e6019c09981b11c6216c484b86db17322d22099c2c7143a233c06a89a1119a052c079803b01ee0f7c0998067029a069c2be816502fe06340e18b4905a21d7a079c14b029a03544d08647058e287446688cf01e606c471885b120fa425c79b86db064a2d245a68355218d03ce06a89a1034e2334467817916ae070c0bf8b4902f20b1c50e81a701e616c4308882907aa1f243d48b4d064a267c8f340f3878605fc5a488cd119e03544d0817916ae0b1c50e814b0c8e275c71880f701e60f7c09b82db08360c9420787bd05a31ea48f383d51699052e06a89a1034e2334467814b02f22d5c0df414b81aa268446688cf25ca06c40d390f90c8e437484b81c1037e032c5c587f302950b1e06a89a1119a233c16381a7151e4264870889116d22d8c06f80fb0b622dac1688491100a1ce43f542c785c20f5416342e185e20b845b8838b0e5d0bc6170838516e10b861638a9901aa26841ed8078858f2a6406a89a1058e05742d882e116e2013403c8b691e5a2d3429885be85c30e1454c82c701aa268446688cf20ba2d242c882e111922d341c582f1064a102409242e1953203544d082c702aa233446780d316d201345b8838521ce0e2c37b8faf058e233c06a89a1119a034c5b4804d16e205541c28b4921ce0e342598741040e0b845b580ed0e8e34e2170c1750dee164422c856e858f03544d088cd119e071c06980c101962da40268b710b22178446688cf01aa26840e380c12422421a06ac2c70bca0c9406a8b4d07c2186c5a442c78bca0c9406a8b4d078a182484b874116920b8420683290f7a1ea41ae82070966375412082c68c37425c304c5e5064a03545a68a99078a03545a685e5064a069490187408bcb0ff45a483db01aa2d3419485f91bbd16fe1fe8b4881ab46bc19280d5153242745a4816d0eb1035606a90df143903560868185235e0c942df841101aa2dc22dfc185064a10444f98a9881ab2a642008b491342233c06a832507b21d02208ca1d0822427495b8b4c88232d241f48a1d119a4adc5a681530b7e2dbc5b8804d0dde07dc5b4841110be14844d0814d189516fe5859049074a0f7c36c901d0b6308c45b6449d8116101424e4573880a0f5424e43d785b60f5c1fa4389871219d22afc0db1069152e3d282b5064915265ed8edf15a5138e3908b0f2339133e0ae922c896f13f427d8c0e892f330c10f8e76889b11347638ecd0d2e3b3a226c44d0d421a6c769444d899e3b221facf170d3e1a9478e43d78d3a1a9c78d428f87ae0a441478cde87af333414a8d9e871309c44db43879b460fd41378dc084c3098414182911b9d09866c9828b1b3d06d60da8261077d0dfe400861086fb29ec0768a30861f109c81d805885df0bbc4f08b4b13f108562c2878124aa4bf410a43059e92236c2f242ef889a31042808c4e85d3035c8c342d991ba449a167c609202d064e04092f881073d043ce82d880b746bc1eb8193061e03449778e0f0352016c1c5838925361b8c30d84b680b7064c70783d70e4219a497782ef1ace4a6c2a486e505d243ac167837d061e034499380830eba46bc32c82b3048e04dc09f80df00b6164c45588f90f5e256202dcf6120fe016c4c742ef83264bbc068830f07ae46bc94d8721206e2d9a0c9d07d1676064a174c3d70cfa036c264854b1e950b9e02689e883270f5c8d783fd03c20c148268721083a4abc334826b06fe0e247b786dd0bf216c40c982e7158a2ae419484e285cf25ec4be897513160ba44bc419386fe0ff40c9904d071216c48d783d70bf21b743718f6f255e1c84334826b0db2078420e83df060a0e1c173849707f20bbc2b98ec085df157c1778b108ae747dc6e14497834a15cc5978497142915ce0b685730c3e081c3d08a31173e0e562d2914485cf0b9c58f438793960e1c4de42e985d21baa1bfc3d7255e46bc390866904d6078420e830507fa064c1ca8f450bf20b3c587864906fd138e33c8afd15d222ac4548aa90a0618c41778eb3232a14ca1c3c67913f22624431886113ce26c40d2816d0c624d1c8ca89ec86ff19e4600890f13962fb44898b810c62140c17791950a66372a0c9cb2d032506665948988832718941eb92af235e0e1c1c581e1209a1c8420e866904d6375c0c98387209a4bf41bf85f91ac9064e3348679036e05540cc815d03261cd437385bf0b9a1b44318802509c615ba312c3d701ae18860ad81c68c1305747fb86088b27300c2c98ac485cf0b9c5c046099dce3d822fcd03124220cca2eacb8d12ed0b9e10d8a4f158a0b9c4e54339867222ba114cc35045231cc1178d9c8ae715cc4d88301174116266af82251ad115b62ea85890c7e268a173c06b05ce038c63c856d1a5917d66628cbd0a7631c22eac589191a087464a4589994a18fc7164235897608d2074c0e501d115ce17382e913f115b6613933e8427084c10885bf1fa108ae1128c74845330d4115822918fd157e1748301134914860b488a1208e1fda271c4590d21) (ReplayFast.packedGroup 6 0x3a1447b401d87ba014448781eb003a127c40e894f05b62c240de80b681a3099c1b14021a456014200bc20901a2213c496808b20e221c4010801722120404490878716160d8c099890307be1b644948e6d200e17fa080c51b0a1224743c28924802f082449a884f20e221c401081c9011617342e4801d0b8616ec00b878706c61c8448186e7034a484c7cd88ef1f9a1c0c48683df26722364080869109b224c43368f53123900861048021001e227451081ba81a30824496808b03de07ac166889d20c60bc406e80d10a950b36104892d001e10944908f6f05990c1636181e485e30374094813517810b961e183c50f0e243a170c3d50f0d0b466c38526859b013449a40d18b92003c2dd80d1084a19fa15cc1ef03d64c9c9008050856b0ad43d2805084130f6c0f0841d0411099e2e685bb1ede4474373420980b601440f781eb13e9075695780508377022c916418781a20142082c1330dc61c7425a87b907ba10ea04ac01103de46f202cd2651f4e010c10c40238356416a00fc591070a007c39788c9258e075200fc38516164374204401987a60142008d19f0022016421382c5239e02540c38883122622ac26a892e8023473c04a80590022244c4ad919f1212013444d4011820a467c47a842700b249fc36c84eb029a02540088023003e006495b83c509da0f7c1f08fcd1129041602c8427058a220c4ad919f0209025602c8095084e473c162891b111606ec29a8936837702548e7891b0022172c011801f0032016c02883db1db60ff434589010676410a0c3d11d00b103760d382c680b3016406e8427030e3d3c81d86b900a208244044187830e467c0dd423187be1cac38183ec837702542838958830f02543118362820b025443b888b009a21aa06ec3fb012b02540828926812b14e48e78105012a0c3c4a380dd030e2c2c8cf84091e8608c206ec0dd012a0c3c02c8011085606ea0f4c3dd0e4106ee2c69129025a265a06ec2b903760374082895483771a2c17681050376220c4c98d1112a205446bd41bb8d160254187810501ba01642138011058a0e7c4aa8941128e254417685790d160bb42e585c7152607a401180591e860cdc0c3801f22ca137c16681bb035a0f4c13383c0859b061c21591c3081107a62dc8095061e03742e381e9239e007c135867f0eba34340c380111616375c1c184088573061c082892e8463250444188ab061225420f4c09503d2034415c85c7003e473c13541e98b8e007c13381f300a1061e06e8095061e171c2dc805b0cfe0164008842b0852061c476831503fe0f6c118418781ba025418785c70b72016c33f8051003e099c1ed81f2820b025402c85172211025604a80dda056016204ac0dd012a061c0e48104830f025406e8187059a21dc33e81e8859b037404a805911064a5406e8095084e22fc43d818707ba21d421780dd059a21cc8e7886f10d62104213868b11b6038c1e28d48812b3dbc04a420f88be32d204ac95510c60b3449783030856025447c820f2386244a107c1692566242a04ac2cd125e025450d88ab239e4adc48941e981b6309204ac86301ba004400c858d012a160c0f49337127907a638b80dd0b063444213820e830f0b340f4808b125e07a404583c313260b34028820901ba10a4168888312a24a140a886af082e420c47c87c102ca1bec3b1856f030e1634036894085a3022c43141e980b2171c2e584290b720b4433f81e9097e12e4274919f06090b4616682d1064200442158023003e006410c91c31db50b4616680510bfa214c8e782d1125e0f1c48942d180220064011801f239e3b6c5208050859b016c16685fd264612fc8cf8698859b0f6c0f4c0dd084e22fc68881c681bb00442e385b901ba07a402d80511f760f6c0588806858f022c0e142bb85be09d61ee80508463171c00f826703c9086613a82b900a1082630e82fb05f221420f9c3890cea3a2413f8ed48377170400c82190d16171c00f826b07da39f473082cb1a7d03760dd80dd15261a6402c8019003e04047ab8429086e164471d853701b64c8c19041bb81ba2a4c34c80590032007c0808f57085210dc2c88e3b0a6e10ac277842900b210dc008801f0b8216e406d882d00a23eec3d281bb11bd0376008801f01ba016c0f4d28d239e1f5c58541e5857607cc02841e386520f1436d86110ac61c320ead1650dee06f406987210e3e22d43438998831b2c2c1c2840882f343ac51c414b835a12320a3c313038d04ce371871e81ef07940f4835c81e705a487d40d58c26368a033c6370c99014611888cf119a0b1c03380511532104419280d5169240245a6916507b61c8482685f91672193c3a08fff0dc6181c6b3841909650356163813300a3425c07980d513420144065800d058e2d2432381a700ce2334467874120fa459446481bf21360ccc023803b00923d9473786d71c7232a4776820704120e3c0f1862908c63bc2079c0d5134201440658b49065223245a64051919a03544d088cf00a23db43a092e516d6037c07b83df058e28745a481a700ce1bdc8208f37064a2d341e2814701e61ef420782db05ca18e48be877a81e70ca43d487b10fd21f4c1ae83a30ab60b340794147878a0ca43a082c7143a2dbc3768685081e1ef43d487b10fd21f4c2ad80f389ae16741d34051919e03544d088cd01ee0f7c1638a1d1692)) (q (ReplayFast.packedGroup 6 0xc9c1df8ee5058d0336519863515160ff452f909d14a218dc066871e8c6f072413a80bd24e118d67b781008ae705342b9426d87860f2c010414184da0502318c26d2299014681a8050850f09b4143462d84da2d0a02cc26d00b118ae1368d62861f09b418741b5836a0142195c32b00a10ba61748050896712cc028449d84da1272314cf8500a108d611a805080b7016c02840bd84da02f2312c26d117515ae136856a8c4709b471f40b184da02c230fc81300a1187613690328c3709b4463435786ae0142215c42b00a1064613681908c17182c02843f787ee0142304c26d1671181e136894c8bff1fb402845fd84da2a5a0b5c16b00a117961368a908bc309b454a45cf84da3a622e6c26d10990bce13682f28b9709b499445c784da1e422e1c26d1f6d17061368ca68b7f09b44cc407584da01d20f3c26d03cd129e13684a68b7709b47e145b984da18d2037c06f00a1142e28580508b63375c02845a784da46922cbc26d196d160e13691fa8af309b42cb4573943201422a0c54100a1159e7ae80508ac71ae4028455f84da1bb21dbc3b700a1152e13688148a7709b4405453984da40ba1ffc3ff00a114de96380508a6b09b4952453184da3a3a293c26d1db51496136926c8a1322cc028450784da3e7a27cc26d24c913de13691fc89db09b47d244eb84da3d42274c26d1f390c5618a805089c719a402844d984da3c9a158c2b100a10aae1558050853f0a7c02842a985520142156c2ad00a10a96152805081b7036c02840d781ae0142150c2a100a10a6e14d805085330a6402840c7818e01420fec26d03f907fe13681fe863b09b418e431f84da0c7a131c26d04c513563328050861b0c34028426984da09a215ec2bd00a10ade15b8050891b19ec028445b8cf2014221bc66f00a10ace159805087bb09b4416430b86160142190c67d00a1080e371836283d3123402840f581ea116a0a0c141229906ce1e48e9c820304041ed805b00a206cc60083c91bd906ce8d78101820201441ee81e915fa069c3f681e915fa080c0d98c00840730ac1e2832083d3040402883dd12a6072410184d50db213646328b0b03d2459400e86dd0dc210dc915865b0d02317c246839f0812313c80e900518b22a1c2e8831718811366615810100a2013462780db09aa1b641ee84672496300226ac1012536014221bc6d90406007462f901d09a90c86080805107ba37b2101c5251855052e1f3873e820330ac1e58c2b086e2bf410183d504da04040a58c651fea30ac5d083eb0dda0c842018eb68407080c57e8437a12e052a0d8c26d1cf63a6440581b0840730ac60083c7034a2e8490189f91fea040463241b1840611f20a5c10118ca30ac13686ed17420f2c1fc86ef07ce052c600825906521bf41d18afd0f6a1eb483287d302ca2a1c3c180d10362317c19086db1cf241ac743414b84da052c2b98afc82970fe461583cb07aa0404632826d0dda2e841f3840f0f7a1ea4377816d06c20c9c0a5410198560f2c0808437161641142044437a13a10da080cb0b114e0f7c0804437985609b43768c01086e207426ac385150d0406615826d0dda2e841e583f913e6300412c8329020110de4538afc883b157c02840d981b210da0d8c01702e6069c32381b125ca10741d38865166200921dec01706b90eee0d690dd07aa23241de83bb1dca476c41144d39ace09b465b826d263e071a172c26d05c9133e02d80b08517334c1458cde850f4ca4390426180b60f6c26940059f82001202cc8bb00b105e61308de91b2e0a1c6e24011802205e225cc01116ad0b3e00882ce85d3004417444b58022138a259c01126891236008924688b3004447140ff802203fa0d7c011035d03e600880f8887700445c1443780222ac20efc01103bd02fe00880be8857004431840c580220312214c0110df1109e008884681eb004407a442580222c7220ec011151d106e008911688330044316431980220c6220bc011213110460088838881b004497443ff80221c120bec01102f90fee0088b5087a70044718417b802205ea0eec01103b90f06008862a874f00448b3439f802246521c4c0110b4d0e1e0088fbe86bb004480a435580223ffa1a2c01120fd0cde0088fb0866700447b0432580223cea18ac0111e710c4e00885ce804b0044012430f838e499c7b384c884cf0f7c133430995ee013463042e59dd20162166c45d0c810a4e6068c1f09f230aa147cd251a3614ec6654267870e368c13b8dc084130a3c14941f183e2316410484f7189d08264fc81f18fb207c427e89e683e31f6462341bf8ce601420dccdc11b4609e46714163965a0142091c71b005504166d18ddf068a3822068d0e1034e05cc2c282c502ba133c0df819d07ba049c0f3401d961204cc0dc8104802f034400b82e505c2243c00e8957024623dc0b188a9034a23847fa920310c1058e38181ed03e2101c0bf837a82470344170890f002e0b940f88329024601441ee8ee282470344170801702460344170890f0652005c0f781f111c20b7c12c8e7882470b6c48783e106520b9447082590203048c1d1401d81a20b84487801705ca07c400e887f12860ca477183dd00a204041c688b8820307bc0f581f103ea386412c88e0803b07ac0f88185003a04cc0b18d64803b005c06882e1121e07bc0f883dd00a2007445488a711c2) (ReplayFast.packedGroup 6 0x9f46e0434f892203b427a914883670eac06e402192de022c0d9896500420f2c390883f12be0b7c1a78153088206c44b1434f935e3b020d9c021235e257c4b18259069e25cc8b2852507b606ca1a7c02120fa25741fe8961235e258c3a8895e8043058c066896f04ea20fc183836312ba1c8401084e308b625a41a2804d0e5625cc88486dd09e2257c213896b069e12441b89149034a05b44b1840312c10b760638024819f0b7402d80cf079e14ea067c2dd0ca6033c26742dd87b6033c02d81c70b2e0b721d9c24f08250b76067840a84c30b7413040cfa662033a0eec48708960ecc22b81dc8833322c13b8c9c88271c546b740cf882606f48f480cf00b5104e7728412882f0d9c71a441380b6104c8f4871b13e9104e8f480f8881f0b7c17189da83e307c41e8440b900e016a1f2ccc1195e09fc64e42638386492c0d5826287a336e46f282771b35024e02a80928523011c02181c684f709ec1e8827f0522387a1e8cea904ee393a1e1cd1d04fa3aa201dc1c7038600ec19943a781b20e9a1dac5ef008e07fa1d8c5eb0b7d0eae0be81ba874f0ccc0e14283a392016c04590630b5a0a0c39086c317710c1618281ae8507016c04586090ad60f42104c8070a760822138c3a705120a0c1388d9123d233421d3cdb104fa09dc66991e91b25003625281fd001a3f6a1d1c9f503e647a441740b982d210543d587bd0f821ea43b180b8870f37b470282911b4502ce0599243056906c616f83c704b206c21bec6870e3d0dee54f841486b72c245fd40e989f603a21a7c4af0b150cb683b81ae864b0d6c15a42dd89a6016a16bc4f30ff903ce2bb80f283db09d420e40a383da028a0dac01903690ade42d82b682a70b840a941afa4020aca0b9c017070d052658586870832459437b87190d661c941d583db06ca0cb40a44127882e0e9c0b98f2b08b20d947b6819d024e071c1d581ae842710bc10942d181da23941bc42bd88fa0af215dd1c906a507e60f785bd0b8a194c0fc42979ec612bc4ff426588be119464c827719110946128812d0645028e051805d0049084e2798f0e840b0ed427585a283b3169c2634149871e18e41c940efa20a1b4c0a480ef03b107d61b3821283a738b46b98d7a833300143ba410b8e060dea073c2d11c72039c77b40f984ca368a073c34f1b0502f61948eee8133140c080401d803a13f404c401d81162bc400e8c1e8133022c4c4801d13b1018e1d885e4803b09d4045810b02020be40cc80e7040a026407c81a507ca0e640e4840b1462096400e9165017a1a040318a7b06fa074a031d16504ea096400b808b07861a3434783550e3a07d43db83a3064e1b5c19283130c3a17b42ac838314d2018c50a86191d4507d632d825901160f0c3c9829703ea0e0c50a410b833209d404c820501f2022c15d902b146209640d283e5073207242058a7b06fa042c0e9c2d70f2e1e6c3d98ffd09a2166c0e942bb8116106a073c20501f2039c04592b7147d081607c83990392102c102840916160262102c3850131066695b80f8813309d415d82050826113416e82df01f20f940d283990392102c04583c32406103c0cc87bd218248dc3ca8681013227b2226c413040a102c07c83990116157c4d785e11d11104e7fa82ba840b03e41e182bb01162c1c12c81a507ca28c410286d90db641e45cf42dd8d26102c07c8399034a0f940e4808b078626c417b8413122a430215dc0f90116113413a808b0576102c07c83991746039c5e981c9017a0b741c0831e85bb022c1c08b330a6a0b7215dc08b174603e412c82bb0926039c5e981a507ca0e6420584b50ede1edc268859b121a20dc3408c5b03a703b40e982d70aba1e6c3f884d6896b022c5d181c90f3243043ff86810132316a15dc08b05762e8a249c08b01f206941f283c313f62c145d1444da56e2a2207cc3d5011609d40738bab01f2072420583850b26124c854844c89271c6c05e802a889b022c1c28c03078641e47328bfb02021b6c30b89a686130c2409e40f987aa03e220dc2df146103e607c808b149e42a4045810104ea207c3e0876316aa2fec1e1888d033e059c08081c9003a168c2c9849304f32fd46028b8081f3106c20580f9166e1caa07cc0e701162eac1ef80170116243407c86d9070e09e480e8a4e81f3005c07c871c8837072420580170dee1cac343871d144603e61b280f884f3022c5fd414b88622e02073c27506b2072420580e707aa1022073c3590816039c585839281cf0fa41ac808b01ce052c5858ba305be0eec30d92611cfa1794758414b87aa102c04583c300f2484c5c089cb05be052a073c35908162c2c1c8835907762c2c20582db06b2072404583c3017a453c073872b0aca27240de841b04f22e040a58ff5139509e61f483c3065239ac68482790482365220dc35901162e8c601926124110fd61ea931883af106c0eb43d7889a0f5c35183f4885310a44a443c99a16332c1a38d2486c32eb46bd430784ea00841a940cd819a283c080826d81160d4c06e8721097e16b2066c0cd07f209b452f805b235e07845288a3307be0f24194830684db28cc06683f90c6a2a2c377810101161c841b185eb0db222149098a5106c229f494a921f14d625c451d912702961dac1e5826d1ebe10ac53a868f118212d45414361835a022c39083e902da28dc3b687ad06c2)))) (q (q (q (ReplayFast.packedGroup 6 0x345874335801a17fa196c00d0659049600681248433003410c4325801a21b218fc00d07410c6600684c8857b003415e4313801a16c2179c00d0af10b96006901a8593003482742b7801a103215ac00d23c50ace006922c854f003464342a3801a0c920d7c00d035d0a7600691d6851f003419b428b801a1c7a142c00d1bc50a0e0068efc850300343904275801a352a0f2c00d03c909ce00682b484df00346f041c3801a070a0e2c00d0389070600681c084cf00341594261801a3c0a124c00d077d091e00683b8847f003473d4227801a39c2106c00d1961082e0068ee2840b003476041fb801a09820f6c00d1e063a9c13b8e4c83c307ec0f0826703d907ee00681ed03f60e8a0fec00d074507ee00681ed03f6034c40341d383a6040a0fdc00d203626bc0f641c7801a069c2ff419b801a071a0b9c5f70ef21cdc1059106820f003411f40f185060034390800d037e41d415d815321821adc07889d1135606c44e240f1801a474c0fd836302a6198c0df907520e2008415d91c90d6e1ad434481730a4a06f428a819b020e06bc15c80f105ca091c1ba83cb154612fa0fdc6b3002e10ea0f9c00d1bd9044e8a38a3681e30a2c48b40019fca1e343a7809d099a044c05d800101e107c622e808483ab14c414f41d3801a48641b1906307621c820e7c16905da26720dec00d09ee33bc27b8ee50031066e7d1866b037e430435b85b9003106562718179019e198c4d7865309c6199c5dc81798ca6138c07a813523d2006207ac65102f247a407a4179836e168a07ac00d02f203d488485c50b6a3e6c0e741798ca217147c885a281eb0034333865109c6193c32986630b6a03d48c285b902f207c20c6c00d067e0d0a0bcc00d09c616d42dc865313ea003407a85c90f7206a40db842503ba093c33180cf101903d68f4800d0cce1724331864f0ca2138c3298bc307a203d406582ee81eb114407a82ee82e300341e84149801a379a091c00d03e504660068722822b00341c340ef801a05e204bc00d0e1101568bf90a10b0a0fec2b7402f8b0a446c18c401d868a15ba006c2750292048c70482750db2003400e81bd01f1007600681490371003600e800d004f090429a401d82920072006c0970492176436c83d5001a052402a818d09d214d41db802706b2086c077811502e204642ef802f1d5609cc7684119801a052464f8273194900be231802f041a04643bf87cd086905c60a48e5b04e6399a08ac1491d4a09cc76240ef98d2332c68d8d2119e2089c2e94097837a011c249818c812711747c34055829205c200ed1e9005500360e9896d001a016c20f801c801b074c006813112da061c00ec1490033370402a8da2801b074c00681fb003a00e400c836b03fa0e5c38b80928033074c4b6800d03f600746d181491b820e3c835824d003201561378dd4803b074c4b681d501a900360e981fb12da075400680ef01a9003600681fd072206540cd81d312da00e40ea81491b82368c06a836706ca0dac02a8daf1bde15bc04b82c908ba11d422984731c02323c6fc8d31003a04520fec1d312da05241268dc11baa368c137827483f707540e9896d01f1074e0e98ce283ab074c0de8ce283a7074c05a8149037209d20e9c2a7016a00f413a818d96ea05241f74171879e0f2413983608233150c2fa8119051d052613a814907aa0a8a0a4d0130bc1049e0ea83d308b1039e0e3847f0385031649983c3052a09fc67d406393ee31f2006c38500c600341ea906a80c700341c680630be60312031c275001a1c6c1c6838b00c60c7414281bd01a9018e00680170d0e018a062c1fd04e9018e00686dd0dc21c4c1c2838b071a164400b91651616109c03181270811018e38d8017075e0eb400c85bb063e0adc2d186a9014a05d40b880c5093500361c68063070a052400c800d0c4a039a0a4c38d00c60e1414e85d504ea039e0fd84f90b8e0a02031c3d502920e341c28275031a018c0de8285040a2162031c3db01ce0cd403185b70b8a1c7471781d310b2034c179418d871a0f6c13a8591002e0c7409383db0319052600b85910291083e1078cb308ca3c2a107c461041d0a36123862285171b7c372831285130a2c6f48dcf0512337a145c28d052a0a2a146cdc5051a335225fcd270512331a25ecf91038205148f144b784421e2a249c2410b8d0946126831c805f00bc231804f0efa08320bfc6bb04a103fe07f81de8217101c0bf810a867f0cfc6bf83491c650cfe19f833d1ae1092612485c2876f0d9c119800c85030a041e742278f9617dc1138fc119d10b1e11990368117022c0c38537092612941488187058e0eda25ac3df0e620fb2257c08b0e41129615986590579124e8388f6f06160e5a1f9c4b71842141460442cf859e27744ec89b920e20fcc01043a78c9e0d12167cf6f13b10586004816108b1051e83c815d058a0b3c0a340d981b218841d343f38dde05a404583630e421b64249814d037625fc1f98829218d0fce7ca87a916a6270c0d6882713523b941f992f489270d8c36c91ca88fb05fc4cd4459838e070488d8332889b16d4134441d83ce121a20dcc1301ca2b32209cd310226338a205c4bd008a45d2143d013050d0ff67288e15044e32321a3c6570e310a061e482811e3e3bcc1a38d8a879f3a4c6bc83471d5d0dc61cc9030858f28840d482c684fb) (ReplayFast.packedGroup 6 0x7344fd8867047f0f441d341cd81720c1c4fd40b993f641c401083f301e212cc17c80b9139e0f1c0e6898d01ba26d41d585cf047d02e64fd9071004205a407884b307e606b424e898d0c623c4c4da8a13003e02e44f842598796420a11fc3c704b20b7c11f43a7895e0d8c2f5872b074e1cb2259cf6f13f905fe83a801e80b7016c0bf425180b60942252c05b09b9126e02d84b4881f016c207441b80b6106a167c05b059d0bd602d82f48927016c315423180b608c2149c05b052511fe02d854888eb016c4ca447380b62c3222cc05b10190fb602d83ec88a3016c458444180b6139a1bbc05b06ed10ee02d8f92884f016c592442580b6227218ec05b06390c8e02d8322883f016c590441d80b6304a206c05b1599102602d8c1a880b016c60b43fb80b624821f9c05b13b90fbe02d89c287bb016c4ec43b980b6274a1c9c05b12fd0e4602d89da86df016c4ea435580b6307a1a9c05b18510c9e02d8b22864b016c52b42f780b6297216ac05b17b90b2602d8bd68587016c5ed427d80b62e22138c05b171d082602d89a883fb016c56b41e780b62b4a0f1c05b15a9077602d8ad0836f016c55e415f80b6280a082c05b177503e602d8c2c814b016c1c9409184fa338a033c1e30bb203e40af81c3009204140a281b7002e02940f3802510fa14ac03d8067012106de2ec80f902be070c1b781188123176407c810501223e448a18f2306ca152c1fa40918bb203e4048815f835a06dc104409180b617642e280f90092005c0e180910dfe18b40fe80970d82326c26081dd0e1d024602d81c3002e0e441c9863b0122057c20e41e38bb2078c06ac1c101aa06a40d68faa83c70b947b441b39dca0ee2046c08d003d06c6243801e82830d5414541139c0237e422f8df48173044c161408b80b62e4203cc5052639007e0d980790282022c16a8be515c20c94622827107f20f8400f80cd20e2034461f930303c62e5a00fc2d5011605045f2807915c202e45cb81b1003d02e616a808b13c60c94622857d04e20fe4377814117ca0f8417b80b884e3022c03c909715c101e604581b30392050413880cd00f231141c283a480f30b54045814103662f940d2807913c60f149018b9684e30b5404581b3028231ba0d9c1b305aa058c1e381f283670504482828102c607cc220853b04e105060a98141059206cc04582d50a6e054c5708b2713c50b260d9808b003e41c40668f6f2392298a0d9c405059206cc00f43259ede007a045c05b0116195400f42f18db20d8a0d8c0dd05e206c40c342fb87d6469a045c01f00b6425c7e6909d07be2434340808b095e196c16a82fb13020c0c42f87c31f421ab428184fd15b21f441a942fb85aa0bec19289ab16fa0c0c40e432585aa0bb4418881d13890bee7b790710d260b5453180211452291c51d856301c61f9217bc2eb172d0bce0a8837a819303241ee81e085ab007c7b7805b05aa301c1368acb20e229541bb8c1085ab1f4402d826d159648644e891c9181e24741a983f30ac60bec257865b0cee199c1a287290a1a1a0450f41cf8db20a2a07ed0e113ca0acc07e835c81df13dc077401f80b630340e78adf05e62efc1f483fb14d20fbc621801f17c606b40268c3305aa278419a81f705ee225a179c01f17c6073c56f83ef188606b42018703009a30cc0e182f30669073e84b805b003e2f8c60683fb02a60404192832707de310c5348bbf0dde073c5ca43fb80b60fbc621801f17c630341fd8adf02a604040268ff5186627842cf8303187a4c0c5ca805b181a0fbc62183eb0db618ca1fdc01f21be2f8a1f7c05b172a007c5f18c0d13e6054c84e8adf02022efc1e9816d180a0d4a00fcb9500b60fbc56f81a5181a24fc95b83c514d2480c4f08ff5003e310a1f7c05b181a0f141cc909707162efc194820a87cb110414042dd81ae0b721d5c05b135d0d4e61b83531ede30ea1a9c05b186e41c453283ab15b630241a989df10622e4a1d5c05b186e41c45328c0906a6277c49d82bb01ba06ec1d58c39029a0f7c42f87c10ec6228484b8bbc86a730dc90c8f6f186230ec026835315b50f6e1e281f280f3016c03c439780b60e5a10bc3671fa2085a1a3c05b068d02fe0d380be86fb06b412441d3802e0df2045c1d301150e9602d872e871f016c1c741ef83d607bc0f042b5874a404c17090490dba0c5431385d109c606b41e9848105690f5639487b906890f4e8b28281051617ac36e8017073d0f4602d840883f71aac3fc4107974a2c040768c5c819f041c077405b83f6016c067809707a2029c1ee805a87a307ec02d83cf84c606e2091c4ed09f20c62084c85d024500360068108860b00341824289801a0a22093c00d024d0f2600684bc81cf00340734161801a05820eec00d03b90a1e00682868787003425240c5801a03120a3c00d028d0efe00684588077003401d4209801a08221dcc00d19dd0ede0068b6486fb00341be43b1801a0f920d8c00d036102ce00680b284f7003413d4263801a098a148c00d05210c3e006830e875f00342cb43ad801a142206cc00d01b101660068058804700340114133801a04ca008c00d00210ae600682b88657003419543a3801a3baa1d0c00d096507a600681e8871700342fc4387801a18a211ac00d04690dd60068fb2816300340584361801a187a1a1c00d105d0cfe006860a866f)) (q (ReplayFast.packedGroup 6 0x348b0804b0f0224447dc858103d601d40c9812680eb3ee4237800d005e0294025916103d61c0c08c8fcf1ed20604174828e805f008c02591611f7201d403d8581042a07ac7738157033a09040178219012a03d203dd2d50dbe08540f5800d09c60aac158831507821154773815722fe03d40128233015602bc306407582ba4582033cdc3040a018e1a08dd28047008c01f800d167e01fc0318155002e01440124063804600fc59f807f002e0ccc0e04023804600fc09b803f00c644443718545072e003400b8081024d018e0118118808f3da40cd402786d60da2011cbc708e200fc4108023004e3da400680170dc602941ff8fcf1b4644143094027802e003401383ff1f9e01440bd40278b02154400b800d08b6138c052838f010209342148143004a0b747c58266804700fc00691611f72008c15582b105420c4c040858103d6003409340239f7204643c080811ed245842c081eb077d00361408023001a033a011d1e9001a0a24006856b068500360068023004e06e2011c263001b00340538287001a029c0c8400d801a019c03d81230262034c01181950b82032c05c85ef00c5008e03d80d30262019c006827b004601d4023406383e607b4243801f142e09dc031407b863a019c006807b010e09ec0118047048601d618c801f1f7201d2043c07b063a019c0068171032a17040068243063231f400f8fb91e32118c787407b863a019c0f082450486021c8f4801f03c2003402385d900eb0b3c0f9406780ce1b0c2494067822a0462023cea71e2a09fc1304023818a21e413d400d804601d400691c90755003603a800d003e008c0108505063a13c4080867100ce130c2d3804703c101d6006801f0046008427d85012232311c1778945056d008e140826900460a04006801f00ea178c2f6807b026206e203dc1f300f6025c2308e4b04ee3a8a04bc41903e501ee13281f280eb008c091828103be06e2011c2810046048c2f7860700ea00342f48b7b1f72007c059809b093611441074047848a090c0f9829107620abc230827f1d45008e1408123001a008c0f9921914260f2c14940238356011c124400d804613c4006807b010e032203dc00d09e201ec043c259061d01ee006802309e201ec33883aa80f707640f0400d804613c400681e101a607e4058402389e209440108123004604c403d8179010d01ee278802304a20084098831903e604a40608f7d024601ec7aa8507012d0c6643c83188047094401084f100460f3c25383198bb2121a043ce2f0b82190a03dc07b0796040427a840480f70f2c1aa40238246021c03d8023038623240d483330a4e07ac29c81e484a3043418e83ab0c7613c40338251090d0c3e18e8243048a121a183c50f003d04562fe811485cf163c00f42e3847623ca16fcdd51bf21a9c70042cf942e09fc4528f0c855f33042308f108523119422f8cbb04fe3262134c0230321048e00b83e4816702cc1ba404781a6011c187830a808f034c0e1812302d50036069826909960c84006804716ea132a134c26901a645e40e1426980962dd4190420d840a0834117814884b3019c1d54249832207820ffd2df033507be244801e83bf034c06541bda0e203320a9c303094904de15785f1023104261068c7b0682320207dc39f09dd02de0cd80b7052240dc7e48118816f070c05b88c9078503d609b8111004102de0d681ab033602dc14883b503fe113410c401982120062077c5db09421f3c44f40cb830e05e471740b98bda13040c380f51c5d02ce00b80c10196077c09480fb0972069c06981871786070424084d90165008601090490172014401081ad11920a7401081ad0382476c2018021017223241fa82a5202502e60a983ab004206b405c81c1037a03ba0a9c153004102e6824802081370ebc04d4085829a096200ec1ef01b201f405c833501b60c842b385a10632066c26391cd010a10e42378477003902e60098009017207845ba8583023102e62e58269239a0462010c249059e02e41368021108607bc0268854859f3dbc124c3dd07b6092405c8f6f1395092642587071396008601083a684134a5400f41fb84d60792078c453003d01f60ae858500fa0efa019c587003d0086136803301e20e44010820905c6158c23a4033804209b407886cb004202e407880331366103c2b182e680670bb417c804d0ac626b2010c363095e17ac32d86d904da0f7c838802101e202e416f868104920e441c9820902ce0b3c1f7830706de4a541cf87d1003e1b7c1dc8615006613fc0fd88c0860f069407883910c7a4d1c00f8f1307710b3e84e82ce85bf1ca422888fd06890926838802104da03c41ef82491316059c4d9872705be161c94a8f130b5e27bc4f484f123890b7e07883df049226cc136898b20e2008405c82df103a273216fc01f20e2008413680f11316059c1b184af0bd615f484e83f90dde0b7c4f7839f0fa21b7c4f48b4700650b7e84f8a36849341c401080b90afa0736257865b06c61b647c184150dd21f043e1872910023e8434085570d5a1854278812ba0e6007a05cc3f313f603c48388021017204ac4e781cd080e2634220881c839b27ec43383a68257427405cc9fb20e2219c4e080b9039a06b42b183a706c612bc22d842b05be15048ed824902560e7c36f8f4485bf0e9c0d69071018e10ec14e41cd9382) (ReplayFast.packedGroup 6 0x474c5fc817f0f0a03da047c069000f026c047800700d101c60878b8500d201c40878ac902ce01d45f889190e06007408b809b06c6243436c834f17f21a3c0de839517fd045e038810f1592042c1f5806900ea2fc48e9817f05a22fe2087c08300d2042c2be8075003a3f341ef810f009a07341768b7e821f00747e683df021601a42be807115420bb40e64071834e101c8a9807108f9042e00e82d504da06dc0268075059103de0f185ac81d7055c011801e81c3061c0cd40818066020206cc16307be073404d406980d241c400e40d587a232441f68d4c81a743841ba80fd13210346181808280fb01f483c815d042a035203dcf41010501c640d81a7001a01ec1d69153102e239c08582c703c101a600e8f6f04da01d40c74055817215ba025c2e7011a067201ac0db088d007601a8b1f003a300c0258069003b0b0c0388bab003a0154527899f03ee028642f808382c6026a02ac707058601c45d5801d001a058c04d830300aa2b142c983e902da425444b80db033e1f040e2880102ba18445fd4055801a01c45d586ef00a901c60418071070a020e00e82c31806020c0508ac50b262e040a784310f82200406c4083803a0b0c5278b811062425c5624035810600d410d8396806b020c52782c3006a0072041c01d01061ef43ca80d3158a438488180a101be0f7c5d58b8113d61a040689165180503460698ac501422eac0688bfb01060dfc3e040d381061f04400801d058607240698c030b26052c06cc4ad0db201ea069c01d01061ef47ca8b81224e03da041c2c301062b14854801d01d60b0a041c90f21c2440c05080df07be2eac5c08207001a071c5f6816301fa026c0418bf4806b0bf401a405581a20acc0e3805517f501a60348c0280e3293c034c01d0586074c01a8303013501564dd8bec803b243c059805500d2164c0388a4f01b205d400e4071801a01540ef8069058602cc56281670b26034c1728191013608645c085551535015658f8055149e02cc562816701c2300c2c980d3001a0b940c8807b01361b6492288330ece4934038814d019e45e41d640e180aa293c0598ac502ce074c04d82c307a609e202ac05501c203de1c28baa81e706d41ae40558166243c2c980d901a6070c004801300ee02dc006819100f601548e6816b03f501ae03580b681c302cc1ac83a480d700340c3406985860e0c5d581d3011e012e1c68a4e806b074c16190af009601ac58f803507062eaa025c2c306f60bcc0a6835a806b012c601809b011e0c0c5c081830f821d8c01a404b8136023c181899f102100d609980f317f5001e0b4843117020fa418184150f7a3e541bc80e10f5203dc3e087630f7e1f840fb8c55034606842ce8599033e1d240e48359001a00d4855837b0aee01a408b810f000e07b406d804b07a2345a003c4ab0952176c2118006806b05340e280b5075a07b428184ab0952176c21180350e661f2c079843483db3dbc5f841718ae215ec040c0810b51023e04d8171001a061c1f481690336070c0a6819f0a7a47b462a857b05b602dc047802101022e020b8c0b301362b140068f6f030e2b240cd83a3029a05c455f81ed1f3616a456184e1006507b67b78ac903d202041e68ac082e307b47cd85a9098e1314019848d009205c2109c9e50779040600f92a10285026e080826d01350436086883a841f043429941f9821a241a09fc10d0645008609f8020827304e4010413b82760082067c0cf004103360668020811f023c010408d811a00820c3c187004107b6291802083d7146401041e98a2e0082069c0d3004104be097802083c714b40104131826200820efc30b004101de03b8020825b04b401040b38166008202ac15d00a907660ca829c83632a340d84091812207ca0dfc23d1ce5006600c834282e708840b941bd801a0e820dcc00d0855058611981f4801f003c0b04135826a102a0dac00d00a1058e0068162832b00340da4193801a138a0c8c00d064105f600681be82f7003422d417988ba110a0b8c45d0891059622e8444803f122c00f41578906007a0a1c485003d04de21e801e8253144400f411588f2007a083c47b003d033e28f801e819b144c00f40cb88de007a047c08f003d0326313801e818b11dc00f407f80fe007a044c089003d03062c0801e8173115c00f40b188aa007a055c58d003d02a600b817d06e9029e00681e880230044010409b8c6a026c006856305e9026e14586d90136029c0548017001a158c08083a707be0404838804d019a407409e40a9814e005c36c809b02023dbc1d38c6307be40740de40a7802e00342b186d901361b8c1d08337012e16f430186050d1e1cac3bb80a718a63174083849102023e6c7b984f102ca4522053c1011ee62314233804d06fa2fba04dc09b158e0f6c0f1409b814e026c58040a7801a3dbc03a813307a62bac15a828b15f22bcc00f91890a5e084a04dc10101362be484e83f9001a41c42b180cd25ce2baa04dd09d07f22aac45681e3035a168c006832b013603340ae8281012e0cdc054882681371bbc1f383d91eee00842b98520812f00342158280812b0fd41be84031e45021e1fe8497045a12c2040c01f0a52008203dc00d0acd01d600685628097146c00f40479a322a046a8402fa2c204cc006802f22c23ee402582b1008e02940f592d5001a0ffc02884108097))) (q (q (ReplayFast.packedGroup 6 0x4bc0ef819b0092033c06592df02ba05640288017004a01940c0838e8053095405b40198d621502005c00b030e066c024806b0bda0062005c057001600a401580350be24122015c02f057a15042f680928053002c015802f005200d42da8437054500a60058057005600bc15e83050bda1354223803f19d60442005c05700561b0c35e808f00ce01cc2f881f10a8a00d422381c508d2002400581a70051019e017806700d20792039c08f00561b0c02b802f00e6079404484470092066a044c5b500a209aa039c02b061a41e4047800700e604d401a831f0b6e450c044408f80561b1418688c900ce00d42f8907900de151c1a3839681132e9c1cb407380561af402e81c3054e00d202bc02b005e08d435e830d00ad01760d681a708a1015e06d850b038606b40d3805d076e07e2015c02b00ad01ae0f88118808b06f43478096805310cc0144035808a00d2015d071223a019c015406982ca05e40058cf880cf011406d8164805700ac0cd406389be083a02ecc910051016e2018006805f01d40174059a386001a02bc075021900e67b7803880ab005c053404f848a04fa00ec04f0039014e04c83c50809013e424839d07363a4a023c099128900f604d809909fa311a01dc35f01e900e680288d08037006c7ee8194806f022403f802480631a4c09f402d82ea0152015c04901cd00a624d8451008d006625d8446800b026c1078c4709fa37e2001c197038100066fc80011baa003400c8003023e04746418ce30072036c0028e0105be00f404d82a505620fdc6e08da300a60afc11d8dae800b375408f82531905000e000800d030e0ae4010803b0275000601b81230002320c001802b19c604e401488d31b82024404f81df055602ec6d1874d0e9600b43a28e010bc608e46d78257000a013c0398e070bf60b32015c00d0559000e01b81230136000c0158186800737e401b8123013638143508e010002320c0f98ce303360e8c14a84a3098e077c001874d1f5a227c6fa80491ed2179c7048fc70696368a000c03703e637e4140813119c604b4698809d16f6368c1e78031053602ec6e0874d0002381c1a582371c1236bc16581731c0217ec1d940379bf2003402c8df9006e015c67140379c0a003402d81f31bf20aa406d82991b4637043258037190603bc1a58df51c123da402e4037801a0aa46d180c700b6026c18681f3006e34c4449843f1322084c02ec3491ad500de702800d0532370432582a91b46177406d805b013637e402e8e070d8e3f94188878f1bea1cf4330803680bb1aec11b8e01096e36ba02dcdf90d26017428e8e050d42380402d824f08b1016e67184130236016c641405d9bf2003402cc65b055a0d5c02bc19b0826046c24a8c828057147412e802a806f1774250803680a7111c08940439192001a01dc053007500f616f86cf01350066006803d003202dc05a818701b6010c17583a9162a3e6c0b78b168087109c20f8f9b02de0c9a01ec019025601ac01e82eb163100f600c812b084d006601e821b00ae006419f804300ba086c07b4043807a015c02c82730496010a02cc21b00c6217402c4063807a010c02b824b035d010e10d80430ada03dc63c806301360c0404740638436010c01e806700d215b40618062811f015c10c821b0032061a038c25f000d01a602184e5049600f2033c21b00ae006401e86bf067d018e6338c790bae008202ec05d043e088c6c9405d80861bc46d3405780ae016602184e480af00f410d81d5016d010e01e8059043600f402b8043018603d202cc6010436374202bc03d0c02086c6e8832e80872d7c01ec21b007a010c114805d0e02016402b8cf500e1016602c8043045200f402e870105c6010c01e805d0e02042c034405d844a08746ce405980b20a9402e40598366010e10d806300ce010c42e85ef00b200642e6828d01e9016610d82a100d2235c047404380b2019c031804300ba0a7c171806880bb086c05b404380ce018c01e821b041a010c10c80f5015a380c7e2805d0b7a100467540438436010c97e8109045e05146ff405984360162033c03d00c6043c443811700ce04cc0a2c3411bb504ce11283411b51018e01e821b03ea043c4438063022f36b41128dfe80c7086c05b821b0f0200f40218fc70b66018c08b810f821e08bc11541178b6e16cc10b410f9b56088c63f40638db200f410d8063082e16241a68067844e08940a44063828a065c47f9281072d00f66e680630c5e369c1108d93007a086c7e482211b26221c033821b021e221c6d88823040a001c2ea839d06ca371a031c21b0216018c1b68069021e08a402b8cf500e206cc15280b680e30af412d8070821f2ed405b405d80ba23541af8433058201c40f5809a80c7042c6e18205043635dc108822900124bf4031410b84360d9c0b08d77045103de42e80b6811f0ac407a803d065901c61eb86c9013501a618f801d848e001e0038f6f0039001e034810b01ee01c40b1800680e301c407b8069011e00741bb8075175103de03880f7155e09b400e40f780d2042c047801d0dde043c05982bb01360c0c235803301ed043e00e8071113208fa07bc0dd037602d42d4814d09e222843b287630eae1f0409081db0829023e038810b00d22ebc00e808f15920aec0dd911d013605345ff8b850aee1082047c10b00e22ebc0478069003a) (ReplayFast.packedGroup 6 0x440678043040603fc2be857f0222003c0b3800d0016019c2a786d9029a4c54094818b0ab60c1c3b1815122620452021c00501f10046002907101f100160028010803b0b9c080401181660044086801d1ede043a01cc4af06c616b4081865b0db213c4340812c803b004401c810c8023011c04280f7022e003405e801d000a061c00880430e22044a05ec047010a045c0068005030e070c021838d033e03541e2811d070a158407d4085a0e200e47b7810a807312bc0bd80050102036c01c8e00808f059c00292b70052011c06281c102e2046c0424047a56e00a40b381c1029a011c05383eb11d600741e9814701d102c600b8010813f0034062409b83d2045409f803c810f06941f8813c80cf153493f80ad018100c6121803080c3064c0a040558bc6193c2fd8141013d004e02a8013051501560f7856901621b7402a403580ce00d2020c1a7001e0dd40da81c1016a0104030812080cf0d640338329078a082a039c281012e196c34080e680c3037c0eb403581360d64052400580e600d40078005003a021c1ac83d300c20a2c029879f017900160028087821a2ec4023400581ee0344002811710220f9c02340739ede01cc068907104da0424064810f074e15f406c4073806a12bc0bd816d01a24acc32d80d1001e01cc34080e7104a1f1c44b4035806a041c0a98117010e425c064408781a2003c38184af00561ca432d80870d0210b43b480e682a741c400b8005021a054c100804682a741c41c2801d002e001408680d100ba011c08986db07d615d43194005a0e203f4002410781f641c4083407580a637e201ac01b006a01d4041c3d300a501d67b7803480330064041406380ea018c04140398072020a027c04f010502b603a80ad0105028e04180750145014e041807500a5001604180750009027e04f8082820301d408040318062020a011c075004501e603c808282a301d420d414f80ea0c22048c09101050226044808280cb0194041414b85b2020a0a4c07514e1051e6028082828b01d4239413f8c7a020a09ec66d010504ee0e8808280bb01d402e41378d06020a09ad08b010504ce401808282634d1c041412da67a020a095d01f010504a64408082824f2114041412380ea120208fc70b010502be03a80ae823b0bfc041411b85f2020a08bc07514e5045603a841c822701d409e411180ea1032087c07515d9043603a8ae8821701d453b410980ea228a083c075147903fe03a840881f701d45e240f980ea101207bc075128903d603a83fa81e313d404140ef89fe020a075c503010503a603a8c4681cf1ab404140dd8c32020a06dc6150105035603a8b2a819f01d419240c980ea281a055c6850105029e1768082810f01d4515404780ea2e6a01ec07504f900d603a8035179200ac03a80830606425c40e8aec806b020c01a8303001e00f40dd81a701ba053405480b507be217c3e087c30ec61d5c9269259024100f601a803d010615f4181802b010e073201ec075156a20c45bb403580ea006c5e280350079009e01383c8807b01d406a403580ea020c029915309be206a00ec07518a1006e6fc800f801a003a009c6dd0192029a007c08300ea13c4282850302561014181800f01560b9c6288a7300262074574909711e1003e04180750a061414278812b080a0c0c00b800f027a0074023801b14e615dc24f815115d21abc84b8bc48037020c03a8503080a0c0c282801b01e203f457481a50ac23be45e2401d810601d4281850509e204ac00d80f1002e003c0098a7300ea06d40758043006a35f40aa80370285004e03a80830a061414278812b080a003c09e857702a2004c574801d173610845e24013810601d4281850509e204ac0678404801f01d404184f10a0a140c7cd80c1003600f4202800f024e051c009801514e603fc06acae9019f20c45cd40cb80ea113c07483e902da11b453b40c5830e010a061c1e7017701d4202804d01f101ce014807307a90066349801880c71a4c03140398d2600e2027c693009d02b6349810c81471a4c68a40538d26083a002c6930009011e3498052807b1a4c023401b8d2600f2003c01b000d025604a8006813f1a4c468409d8732035204dd0df000d02661cc83a48127062400340918d260c6a047c3bb000d01be037800681131a4c2a94087873208c2039c2e1000d01ae247800680d30e6423f406787320e2a032c693067101864f9800680bb2cd400340578a82001a028c499000d01264138006807f0764003403b9fc2001a01ad0dd000d00ae84e8006805306b400340278662001a012c39907a100662fd88e88017002c06285ab00310076200800680330a0425d8019089607fa00cc01d00320ab401a800b019617b40e185a1066e005c07d401d80320ab40058025053607cc25d80cb018a0b4c1ba81c3035601740d681a90866007468f86d5004e0cea00cc00b026e00d4094809b097600a40128115020e00bc00c82a524b6136c015803b1786028a01dc25502a63a247688ca51c5a399c76b81990de9006600584bb004a041c017811100320e1a01ac025097605f4107402b80c60b4c35a82728053002c08a8107005e021c005821b019603140144025801603340658107018a00bc0598187004a00a40ef803b035d00a61b98060804b002c0c380cf03363da408c802f0016041c08a81870052)) (q (ReplayFast.packedGroup 6 0xe2002c00d0002001c7b780e1029a020425785ad223a196c0f48afb000a2bd2003c00707be01c4007801700e6006441240078fce00060058b0b0002001c004801116f10026003800b1616004c004808e80272f4c0268ab8801301b400440078002002c5859097174601345544001801600040038067007a09ba003c007007601740134001801a0094009804d002a002c038800f11ee2ae40d380a9038a02d406b80c7017e037c09087530eae1fa43e1807b01422f2c033800109be024a009c01500162c2c0098bd2802b012c004401380162c2c0128731212e006c57f8063009e0d42005c0250016016c203801b00a60f4c00980250016101c1ef8071001e028402687c311523e840394013800601c405d8afe80170f7c004802500262f4c1e9828116f2002c5e5401387be002447b802500e2028402687c315721d5c02040098006009403880430f7a1f043e18f9510023e840e790c7001202f4009801115fd004e1e991650122004a004c02511c2004a003c185000700740038003001228240348869012e1a04506801510321fa4042809b052e020200ac003000e002443480970d020a0432d8015142201cc09b807101010076003800900060054508886905161b640228a0b0132082450640158012000c0038f6f1419002613680b3006a0022009c071001e01ca005c65b0129002684b8003002228fa001c007004a00840019071015a0002001c023002a0024001800f05ce02e4005801d028641e40ae805d005e3f740c6400b801a008c05c800305ce007c307801720e2002c02982c501fa2bdc014814d0056004c57f402b80ea15d45ad4029801a002c162907100a602e4173801f0052015c0158381070a01ac03282a5023100ae00680b905ce007c0168059037e136c29f4023801a008c010806e8047005c0794003802e034c00680230006035c1db4023a0e2008c1628af7001e01fc056807d0055000e00b8333000500ae0068023050600f40cb806e804b027c010c03d03e500663e38042800f003401581c9007e001c00083d300160b140a78019015a01f404f803d05090066026800707a62e8c00080cd01820b9c00080cd07a6013400c805117a500660b68086800f003402681c9004223845d18b9d0b223a04585916505020e141458b9f0d02018432d8193003200940038605016e048c01b801e8043003402681c9006200cc0c380b1036a066c00b835d02b605d401080a305ce011c05c9289004a0dc40578bd2804300340ba8077004204e40ef80df00be007494580491666316c06e80ab011100ce018804d0392003c071842d00a61dbc04e87ef070a023462d4031809e072404f80e300a63244019802f006100fe01581c9029200fc1e98a7a807f00ac5188049007e196c14040358106006a015c00d20e201341b18f6f095e1b64444817b032606e41a28681006a00ac02a80e10b5a44740a681e9150a029453f40558d02222402a8a7f008a28d4542842d200e029a015c00d006a41c40268f6f11120d8c36c80c5005628d4521912701861dac53f8f5f008a029c5424035895e41c40268f6f111206e4340819302f60d140e480810412003c53f807901ca452402a91e50056290a008c0350021030e06580108183080400840bd85f60042002c2d7000902ee40e8010816f0c5c00240af824a0042053c8c1000902860508010814b2aec002409b948a001204cc135000902560998004811b04ac002404d809a0012045d2b70021022608f800480f701ec002408788620042042d223000901f6217800480f3124400240758b4a0012038c0d1002101b61f0801080d303c4002406787c60042027c3eb0021012e1f380108093029c0084043882a004201ec3c5002100ce00280eb1a6a09d4019834b067a0d246ab8d4523b634a2018c005002203440758d41009e00c40d84033800a00a4075807100b602bc6a640118086001400880eb00660f4c03a401180663dbc059803d0066012400882f68093001413880b3007a01a40f381a50066059c09883d306a9010e7b78032807f00140768126807b00f40068029006600ac8b283d3051602248ed8095007e0d8201ec281005200cc0c9804900560f4c14581231fba00fa019c005007a0134019403d807a012c1048067006607248388145008600ac043808a80cf012c0f485ac8087001408280330392012c03680ef007a41c40a28067008501b601980bb0412012a033c06d0296022a019c033007b030c00b9097009603f40524033800a41c413681fd02be019c2bf8033007a0bc409a4067800a41c402581fd084a057c1b185af0db20c1c022813500790156002849101d606940e5855d25c1012e02584af06c6040c0bd911d01121b9a025c04b0166030a025c00500a603ac6fc404782ee012c0ad82e7011a0e0400b807d001a06d40c38389016e02e41b98101025e4a9a00fc01f001607ba021c1e91bf100f6002835306ee0772008c385013100160218005002202cc088800d20e2020406280cf02ce026c2d64011802209b40214011800a03e400280f51ede12bc04b801101fe16bc019805500f100460028011019e044407a8f6f074e03fc1ef8047060e01b406d813b0079011e00280f5074e025c39383630db20f7c00880cf008e044c088800f02ce054408a8b5d22921fd42ca8770808f010c2bf85af000a) (ReplayFast.packedGroup 0 0x41368003001a001c062808b0002001c040800501b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26944 : (runProg 6 (evenMask 217) (s26944,get4 s26944 0) p26944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h48 h64 h78 h80 h87 h90 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u41 := (R (R (R (R Z6289 u16 16) u64 64) u80 80) u128 128)
  have u105 := (R (R (R (R Z6290 u16 16) u64 64) u80 80) u128 128)
  have u47 := (R (R (R (R Z6291 u16 16) u64 64) u80 80) u128 128)
  have u92 := (R (R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80) u128 128)
  have good : Claims4 f s26944 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z933 u90 90),Z4926,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1610,(R Z5743 u48 48),Z1610,Z1610⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7391 u16 16) u64 64) u80 80) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z177,(R Z4103 u48 48),Z177,Z177⟩,⟨Z1105,(R Z5042 u48 48),Z1105,Z1105⟩,⟨Z1882,(R (R Z6777 u16 16) u80 80),Z1882,Z1882⟩,⟨Z2787,Z7573,Z2787,Z2787⟩⟩,⟨⟨(R Z347 u87 87),Z4504,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1220,Z5307,Z1220,Z1220⟩,⟨Z2062,Z6973,Z2062,Z2062⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7781 u64 64) u128 128),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u107 Z558 107),Z4775,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1447 92),(R (R Z5537 u48 48) u87 87),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2270 107),Z7246,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,Z4963,Z993,Z993⟩,⟨(R (R Z1675 u80 80) u128 128),Z5770,(R (R Z1675 u80 80) u128 128),(R (R Z1675 u80 80) u128 128)⟩,⟨Z2659,Z7418,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z206 1),Z4220,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1128,(R Z5224 u87 87),Z1128,Z1128⟩,⟨Z1955,Z6820,Z1955,Z1955⟩,⟨Z2852,Z7612,Z2852,Z2852⟩⟩,⟨⟨(R Z377 u16 16),Z4558,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1251 u87 87),Z5374,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2089,(R (R Z7030 u64 64) u128 128),Z2089,Z2089⟩,(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u45 Z631 45),(R Z4808 u48 48),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1477,(R (R Z5577 u48 48) u87 87),Z1477,Z1477⟩,⟨(R u109 Z2326 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3976,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1026 92),Z4998,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1775,(R Z5807 u48 48),Z1775,Z1775⟩,⟨Z2677,Z7457,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z275 78),Z4324,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1150,Z5261,Z1150,Z1150⟩,⟨Z1988,Z6874,Z1988,Z1988⟩,⟨Z2879,(R (R Z7659 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z408 1),(R Z4604 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1314 26),(R (R Z5426 u48 48) u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2178 u41 41),Z7112,(R Z2178 u41 41),(R Z2178 u41 41)⟩,Z3337⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z4846,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R Z1518 u125 125),Z5676,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7331 u16 16) u64 64) u80 80) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4030 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,Z5018,Z1076,Z1076⟩,⟨Z1850,(R Z5854 u48 48),Z1850,Z1850⟩,⟨Z2757,Z7504,Z2757,Z2757⟩⟩,⟨⟨Z305,(R (R Z4402 u48 48) u87 87),Z305,Z305⟩,⟨Z1204,Z5281,Z1204,Z1204⟩,⟨Z2034,(R (R Z6929 u16 16) u80 80),Z2034,Z2034⟩,⟨(R u126 Z2983 126),Z7703,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u78 Z503 78),Z4739,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1383 u28 28),Z5474,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z7175 u16 16) u80 80),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,Z3433⟩,⟨⟨Z830,(R Z4871 u48 48),Z830,Z830⟩,⟨Z1573,Z5719,Z1573,Z1573⟩,⟨(R u49 Z2532 49),(R (R Z7362 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z953,Z4930,Z953,Z953⟩,⟨(R Z1619 u87 87),Z5754,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2616 113),(R (R (R (R Z7397 u16 16) u64 64) u80 80) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z182,Z4110,Z182,Z182⟩,⟨Z1109,(R Z5048 u48 48),Z1109,Z1109⟩,⟨Z1887,Z6786,Z1887,Z1887⟩,⟨(R u127 Z2818 127),(R (R Z7577 u64 64) u128 128),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z351 u87 87),Z4524,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1238,Z5319,Z1238,Z1238⟩,⟨Z2077,Z6984,Z2077,Z2077⟩,⟨(R Z3073 u64 64),(R (R Z7793 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4779 u48 48),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1457 92),(R Z5543 u87 87),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u107 Z2274 107),(R (R Z7286 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,(R Z4970 u87 87),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5776,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2663,Z7429,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z227 65),(R Z4234 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,(R (R Z5230 u48 48) u87 87),Z1133,Z1133⟩,⟨Z1965,(R (R Z6838 u64 64) u128 128),Z1965,Z1965⟩,⟨(R Z2861 u64 64),Z7619,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z382,Z4566,Z382,Z382⟩,⟨(R u26 Z1255 26),(R Z5385 u48 48),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2093,Z7047,Z2093,Z2093⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4816 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1490,Z5655,Z1490,Z1490⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R Z7309 u16 16) u80 80),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1030 92),Z5004,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1781,(R Z5823 u48 48),Z1781,Z1781⟩,⟨(R u49 Z2682 49),Z7468,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z282 78),Z4334,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1159,Z5265,Z1159,Z1159⟩,⟨(R Z1994 u110 110),(R (R Z6885 u16 16) u80 80),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2889,Z7674,Z2889,Z2889⟩⟩,⟨⟨(R u65 Z449 65),Z4636,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1324 26),(R Z5449 u48 48),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2197,Z7138,Z2197,Z2197⟩,Z3359⟩,⟨⟨Z724,Z4853,Z724,Z724⟩,⟨(R u26 Z1524 26),Z5684,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2517 113),(R (R Z7336 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩⟩,⟨⟨⟨Z152,Z4054,Z152,Z152⟩,⟨Z1093,(R Z5024 u48 48),Z1093,Z1093⟩,⟨Z1859,(R (R Z6730 u64 64) u128 128),Z1859,Z1859⟩,⟨(R u126 Z2769 126),Z7513,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z316,(R Z4412 u87 87),Z316,Z316⟩,⟨Z1208,(R Z5287 u48 48),Z1208,Z1208⟩,⟨(R Z2044 u111 111),Z6935,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2999,Z7708,Z2999,Z2999⟩⟩,⟨⟨(R u43 Z522 43),Z4743,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1389 92),(R Z5483 u48 48),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2238 107),(R (R Z7183 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4879,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,Z5725,Z1578,Z1578⟩,⟨(R u113 Z2552 113),(R (R Z7366 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z983 u87 87),Z4934,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5758,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨Z2633,Z7402,Z2633,Z2633⟩⟩,⟨⟨Z187,(R Z4198 u87 87),Z187,Z187⟩,⟨Z1113,Z5212,Z1113,Z1113⟩,⟨(R u45 Z1892 45),Z6795,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2836 u87 87),Z7584,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z356,(R Z4535 u48 48),Z356,Z356⟩,⟨Z1242,(R Z5328 u87 87),Z1242,Z1242⟩,⟨Z2081,Z7004,Z2081,Z2081⟩,⟨(R (R Z3078 u28 28) u64 64),Z7823,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4794 u48 48),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 (R Z1461 u90 90) 92),(R Z5548 u87 87),(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u107 Z2278 107),(R (R Z7294 u16 16) u80 80),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1011 u28 28),(R (R Z4974 u48 48) u87 87),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1743,Z5789,Z1743,Z1743⟩,⟨Z2667,Z7436,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z237 65),Z4244,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1140,Z5248,Z1140,Z1140⟩,⟨Z1972,(R (R Z6855 u64 64) u128 128),Z1972,Z1972⟩,⟨(R Z2866 u64 64),Z7635,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z391,Z4574,Z391,Z391⟩,⟨Z1293,(R Z5408 u48 48),Z1293,Z1293⟩,⟨Z2098,(R (R (R (R Z7067 u16 16) u64 64) u80 80) u128 128),Z2098,Z2098⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u109 Z659 109),(R (R Z4821 u48 48) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1497,Z5663,Z1497,Z1497⟩,⟨(R u49 Z2505 49),(R (R Z7320 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4012,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1034,Z5008,Z1034,Z1034⟩,⟨Z1807,(R Z5829 u48 48),Z1807,Z1807⟩,⟨(R u113 Z2713 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z287 78),Z4354,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1163,Z5271,Z1163,Z1163⟩,⟨(R Z2018 u47 47),(R (R Z6919 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u113 Z2921 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4676 u48 48),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R u26 Z1328 26) u28 28),Z5464,(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R (R Z2204 u105 105) u110 110),(R (R Z7151 u64 64) u128 128),(R (R Z2204 u105 105) u110 110),(R (R Z2204 u105 105) u110 110)⟩,Z3388⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4859,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u126 Z1549 126),(R Z5698 u48 48),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u49 Z2523 49),(R (R Z7340 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3639⟩⟩,⟨⟨⟨Z161,Z4082,Z161,Z161⟩,⟨Z1097,Z5030,Z1097,Z1097⟩,⟨Z1867,(R (R Z6763 u64 64) u128 128),Z1867,Z1867⟩,⟨(R u126 Z2774 126),(R (R Z7538 u64 64) u128 128),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z323,Z4478,Z323,Z323⟩,⟨Z1212,(R Z5293 u48 48),Z1212,Z1212⟩,⟨Z2049,(R (R Z6958 u64 64) u128 128),Z2049,Z2049⟩,⟨(R u43 Z3015 43),(R (R Z7726 u64 64) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z542 107),Z4747,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1393 92),(R Z5500 u48 48),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2242,Z7196,Z2242,Z2242⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4886,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1586,Z5729,Z1586,Z1586⟩,⟨(R u113 Z2556 113),(R (R Z7377 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z988 u87 87),Z4956,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u92 Z1652 92),Z5764,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨Z2647,Z7412,Z2647,Z2647⟩⟩,⟨⟨Z192,Z4210,Z192,Z192⟩,⟨Z1124,(R Z5217 u48 48),Z1124,Z1124⟩,⟨(R u109 Z1931 109),Z6811,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2844,Z7600,Z2844,Z2844⟩⟩,⟨⟨Z365,Z4542,Z365,Z365⟩,⟨Z1246,(R (R Z5335 u48 48) u87 87),Z1246,Z1246⟩,⟨Z2085,(R (R Z7015 u64 64) u128 128),Z2085,Z2085⟩,⟨(R Z3099 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u92 Z607 92),Z4803,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1466,(R Z5560 u87 87),Z1466,Z1466⟩,⟨(R u45 Z2301 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1022,Z4992,Z1022,Z1022⟩,⟨Z1769,Z5798,Z1769,Z1769⟩,⟨Z2672,(R (R Z7443 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z263,(R Z4294 u48 48),Z263,Z263⟩,⟨Z1145,(R Z5253 u48 48),Z1145,Z1145⟩,⟨Z1979,Z6864,Z1979,Z1979⟩,⟨Z2872,Z7653,Z2872,Z2872⟩⟩,⟨⟨(R Z401 u80 80),Z4592,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1305 u90 90),(R Z5422 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2155,(R (R Z7094 u64 64) u128 128),Z2155,Z2155⟩,Z3325⟩,⟨⟨(R u78 Z703 78),Z4839,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1514 u125 125),Z5668,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u113 Z2509 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4025,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1044,Z5014,Z1044,Z1044⟩,⟨(R u107 Z1828 107),(R Z5843 u48 48),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2726 113),Z7492,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4382 u87 87),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1173,Z5277,Z1173,Z1173⟩,⟨Z2025,(R (R Z6925 u16 16) u80 80),Z2025,Z2025⟩,⟨Z2946,(R (R Z7687 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z492 78),(R Z4700 u48 48),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1360,(R Z5468 u48 48),Z1360,Z1360⟩,⟨(R u43 Z2214 43),(R (R Z7166 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3397⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4863 u48 48),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u126 Z1560 126),Z5711,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u49 Z2527 49),(R (R Z7345 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3653⟩⟩,⟨⟨⟨Z173,Z4096,Z173,Z173⟩,⟨Z1101,Z5036,Z1101,Z1101⟩,⟨Z1875,(R (R Z6767 u16 16) u80 80),Z1875,Z1875⟩,⟨(R u126 Z2778 126),Z7567,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z333,(R Z4496 u48 48),Z333,Z333⟩,⟨Z1216,Z5299,Z1216,Z1216⟩,⟨Z2055,Z6963,Z2055,Z2055⟩,⟨(R u107 Z3033 107),Z7772,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4770 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1399,(R (R Z5527 u48 48) u87 87),Z1399,Z1399⟩,⟨(R u43 Z2250 43),(R (R Z7226 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3491⟩,⟨⟨Z906,(R Z4894 u48 48),Z906,Z906⟩,⟨(R u127 Z1602 127),Z5735,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u49 Z2588 49),(R (R (R (R Z7387 u16 16) u64 64) u80 80) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z934 u90 90),Z4927,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u127 Z1611 127),(R Z5744 u48 48),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u113 Z2612 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z178,(R Z4104 u48 48),Z178,Z178⟩,⟨Z1106,Z5043,Z1106,Z1106⟩,⟨Z1884,(R (R (R (R Z6778 u16 16) u64 64) u80 80) u128 128),Z1884,Z1884⟩,⟨Z2791,Z7574,Z2791,Z2791⟩⟩,⟨⟨Z348,Z4514,Z348,Z348⟩,⟨Z1221,Z5316,Z1221,Z1221⟩,⟨Z2065,Z6978,Z2065,Z2065⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7782,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z559,Z4776,Z559,Z559⟩,⟨(R u92 Z1448 92),(R Z5538 u87 87),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u107 Z2271 107),(R (R Z7247 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,(R Z4967 u87 87),Z995,Z995⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5771,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2660,Z7419,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z4222,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1130,(R Z5225 u87 87),Z1130,Z1130⟩,⟨Z1959,Z6824,Z1959,Z1959⟩,⟨Z2853,Z7613,Z2853,Z2853⟩⟩,⟨⟨(R Z378 u16 16),Z4560,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1252 u87 87),Z5376,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2090,(R (R Z7033 u64 64) u128 128),Z2090,Z2090⟩,(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨(R u45 Z633 45),Z4809,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1487,(R (R Z5578 u48 48) u87 87),Z1487,Z1487⟩,⟨(R (R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111) u125 125),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R (R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111) u125 125),(R (R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111) u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,Z4999,Z1027,Z1027⟩,⟨Z1778,(R Z5808 u48 48),Z1778,Z1778⟩,⟨Z2678,Z7459,Z2678,Z2678⟩⟩,⟨⟨Z276,Z4326,Z276,Z276⟩,⟨Z1151,Z5262,Z1151,Z1151⟩,⟨(R Z1990 u110 110),(R (R Z6877 u64 64) u128 128),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2882,Z7667,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z434 65),Z4612,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1315 26),(R Z5427 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2179 u41 41),(R (R Z7117 u64 64) u128 128),(R Z2179 u41 41),(R Z2179 u41 41)⟩,Z3351⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u110 110),Z4849,(R (R (R u78 Z721 78) u80 80) u110 110),(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨Z1519,Z5681,Z1519,Z1519⟩,⟨(R u113 Z2514 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4032 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1089 u87 87),Z5021,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1853,Z5857,Z1853,Z1853⟩,⟨(R u126 Z2762 126),Z7507,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z308,(R (R Z4404 u48 48) u87 87),Z308,Z308⟩,⟨Z1205,Z5282,Z1205,Z1205⟩,⟨Z2038,(R (R (R (R Z6931 u16 16) u64 64) u80 80) u128 128),Z2038,Z2038⟩,⟨(R u126 Z2984 126),(R (R Z7704 u64 64) u128 128),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z509 u90 90),Z4740,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1385 u28 28),(R Z5476 u48 48),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2228 107),(R (R Z7176 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4872,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1574,(R Z5720 u48 48),Z1574,Z1574⟩,⟨(R u113 Z2549 113),(R (R Z7363 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z959,Z4931,Z959,Z959⟩,⟨Z1625,Z5755,Z1625,Z1625⟩,⟨(R u113 Z2617 113),Z7398,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z184,Z4112,Z184,Z184⟩,⟨Z1110,Z5051,Z1110,Z1110⟩,⟨Z1888,Z6788,Z1888,Z1888⟩,⟨(R u127 Z2821 127),Z7579,(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z352 u87 87),Z4528,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1239,Z5321,Z1239,Z1239⟩,⟨Z2078,(R (R Z6991 u64 64) u128 128),Z2078,Z2078⟩,⟨(R (R Z3074 u28 28) u64 64),Z7798,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4780,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1458 92),(R Z5544 u87 87),(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨(R u107 Z2275 107),(R (R Z7289 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,(R Z4971 u87 87),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5779 u48 48),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2664,Z7430,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z231 65),(R Z4236 u48 48),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1134,(R Z5231 u87 87),Z1134,Z1134⟩,⟨Z1967,Z6849,Z1967,Z1967⟩,⟨Z2863,(R (R Z7626 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨Z383,Z4568,Z383,Z383⟩,⟨(R u26 Z1261 26),(R Z5392 u48 48),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2094,(R (R Z7053 u16 16) u80 80),Z2094,Z2094⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4817 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1493,(R Z5658 u48 48),Z1493,Z1493⟩,⟨(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),(R (R Z7315 u16 16) u80 80),(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,Z5005,Z1031,Z1031⟩,⟨Z1782,Z5824,Z1782,Z1782⟩,⟨(R u49 Z2688 49),Z7469,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z284 78),Z4338,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1160,Z5268,Z1160,Z1160⟩,⟨(R Z1995 u110 110),(R (R Z6916 u64 64) u128 128),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R Z2890 u128 128),Z7675,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z455 u105 105),(R Z4656 u48 48),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u26 Z1325 26),Z5455,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2201,Z7139,Z2201,Z2201⟩,Z3372⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4854 u48 48),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u26 Z1530 26),(R Z5688 u48 48),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2518 113),(R (R Z7337 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3632⟩⟩,⟨⟨⟨Z158,Z4056,Z158,Z158⟩,⟨(R Z1094 u87 87),Z5025,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1862,(R (R Z6732 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u126 Z2771 126),Z7514,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z317,Z4470,Z317,Z317⟩,⟨Z1209,Z5288,Z1209,Z1209⟩,⟨(R Z2046 u111 111),Z6937,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u43 Z3002 43),(R (R Z7711 u64 64) u128 128),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u43 Z530 43),Z4744,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u92 Z1390 92),(R Z5489 u48 48),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2239 107),(R (R (R (R Z7187 u16 16) u64 64) u80 80) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4883,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1580,Z5726,Z1580,Z1580⟩,⟨(R u113 Z2553 113),(R (R Z7368 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z984 u87 87),Z4937,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5761,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2639,Z7406,Z2639,Z2639⟩⟩,⟨⟨Z188,(R Z4200 u87 87),Z188,Z188⟩,⟨Z1114,Z5213,Z1114,Z1114⟩,⟨(R u109 Z1918 109),Z6801,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2840,(R (R Z7587 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z357,(R Z4536 u48 48),Z357,Z357⟩,⟨Z1243,(R Z5330 u87 87),Z1243,Z1243⟩,⟨Z2082,Z7005,Z2082,Z2082⟩,⟨(R u92 Z3082 92),(R (R Z7826 u64 64) u128 128),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u92 Z594 92),Z4795,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 (R Z1462 u90 90) 92),(R Z5552 u87 87),(R u92 (R Z1462 u90 90) 92),(R u92 (R Z1462 u90 90) 92)⟩,⟨Z2294,(R (R Z7295 u16 16) u80 80),Z2294,Z2294⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1017 92),(R Z4975 u87 87),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1754,(R Z5791 u48 48),Z1754,Z1754⟩,⟨Z2669,Z7438,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z239 65),(R Z4258 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1142,Z5249,Z1142,Z1142⟩,⟨Z1973,Z6856,Z1973,Z1973⟩,⟨Z2867,Z7637,Z2867,Z2867⟩⟩,⟨⟨Z392,Z4576,Z392,Z392⟩,⟨(R Z1301 u90 90),(R Z5409 u48 48),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2099,Z7073,Z2099,Z2099⟩,Z3317⟩,⟨⟨(R u109 Z660 109),(R Z4822 u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1498,Z5664,Z1498,Z1498⟩,⟨(R u113 Z2506 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4016,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1035 92),Z5009,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u107 Z1815 107),Z5832,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2714 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z288 78),Z4358,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1164,(R Z5272 u48 48),Z1164,Z1164⟩,⟨(R Z2020 u47 47),(R (R Z6920 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u113 Z2928 113),Z7682,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4694 u48 48),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R u26 Z1329 26) u28 28),Z5465,(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R (R Z2206 u105 105) u110 110),Z7152,(R (R Z2206 u105 105) u110 110),(R (R Z2206 u105 105) u110 110)⟩,Z3392⟩,⟨⟨(R Z750 u47 47),Z4860,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u78 Z1553 78),(R Z5699 u48 48),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2524 49),(R (R Z7341 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3641⟩⟩,⟨⟨⟨Z164,Z4084,Z164,Z164⟩,⟨Z1098,(R Z5031 u48 48),Z1098,Z1098⟩,⟨Z1870,(R (R Z6764 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u126 Z2775 126),Z7541,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z328,Z4484,Z328,Z328⟩,⟨Z1213,Z5294,Z1213,Z1213⟩,⟨Z2050,Z6959,Z2050,Z2050⟩,⟨(R u43 Z3019 43),(R (R Z7729 u64 64) u128 128),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u107 Z545 107),Z4748,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1394 92),(R Z5521 u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2244 43),Z7200,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3467⟩,⟨⟨Z883,(R Z4889 u48 48),Z883,Z883⟩,⟨Z1589,Z5732,Z1589,Z1589⟩,⟨(R u113 Z2557 113),(R (R Z7378 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z4957,Z989,Z989⟩,⟨Z1653,Z5765,Z1653,Z1653⟩,⟨Z2648,Z7414,Z2648,Z2648⟩⟩,⟨⟨Z193,Z4212,Z193,Z193⟩,⟨Z1125,Z5218,Z1125,Z1125⟩,⟨Z1939,Z6812,Z1939,Z1939⟩,⟨Z2846,Z7601,Z2846,Z2846⟩⟩,⟨⟨Z366,Z4544,Z366,Z366⟩,⟨Z1247,(R Z5358 u48 48),Z1247,Z1247⟩,⟨Z2086,(R (R Z7021 u64 64) u128 128),Z2086,Z2086⟩,⟨(R u126 Z3202 126),Z7837,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u92 Z611 92),Z4804,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1467,(R (R Z5561 u48 48) u87 87),Z1467,Z1467⟩,⟨(R u45 Z2309 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1023 92),Z4993,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1771,Z5799,Z1771,Z1771⟩,⟨Z2673,Z7453,Z2673,Z2673⟩⟩,⟨⟨(R Z268 u14 14),(R Z4296 u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1146,Z5254,Z1146,Z1146⟩,⟨Z1981,Z6865,Z1981,Z1981⟩,⟨Z2873,Z7654,Z2873,Z2873⟩⟩,⟨⟨(R Z403 u80 80),Z4594,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1306,(R Z5423 u87 87),Z1306,Z1306⟩,⟨Z2175,Z7095,Z2175,Z2175⟩,Z3327⟩,⟨⟨(R u78 Z705 78),Z4843,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R Z1515 u125 125),Z5669,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u113 Z2510 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4026,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1045,Z5015,Z1045,Z1045⟩,⟨Z1833,(R Z5844 u48 48),Z1833,Z1833⟩,⟨Z2734,(R (R Z7500 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z293 78),(R Z4388 u87 87),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1201,Z5278,Z1201,Z1201⟩,⟨Z2026,(R (R Z6926 u16 16) u80 80),Z2026,Z2026⟩,⟨(R u26 Z2962 26),Z7697,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u78 Z496 78),Z4712,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1371,Z5469,Z1371,Z1371⟩,⟨(R u43 Z2222 43),(R (R Z7171 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3399⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4864,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u126 (R u78 Z1561 78) 126),(R Z5712 u48 48),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u49 Z2528 49),(R (R Z7348 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3654⟩⟩,⟨⟨⟨Z174,Z4100,Z174,Z174⟩,⟨Z1102,(R Z5037 u48 48),Z1102,Z1102⟩,⟨Z1876,(R (R Z6768 u16 16) u80 80),Z1876,Z1876⟩,⟨Z2779,Z7569,Z2779,Z2779⟩⟩,⟨⟨Z335,Z4498,Z335,Z335⟩,⟨Z1217,Z5300,Z1217,Z1217⟩,⟨Z2056,Z6965,Z2056,Z2056⟩,⟨(R u107 Z3035 107),(R (R Z7775 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4772,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,(R Z5532 u87 87),Z1412,Z1412⟩,⟨(R u43 Z2251 43),(R (R Z7237 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3495⟩,⟨⟨(R Z930 u90 90),(R Z4895 u48 48),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1604,(R Z5738 u48 48),Z1604,Z1604⟩,⟨(R u113 Z2602 113),(R (R Z7388 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,Z4928,Z936,Z936⟩,⟨(R u127 Z1614 127),Z5747,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u113 Z2613 113),(R (R (R (R Z7394 u16 16) u64 64) u80 80) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z179,Z4106,Z179,Z179⟩,⟨Z1107,Z5044,Z1107,Z1107⟩,⟨Z1885,Z6779,Z1885,Z1885⟩,⟨Z2797,Z7575,Z2797,Z2797⟩⟩,⟨⟨(R Z349 u87 87),Z4518,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1226,Z5317,Z1226,Z1226⟩,⟨Z2068,(R (R Z6981 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u107 Z3045 107),Z7783,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z565,Z4777,Z565,Z565⟩,⟨(R u92 Z1449 92),(R Z5539 u87 87),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u107 Z2272 107),Z7259,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z996,(R Z4968 u87 87),Z996,Z996⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5774 u48 48),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2661,(R (R Z7422 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z225 65),Z4224,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1131,(R Z5227 u87 87),Z1131,Z1131⟩,⟨Z1962,(R (R Z6828 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2856,(R (R Z7617 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z379 u16 16),Z4562,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1253,(R Z5377 u48 48),Z1253,Z1253⟩,⟨Z2091,(R (R Z7036 u64 64) u128 128),Z2091,Z2091⟩,(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩,⟨⟨(R u45 Z634 45),(R Z4814 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1488,(R Z5581 u87 87),Z1488,Z1488⟩,⟨(R u45 Z2334 45),(R (R Z7307 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1028,Z5002,Z1028,Z1028⟩,⟨Z1779,Z5811,Z1779,Z1779⟩,⟨Z2679,(R (R Z7460 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z277,Z4328,Z277,Z277⟩,⟨Z1153,(R Z5263 u48 48),Z1153,Z1153⟩,⟨(R Z1991 u110 110),(R (R Z6883 u64 64) u128 128),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2885,(R (R Z7672 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z440 65),(R Z4630 u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1316 26),(R Z5428 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2195,Z7122,Z2195,Z2195⟩,Z3353⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4850,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R u26 Z1520 26),(R Z5682 u48 48),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2515 113),(R (R Z7334 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3618⟩⟩,⟨⟨⟨Z139,Z4036,Z139,Z139⟩,⟨(R Z1090 u87 87),Z5022,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1856,(R Z5863 u48 48),Z1856,Z1856⟩,⟨Z2764,Z7509,Z2764,Z2764⟩⟩,⟨⟨Z309,(R Z4408 u87 87),Z309,Z309⟩,⟨Z1206,Z5285,Z1206,Z1206⟩,⟨Z2041,Z6933,Z2041,Z2041⟩,⟨(R u126 Z2989 126),Z7705,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z512,Z4741,Z512,Z512⟩,⟨(R u92 Z1387 92),Z5477,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2229 107),(R (R Z7177 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3436⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4877,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1575,Z5721,Z1575,Z1575⟩,⟨(R u113 Z2550 113),(R (R Z7364 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,(R Z4932 u48 48),Z960,Z960⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5756 u48 48),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2626,Z7399,Z2626,Z2626⟩⟩,⟨⟨Z185,Z4194,Z185,Z185⟩,⟨Z1111,Z5193,Z1111,Z1111⟩,⟨Z1889,(R (R Z6792 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u127 Z2827 127),Z7580,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z353,(R Z4533 u48 48),Z353,Z353⟩,⟨Z1240,(R Z5322 u48 48),Z1240,Z1240⟩,⟨Z2079,Z7001,Z2079,Z2079⟩,⟨(R (R Z3075 u28 28) u64 64),Z7819,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z589 u28 28),Z4781,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1459 92),(R Z5545 u87 87),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u107 Z2276 107),(R (R Z7292 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R Z4972 u87 87),Z1005,Z1005⟩,⟨Z1731,(R Z5780 u48 48),Z1731,Z1731⟩,⟨Z2665,(R (R Z7433 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z4238,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1137,(R Z5232 u87 87),Z1137,Z1137⟩,⟨Z1968,Z6850,Z1968,Z1968⟩,⟨(R Z2864 u64 64),(R (R Z7629 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z385,(R Z4570 u48 48),Z385,Z385⟩,⟨Z1270,(R Z5398 u48 48),Z1270,Z1270⟩,⟨Z2095,(R (R Z7056 u16 16) u80 80),Z2095,Z2095⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4818 u87 87),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1494,Z5659,Z1494,Z1494⟩,⟨(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(R (R Z7318 u16 16) u80 80),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128)⟩,Z3575⟩⟩,⟨⟨⟨Z87,Z4008,Z87,Z87⟩,⟨(R u92 Z1032 92),Z5006,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1784,Z5825,Z1784,Z1784⟩,⟨(R u49 Z2694 49),Z7474,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z285,(R Z4350 u48 48),Z285,Z285⟩,⟨Z1161,Z5269,Z1161,Z1161⟩,⟨Z2006,(R (R Z6917 u16 16) u80 80),Z2006,Z2006⟩,⟨(R Z2891 u128 128),Z7678,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z459,Z4664,Z459,Z459⟩,⟨(R u26 Z1326 26),(R Z5459 u48 48),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R (R Z2202 u105 105) u110 110),Z7146,(R (R Z2202 u105 105) u110 110),(R (R Z2202 u105 105) u110 110)⟩,Z3375⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4855,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5693 u48 48),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u113 Z2519 113),(R (R Z7338 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3633⟩⟩,⟨⟨⟨Z159,(R Z4068 u87 87),Z159,Z159⟩,⟨Z1095,Z5026,Z1095,Z1095⟩,⟨Z1863,Z6742,Z1863,Z1863⟩,⟨Z2772,Z7517,Z2772,Z2772⟩⟩,⟨⟨Z320,Z4472,Z320,Z320⟩,⟨Z1210,Z5289,Z1210,Z1210⟩,⟨(R Z2047 u111 111),Z6942,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u43 Z3007 43),(R (R Z7717 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4745,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1391 92),(R Z5494 u48 48),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2240 107),Z7191,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3463⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4884 u48 48),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1583,(R Z5727 u48 48),Z1583,Z1583⟩,⟨(R u113 Z2554 113),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z985 u87 87),(R Z4947 u48 48),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5762,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨Z2645,(R (R Z7410 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z189,Z4206,Z189,Z189⟩,⟨Z1115,Z5214,Z1115,Z1115⟩,⟨(R u109 Z1924 109),(R (R Z6805 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2841,Z7598,Z2841,Z2841⟩⟩,⟨⟨Z359,Z4538,Z359,Z359⟩,⟨Z1244,(R Z5332 u87 87),Z1244,Z1244⟩,⟨Z2083,(R (R Z7008 u64 64) u128 128),Z2083,Z2083⟩,⟨(R u92 Z3093 92),Z7833,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4799 u87 87),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R Z1463 u90 90) 92),(R (R Z5554 u48 48) u87 87),(R u92 (R Z1463 u90 90) 92),(R u92 (R Z1463 u90 90) 92)⟩,⟨(R u45 Z2299 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1020 92),(R Z4976 u87 87),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1755,Z5796,Z1755,Z1755⟩,⟨Z2670,Z7439,Z2670,Z2670⟩⟩,⟨⟨Z247,Z4266,Z247,Z247⟩,⟨Z1143,Z5250,Z1143,Z1143⟩,⟨Z1975,Z6858,Z1975,Z1975⟩,⟨Z2869,(R (R Z7642 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z395,Z4578,Z395,Z395⟩,⟨(R Z1302 u90 90),(R Z5420 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2100,Z7076,Z2100,Z2100⟩,Z3320⟩,⟨⟨(R u109 Z664 109),(R Z4823 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1500,Z5665,Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4018,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z5012,Z1038,Z1038⟩,⟨(R u107 Z1818 107),(R Z5838 u48 48),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2719 113),Z7489,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z289,(R Z4374 u87 87),Z289,Z289⟩,⟨Z1169,Z5273,Z1169,Z1169⟩,⟨(R Z2021 u47 47),(R (R Z6923 u16 16) u80 80),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u113 Z2934 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4696 u48 48),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R u26 Z1330 26) u28 28),Z5466,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u43 Z2212 43),Z7158,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3394⟩,⟨⟨Z767,Z4861,Z767,Z767⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5702,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u49 Z2525 49),(R (R (R (R Z7342 u16 16) u64 64) u80 80) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3649⟩⟩,⟨⟨⟨Z165,Z4088,Z165,Z165⟩,⟨Z1099,Z5032,Z1099,Z1099⟩,⟨Z1873,(R (R Z6765 u16 16) u80 80),Z1873,Z1873⟩,⟨Z2776,(R (R Z7545 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z330,Z4488,Z330,Z330⟩,⟨Z1214,Z5295,Z1214,Z1214⟩,⟨Z2052,Z6960,Z2052,Z2052⟩,⟨(R u107 Z3028 107),(R (R Z7731 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4768,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1395 92),(R Z5522 u87 87),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2245 43),(R (R Z7201 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3488⟩,⟨⟨(R u26 Z894 26),Z4890,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1599,(R Z5733 u48 48),Z1599,Z1599⟩,⟨(R u113 Z2558 113),(R (R (R (R Z7382 u16 16) u64 64) u80 80) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z990,(R Z4961 u48 48),Z990,Z990⟩,⟨(R u92 Z1656 92),Z5768,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨Z2651,Z7415,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z195 1),Z4214,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1126,Z5219,Z1126,Z1126⟩,⟨Z1943,Z6813,Z1943,Z1943⟩,⟨Z2847,(R (R Z7604 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z369,Z4554,Z369,Z369⟩,⟨(R Z1248 u87 87),Z5359,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2087,Z7023,Z2087,Z2087⟩,⟨(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),Z7843,(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z613 u80 80),Z4806,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1468,(R (R Z5567 u48 48) u87 87),Z1468,Z1468⟩,⟨(R u45 Z2310 45),(R (R Z7302 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1024 92),Z4994,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1772,(R Z5802 u48 48),Z1772,Z1772⟩,⟨Z2675,Z7455,Z2675,Z2675⟩⟩,⟨⟨(R Z271 u14 14),(R Z4314 u87 87),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1147,Z5258,Z1147,Z1147⟩,⟨Z1982,(R (R Z6868 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2876,Z7655,Z2876,Z2876⟩⟩,⟨⟨(R Z404 u80 80),Z4600,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1312 26),(R Z5424 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2176 u41 41),Z7109,(R Z2176 u41 41),(R Z2176 u41 41)⟩,Z3328⟩,⟨⟨(R u78 Z714 78),(R Z4844 u48 48),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R Z1516 u125 125),Z5673,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u113 Z2511 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4027,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,(R Z5016 u48 48),Z1065,Z1065⟩,⟨Z1837,Z5847,Z1837,Z1837⟩,⟨Z2746,Z7501,Z2746,Z2746⟩⟩,⟨⟨Z296,(R Z4392 u87 87),Z296,Z296⟩,⟨Z1202,Z5279,Z1202,Z1202⟩,⟨Z2028,(R (R Z6927 u16 16) u80 80),Z2028,Z2028⟩,⟨(R u126 Z2973 126),Z7699,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u78 Z498 78),Z4734,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1381 u28 28),Z5470,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2223 43),(R (R Z7173 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3412⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4865,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5714,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u49 Z2529 49),(R (R Z7351 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3656⟩⟩,⟨⟨⟨Z175,(R Z4101 u48 48),Z175,Z175⟩,⟨Z1103,Z5038,Z1103,Z1103⟩,⟨Z1879,(R (R Z6773 u16 16) u80 80),Z1879,Z1879⟩,⟨(R u126 Z2780 126),Z7570,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z341,Z4500,Z341,Z341⟩,⟨Z1218,(R Z5303 u48 48),Z1218,Z1218⟩,⟨Z2059,Z6967,Z2059,Z2059⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7776,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u107 Z556 107),Z4773,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1444 92),(R Z5533 u87 87),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u43 Z2252 43),Z7239,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3498⟩,⟨⟨(R Z931 u90 90),Z4898,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u127 Z1605 127),Z5739,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2603 113),(R (R Z7389 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z4929,Z941,Z941⟩,⟨(R u127 Z1617 127),Z5753,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2614 113),(R (R (R (R Z7396 u16 16) u64 64) u80 80) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z180,Z4108,Z180,Z180⟩,⟨Z1108,(R Z5047 u48 48),Z1108,Z1108⟩,⟨Z1886,Z6781,Z1886,Z1886⟩,⟨(R u127 Z2815 127),Z7576,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z350 u87 87),Z4520,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1227,Z5318,Z1227,Z1227⟩,⟨Z2076,Z6983,Z2076,Z2076⟩,⟨Z3052,(R (R Z7790 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4778,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1456 92),(R Z5542 u87 87),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2273 107),Z7263,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3510⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z999,(R Z4969 u87 87),Z999,Z999⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5775,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2662,Z7425,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z226 65),Z4228,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1132,(R Z5229 u87 87),Z1132,Z1132⟩,⟨Z1964,Z6834,Z1964,Z1964⟩,⟨Z2859,Z7618,Z2859,Z2859⟩⟩,⟨⟨Z380,Z4564,Z380,Z380⟩,⟨Z1254,Z5378,Z1254,Z1254⟩,⟨Z2092,Z7041,Z2092,Z2092⟩,(R u127 Z3255 127)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4815 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1489,Z5653,Z1489,Z1489⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R Z7308 u16 16) u80 80),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3996 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1029 92),Z5003,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1780,(R Z5818 u48 48),Z1780,Z1780⟩,⟨Z2680,(R (R Z7467 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z281 78),Z4332,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1154,Z5264,Z1154,Z1154⟩,⟨(R Z1993 u110 110),Z6884,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R Z2887 u128 128),Z7673,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4632 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1317 26),Z5444,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2196,(R (R Z7127 u64 64) u128 128),Z2196,Z2196⟩,Z3357⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),Z4851,(R (R (R u78 Z723 78) u80 80) u110 110),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨Z1521,Z5683,Z1521,Z1521⟩,⟨(R u113 Z2516 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3619⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,⟨(R Z1091 u87 87),Z5023,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1858,(R (R Z6715 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u126 Z2768 126),(R (R Z7511 u64 64) u128 128),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z310,(R Z4410 u87 87),Z310,Z310⟩,⟨Z1207,Z5286,Z1207,Z1207⟩,⟨(R Z2043 u111 111),Z6934,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2996 u90 90),Z7707,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u43 Z519 43),Z4742,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1388 92),Z5478,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2230 107),(R (R Z7179 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3437⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4878 u48 48),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1577,Z5722,Z1577,Z1577⟩,⟨(R u113 Z2551 113),(R (R Z7365 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,Z4933,Z972,Z972⟩,⟨(R (R Z1647 u28 28) u64 64),Z5757,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨Z2628,Z7400,Z2628,Z2628⟩⟩,⟨⟨Z186,Z4196,Z186,Z186⟩,⟨Z1112,(R Z5208 u87 87),Z1112,Z1112⟩,⟨Z1890,Z6794,Z1890,Z1890⟩,⟨(R u127 Z2830 127),Z7583,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z354,(R Z4534 u48 48),Z354,Z354⟩,⟨Z1241,Z5324,Z1241,Z1241⟩,⟨Z2080,Z7003,Z2080,Z2080⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7822 u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4789,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 (R Z1460 u90 90) 92),(R (R Z5546 u48 48) u87 87),(R u92 (R Z1460 u90 90) 92),(R u92 (R Z1460 u90 90) 92)⟩,⟨(R u107 Z2277 107),(R (R Z7293 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,(R Z4973 u87 87),Z1008,Z1008⟩,⟨Z1742,Z5783,Z1742,Z1742⟩,⟨Z2666,Z7435,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),Z4240,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1138,Z5247,Z1138,Z1138⟩,⟨Z1969,Z6851,Z1969,Z1969⟩,⟨(R Z2865 u64 64),(R (R Z7632 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z389,(R Z4572 u48 48),Z389,Z389⟩,⟨Z1292,(R Z5403 u48 48),Z1292,Z1292⟩,⟨Z2096,(R (R Z7060 u16 16) u80 80),Z2096,Z2096⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨(R u109 Z657 109),(R Z4820 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1495,Z5660,Z1495,Z1495⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R (R Z7319 u16 16) u64 64) u80 80) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4010,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1033 92),(R Z5007 u48 48),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u43 Z1789 43),(R Z5828 u48 48),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2708 113),Z7475,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z286,(R Z4352 u48 48),Z286,Z286⟩,⟨Z1162,Z5270,Z1162,Z1162⟩,⟨(R Z2017 u47 47),(R (R Z6918 u16 16) u80 80),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R Z2892 u128 128),Z7679,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4674 u48 48),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1327 26),Z5461,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R (R Z2203 u105 105) u110 110),Z7147,(R (R Z2203 u105 105) u110 110),(R (R Z2203 u105 105) u110 110)⟩,Z3378⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4856,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u78 Z1548 78),Z5694,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2521 113),(R (R Z7339 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3635⟩⟩,⟨⟨⟨Z160,Z4080,Z160,Z160⟩,⟨Z1096,Z5029,Z1096,Z1096⟩,⟨Z1864,(R (R Z6747 u64 64) u128 128),Z1864,Z1864⟩,⟨Z2773,(R (R Z7521 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z321,Z4474,Z321,Z321⟩,⟨Z1211,Z5292,Z1211,Z1211⟩,⟨(R Z2048 u111 111),(R (R Z6945 u64 64) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u43 Z3009 43),(R (R Z7722 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4746 u48 48),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1392 92),(R Z5499 u48 48),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z7193,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4885,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1584,Z5728,Z1584,Z1584⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7376 u16 16) u64 64) u80 80) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,(R Z4952 u87 87),Z986,Z986⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5763 u48 48),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨Z2646,Z7411,Z2646,Z2646⟩⟩,⟨⟨Z190,Z4208,Z190,Z190⟩,⟨Z1117,Z5215,Z1117,Z1117⟩,⟨(R u109 Z1925 109),Z6806,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2843,Z7599,Z2843,Z2843⟩⟩,⟨⟨Z360,Z4540,Z360,Z360⟩,⟨Z1245,(R Z5334 u87 87),Z1245,Z1245⟩,⟨Z2084,Z7010,Z2084,Z2084⟩,⟨(R u92 Z3094 92),Z7834,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u92 Z605 92),Z4802,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 (R Z1465 u90 90) 92),(R Z5555 u87 87),(R u92 (R Z1465 u90 90) 92),(R u92 (R Z1465 u90 90) 92)⟩,⟨(R u45 Z2300 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1021,Z4991,Z1021,Z1021⟩,⟨Z1768,(R Z5797 u48 48),Z1768,Z1768⟩,⟨Z2671,Z7442,Z2671,Z2671⟩⟩,⟨⟨Z260,Z4270,Z260,Z260⟩,⟨Z1144,Z5252,Z1144,Z1144⟩,⟨Z1976,(R (R Z6862 u64 64) u128 128),Z1976,Z1976⟩,⟨Z2870,Z7652,Z2870,Z2870⟩⟩,⟨⟨(R Z400 u80 80),Z4580,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1304 u90 90),(R Z5421 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2101,Z7083,Z2101,Z2101⟩,Z3322⟩,⟨⟨(R u78 Z702 78),Z4838,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1506,(R Z5667 u48 48),Z1506,Z1506⟩,⟨(R u113 Z2508 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,Z5013,Z1042,Z1042⟩,⟨(R u107 Z1819 107),Z5839,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2720 113),Z7490,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4378 u87 87),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1172,Z5274,Z1172,Z1172⟩,⟨(R Z2022 u47 47),(R (R Z6924 u16 16) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R (R Z2942 u105 105) u125 125),(R (R Z7686 u64 64) u128 128),(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨Z489,(R Z4698 u48 48),Z489,Z489⟩,⟨(R (R u26 Z1333 26) u28 28),Z5467,(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u43 Z2213 43),Z7161,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3395⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4862,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u78 Z1559 78),Z5709,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2526 49),(R (R Z7344 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3652⟩⟩,⟨⟨⟨Z172,Z4092,Z172,Z172⟩,⟨Z1100,Z5033,Z1100,Z1100⟩,⟨Z1874,(R (R Z6766 u16 16) u80 80),Z1874,Z1874⟩,⟨(R u126 Z2777 126),(R (R Z7560 u64 64) u128 128),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z331,(R Z4494 u48 48),Z331,Z331⟩,⟨Z1215,(R Z5298 u48 48),Z1215,Z1215⟩,⟨Z2053,Z6962,Z2053,Z2053⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R Z7732 u64 64) u128 128),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u107 Z548 107),Z4769,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1398,(R Z5524 u87 87),Z1398,Z1398⟩,⟨(R u43 Z2246 43),Z7204,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3489⟩,⟨⟨(R u26 Z900 26),Z4891,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1601,Z5734,Z1601,Z1601⟩,⟨(R u49 Z2579 49),(R (R Z7383 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,Z4962,Z992,Z992⟩,⟨(R u92 Z1662 92),(R Z5769 u48 48),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨Z2652,Z7417,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),Z4216,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1127,(R Z5223 u87 87),Z1127,Z1127⟩,⟨Z1949,(R (R Z6817 u64 64) u128 128),Z1949,Z1949⟩,⟨Z2850,(R (R Z7611 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z372,Z4556,Z372,Z372⟩,⟨(R Z1249 u87 87),(R Z5368 u48 48),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2088,(R (R Z7026 u64 64) u128 128),Z2088,Z2088⟩,⟨(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R Z7851 u64 64) u128 128),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z618,Z4807,Z618,Z618⟩,⟨Z1471,(R (R Z5572 u48 48) u87 87),Z1471,Z1471⟩,⟨(R u45 Z2311 45),(R (R Z7303 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3974,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R Z4997 u48 48),Z1025,Z1025⟩,⟨Z1774,Z5803,Z1774,Z1774⟩,⟨Z2676,Z7456,Z2676,Z2676⟩⟩,⟨⟨(R Z273 u14 14),Z4322,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1149,Z5260,Z1149,Z1149⟩,⟨Z1985,Z6870,Z1985,Z1985⟩,⟨Z2878,Z7656,Z2878,Z2878⟩⟩,⟨⟨(R Z405 u80 80),(R Z4602 u48 48),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u26 Z1313 26),(R Z5425 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2177 u41 41),Z7110,(R Z2177 u41 41),(R Z2177 u41 41)⟩,Z3335⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z4845,(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R Z1517 u125 125),(R Z5675 u48 48),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u113 Z2512 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1067,Z5017,Z1067,Z1067⟩,⟨Z1849,(R Z5853 u48 48),Z1849,Z1849⟩,⟨Z2750,Z7503,Z2750,Z2750⟩⟩,⟨⟨Z300,(R Z4400 u87 87),Z300,Z300⟩,⟨Z1203,(R Z5280 u48 48),Z1203,Z1203⟩,⟨Z2032,(R (R Z6928 u16 16) u80 80),Z2032,Z2032⟩,⟨(R u126 Z2978 126),Z7700,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z500,(R Z4737 u87 87),Z500,Z500⟩,⟨(R Z1382 u28 28),Z5473,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2224 43),(R (R Z7174 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3432⟩,⟨⟨(R Z776 u111 111),Z4869,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1572,Z5717,Z1572,Z1572⟩,⟨(R u49 Z2530 49),(R (R (R (R Z7352 u16 16) u64 64) u80 80) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3671⟩⟩,⟨⟨⟨Z176,(R Z4102 u48 48),Z176,Z176⟩,⟨Z1104,Z5039,Z1104,Z1104⟩,⟨Z1881,(R (R Z6774 u16 16) u80 80),Z1881,Z1881⟩,⟨Z2783,Z7571,Z2783,Z2783⟩⟩,⟨⟨Z344,Z4502,Z344,Z344⟩,⟨Z1219,(R Z5304 u48 48),Z1219,Z1219⟩,⟨Z2061,(R (R Z6970 u64 64) u128 128),Z2061,Z2061⟩,⟨(R u107 Z3041 107),Z7777,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4774,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1445 92),(R Z5534 u87 87),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2269 107),Z7242,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3500⟩,⟨⟨Z932,(R Z4923 u87 87),Z932,Z932⟩,⟨(R u127 Z1608 127),Z5740,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2604 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26944 ok26944)
