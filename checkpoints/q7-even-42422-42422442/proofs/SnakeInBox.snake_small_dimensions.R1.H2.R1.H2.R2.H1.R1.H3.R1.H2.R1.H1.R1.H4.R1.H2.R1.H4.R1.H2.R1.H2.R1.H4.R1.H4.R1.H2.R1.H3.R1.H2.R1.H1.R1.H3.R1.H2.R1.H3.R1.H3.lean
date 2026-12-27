import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s15268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144030862041055276) (lf 57349) (lf 57349)) (lf 26941189349391) (lf 16443547845) (lf 116559171977244)) (node (node (lf 110512261243017) (lf 9371954905720602493000) (lf 110512261243017) (lf 110512261243017)) (lf 35738356244511) (lf 13724918087124272316500) (lf 79169132396560)) (node (node (lf 10268876933) (lf 801728703997820940) (lf 10268876933) (lf 10268876933)) (lf 8781650092566125297806) (lf 3318163) (lf 9371765728147973521432)) (node (node (lf 1368227) (lf 855775199403425830) (lf 1368227) (lf 1368227)) (lf 761939) (lf 3342661) (lf 1144001175226941470))) (node (node (node (lf 1597579) (lf 136347495432238) (lf 1597579) (lf 1597579)) (lf 35737416605713) (lf 108807751456828358694338600) (lf 1144006675268616232)) (node (node (lf 79174300680324) (lf 1004407179904008204) (lf 79174300680324) (lf 79174300680324)) (lf 140200551833759) (lf 8523800679) (lf 1008885487811018768)) (node (node (lf 12282224791) (lf 792710503989641228) (lf 12282224791) (lf 12282224791)) (lf 1745107) (lf 3375389) (lf 136347495268380)) (node (node (lf 1035927981128999074) (lf 882802294725836848) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 9224371956932425629850) (lf 3473761) (lf 9150404808059149271080))) (node (node (node (lf 10000375941) (lf 1144014369366425654) (lf 10000375941) (lf 10000375941)) (lf 2007189) (lf 16846282987) (lf 139648916504622)) (node (node (lf 927828394321764486) (lf 720654014831771656) (lf 927828394321764486) (lf 927828394321764486)) (lf 11953940565910645915652) (lf 136905708437720) (lf 139647641436176)) (node (node (lf 10671579283) (lf 8781505941087655018510) (lf 10671579283) (lf 10671579283)) (lf 103367511432038938879508502) (lf 3211559) (lf 136347495432220)) (node (node (lf 128104447402149) (lf 1062957274937262148) (lf 128104447402149) (lf 128104447402149)) (lf 12986944728738600517712) (lf 3277173) (lf 123151745138732))) (node (node (node (lf 22541666230281) (lf 16643981370) (lf 22541666230281) (lf 22541666230281)) (lf 35737953558553) (lf 16040960209) (lf 13826023502)) (node (node (lf 97317584773261) (lf 7674611221371986198536) (lf 97317584773261) (lf 97317584773261)) (lf 114912455598217) (lf 2089087) (lf 83565971079192)) (node (node (lf 8191210140627843104910) (lf 792714902036152340) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 6510288969) (lf 3424567) (lf 1116979577059901470)) (node (node (lf 128654337392778) (lf 7010555472807673069606) (lf 128654337392778) (lf 128654337392778)) (lf 8929278100447367282850) (lf 878288798956634136) (lf 927851479636181036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059450884142) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 25841409253391) (lf 7449944167) (lf 89620801339422)) (node (node (lf 7379454317793767399556) (lf 139651802185806) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 69823350956087) (lf 16443662549) (lf 711647909854298128)) (node (node (lf 954846693886673028) (lf 1044923083876270092) (lf 954846693886673028) (lf 954846693886673028)) (lf 53331750412361) (lf 3326217) (lf 10201071640)) (node (node (lf 10773348921001831055364) (lf 1098969579281874982) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 680011) (lf 3408207) (lf 139648580960286))) (node (node (node (lf 1089541) (lf 16643981358) (lf 1089541) (lf 1089541)) (lf 1466419) (lf 15638257865) (lf 1597484)) (node (node (lf 1171471) (lf 122606553661476) (lf 1171471) (lf 1171471)) (lf 17047216286) (lf 16712130791) (lf 100065222246416)) (node (node (lf 10330573011789929414664) (lf 1062926485121597452) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 64327135043605) (lf 3490077) (lf 4295344156)) (node (node (lf 1384489) (lf 1098975076840013872) (lf 1384489) (lf 1384489)) (lf 15101305045) (lf 3162467) (lf 109962437656616))) (node (node (node (lf 13221666949) (lf 9371846809433940754486) (lf 13221666949) (lf 13221666949)) (lf 34638441930803) (lf 9224444023324234301610) (lf 1008906383028650038)) (node (node (lf 26939175837705) (lf 738678308946083848) (lf 26939175837705) (lf 26939175837705)) (lf 8412670170696942895236) (lf 8523833403) (lf 10200776728)) (node (node (lf 1279072873654468628) (lf 792721505279934484) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 2023641) (lf 3260715) (lf 15033171996)) (node (node (lf 128104984289445) (lf 1099005863165591656) (lf 128104984289445) (lf 128104984289445)) (lf 1013431976714764448) (lf 3187075) (lf 927841584031383596))) (node (node (node (lf 79790579942186610048679940) (lf 1144050653250650170) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 66524816023593) (lf 16040730801) (lf 16643981347)) (node (node (lf 114910844559497) (lf 936823494652919816) (lf 114910844559497) (lf 114910844559497)) (lf 8560262142083443753096) (lf 1148555360443547838) (lf 10200907800)) (node (node (lf 123705863954585) (lf 792723705108496420) (lf 123705863954585) (lf 123705863954585)) (lf 5973286937) (lf 3506491) (lf 1116979577059917854)) (node (node (lf 26941055131661) (lf 8560081977201117233194) (lf 26941055131661) (lf 26941055131661)) (lf 7047258181) (lf 878301993096364056) (lf 1144024264971190316)))) (node (node (node (node (lf 1335429) (lf 1008906378532012078) (lf 1335429) (lf 1335429)) (lf 91277957943850287122169870) (lf 15638257831) (lf 1008913529518686238)) (node (node (lf 11476770955) (lf 136354475212896) (lf 11476770955) (lf 11476770955)) (lf 34638576148527) (lf 2040053) (lf 79167924568080)) (node (node (lf 3691192343) (lf 6493992581253686394892) (lf 3691192343) (lf 3691192343)) (lf 14027448521) (lf 3440913) (lf 139648178307096)) (node (node (lf 1368103) (lf 855777398426681386) (lf 1368103) (lf 1368103)) (lf 1007643) (lf 3424597) (lf 1116985074618040360))) (node (node (node (lf 1409392645) (lf 1008922871206674478) (lf 1409392645) (lf 1409392645)) (lf 16308953267) (lf 136904835899561) (lf 123158389325868)) (node (node (lf 43433863667727) (lf 122607358115888) (lf 43433863667727) (lf 43433863667727)) (lf 1441187619047669808) (lf 17114783975) (lf 1008885487811117072)) (node (node (lf 720660063086346376) (lf 738678309348737038) (lf 720660063086346376) (lf 720660063086346376)) (lf 9003002018649834406084) (lf 3440927) (lf 100059450884124)) (node (node (lf 57727112241161) (lf 1044932980823097394) (lf 57727112241161) (lf 57727112241161)) (lf 778319) (lf 3342697) (lf 8265069178910537269288))) (node (node (node (lf 2617319431) (lf 136351656640566) (lf 2617319431) (lf 2617319431)) (lf 93696104730989123407757334) (lf 1941733) (lf 1144021519950659638)) (node (node (lf 79724190736521) (lf 801728703729385480) (lf 79724190736521) (lf 79724190736521)) (lf 8486430125394151096454) (lf 17114816755) (lf 8264852997332330070040)) (node (node (lf 10551960965571011592206) (lf 936836693356052500) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 2023623) (lf 3457327) (lf 1144050653250650140)) (node (node (lf 1044928033423917192) (lf 8707628904894762926116) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 876647) (lf 3383707) (lf 1144014369366392876))) (node (node (node (lf 79791760605869320014209030) (lf 15033172032) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 34638576115755) (lf 130857723298000) (lf 17047249022)) (node (node (lf 1204243) (lf 8707800026287440527368) (lf 1204243) (lf 1204243)) (lf 100948774286038799349235726) (lf 8523817025) (lf 1143997876691894296)) (node (node (lf 123156108132504) (lf 936838893184614436) (lf 123156108132504) (lf 123156108132504)) (lf 16711885013) (lf 3440961) (lf 8264961087021922041886)) (node (node (lf 59926403964941) (lf 1044928579018096682) (lf 59926403964941) (lf 59926403964941)) (lf 7852564549) (lf 1008895936929988632) (lf 16643981356)))) (node (node (node (node (lf 1335431) (lf 136347495383086) (lf 1335431) (lf 1335431)) (lf 26941189365777) (lf 1908841) (lf 878301994170105896)) (node (node (lf 11476885643) (lf 1004407179635572744) (lf 11476885643) (lf 11476885643)) (lf 69823216705583) (lf 2007253) (lf 9664036880)) (node (node (lf 10268893319) (lf 6494019602851450667020) (lf 10268893319) (lf 10268893319)) (lf 123709085524113) (lf 3293461) (lf 1144001175226662940)) (node (node (lf 88859811084653856798556166) (lf 1062942981286101034) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 2056413) (lf 3359067) (lf 819747495050919976))) (node (node (node (lf 9463472261) (lf 100059853570102) (lf 9463472261) (lf 9463472261)) (lf 2007219) (lf 136904835670185) (lf 139651063988268)) (node (node (lf 113810124972175) (lf 1099000917376532542) (lf 113810124972175) (lf 113810124972175)) (lf 1663171) (lf 66528306077753) (lf 113259361976336)) (node (node (lf 972865490711117960) (lf 87970460139534) (lf 972865490711117960) (lf 972865490711117960)) (lf 9003002017000365523092) (lf 3178789) (lf 475164)) (node (node (lf 57728186064937) (lf 127554087092280) (lf 57728186064937) (lf 57728186064937)) (lf 1827023) (lf 3285391) (lf 4295344172))) (node (node (node (lf 11208417415) (lf 139646432968762) (lf 11208417415) (lf 11208417415)) (lf 1107989974220161174) (lf 16040943823) (lf 139648916504634)) (node (node (lf 97317584773263) (lf 1044923083607834632) (lf 97317584773263) (lf 97317584773263)) (lf 57729259970569) (lf 2007277) (lf 7379454317788934766616)) (node (node (lf 86441664369572064459407374) (lf 6272631656766815633428) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 6510288981) (lf 3277107) (lf 10603560990)) (node (node (lf 90068884478223274941366282) (lf 1062939679261130788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1892581) (lf 107212047745040) (lf 136347495383084))) (node (node (node (lf 92919001325701) (lf 116561655005256) (lf 92919001325701) (lf 92919001325701)) (lf 11585104751532957843482) (lf 7852679219) (lf 1144030866671910996)) (node (node (lf 1220629) (lf 738678309214519308) (lf 1220629) (lf 1220629)) (lf 131405666967695) (lf 3187075) (lf 819738698957897752)) (node (node (lf 319523) (lf 765703206855852070) (lf 319523) (lf 319523)) (lf 15101272217) (lf 3178821) (lf 1008893184392511518)) (node (node (lf 59926403915789) (lf 7010564485504485965872) (lf 59926403915789) (lf 59926403915789)) (lf 15638241445) (lf 100066497314844) (lf 1117005965339246636))))) (node (node (node (node (node (lf 155653) (lf 1117015860944044076) (lf 155653) (lf 155653)) (lf 61026184060971) (lf 16443547813) (lf 116561319460892)) (node (node (lf 6198790635083801870468) (lf 116562057658446) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 69823350956091) (lf 1675403390463279188) (lf 9663905808)) (node (node (lf 117108257235077) (lf 87970325921804) (lf 117108257235077) (lf 117108257235077)) (lf 8781650092566125265038) (lf 3326211) (lf 900803493190123544)) (node (node (lf 1400995) (lf 882796797167697958) (lf 1400995) (lf 1400995)) (lf 761931) (lf 3375433) (lf 116558836432926))) (node (node (node (lf 1335443) (lf 139646432968750) (lf 1335443) (lf 1335443)) (lf 35737416572945) (lf 13282196222757367775272) (lf 109962102112300)) (node (node (lf 9664831626) (lf 122605076414478) (lf 9664831626) (lf 9664831626)) (lf 12819284126) (lf 8523800631) (lf 1116971880478523408)) (node (node (lf 1253401) (lf 7010555458514021908492) (lf 1253401) (lf 1253401)) (lf 1728707) (lf 3391773) (lf 139646432804892)) (node (node (lf 1035920284480454790) (lf 936845490254381104) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6510321749) (lf 3490145) (lf 1008898681950650408))) (node (node (node (lf 11074117765) (lf 12214337590) (lf 11074117765) (lf 11074117765)) (lf 16443023509) (lf 16040943819) (lf 100066497396790)) (node (node (lf 927828394254614662) (lf 7674485120582419595272) (lf 927828394254614662) (lf 927828394254614662)) (lf 1026937276696404162) (lf 1121531563521933528) (lf 9150512881256066826256)) (node (node (lf 10671579275) (lf 738678309751390228) (lf 10671579275) (lf 10671579275)) (lf 1777875) (lf 3326247) (lf 13422362652)) (node (node (lf 97318121824393) (lf 1098986071956291652) (lf 97318121824393) (lf 97318121824393)) (lf 123709622460577) (lf 3309941) (lf 136347495284780))) (node (node (node (lf 40133852274697) (lf 17046683706) (lf 40133852274697) (lf 40133852274697)) (lf 66524816023607) (lf 16040960177) (lf 14228414548)) (node (node (lf 114909770817677) (lf 792708304966385672) (lf 114909770817677) (lf 114909770817677)) (lf 8560262142083443769540) (lf 8523735103) (lf 819738698689380376)) (node (node (lf 8191210140627843072142) (lf 7010555462912068419604) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8120967257) (lf 3178809) (lf 1144001175226777630)) (node (node (lf 128654337392778) (lf 855775192826708006) (lf 128654337392778) (lf 128654337392778)) (lf 1876069) (lf 89620398571544) (lf 954873077803057196)))) (node (node (node (node (lf 1106053) (lf 100059853537326) (lf 1106053) (lf 1106053)) (lf 61026049810447) (lf 7047274535) (lf 10940039198)) (node (node (lf 2885804043) (lf 123159530176596) (lf 2885804043) (lf 2885804043)) (lf 35738356146207) (lf 2007283) (lf 8264852992934283558928)) (node (node (lf 1237015) (lf 1062937482385784844) (lf 1237015) (lf 1237015)) (lf 44535523123217) (lf 3293455) (lf 116558433779736)) (node (node (lf 11342749829) (lf 792727003643379754) (lf 11342749829) (lf 11342749829)) (lf 679963) (lf 3440975) (lf 9371954882630858309662))) (node (node (node (lf 1409359877) (lf 17046683694) (lf 1409359877) (lf 1409359877)) (lf 11289668611578869858322) (lf 16712016101) (lf 116559171977260)) (node (node (lf 25840603766799) (lf 14966587448) (lf 25840603766799) (lf 25840603766799)) (lf 4362592313) (lf 16712130743) (lf 8264961079325340647440)) (node (node (lf 10330573028832560988180) (lf 1098955282677432332) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 102762089264516544363790356) (lf 3522845) (lf 376860)) (node (node (lf 26940786663433) (lf 97867272749106) (lf 26940786663433) (lf 26940786663433)) (lf 1843421) (lf 3178857) (lf 123156577386536))) (node (node (node (lf 13221798021) (lf 113261912113206) (lf 13221798021) (lf 13221798021)) (lf 31339772796967) (lf 1941613) (lf 1116992774085738550)) (node (node (lf 10035389090457605750796) (lf 747685508200841224) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1026937276495052932) (lf 2089211) (lf 1116976278524887064)) (node (node (lf 1279072873654468620) (lf 801728704534691860) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 1777815) (lf 3309867) (lf 16643981340)) (node (node (lf 128104447385737) (lf 6494019616045590200356) (lf 128104447385737) (lf 128104447385737)) (lf 1013431976714698912) (lf 3219847) (lf 954863182198259756))) (node (node (node (lf 79791760533807327459983364) (lf 13422362688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 66524816023577) (lf 15906709713) (lf 16644333688)) (node (node (lf 6493974569610265067656) (lf 7674701293364533772296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15772278987) (lf 1148555359906676926) (lf 927825091356885016)) (node (node (lf 123705863954577) (lf 801730904363253796) (lf 123705863954577) (lf 123705863954577)) (lf 8120901657) (lf 3350935) (lf 1144001175226794014)) (node (node (lf 59926672416811) (lf 8707655929791062081578) (lf 59926672416811) (lf 59926672416811)) (lf 7852630117) (lf 10939990040) (lf 13825065004)))) (node (node (node (node (lf 1597573) (lf 1116992771199516718) (lf 1597573) (lf 1597573)) (lf 91277957943850287122137102) (lf 16040911015) (lf 1116982328389730334)) (node (node (lf 13624254603) (lf 139653010145376) (lf 13624254603) (lf 13624254603)) (lf 34638576148511) (lf 16712114389) (lf 819734300642869264)) (node (node (lf 3691241495) (lf 738667308461096972) (lf 3691241495) (lf 3691241495)) (lf 15101206735) (lf 3457297) (lf 9371954879332323426328)) (node (node (lf 30239724216359) (lf 882798996190953514) (lf 30239724216359) (lf 30239724216359)) (lf 104576584825608356753915930) (lf 3359063) (lf 819747494782418984))) (node (node (node (lf 2483134469) (lf 1117015860944044078) (lf 2483134469) (lf 2483134469)) (lf 1089971177395601554) (lf 16712016073) (lf 136350381572140)) (node (node (lf 81605370723237347941498886) (lf 1004407182319927344) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 565315) (lf 17114783927) (lf 9664200720)) (node (node (lf 972865490711134356) (lf 747685508603494414) (lf 972865490711134356) (lf 972865490711134356)) (lf 8117540287063797563540) (lf 3473695) (lf 100059853537308)) (node (node (lf 31339370061861) (lf 104464342564920) (lf 31339370061861) (lf 31339370061861)) (lf 1040479) (lf 3178861) (lf 9371954888128416448552))) (node (node (node (lf 2617368583) (lf 139650191573046) (lf 2617368583) (lf 2617368583)) (lf 105015642841255) (lf 1957999) (lf 10939269178)) (node (node (lf 88520417992845) (lf 87970057486344) (lf 88520417992845) (lf 88520417992845)) (lf 1646665) (lf 17114816747) (lf 9371657641756916432920)) (node (node (lf 10551960982613777399830) (lf 1044923084413141012) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 2023575) (lf 3162419) (lf 8264898036627138740254)) (node (node (lf 1044931881915941000) (lf 792723698129174564) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 942183) (lf 3473791) (lf 109955995090988))) (node (node (node (lf 79791760605869320014209028) (lf 16643981376) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 11584834533905444192282) (lf 1071986469257216176) (lf 1117005968225271886)) (node (node (lf 3422724115) (lf 8781587002582412951560) (lf 3422724115) (lf 3422724115)) (lf 100949364644900102929465358) (lf 8523620417) (lf 819738698689396760)) (node (node (lf 123156108132496) (lf 1044925284241702948) (lf 123156108132496) (lf 123156108132496)) (lf 14564368537) (lf 3506497) (lf 9150404802561591132190)) (node (node (lf 26941055082509) (lf 1062942977796014122) (lf 26941055082509) (lf 26941055082509)) (lf 7852564517) (lf 1116982327987077144) (lf 17046683692)))) (node (node (node (node (lf 1597575) (lf 139646432919598) (lf 1597575) (lf 1597575)) (lf 35737416622121) (lf 66527500509225) (lf 92369916002344)) (node (node (lf 1155085) (lf 950373879711924232) (lf 1155085) (lf 1155085)) (lf 69823216705567) (lf 2023543) (lf 927820693310373904)) (node (node (lf 12282175639) (lf 765688906225369100) (lf 12282175639) (lf 12282175639)) (lf 14027399313) (lf 3375385) (lf 11274616860)) (node (node (lf 88859811120682653817520134) (lf 1098971778305130538) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1810587) (lf 3318163) (lf 819747495453573160))) (node (node (node (lf 10000343173) (lf 12214288438) (lf 10000343173) (lf 10000343173)) (lf 16443138197) (lf 7315742763) (lf 10939269166)) (node (node (lf 711647915559436422) (lf 1099000917779185732) (lf 711647915559436422) (lf 711647915559436422)) (lf 1613893) (lf 8121032761) (lf 116557896908816)) (node (node (lf 2080612379) (lf 855771899660582926) (lf 2080612379) (lf 2080612379)) (lf 729159) (lf 3260709) (lf 136347495383068)) (node (node (lf 57728185999369) (lf 134151156957240) (lf 57728185999369) (lf 57728185999369)) (lf 2089183) (lf 3482023) (lf 376876))) (node (node (node (lf 13356032135) (lf 1144024264971190330) (lf 13356032135) (lf 13356032135)) (lf 1107986125593821334) (lf 17114718439) (lf 1335360)) (node (node (lf 88520417976457) (lf 1098966279136378888) (lf 88520417976457) (lf 88520417976457)) (lf 57729796874249) (lf 2007261) (lf 92369177608216)) (node (node (lf 88521357615247) (lf 738671706507608084) (lf 88521357615247) (lf 88521357615247)) (lf 5973385289) (lf 3309875) (lf 927828389891768350)) (node (node (lf 90068884532267569981440010) (lf 8707718976887310499876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1925349) (lf 13087408144) (lf 139646432919596))) (node (node (node (lf 92919001391241) (lf 123158724870216) (lf 92919001391241) (lf 92919001391241)) (lf 1564735) (lf 9224480056519836713138) (lf 684626311150501904)) (node (node (lf 46731190542357) (lf 747685508469276684) (lf 46731190542357) (lf 46731190542357)) (lf 131405532717199) (lf 3219847) (lf 100065759117336)) (node (node (lf 352291) (lf 792724804620124198) (lf 352291) (lf 352291)) (lf 16711885001) (lf 3195205) (lf 1116979577060016158)) (node (node (lf 11068532859376786292748) (lf 855780690384846896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 16443613413) (lf 107214597963804) (lf 1144027563506122796))))) (node (node (node (node (node (lf 155655) (lf 1144037459110920236) (lf 155655) (lf 155655)) (lf 26941189316623) (lf 15369543845) (lf 123158389325852)) (node (node (lf 7379454313395251101828) (lf 123159127523406) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35738356211759) (lf 1675405039932047444) (lf 1116971880478375952)) (node (node (lf 14295441557) (lf 882793497290637324) (lf 14295441557) (lf 14295441557)) (lf 8781650092016033906830) (lf 3178761) (lf 927825091356999704)) (node (node (lf 1466531) (lf 936839992696242214) (lf 1466531) (lf 1466531)) (lf 1007709) (lf 3424585) (lf 123155906297886))) (node (node (node (lf 1597587) (lf 14227767342) (lf 1597587) (lf 1597587)) (lf 11879653521) (lf 13282196222757233557544) (lf 109964249595948)) (node (node (lf 9463480452) (lf 1004407180038225934) (lf 9463480452) (lf 9463480452)) (lf 17047216310) (lf 16712130803) (lf 1143993478645399568)) (node (node (lf 31337759285257) (lf 8707655913298387664908) (lf 31337759285257) (lf 31337759285257)) (lf 1990867) (lf 3440925) (lf 100059182383132)) (node (node (lf 8486322021408760414342) (lf 1044931881311469616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6510321693) (lf 3514795) (lf 11274813480))) (node (node (node (lf 13221601413) (lf 1144014369366474806) (lf 13221601413) (lf 13221601413)) (lf 134152365310100) (lf 16040943787) (lf 13087719478)) (node (node (lf 1187857) (lf 720657313366704136) (lf 1187857) (lf 1187857)) (lf 954873085387358340) (lf 136905708339416) (lf 83565836730392)) (node (node (lf 86871821664394) (lf 747685509006147604) (lf 86871821664394) (lf 86871821664394)) (lf 1827033) (lf 3162411) (lf 13825064988)) (node (node (lf 128104984289447) (lf 1044949473497514064) (lf 128104984289447) (lf 128104984289447)) (lf 1013431976714764496) (lf 3252619) (lf 139646432821292))) (node (node (node (lf 40134926016521) (lf 1008922871206674490) (lf 40134926016521) (lf 40134926016521)) (lf 66524279136281) (lf 16040927441) (lf 14228676692)) (node (node (lf 114910844559501) (lf 7674638242969750470664) (lf 114910844559501) (lf 114910844559501)) (lf 8560226109437932765320) (lf 115457101795695841518534718) (lf 83566776385560)) (node (node (lf 8191210140077751713934) (lf 747687708834709540) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 6510288921) (lf 3359035) (lf 86865311285278)) (node (node (lf 128654337392778) (lf 792726996664057898) (lf 128654337392778) (lf 128654337392778)) (lf 7315726437) (lf 107212584615960) (lf 1008916274136809516)))) (node (node (node (node (lf 1138821) (lf 900819985864507438) (lf 1138821) (lf 1138821)) (lf 91276186993368266130636814) (lf 7449927751) (lf 13087522846)) (node (node (lf 9597722763) (lf 136353669906516) (lf 9597722763) (lf 9597722763)) (lf 69823350956079) (lf 16712114405) (lf 9150296708473952649232)) (node (node (lf 1677910035) (lf 1098966279404814348) (lf 1677910035) (lf 1677910035)) (lf 53331750412305) (lf 3375377) (lf 123155503644696)) (node (node (lf 15369314469) (lf 801734202898137130) (lf 15369314469) (lf 15369314469)) (lf 1007691) (lf 3457359) (lf 11274649640))) (node (node (node (lf 2483101701) (lf 1008919572671741998) (lf 2483101701) (lf 2483101701)) (lf 11289920813158002606098) (lf 15638241481) (lf 116561319460908)) (node (node (lf 43432789811215) (lf 122608298491966) (lf 43432789811215) (lf 43432789811215)) (lf 4362592305) (lf 17114783987) (lf 9371765723749927010320)) (node (node (lf 10330573028832560988168) (lf 8707718963693170966540) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 102762974726248130400632852) (lf 3359007) (lf 136347495284764)) (node (node (lf 31338833174537) (lf 882803394237464626) (lf 31338833174537) (lf 31338833174537)) (lf 1810645) (lf 3211625) (lf 136350717116456))) (node (node (node (lf 1105927) (lf 116560447045686) (lf 1105927) (lf 1105927)) (lf 34638441930791) (lf 200118431989860) (lf 1116999922186387510)) (node (node (lf 10035389090457605750792) (lf 765699906710355976) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 5302198343) (lf 2056435) (lf 1143997876691763224)) (node (node (lf 1279072873654419468) (lf 87970862792724) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 2023647) (lf 3457325) (lf 17046683676)) (node (node (lf 792726454291169416) (lf 765702100364902436) (lf 792726454291169416) (lf 792726454291169416)) (lf 1013431976446263456) (lf 3416479) (lf 1008906378532012076))) (node (node (node (lf 79791760605864921497911300) (lf 13825065024) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 66524279021593) (lf 15906513073) (lf 16643981379)) (node (node (lf 7674638247921714299016) (lf 7674728314962298044424) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1053955576127045770) (lf 9408965512754617893054) (lf 1008889885857513496)) (node (node (lf 123705863905425) (lf 90170691354660) (lf 123705863905425) (lf 123705863905425)) (lf 15101272277) (lf 3375425) (lf 819741997492781086)) (node (node (lf 24741897609229) (lf 9002803834970951778346) (lf 24741897609229) (lf 24741897609229)) (lf 7315693637) (lf 13087473688) (lf 14227767340)))) (node (node (node (node (lf 1138823) (lf 1144014369366392878) (lf 1138823) (lf 1138823)) (lf 26941189365801) (lf 16577781927) (lf 1144003926154002462)) (node (node (lf 11476787339) (lf 139654620758136) (lf 11476787339) (lf 11476787339)) (lf 69823216705591) (lf 16443547861) (lf 79168729874448)) (node (node (lf 10268893331) (lf 7010501415318493364236) (lf 10268893331) (lf 10268893331)) (lf 14027448465) (lf 3178773) (lf 10603446300)) (node (node (lf 88858040197222780681601030) (lf 936842191719497770) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1827037) (lf 3424599) (lf 1008898681950552104))) (node (node (node (lf 4630618117) (lf 1144037459110920238) (lf 4630618117) (lf 4630618117)) (lf 1466533) (lf 16712016041) (lf 136352529055788)) (node (node (lf 87420906365067) (lf 116011227922488) (lf 87420906365067) (lf 87420906365067)) (lf 1614019) (lf 8121131113) (lf 109960827043856)) (node (node (lf 972861642219094152) (lf 765699907113009166) (lf 972861642219094152) (lf 972861642219094152)) (lf 9003002018649834406036) (lf 3490079) (lf 12214255644)) (node (node (lf 26940786647049) (lf 107762877497400) (lf 26940786647049) (lf 26940786647049)) (lf 778271) (lf 3195245) (lf 100059182383148))) (node (node (node (lf 11208302727) (lf 9371954895824997842998) (lf 11208302727) (lf 11208302727)) (lf 105015642742935) (lf 69826438094895) (lf 13086752826)) (node (node (lf 97316511015053) (lf 882793497022201864) (lf 97316511015053) (lf 97316511015053)) (lf 57729796874309) (lf 2056437) (lf 6715371531134182948888)) (node (node (lf 10551960982613777399822) (lf 1062937482922655764) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 9076798002143725928598) (lf 3195187) (lf 86865311268894)) (node (node (lf 1400875) (lf 7010555471708161441828) (lf 1400875) (lf 1400875)) (lf 942147) (lf 3506559) (lf 475180))) (node (node (node (lf 84122371432583) (lf 17046683712) (lf 84122371432583) (lf 84122371432583)) (lf 11585104751532957909034) (lf 130857723101360) (lf 1008922875703066708)) (node (node (lf 10134659219) (lf 9002947931467330224136) (lf 10134659219) (lf 10134659219)) (lf 100949364644900102929432590) (lf 8120967233) (lf 83566776401944)) (node (node (lf 123156108083344) (lf 1071946882005975076) (lf 123156108083344) (lf 123156108083344)) (lf 15101272265) (lf 3522881) (lf 9371765731446508404766)) (node (node (lf 59926672416805) (lf 1098971775351849002) (lf 59926672416805) (lf 59926672416805)) (lf 6778560549) (lf 1116999920173121560) (lf 954876376337989676)))) (node (node (node (node (lf 1204363) (lf 524334) (lf 1204363) (lf 1204363)) (lf 35737416622097) (lf 13282196222757368004648) (lf 900827139132686376)) (node (node (lf 24740957921293) (lf 1004417075240370184) (lf 24740957921293) (lf 24740957921293)) (lf 69823216672799) (lf 8523817079) (lf 1116971880478507024)) (node (node (lf 10671546515) (lf 7010528436916257636364) (lf 10671546515) (lf 10671546515)) (lf 15101206673) (lf 3408153) (lf 360476)) (node (node (lf 100616656707719) (lf 801737501433020464) (lf 100616656707719) (lf 100616656707719)) (lf 2056395) (lf 3375457) (lf 100066832859176))) (node (node (node (lf 11074084997) (lf 1008906378532044854) (lf 11074084997) (lf 11074084997)) (lf 1351829) (lf 7181262891) (lf 123156241842222)) (node (node (lf 927820697673220230) (lf 720652915320127496) (lf 927820697673220230) (lf 927820697673220230)) (lf 11953940559313576148996) (lf 1121531563521933528) (lf 123154966773776)) (node (node (lf 3959660571) (lf 1098966279539032078) (lf 3959660571) (lf 3959660571)) (lf 729111) (lf 3309861) (lf 139646432919580)) (node (node (lf 97318121824421) (lf 936856485370658884) (lf 97318121824421) (lf 97318121824421)) (lf 1826975) (lf 3178869) (lf 113254932529196))) (node (node (node (lf 7305658333200028598407) (lf 14227767354) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1107989974220062870) (lf 17114718415) (lf 1597504)) (node (node (lf 97316510998665) (lf 7674584199774221926408) (lf 97316510998665) (lf 97316510998665)) (lf 99135754527527676485877768) (lf 1941725) (lf 8264898033328603856920)) (node (node (lf 8191075032088930599054) (lf 6494019607249497178132) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8120901717) (lf 3326259) (lf 954849988058644510)) (node (node (lf 11476942986) (lf 6494019617145101828134) (lf 11476942986) (lf 11476942986)) (lf 1925351) (lf 1008895936393117712) (lf 524332))) (node (node (node (lf 110511187435657) (lf 136352864600136) (lf 110511187435657) (lf 110511187435657)) (lf 35738356244535) (lf 2007157) (lf 684626312090026000)) (node (node (lf 10182981044251920580612) (lf 765699906978791436) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 8781650092566125297862) (lf 3227907) (lf 8264961083723387158552)) (node (node (lf 417827) (lf 801732003874881574) (lf 417827) (lf 417827)) (lf 14564270233) (lf 3227973) (lf 1144001175226892318)) (node (node (lf 26941189349415) (lf 1044931877552980016) (lf 26941189349415) (lf 26941189349415)) (lf 15906676933) (lf 1335324) (lf 1008922871206674476))))) (node (node (node (node (node (lf 548875) (lf 1144050653250650156) (lf 548875) (lf 548875)) (lf 61026184060967) (lf 9003074085041038983332) (lf 139651063988252)) (node (node (lf 7379454317793767399558) (lf 136353267253326) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 35738356211743) (lf 16712114419) (lf 1143993478645252112)) (node (node (lf 14295408773) (lf 936836692819181580) (lf 14295408773) (lf 14295408773)) (lf 1712209) (lf 3293449) (lf 1143997876692008984)) (node (node (lf 1351717) (lf 1044926383753330726) (lf 1351717) (lf 1351717)) (lf 761883) (lf 3359055) (lf 136350046027806))) (node (node (node (lf 7158066364012550996100) (lf 15033172014) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879645328) (lf 16712016103) (lf 1335340)) (node (node (lf 9664831620) (lf 116009483894820) (lf 9664831620) (lf 9664831620)) (lf 139650796011678) (lf 17114800375) (lf 819734300911386640)) (node (node (lf 10330428896601853558792) (lf 1044912086343680012) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1744981) (lf 3473693) (lf 3892690972)) (node (node (lf 1035927981061849222) (lf 1062946279820984368) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6241820701) (lf 3539297) (lf 1116985074618204200))) (node (node (node (lf 11074183301) (lf 109963377180726) (lf 11074183301) (lf 11074183301)) (lf 1499191) (lf 16846250155) (lf 954870335600754742)) (node (node (lf 44531361898505) (lf 7674512142180183867400) (lf 44531361898505) (lf 44531361898505)) (lf 1026930679425286276) (lf 136905574121688) (lf 83567178907672)) (node (node (lf 1279038238836817932) (lf 765699907515662356) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1777863) (lf 3244331) (lf 14227767324)) (node (node (lf 97318121808009) (lf 1098992669026058320) (lf 97318121808009) (lf 97318121808009)) (lf 8302034753247350751392) (lf 3449251) (lf 12214255660))) (node (node (node (lf 40134926082057) (lf 1144037459110920250) (lf 40134926082057) (lf 40134926082057)) (lf 35737953443865) (lf 16040927409) (lf 15033983072)) (node (node (lf 97317584773257) (lf 7674647250169005228040) (lf 97317584773257) (lf 97317584773257)) (lf 8560262142083443769480) (lf 1148555360443678942) (lf 900803493190008856)) (node (node (lf 88521357598865) (lf 765702107344224292) (lf 88521357598865) (lf 88521357598865)) (lf 8120901705) (lf 3391803) (lf 1008893184392413214)) (node (node (lf 26941055131685) (lf 7010555475006696325162) (lf 26941055131685) (lf 26941055131685)) (lf 7852597349) (lf 107212584632344) (lf 1117002666804314156)))) (node (node (node (node (lf 1204357) (lf 927841584031383598) (lf 1204357) (lf 1204357)) (lf 91277957943850287122169894) (lf 7449927719) (lf 1008895937332641822)) (node (node (lf 10403029131) (lf 139652204838996) (lf 10403029131) (lf 10403029131)) (lf 69823350956063) (lf 16712114389) (lf 9371702673355143708688)) (node (node (lf 2080579607) (lf 6272631652368769122316) (lf 2080579607) (lf 2080579607)) (lf 53331750363153) (lf 3408145) (lf 136349643374616)) (node (node (lf 1026913085091496068) (lf 93469226237994) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 614427) (lf 3539279) (lf 954855485616783400))) (node (node (node (lf 4630585349) (lf 1117005965339246638) (lf 4630585349) (lf 4630585349)) (lf 11289920815357025861650) (lf 15638241449) (lf 123156241842220)) (node (node (lf 43433863553039) (lf 1004407181514620964) (lf 43433863553039) (lf 43433863553039)) (lf 4362543153) (lf 16577880247) (lf 9664151568)) (node (node (lf 10330573028832560971784) (lf 720657313769357326) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 134704470204565) (lf 3408159) (lf 139646432821276)) (node (node (lf 57728185999399) (lf 936846589766008882) (lf 57728185999399) (lf 57728185999399)) (lf 794719) (lf 3309929) (lf 139649252048936))) (node (node (node (lf 1006706695) (lf 123157516910646) (lf 1006706695) (lf 1006706695)) (lf 93696104730989123407855638) (lf 1941739) (lf 1144014371850010678)) (node (node (lf 10035389090457605734408) (lf 792721504474628104) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 13893181639) (lf 2056427) (lf 711652306961285144)) (node (node (lf 1302559) (lf 882793497827508244) (lf 1302559) (lf 1302559)) (lf 1826967) (lf 3359023) (lf 1117005965339246620)) (node (node (lf 1044931881915957412) (lf 7010528450110397169700) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 843877) (lf 3359103) (lf 1116992771199516716))) (node (node (node (lf 79791760605869319544422404) (lf 14227767360) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 11511308765289750265880) (lf 15638077617) (lf 16644595832)) (node (node (lf 7674638256168252833928) (lf 8560226073697495678984) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 61028331806735) (lf 8523817057) (lf 1116976278525018136)) (node (node (lf 88521290481808) (lf 882795697656070180) (lf 88521290481808) (lf 88521290481808)) (lf 14564368585) (lf 3408193) (lf 819741997895434270)) (node (node (lf 59926403964965) (lf 855777391849963562) (lf 59926403964965) (lf 59926403964965)) (lf 7315693605) (lf 954870333587488792) (lf 15033172012)))) (node (node (node (node (lf 1204359) (lf 123151745237038) (lf 1204359) (lf 1204359)) (lf 35737416622125) (lf 15503777959) (lf 1144021518340046878)) (node (node (lf 13624270987) (lf 9371954912317672259668) (lf 13624270987) (lf 13624270987)) (lf 34638576082975) (lf 2007269) (lf 900799095143497744)) (node (node (lf 10671562903) (lf 8707601870102859120652) (lf 10671562903) (lf 10671562903)) (lf 15101206729) (lf 3277077) (lf 1116979577059786780)) (node (node (lf 88859811120685952419553314) (lf 1044928582776586282) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 1810635) (lf 3539287) (lf 1116985074618056744))) (node (node (node (lf 4630683653) (lf 1144050653250650158) (lf 4630683653) (lf 4630683653)) (lf 1466517) (lf 15638012073) (lf 139648916504620)) (node (node (lf 87420906365063) (lf 122608297689144) (lf 87420906365063) (lf 87420906365063)) (lf 1630403) (lf 8121131065) (lf 9150485859658302554128)) (node (node (lf 972865490711134344) (lf 792721504877281294) (lf 972865490711134344) (lf 972865490711134344)) (lf 9002984002601856041108) (lf 3522847) (lf 4295442460)) (node (node (lf 31338833158153) (lf 114359947362360) (lf 31338833158153) (lf 31338833158153)) (lf 1843423) (lf 3244397) (lf 3892690988))) (node (node (node (lf 11208351879) (lf 524346) (lf 11208351879) (lf 11208351879)) (lf 135802505322663) (lf 17114718443) (lf 1597498)) (node (node (lf 97316511015049) (lf 936836692550746120) (lf 97316511015049) (lf 97316511015049)) (lf 44535120437257) (lf 2056429) (lf 756688304577249304)) (node (node (lf 10551960982613777367054) (lf 1098966279941685268) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1777753) (lf 3227955) (lf 900806791724892190)) (node (node (lf 32438747504683) (lf 8707655926492527198244) (lf 32438747504683) (lf 32438747504683)) (lf 106994141370981130044981282) (lf 89619861700624) (lf 123151745237036))) (node (node (node (lf 84122371432581) (lf 1117009263874179136) (lf 84122371432581) (lf 84122371432581)) (lf 11585104751532957909018) (lf 129757943038128) (lf 1008922877850550356)) (node (node (lf 10403094675) (lf 720657313635139596) (lf 10403094675) (lf 10403094675)) (lf 100949364644899552838074382) (lf 3162371) (lf 1143997876691910680)) (node (node (lf 303139) (lf 1098968479770247204) (lf 303139) (lf 303139)) (lf 16711950553) (lf 3547567) (lf 86865714036766)) (node (node (lf 59926672416781) (lf 8707718980185845383210) (lf 59926672416781) (lf 59926672416781)) (lf 15638241477) (lf 1144021517937393688) (lf 1008919572671741996)))) (node (node (node (node (lf 1335435) (lf 123151745286190) (lf 1335435) (lf 1335435)) (lf 35737416605737) (lf 13282128667113555558440) (lf 1008913530189774888)) (node (node (lf 79174300680324) (lf 122604942196748) (lf 79174300680324) (lf 79174300680324)) (lf 69823216607263) (lf 8121147447) (lf 1143993478645383184)) (node (node (lf 10671546503) (lf 8707628891700623392780) (lf 10671546503) (lf 10671546503)) (lf 696403) (lf 3424537) (lf 123151745122332)) (node (node (lf 819747502366670982) (lf 96767761121328) (lf 819747502366670982) (lf 819747502366670982)) (lf 2056347) (lf 3408225) (lf 8264961092519480180776))) (node (node (node (lf 13221568645) (lf 1116992771199549494) (lf 13221568645) (lf 13221568645)) (lf 2007205) (lf 15906726059) (lf 136350381572142)) (node (node (lf 927828394321764490) (lf 7674476113383164837896) (lf 927828394321764490) (lf 927828394321764490)) (lf 97926681115941660810297348) (lf 136905708437736) (lf 136349106503696)) (node (node (lf 3959676955) (lf 7010555459613533536270) (lf 3959676955) (lf 3959676955)) (lf 581655) (lf 3162407) (lf 524316)) (node (node (lf 92919941079177) (lf 1044942876427747396) (lf 92919941079177) (lf 92919941079177)) (lf 1843297) (lf 3195253) (lf 116553870065708))) (node (node (node (lf 1122313) (lf 15033172026) (lf 1122313) (lf 1122313)) (lf 35737953558569) (lf 16040960233) (lf 13423370312)) (node (node (lf 114908697043081) (lf 7674593206973476683784) (lf 114908697043081) (lf 114908697043081)) (lf 128107132035269) (lf 137455329968348) (lf 9150341748868272947224)) (node (node (lf 8191210140627843104918) (lf 8707628896098669903892) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5973385241) (lf 3359031) (lf 1008893184392396830)) (node (node (lf 15704875170) (lf 792724797640802342) (lf 15704875170) (lf 15704875170)) (lf 1892547) (lf 734173610880778264) (lf 13422362668))) (node (node (node (lf 110512261177481) (lf 139651399532616) (lf 110512261177481) (lf 110512261177481)) (lf 35738356244527) (lf 1675405039932162148) (lf 83572547584016)) (node (node (lf 10268876947) (lf 792721504743063564) (lf 10268876947) (lf 10268876947)) (lf 8191291231262545068174) (lf 3285391) (lf 9150404799263056248856)) (node (node (lf 1351843) (lf 91270202982438) (lf 1351843) (lf 1351843)) (lf 16711884953) (lf 3260741) (lf 10603724830)) (node (node (lf 34637904994347) (lf 1062946276330897456) (lf 34637904994347) (lf 34637904994347)) (lf 15906676901) (lf 1597468) (lf 1117009263874179116))))))
set_option maxRecDepth 524288 in
private def p15268 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xafe19082be83730c840dc45378aee14da472c5c70a3d238625484a507c115561d7813f078216742e8810f052e15522bcc5790a59134e26984d107c1237e19284d108f5231e19083349187044c27c44158ae610540aa433186420cc245fc5a50b45227609e8148913705242e7c40f0a390f0e09d810f0786054a2d3ca050255022608784f8810f021c0058088897f10ac25f448d8aee169a243c4a70776121c24684cb0b9d131e07d831f098d1ee625387918776132c27445cf89ce16e622b845b07c116461bf81328af317442ce45558a5a054a2a9c12102bd11ce1bf84728a8b050c05a815c8a83168c2d285728a6b0dec21984c489f717442e744d7876e135a27cc3b5050204fc0a944f78b8e164226bc37707cd131e19685910b8e14940a444bf894e0eec21383e109a6115c2734473823604ca21fc3bb0996129c273845b08ae130420bc487091a0f8220ac5a50a69103e2e6852287cf0eac1e443d18a5a17442b643cf84c626ca1e3c13b14060f0e0a4832f8a5a174429042c1876e0f1a15fc3ad06e20cd2103c4a70926080e1b884c0840309ac1b5812c83ff105c20a835483fb12cc27440a781aa027a051c0a3001a029a0f2c43f03bd071620881c507b5078e1a38349078506e61d48334832b0acc1604091811e0292026c2b306520afa014c049065d001e00383d1012201340ca81fd048e07fc01488e6800f001c1e983cf037207940e088ef11d20244470817b035208d411e823f11ce231c47a80f3097206540fe8247045a154c27c85ab0b7a080421141d9897e0d242634007846a239c00381fd048e00a604888e102f608f411f88c711ea03cc23c81e30405001e11a88e7037207940e088ef012223840bd8029047a08fc46388f508f20f9c10184f90a8a16a40ec800707ad080e0dc81e511d2070447784b907ce06a42d585bd0842080624082d3143907f60f2809111c20134472817f0406080447988c30826015c0d341e5809a02440fe819483c313dc004419591d200a402688e5055e1ee2048c1b9035205fc474823d047e08d446388f511ce03cc23c817d0122237c103824b045a155427d8541032e0654207805303c9024602681b902fe07040ef843f088a11ca014c04d11ca16e402688e5047a231c0f08029006222fc26b88f103d6024447041e1809a23940f085788b6f17142db41e183c222fc26bc0431136227405284dd09ae023a165c5bf0b9616b20f0c23d118e078426c88f483c311f402688e503d2238421f889b01f2078411a88e711d20fa416588ec8f1f12e421142cb856a0b2c50b8a1e8b830dbc19a41e389f2154c11641e1809a23940f488e102fe00340f141b9809a23940bf81b90b82063c0068043117e07a40fb81e111c117060dc804d11ca16e61ff857991e207dc0f588bf11c2010c048c091014914fe2e485528a3314042e1405b80b60d5228bc57f09ff16e42e04337856a0b2a0dcc23f11ea0134472817f113608f446388e909fe010c0c78a1307f223b44778329037212e43c783370f2113fe474823511ce08f4463823f11ea22fc0188a1311da0fa615983f106520b041eec0f308f205f42bc857f09f213fc2a985170b8208b4240826501f90f6e02b81a2840f0134472817f040e08140f2c8f3118602540f242718b9214fa0ffc8e111ca07f40ff825311d5078628c88f0809b08f446388e902fe28640de8a1311da0f6c0f088eb009a063c00581a3033e1044123825311de239c1f480f3047e23d419484b908f228a411641e194320f6c5108a24809b08f4463840311ea28640de8a1307f20b9450e88e911de12e41f183d903c223841ed88ed006e0acc0bf81a10346013402b88c301160f7413888eb04a6239c07984790012120451384f687bb091c11e88c7080623d450c81bd14260fe41728a1d11d223bc25c83e307b628944758253145507860de817f03c10f6e0de817f02f623840f0c1e1031e0f6c0ef41e1801600340d183dd03c128860de817f04e223840ef81dd07b600340c7427184e22882515c8e708f2288c514c4810aa6289e2e485bc944b23a451282491441289611e8a19037a284c476823f046a231c47a832907e200dc15988e71446154c27c85790581286650c823f11e9288e079822a8ab313fc2ac45638aa617242b14a1991be2864510c23511cd287e15a804b080a0b1a50ec327065223b415a804b080a0b2228cc43f03c50cde1b883368a03140428c4a1982f208f446388e901e611e4125822d0aa613e42de8a19142623b41f88329143712dc2404a1991d2092c0bc8479047a231c079822d0aa613e42d581a9039223bc1f384b908161072174c5cb0aa900160be81af04960ba4002822c942f0dbc50ac3ad0669284e0bf804b080a063a1e3c3a906da0f1a508c17b00a608240cc4a0f8ba214b2506c3fd09bd03061a085310b8e165205fc0bf002a030236ac26904c609ac36a444380a2102c0cc43c3876e0f0c273839d05f907f646f88e503fa2382200c143004d0ba6205819a85cb0ba41a382e4865f0ad41978401059511062218441074110961be8134884710941e78422941716442e385249413148c2e6859e83cb11140f24a07876a0dac087826b02ae04b4502c52d0ba2146a2eac37f026d04e629a85a50ba904c609c834b0261280e1da813b14030a1c049c11302a5023e04780930741) (q (ReplayFast.packedGroup 6 0x298c0a183b707560f1418e8a4713f5050e3af87c10f9a128c0898a4a80eb1f743c6809303561f545278283099201d4531878d0f82086c15289fa80eb059c318862f02861fdc40281170f1a1f0410d8455042612ac2ea84c5098211cc03a84270476068a109c7c1100a0ecc1de82a50f9a058c25181930152084c27241ab8356097c2798334835704bc09e83af035613cc3b18a630f8a1f4450083d114850cd653187d0835706ac141827f0f8906ae54183a5075e0d8427986390c6e1f1410d82b10ae616942d188e707821a7c18481430ff504be27987da81271f743c68093068a0d240d584cb09d209ec097837506fa0dbc5228335148a0e9427a86ef0fb21ffc3e180fb043622742bbc585056104be3c687dd012606ac2658349068a139c22e84e904f62a042bb8a450b9a0db43ea813d025e10543b0806709f21b943ff47618fc61f843ab83a701f60ec41e146e589f21d743df87f50162281a20ac6e10dd61b3c10d83b1082904be3c68a450f6e04ba2e6ca450b9a200c09e87b5152207f43af457786f21fba0d5c1ab06ea0942295c5770a5517363ec84f50fad06ae0d58a3d151a2a241b68a450ac213c437787e70a461ffa2b0c6f10fd22004291c06709f30e9c07d82dd824e173c44e41ab86f20942049c7dd0f1a06ac52280930836158426582dd066b1f5c401813d0ff207f43da42dd8ac2132c52283af074a13d437787d906ca04f419a8a770ec20a0416e4335827a132c0fe87cf150a04442b785710b9a171c291851f143a1ffc19084990669024e3c687dd0356291404986e5150214b43f287d70ebe1bb41b48067021e04b450284f88dcb28f4544852d875629c2049c78d0fba06ac522852d099607f404986e5025e1edc3da88028f6f0eac50b412f8f1a021c523822714a204bc47147b58dda1f043e6827f093e2932372c78d0dca1f4c3eb87b700ce0eac50b821b010e089c471452d8fba1fc427887f283571f743c681ab0ac21ed4296841b0fae04f43fc826910051fe620d87d70ebe0a0426583bb152229d2296c4cb075e0e9427a87d90ec229dc09e82810ff20b7412f87cf023623c43ff8359151614b42e885210b3a22741e080f9061a04d403e869c8f93113c1f042dd95161f0c296821b05b91ed65278a5b0fdd160e27a87f08ac3094420dc3ab144d094612888071005094627a8a3e83571f743c68a87151e0eec0d587e50fce1f4c1d583e7078a293c134813d02da0c4c3ab86970fc20ed41408a6a83572a3c1dd87dd0f1a2a4c1d583e7078a293c0b683130eb21fc409d83b5060e09a420d836713fa126c25987b50356094450085118a5a0b762e8856d056109463e485110d2506ae11186950d361a4c16688c3022614b429885d10b8e160c2b082dd035609423dac2870f6927f626583bb09ce11942348a4713f92a4e3c687dd150e1fba548c3b508ba1f043fb821b082b02c420a4a8f8f1a1f745438a8f0fce13c43f44a8f8f1a1f7454483b707560f145278307063a0c4c3ac87f109e21a7c3fd82230a2302b42884a8d8fb213c43ed4a89947e200a543ca3d1503132c049c09309ea1f9a049c4f5150204f454684b3075e1f3c13e8a870ec2024c29685d10b3a29dc5444a87874a0ebc54385730b4a168c4738a8911de1a72546c3bb075e13a4273827b08ba2a242ce85a30ba216942968573150e07f427a8a8b8ec21f0c3fc80b102a92a261b083a5075e13d41e083090ff12a1e27a8a858f861f3c12f8a42950713cc3f445578b8a155a540c4f50fb129fe2538a7d86fe298221fc37f087d29ee2198a79892207620a1c167022e0ef405c815d0282050c03b85d4942f0edc0b58a168a2301942884a778776117453ac4e709d612cc151437386e623c20fec3bd054207f2477c3bd08ba02e4273835111dd29ce18f832a94e30edc1e483c514df0c740b74a4584d2099c3774585881e15ba288ca45019a16142e3851094db0eac51387de94d7088c0568415882a0ac2534c5870a19299e07c82be94cb0dfc2604a638956298624884c094bf129c2604a5d8c5a18ac2434a5b94b61fc2478c49911e1296e27a87dc94b3043c09547b585161ed219ac3ad066a295e07c814894ab0ed414e809294a7103c2874a4191ca14422c3c5d10b0d27ee11389fb14820a3414287d094a31e3404388e300c3018403286e6825f1a5c033867a824f04bc19e8126949f0eac515c3b702d228aa526c1111497064c52182510abe15b2524c8e50ae1291e111821b0d2128561908a14948b106c1b38065059a0c2c16e4a4384360a141584a418f6a0a243e24a3f89e2201251ec4f5100f13cc4034a3b86960d4c2604a398952109c25e4a378776129c27445c186420eb424c85c0946b064c4ef4a15891e2852519c35f143923c619083ad11e1174e08b83bd02ce057409b8133016a174a15fc491057d174e07f80768427084c2e985518b761542518c0fb0291068e0d1825a945f12cc3c84553876e28aa1cac39b072a154a03bc07700ea009a516c37d0265159e2e685668abf17442af4a2b86f20f222c9c5d10b260d02514c4ad09620f82513c3b7062e0dd41e24a258ba616362dd858c9443018c0964a1d81f604aa50cc3b707cd285e18e83ca91eb1144479c49709bd23c6082833491df0c5418148ed89561302475c42b07c223a622784cf09bd239e1b0830f0781) (ReplayFast.packedGroup 6 0xb6c20f47e7826a05c2378c3590de1150e28f85428797104c1e542e185c2287a3f2c06d0a1614223f0c6650cc6009a3edc371075a123c19847d9875a0cda3ebc011003e02922c0c791095b12b426585b909d5005e0058017021115e61ac857889fb1ce404e86ae892b05342754475875a12545068330888b28240a5440183de25520a6c44503bd051e0a3838702990e261d68451092a137a18dc18907060f02023c047067105861b0816108e90bc6299858d0a620ed405682cd09fa0e24178411d859a13f205ac11d0169058626583350b0102d605a811f823a058c0b0811f080102f604680bc82bf01fc18d411d828204740af47d3859a03023dac7b502b10c6e21b831b05c91f464f684b513d1169e08785a703451f3e088812a8f970c4c1e445798af21bc23e4c1110f8d0b8e1bd843305c51efe1bb8a6287270e4c29040098a1600223dac32505e500e602a80388ec716e4273476185720e82032c06501991bc61d183c08ddf117417e46ed827e1b9614b81548b7702b42dd818885cf139c25e845304f60b9c17946e382762952370c13b02a50b46168835485cf163c29b815482a30b9c0a84639941e055231bc119010918c622882c68c5f0b3c17e433588a20cd2316c353026518ae21a8a788c4b0dfc311c435098917962d5841c8bc701ec09845d18996173625384e68b9701ec09b45c9886e0c6c11282e503a601242e3c405066d020604084248b8b0d4c09b45a18b1a16822dfc117026d0b9e19f82f0805310cc17382e506a200a420a447b852604fc23d45bb871e05422dbc3ab06e9162e0888265146513b6150815e895f011416342fb91ca0bea050c08d01410f1621a81d886eb0dd41e2444f89660a842764441897a139c13d845302ae0624192c58d0a6508c6257823106490bee298858b089d0bb622082fb05d916d616682f08b630ddc1dc443986da2862218c439091e0eb42184439891e10e21e6c377079916a61c782f08b4b0dd41dc45a387ee0b1a2cdc36f118d16661d4836d0771165e22e85958996139a2c0c36109cd15f626584c68af70e941f3443186e2076419888c7086215aa2bac331118e041c1634439887207622b5c049058d15961fb82c2831706340c58336898712ac26144e5884e23aa227c3b1089d131e4778a7687870ed41e14443874e131a1d7c3af11cd07960c181e4832b0fb40ca417d82fa288a0d8c1b1088505561da8154845b05f4116422f82fa08ba115c17d045506660bc8198832f05e40cb41db82f6076a15ec2b305790bc61d882f0865b0c7c1964159876a05620a8c3b502a1055e1da815685ef0ecc27242f587620bda179c3b105e906261d882f282ef05dc0c445298b4a14a227cc5c509f115862e585be8aab172c2bd454f8b9616d22a6c5bb0a99144e2dd851289fb171c27e43938ba20e4a2a2c5d10ac9148e2e8854e8a3f15ac2d8450b8ad61602283c59b0a15140e2cd850687af17241eb41e18b9207821ebc5a907ad0e4e2cc83928683165c1a044fd8b2a0d02004c503001113e627e8008833705e40cd447b8226054e1da815287cf0d941e0c3af07810f6e1dd83e6879706041ed42c3856a0b0a164c2b505910c96192847a831f05fc0c741a5830206920d3c181034d07760c181dc87930edc1e543c5876e0f221dcc3b7078906860c081a0833f06040cf433986420ce2199c32106650bb615c82ec858b0ad416242c7856a0b1a17fc3b905fd0f361db83cc85a30adc16841df8306077a180c3b906010bf61dc82fc86070ee4181430587720c12276c3bb09d9139e1dd84e689d70eec2754007800e2372119c185046513a608d85d482c70ef40b1415d877a05720afc3bd02bd05861de8160897b0eec274448d895a237a0e2c1810389122626081d9147212944754165877a0592227c151071e0bc220ac37b010710cc25e40398072020a1cac2a107290d8624a84890b710d5e26581fc866b113c514432b8ace14ba11dc3bd0a89084e2db857c836b046c09a40b5816a02dc01341ab9136049a0d1c3b5021e054a097c3a701f62272049c4cf099a0f82030c7dd0f1a024c030837f025e099c374412f8f1a1f74030835701260dfc1b8837b06ee06ac09784cb06920d14273845d146e09ec1d287d5027a068c0fe84150ec2019c27c87bf0fea1d7418485548347024c030835706fe0dc43ee83770f1a0dec0d583a5025e132c1a4834509ce1f5422e823b034618ac291862283471e341ab837106f60dfc2658349068a139c22e83a50476115c22d813d0346084c0d081d906f60dfc1b881a306920d14273834308ce12fc23d8237046a06d43e587bf043628d20dac0fb09f2256c0da896085bb0c7c07d889d14160caa11dc3af0dce1b8c37086eb14860c242ba848d0781084e23e84170c56131c2f141ab8fca1f5c3fe86ed0287019c13384f8825f04bc13384f30de104be09784f30ac10186049814300c1068e2f2862d0a4618920a1c4a714c101d622887c880c3018453d809280c3024c3ee878d00ea068c0a187d50fe61f7414187ef0a5a1f743c6809303461edc53186990446018415885710b8e147c3e386e90fbe04441b4812c8287050c09741a384be099c53186e282870e9427987e90de215840338a1501f20b7203ac0930fba1e3403a825f14c61f1a03ac7f30f1a1f7404981ab0faa0a0c03a878d0552))) (q (q (ReplayFast.packedGroup 6 0x13442e6412b8222099409547cf945216523e0c0b104210fee248848886df0fec19c88c706de12ba242c3f109090b261fb82c88a2f0b5c15e44858652013428b84848edb0ca402685170901152e07280a2802b23dc0e98900801b005400680848a0f11e411640b38166141c2a542d184960b42321c28f078518de13087ce8b4b0c642d2455382da154a28cc3691441120e08c8167016e0572099c1330c6e04c20e9c0f3065211e407e85190905025e265809709cd07360bf81810399069e0e981cf00aa069a2e9c76d0436087c3e042d184e214fc3fb83d3045908161f2840b0fd1066622e85d080a7014c102819883ff07fc1684447888e077a0a8c587141e05421e6c3ad0996137a0abc30d10460c6c2ce815682830c741e641378ba6050409b45f981f60f0a2d0c643067b046c25585fa82af055c0aa833d10590cee2c38a0f0b4101961118064863714cc18d858d06760bca14bc0ab052d062e0c585f8907300d41f442f186160bc2014c37b005120be1b8848f11d9110605680ab105d062625e827b015a0c340c4833d067611041c787b490470c3419f4761816206221ccc39908fd16a60588760867f161c50780ad02ae055419f85a8885310b421447618516055a214c42907c11be619187608dcb09ac37c45bb8442088c3c645a1815a16ec19f82f2870f04fc3724297852e208a108c15504221544299418989ce12f4229827b063605541c3838f078216840c4482d870e0f020a8c0ad02a1208e10c81d704210c6e2998a0f0b1a167418d46e581561b92410c4cb07120d84246c48d0b7117161a485c4865b03ec19644ad89960e24256481f918e0ce41b78a1e895b12b425e4603880a0b2221bc113050e055a0c5c28f0c05057e24c81b880ff01fc21b815f044a062a195c32b04f1064629785330ace15440bc820d0452064412d43d78b0a052a080c383029501e603c810102610e661eb85bc86a302740a542fd83c61174189839707320bf41a884e68b4f09ac2d346398c7215b2401c45d105920061b9889687fb09a4131879e85870ff416147ff89961fee15184bc8103046c04047d5892e207a3e5c3130b3106e61b681b883c7117418987cb03c60ee23dec4b309cd1db63ca82170f191dae1458281102d1d960e3834e858b0b141618a1f007e0fdc0e946ef88c2139a2d1ca4101990a6e1218a1f0af101660cf81a100b207fa149c5a305360a4c42a45a390ce0a7441e42df85be168a1a5c1a7039d06761a5834904b617ec0ce434f88060d3a1fdc3fb07fa0ce22e4c07f0b910c0618a8300833b067401341a3852e068a348c0ab02a918b60eb82788c070a1c14088408bf31db42fc877c84030a0408781a3140a08021aac2b706460d520c5c18b03a518061a4862c8bf706140c0825a8bf30a0434840738c02180c01340718bf617e4013400180e2000403945cb8236172a348c27d05061dd227ec4fd0fa90a5614482948ca30a7c3b545b18776194201cc1c30071025604a81dc89db0ddc52f43a1824213b20cac03503290bb61d585b0812f0e8404b82ec826f059c08b8137047601da328c323056e0dfc25383548af30db41d48330888b071c0c7444387ea27cc0fa89e487eb079c0f789fe87e70eec19182b704b312cc12c43e3860e0b8c33083090cbd0e8e18a839185720adc37742e3856a0adc171434d8746111437843458ca209d61bf8a6284e707241fc425d86fe0c8c15b84ab04b3046c1aa41538af2054a0d9c2b50fb506c6090825c82f309d41c88272820b0d7c22140e786f20f6a06dc0db0f7a02ac34d40db816202b434840d382f206c201cc0dd007100ce0198765068a048c12c823d048204143ff88b7115e200c0d9834d018a22b406d80d31132229401680e6869b0f8c1fa83f31176011419b43458eca0edc1de8171069906ce0d9834487f30fe41a7c043031d0d1645788b3036e1fec44c4259876e0d3c1de8345100204ca019c25900660d363ff88ac80670edc1de834d006603640b9403384b200cc3ff88a4869b09641a687ff11650d363ff834c84b300cc4108259076e0ef40b980d90556228a3fec41103411f9e23c822e8983090426040338066208a073c0e702ed00ce3ff8032834704fc0d1477787f2072c01e818e806700cc45082ab113d00ce019825911660d3615788b684b30ab415588b081cf013c42c853c80671ddc1db834f077a0d1406280e70ffa00cc41c87e7069a0d3c11b825890731ff41db83bd116e22640db804f107222e41f9817702e214f409188598a0601a241cc3b7069e0ef41a282410fcd1ff61a683b7069e0ef41a28171026a08f411b88af04b309643fe48238ffe22b4410c2ab1155207e24583e090171d243a584ef0e9906ce45b81b3115d20060b980db02691ff61dd83bd1002202c14a87818ffa1e02405c80107760ef43b78845053620e23fdc7fb1159201e40f882309de2082402c41303411fe602b819e8ecb1fe43b2476b851e0a74405476587760ef43b5881b051e1d923b5c3bb077a0a04141876a807700ec042413982720bda401c777115920061de88010edb0a3c14482830ed920061dd83bd10022104140877490030eec1de827d050e1df23bbc3b7077a05ca14ac29d052a1dda3ffc3bb077a0aa23fec29310b11fee1db83bd01ce05ca3fcc3bb077a0a34145827f0ef91fde028819a8fd3) (ReplayFast.packedGroup 6 0x38649e892f127202f625c80528143015c20c82bb000a07c401688f9044e0374072854311920b940dd87a880af00140f8802d00ae00bc05080bd11f2029c46440bd8142070c20581a907da07c40f581c7047e234c0c388db142212e421040a183520fb40f881eb12d2233c11f81bf014226a44bd899f0972102c2108a1080af00140f5802d036e0f4c205805712d225ec0df823f133e0af44674057836e102c1e9802d0386015c0de897f047e00d44c44057805a00140f5843b03e206dc02b840b0386013c1e981a907da23e42a180bd0a2e152c4b840bd8a16142403781251286090401a897680af102420583ed0596070c07088f9126225944ba80d500ae02f417c897101ee145a070c40b01c10b2e1e989690142061c11f899f057b00d44d440e1837a23ec07089328493028c47c4213837a25fc25c823f1311070e0e188cb037a23220e1c1c3038e2592050c96911fe24dc01e80a0836f06a41f6841f0b5a155415e41879192233c45e88c101c3010c0464053806e1212026c5ad0ac211fa01ac4b907da06ec23f82cb08450016002899307da00d4169802d12ce013411e8037128d001601a82d3005a259c50981a9131e014c4668777037e265c4bc83e50816107c2d5823f046a09c429f899b131a11e40024053931e00b44b38053047e266a029c02d12ce012c50981a9006a0b4c225805312f206f40e085d5132e169c25c8423047a16bc4a385030056049441c4053805a259c50981a9006a0b4c0288053128e00ac092806f0a0a03840bbc0f305a1014e016823d12cd013611e823f128e266c026823f13360ca40bb4035805a259c11e802d12ce00d4466894700a6287c4c94177931e0f74070c2351319014e015802d12ce08fc4cd83eb131e08d409281d3131900d60168967089600f43bb899707ca00d42ea898b0b4e08fc4cd80e1035206fc4bc898f081612e420e85ab04e2014c49a80a181a20282070c23f133617542d38777132e284c4c98235047a26344a3898f08f200dc25c876d05aa265406fc0df105500d601689670eee265c1f2803d088a071c20184051336264c00688fd046a08f401a400d81ba003404f402d83ea07bc4c581f911fa00b446680a781ba028a016c1ef03f223f40fa898b07de112c0c3802d014e12ec2a181b70a96265416b80e1014503de109844c81c3031406a80e5126a265402787e50a2d029e22581ef0a7a029c0708401024a263a07ac0f30fcd03860fa81ef03f223f429e80a7008a00b44c583ef030e05dc29c853b09fe150c07082411335038629f8123046e26342cd83270212007407880f701ea027c28380e1048e092415189908b3711e450d40a783de07e447e81f513160fbc022802d014e05da29ec1b7131d029e29e8503014e166c03440a7809e24d4046c08d014d20e60378001009e031405089348b37031405144bb897625ba2a1c96d03de263a26ec50b0a1201ba25dc9c103de264a200c401128d06561938480806b251c4c6898f065200d41ee8194888b00f4222403f807e18c2210c54308410ffe33f809d0d910cde35f809d0e95032606489bb09762722064c4b7096a26e2023c82b014600c41f48337047a012c01e83ff03d2251c4c988cd019213644cd8329008e1aea1ffc0a310560ffc26c890c87ff028c01883e9066e012c415847d07fd011e26e804687d30fa447e81e711f10fa60f981e912cd0cde4158031014608fc11e83e9066e0ffe4868235120208f447b8903120a00dc19483f109ba074c19c8125096e0abc45e88770eee07621f4c235047a08fc01881e9133626344c789471072264c19bca1f0b82171a018c0a31056262c26e88ff03da25a426c83ff047a25244448235133a267c01883370b36287a018c9a9129200c41f489a0911326a4023804b13420ca435d809d0e8d20ae2ea80a30b4d17562ea81f703e2262a2eac99903d2269a2d3c8ff121607ac47e450f80f617520a8c74d11621e242d3871109ea224c1d583790aa60ee43608307062622243f98101815a04ec04e8221019614342878151081e04022d3c8b10f1204ec1b588a10b4e0a2c41548a1914222da458c8b711621edc36048b18fe622e4388874d114209ac04e81470a4a239445848a181f62282458c8b1024d22e652788b789ea224a450c8a1111d22c603188b09167292415848b1883621fa023c04b008d22be1d0839f03f9113e1d0839f089d22b61d380fb05020f0a288c28104c6144423d41598226128c14e815885e70b3418582f29157133411848a5842e0ac23f4c0fb14e513b624884ec85330a643f4432d874e0cb244fc3770752166424988c70662041c44f48a3893215e2450c0f902bd16d618585b487270ecc1d3831f027a04bc264839282070de41d583b9091e1f6c15f8103113f0b7c0ec489982da135a09bc37f026d0a7e14f8154826b01ec09a469185161a422c8c29908aa132417b4115822a03fc2c848978c56018242cc287050220fa01dc055007505661788158905b142c284806a84b30eec12c47f78fee25a2411c1f113951fde4c581ed11fd1ed608d8117054514ae1d583b886830c7c097852b068118be223814d09cd038607080d502b9134623384d088b311643174563859a0c2c05687b484df09bc2b185068fd304f43164463866a118c2ca45cd85da0eac26584a70dde121c26f44d1897e)) (q (ReplayFast.packedGroup 6 0x1fb407d86e880db1a6410e87ba80d7044c178406987560ee41ed8499008a0dcc0af8107066205bc18c863080ab01543f9405b80b607fa02bc19304be277a02ac4ed000d014e09d810480a312a421384c4807b173c0944007800e1f74128803d112e1c7a01ec7dd000e13cc12888970e4500261d68371091e1222003c7dd0fde13d43f884910f7209ec253853500a211743f7800903b229940038435007a1eec3c6821b04ce0052028c7ef0ba2160a004c00909321fb2004c0090fde1fb43ee84f50c6618d4390804f89960f3419a84e7071216e423180611156013a004c4a70012080c3f6404d84c20132027c4cb008a0cd4273845b1042117c11a81a6809b0444025c12f0b9e28ca022c4990799010e459851880830ac41e88a02807b01843624007800e1faa01cc1a1100a12c42ca400b83421fe40cf83df0016047a01bc021004a051437c40358c720ac2018c3a70bf100be21c8a6f0b3100b603185a30a3100ae1b382f0802b0ac42a086f0801b018c28c821d015e168a004c48f14b9001e3ef83090fdd00161bb852c80070d245384001805a00140f8800111f200244b780450a8607ac4b4854b12e2001c06280dd01aa2324498800303ae0054015802f001a0292017c97307ca10ec26d8977006e16b42a7844c801b22a4453808f001a13540ec82250f2d00ae02282b51152229c1fb87d9014a12bc00f808f099e13342144015808a0ad445488a7037606b44b9896507ee10440c087d901260242001c04f087600544bb8035006225d401780030056250c11b87e712d500de25c82db0376108a018c08b04160bbc05981da805f00c4017846700da25cc28484b90a3e108a01ac08b087615742ac851f0a92076c1058975006200bc233878f12e500be16d802e806306ec017c46712e50056045804f02f608e4120896b128603cc092802b002a151c0ed820b041225d44b2802f0ab6140c280806900d603f40dd82d3064e0b244b9402f809e08ac117824707aa201401b81a90a0a01a200ac55709f20f54117400d89aa12dc4bb4007805a001400081f104910006004800503e207ac00089a1120a001c2a589bc800f08f40f589a103e2241413989bf008608fc4e189b509720fac4a78007031e08d41ec89ad08f203cc00688d50072260c20581af005d00360dd8014800f07c4482823f03d6268413989bf0352071c0de88d5130608d40064001800a07ac016804b142608f411f81a9046a001c4cf89a9129226741f5847901e600044d18031134a072c0e088cf12f60494015817700a2141428a806f01fa0b4c1938602806303cc23c83eb035212e400a88cf037e25ec205802f8496107411682e90b59005625c802e8003012c50981a905be287c2e382e1006226941698327119e031425c8481024a000428185c2800f101411a8a13035208fc11e81f1088a07240de8015000e152c45e89031212243447b8901006a23ea003c9c5136e26bc4e3800712a2261401ac24b09720494079826e802b284c0de81c9080a111411a81a9047e08f421d801512a627244d888d91372261c1f581770b66113200aca13037a10142228235035208fc11e83e5002a070c109898912fa00be16d842308f2013200ac3e50352102c00688d3118a236c46884b900a61792006c40b05b6014410285ab0b5e09c429f850301a6066c0eb800d0496253407a89ba801b26ac4a58125005601ba004c035001a00140f5802d002a25a42a189730012250c092803d12ca0714498802f08de25c2017c04f005e0fb416b8517018e20b201ec943024a07c447c81eb12d200bc1f68051035a152c4b882d709ba145a004c02d002a150c0028035046e09044bb81eb12d207c447c8041011a24c4027800912d611e40518041005e0fb406280e512e20b5c28b857f0a1613fc284806b00da048c1368195021100de0bd808b009e0782004c02f07da0acc0bd801d01e2027c06a80e5126225c4045804f0012145a00ac035001a005411e823f139226e40178953024a00dc11a89b0806f0fb40e94015806a00bc1f6800503e207ac11e8037120623dc092823f046a00544864037847a00bc1f683f9047e072411a899f129226a44ce812503a500d6006800503e207ac01a8037119e22f413988d8806f1ddc4d280a7121100d601688c9005a00140f5896903e2029c47c400d800a07c40f5802d006a0b6416a800d047a00da006c03505b20b4c00281f103d600b40068943118a253447b8949038e00f43b280dd010e0214099823512ae180402a811906fe252c25c894504b606bc12587a080a714fc13881a90386102c125819703ae05f2006c02d000a07c4006803505b20b540f5803792d2015c47c400d806a0b64169800503e207ac11f80371352236c48681c7007a003201bc235006e00d416a82d905a60fb400281f100a6015c45e8907038e03a404381230029015e05180dd01ca235a029c03505aa0b6400281f103d6112c47f88cf01be268a01ac00503d600b401a8969047e08f44d48949017a267a01ac057000a00d4050403981ba015401c81a5010a046c516403583e200d411e823f11ee243405e8902806b10641f682bb056605ec1a7823d046a028c06e80d501ca04c407082e5006a022c46989b7129a26ac017804f0a2e03cc0044035806a255c46d812503761b6201ac4b900a623144a584790069) (ReplayFast.packedGroup 6 0x156091802d0e1500ae015870b00aa048c446405580561c2c130828700aa042c44540558e1603140a782fd1106015443c816f0b6d00ae015888b09ea2234143810b8ba20664229810b110500ae14381130e8e1b8453f888d093e0bf420d8883005621e2091c14f024613c444784cb09ea222c1d581bf00061fea0dfca2f099609ec41287bd10ba114c09f80890a5e14cc2b3858d05fa106c441887901620b3417a838d0c5a001a0dec4f10f7e22320ddc169072a28aa02dc25504ae016a074ca1f01d1029605280068373105c244417d82fa13d4279883682fb20d42788832814b05f44f980a503da27620dbc4ef10e506ce24687ce83530ae415b8013062a0bfa00ec01d035105760eb815c835306a44e941af800226620aec001131e266425b84d91335027e05c8300813304ac04f409583ba025404c815c832f0eb419c409f832e027c0fc8822813f24440f78918803b110c4e681eb13b1003e00e800f013d06b609f832b08f506a61fa89e4834b257c4ae81f512b1067e22783cb02c5066e2438082832f04ac4eb89eb03da24920cac3d70561063e2bb8350830f21643b9827d0ef505de0bb8187139e07c448a418783f207bc48e4177925a276c0f689f682ab055436a817682fb02940f881f9139905ee4fa84b513e105de133825f0dfd020e1bd84a7010505662bc856b0371055e126824b13f105560aa86d70daa1b7a0aac1550f3609943d3415584c21b543d04153881e295a00dc2b7002603d400d845d060905161d283ae828316940b741398a8a15b2099c37f11d904ae09581f303ee07a44e8412b8256245c0f3891e825707ac0fa890e81770a6c0e84021825621d200dc01b004202ea095c151112904a60788172811f023c09489d303d22732094c1f303da2792092c3e90fed047e1b5812a823312cc317410b815a055a07ec2eb08b103de1c8801281eb0e8c00940f3944a0bca078c3ab079214ac1bc816e81d30cc4121833281cb04ec0aa40e3853a128c09c86e281c301f421240138026195a06fc0b1053d037607d8636817b0c742cc40a7874a28c2034c193042a2772009c65d0026029c2ff80dd076e0ad41d584cb00d200dc2f68357114602f206ec66f09e219c2059c27f0c59029e009866f0cba13d4333407381621bb2038c31d02d60b02034c3bb0756132c5278036804b029c4ea89cf03d22452009c65d00d201c41bb8013004a298c2f44025802601c41db825d0c89004e33080690166183403885ed076e04fc15a8013004a008400d87db075600dc26580dd015a01cc3f086710cbe0d6c0ac407180e2199a059c07100d217b4059866681bb22642ed408b82ce022a059c16909ad01c603880b301be0dfc19182b709e6037430b40df80e202cc140813f09e60f8c07080df01b503860a9810b022616c41a240df856e0c8c1bf80dd84b2031e25387fe816701a403885e10cc20ad41f187db09e617bc2fb8359094e132c3b085e680e313cc33880690bda045c2d8400d86160032034c069018e199c03480c701660444038810b09e60374097840f0b3e0f8c37840dd877a036c253835506e20d5c32340b38166004c0128021003606cc3f040b380d2031c1af80dd048e02cc1bd8071027a041409780fb074e012c23e8525081e0b7413388e50b3e076409484350c3e187416b86f080e3181427980710c0d03762ff813d020a012c23e826104ce0f1430c40c7818e0ddc05985ff017b1914088826100260094010801b00961f82039c31705c501a6034860d00e60edc1d580370996036c456860680e701cc06a88ad0c0901ce0448a0f0b3a02f403983e30af502f609f8281017901a609184f300d20014308406982460014279860500d2035206dc2b50fb619e206ac2b50fb619da039c2b500260094010801b0fb601ca038c013004a008400d807101a70a843dc40c7856a124c2bc40bd821e0f8c0a940b389560ef40908354814f029c0f981ed13cd029e49181e712390296489891b03de24a2050c0e30145023e490891303ce246a045c1170a1d021e24588aa810b0cb43f483f1073101be2558622805b0eac2a94007800e00b43ee806d89e20542035c16b0281001e3f8800706ee18a431383ab07f501a61d380fb0c850156056830b059a043c17d8518805b00b43ee404f80d610da016c71d000e01a452786e909c201543f8800700d21edc5278357009e0eac0f1841b04d61f7c3f587bb0616087405787c90059013e00383ab03c6106c2ec85d70d2e1a6c349867b06ce0ec4166849f02221a541a086bb0932013a034c4e100aa1d64034828b0f7501a609d80690fe201b4043806f000e0eac0f184cb076e021401b808f0966022a047c3ab06f20ee426585950f221bbc3ff845708b61ed426f85fb0fa9021609d80070756078c265816f14e202141e48349059a0c1c06d82e680d301a4003408d830205fc0e7408b81b61f1c1318034810f29b4003406f800e0eac2a98a7106921eec3c8827b005e078c042808700dd01b600383ab055a01b42a981e3005e01bc04287bb010f02c43ac406986da01a2037c007075616942a981e3005e29c41a4859508a60214043806f027604f43aa40878eae1b9c01887e2810b1bac3ad80310fe901be04282cd00dd02162c4858f081e14dc0aa875d0d9e0e9c518406f85ea0e0c0378521141e05543ac406f8292)))) (q (q (q (ReplayFast.packedGroup 6 0x374456886281bb001409280dd000a04a6279817e824b1b4c0c3877d0da601343ba40dd89e61b42068c0fb0251003e00b800f01b9015e0aa884104fe205200ac0a31241003e1bf805100ae03145278a7d14f2298c31585bb00c21294219809d054a0684113800f002a0a341448283101100560518922801f031411382a50b760e9c068812502aa00544f0892302ae003c1194155850a09f440d414385120a0c41e41259082212409e830f069900561d38195002a04f4187885a81a31ecc42a886704fa097c0c2405780ae0dfc531862b00c229e452780d109e61af202bc62b00c20dfc5318a790ffa0344113868f0d5a1a940a1805681a3045c0b385bf0eee0a9404a816301a2035c09241438286087411087c482871a7c10b86a481bb03740a182ed0626004c1bb83ab0bd60fea0a1c0dd00d61efc0c4841b0c56055441d884702861e720c4c6a9009a1aba0c2c13d0329037600b818509e6037438641858e22037606e84f3030a061e2558491078a105443187af028621fa0c2c863009a214a06ec0dd02ff05fc2558491078a105442f887b02861eaa0bfc491078a01840bf883d0f3e0a0c0978267043e15da0bfc0d9009a0a24472817f0f450376433813d009a041442a847d095603720c1c4f30e1905fe2b8817881bb10541e280dc82ab03ec06c85cf005504a609d83a702921494472835f07860aac52c402b8056001a06ec8670e2622040a187b281b30d7c06e401d885a28a200bc01701b2046c25985fb003a0de41f981bb010e039c0b6812900bb132c27383ab0ec61184479401d81b212cc00e805d099616540fe845302aa22440c48597110d017600e86bf01b2132c00b84b3003a01742ca84bd08a609ec430813d02aa165c003882903ae085c10880b1110d047610b87c080bb046c25985fb054205fc0b38163033e02e4009805c81b30074428801d01b2005c0738169074e04743c38a030a5e218409ac40f00aa001a08ec01701ce05b40b4801d063e1a341da8a0302260bf420d87ff0a621b0c35b849b06b6047206cc01d10a2007400b80d9000e1e1c09d8187074e280c1e3852f141e03e4207856d06a205e435f87ad026a1ffa0bcc21f038904d61a483530269055600e878681b300741d38007112205540c180d9030a04f441481d7066e06f41a681950a420c1c291854502f21afc186830f10fa221c42882cf08ba092c18180a90419061600e88608307001c00b801d10c203d441482170cd6001c0eb811702ce02540858463131505560c1883f050a206206cc0d9043a08843e140d98d46085c34e4017803a05542f985f501b212cc00b84cb0756021c47a8762819b0bcc53480cc82ab036400e81c706ae03660d2815480970444130804a802f00743878017003a071c0c24017802e007406c81a50e1d036625982a1024212f41cf83a101b205920d2c01d0362069200bc01d0e1e005c00e81bf038f12cc3c8827b00621e1a0dfc017030b00740c380310ee609840c24017802e055600e870e802f007400b827b054205540d8c26110a1055600e8185107e204c097840f0ade06fa00bc35701f6007419381a502aa098415782ab0c9619344b18581002e08f41ec842f0695069600e8851030b0074088804b8096218206cc0d902e9060e13f827d102505fe25982a10361007653f801c8213060c0bf80610fae0262011c1090df90076193801d018e006c248802301a5006e15c801a81a70764213842b097e134c118401d81a612442e8814d0332004c19381d9078a008c21584d108be01842468235046e00740c286fb04be1b6a0c2c0fb04c2099c0d2879903ae1e4a084c25f0db9008e0c28011004605fc0848244838b097c15841c38ea61d9c3bc827f05461dc412f8193116a01644f141c1800e05340eb898a837f229400340cd80c60c2c06640038756000c3ff419d815e0bca02ec1670b960d1c2f1807b023608ec03c80ff016a06740138253016e01720dec13d029506be2c28146828305041ba419183ae0642079c59108aa02bc079419b828e294c0674139827218b2091c3bd067a097409b410b800e02540eb81ae80ab04f41a8402b813a051a006c86f0056223c00681be805700ac3c1805510dd00ae006888b021600ac446410b90de003444580d3109a042c3a3402b89ea21ba006c02b001a223c0cd888d10de06f442684a302461c2c088826100d61aec3a382ed0766106c189887911060da428c82cd0a3614742c9840f07160e041a887ec8337003444784f110dd048e5278783024621ba006c00d00571e0c015886e801b293c38584cb03fa2134088886f04c21edc17e841b0d762094441800d10f1042e1df885d04fa042c412888b09ea22341d286650cc629fc385826106ca066c0cc887911061fb418488a50a820f020dfc4f31115048e015888b00aa042e279888e80ab00ac445805509ea223202ac0550e161994331843e80ab00ac44586650cc613d4446819b10f200ac44584f5111a043c2e8819908a6220c41280b106120c6c2d4402b80aa00ac4468377029e14b202ac02b111a22643a386bb02760154447828f037a213408982ed08360c4c43c88830ac6115441240558056223433286630b9900ae2788123111e1c2c01582fd00aa213444186bb0e8e12cc08d885d015a209414080e5043a06440eb87ec805700ac35d84f51116) (ReplayFast.packedGroup 6 0x15c35d841b05fa1ffc24d86b9000a0d7418f83b50d521ad450181130fa5017636080238046016c004814f01e20eac1db84cb006e1ef4259804989960eac377845b08ae0122011c009029e03c418380070442040400a831310950056002826300450026004801507560c743db852b0692016c26580f50b2a1ffc22d8457010e182c026c7d500ea137a00ac05b09960eac1db8015149e00dc1bc852b009a12cc08d80870bf60172026c015149e1ffc258837909960eac1db80370a560a8c275845708c20126232846909be1f540468108802b017c00a813d00ae0124006401580be005402b800d0cfe0134354405f802a015c00684cb0cfa1a2407d81fd0d4e036428e840f09fa051a015c221031d005602b800d002a04f4015804985fa004c26583ab06ae1ef4078845b08ae118426f847d020a177c3ea402b827a0bf420d8057001a0e9c00280070442027402a85270a2600ac042818e805709f413f880d101e01243794015802a0bf400984b306ae03c4304808700b9005617e841b099600140038221013a00ac02f82b104f61e4427583490a5611a400a405f84c61b92015c00700ae00341d3856d0ade161c207802b06a203ec1c786f50e061c1405785b480b70544002405786e60db41d48005144e00bc0388a190f960ee41838057012e09ac24c80e902be0cc4474857503be11441fb84750142001c0958099073e0ffc113867f01f2051c293851302420db419083b70336032c02f80a90176016c0b2409786da0ea41dc8a19144e126407488e90aea077c22880a10149015e0028057010b098c13586fa80af0ea45138057099601661c4849902b1015e017807100ae0024360405786da0ea41dc8a19000a12640af8331020e0b7c0508007013a24ac25a892680a3059c06e404b862203f2019c4f5000900a622d845708ba004c1f0400f88ba027c1ce84c680170604005400989e20016014800f000a002420d804b06e612640af857901f2041c318800700560114110840f0ade214401982b104c21c3a025c00f0b320c7400486be8093018c18580ce806709f40928868800b0014006804900660dcc0078009112a12642bc815f020e0eac02281410c610126019800906ae2252019c00f06e600bc1b9800f0f6e002435f800f0f96106c00488290012221c10e800908aa02bc38780cd10f9009622a819c803312cc2fd801e801f003c1b98028802f04f409c88a4801f005c00784f30012225200bc0050012003400b8019003600942f9801e804b0014004800d0032005c00d84b3001e0e9426584bd04f6007c30983c301f2012200fc4b30b2a132c1c48361046216e200cc357002f00cc0b8804b002e00cc00d817100120014006802509960e24151857d0b0219cc00c801f0c2602c4061893a806700cc0ba804b800a0024006804503ca001c023866b0083118c23680f680670024002800d002e003c0128033008200243874041800a0024006885106ca03d41d2826102220ac42b8857311ca22fc02b812d078203e402f83070092010423180448093004402284990b8218c40cb4041875a03d41dd832102c20f341b7833501da03bc0ad80968067005c10b8006804b09ec142864d0c9612b200bc0091051003e4488009800a0094007802906e2298c0048017074a1f6c15a82bf01f2031c1e384f300a1002600b8207001213cc30a40098fb60ad4004401786e600cc0b88431018e005c14982a7136500ce3ed82b50c1e0022014c0050019008e1438040802f005c011400f800a003c012c89f0019003e0078005004a13cc0148373001900a606a8175005200cc4178649001100ce24880d510ca19d44268121010e20c40ec842700ea042a014c0330512003415f802901f2098421880070b7602740d782b08067035435d85dd00110096002800d06e6009410387db056a012a012c2071125003e035800f000a003401284f300530dcc3ed82b50be20022012c005001e13cc00682bf0fb6012407c848f075a138441781430862005c15288e9000e174c50981df056215bc2b8840f11ca051c093809b00be00940bb846d005218c2007c06b000a00cc06d8893001a0c841b8848f057e1f6c024800f00970afc07c8371074a298c025889d0a4a2394028871100af0d9431b4051891e0eb41b8864f0911012e24783ad06e219642444033800a081c006402d904e213c0c987aa802f0984133879e801f022c0b38133077a0a9402b8059016a2604327864103261882002c04b0066001400b8085005a03c418980bf0552003c35f80510f0e20a44438441043a115449f846912810216002870f009600140688786809700cc0078a4f000a1c3c002804b000a2184334866d07260a0c264813d025e14842a28279087a041413b84790a4a13dc27d83a706be0b741f883b308fe02142de84a10a7e0bdc283840d021a0d02092c289050620fa06ec07b0b7d0146146828f0ed100ce00784f3000a2242007c017112a0016002800f06fe01442488a790c560492007c00504ea03740078017031600cc3158061025213cc42741299406283c2b6817909e61eaa019c00f000a0374315803306fe13cc0e140dd802e003c002837f14c6062c06e412585da0eac189846b08de23a4009810903710376315806114c61e2442987af14060f440bc4005801e005c00280dd03061c4406ec0050252)) (q (ReplayFast.packedGroup 6 0x41402d8709149e1dfa00bc0150006215c00882fd002600e42e6887309960eac26f88e908a2010419a803308be06cc3b1814d103a08d404381d7002e1f4410a87a4802b005426b801500221d2c1d580e706ea0f2439f87390d921d0c00f87150402018c18e8682803f007c3db8682803f00541d583750e86004407386c900421cfa00ac011002a13b43a54015803e05b4364816b0e2a1cfc2ff85fd00220eac39c814104021d0c033871b005e0c741128a71004a0d2400a401f802213b400f814f02de1cfc34180110e96001c39c82210502144439a84b302361cac0558191070d007e00f86830e7e1c540b486c9004300441ab80070e721cd41108042803f106c3a140118022000c43a801f006a0eac2a9803100221efc44f80030e1200840064035803e004401884d702de000c359877f0206012400187bf10ae210c3ee8055065e1b8a018c01f0022106c0358a4f00061efc44f87dd000a000c3598709001a21ac4218063007900962b282c308ed008600188430efe0a740184011803e0ddc008806b113214b2008c01f00220bb418383770e7e1a0c3a686c90206293c006871508360c4c3a1874506b602b402b850d00ca1c6c03786250e6a126c0274011803e106c3a186830e7e1efc31587390e6a0044021401f8042007c00188728043008401280bd001900961d580210aa6007c00187090f6e00d43bf4021803e000c01086b2803f007c01287170ea2008434287410756154c39d87210d9604fc26480890a5e159c0294025803e00843db8684803f008401283ab0aa6007a012c025000e013439f84f104d61cf438c82810112283c2b682b1042e1cba012c0210f6e007a010c02110e60174010c06d10ea008403680370e7e293c3bf813b08361f2c435886d004a207201bc02106f214ac1838a4f00da1f7439f8049018a215c3bf8055006e148402b886c8043017c439805f0e12017c39f802110ae04f420d886b00c601843e5886d00a22072030c00d009203ec08284b70355017e036805d80061d2a012c025064a037a02dc3b50226127c060847a809b0134363405381661cb201ac03500a5015e19d84e3067d00d625b803480870984088827d0085014624e80f2809b13c4366403d82220d7c07d803d028d00e632d80030bf900b60168781108900b6328802c806b043c09d83a701f6226c519402d852a1dba00cc019005a0102019c3350b2900b631e863b09ea18fa015c80b000621d40db88708047111c273401f8d0e13c4340401982fa201a00bc1cf0826069a008c6830e7e088c38d400980220024393827d0e49004639b872905221cca004c27f050a1cc2002c003013a1aca001c03300120064087800504d6000c0088017099612cc00384bd04f61b84507856d114a209a00cc019000a000c27a87848033001400184f509e200441ab88928023001427a8003104e001c00284f50006005c008802304fe20f2008c009000a09ac00188a50ada15c42af88e5109e132c004800506d609ac24f81110b1618dc127800d01f208a41d68389093217040cb88e9056a0b1c00881b2802f01b400240098066002200ac0390ffd002600284f10056005400f805b005a00d4004811b096617ec00b801b044a006402682c50073132c3de845708b6021c3ea802900ea00e2026c5c9010100d625984cb0006165c3de84530ba6000c3b5813b000a00d413487950f461ec4058821103ae018201ac13b000600d441380b1110900b600186bc803f0054015801700061e2c345802d0996000c00b86110c1e089400f87bd08b6115c043807f0faa00a403a82c5007100b600180170ece00143a9826904361de43b384cb0c22183c3de845b08ae1f543af811903ae2794233817a802b00540164039831a10bc2034015802a000c4274015800600540038217104d00b600b80030f16001400b80030ee2098c2658767050a0a8c3bc875f03ae12544f7402b805a000c01c804d0ed612cc001859508a600ac07285330aa2217c4138297000d01360168009000604ec41a880110ce1a441d381350a5d00e600180c500120dcc01c801500ae001a01cc13b000620f4408884d0f9a1a441d3832f00a900b600b80030f16000c00b87790c22183c0628173000a1d9c10e802d09961ef40e0845b08ae119c3ea80c8805b1de43b3827f0ee20a8c1e7402b815602b44014017800a13c400b4027802602e40d440178066005a011c27d050a205a00bc00900b6005c0b388af02ce009c0b38003000a0ff401c802d12fd005e02d800700120d5c0018057000a014401186a10d561ac402e8263027a005c1c281948047008c001800504c6213a011c3730046000c4088817106209f409e83a70055008e011813d04fe0132028c00300a1017635082850d55015e10b82210d41014604e86bc809b005c1c2802a804f178c07f8051068601ec03c811704760ef407a8225039a009c24180b707360e7c04880ea8047000c42f40098006001427a870c8007001427880570012003406880070756008c0048553029e29c41a48003010e013402d4003800a00241d580230aa6053c001805d0e0e144410b86f6809b0eac26580f50b2a116c22b85eb00990176001870080470014278802280930e9c0064037862603c2011c009029e0eac1db802300ba132c01b805f09661ef4004814f009203c202fc009029e) (ReplayFast.packedGroup 4 0xd340eb8219060e0c340fd886d0896165c22e804b0039004e1d287dd002200140a5840f0b3e003c53d802a801f1acc0a2886a801700043ee8167001629fc009887302ba2072005c001002200ac08b8167047604540128027001618ec03b400190ae1f7400880290046003c0ba8005014621d4009800111fa011c48581d70031003e0118709027a0e943ee802f001e0d5c00a83e70b3e103c0a58149003e21cc421865b013603e424c83ad008a207c13281e50082023a00ac13d074a21cc421886d0222099400b8309002a03e443585c1001900be0148874804700a438483a50046103c2cf83e7092221d40cc808310d60c244364029836e1c243ee80291039008e09e83a5004500a6264813d074a0a642b4852900470524533801e8017045c53f8029054a058c1bf85bf022a02543ee802f0116008c06b81d700161684034861a805311cc2748241046e00a2017c6530caa04da014c37f022e048c25584c3082a096c21a803a804b0dfc2e284c10261008e11d802700ed008625980d3147617ea00fc00d027a029a00ec01d08e1005e44d811e802b28cc2e780a68027053404a835300450046008801500061f72008c01105fa004c00a8003007221b42e684cb083621cc42b805910d60d9c09e800d059a0c7c00b847d092e122c01487bd1086))) (q (q (ReplayFast.packedGroup 3 0x543bf400b800204f400980170afa1dfc53f83a510e621b41b1800b0a5e283c2ce83c1061221ac0a9807d06fa06d43ff835301c1005e008802b0026005c000849114fa29e413a802d085612a4252865d0cb621d442188e10126139403a84c901c606b41cb845303aa112200bc0010efd004e000877f0026148450780158e12068c40e4013805e03d42658001002205c409e83a50296052432d8709013603e400f85c1093201140cb8041066a1bbc01f80ee801f124425380210ffd002e039881c8003215c0008373074a1f7409e800b001b004c002814b081e167c00786b3027a0e940a585270a9a003432e865b103a) (ReplayFast.packedGroup 2 0x1cac0eb87350d92098410b8003056215b4291820f03261c6a002c00b0996001c00084f500060d5c25987bd0036003c38b859708a61cec3968005027e0a0408e874e8017000427980030e99001639081d70e59000639f8857074a1f7409e800b00020dcc00640018002002c09e83a50fba00140a58521141e)) (q (ReplayFast.packedGroup 1 0x43a440038022000400188708003000400187390016001453f8006800b0014003c001000613d43a540058002000c00580050012001c31585d108a6) (ReplayFast.packedGroup 0 0x30022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15268 : (runProg 6 (evenMask 217) (s15268,get4 s15268 0) p15268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  intro h16 h38 h64 h78 h87 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u90 Z1552 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1558 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1563 90) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5498 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1151,(R u113 Z2556 113),(R Z4166 u78 78)⟩,⟨⟨Z187,Z5810,Z187,Z187⟩,Z1575,(R Z2970 u26 26),(R (R Z4758 u78 78) u96 96)⟩,⟨⟨(R u90 Z499 90),(R Z6921 u16 16),(R u90 Z499 90),(R u90 Z499 90)⟩,Z2046,Z3326,Z5001⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7312 u16 16),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 Z2298 45),Z3641,(R Z5276 u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5548 u87 87) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1215,Z2652,Z4310⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z6072,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,Z1617,(R u43 Z3016 43),(R Z4821 u87 87)⟩,⟨⟨(R u107 Z557 107),(R Z6972 u92 92),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u109 (R u107 Z2129 107) 109),Z3451,(R (R Z5099 u78 78) u86 86)⟩,⟨⟨(R Z984 u87 87),(R Z7336 u16 16),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u109 Z2328 109),Z3761,Z5360⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5662 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u94 (R u90 Z1352 90) 94),(R u113 Z2718 113),(R Z4418 u87 87)⟩,⟨⟨(R Z351 u87 87),(R Z6732 u16 16),(R Z351 u87 87),(R Z351 u87 87)⟩,(R Z1756 u38 38),(R (R Z3101 u92 92) u128 128),(R (R Z4882 u38 38) u102 102)⟩,⟨⟨(R u109 Z657 109),Z7149,(R u109 Z657 109),(R u109 Z657 109)⟩,(R u43 Z2225 43),Z3500,(R (R Z5154 u78 78) u96 96)⟩,⟨⟨Z1019,(R Z7379 u16 16),Z1019,Z1019⟩,(R Z2457 u16 16),Z3847,(R (R Z5426 u86 86) u87 87)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5729 u38 38) u93 93) u102 102),Z158,Z158⟩,Z1419,(R u120 Z2869 120),(R (R Z4624 u38 38) u102 102)⟩,⟨⟨Z393,Z6812,Z393,Z393⟩,Z1876,Z3211,(R (R Z4952 u86 86) u87 87)⟩,⟨⟨Z774,(R Z7228 u92 92),Z774,Z774⟩,(R u43 Z2247 43),Z3575,(R Z5219 u86 86)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z7504,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R u113 Z2521 113),Z4056,(R Z5474 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5521 u87 87) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1160,(R u49 Z2576 49),(R Z4210 u93 93)⟩,⟨⟨Z193,(R (R Z5822 u38 38) u102 102),Z193,Z193⟩,Z1579,(R u126 Z2978 126),(R Z4773 u93 93)⟩,⟨⟨(R Z507 u78 78),(R Z6927 u16 16),(R Z507 u78 78),(R Z507 u78 78)⟩,Z2054,Z3359,(R (R (R Z5013 u38 38) u96 96) u102 102)⟩,⟨⟨(R Z907 u26 26),(R Z7318 u16 16),(R Z907 u26 26),(R Z907 u26 26)⟩,(R u45 Z2306 45),Z3682,(R (R Z5291 u38 38) u102 102)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5563 u38 38) u87 87) u102 102),Z35,Z35⟩,Z1254,(R u120 Z2660 120),(R (R (R Z4340 u38 38) u86 86) u102 102)⟩,⟨⟨Z300,(R Z6236 u16 16),Z300,Z300⟩,(R (R (R Z1622 u87 87) u93 93) u96 96),(R u107 Z3033 107),(R (R Z4841 u38 38) u102 102)⟩,⟨⟨(R Z587 u16 16),(R Z6997 u92 92),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2175,Z3456,(R (R (R Z5105 u78 78) u87 87) u96 96)⟩,⟨⟨Z989,(R Z7341 u16 16),Z989,Z989⟩,(R u109 Z2356 109),Z3765,(R (R Z5382 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5679,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1361,Z2731,Z4494⟩,⟨⟨Z365,(R Z6764 u16 16),Z365,Z365⟩,Z1781,(R u45 Z3121 45),(R (R (R Z4913 u38 38) u78 78) u102 102)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z7176 u16 16),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u107 Z2229 107),Z3522,(R (R (R Z5167 u38 38) u78 78) u102 102)⟩,⟨⟨Z1028,(R Z7390 u16 16),Z1028,Z1028⟩,(R Z2484 u128 128),Z3866,(R Z5447 u86 86)⟩⟩,⟨⟨⟨Z162,(R Z5751 u93 93),Z162,Z162⟩,Z1431,(R u120 Z2876 120),(R (R Z4637 u38 38) u102 102)⟩,⟨⟨Z398,(R Z6842 u92 92),Z398,Z398⟩,Z1889,(R Z3260 u128 128),(R (R (R Z4958 u38 38) u86 86) u102 102)⟩,⟨⟨Z810,(R Z7295 u16 16),Z810,Z810⟩,(R u43 Z2251 43),Z3595,(R Z5232 u87 87)⟩,⟨⟨Z1098,Z7573,Z1098,Z1098⟩,(R u49 Z2525 49),Z4076,(R Z5480 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5527 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1172,(R u113 Z2605 113),Z4236⟩,⟨⟨(R u65 Z226 65),(R (R Z5829 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1583,(R u126 (R u90 Z2985 90) 126),(R (R Z4799 u86 86) u87 87)⟩,⟨⟨(R u43 Z522 43),Z6934,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u120 Z2081 120),Z3394,(R (R Z5035 u38 38) u102 102)⟩,⟨⟨Z936,(R Z7324 u16 16),Z936,Z936⟩,(R u45 Z2311 45),Z3710,(R Z5324 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5572 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u90 Z1284 90),Z2669,(R Z4352 u86 86)⟩,⟨⟨Z320,(R Z6456 u92 92),Z320,Z320⟩,(R (R Z1646 u16 16) u30 30),(R u107 Z3042 107),(R Z4854 u93 93)⟩,⟨⟨(R Z612 u92 92),(R Z7053 u16 16),(R Z612 u92 92),(R Z612 u92 92)⟩,Z2202,Z3463,(R (R Z5127 u78 78) u93 93)⟩,⟨⟨Z999,(R Z7348 u16 16),Z999,Z999⟩,(R u45 (R u43 Z2393 43) 45),Z3800,Z5398⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5684 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1385,(R u126 (R u120 Z2771 120) 126),Z4512⟩,⟨⟨Z380,(R Z6768 u16 16),Z380,Z380⟩,Z1833,(R u109 Z3143 109),Z4932⟩,⟨⟨(R Z746 u16 16),(R Z7182 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u107 Z2238 107),Z3540,(R Z5191 u78 78)⟩,⟨⟨(R Z1039 u92 92),Z7419,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u49 Z2495 49),Z3881,(R Z5453 u86 86)⟩⟩,⟨⟨⟨Z166,(R (R (R Z5763 u38 38) u96 96) u102 102),Z166,Z166⟩,Z1477,(R (R u120 Z2887 120) u128 128),(R (R Z4648 u38 38) u102 102)⟩,⟨⟨Z406,Z6870,Z406,Z406⟩,Z2018,(R u64 Z3271 64),(R Z4965 u86 86)⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z7301 u16 16),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,(R u107 Z2271 107),Z3616,Z5253⟩,⟨⟨Z1105,(R Z7592 u92 92),Z1105,Z1105⟩,(R u49 Z2530 49),Z4102,(R (R (R Z5485 u38 38) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5539 u87 87) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1204,Z2628,Z4268⟩,⟨⟨(R u65 Z237 65),Z6000,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1587,(R u126 (R u90 Z2991 90) 126),(R (R (R Z4805 u38 38) u86 86) u102 102)⟩,⟨⟨(R u107 Z547 107),Z6959,(R u107 Z547 107),(R u107 Z547 107)⟩,Z2093,Z3418,(R Z5072 u78 78)⟩,⟨⟨Z959,(R Z7328 u16 16),Z959,Z959⟩,(R u109 Z2316 109),Z3733,(R Z5352 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5653 u93 93) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u94 (R u90 Z1340 90) 94),Z2674,(R Z4368 u86 86)⟩,⟨⟨Z335,Z6624,Z335,Z335⟩,(R u113 (R u65 Z1723 65) 113),Z3067,(R (R Z4876 u38 38) u102 102)⟩,⟨⟨(R Z617 u92 92),(R (R Z7058 u16 16) u92 92),(R Z617 u92 92),(R Z617 u92 92)⟩,Z2206,Z3488,(R (R (R (R Z5140 u38 38) u78 78) u93 93) u102 102)⟩,⟨⟨Z1007,(R (R Z7357 u16 16) u92 92),Z1007,Z1007⟩,(R u109 (R u107 Z2419 107) 109),Z3823,(R (R (R Z5421 u86 86) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5716 u93 93) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1409 u92 92),(R u120 Z2816 120),(R Z4550 u93 93)⟩,⟨⟨Z387,(R Z6774 u16 16),Z387,Z387⟩,Z1853,(R u126 (R u94 Z3202 94) 126),Z4943⟩,⟨⟨Z750,Z7189,Z750,Z750⟩,(R u43 Z2243 43),Z3559,(R (R (R Z5214 u38 38) u86 86) u102 102)⟩,⟨⟨Z1065,(R Z7449 u92 92),Z1065,Z1065⟩,(R u113 Z2506 113),(R Z3992 u86 86),(R (R Z5461 u86 86) u93 93)⟩⟩,⟨⟨⟨Z181,(R (R Z5790 u38 38) u102 102),Z181,Z181⟩,(R Z1490 u30 30),(R u49 Z2902 49),Z4692⟩,⟨⟨Z459,(R Z6917 u16 16),Z459,Z459⟩,Z2032,Z3318,(R Z4991 u93 93)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7307 u16 16),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u107 Z2275 107),Z3632,(R Z5263 u93 93)⟩,⟨⟨Z1114,Z7635,Z1114,Z1114⟩,(R u113 Z2552 113),(R Z4142 u78 78),(R Z5491 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5500 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1152,(R u113 Z2557 113),(R Z4168 u78 78)⟩,⟨⟨Z188,(R (R Z5817 u38 38) u102 102),Z188,Z188⟩,Z1576,(R (R Z2971 u26 26) u62 62),(R (R (R Z4760 u38 38) u78 78) u102 102)⟩,⟨⟨Z500,(R (R Z6922 u16 16) u92 92),Z500,Z500⟩,Z2047,Z3327,(R Z5003 u93 93)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7313 u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u45 Z2299 45),Z3652,(R (R Z5286 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5550 u87 87) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1218,(R Z2653 u56 56),(R Z4334 u86 86)⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z6132 u92 92),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,(R (R (R Z1619 u87 87) u93 93) u96 96),(R u43 Z3018 43),(R Z4823 u87 87)⟩,⟨⟨Z565,Z6974,Z565,Z565⟩,(R u109 (R u107 Z2139 107) 109),Z3452,(R (R Z5101 u78 78) u86 86)⟩,⟨⟨(R Z985 u87 87),(R Z7337 u16 16),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u45 Z2330 45),Z3762,(R Z5368 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5664 u38 38) u96 96) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u90 Z1353 90),(R u113 Z2719 113),(R Z4474 u96 96)⟩,⟨⟨(R Z352 u87 87),Z6742,(R Z352 u87 87),(R Z352 u87 87)⟩,(R Z1778 u102 102),(R Z3102 u92 92),Z4886⟩,⟨⟨(R u109 Z659 109),(R Z7173 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u107 Z2226 107),Z3506,(R (R (R Z5157 u38 38) u78 78) u102 102)⟩,⟨⟨Z1021,(R Z7381 u16 16),Z1021,Z1021⟩,Z2479,Z3848,(R (R Z5428 u86 86) u87 87)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5731 u38 38) u93 93) u102 102),Z159,Z159⟩,Z1420,(R u120 Z2870 120),(R (R Z4626 u38 38) u102 102)⟩,⟨⟨Z394,(R Z6819 u92 92),Z394,Z394⟩,Z1884,(R u64 Z3220 64),(R Z4954 u86 86)⟩,⟨⟨Z775,Z7230,Z775,Z775⟩,(R u43 Z2248 43),Z3581,(R Z5221 u86 86)⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R Z7523 u92 92),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,Z2522,(R Z4062 u86 86),(R Z5475 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5522 u87 87) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1164,(R u49 Z2579 49),(R (R Z4222 u38 38) u102 102)⟩,⟨⟨(R u1 Z206 1),(R (R Z5823 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1580,(R u126 (R u90 Z2979 90) 126),Z4779⟩,⟨⟨Z512,(R Z6928 u16 16),Z512,Z512⟩,Z2056,Z3388,(R (R Z5030 u38 38) u102 102)⟩,⟨⟨(R u90 Z923 90),(R Z7320 u16 16),(R u90 Z923 90),(R u90 Z923 90)⟩,(R u45 Z2308 45),Z3683,Z5306⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5565 u38 38) u87 87) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1275 u26 26),(R u120 Z2665 120),(R Z4346 u86 86)⟩,⟨⟨Z308,(R (R Z6256 u16 16) u92 92),Z308,Z308⟩,(R u64 Z1632 64),(R u107 Z3035 107),Z4844⟩,⟨⟨(R Z588 u16 16),(R Z6999 u92 92),(R Z588 u16 16),(R Z588 u16 16)⟩,Z2177,Z3458,(R (R (R (R Z5107 u38 38) u78 78) u87 87) u102 102)⟩,⟨⟨Z995,(R (R Z7343 u16 16) u92 92),Z995,Z995⟩,(R u126 (R u109 Z2358 109) 126),Z3793,(R (R Z5392 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5680 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1362,Z2734,Z4502⟩,⟨⟨(R Z377 u16 16),(R Z6765 u16 16),(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1782 u102 102),(R u126 (R u109 Z3134 109) 126),(R Z4918 u78 78)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z7177 u16 16),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u107 Z2230 107),Z3524,(R (R (R Z5169 u38 38) u78 78) u102 102)⟩,⟨⟨Z1031,Z7411,Z1031,Z1031⟩,(R Z2485 u128 128),Z3868,(R Z5448 u86 86)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5753 u38 38) u96 96) u102 102),Z163,Z163⟩,Z1432,(R u120 Z2878 120),(R (R Z4638 u38 38) u102 102)⟩,⟨⟨Z400,Z6857,Z400,Z400⟩,(R u109 Z1930 109),(R Z3261 u128 128),(R Z4959 u86 86)⟩,⟨⟨Z812,(R Z7296 u16 16),Z812,Z812⟩,(R u43 Z2252 43),Z3613,(R Z5234 u87 87)⟩,⟨⟨Z1099,Z7574,Z1099,Z1099⟩,(R u49 Z2527 49),(R (R Z4090 u38 38) u102 102),(R (R (R Z5481 u38 38) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5529 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1173,(R u113 Z2614 113),Z4242⟩,⟨⟨(R u65 Z227 65),(R (R Z5831 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1584,(R u90 Z2988 90),(R Z4801 u86 86)⟩,⟨⟨(R u43 Z531 43),(R Z6936 u92 92),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u120 Z2083 120),Z3395,Z5050⟩,⟨⟨Z941,(R Z7325 u16 16),Z941,Z941⟩,(R u45 Z2312 45),Z3716,(R Z5328 u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5578 u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1306 u93 93),(R u120 Z2671 120),(R Z4358 u86 86)⟩,⟨⟨Z323,Z6464,Z323,Z323⟩,(R u49 (R u1 Z1688 1) 49),(R u107 Z3044 107),(R (R (R Z4860 u38 38) u96 96) u102 102)⟩,⟨⟨(R Z614 u92 92),(R Z7054 u16 16),(R Z614 u92 92),(R Z614 u92 92)⟩,Z2203,Z3464,(R (R Z5128 u78 78) u96 96)⟩,⟨⟨Z1000,(R (R Z7354 u16 16) u92 92),Z1000,Z1000⟩,(R u45 (R u43 Z2394 43) 45),Z3810,Z5411⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5686 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1397,Z2787,(R (R Z4514 u93 93) u96 96)⟩,⟨⟨Z381,(R (R Z6769 u16 16) u92 92),Z381,Z381⟩,Z1837,(R u109 Z3145 109),Z4936⟩,⟨⟨(R Z747 u16 16),(R Z7183 u16 16),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u107 Z2240 107),Z3553,Z5203⟩,⟨⟨(R Z1041 u92 92),(R Z7424 u92 92),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u49 Z2496 49),Z3884,(R (R Z5455 u86 86) u93 93)⟩⟩,⟨⟨⟨Z167,(R (R (R Z5765 u38 38) u96 96) u102 102),Z167,Z167⟩,(R Z1487 u30 30),(R u120 Z2889 120),Z4662⟩,⟨⟨(R u1 Z414 1),Z6871,(R u1 Z414 1),(R u1 Z414 1)⟩,Z2020,(R u64 Z3274 64),(R Z4967 u87 87)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z7302 u16 16),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,(R u107 Z2272 107),Z3618,Z5255⟩,⟨⟨Z1107,(R Z7593 u92 92),Z1107,Z1107⟩,(R u49 Z2531 49),Z4110,(R (R (R Z5487 u38 38) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5541 u87 87) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1206,Z2648,(R Z4274 u96 96)⟩,⟨⟨Z247,Z6006,Z247,Z247⟩,Z1588,Z2999,(R Z4806 u86 86)⟩,⟨⟨(R u107 Z548 107),(R Z6961 u92 92),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u120 Z2094 120),Z3432,(R (R (R Z5080 u38 38) u78 78) u102 102)⟩,⟨⟨Z960,(R Z7330 u16 16),Z960,Z960⟩,(R u109 Z2317 109),Z3756,(R Z5353 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5655 u38 38) u93 93) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z1343 90),(R u49 Z2688 49),(R (R Z4382 u87 87) u96 96)⟩,⟨⟨(R Z347 u87 87),Z6648,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1731,(R u64 Z3070 64),(R (R Z4877 u38 38) u102 102)⟩,⟨⟨(R u45 Z622 45),(R Z7060 u16 16),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u43 Z2212 43),Z3493,(R (R Z5145 u78 78) u93 93)⟩,⟨⟨Z1009,(R (R Z7360 u16 16) u92 92),Z1009,Z1009⟩,(R u109 (R u107 Z2420 107) 109),Z3830,(R (R (R (R Z5423 u38 38) u86 86) u87 87) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5724 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1410 u92 92),(R u120 Z2818 120),(R (R (R Z4558 u38 38) u96 96) u102 102)⟩,⟨⟨Z390,(R Z6777 u16 16),Z390,Z390⟩,Z1856,(R u126 (R u94 Z3203 94) 126),(R (R Z4944 u38 38) u102 102)⟩,⟨⟨Z752,(R Z7192 u92 92),Z752,Z752⟩,(R u43 Z2244 43),Z3560,(R Z5215 u86 86)⟩,⟨⟨Z1068,Z7464,Z1068,Z1068⟩,(R u113 Z2507 113),(R (R Z4020 u38 38) u102 102),(R (R Z5463 u86 86) u93 93)⟩⟩,⟨⟨⟨Z184,(R (R Z5791 u38 38) u102 102),Z184,Z184⟩,Z1572,Z2942,(R Z4736 u86 86)⟩,⟨⟨Z472,(R Z6918 u16 16),Z472,Z472⟩,Z2038,Z3320,(R (R Z4994 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7308 u16 16),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u107 Z2276 107),Z3633,(R Z5265 u93 93)⟩,⟨⟨(R Z1119 u30 30),(R Z7644 u92 92),(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R u113 Z2553 113),(R Z4144 u78 78),(R Z5493 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5502 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1154,(R u113 Z2558 113),(R Z4172 u78 78)⟩,⟨⟨Z190,(R (R Z5818 u38 38) u102 102),Z190,Z190⟩,Z1577,(R (R Z2972 u26 26) u62 62),(R Z4765 u78 78)⟩,⟨⟨(R u90 Z501 90),(R Z6925 u16 16),(R u90 Z501 90),(R u90 Z501 90)⟩,Z2048,Z3351,(R Z5005 u93 93)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7314 u16 16),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z2300 45),Z3654,(R (R Z5287 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5560 u38 38) u87 87) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1246 120),(R Z2654 u56 56),(R Z4336 u86 86)⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z6140,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,(R (R (R Z1620 u87 87) u93 93) u96 96),(R u107 Z3028 107),(R Z4825 u87 87)⟩,⟨⟨Z579,Z6978,Z579,Z579⟩,(R u109 (R u107 Z2140 107) 109),Z3454,(R (R Z5103 u78 78) u87 87)⟩,⟨⟨Z986,(R Z7338 u16 16),Z986,Z986⟩,(R u45 Z2333 45),Z3763,(R (R (R Z5374 u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5671 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u90 Z1357 90) u92 92),(R u113 Z2720 113),(R (R Z4484 u38 38) u102 102)⟩,⟨⟨Z353,(R Z6748 u16 16),Z353,Z353⟩,(R Z1779 u102 102),(R (R Z3103 u92 92) u128 128),(R (R Z4906 u78 78) u86 86)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z7174 u16 16),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,(R u107 Z2227 107),Z3517,(R (R (R Z5165 u38 38) u78 78) u102 102)⟩,⟨⟨Z1022,(R Z7383 u16 16),Z1022,Z1022⟩,(R Z2482 u128 128),Z3854,(R (R Z5430 u86 86) u87 87)⟩⟩,⟨⟨⟨Z160,(R Z5738 u93 93),Z160,Z160⟩,Z1423,(R u120 Z2872 120),(R (R Z4628 u38 38) u102 102)⟩,⟨⟨Z395,Z6823,Z395,Z395⟩,Z1886,Z3237,(R (R Z4955 u86 86) u93 93)⟩,⟨⟨Z776,(R Z7293 u16 16),Z776,Z776⟩,(R u43 Z2249 43),Z3589,(R (R Z5224 u87 87) u93 93)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z7568 u92 92),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,(R u49 Z2523 49),(R Z4064 u86 86),(R Z5476 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5523 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1169,(R u49 Z2587 49),(R (R Z4224 u38 38) u102 102)⟩,⟨⟨(R u65 Z221 65),(R (R Z5825 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1581,(R u126 Z2983 126),Z4781⟩,⟨⟨(R u43 Z516 43),(R Z6930 u16 16),(R u43 Z516 43),(R u43 Z516 43)⟩,Z2058,Z3392,(R (R Z5031 u38 38) u102 102)⟩,⟨⟨(R u90 Z924 90),(R Z7321 u16 16),(R u90 Z924 90),(R u90 Z924 90)⟩,(R u45 Z2309 45),Z3684,(R (R (R Z5319 u38 38) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5567 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1278 u26 26),(R u120 Z2666 120),(R Z4348 u86 86)⟩,⟨⟨Z309,(R Z6264 u16 16),Z309,Z309⟩,(R u64 Z1634 64),(R u107 Z3037 107),Z4848⟩,⟨⟨(R Z590 u16 16),Z7012,(R Z590 u16 16),(R Z590 u16 16)⟩,Z2178,Z3460,(R (R Z5112 u78 78) u87 87)⟩,⟨⟨Z997,(R Z7346 u16 16),Z997,Z997⟩,(R u126 (R u109 Z2361 109) 126),Z3794,(R (R Z5394 u38 38) u102 102)⟩⟩,⟨⟨⟨Z88,(R (R Z5681 u38 38) u102 102),Z88,Z88⟩,Z1365,(R (R (R Z2755 u38 38) u56 56) u62 62),Z4504⟩,⟨⟨(R Z378 u16 16),(R Z6766 u16 16),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u43 Z1789 43),(R u126 (R u109 Z3137 109) 126),(R Z4920 u78 78)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z7178 u16 16) u92 92),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R u107 Z2236 107),Z3531,(R (R (R Z5171 u38 38) u78 78) u102 102)⟩,⟨⟨(R Z1036 u92 92),(R Z7413 u92 92),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R Z2486 u128 128),Z3875,(R Z5449 u86 86)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5761 u38 38) u96 96) u102 102),Z164,Z164⟩,Z1433,(R u120 Z2882 120),(R (R Z4639 u38 38) u102 102)⟩,⟨⟨Z402,Z6863,Z402,Z402⟩,(R Z1939 u102 102),Z3263,(R Z4961 u86 86)⟩,⟨⟨Z821,(R (R Z7297 u16 16) u92 92),Z821,Z821⟩,(R u107 Z2269 107),Z3614,(R Z5247 u93 93)⟩,⟨⟨Z1101,Z7576,Z1101,Z1101⟩,(R u49 Z2528 49),(R (R Z4092 u38 38) u102 102),(R (R (R Z5482 u38 38) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5531 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1202,(R u113 Z2616 113),Z4250⟩,⟨⟨(R u65 Z232 65),(R (R Z5836 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1585,(R u126 Z2989 126),(R (R Z4802 u86 86) u93 93)⟩,⟨⟨(R u107 Z542 107),Z6938,(R u107 Z542 107),(R u107 Z542 107)⟩,(R u120 Z2085 120),Z3412,(R (R (R Z5065 u38 38) u78 78) u102 102)⟩,⟨⟨Z957,(R Z7326 u16 16),Z957,Z957⟩,(R u109 Z2313 109),Z3719,(R Z5335 u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5580 u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u94 (R u90 Z1338 90) 94),(R u120 Z2672 120),(R Z4360 u86 86)⟩,⟨⟨Z328,(R Z6538 u92 92),Z328,Z328⟩,(R u113 (R u65 Z1714 65) 113),(R u64 Z3063 64),(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R Z615 u92 92),(R Z7055 u16 16),(R Z615 u92 92),(R Z615 u92 92)⟩,Z2204,Z3465,(R (R (R Z5130 u38 38) u78 78) u102 102)⟩,⟨⟨Z1001,(R (R Z7355 u16 16) u92 92),Z1001,Z1001⟩,(R u45 (R u43 Z2395 43) 45),Z3811,(R (R Z5419 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5701,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1403,Z2807,(R (R Z4516 u93 93) u96 96)⟩,⟨⟨Z382,(R Z6772 u16 16),Z382,Z382⟩,Z1849,(R u126 (R u94 Z3191 94) 126),Z4940⟩,⟨⟨(R Z748 u16 16),(R Z7184 u16 16),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u107 Z2241 107),Z3555,(R (R Z5211 u86 86) u93 93)⟩,⟨⟨Z1042,Z7426,Z1042,Z1042⟩,(R u49 Z2502 49),Z3885,(R (R (R (R Z5456 u38 38) u86 86) u93 93) u102 102)⟩⟩,⟨⟨⟨Z172,(R (R (R Z5767 u38 38) u96 96) u102 102),Z172,Z172⟩,(R Z1488 u30 30),(R (R u120 Z2890 120) u128 128),Z4674⟩,⟨⟨(R u65 Z434 65),Z6872,(R u65 Z434 65),(R u65 Z434 65)⟩,Z2021,(R u64 Z3283 64),(R (R Z4968 u87 87) u93 93)⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z7304 u16 16),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,(R u107 Z2273 107),Z3619,Z5257⟩,⟨⟨Z1108,(R Z7595 u92 92),Z1108,Z1108⟩,(R u49 Z2532 49),Z4112,(R Z5488 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5543 u38 38) u87 87) u96 96) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1209,(R Z2650 u56 56),Z4280⟩,⟨⟨Z261,Z6008,Z261,Z261⟩,Z1591,(R u43 Z3005 43),(R Z4810 u86 86)⟩,⟨⟨(R u107 Z551 107),Z6963,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u120 Z2095 120),Z3433,(R (R (R (R Z5094 u38 38) u78 78) u86 86) u102 102)⟩,⟨⟨Z970,(R Z7332 u16 16),Z970,Z970⟩,(R u109 Z2325 109),Z3758,(R (R Z5355 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5658 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u94 (R u90 Z1350 90) 94),(R u49 Z2700 49),(R Z4402 u87 87)⟩,⟨⟨(R Z349 u87 87),(R Z6715 u16 16),(R Z349 u87 87),(R Z349 u87 87)⟩,(R Z1754 u38 38),(R Z3099 u128 128),(R (R Z4878 u38 38) u102 102)⟩,⟨⟨(R u45 Z628 45),(R Z7066 u16 16),(R u45 Z628 45),(R u45 Z628 45)⟩,(R u43 Z2214 43),Z3495,(R (R Z5147 u78 78) u93 93)⟩,⟨⟨Z1016,(R Z7377 u16 16),Z1016,Z1016⟩,(R u109 (R u107 Z2421 107) 109),Z3842,(R (R Z5424 u86 86) u87 87)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5726 u38 38) u93 93) u102 102),Z139,Z139⟩,(R Z1411 u92 92),(R u120 Z2821 120),(R (R (R Z4560 u38 38) u96 96) u102 102)⟩,⟨⟨Z391,Z6787,Z391,Z391⟩,Z1862,(R u126 (R u94 Z3204 94) 126),Z4947⟩,⟨⟨Z772,Z7215,Z772,Z772⟩,(R u43 Z2245 43),Z3561,(R Z5216 u86 86)⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z7489,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,(R u113 Z2511 113),Z4030,(R (R (R (R Z5465 u38 38) u86 86) u96 96) u102 102)⟩⟩,⟨⟨⟨Z185,(R (R Z5793 u38 38) u102 102),Z185,Z185⟩,Z1573,Z2946,(R Z4740 u93 93)⟩,⟨⟨(R Z483 u26 26),(R Z6919 u16 16),(R Z483 u26 26),(R Z483 u26 26)⟩,Z2043,Z3321,Z4997⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7309 u16 16),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u107 Z2277 107),Z3635,(R Z5267 u93 93)⟩,⟨⟨Z1149,(R Z7647 u92 92),Z1149,Z1149⟩,(R u113 Z2554 113),(R (R (R Z4158 u38 38) u78 78) u102 102),(R Z5494 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5507 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1155,Z2574,(R Z4188 u78 78)⟩,⟨⟨Z192,(R (R Z5820 u38 38) u102 102),Z192,Z192⟩,Z1578,(R u126 Z2973 126),(R Z4767 u78 78)⟩,⟨⟨(R u90 Z505 90),(R Z6926 u16 16),(R u90 Z505 90),(R u90 Z505 90)⟩,Z2049,Z3357,(R Z5011 u93 93)⟩,⟨⟨Z883,(R Z7315 u16 16),Z883,Z883⟩,(R u45 Z2301 45),Z3680,(R (R Z5289 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5561 u38 38) u87 87) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R Z1248 u86 86) u87 87) u96 96),(R u120 Z2659 120),(R (R (R Z4338 u38 38) u86 86) u102 102)⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z6234 u16 16),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,(R (R Z1621 u93 93) u96 96),(R u107 Z3031 107),(R Z4838 u93 93)⟩,⟨⟨(R Z586 u16 16),(R Z6996 u92 92),(R Z586 u16 16),(R Z586 u16 16)⟩,Z2155,Z3455,(R (R (R Z5104 u78 78) u87 87) u93 93)⟩,⟨⟨(R Z988 u87 87),(R Z7339 u16 16),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u45 Z2336 45),Z3764,(R Z5379 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5672 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1360,(R u113 Z2725 113),Z4492⟩,⟨⟨Z360,Z6758,Z360,Z360⟩,(R Z1780 u102 102),(R (R Z3104 u92 92) u128 128),(R (R Z4911 u78 78) u96 96)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z7175 u16 16),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u107 Z2228 107),Z3521,(R (R (R Z5166 u38 38) u78 78) u102 102)⟩,⟨⟨Z1027,(R Z7386 u16 16),Z1027,Z1027⟩,Z2483,Z3861,(R (R (R Z5446 u38 38) u86 86) u102 102)⟩⟩,⟨⟨⟨Z161,(R Z5746 u93 93),Z161,Z161⟩,Z1430,(R u120 Z2873 120),(R (R Z4632 u38 38) u102 102)⟩,⟨⟨Z396,Z6833,Z396,Z396⟩,Z1888,(R Z3258 u128 128),(R Z4957 u86 86)⟩,⟨⟨Z808,(R Z7294 u16 16),Z808,Z808⟩,(R u43 Z2250 43),Z3591,(R Z5230 u87 87)⟩,⟨⟨Z1096,Z7570,Z1096,Z1096⟩,(R u49 Z2524 49),(R Z4068 u87 87),(R Z5478 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5525 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1170,(R u49 Z2588 49),Z4234⟩,⟨⟨(R u65 Z225 65),(R (R Z5827 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1582,(R u126 Z2984 126),Z4798⟩,⟨⟨(R u43 Z519 43),Z6933,(R u43 Z519 43),(R u43 Z519 43)⟩,Z2067,Z3393,(R (R Z5033 u38 38) u102 102)⟩,⟨⟨(R Z932 u86 86),(R (R Z7322 u16 16) u92 92),(R Z932 u86 86),(R Z932 u86 86)⟩,(R u45 Z2310 45),Z3688,(R Z5321 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5569 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1279 u26 26),(R u120 Z2667 120),(R Z4350 u86 86)⟩,⟨⟨Z310,Z6320,Z310,Z310⟩,(R u64 Z1643 64),(R u107 Z3041 107),(R (R (R Z4851 u38 38) u93 93) u102 102)⟩,⟨⟨(R Z591 u16 16),(R Z7037 u16 16),(R Z591 u16 16),(R Z591 u16 16)⟩,Z2201,Z3462,(R (R Z5114 u78 78) u87 87)⟩,⟨⟨Z998,(R Z7347 u16 16),Z998,Z998⟩,(R u45 (R u43 Z2383 43) 45),Z3799,(R (R Z5396 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5682 u38 38) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1383,(R u126 (R u120 Z2762 120) 126),Z4510⟩,⟨⟨(R Z379 u16 16),(R Z6767 u16 16),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u107 Z1815 107),(R u126 (R u109 Z3139 109) 126),(R Z4922 u86 86)⟩,⟨⟨Z724,(R Z7181 u16 16),Z724,Z724⟩,(R u107 Z2237 107),Z3536,(R Z5175 u78 78)⟩,⟨⟨(R Z1037 u92 92),Z7415,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u49 Z2490 49),Z3880,(R Z5451 u86 86)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5762 u38 38) u96 96) u102 102),Z165,Z165⟩,(R Z1437 u26 26),(R u120 Z2885 120),(R (R Z4640 u38 38) u102 102)⟩,⟨⟨Z405,Z6869,Z405,Z405⟩,Z2006,(R u64 Z3270 64),(R Z4963 u86 86)⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z7300 u16 16),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,(R u107 Z2270 107),Z3615,(R Z5248 u96 96)⟩,⟨⟨Z1102,(R Z7589 u92 92),Z1102,Z1102⟩,(R u49 Z2529 49),Z4100,(R (R (R Z5483 u38 38) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5537 u87 87) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1203,(R u113 Z2617 113),Z4252⟩,⟨⟨(R u65 Z233 65),Z5856,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1586,(R u126 (R u90 Z2990 90) 126),(R Z4804 u86 86)⟩,⟨⟨(R u107 Z545 107),Z6942,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u120 Z2092 120),Z3417,(R Z5070 u78 78)⟩,⟨⟨Z958,(R Z7327 u16 16),Z958,Z958⟩,(R u109 Z2315 109),Z3724,(R Z5337 u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5585 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u94 (R u90 Z1339 90) 94),(R u120 Z2673 120),(R Z4366 u86 86)⟩,⟨⟨Z331,(R Z6540 u92 92),Z331,Z331⟩,(R u113 (R u65 Z1720 65) 113),(R u64 Z3065 64),Z4873⟩,⟨⟨(R Z616 u92 92),(R Z7056 u16 16),(R Z616 u92 92),(R Z616 u92 92)⟩,Z2205,Z3467,(R (R (R Z5138 u78 78) u93 93) u96 96)⟩,⟨⟨Z1003,(R (R Z7356 u16 16) u92 92),Z1003,Z1003⟩,(R u109 (R u107 Z2409 107) 109),Z3813,(R (R (R Z5420 u86 86) u87 87) u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5709 u38 38) u93 93) u96 96) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1404,(R u120 Z2815 120),(R (R (R Z4524 u38 38) u93 93) u102 102)⟩,⟨⟨Z385,(R Z6773 u16 16),Z385,Z385⟩,Z1850,(R u126 (R u94 Z3193 94) 126),(R Z4942 u96 96)⟩,⟨⟨(R Z749 u16 16),(R Z7186 u16 16),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2242,Z3557,(R Z5213 u86 86)⟩,⟨⟨Z1044,Z7430,Z1044,Z1044⟩,(R u49 Z2505 49),(R Z3990 u86 86),(R (R Z5459 u86 86) u93 93)⟩⟩,⟨⟨⟨Z178,(R Z5776 u96 96),Z178,Z178⟩,(R Z1489 u30 30),(R (R u120 Z2892 120) u128 128),Z4676⟩,⟨⟨(R u65 Z437 65),(R Z6901 u16 16),(R u65 Z437 65),(R u65 Z437 65)⟩,Z2022,Z3317,(R Z4978 u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7305 u16 16),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u107 Z2274 107),Z3620,(R (R Z5258 u93 93) u96 96)⟩,⟨⟨Z1111,Z7608,Z1111,Z1111⟩,(R u113 Z2551 113),Z4120,(R Z5489 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5546 u87 87) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1212,(R Z2651 u56 56),Z4296⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z6064 u92 92),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,Z1592,(R u43 Z3009 43),(R Z4812 u86 86)⟩,⟨⟨(R u107 Z556 107),Z6967,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u45 (R u43 Z2103 43) 45),Z3434,(R (R Z5097 u78 78) u86 86)⟩,⟨⟨(R Z983 u87 87),(R (R Z7333 u16 16) u92 92),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u109 Z2327 109),Z3759,Z5358⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5660 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u94 (R u90 Z1351 90) 94),(R u113 Z2714 113),(R Z4410 u87 87)⟩,⟨⟨(R Z350 u87 87),Z6725,(R Z350 u87 87),(R Z350 u87 87)⟩,Z1755,(R (R Z3100 u92 92) u128 128),(R (R Z4880 u38 38) u102 102)⟩,⟨⟨(R u45 Z634 45),Z7110,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u43 Z2223 43),Z3498,(R (R (R (R Z5149 u38 38) u78 78) u96 96) u102 102)⟩,⟨⟨Z1018,(R Z7378 u16 16),Z1018,Z1018⟩,Z2435,Z3843,(R (R Z5425 u86 86) u87 87)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5727 u38 38) u93 93) u102 102),Z141,Z141⟩,Z1418,(R u120 Z2867 120),(R (R Z4592 u38 38) u102 102)⟩,⟨⟨Z392,Z6800,Z392,Z392⟩,Z1875,(R (R u126 Z3205 126) u128 128),Z4949⟩,⟨⟨Z773,Z7223,Z773,Z773⟩,(R u43 Z2246 43),Z3572,(R Z5217 u86 86)⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z7502 u92 92),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,(R u113 Z2513 113),Z4054,(R (R (R Z5473 u38 38) u86 86) u102 102)⟩⟩,⟨⟨⟨Z186,(R (R Z5795 u38 38) u102 102),Z186,Z186⟩,Z1574,(R (R Z2968 u26 26) u62 62),(R (R Z4743 u38 38) u102 102)⟩,⟨⟨(R u90 Z488 90),(R Z6920 u16 16),(R u90 Z488 90),(R u90 Z488 90)⟩,Z2044,Z3324,Z4999⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7310 u16 16) u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u107 Z2278 107),Z3637,(R (R (R Z5269 u38 38) u96 96) u102 102)⟩,⟨⟨Z1150,(R Z7648 u92 92),Z1150,Z1150⟩,(R u113 Z2555 113),(R (R (R Z4160 u38 38) u78 78) u102 102),(R Z5496 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15268 ok15268)
