import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
set_option maxRecDepth 524288 in
private def s32299 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 222127) (lf 15964957603876) (lf 3589)) (node (lf 7663276581) (lf 14595952257100) (lf 7663276581) (lf 7663276581)) (node (lf 102985) (lf 7472306008916026) (lf 102985) (lf 102985)) (node (lf 120515) (lf 22048425996) (lf 120515) (lf 120515))) (node (node (lf 20573393543) (lf 198981) (lf 8316179042037802) (lf 20573393543)) (node (lf 17064489) (lf 13218604941366) (lf 17064489) (lf 17064489)) (node (lf 8318658068976836) (lf 34144844876) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29152811) (lf 8317824282959884) (lf 29152811) (lf 29152811))) (node (node (lf 14317311564940) (lf 218023) (lf 7331843128985656) (lf 14317311564940)) (node (lf 7664849433) (lf 25004373016) (lf 7664849433) (lf 7664849433)) (node (lf 15725791765) (lf 34415134756) (lf 15725791765) (lf 15725791765)) (node (lf 34557255345) (lf 25544391716) (lf 34557255345) (lf 34557255345))) (node (node (lf 79387) (lf 12803741611038) (lf 79387) (lf 79387)) (node (lf 66944699) (lf 13219120837672) (lf 66944699) (lf 66944699)) (node (lf 63051) (lf 6907425195051016) (lf 63051) (lf 63051)) (node (lf 34559355577) (lf 64022588) (lf 34559355577) (lf 34559355577)))) (node (node (node (lf 83595) (lf 213273) (lf 8390120394250276) (lf 83595)) (node (lf 12867109) (lf 17483252431956) (lf 12867109) (lf 12867109)) (node (lf 28104297097) (lf 33334816826) (lf 28104297097) (lf 28104297097)) (node (lf 64344805) (lf 6485213263710220) (lf 64344805) (lf 64344805))) (node (node (lf 40704651) (lf 216397) (lf 17623369175082) (lf 40704651)) (node (lf 48064147) (lf 17068237844544) (lf 48064147) (lf 48064147)) (node (lf 8389164252632206) (lf 58527752) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16524545476812) (lf 5992632319232014) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 40184467) (lf 201607) (lf 14319978842172) (lf 40184467)) (node (lf 65368729) (lf 28494047256) (lf 65368729) (lf 65368729)) (node (lf 48663) (lf 16246162642992) (lf 48663) (lf 48663)) (node (lf 9023792653377712) (lf 31718955046) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 29568346252) (lf 27431573544) (lf 29568346252) (lf 29568346252)) (node (lf 21998972465200) (lf 15420568410152) (lf 21998972465200) (lf 21998972465200)) (node (lf 104091) (lf 11700580406280) (lf 104091) (lf 104091)) (node (lf 66975419) (lf 67215440) (lf 66975419) (lf 66975419)))) (node (node (node (lf 43324037) (lf 200999) (lf 17615851905062) (lf 43324037)) (node (lf 16009741) (lf 10878116183064) (lf 16009741) (lf 16009741)) (node (lf 54368971) (lf 8742242753765440) (lf 54368971) (lf 54368971)) (node (lf 64869095) (lf 11701117277196) (lf 64869095) (lf 64869095))) (node (node (lf 73231) (lf 210267) (lf 34405906480) (lf 73231)) (node (lf 64309909) (lf 17482165320780) (lf 64309909) (lf 64309909)) (node (lf 28105874121) (lf 58543142) (lf 28105874121) (lf 28105874121)) (node (lf 63299307) (lf 16236883769358) (lf 63299307) (lf 63299307))) (node (node (lf 8138259) (lf 24470429750) (lf 34423760956) (lf 8138259)) (node (lf 33737762475) (lf 17475986542622) (lf 33737762475) (lf 33737762475)) (node (lf 126663) (lf 34421718636) (lf 126663) (lf 126663)) (node (lf 64349909) (lf 24742228016) (lf 64349909) (lf 64349909))) (node (node (lf 18979) (lf 47744566) (lf 18979) (lf 18979)) (node (lf 104131) (lf 17488066179112) (lf 104131) (lf 104131)) (node (lf 48671) (lf 12662653087752) (lf 48671) (lf 48671)) (node (lf 9024756340341950) (lf 8174203796737060) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 37556871) (lf 205107) (lf 17620146888742) (lf 37556871)) (node (lf 44912271) (lf 16513918623774) (lf 44912271) (lf 44912271)) (node (lf 5984586549879670796) (lf 8459669337063496) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 6489413298765205544) (lf 6908800121466892) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 41754247) (lf 199017) (lf 8601228238968880) (lf 41754247)) (node (lf 24878343847) (lf 7047752515075096) (lf 24878343847) (lf 24878343847)) (node (lf 32405562057) (lf 61980268) (lf 32405562057) (lf 32405562057)) (node (lf 15195755089) (lf 12114507882516) (lf 15195755089) (lf 15195755089))) (node (node (lf 9857674860046344) (lf 13425302336536) (lf 17623916009552) (lf 9857674860046344)) (node (lf 17062196791) (lf 8739489411272734) (lf 17062196791) (lf 17062196791)) (node (lf 56994505) (lf 22852686856) (lf 56994505) (lf 56994505)) (node (lf 66973427) (lf 31990537266) (lf 66973427) (lf 66973427))) (node (node (lf 5299825683971458054) (lf 15419385626688) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8036632798268098) (lf 26891292726) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 17622443342032) (lf 17618528405512) (lf 17622443342032) (lf 17622443342032)) (node (lf 17695061950656) (lf 7330466055086116) (lf 17695061950656) (lf 17695061950656))))) (node (node (node (node (lf 9735) (lf 204041) (lf 34402760740) (lf 9735)) (node (lf 14107824677) (lf 17069861826636) (lf 14107824677) (lf 14107824677)) (node (lf 14114132549) (lf 25818595386) (lf 14114132549) (lf 14114132549)) (node (lf 100003) (lf 24732790796) (lf 100003) (lf 100003))) (node (node (lf 27015844485) (lf 206149) (lf 13491852310570) (lf 27015844485)) (node (lf 20905770115624) (lf 47783990) (lf 20905770115624) (lf 20905770115624)) (node (lf 8318657665534092) (lf 33340059726) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 62248619) (lf 8390117173024780) (lf 62248619) (lf 62248619))) (node (node (lf 39660179) (lf 205173) (lf 17618540988472) (lf 39660179)) (node (lf 16257413673) (lf 8457463871340568) (lf 16257413673) (lf 16257413673)) (node (lf 29718055573) (lf 28363487270) (lf 29718055573) (lf 29718055573)) (node (lf 32408720049) (lf 31718430756) (lf 32408720049) (lf 32408720049))) (node (node (lf 81563) (lf 14044987168798) (lf 81563) (lf 81563)) (node (lf 34275683999) (lf 17479744648232) (lf 34275683999) (lf 34275683999)) (node (lf 114397) (lf 8596275067897864) (lf 114397) (lf 114397)) (node (lf 9024343486091480) (lf 31188373566) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 68101) (lf 220441) (lf 17624978221092) (lf 68101)) (node (lf 16012837) (lf 58803808) (lf 16012837) (lf 16012837)) (node (lf 31327621769) (lf 7895069038252096) (lf 31327621769) (lf 31327621769)) (node (lf 62245573) (lf 8174063136557068) (lf 62245573) (lf 62245573))) (node (node (lf 44906123) (lf 216399) (lf 17624979793962) (lf 44906123)) (node (lf 32664022707) (lf 14183093541960) (lf 32664022707) (lf 32664022707)) (node (lf 10892384841) (lf 15972884860936) (lf 10892384841) (lf 10892384841)) (node (lf 31871060172) (lf 17614234994702) (lf 31871060172) (lf 31871060172))) (node (node (lf 78485) (lf 213375) (lf 34411153468) (lf 78485)) (node (lf 8471737907) (lf 33325903896) (lf 8471737907) (lf 8471737907)) (node (lf 6165082517612825622) (lf 15972897443896) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65923827) (lf 23935345706) (lf 65923827) (lf 65923827))) (node (node (lf 57747596) (lf 33337176104) (lf 57747596) (lf 57747596)) (node (lf 34544644785) (lf 14596199980072) (lf 34544644785) (lf 34544644785)) (node (lf 25475669) (lf 8385581150655496) (lf 25475669) (lf 25475669)) (node (lf 130687) (lf 67227752) (lf 130687) (lf 130687)))) (node (node (node (lf 51714693) (lf 208167) (lf 8175441015762982) (lf 51714693)) (node (lf 10562739783616524) (lf 13764334227480) (lf 10562739783616524) (lf 10562739783616524)) (node (lf 54367883) (lf 34141699136) (lf 54367883) (lf 54367883)) (node (lf 64868007) (lf 8315212942824460) (lf 64868007) (lf 64868007))) (node (node (lf 21378702987) (lf 211297) (lf 7331842055243824) (lf 21378702987)) (node (lf 32795871380) (lf 17482433756238) (lf 32795871380) (lf 32795871380)) (node (lf 30253883081) (lf 58548272) (lf 30253883081) (lf 30253883081)) (node (lf 34288819919) (lf 8319473818849294) (lf 34288819919) (lf 34288819919))) (node (node (lf 40185479) (lf 26894737480) (lf 8390123883911230) (lf 40185479)) (node (lf 17205419660442) (lf 8456777481874462) (lf 17205419660442) (lf 17205419660442)) (node (lf 111193) (lf 9638996088840) (lf 111193) (lf 111193)) (node (lf 17075377129684) (lf 27963465776) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 84643) (lf 14044994508858) (lf 84643) (lf 84643)) (node (lf 5840188786643076100) (lf 7471893155181622) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 114335) (lf 8316174478635016) (lf 114335) (lf 114335)) (node (lf 34560930545) (lf 6204153822991396) (lf 34560930545) (lf 34560930545)))) (node (node (node (lf 39657095) (lf 214327) (lf 6486041923969066) (lf 39657095)) (node (lf 62740111) (lf 25002275880) (lf 62740111) (lf 62740111)) (node (lf 31863445189) (lf 8953350061613128) (lf 31863445189) (lf 31863445189)) (node (lf 33483510501) (lf 8386543760207884) (lf 33483510501) (lf 33483510501))) (node (node (lf 7258857692533894) (lf 207209) (lf 8316592432643122) (lf 7258857692533894)) (node (lf 33200369319) (lf 12527360036888) (lf 33200369319) (lf 33200369319)) (node (lf 8459670569720008) (lf 15346766466084) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 15195230769) (lf 16237689075732) (lf 15195230769) (lf 15195230769))) (node (node (lf 9857679021582344) (lf 15419375140888) (lf 17624996046952) (lf 9857679021582344)) (node (lf 50691771) (lf 28495620126) (lf 50691771) (lf 50691771)) (node (lf 65389273) (lf 26342361096) (lf 65389273) (lf 65389273)) (node (lf 64868023) (lf 26354944056) (lf 64868023) (lf 64868023))) (node (node (lf 60640903) (lf 17480969944128) (lf 60640903) (lf 60640903)) (node (lf 8036632797480068) (lf 7473267544726582) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 54887) (lf 8389841758244872) (lf 54887) (lf 54887)) (node (lf 197891) (lf 8597103459721252) (lf 197891) (lf 197891))))) (node (node (node (node (lf 75397) (lf 203021) (lf 7331840444631076) (lf 75397)) (node (lf 14105727497) (lf 15420862808142) (lf 14105727497) (lf 14105727497)) (node (lf 5912387943877872708) (lf 26892341306) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 30724709) (lf 27954028556) (lf 30724709) (lf 30724709))) (node (node (lf 7047339141565572) (lf 211273) (lf 16378081343530) (lf 7047339141565572)) (node (lf 32397157009) (lf 14593531357242) (lf 32397157009) (lf 32397157009)) (node (lf 14918915599) (lf 33341632596) (lf 14918915599) (lf 14918915599)) (node (lf 61707947) (lf 22048950286) (lf 61707947) (lf 61707947))) (node (node (lf 7400970914441363) (lf 211321) (lf 17623372845112) (lf 7400970914441363)) (node (lf 50688695) (lf 7191376222523416) (lf 50688695) (lf 50688695)) (node (lf 8600134121530516) (lf 15349989276714) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34557252305) (lf 22860551206) (lf 34557252305) (lf 34557252305))) (node (node (lf 41760403) (lf 42810398) (lf 41760403) (lf 41760403)) (node (lf 8740698681) (lf 15418957791272) (lf 8740698681) (lf 8740698681)) (node (lf 113307) (lf 11425702497288) (lf 113307) (lf 113307)) (node (lf 9024343482937528) (lf 27968708676) (lf 9024343482937528) (lf 9024343482937528)))) (node (node (node (lf 18092549) (lf 218399) (lf 8315216432485414) (lf 18092549)) (node (lf 28604971) (lf 17074693664880) (lf 28604971) (lf 28604971)) (node (lf 8177095005538440) (lf 27430787136) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 60132005) (lf 17614234470412) (lf 60132005) (lf 60132005))) (node (node (lf 18427023725572) (lf 212309) (lf 8316179847344176) (lf 18427023725572)) (node (lf 48588437) (lf 17069311586376) (lf 48588437) (lf 48588437)) (node (lf 15187877449) (lf 15348102357004) (lf 15187877449) (lf 15187877449)) (node (lf 17074804303) (lf 8174475721856014) (lf 17074804303) (lf 17074804303))) (node (node (lf 55915157) (lf 221567) (lf 34414305340) (lf 55915157)) (node (lf 8202774043) (lf 12803044298782) (lf 8202774043) (lf 8202774043)) (node (lf 126681) (lf 31730751548) (lf 126681) (lf 126681)) (node (lf 125557) (lf 26351274026) (lf 125557) (lf 125557))) (node (node (lf 10069198377858062) (lf 13218609922102) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 34410429616) (lf 17070915889192) (lf 34410429616) (lf 34410429616)) (node (lf 59095757) (lf 12112897269768) (lf 59095757) (lf 59095757)) (node (lf 13449173378055230) (lf 67230830) (lf 13449173378055230) (lf 13449173378055230)))) (node (node (node (lf 6907426824589445) (lf 204075) (lf 13491315439654) (lf 6907426824589445)) (node (lf 62743211) (lf 17062869135384) (lf 62743211) (lf 62743211)) (node (lf 14651005509) (lf 27432884296) (lf 14651005509) (lf 14651005509)) (node (lf 16267922985) (lf 12113434140684) (lf 16267922985) (lf 16267922985))) (node (node (lf 38084231) (lf 218465) (lf 8177091625394224) (lf 38084231)) (node (lf 7664854567) (lf 58794080) (lf 7664854567) (lf 7664854567)) (node (lf 30253883025) (lf 108092) (lf 30253883025) (lf 30253883025)) (node (lf 62772943) (lf 23661142036) (lf 62772943) (lf 62772943))) (node (node (lf 41758343) (lf 33337188472) (lf 17620154753092) (lf 41758343)) (node (lf 97855) (lf 7260783699850270) (lf 97855) (lf 97855)) (node (lf 23374361) (lf 5991119685426184) (lf 23374361) (lf 23374361)) (node (lf 33353331) (lf 32795322416) (lf 33353331) (lf 33353331))) (node (node (lf 84517) (lf 48842298) (lf 84517) (lf 84517)) (node (lf 30789702341) (lf 7190830493237302) (lf 30789702341) (lf 30789702341)) (node (lf 24202299619416) (lf 14311925774344) (lf 24202299619416) (lf 24202299619416)) (node (lf 34560926401) (lf 7330053738222628) (lf 34560926401) (lf 34560926401)))) (node (node (node (lf 6977933276680327) (lf 205113) (lf 8174891796815914) (lf 6977933276680327)) (node (lf 62750351) (lf 27686640680) (lf 62750351) (lf 62750351)) (node (lf 31864494789) (lf 7895482965728332) (lf 31864494789) (lf 31864494789)) (node (lf 17074703682788) (lf 14312462645260) (lf 17074703682788) (lf 17074703682788))) (node (node (lf 28097979023) (lf 201071) (lf 14318368225336) (lf 28097979023)) (node (lf 8668436978558102) (lf 17062862802968) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 8459670569717904) (lf 15349182394404) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 12955629020815408) (lf 17618531551252) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 29165431433) (lf 39863832) (lf 29165431433) (lf 29165431433)) (node (lf 34276212407) (lf 34132786206) (lf 34276212407) (lf 34276212407)) (node (lf 65385113) (lf 67178504) (lf 65385113) (lf 65385113)) (node (lf 13237654830239832) (lf 32797419576) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 5513169417) (lf 15420057501768) (lf 5513169417) (lf 5513169417)) (node (lf 20745735) (lf 8951423500331062) (lf 20745735) (lf 20745735)) (node (lf 124645) (lf 5991120222297100) (lf 124645) (lf 124645)) (node (lf 204035) (lf 6697697108586532) (lf 204035) (lf 204035))))) (node (node (node (node (lf 75399) (lf 198933) (lf 17620146364452) (lf 75399)) (node (lf 10492234942923786) (lf 15421668114516) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5912387943877871624) (lf 8951011720338490) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 28625445) (lf 67180556) (lf 28625445) (lf 28625445))) (node (node (lf 13764334260868) (lf 218441) (lf 17618537318442) (lf 13764334260868)) (node (lf 10774259678340642) (lf 14044580845632) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 6020685853485732878) (lf 8953903038656608) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29678157) (lf 31712663566) (lf 29678157) (lf 29678157))) (node (node (lf 18969802318852) (lf 217465) (lf 13494536666172) (lf 18969802318852)) (node (lf 33470902967) (lf 26883428376) (lf 33470902967) (lf 33470902967)) (node (lf 61017) (lf 34418283562) (lf 61017) (lf 61017)) (node (lf 9023792654438608) (lf 43546662) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 49100427) (lf 24470383656) (lf 49100427) (lf 49100427)) (node (lf 11263474171670576) (lf 17480549957672) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 108235) (lf 17614501858312) (lf 108235) (lf 108235)) (node (lf 33355371) (lf 31193092176) (lf 33355371) (lf 33355371)))) (node (node (node (lf 18098693) (lf 204069) (lf 6908253855309862) (lf 18098693)) (node (lf 28598821) (lf 65111672) (lf 28598821) (lf 28598821)) (node (lf 104011) (lf 28504533056) (lf 104011) (lf 104011)) (node (lf 27577895) (lf 11426239368204) (lf 27577895) (lf 27577895))) (node (node (lf 27552717445) (lf 214359) (lf 15966568216624) (lf 27552717445)) (node (lf 64317077) (lf 15420581003340) (lf 64317077) (lf 64317077)) (node (lf 15192072781) (lf 15347297571854) (lf 15192072781) (lf 15192072781)) (node (lf 12886153900119118) (lf 12663458394126) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 55913093) (lf 26212376600) (lf 16386939738172) (lf 55913093)) (node (lf 33738815155) (lf 15414394376222) (lf 33738815155) (lf 33738815155)) (node (lf 108183) (lf 16248990390376) (lf 108183) (lf 108183)) (node (lf 13096848487663700) (lf 31988440106) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 15281266963606) (lf 14043243649078) (lf 15281266963606) (lf 15281266963606)) (node (lf 35395) (lf 58769448) (lf 35395) (lf 35395)) (node (lf 113357) (lf 8315624722817032) (lf 113357) (lf 113357)) (node (lf 34560929519) (lf 6485353923890212) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 18616839) (lf 198961) (lf 34403285030) (lf 18616839)) (node (lf 50160271) (lf 12528188943390) (lf 50160271) (lf 50160271)) (node (lf 5984586550283113540) (lf 7895894745720904) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16267907625) (lf 8315625259687948) (lf 16267907625) (lf 16267907625))) (node (node (lf 54338191) (lf 200035) (lf 8319478382252080) (lf 54338191)) (node (lf 5588619561984091174) (lf 17488070900856) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 28105347729) (lf 55418960) (lf 28105347729) (lf 28105347729)) (node (lf 123505) (lf 67184660) (lf 123505) (lf 123505))) (node (node (lf 78361) (lf 13421544225816) (lf 8319482677219408) (lf 78361)) (node (lf 8740695583) (lf 8457464676646942) (lf 8740695583) (lf 8740695583)) (node (lf 31765065) (lf 6202638236395528) (lf 31765065) (lf 31765065)) (node (lf 65400563) (lf 25548061746) (lf 65400563) (lf 65400563))) (node (node (lf 30644978820) (lf 13770118172736) (lf 30644978820) (lf 30644978820)) (node (lf 30791801541) (lf 8738942876680246) (lf 30791801541) (lf 30791801541)) (node (lf 34553049809) (lf 16785836374024) (lf 34553049809) (lf 34553049809)) (node (lf 34559345345) (lf 17615046071332) (lf 34559345345) (lf 34559345345)))) (node (node (node (lf 9293625257364484) (lf 217409) (lf 12667216490538) (lf 9293625257364484)) (node (lf 16380783056014) (lf 33323806760) (lf 16380783056014) (lf 16380783056014)) (node (lf 31864494733) (lf 8459669873934412) (lf 31864494733) (lf 31864494733)) (node (lf 17074703681736) (lf 16786373244940) (lf 17074703681736) (lf 17074703681736))) (node (node (lf 28097979017) (lf 209263) (lf 16792278825016) (lf 28097979017)) (node (lf 94777) (lf 24467500056) (lf 94777) (lf 94777)) (node (lf 108227) (lf 14527769911332) (lf 108227) (lf 108227)) (node (lf 32409246417) (lf 22860026916) (lf 32409246417) (lf 32409246417))) (node (node (lf 14868143221908) (lf 17480959458328) (lf 14868143221908) (lf 14868143221908)) (node (lf 50165431) (lf 14592978742312) (lf 50165431) (lf 50165431)) (node (lf 47643) (lf 6274106492733448) (lf 47643) (lf 47643)) (node (lf 13237654558650424) (lf 54566972) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 14105727527) (lf 52512328) (lf 14105727527) (lf 14105727527)) (node (lf 52792967) (lf 33333768246) (lf 52792967) (lf 52792967)) (node (lf 124647) (lf 19900934156) (lf 124647) (lf 124647)) (node (lf 208131) (lf 17616925126692) (lf 208131) (lf 208131)))))) (node (node (node (node (node (lf 5637) (lf 198921) (lf 16239836559396) (lf 5637)) (node (lf 6587435529) (lf 14595960645708) (lf 6587435529) (lf 6587435529)) (node (lf 9816541705) (lf 7894518477127738) (lf 9816541705) (lf 9816541705)) (node (lf 120483) (lf 22316862476) (lf 120483) (lf 120483))) (node (node (lf 27015844487) (lf 200005) (lf 8386547786739754) (lf 27015844487)) (node (lf 29647401) (lf 13768360759350) (lf 29647401) (lf 29647401)) (node (lf 7754883078391948) (lf 8459670142369870) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 62773995) (lf 17620140072972) (lf 62773995) (lf 62773995))) (node (node (lf 14317311564936) (lf 219505) (lf 8176268065409080) (lf 14317311564936)) (node (lf 16255315497) (lf 8949632767390744) (lf 16255315497) (lf 16255315497)) (node (lf 6128983214411523140) (lf 34418280484) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32409232049) (lf 26349701156) (lf 32409232049) (lf 32409232049))) (node (node (lf 8140307) (lf 13216058474526) (lf 8140307) (lf 8140307)) (node (lf 34275686047) (lf 13768878748712) (lf 34275686047) (lf 34275686047)) (node (lf 38427) (lf 8174062599686152) (lf 38427) (lf 38427)) (node (lf 34559349433) (lf 131132) (lf 34559349433) (lf 34559349433)))) (node (node (node (lf 99979) (lf 214297) (lf 8601226628356132) (lf 99979)) (node (lf 16015915) (lf 16522790363232) (lf 16015915) (lf 16015915)) (node (lf 29178038921) (lf 8953897938382906) (lf 29178038921) (lf 29178038921)) (node (lf 61196997) (lf 11288800413708) (lf 61196997) (lf 61196997))) (node (node (lf 44898955) (lf 210255) (lf 8390121199556650) (lf 44898955)) (node (lf 49112723) (lf 50405440) (lf 49112723) (lf 49112723)) (node (lf 8389164252630158) (lf 15346490689544) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32274502884) (lf 11289068849166) (lf 32274502884) (lf 32274502884))) (node (node (lf 76435) (lf 213919) (lf 15969252575292) (lf 76435)) (node (lf 33470902937) (lf 30104666136) (lf 33470902937) (lf 33470902937)) (node (lf 60999) (lf 34415140912) (lf 60999) (lf 60999)) (node (lf 9023792384942256) (lf 31987391526) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 57750676) (lf 27691621416) (lf 57750676) (lf 57750676)) (node (lf 25954185905) (lf 16520084232232) (lf 25954185905) (lf 25954185905)) (node (lf 128667) (lf 6907837511914504) (lf 128667) (lf 128667)) (node (lf 65922747) (lf 31736256616) (lf 65922747) (lf 65922747)))) (node (node (node (lf 51712645) (lf 202023) (lf 12666679619622) (lf 51712645)) (node (lf 28604965) (lf 12527383637016) (lf 28604965) (lf 28604965)) (node (lf 61709003) (lf 32262643776) (lf 61709003) (lf 61709003)) (node (lf 61198023) (lf 6696731814679564) (lf 61198023) (lf 61198023))) (node (node (lf 10611334667) (lf 212315) (lf 7331429738380336) (lf 10611334667)) (node (lf 24742807700) (lf 15420849438798) (lf 24742807700) (lf 24742807700)) (node (lf 30253883085) (lf 55399466) (lf 30253883085) (lf 30253883085)) (node (lf 34288819943) (lf 34396993550) (lf 34288819943) (lf 34288819943))) (node (node (lf 14433815) (lf 26220240950) (lf 8176268870715454) (lf 14433815)) (node (lf 13081846043802) (lf 6556821374921758) (lf 13081846043802) (lf 13081846043802)) (node (lf 102039) (lf 34423815796) (lf 102039) (lf 102039)) (node (lf 65399525) (lf 46168112) (lf 65399525) (lf 65399525))) (node (node (lf 20003) (lf 51211318) (lf 20003) (lf 20003)) (node (lf 100933) (lf 66649128) (lf 100933) (lf 100933)) (node (lf 115423) (lf 6697693350490120) (lf 115423) (lf 115423)) (node (lf 9024756338244798) (lf 8314941286140964) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 39654023) (lf 207155) (lf 8319477040074790) (lf 39654023)) (node (lf 62740135) (lf 41492510) (lf 62740135) (lf 62740135)) (node (lf 5984586550283110412) (lf 30117249096) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 6489413298764681256) (lf 7331012589678604) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 27824823943) (lf 201065) (lf 17623907620912) (lf 27824823943)) (node (lf 25684176551) (lf 8455127409114136) (lf 25684176551) (lf 25684176551)) (node (lf 30253879953) (lf 62504558) (lf 30253879953) (lf 30253879953)) (node (lf 15195755057) (lf 8174888844025876) (lf 15195755057) (lf 15195755057))) (node (node (lf 9857679021583380) (lf 13426107645976) (lf 17624184446032) (lf 9857679021583380)) (node (lf 17062196767) (lf 26885001246) (lf 17062196767) (lf 17062196767)) (node (lf 65385173) (lf 23657996296) (lf 65385173) (lf 65385173)) (node (lf 64874167) (lf 67200050) (lf 64874167) (lf 64874167))) (node (node (lf 10351222038742022) (lf 16518897262656) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 7473132551373956) (lf 8950598866604086) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 17622443339984) (lf 8177086256685064) (lf 17622443339984) (lf 17622443339984)) (node (lf 17695059853504) (lf 8174890991509540) (lf 17695059853504) (lf 17695059853504))))) (node (node (node (node (lf 4650039322884967428) (lf 206089) (lf 8175853064191012) (lf 4650039322884967428)) (node (lf 14103628297) (lf 53560908) (lf 14103628297) (lf 14103628297)) (node (lf 10890807817) (lf 8950049647657018) (lf 10890807817) (lf 10890807817)) (node (lf 8530729332999330) (lf 36730892) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27017941637) (lf 209221) (lf 14316489177130) (lf 27017941637)) (node (lf 50684561) (lf 17479212530742) (lf 50684561) (lf 50684561)) (node (lf 8318658068973708) (lf 8953900622737486) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 65920747) (lf 8601223407130636) (lf 65920747) (lf 65920747))) (node (node (lf 47000211) (lf 207221) (lf 8317830188539960) (lf 47000211)) (node (lf 16257413657) (lf 8738938850148376) (lf 16257413657) (lf 16257413657)) (node (lf 32939281045) (lf 15972892725286) (lf 32939281045) (lf 32939281045)) (node (lf 34557254353) (lf 31986867236) (lf 34557254353) (lf 34557254353))) (node (node (lf 79507) (lf 15419376713758) (lf 79507) (lf 79507)) (node (lf 66944671) (lf 14044563013672) (lf 66944671) (lf 66944671)) (node (lf 113363) (lf 17614233421832) (lf 113363) (lf 113363)) (node (lf 9024343486091448) (lf 31725246526) (lf 9024343486091448) (lf 9024343486091448)))) (node (node (node (lf 3412485) (lf 210207) (lf 6204154091426854) (lf 3412485)) (node (lf 11291149) (lf 58769475) (lf 11291149) (lf 11291149)) (node (lf 31329718921) (lf 26893914176) (lf 31329718921) (lf 31329718921)) (node (lf 62245541) (lf 8314800625960972) (lf 62245541) (lf 62245541))) (node (node (lf 53302923) (lf 203089) (lf 12255704933424) (lf 53302923)) (node (lf 32662972051) (lf 14595410405448) (lf 32662972051) (lf 32662972051)) (node (lf 13040393805) (lf 34418266120) (lf 13040393805) (lf 13040393805)) (node (lf 32274499788) (lf 8314938333350926) (lf 32274499788) (lf 32274499788))) (node (node (lf 55915157) (lf 215423) (lf 15970863194172) (lf 55915157)) (node (lf 8471737899) (lf 8953893374980120) (lf 8471737899) (lf 8471737899)) (node (lf 111315) (lf 16246164740152) (lf 111315) (lf 111315)) (node (lf 64349875) (lf 24740655146) (lf 64349875) (lf 64349875))) (node (node (lf 81439) (lf 99880) (lf 81439) (lf 81439)) (node (lf 25953923248) (lf 15420836846632) (lf 25953923248) (lf 25953923248)) (node (lf 25475661) (lf 8596687384761352) (lf 25475661) (lf 25475661)) (node (lf 13449173917031518) (lf 32005741676) (lf 13449173917031518) (lf 13449173917031518)))) (node (node (node (lf 43330181) (lf 216361) (lf 8316178505166886) (lf 43330181)) (node (lf 46487207) (lf 14176651090968) (lf 46487207) (lf 46487207)) (node (lf 8247326714725514) (lf 7262026287585352) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 60657319) (lf 8385581687526412) (lf 60657319) (lf 60657319))) (node (node (lf 38084235) (lf 213345) (lf 8176266991667248) (lf 38084235)) (node (lf 32797444244) (lf 55648340) (lf 32797444244) (lf 32797444244)) (node (lf 32401366729) (lf 48277048) (lf 32401366729) (lf 32401366729)) (node (lf 66970351) (lf 17623898707982) (lf 66970351) (lf 66970351))) (node (node (lf 48050839) (lf 27431608396) (lf 17623911290942) (lf 48050839)) (node (lf 17205014647962) (lf 24469072926) (lf 17205014647962) (lf 17205014647962)) (node (lf 25473621) (lf 8313150821636104) (lf 25473621) (lf 25473621)) (node (lf 126583) (lf 31184703536) (lf 126583) (lf 126583))) (node (node (lf 85667) (lf 16518895689786) (lf 85667) (lf 85667)) (node (lf 5840189336398889988) (lf 25012237366) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 115297) (lf 17616917786632) (lf 115297) (lf 115297)) (node (lf 34560930529) (lf 6485628801799204) (lf 34560930529) (lf 34560930529)))) (node (node (node (lf 52240007) (lf 219447) (lf 12117460672554) (lf 52240007)) (node (lf 50155151) (lf 25807585320) (lf 50155151) (lf 50155151)) (node (lf 27567950477) (lf 33338486856) (lf 27567950477) (lf 27567950477)) (node (lf 32407669449) (lf 17616918835212) (lf 32407669449) (lf 32407669449))) (node (node (lf 19499129481) (lf 209257) (lf 17623908145202) (lf 19499129481)) (node (lf 25683650215) (lf 12802238992408) (lf 25683650215) (lf 25683650215)) (node (lf 7895689420968080) (lf 14522669618212) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 15195218481) (lf 34398566420) (lf 15195218481) (lf 15195218481))) (node (node (lf 20574972553) (lf 16514591809560) (lf 17624191786092) (lf 20574972553)) (node (lf 34276212411) (lf 30106239006) (lf 34276212411) (lf 34276212411)) (node (lf 59093657) (lf 27952979976) (lf 59093657) (lf 59093657)) (node (lf 8953906156129462) (lf 31186800696) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 15829951136902) (lf 14045667956808) (lf 15829951136902) (lf 15829951136902)) (node (lf 101959) (lf 27696602166) (lf 101959) (lf 101959)) (node (lf 6381115388755739682) (lf 17623360262152) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 199939) (lf 17615851380772) (lf 199939) (lf 199939))))) (node (node (node (node (lf 83589) (lf 203023) (lf 17618535745572) (lf 83589)) (node (lf 14107824649) (lf 54041667) (lf 14107824649) (lf 14107824649)) (node (lf 5911824443228325896) (lf 8950599403475002) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27576901) (lf 31175266316) (lf 27576901) (lf 27576901))) (node (node (lf 13763258682500) (lf 213321) (lf 34404333610) (lf 13763258682500)) (node (lf 32262677136) (lf 48832570) (lf 32262677136) (lf 32262677136)) (node (lf 14918913551) (lf 34146942036) (lf 14918913551) (lf 14918913551)) (node (lf 8812479994762410) (lf 24733315086) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 76309) (lf 213369) (lf 8390123078604856) (lf 76309)) (node (lf 48590489) (lf 7472851201331224) (lf 48590489) (lf 48590489)) (node (lf 8599858840176788) (lf 15352405205034) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34557252273) (lf 23665860646) (lf 34557252273) (lf 34557252273))) (node (node (lf 41760395) (lf 41453086) (lf 41760395) (lf 41760395)) (node (lf 8740698673) (lf 16518473613352) (lf 8740698673) (lf 8740698673)) (node (lf 114379) (lf 8174200038640648) (lf 114379) (lf 114379)) (node (lf 9024343214502072) (lf 31189946436) (lf 9024343214502072) (lf 9024343214502072)))) (node (node (node (lf 9705989) (lf 220447) (lf 17615046595622) (lf 9705989)) (node (lf 28595725) (lf 62998128) (lf 28595725) (lf 28595725)) (node (lf 8177644761352328) (lf 7895481355115584) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8601235784829092) (lf 5992769489751052) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 38083211) (lf 217429) (lf 13080339183664) (lf 38083211)) (node (lf 64320179) (lf 52502600) (lf 64320179) (lf 64320179)) (node (lf 15192072783) (lf 28356671500) (lf 15192072783) (lf 15192072783)) (node (lf 17074802255) (lf 8315213211259918) (lf 17074802255) (lf 17074802255))) (node (node (lf 76421) (lf 51138595) (lf 16248963387452) (lf 76421)) (node (lf 16524801587) (lf 13215362732062) (lf 16524801587) (lf 16524801587)) (node (lf 111255) (lf 67216956) (lf 111255) (lf 111255)) (node (lf 16271074901) (lf 27961892906) (lf 16271074901) (lf 16271074901))) (node (node (lf 10069198377856014) (lf 13426115510326) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17618139967664) (lf 55617576) (lf 17618139967664) (lf 17618139967664)) (node (lf 115421) (lf 6908249828777992) (lf 115421) (lf 115421)) (node (lf 6885977045520137278) (lf 67233908) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 69127) (lf 207147) (lf 14315952306214) (lf 69127)) (node (lf 50160295) (lf 39919640) (lf 50160295) (lf 50160295)) (node (lf 10891856397) (lf 7895482428857416) (lf 10891856397) (lf 10891856397)) (node (lf 16270021193) (lf 6908250365648908) (lf 16270021193) (lf 16270021193))) (node (node (lf 27821153927) (lf 220075) (lf 8317829114798128) (lf 27821153927)) (node (lf 8470687271) (lf 17074680295536) (lf 8470687271) (lf 8470687271)) (node (lf 32401366673) (lf 114236) (lf 32401366673) (lf 32401366673)) (node (lf 66969319) (lf 38828052) (lf 66969319) (lf 66969319))) (node (node (lf 48053911) (lf 83600) (lf 17623375990852) (lf 48053911)) (node (lf 8740697655) (lf 25005945886) (lf 8740697655) (lf 8740697655)) (node (lf 25473609) (lf 8172550771186696) (lf 25473609) (lf 25473609)) (node (lf 31254071) (lf 67199024) (lf 31254071) (lf 31254071))) (node (node (lf 10766853) (lf 48793146) (lf 10766853) (lf 10766853)) (node (lf 27567426181) (lf 7261199237939254) (lf 27567426181) (lf 27567426181)) (node (lf 24202299619408) (lf 15961199507464) (lf 24202299619408) (lf 24202299619408)) (node (lf 34560918209) (lf 8174478674646052) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 70153) (lf 209815) (lf 8315629286219818) (lf 70153)) (node (lf 13080367549582) (lf 28491950120) (lf 13080367549582) (lf 13080367549582)) (node (lf 28105345677) (lf 8458432923343948) (lf 28105345677) (lf 28105345677)) (node (lf 16524007557320) (lf 15961736378380) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 23794621065) (lf 203119) (lf 15967641958456) (lf 23794621065)) (node (lf 8668024526163094) (lf 39866392) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8459670569193616) (lf 28362962980) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 12955628752379952) (lf 17623363407892) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 29173822089) (lf 42807320) (lf 29173822089) (lf 29173822089)) (node (lf 50691743) (lf 12806265531432) (lf 50691743) (lf 50691743)) (node (lf 47699) (lf 5851894024521736) (lf 47699) (lf 47699)) (node (lf 13237654830239800) (lf 67203128) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 14103629349) (lf 16519569137736) (lf 14103629349) (lf 14103629349)) (node (lf 5876288089845695494) (lf 30112530486) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 117443) (lf 6483701435210764) (lf 117443) (lf 117443)) (node (lf 205711) (lf 7331015810904100) (lf 205711) (lf 205711))))) (node (node (node (node (lf 83591) (lf 205077) (lf 8319476771639332) (lf 83591)) (node (lf 49108619) (lf 16521179750484) (lf 49108619) (lf 49108619)) (node (lf 27030030985) (lf 28502960186) (lf 27030030985) (lf 27030030985)) (node (lf 30722629) (lf 5851894561392652) (lf 30722629) (lf 30722629))) (node (node (lf 3938827) (lf 221513) (lf 8317828309491754) (lf 3938827)) (node (lf 10774259140674578) (lf 14182019800128) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 6020685853485730830) (lf 34150087776) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 12814822679300172) (lf 31981100046) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 18977855382532) (lf 219513) (lf 15968447265852) (lf 18977855382532)) (node (lf 33468804761) (lf 27420301336) (lf 33468804761) (lf 33468804761)) (node (lf 45591) (lf 28366108720) (lf 45591) (lf 45591)) (node (lf 9023792654438576) (lf 25544916006) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 40708749) (lf 25812566056) (lf 40708749) (lf 40708749)) (node (lf 21998972991544) (lf 14045636759592) (lf 21998972991544) (lf 21998972991544)) (node (lf 128723) (lf 6204150064894984) (lf 128723) (lf 128723)) (node (lf 33355323) (lf 31729965136) (lf 33355323) (lf 33355323)))) (node (node (node (lf 18106885) (lf 207141) (lf 7330466323521574) (lf 18106885)) (node (lf 16015885) (lf 17488084270200) (lf 16015885) (lf 16015885)) (node (lf 20748875) (lf 8951424842508352) (lf 20748875) (lf 20748875)) (node (lf 29150759) (lf 8314938064915468) (lf 29150759) (lf 29150759))) (node (node (lf 53813901) (lf 217431) (lf 16241447172144) (lf 53813901)) (node (lf 48581269) (lf 16520092639308) (lf 48581269) (lf 48581269)) (node (lf 15192072777) (lf 28357195790) (lf 15192072777) (lf 15192072777)) (node (lf 12886153900117070) (lf 8316175283941390) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 77335) (lf 26213949470) (lf 16799258171452) (lf 77335)) (node (lf 25684694683) (lf 16513910198302) (lf 25684694683) (lf 25684694683)) (node (lf 114375) (lf 34420670056) (lf 114375) (lf 114375)) (node (lf 25579378755668) (lf 32793749546) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 15281266963598) (lf 15419383005238) (lf 15281266963598) (lf 15281266963598)) (node (lf 36419) (lf 17074673999912) (lf 36419) (lf 36419)) (node (lf 49759) (lf 8597099701624840) (lf 49759) (lf 49759)) (node (lf 34560929471) (lf 11429460593700) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 10231303) (lf 197939) (lf 8316590822030374) (lf 10231303)) (node (lf 62750385) (lf 12803066852382) (lf 62750385) (lf 62750385)) (node (lf 5984022775292528652) (lf 8740319682144328) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 6489413298765219912) (lf 8597100238495756) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 41754251) (lf 204131) (lf 8389847126954032) (lf 41754251)) (node (lf 5588619561984091158) (lf 66658430) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32405562061) (lf 58564688) (lf 32405562061) (lf 32405562061)) (node (lf 15195757161) (lf 11289874155540) (lf 15195757161) (lf 15195757161))) (node (node (lf 3361483273) (lf 21917356056) (lf 8389851421921360) (lf 3361483273)) (node (lf 17062723127) (lf 25811255326) (lf 17062723127) (lf 17062723127)) (node (lf 23368217) (lf 10188751906824) (lf 23368217) (lf 23368217)) (node (lf 66974455) (lf 27963990066) (lf 66974455) (lf 66974455))) (node (node (lf 10347921624810502) (lf 14044996081728) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 28642216581) (lf 25817546806) (lf 28642216581) (lf 28642216581)) (node (lf 9022690991124688) (lf 34395420680) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 34557248193) (lf 6486041118662692) (lf 34557248193) (lf 34557248193)))) (node (node (node (lf 9293627404848132) (lf 219457) (lf 6908804147998762) (lf 9293627404848132)) (node (lf 16380783053966) (lf 73768) (lf 16380783053966) (lf 16380783053966)) (node (lf 31867640517) (lf 30118297676) (lf 31867640517) (lf 31867640517)) (node (lf 120427) (lf 34396469260) (lf 120427) (lf 120427))) (node (node (lf 12114126772360) (lf 211313) (lf 34408003640) (lf 12114126772360)) (node (lf 8739122729) (lf 8949357889481752) (lf 8739122729) (lf 8739122729)) (node (lf 124627) (lf 15972892200996) (lf 124627) (lf 124627)) (node (lf 32409246385) (lf 23665336356) (lf 32409246385) (lf 32409246385))) (node (node (lf 7612489329617032) (lf 21918928926) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 25684700831) (lf 17066889341992) (lf 25684700831) (lf 25684700831)) (node (lf 42571) (lf 6485212726839304) (lf 42571) (lf 42571)) (node (lf 34559356601) (lf 60870716) (lf 34559356601) (lf 34559356601))) (node (node (lf 7661178377) (lf 52528712) (lf 7661178377) (lf 7661178377)) (node (lf 60661447) (lf 8953897401511990) (lf 60661447) (lf 60661447)) (node (lf 118467) (lf 6202638773266444) (lf 118467) (lf 118467)) (node (lf 209815) (lf 13078728570916) (lf 209815) (lf 209815)))))) (node (node (node (node (node (lf 9733) (lf 200969) (lf 16377276037156) (lf 9733)) (node (lf 14105727525) (lf 15420594372684) (lf 14105727525) (lf 14105727525)) (node (lf 14114132551) (lf 8457468434743354) (lf 14114132551) (lf 14114132551)) (node (lf 124611) (lf 22853735436) (lf 124611) (lf 124611))) (node (node (lf 27017941639) (lf 202053) (lf 17616926699562) (lf 27017941639)) (node (lf 29655601) (lf 14592994486326) (lf 29655601) (lf 29655601)) (node (lf 8317833031813260) (lf 30118821966) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 65919723) (lf 8319473550413836) (lf 65919723) (lf 65919723))) (node (node (lf 14317311563912) (lf 199029) (lf 8317005554812984) (lf 14317311563912)) (node (lf 16255315481) (lf 7190826466705432) (lf 16255315481) (lf 16255315481)) (node (lf 6128138514200037396) (lf 15348109172774) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34557254377) (lf 27960320036) (lf 34557254377) (lf 34557254377))) (node (node (lf 8140299) (lf 13426109218846) (lf 8140299) (lf 8140299)) (node (lf 50163359) (lf 17067426214952) (lf 50163359) (lf 50163359)) (node (lf 63003) (lf 8314800089090056) (lf 63003) (lf 63003)) (node (lf 34559341241) (lf 26356516926) (lf 34559341241) (lf 34559341241)))) (node (node (node (lf 99987) (lf 217369) (lf 17623904475172) (lf 99987)) (node (lf 12867085) (lf 17072546181216) (lf 12867085) (lf 12867085)) (node (lf 31329723081) (lf 34140126266) (lf 31329723081) (lf 31329723081)) (node (lf 61196965) (lf 6696319497816076) (lf 61196965) (lf 61196965))) (node (node (lf 53287563) (lf 213327) (lf 17623906048042) (lf 53287563)) (node (lf 63796915) (lf 17480554708032) (lf 63796915) (lf 63796915)) (node (lf 8389164117101710) (lf 15346759126024) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16524545476812) (lf 8174063404992526) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 55913107) (lf 210303) (lf 16244131530812) (lf 55913107)) (node (lf 17068248624280) (lf 8742237385056280) (lf 17068248624280) (lf 17068248624280)) (node (lf 36375) (lf 34418286640) (lf 36375) (lf 36375)) (node (lf 30729779) (lf 67193894) (lf 30729779) (lf 30729779))) (node (node (lf 57750668) (lf 30115938344) (lf 57750668) (lf 57750668)) (node (lf 34544647865) (lf 17069842143272) (lf 34544647865) (lf 34544647865)) (node (lf 8811378329097370) (lf 8174474916549640) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 65918651) (lf 32004693096) (lf 65918651) (lf 65918651)))) (node (node (node (lf 39131781) (lf 204071) (lf 6697697377021990) (lf 39131781)) (node (lf 28592653) (lf 12802261546008) (lf 28592653) (lf 28592653)) (node (lf 53843595) (lf 8953348987871296) (lf 53843595) (lf 53843595)) (node (lf 61197991) (lf 7330050516997132) (lf 61197991) (lf 61197991))) (node (node (lf 10611334663) (lf 218459) (lf 8316592164207664) (lf 10611334663)) (node (lf 32797451428) (lf 16520361074766) (lf 32797451428) (lf 32797451428)) (node (lf 32401366733) (lf 58545194) (lf 32401366733) (lf 32401366733)) (node (lf 32409243343) (lf 8316587600804878) (lf 32409243343) (lf 32409243343))) (node (node (lf 40185491) (lf 25812607040) (lf 17618542561342) (lf 40185491)) (node (lf 17205419664554) (lf 6767927609027614) (lf 17205419664554) (lf 17205419664554)) (node (lf 126615) (lf 5779876012365832) (lf 126615) (lf 126615)) (node (lf 65399509) (lf 25547537456) (lf 65399509) (lf 65399509))) (node (node (lf 22051) (lf 17480967322678) (lf 22051) (lf 22051)) (node (lf 11428729413) (lf 6768205708162102) (lf 11428729413) (lf 11428729413)) (node (lf 114383) (lf 7331012052807688) (lf 114383) (lf 114383)) (node (lf 9024755801373886) (lf 8385310030842916) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 43848327) (lf 208179) (lf 8389845784776742) (lf 43848327)) (node (lf 50157199) (lf 17475991305246) (lf 50157199) (lf 50157199)) (node (lf 31864494795) (lf 8742243827507272) (lf 31864494795) (lf 31864494795)) (node (lf 33483510503) (lf 8175437526102028) (lf 33483510503) (lf 33483510503))) (node (node (lf 54337159) (lf 202089) (lf 17624176057392) (lf 54337159)) (node (lf 33201943223) (lf 21246262296) (lf 33201943223) (lf 33201943223)) (node (lf 32401363601) (lf 131155) (lf 32401363601) (lf 32401363601)) (node (lf 15195742769) (lf 8315626333429780) (lf 15195742769) (lf 15195742769))) (node (node (lf 5047131659050690568) (lf 13770107686936) (lf 8390129521055848) (lf 5047131659050690568)) (node (lf 17062194719) (lf 27421874206) (lf 17062194719) (lf 17062194719)) (node (lf 56994457) (lf 24731742216) (lf 56994457) (lf 56994457)) (node (lf 66973415) (lf 48265272) (lf 66973415) (lf 66973415))) (node (node (lf 48057991) (lf 50415168) (lf 48057991) (lf 48057991)) (node (lf 8036082504795268) (lf 8739767510407222) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 52837) (lf 17620139024392) (lf 52837) (lf 52837)) (node (lf 9059871722946752) (lf 8315628480913444) (lf 9059871722946752) (lf 9059871722946752))))) (node (node (node (node (lf 69253) (lf 208137) (lf 8316590553594916) (lf 69253)) (node (lf 7663276553) (lf 53577292) (lf 7663276553) (lf 7663276553)) (node (lf 14112033289) (lf 7472855764734010) (lf 14112033289) (lf 14112033289)) (node (lf 117349) (lf 25538100236) (lf 117349) (lf 117349))) (node (node (lf 27017945737) (lf 206151) (lf 15965762910250) (lf 27017945737)) (node (lf 63275697) (lf 13219141812282) (lf 63275697) (lf 63275697)) (node (lf 106063) (lf 30120394836) (lf 106063) (lf 106063)) (node (lf 62772939) (lf 17623898183692) (lf 62772939) (lf 62772939))) (node (node (lf 47001235) (lf 209269) (lf 17620151607352) (lf 47001235)) (node (lf 16255308313) (lf 25809682456) (lf 16255308313) (lf 16255308313)) (node (lf 8600134121530564) (lf 16246160021542) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 34557254321) (lf 32792176676) (lf 34557254321) (lf 34557254321))) (node (node (lf 79499) (lf 16518888349726) (lf 79499) (lf 79499)) (node (lf 8950050334534814) (lf 14182002491432) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 113355) (lf 5992768952880136) (lf 113355) (lf 113355)) (node (lf 9024343486083256) (lf 31993683006) (lf 9024343486083256) (lf 9024343486083256)))) (node (node (node (lf 5509637) (lf 213279) (lf 11704606938150) (lf 5509637)) (node (lf 28595749) (lf 58820192) (lf 28595749) (lf 28595749)) (node (lf 8177645701663940) (lf 7895343916161088) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 64342725) (lf 8385169370662924) (lf 64342725) (lf 64342725))) (node (node (lf 7118946179815563) (lf 206161) (lf 12668021796912) (lf 7118946179815563)) (node (lf 8527424342803602) (lf 15420044132424) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15187877453) (lf 58529804) (lf 15187877453) (lf 15187877453)) (node (lf 122479) (lf 6485625849009166) (lf 122479) (lf 122479))) (node (node (lf 40184453) (lf 217471) (lf 16245742149692) (lf 40184453)) (node (lf 16525326907) (lf 34131213336) (lf 16525326907) (lf 16525326907)) (node (lf 114393) (lf 34418290744) (lf 114393) (lf 114393)) (node (lf 65922739) (lf 44595242) (lf 65922739) (lf 65922739))) (node (node (lf 10069194215795726) (lf 34142485544) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17618139967664) (lf 54041640) (lf 17618139967664) (lf 17618139967664)) (node (lf 24422989) (lf 17615038731272) (lf 24422989) (lf 24422989)) (node (lf 13449173917023294) (lf 32811051116) (lf 13449173917023294) (lf 13449173917023294)))) (node (node (node (lf 51718789) (lf 197931) (lf 17616925650982) (lf 51718789)) (node (lf 50160299) (lf 14588967954456) (lf 50160299) (lf 50160299)) (node (lf 105037) (lf 7895344989902920) (lf 105037) (lf 105037)) (node (lf 8671741968485542) (lf 17615039779852) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27821153931) (lf 215393) (lf 8317004481071152) (lf 27821153931)) (node (lf 93751) (lf 17483239062612) (lf 93751) (lf 93751)) (node (lf 28105872017) (lf 55406648) (lf 28105872017) (lf 28105872017)) (node (lf 63299279) (lf 22050523156) (lf 63299279) (lf 63299279))) (node (node (lf 41758355) (lf 30115962976) (lf 17624985036862) (lf 41758355)) (node (lf 8809174868251802) (lf 8949358694788126) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 23374409) (lf 5780013451320328) (lf 23374409) (lf 23374409)) (node (lf 33354359) (lf 31721576496) (lf 33354359) (lf 33354359))) (node (node (lf 87715) (lf 17067437518906) (lf 87715) (lf 87715)) (node (lf 5840189336935760900) (lf 8949636793922614) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 12391577405141072) (lf 13074970474504) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 34560930497) (lf 11704338502692) (lf 34560930497) (lf 34560930497)))) (node (node (node (lf 43855495) (lf 220471) (lf 6697148158074922) (lf 43855495)) (node (lf 62750375) (lf 26881331240) (lf 62750375) (lf 62750375)) (node (lf 31863445133) (lf 8953899817431112) (lf 31863445133) (lf 31863445133)) (node (lf 33483510473) (lf 13075507345420) (lf 33483510473) (lf 33483510473))) (node (node (lf 23794622093) (lf 200045) (lf 13081412925496) (lf 23794622093)) (node (lf 6697699689188502) (lf 13214557425688) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 8458639374389392) (lf 14523474927652) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 15194169905) (lf 17617726241812) (lf 15194169905) (lf 15194169905))) (node (node (lf 24870465161) (lf 16518886776856) (lf 17624997095532) (lf 24870465161)) (node (lf 50691767) (lf 8742238190362654) (lf 50691767) (lf 50691767)) (node (lf 65385161) (lf 31174217736) (lf 65385161) (lf 65385161)) (node (lf 127609) (lf 31723673656) (lf 127609) (lf 127609))) (node (node (lf 6587436581) (lf 14183106911304) (lf 6587436581) (lf 6587436581)) (node (lf 20746823) (lf 8740317266225206) (lf 20746823) (lf 20746823)) (node (lf 118501) (lf 17623897135112) (lf 118501) (lf 118501)) (node (lf 201987) (lf 17616119817252) (lf 201987) (lf 201987))))) (node (node (node (node (lf 99973) (lf 206095) (lf 8177090014781476) (lf 99973)) (node (lf 5335924988247820296) (lf 54101582) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 5912387942937561096) (lf 27429214266) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 27576869) (lf 31712139276) (lf 27576869) (lf 27576869))) (node (node (lf 13764332424324) (lf 214345) (lf 8316591358901290) (lf 13764332424324)) (node (lf 91699) (lf 17479749401658) (lf 91699) (lf 91699)) (node (lf 6020685853485732934) (lf 32271032416) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 121453) (lf 37255182) (lf 121453) (lf 121453))) (node (node (lf 11415071251) (lf 214393) (lf 17623909718072) (lf 11415071251)) (node (lf 65368759) (lf 7895063669542936) (lf 65368759) (lf 65368759)) (node (lf 8600133718083732) (lf 16246161070122) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32407659185) (lf 23934297126) (lf 32407659185) (lf 32407659185))) (node (node (lf 49102491) (lf 51199006) (lf 49102491) (lf 49102491)) (node (lf 8740696625) (lf 17068231524392) (lf 8740696625) (lf 8740696625)) (node (lf 128735) (lf 8314937528044552) (lf 128735) (lf 128735)) (node (lf 128635) (lf 31726819396) (lf 128635) (lf 128635)))) (node (node (node (lf 18094597) (lf 198949) (lf 6486041387098150) (lf 18094597)) (node (lf 16015909) (lf 63014512) (lf 16015909) (lf 16015909)) (node (lf 8177645701663880) (lf 27699223616) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 29151847) (lf 6203875723856908) (lf 29151847) (lf 29151847))) (node (node (lf 53811851) (lf 210263) (lf 13492657616944) (lf 53811851)) (node (lf 47008405) (lf 17481628449864) (lf 47008405) (lf 47008405)) (node (lf 13040392777) (lf 29967284236) (lf 13040392777) (lf 13040392777)) (node (lf 12886153900119142) (lf 17615040304142) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 55913093) (lf 34142485539) (lf 16386402865212) (lf 55913093)) (node (lf 8471209515) (lf 13765120643102) (lf 8471209515) (lf 8471209515)) (node (lf 108231) (lf 67223100) (lf 108231) (lf 108231)) (node (lf 16271067733) (lf 31183130666) (lf 16271067733) (lf 16271067733))) (node (node (lf 5155429569463331854) (lf 13768365740086) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 34410426544) (lf 17483234322472) (lf 34410426544) (lf 34410426544)) (node (lf 58043085) (lf 7330462296989704) (lf 58043085) (lf 58043085)) (node (lf 34560931567) (lf 5992772710976548) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 3936775) (lf 208171) (lf 15965226039334) (lf 3936775)) (node (lf 46485135) (lf 17475185998872) (lf 46485135) (lf 46485135)) (node (lf 14651005453) (lf 8458432386473032) (lf 14651005453) (lf 14651005453)) (node (lf 16270021161) (lf 7330462833860620) (lf 16270021161) (lf 16270021161))) (node (node (lf 41755279) (lf 221537) (lf 8388197859500080) (lf 41755279)) (node (lf 8470160935) (lf 62988400) (lf 8470160935) (lf 8470160935)) (node (lf 30253882057) (lf 58555454) (lf 30253882057) (lf 30253882057)) (node (lf 66969295) (lf 27956125716) (lf 66969295) (lf 66969295))) (node (node (lf 48049799) (lf 99984) (lf 8390124689217604) (lf 48049799)) (node (lf 8740697631) (lf 8949633572697118) (lf 8740697631) (lf 8740697631)) (node (lf 31769177) (lf 8313288260590600) (lf 31769177) (lf 31769177)) (node (lf 33353271) (lf 24742752306) (lf 33353271) (lf 33353271))) (node (node (lf 10280713976038404) (lf 51213370) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 28641168005) (lf 7472305472045110) (lf 28641168005) (lf 28641168005)) (node (lf 24202299617360) (lf 16236078462984) (lf 24202299617360) (lf 24202299617360)) (node (lf 34559353569) (lf 8315216164049956) (lf 34559353569) (lf 34559353569)))) (node (node (node (lf 9804452357) (lf 211265) (lf 17615852953642) (lf 9804452357)) (node (lf 16380783056038) (lf 30102569000) (lf 16380783056038) (lf 16380783056038)) (node (lf 31867642573) (lf 27702369356) (lf 31867642573) (lf 31867642573)) (node (lf 17073763371208) (lf 16236615333900) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 28089588361) (lf 205711) (lf 16242520913976) (lf 28089588361)) (node (lf 8668436978551958) (lf 6767926803721240) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 43603) (lf 29973575716) (lf 43603) (lf 43603)) (node (lf 32409246441) (lf 17623900280852) (lf 32409246441) (lf 32409246441))) (node (node (lf 12664958429320) (lf 39880216) (lf 12664958429320) (lf 12664958429320)) (node (lf 66945727) (lf 13218583964712) (lf 66945727) (lf 66945727)) (node (lf 47691) (lf 5992631513925640) (lf 47691) (lf 47691)) (node (lf 13237654830231608) (lf 49839164) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 7663276583) (lf 17069316567112) (lf 7663276583) (lf 7663276583)) (node (lf 54366919) (lf 8952248134058038) (lf 54366919) (lf 54366919)) (node (lf 117411) (lf 9776971914252) (lf 117411) (lf 117411)) (node (lf 206083) (lf 8175440747327524) (lf 206083) (lf 206083))))) (node (node (node (node (lf 99975) (lf 206101) (lf 8389845516341284) (lf 99975)) (node (lf 61699755) (lf 17070935568468) (lf 61699755) (lf 61699755)) (node (lf 31327621831) (lf 30113579066) (lf 31327621831) (lf 31327621831)) (node (lf 26511909) (lf 5992632050796556) (lf 26511909) (lf 26511909))) (node (node (lf 11279883) (lf 211277) (lf 17620147937322) (lf 11279883)) (node (lf 10774259677545490) (lf 15418970390592) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 8389164252632262) (lf 33348972656) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32408721101) (lf 67181582) (lf 32408721101) (lf 32408721101))) (node (node (lf 18977856170500) (lf 221561) (lf 16243326221372) (lf 18977856170500)) (node (lf 50688665) (lf 27688737816) (lf 50688665) (lf 50688665)) (node (lf 61011) (lf 29976721456) (lf 61011) (lf 61011)) (node (lf 8495820645179568) (lf 27960844326) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 58010253) (lf 26222821416) (lf 58010253) (lf 58010253)) (node (lf 21998972991536) (lf 17069305270312) (lf 21998972991536) (lf 21998972991536)) (node (lf 108187) (lf 6274518809596936) (lf 108187) (lf 108187)) (node (lf 66975475) (lf 31998401616) (lf 66975475) (lf 66975475)))) (node (node (node (lf 37032581) (lf 208165) (lf 8174891259944998) (lf 37032581)) (node (lf 28604977) (lf 66668158) (lf 28604977) (lf 28604977)) (node (lf 28088907) (lf 30115151936) (lf 28088907) (lf 28088907)) (node (lf 27037223) (lf 6204150601765900) (lf 27037223) (lf 27037223))) (node (node (lf 53811845) (lf 218455) (lf 16378886649904) (lf 53811845)) (node (lf 64320165) (lf 17069848457292) (lf 64320165) (lf 64320165)) (node (lf 11829656495364168) (lf 55396388) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 34288819947) (lf 17616919359502) (lf 34288819947) (lf 34288819947))) (node (node (lf 8139287) (lf 42803240) (lf 34421659708) (lf 8139287)) (node (lf 33738815147) (lf 17063668109342) (lf 33738815147) (lf 33738815147)) (node (lf 126687) (lf 16799283079276) (lf 126687) (lf 126687)) (node (lf 25579782195284) (lf 67195946) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 15281266961550) (lf 47737891) (lf 15281266961550) (lf 15281266961550)) (node (lf 101059) (lf 62971944) (lf 101059) (lf 101059)) (node (lf 48719) (lf 17615844040712) (lf 48719) (lf 48719)) (node (lf 34560925375) (lf 6696460157996068) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 18619911) (lf 199987) (lf 8177090283216934) (lf 18619911)) (node (lf 62743183) (lf 13215383715870) (lf 62743183) (lf 62743183)) (node (lf 5984585725245949964) (lf 28506630216) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 6489413298765219880) (lf 17615845089292) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 27824823947) (lf 207203) (lf 17623370747952) (lf 27824823947)) (node (lf 5588619149531696150) (lf 6414433812757528) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 30253882001) (lf 60931688) (lf 30253882001) (lf 30253882001)) (node (lf 15195757137) (lf 17614236567572) (lf 15195757137) (lf 15195757137))) (node (node (lf 7656974857) (lf 26212323352) (lf 17623379136592) (lf 7656974857)) (node (lf 17062723103) (lf 8950045889560606) (lf 17062723103) (lf 17062723103)) (node (lf 31765017) (lf 22047377416) (lf 31765017) (lf 31765017)) (node (lf 65400551) (lf 31185227826) (lf 65400551) (lf 65400551))) (node (node (lf 10351222039006754) (lf 14594751899712) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 30789700229) (lf 8950049110786102) (lf 30789700229) (lf 30789700229)) (node (lf 15491736383696) (lf 8175849306094600) (lf 15491736383696) (lf 15491736383696)) (node (lf 17695061958880) (lf 12116655366180) (lf 17695061958880) (lf 17695061958880)))) (node (node (node (lf 9293627408781830) (lf 220481) (lf 7331016616210474) (lf 9293627408781830)) (node (lf 16380781481102) (lf 34129116200) (lf 16380781481102) (lf 16380781481102)) (node (lf 31863442061) (lf 32265789516) (lf 31863442061) (lf 31863442061)) (node (lf 29153899) (lf 8316587332369420) (lf 29153899) (lf 29153899))) (node (node (lf 14313150027912) (lf 215409) (lf 7331430812122168) (lf 14313150027912)) (node (lf 8739122713) (lf 6768201681630232) (lf 8739122713) (lf 8739122713)) (node (lf 108179) (lf 16246159497252) (lf 108179) (lf 108179)) (node (lf 32409244337) (lf 24739082276) (lf 32409244337) (lf 32409244337))) (node (node (lf 14868143221896) (lf 12528863702046) (lf 14868143221896) (lf 14868143221896)) (node (lf 34275686071) (lf 47737896) (lf 34275686071) (lf 34275686071)) (node (lf 63059) (lf 11288263542792) (lf 63059) (lf 63059)) (node (lf 33485083321) (lf 61921340) (lf 33485083321) (lf 33485083321))) (node (node (lf 14107824679) (lf 17481641819208) (lf 14107824679) (lf 14107824679)) (node (lf 54365831) (lf 34139077686) (lf 54365831) (lf 54365831)) (node (lf 118435) (lf 10189288777740) (lf 118435) (lf 118435)) (node (lf 218023) (lf 13491047004196) (lf 218023) (lf 218023)))))) (node (node (node (node (node (lf 5639) (lf 201993) (lf 16789594470436) (lf 5639)) (node (lf 7661177353) (lf 16520106008652) (lf 7661177353) (lf 7661177353)) (node (lf 14112034313) (lf 8738943413551162) (lf 14112034313) (lf 14112034313)) (node (lf 124579) (lf 23659044876) (lf 124579) (lf 124579))) (node (node (lf 20573393541) (lf 204101) (lf 13079533877290) (lf 20573393541)) (node (lf 15183667753) (lf 16517139849270) (lf 15183667753) (lf 15183667753)) (node (lf 8318658068976780) (lf 32266313806) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 62248651) (lf 17623361310732) (lf 62248651) (lf 62248651))) (node (node (lf 13380115) (lf 200053) (lf 8387374299514936) (lf 13380115)) (node (lf 8739115545) (lf 7472301445513240) (lf 8739115545) (lf 8739115545)) (node (lf 6128983214411523092) (lf 15349182918694) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32408720081) (lf 31181557796) (lf 32408720081) (lf 32408720081))) (node (node (lf 15482395) (lf 13770109259806) (lf 15482395) (lf 15482395)) (node (lf 66944695) (lf 48788520) (lf 66944695) (lf 66944695)) (node (lf 6237280849675981850) (lf 8385168833792008) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33481405113) (lf 27967135806) (lf 33481405113) (lf 33481405113)))) (node (node (node (lf 6836920372497540) (lf 218393) (lf 17624172911652) (lf 6836920372497540)) (node (lf 28598827) (lf 58769443) (lf 28598827) (lf 28598827)) (node (lf 29180138121) (lf 7261750335934528) (lf 29180138121) (lf 29180138121)) (node (lf 64346853) (lf 7329638200133644) (lf 64346853) (lf 64346853))) (node (node (lf 44899979) (lf 215375) (lf 17624174484522) (lf 44899979)) (node (lf 25146779283) (lf 14045654587464) (lf 25146779283) (lf 25146779283)) (node (lf 107089) (lf 15348101308424) (lf 107089) (lf 107089)) (node (lf 32274502860) (lf 8314800894396430) (lf 32274502860) (lf 32274502860))) (node (node (lf 40184453) (lf 211867) (lf 16381571008572) (lf 40184453)) (node (lf 95803) (lf 32252157976) (lf 95803) (lf 95803)) (node (lf 60951) (lf 16246163167282) (lf 60951) (lf 60951)) (node (lf 64875251) (lf 23666909226) (lf 64875251) (lf 64875251))) (node (node (lf 29568346252) (lf 32263430184) (lf 29568346252) (lf 29568346252)) (node (lf 34544647857) (lf 53516328) (lf 34544647857) (lf 34544647857)) (node (lf 113245) (lf 8315212405953544) (lf 113245) (lf 113245)) (node (lf 17488499299514) (lf 32810002536) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 43326085) (lf 207143) (lf 7331016079339558) (lf 43326085)) (node (lf 28604941) (lf 13214578409496) (lf 28604941) (lf 28604941)) (node (lf 61710027) (lf 33336389696) (lf 61710027) (lf 61710027)) (node (lf 62770855) (lf 8174475453420556) (lf 62770855) (lf 62770855))) (node (node (lf 18564731638790) (lf 207763) (lf 17617733581872) (lf 18564731638790)) (node (lf 32797451412) (lf 54075470) (lf 32797451412) (lf 32797451412)) (node (lf 28105874065) (lf 55402544) (lf 28105874065) (lf 28105874065)) (node (lf 63299303) (lf 17620140597262) (lf 63299303) (lf 63299303))) (node (node (lf 41759383) (lf 26222862400) (lf 8317830993846334) (lf 41759383)) (node (lf 17205419664538) (lf 7260508821941278) (lf 17205419664538) (lf 17205419664538)) (node (lf 8670640303869078) (lf 6483563459385352) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64342741) (lf 26352846896) (lf 64342741) (lf 64342741))) (node (node (lf 26147) (lf 13770116599866) (lf 26147) (lf 26147)) (node (lf 13576213061) (lf 7049680686969910) (lf 13576213061) (lf 13576213061)) (node (lf 130783) (lf 8175436989231112) (lf 130783) (lf 130783)) (node (lf 8989227831901374) (lf 17614509198372) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 52236935) (lf 210231) (lf 17623904999462) (lf 52236935)) (node (lf 62750379) (lf 24465402920) (lf 62750379) (lf 62750379)) (node (lf 28105348749) (lf 32264740936) (lf 28105348749) (lf 28105348749)) (node (lf 32407670473) (lf 8316175015505932) (lf 32407670473) (lf 32407670473))) (node (node (lf 54345359) (lf 204137) (lf 16241715607602) (lf 54345359)) (node (lf 24878337687) (lf 8947708622027800) (lf 24878337687) (lf 24878337687)) (node (lf 32405562001) (lf 131295) (lf 32405562001) (lf 32405562001)) (node (lf 15195230801) (lf 13488899520532) (lf 15195230801) (lf 15195230801))) (node (node (lf 9857679021583368) (lf 14044985595928) (lf 17623922301032) (lf 9857679021583368)) (node (lf 25954186935) (lf 27690310686) (lf 25954186935) (lf 25954186935)) (node (lf 59093705) (lf 35682312) (lf 59093705) (lf 59093705)) (node (lf 66973367) (lf 25549634616) (lf 66973367) (lf 66973367))) (node (node (lf 60649127) (lf 51216448) (lf 60649127) (lf 60649127)) (node (lf 8036632260609156) (lf 27428165686) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 54885) (lf 8319473013542920) (lf 54885) (lf 54885)) (node (lf 17694254547136) (lf 8385997225615396) (lf 17694254547136) (lf 17694254547136))))) (node (node (node (node (lf 71301) (lf 199949) (lf 17617730436132) (lf 71301)) (node (lf 14107828777) (lf 17482178690124) (lf 14107828777) (lf 14107828777)) (node (lf 14114132489) (lf 8739493169369146) (lf 14114132489) (lf 14114132489)) (node (lf 28627557) (lf 26343409676) (lf 28627557) (lf 28627557))) (node (node (lf 10464723799172) (lf 209223) (lf 16240641865770) (lf 10464723799172)) (node (lf 63267473) (lf 13768897630266) (lf 63267473) (lf 63267473)) (node (lf 14919441935) (lf 32267886676) (lf 14919441935) (lf 14919441935)) (node (lf 65918635) (lf 17624971929612) (lf 65918635) (lf 65918635))) (node (node (lf 47003283) (lf 203659) (lf 8319479455993912) (lf 47003283)) (node (lf 10985779033828392) (lf 8950045084254232) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 7755433910044820) (lf 34418281510) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32408707761) (lf 67192868) (lf 32408707761) (lf 32408707761))) (node (node (lf 95899) (lf 17068644167710) (lf 95899) (lf 95899)) (node (lf 98881) (lf 14594320924712) (lf 98881) (lf 98881)) (node (lf 128733) (lf 6203875186985992) (lf 128733) (lf 128733)) (node (lf 8777846451450040) (lf 67206206) (lf 8777846451450040) (lf 8777846451450040)))) (node (node (node (lf 9703941) (lf 215327) (lf 8174478943081510) (lf 9703941)) (node (lf 16012813) (lf 17484863044704) (lf 16012813) (lf 16012813)) (node (lf 7614145052117128) (lf 8458293873776704) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 64342693) (lf 8596275604768780) (lf 64342693) (lf 64342693))) (node (node (lf 72205) (lf 211285) (lf 7331017421516848) (lf 72205)) (node (lf 48588453) (lf 16519555768392) (lf 48588453) (lf 48588453)) (node (lf 13040393801) (lf 15346491738124) (lf 13040393801) (lf 13040393801)) (node (lf 17075330639) (lf 11701385712654) (lf 17075330639) (lf 17075330639))) (node (node (lf 28628560517) (lf 219519) (lf 16383181627452) (lf 28628560517)) (node (lf 8202774059) (lf 12528165343262) (lf 8202774059) (lf 8202774059)) (node (lf 111303) (lf 31193878588) (lf 111303) (lf 111303)) (node (lf 8813030826419378) (lf 25545964586) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 10069198377858070) (lf 13425310200886) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 34410429624) (lf 17482429013032) (lf 34410429624) (lf 34410429624)) (node (lf 59095765) (lf 6486037360566280) (lf 59095765) (lf 59095765)) (node (lf 13449173914926142) (lf 67229804) (lf 13449173914926142) (lf 13449173914926142)))) (node (node (node (lf 51726981) (lf 203051) (lf 13078997006374) (lf 51726981)) (node (lf 46487183) (lf 16513113317400) (lf 46487183) (lf 46487183)) (node (lf 10891859525) (lf 8458294947518536) (lf 10891859525) (lf 10891859525)) (node (lf 119401) (lf 6486037897437196) (lf 119401) (lf 119401))) (node (node (lf 21378702983) (lf 217441) (lf 17618538891312) (lf 21378702983)) (node (lf 8470687283) (lf 16522776993888) (lf 8470687283) (lf 8470687283)) (node (lf 32405562063) (lf 58552376) (lf 32405562063) (lf 32405562063)) (node (lf 66969323) (lf 22855832596) (lf 66969323) (lf 66969323))) (node (node (lf 48049811) (lf 32263446640) (lf 8317831799152708) (lf 48049811)) (node (lf 17070651) (lf 6768202486936606) (lf 17070651) (lf 17070651)) (node (lf 31765077) (lf 5850382196022280) (lf 31765077) (lf 31765077)) (node (lf 31780407) (lf 31990012976) (lf 31780407) (lf 31780407))) (node (node (lf 91811) (lf 48788515) (lf 91811) (lf 91811)) (node (lf 28642218693) (lf 7050093003833398) (lf 28642218693) (lf 28642218693)) (node (lf 12391577405141072) (lf 13487288907784) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 34560926433) (lf 6696735035905060) (lf 34560926433) (lf 34560926433)))) (node (node (node (lf 52252295) (lf 198969) (lf 7330466860392490) (lf 52252295)) (node (lf 62738063) (lf 27418204200) (lf 62738063) (lf 62738063)) (node (lf 29717011141) (lf 34143796296) (lf 29717011141) (lf 29717011141)) (node (lf 8742248285587656) (lf 13487825778700) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 28089589389) (lf 197999) (lf 13493731358776) (lf 28089589389)) (node (lf 8668436978558118) (lf 14176633770008) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 8459670569719952) (lf 15348108648484) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 12955629021863984) (lf 8176263233570836) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 24870464137) (lf 17068642594840) (lf 24870464137) (lf 24870464137)) (node (lf 25954184863) (lf 32253730846) (lf 25954184863) (lf 25954184863)) (node (lf 56988313) (lf 31711090696) (lf 56988313) (lf 56988313)) (node (lf 16271069753) (lf 31992110136) (lf 16271069753) (lf 16271069753))) (node (node (lf 7661178405) (lf 14595423774792) (lf 7661178405) (lf 7661178405)) (node (lf 27041351) (lf 28501911606) (lf 27041351) (lf 27041351)) (node (lf 120549) (lf 5780013988191244) (lf 120549) (lf 120549)) (node (lf 203659) (lf 12666411184164) (lf 203659) (lf 203659))))) (node (node (node (node (lf 71303) (lf 208143) (lf 8317827504185380) (lf 71303)) (node (lf 28079659) (lf 15421659725908) (lf 28079659) (lf 28079659)) (node (lf 5912387943877872648) (lf 27697650746) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 28625477) (lf 32785885196) (lf 28625477) (lf 28625477))) (node (node (lf 13764334260870) (lf 216393) (lf 17617732009002) (lf 13764334260870)) (node (lf 10770410849977362) (lf 13769702936640) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 6020121941324106766) (lf 33344778336) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 28628557) (lf 27954552846) (lf 28628557) (lf 28628557))) (node (node (lf 11415071237) (lf 215971) (lf 17624178154552) (lf 11415071237)) (node (lf 25952611993) (lf 8739488605966360) (lf 25952611993) (lf 25952611993)) (node (lf 45639) (lf 16385210637354) (lf 45639) (lf 45639)) (node (lf 34557239985) (lf 24739606566) (lf 34557239985) (lf 34557239985))) (node (node (lf 49100435) (lf 17480961031198) (lf 49100435) (lf 49100435)) (node (lf 8740172337) (lf 50364456) (lf 8740172337) (lf 8740172337)) (node (lf 114331) (lf 8385306272746504) (lf 114331) (lf 114331)) (node (lf 33355379) (lf 67209284) (lf 33355379) (lf 33355379)))) (node (node (node (lf 9710085) (lf 199973) (lf 12116923801638) (lf 9710085)) (node (lf 12864013) (lf 17487010528368) (lf 12864013) (lf 12864013)) (node (lf 8177645701662856) (lf 8951012525644864) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 27577927) (lf 6485350702664716) (lf 27577927) (lf 27577927))) (node (node (lf 38083205) (lf 213335) (lf 14317294483504) (lf 38083205)) (node (lf 64317093) (lf 14183630412876) (lf 64317093) (lf 64317093)) (node (lf 15187876425) (lf 14521858541582) (lf 15187876425) (lf 15187876425)) (node (lf 12885191691914318) (lf 17615845613582) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 109205) (lf 21917409304) (lf 34420609084) (lf 109205)) (node (lf 25684698795) (lf 14177439076382) (lf 25684698795) (lf 25684698795)) (node (lf 126675) (lf 16247776925758) (lf 126675) (lf 126675)) (node (lf 25579782202468) (lf 31720003626) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 15277104901262) (lf 13770115551286) (lf 15277104901262) (lf 15277104901262)) (node (lf 99907) (lf 17072526508072) (lf 99907) (lf 99907)) (node (lf 113365) (lf 8174887233413128) (lf 113365) (lf 113365)) (node (lf 34560931519) (lf 6203878945082404) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 10228231) (lf 212269) (lf 16240104994854) (lf 10228231)) (node (lf 62743207) (lf 21244170270) (lf 62743207) (lf 62743207)) (node (lf 14649952781) (lf 27701320776) (lf 14649952781) (lf 14649952781)) (node (lf 15194165801) (lf 8174887770284044) (lf 15194165801) (lf 15194165801))) (node (node (lf 27824824975) (lf 197987) (lf 17620149510192) (lf 27824824975)) (node (lf 5586648824694721558) (lf 65085560) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 32401365705) (lf 54568528) (lf 32401365705) (lf 32401365705)) (node (lf 8953355324476622) (lf 31714236436) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 6414433838244998) (lf 34142494846) (lf 17623912863812) (lf 6414433838244998)) (node (lf 17062723131) (lf 7261196016713758) (lf 17062723131) (lf 17062723131)) (node (lf 25473561) (lf 5991532002289672) (lf 25473561) (lf 25473561)) (node (lf 31247927) (lf 46692402) (lf 31247927) (lf 31247927))) (node (node (lf 60115589) (lf 17480968371258) (lf 60115589) (lf 60115589)) (node (lf 30788651653) (lf 8457467897872438) (lf 30788651653) (lf 30788651653)) (node (lf 34553051857) (lf 16373517940744) (lf 34553051857) (lf 34553051857)) (node (lf 34559353537) (lf 8385584908751908) (lf 34559353537) (lf 34559353537)))) (node (node (node (lf 9808654857) (lf 215361) (lf 8315766725174314) (lf 9808654857)) (node (lf 16378902432910) (lf 32250060840) (lf 16378902432910) (lf 16378902432910)) (node (lf 29717011085) (lf 28507678796) (lf 29717011085) (lf 29717011085)) (node (lf 17074703682760) (lf 16374054811660) (lf 17074703682760) (lf 17074703682760))) (node (node (lf 28097979021) (lf 207215) (lf 16379960391736) (lf 28097979021)) (node (lf 8668436843023510) (lf 8738251655375896) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 109267) (lf 15349987703844) (lf 109267) (lf 109267)) (node (lf 34557255405) (lf 22323153956) (lf 34557255405) (lf 34557255405))) (node (node (lf 14863981684872) (lf 51195928) (lf 14863981684872) (lf 14863981684872)) (node (lf 34276212383) (lf 14180660309032) (lf 34276212383) (lf 34276212383)) (node (lf 63069) (lf 6203737748031496) (lf 63069) (lf 63069)) (node (lf 13237654827085880) (lf 51415100) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 6587436553) (lf 17069324955720) (lf 6587436553) (lf 6587436553)) (node (lf 60658375) (lf 32260022326) (lf 60658375) (lf 60658375)) (node (lf 120551) (lf 8313288797461516) (lf 120551) (lf 120551)) (node (lf 207763) (lf 8316178236731428) (lf 207763) (lf 207763))))) (node (node (node (node (lf 75403) (lf 211225) (lf 17623367602212) (lf 75403)) (node (lf 16105366963338) (lf 55674452) (lf 16105366963338) (lf 16105366963338)) (node (lf 28104298121) (lf 32261070906) (lf 28104298121) (lf 28104298121)) (node (lf 62247653) (lf 6203738284902412) (lf 62247653) (lf 62247653))) (node (node (lf 37558923) (lf 212301) (lf 8319477576945706) (lf 37558923)) (node (lf 49114803) (lf 16518482026560) (lf 49114803) (lf 49114803)) (node (lf 7825252091006094) (lf 34154282096) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32408718029) (lf 5851894829828110) (lf 32408718029) (lf 32408718029))) (node (node (lf 40184467) (lf 199555) (lf 34409577532) (lf 40184467)) (node (lf 65372857) (lf 7895888303269912) (lf 65372857) (lf 65372857)) (node (lf 42519) (lf 15972895346736) (lf 42519) (lf 42519)) (node (lf 9023792654426288) (lf 31182082086) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 40446092) (lf 26894700584) (lf 40446092) (lf 40446092)) (node (lf 21998972989488) (lf 52465704) (lf 21998972989488) (lf 21998972989488)) (node (lf 128715) (lf 6485625043702792) (lf 128715) (lf 128715)) (node (lf 66975467) (lf 32803711056) (lf 66975467) (lf 66975467)))) (node (node (node (lf 39129733) (lf 197927) (lf 8315628749348902) (lf 39129733)) (node (lf 28598797) (lf 66684542) (lf 28598797) (lf 28598797)) (node (lf 20747787) (lf 8952249476235328) (lf 20747787) (lf 20747787)) (node (lf 62771943) (lf 6485625580573708) (lf 62771943) (lf 62771943))) (node (node (lf 14038137640068) (lf 221527) (lf 16791205083184) (lf 14038137640068)) (node (lf 64320149) (lf 53551180) (lf 64320149) (lf 64320149)) (node (lf 11829658509417548) (lf 58542116) (lf 11829658509417548) (lf 11829658509417548)) (node (lf 32409245391) (lf 15962004813838) (lf 32409245391) (lf 32409245391))) (node (node (lf 14430743) (lf 51191848) (lf 34422185020) (lf 14430743)) (node (lf 25145726619) (lf 41439262) (lf 25145726619) (lf 25145726619)) (node (lf 114327) (lf 34421712492) (lf 114327) (lf 114327)) (node (lf 65399539) (lf 23936918576) (lf 65399539) (lf 65399539))) (node (node (lf 7824008685366414) (lf 47793718) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 102083) (lf 65073192) (lf 102083) (lf 102083)) (node (lf 65119) (lf 12250336224264) (lf 65119) (lf 65119)) (node (lf 9024756340350174) (lf 7329778860313636) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 18632199) (lf 202035) (lf 8317827772620838) (lf 18632199)) (node (lf 50157223) (lf 15414406987806) (lf 50157223) (lf 50157223)) (node (lf 5984586550283113484) (lf 8951425916250184) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 6489131342348980264) (lf 12663189958668) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 54337163) (lf 209251) (lf 8390122004863024) (lf 54337163)) (node (lf 5588619561984085014) (lf 6766277536267288) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32401365649) (lf 61974124) (lf 32401365649) (lf 32401365649)) (node (lf 15195757105) (lf 17615041877012) (lf 15195757105) (lf 15195757105))) (node (node (lf 9855475836790792) (lf 12528862129176) (lf 8390126299830352) (lf 9855475836790792)) (node (lf 8471211551) (lf 8458014432464926) (lf 8471211551) (lf 8471211551)) (node (lf 59093717) (lf 22315813896) (lf 59093717) (lf 59093717)) (node (lf 65400503) (lf 31722100786) (lf 65400503) (lf 65400503))) (node (node (lf 10351220159693830) (lf 15418975371328) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 30791797381) (lf 8739492632498230) (lf 30791797381) (lf 30791797381)) (node (lf 17622443342040) (lf 8316586795498504) (lf 17622443342040) (lf 17622443342040)) (node (lf 17695061958848) (lf 6697147352768548) (lf 17695061958848) (lf 17695061958848)))) (node (node (node (lf 9293627408781828) (lf 222127) (lf 8175441552633898) (lf 9293627408781828)) (node (lf 90673) (lf 12806288077878) (lf 90673) (lf 90673)) (node (lf 31867640461) (lf 33339535436) (lf 31867640461) (lf 31867640461)) (node (lf 28628523) (lf 8316999649232908) (lf 28628523) (lf 28628523))) (node (node (lf 7330463521249416) (lf 216433) (lf 8316593237949496) (lf 7330463521249416)) (node (lf 16257413687) (lf 8738526533284888) (lf 16257413687) (lf 16257413687)) (node (lf 109141) (lf 16383598451748) (lf 109141) (lf 109141)) (node (lf 34557255377) (lf 43022372) (lf 34557255377) (lf 34557255377))) (node (node (lf 14868143220872) (lf 13424767036446) (lf 14868143220872) (lf 14868143220872)) (node (lf 50165407) (lf 17479207775272) (lf 50165407) (lf 50165407)) (node (lf 42523) (lf 6696318960945160) (lf 42523) (lf 42523)) (node (lf 34559355625) (lf 62446652) (lf 34559355625) (lf 34559355625))) (node (node (lf 14103629321) (lf 14183643782220) (lf 14103629321) (lf 14103629321)) (node (lf 60657287) (lf 7261199774810170) (lf 60657287) (lf 60657287)) (node (lf 124651) (lf 8313701114325004) (lf 124651) (lf 124651)) (node (lf 220075) (lf 14315683870756) (lf 220075) (lf 220075)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40804d8e2c9ee8e2655b1ba8755955c07a05f50cf49390cd917cb6e91765531ba9f1d924e4920ba654f91e922145ad24e45a8a51952cec23b28c158e1c9ee8e165472c2a459950c9ee0958aca28850ff2e189c22b38bb543ed0fe43e646f40fa46e0b1653f4969153480915194ec63a0ba65372738bc18bfcb921c1a2fd94ccb869484553346855194bc6ce1d5649b0c4a4992e6caa625d8b99915c9f62d245531bc868e1a48552915652b3228ce5949e2de01365230a9870a8ba651f2698945946c2520bc65172d889b62ed651329282c192dd0ea43d924e4699056468a4b60d7650f913827a46a835e419d0fe419650b14f8ebe1bc85e1941cb6226e8bb9434d22e4346503466a4ff48b904593eceba3ac8c1593dcb66934642f493a42d93cc24a013640f903835d93bd0ea43d924e4699056468835e2bc8ba1901e40649263fb2e486fe8fe64eb3648939939cb8e1bb83722d18f81938cb8e1bba2e9927e49e41564df3cf8f3a305648327d8f3a3975063418a4821ce64db2e38f421c18f8d935c9ee2da8a21934c9ee28864cf05d8b72263888224164cb30f8d45931dece1cb9e89930c0e60b364bf0a9a2e9286c9ee28664bb46991a18c4e3120b1413309ea43d04bc12e0068131907ccd290764b728d8ba1367cd9e3698c1592cce7e3a18c1592bc53e1a164ab14f868d929cd7a3618c15928cae20bc64972dfa495927d24e464642f2dfa42d926cb921b782a60dc64972e89192493a42f415924a90b6493040810e8cf648f2b8a4198d5c2a28d543270c981920db648b2d98345436d0fe43664878bb8736468a48346990f590dcb862b4a43591fd19291ed24e49264773af82a614f862a17864732df8eaa1ad8f5991bc2260d1646b464a2ed919c2520d164631d88f021d5645f0958345916cb7e3aa86ca3d6645710e8c15914c3ce17b644f2ab8ba1912cf5a492924e43a8735093c24e08f804d911cb862d98bbd910c7ea21a643f2e086aa0c3835d90ed1968bb64372d98fb22ef516320c9162491912590cd162491904190bc35e2938f5990ac7023e064273d08eb62e38f9a1b58f81908c28e0bc641f3ad8b8e3328c163cf8d7a3df641b0a582f1905d1a6418641346891a648d640f1cda40b415a40749390e9900c2963b385e18ffc6b217f9ecd8fec28e8bf4d572e18d558fdcac22db8a1d41fcb6a1e78a1d401c6162ae82cd325c0f641f923e4014c933258c922a363f33d08ece3e040df0e58c9603763ef48d904f469904d8facc3e33863e730f8d490eac39a8f943830e083a98f9c14610f63e30548b498f7ce1230f8c8a3384bcb3ad8f1d0eec38243790e248f91ea41f90720ee83b62f280020ea40d30348a8d444d18e44463db42190698f5c8da23f8b498e7c8d62d2521b051a39d3fdc7f201347971dc8a021e540df03783d53c9cff64864f173c58a623c951cb48791c98f4cd0635143330cc832e013501f490901d3f4cfd200563cf0cb868d3f5cfd6005520f3158d4542cd20e49091c5144d0b214463cb8ec8d511f4c77a23e87d18f1c77230d8a021e650b723d88d22d2505348f90b5400c2ce40090518f0cb3e24363bf39d82363fb92158eec77a1f463b7443921347a9211426d09a48f9101421d23e41f4fdf3f7908546fcbd63fd91bd8eccd0a3438b4942cd07e48f90b1430c20e14b4fe73f990c18ebc31e1a363ab1de809e31887c98e9cbfe35163a31de809e31887cd8e7cd1210f503b0e183b93fbcfee40e639b48f90998e5cd1235163933448d4942ed0820f0d24242e40130e383fa16883c20048535245ca6617a490b2458b1a242638f8cf834d8e2cac28e1cb6e2885023408910b48791098e0c3920278c620ec637f348815610f637b023834d355cb5e2af8bb9353cd4e2f78d558ddd24e415636b8dda36a25b895256263778da955e25695518dcc61217f8616574636f181861a57a636b55b9576258954d8d9c0ae31c83bd8d8ce563108e915b0ce9a3bb912f1cf8fff48a922e43b4cf333c966a5b08caa5af4ffb48c92363fe8ffe44b904e20b8a4a0b2635f48c920244b635b2e18ace2718bb98d5c19e8d156db158835133cccf259e8ca659d4cf332b8cb25b64cef33c8bda33b63530fc83da6c1634f2e18ad23ea8bbd8d2cb86261888224f63470c4836d8c8cb8a8c84d173458dad8d0c696346cf4a3d18c1521bc32601343c331c83c1218c86e2978861345cd1a3458b498cfc3160c6804d8cecade0be63374658cc74919161330ccc62f28cc18ccc87622d632f2248949290ca4e2908f598cacb8a1fa8882260893d8c9cb86264a3231fa89458c7cf423e1631b2e189aa2d88bb58c5c8822406313415924e40f630f18d8ae20be468b3d69062469925d0bfcd222d242eb0bf8a660ba46871a28b461a1630b31a8d0235b63070a683220df630305d8d498bfc32a0dc62fb2ae860a3ba62f71aca2e58bccdc236ea2658bbcb762a58b522e862eb0c483718b9c2860d762e32ab8b998b7c1420528b49) (ReplayFast.packedGroup 6 0x287524f0338a8d491c51e7a452433138c523c48a82216523f0a7804d48bc60296e522b2dea675468cae2468521f2dda4ed480cb7692d4ffb2ad8ff947ccade99151eb0c3a605477cf9290751db2659b2d475cb8a94751bb184a36d46dc3ee8d450c30e390c1469c3fe8d943632e083610edc3860ed4bab2dd8ba914dc38e14d45330e3853114ec38e14e452f0e3852d0efc3860ef43c70e183c510cc38a10c47931dc87911e6c7721e6492f2de892d283c9ea2834a0727a8a052e9cb762e94f5b2df8f590dacb820da435b2e083590d9cb820d94f5f2df8f5d3d5cb7e3d54f672df8f6524dcb7a24d492b2de892924ccb7a24c4b0f4698b0d447d1a6447513346991313f6d21e3f6500f487900d45fd24245f4fd74908fd5441d242441506f490906d46cd24247651434809141425d202425516f48b916d45ed22e48a5177491917544fd24644f50af49190ad439d24e45e4ff34398ff146bd0e647c518f43991d5445d0e644547e746387e5456d18e456502b4639029405d18e40550e347a90e140dd1ea40d518748f91853f4d23e3f4518b48f91dd2f5d1b62f5518746b8bd5460d1ba2f5517f46c8bd52c3d18a2c3517b4608b0d45dd1862c34a5345d8a5145cd17e294516f45c8a51447d17a294511b45b8a511f9d11a1f94ff344787e5005cff20054fe33f880153f6cfda00566ab3a6a5b33cd830e96c4b9b2dd8b999a9c2860d7cb820d766a32ab8b9f2dd8b9d9a7c3120a383713d8cb7e3d862fb3a7a2f98bdcb828bd65072e1a505983cae2983648f18da48d8fdc9ee8fd63c701ca3c58d5cb928d563472e4a3458c7cb8e8c7632f2e2a32d1f0c77a1f047cf1de87cd397c9f6397422327e82210ecc3920ec43d70e583d52f0cb862f04bbf2e18bbd2eecb862ee4bb72e18bb528ac9ee28a4a1f27b8a1d289c9ee28948971e088951f1c77a1f147cb1de87c924fcb8a24f4bc72e18bc510fc39a10f49432e2894124ecb8a24e49472e28945252cb8a2524f8f2e38f8d3dfcb8e3df4f872e38f85156c39e156630f0a5a30d0decb920de436f2e4836d0dccb920dc4f832e38f813e2cb8e3e2664b2b3a64996ac6f696a64833b0a481486c39a486637f0e6a37d8c6cace8c663072e4a3059a6c16e059a697013824e0a282ed94dcb6694d669302189059a3c086047668b2b68cda3c7668705d8349361cf3e3ce8d86907a4b23c566830a9870a0dfcb920df65232e4a5218bacb928ba4a232b18b6e27b826e288667f1fb8a8d99ecb7205d834199dc35a2c1892d288ce8a288667309fa2e32ab8b760b3a5028b8666b2aba66a8bb666f220890d99ad00246a43270c9804d999c1aa0ca86fe0ddcb920dd66639538ee992fcb8e1c4a4bd997c07a047665b3108e922fc8ce1995cb6e05b826a0d0424b2db83460d2826a092a653059804d993c3fe7dd43272e48325992cb862d889aa2ee65172e1a515942cc4a339644f3ad8f92411642b190829694251a33ad86423c68f2239fa41d411cb8e3d0a429067cb7691391a246691a648b9236411a5f9064c192067804d97ecaba18680ee32ca5f92e8cb762e86647272811a0bb8a8621a66431818e9e3ba63ef2ae861a03b8cb20b3a3ee3bb663f189a58998ecb8209e835d98dc95e97c66333ff8731901e4061cf505728d905598bd0ea1ce662b43b912b48b91290afe5020af66272ad82cd97ee5fa0b3656f2df8f3695b66233bb9222492d24e2df924a3d650bf48790bd987e4123bb661b3368e31985cf362df86c23aa8f59925e496984ca3628c8689983cebe18d8f21982c6423c565372e1a535981caaa3cd86c69256603181a5ff3a78eed282c9ea282656b2e0a569415cb821cf90ea43b924e48b905648a835e97eca4e3bb65f71e2a2a597cc7da20b51fb379922a48b91f997bc5f6143873d97ac39216265e71e2882193ac58a93a858d970c51e08065931ae8e9a1848b8209e8aba970a5913fac0164638fe996dc6fa96d650f2e0a50d978c27a0b162e72e086ca8b9657f2e3a57d974c4266c564eb02583b16cbc7ea93a5b0f2a182ed48cceee357a5d248c51476f49b0e0f99b2d0b4d24e45142bf0b48a360af65df93f90ed41fc9ee41f65db46aa5d743e8741974cde247fd20247f65cf32a8eed96dc53e96d65cb0f89b5d971df1e1c99f05970d24e43a922240f873e3bb84220b365bf265a32196ec27e16e83fe0b3640f2e0a40d96dc626900640b1aa827a1cda40a90f659f3d0a59d96cc6c61a2cb7e1a2644b2dfa44996bc4c617664f3099804d09cc27293c65ab2e482a60ca837d8fccece2e3a3f1969c8822d263f31bea3f23d0a59a3e365a316585c2164659f0c7a4a9966cd963f3659705e834d964d056492835e2c28f59177c53e1a18496176c5da2a285dd963cfa21d7468b1a2835d962c2560a5a5872b282f1960cb1e2c8868d95fc6fa8fc657b2b5a51995dc22695cc31e0d1651b0a58626946656f3a686ae912656b0d7a40a1cf65672e18fb694d65633319225957c10e)) (q (ReplayFast.packedGroup 6 0x25809e28769932db8a19a2fc2863a78aaa1b2a8bea20e8822e84fd30c7834d16ec05a98e83662bf830a0c180aa45b82361dd8fd10e3c3860e385b9a38e8e2465698f2dba571a62d03608d69872ae82c5a60c31e0d2697f10e8895a5ecb0224a69772c78b221a469733658f8a3e18a623b28b1e287a4d2316a4dda5bc892013696b25189422a18b420df507f2b0907da59cd0e22569632b088691bbcfa21bb87619b8c08a0248a1d09acb6e09aa6e1a57c1a207d486f0c48349064e92e064424b8cf8249064c192a4b837a0dd82a221b435306581a2013433f0cf8b220d44af72658d92390487b2bd887621e916a46080b21f9695b2ab8ba141ec38232f918e41e69572dc8345a54c966a28694f28088c5a52cf36a2869472cf8901a50c32a0dd693f2998a86219649f927a6a5a4eca66217693705ba651a4cc9ca08266af0c8a6ada4bc29a8ba692b0c48345a49ccbea48c0f6a47d016474691b21d89319b5c2a29b5641f25b88761f6a41da45c1aa0dd69132d8a911939c6d21d843733e983722ef8a62299a4e5a0ae82a3bb43732c88b1e1bb83721bb8f81a2ecb62a2e691326e8bc1a43cace2708bc59acceaa9ac690b1ba8f89a41c6ea1d863130a1a3129a969033a78e9a5fe68f7a3da906a40a0d61209c79a41c44211b846a7206903114845672868f7a3d9fba70f845e7e468f7a3d9c3a11d9f99a3fc44211c846a84768fb114845a85d68f7112844671168f308482ad283caaa28368ef09ea31298e68eb026a3b958fcaee2e84f672498f65283ca9e2ae963d212cb5a283483b212883a2a34c833218c822a368e736b84ed58aca962a88a9a58a68e344f88bda37c45211aa0e9a1ce8720b268db3aaa8a3a288b9da35ce9a3a79515a34c27e0b168cf1e28a09a32ceea9048b9da31caba45ea4fe3bb8a4e0b168c32678bc1a2fcaf22bb8689a2ec9b62f068b72b38bbda2cc78a7c2654f8bea54e98566633a7a66298568af1ac82864878735a2ac31ea1047ab1ea826a8fd68a714fa581a28d24a464689f93f919a8bb689b2b68cda2164d873ad8f823618f899bcca9a9bc6897053804da24cd12483688f3b3a869a22c6d63658f85a21cb1a2ed68839ce9191a1fc98a250687b032a65da1dc7822d268730398861a1bcc5e3a4686b3658f89a19cfa21b5a863365a31da17c51a1b48759a16ce863c568572d48b9d927e49e8bb685310d83ca013684f9378f7d9cbe2fa9cb92222c2a3768b9684b43590d2905a847495a545925c30e1b18f369254ff33a68ee9005cff2005683f007a83da10cf421a3683f2dc816a8e3683b10e86919e5c30e9e568374459079a0ccc521f267670a1a765a0bcd4e7ca682b44792358d2c7fa072a349a09d236a08e4ba2e8681f0a48125a06cf423e368179e4834da04c7ea24e680f0a482eda02c11a0ba68071e29ed1a00c87643967d726fa7d59ffca622a282ed9fecc669fdc0921f167f32a282f19fbc17a01367eb2d0890d9f9cc5a1f3651f1f6a51d9bbcb522a5896a1e2a6ed933cb7205da4ce220a7e31f38c5224367df0dfa7db06d81c201367d705d890d9f4cede7b667cf26288829be67cb2dca33e0d16317262a315475cd9a47567c73ad8f7d9f0cdaa25267bf22089499eecc628ee67b77cc9e3a0f99e098d8c5868d885959ecca8a0be67af454919d9eac956947679f094a79d9e9c6be0c3a6a59a5c2929a567a33568f8d9e7c6420ba679b470918a35a51631e28b5a4588a099e5c6c698e679302487c994fcd9a24e4f5724aa53e3d5678f04f817d9e2d19a44a88319e1cb660d243732a283719e0c9c29dfcb662b38bb99ded12a209651320c882e280a5119ddc57e0d167732cf89119dbc086048676b060837d9d9c30e9ac676303081219d7c7169d6cf423e067572938ee99d4ca823c8674f021807a242674b02487cd9d1cb023d567432c28f599cfe2de05f673b8dda47a951e5468b967372238d7e24e67333a68f559cbe45a953a2f99cac32a0df672701f81219c8cbf23a466c70a7a6c59c4c16a9c4671f3a68f5997fc60a97f671b1fa893d9c5cada2a18a8a2168f1e316a3b99c4c88a241670f09f860a0b3517f32e917e471670b02187c59c1cc4e35167032218b4948fc2aa48f66ff2b48faa2ed66fb36689418cde33628166f791f8ba19bcc78a28288b245091659b6e356077816605ba6d99bbca0a33191962e766eb2c3925d9b9c26e3a466e305b83519b7cb668e366db8d1a6d70a6804d9b4caae2ea66cf299a3459b2cfbe2f166c715082219b0cc5a1f265639588a059afc88224e66bb2b4a6b72d98bb99accf361af86899abc29a088667728aa3aa165466719990e590cc78a90c66733fa9181991ceee96ec80e45a503345ea5ba99187863988a293f4cfd240c66473298ef1981e3764648ba996ed12a45e8ca62088a463bb651f21d892993bc53e17664b702687c990ce43228248cb2328b49907cd5e24a636f31187c18d9c05a08a80f63f590098d4c60299c5b2f01f8086) (ReplayFast.packedGroup 6 0x681846a69a4b2765a99ee2c9996a67b8b2e2c48f0668f9a5315d834567bc62a19099ed683d21e1cf59ef2e38b862e4967e5e1977257996fa2888aae5d98b52a20596b150aaca67b996a6929a6a11e844611a94f66a09a32681817610eaa2d67bc71e2e38b863f08b276879a4a0f683ee0fc9a06655aada69d45d70e6843e300804d150cb922e3871e67b871a150862a2e1aa3d150ea821c799ee12685d61509a52389aa65150eaca1758b922e3871e67b871aa9b85420e78e1230faaba079aaa2678808a05d8d4a300a651175c71e67baa6e12685d66838b26aaf9a6a68c845268159e32cb8b120d14b2729e99ee1c784a629d84b6326aa6e0e785d667899ee2e3871e1268b262ca84b6349aaca2e18b12694aa663f0aac2147a4b2011802a1de890205f5a5369a9a321189a81678c71e29e8a5a6785a0f1c78a7a296856e678cf1eab19a766969a863b7977d175c71e67b8a7a296aa82a9b84a617599e215b8f1e97645d767b871eaa0aa6e1a8aaca68e85d5678d9e268399f60f79a15683c3fa10499d1678da0e69483e667859ef66999eeaa25a2331783b167bd9a6ab2aaa6aba9a6e4869a2211499eeabbc08e5086aeb118848668899eeab9c14610faae30238bde0ec6aa71c78b8e2e1aa7618aaa3daa2ea8a66a65db1c7aaa568ecc4a67ac08e0ec45d72e38b9266a997e667871a0f785d666059df976a2ed65ac71e2e38b863f059633928539657d9de658996a11a995d677da3a677847667a44f313c804610f5a3b11b848268e6aabaaa9a49ab7c30e98e6adb312aad5a9cca7a2e38b86296aa71ab5c0820ec6ad31268695a9bca7a2e38a7e2e4aa6dab3cbee3526acb2cb8b120d26ac729e8b8e2e18a5a3f08fc63898f1dab0cb8e2e18e2e3f16abf2e38b863868fc5aaece121496ab72479535aabcc8aaab6ab332383d5aabce0a8fa6aab696841e69d6aa72e18b8ea8f6aa329d8a7e0f281a203843d32fd83d20136a8732283d5a9dcb8e2e4aa86aa8aa7e5aeea765ae6aa3aa18b8e2e4968a5ee978b1b19789aa7c0ca0f56a3f3f099cd682ca7a29faa3d653ea9e682994e0f899ddaa7ea9e0f683ee6516a9f6528406674630b247a309aa6cb2e2caa4a968fda3eaa699d21029a15aa6c3f20f699f568fd9de68f83e66826a9702a80f5aa4d086a9667673aaa765aa3c80227463db8f6aa59aa2c722667466735799c5198c6621996a872e4aa865a1c6ba1ad86ae5a16a872e38b92aa1979a1aa9699aa1cb8e2e486a61ac96a9aa0d9a6664872e66757332d4a4955c0cb8e2e497022e38b92aa096661b19731aa0cb8e2e486aa1ab9681a9fc6ca1b0969da9ec0aea916a771af9815a9ccf1e3f06a6f1c684a61796a6b19a859e14c6a672e38b863f16a63371aa5f31a8cbda96c0b6a916a57032804da94c956a2857035c09662a93c6ba5c46a4b18982f9a91cc760ef6a4304f81d1a8fc62217a6a3b2cb8b120d34f1b3c88f1a332a4b1a15ca96a15571b5c8971a2559715a8dc3bea8cccbe463d18e42468f32b58bbd6eecae23c845b316c84121039bb916ce0161099afd16bc5b229385ad6d7c40a1059b5d408cada2b881290b5c2d6a3c4a171628a16161406b01a87924088161a8bcc563546a2b1b9a915a89cad694154071f6895e24b5403501940201358e7145875562ad8aa627895e639589725c9895626c95a2589899625c96625d989562ac95625a98a9362cd8a1fd8939a88cb6a220898a34f87b22406a1f04691f20bb8cd62a1a3ba2176a1b30f8c4e3c46a172a9895e2e76a132a98ba9995c2562db8aca287a4d2316a6560d0a67a05987ca046a6960bb6a0f7289fba122a175a82c2562876a073008be635260938249fea7e083f66c1609382483de1039b25824db8e0f8a091a80d1fe46769b314887616c7db1e10283f21089ae56c7e9b210583e66c769fba7eaa0286069b3a6c9aeda80dfd61209cb9a7fdfd21209cb5a7ee9fa804846e73d69fb11a847671869f7a7da002739846e85c69f7a7d9cae11a9c51a7dc48211d9fc5a7cc07e04a69ef1149f05a7ae9ea7ec9c9a120a125a7ae9ca117845271869cba72a011a79e9e67ff845673869e7117845271369e38459c8a1209fa1a77c5960858559a76dc321209e1da6fe9daa6f9c821169c45a6fc466a6f69db73aa006115a11da75e9d611784827ea69d7724845271569d389ba142114a03d721e9d2721a12a1179cf9721c4621239c85a74e23a84384667365353327803a00a877a4d393520478866329933d7efe0da7ef84528595447511a9d2806847a7fd69d311a847288e54477efa18a121a165508cc560ec53e34f894224f989724f5542325d896a50353e351193e22589421a73c9862ed69cb73d845684969c7702845270069c37ff9ce211ba16da6fc48a7e669bb0e4839a7ec69b719a9e79a6cc3fe7db661f2aa8caa9878ba1a6bcb5e2af8bbda6acaaa2e869a73e18f8a3b2a4dda68ca66a67c6e68ba41c72d58b9d06ec1c606e804da66c09628a6997))) (q (q (ReplayFast.packedGroup 6 0xa92c3160e7855a302a33d561c972256958548cc9ea2d6917503fce9a48c40fb03e800203f4ef30a5aa493b9cee628c8ef1ac6c96e3299161ac5cd9aa0465632d68a9e329878a9588ef18cbc5961618e5615641bf06fa32d4bfd0faabc52fb4be92fe0136b131aa86b253f53234c8932a0136b0f0a4810a0bb6b0b0c7a465ac1c2568e16b032db831eabfc26e0d16afb06ca71b266a719abdcd9a8c84f573a68f363578f55abcc69e1428731abae59e57c6ad32b389922ee697f0c7834a1a48166a5f67a31f6887627a8b5a1e2882244882d2439892a3caa7a1aaacb66aaa6acb268aabaab0ca5e2ee6abb06c8daa251635f934987e39887863bca35e2086aab2af826e9346aa71a787312becb7e91e916a2bea71daa8c9a22ee8a5e299893e2d0836da33cb5aa3342130a88212013594f1a986ae5a65947651994d458ca9a458524330f9241468cf9246843d30e583d1a9fc6b6a9f58ab62598a9626c9666265b5f1049b5daa6cd12a8b68fb110a8f997fcaba97f67d72dca7d59c3caba9c347e71dd87e5a87cb8ea87588b2d99889a73cb62a7342d703182d59c4cb729c4659f1bea59d476cb8e4766a8b2d9a35961fcabe61f6a833cd86ae9c76483152a481a5bc94625087faa5b519f2e6897646791fe3796a773e88759a9cceca3b0a4de9298f85a9bc5961618e563a46a670ca836da8fc77a2dbaa3b09b8a1d501c8765016a1f27c877e2b88eb62a364c793187221c99e81a82e1ea72f88ae87769170c4a915a79c312a8a69e31179e7968bc77a1df8bf62f98ac268b68e32ab8aa250c648f145a8e14f8c77a832802a1e08c02302804a1df8be6094833e0baa80a05d81e607581ea0ec8d521da875624f85861658e9290da48e3eb93e2156a89a896a02e19b845284d69932a28f1d9a1cb729a168e31b48755a26d41a34c9469a1ecbf62f98cea6678ce16a1cc022f99a86351a7c71de87822dc817626f8905994c15e0cf65db2b1a9916a1cb726a1650f0c786d6a10637b18e87558c0c25292360cb2db99c580ec7821df89a206c893d7e2c77a1df8bf62f98ace2719a2f3388859451da2e45183fe1059f896f4c77a6715b2726e89056c7cf4e2d25a871de878205d89116a0c2520cf4dbf8aca1a236fa2b569dc9b22415a6f3008be68c05a4b2d1834568cd2de32992c968bdbd283283e280e599f27299b946ddb1e66791b67e084066c95a271de877e2b78865688e93e8ce5a1fa79a9e1685c6c6682cf5a293ca4e0d759cf0e8a9be121a9d519dc6762d2597f60087614ffcece65f53db4ff895625a93d94ffd3fe25793d5671cacaa8259c32d5895621da8e2a1559bb1de877e0468ade21759ab2b7aa1d667db1e6db9fc60f8a079662c77a1dfa899660cae227c877e3af997f0a58a8d65cc2a617a544350793fa1e29441656c616a6159433e4a7c5622c9a22f0587f2d78a1d605cb66a3c580f2bb8b0a943580b1f38901601c756600c6d248657af19999555a4c01a00b817d1f4c09231487d12c4c6662c499555a3cd8e3608c1554ac8e28ea550f24797a52c4c6662c483b23159992669847a6704b132c4950e15d8b2e8de550f150866654a950e0ec552b3178c4aa9caaaa5cb550f0238096a8e4667199849a66299a6117950d199c66666a550f66284621149959199c54254386662e38b8a61b8b8661f8b2e2c49a1e147988a25999b607b8349199d50e68886a21508b8a2cb8b2a2e4866612b84aa125869265c9a2e6059a161b19a325ab8e2e2479a25199d50e1a885422cb8b2a2e4866654aaa765a2868e6929a7554ac6a229e8a7e17a9a4a17b466754386a21508a7a2e18a7e2c48a5a1b18666aa685ea17b980617c970218a86261578562159980e57ea4d23a6827a6008b5299aa61e039994660246671b286a22cb8b2aa9d869212886665eb851e54046671b28b8a19997a5543da221a88516543952a5a49a0a5a386c61b294fd5a3c6a25a49a0a1468b8a2e4998a128968d54ad50e688952a5a4c496662552b14586a22e39a0a5a4952a1af95155a4cb8e2e494c9543d50e2cb8b2a1a88692125aa9a1458b8e67395161d49a75543cb2e2ca86a21a48496128aa9a14685162e296921b29a6e671950e5bb999e66083f60f783fa650997eab699b9543cd5e54356932e28b925a3d6926a0968d5a4cb926a086665a45a8369b9a7766785a66605a6f1d499cd688d9a61148462117995b65f995aabb99c1687cb8e5525a172e28b921b196ae35796b1605cb8a2e398165ff951a147866660259f715a868d678c24601359530239a212c9d9a6670848665f45432c999ceaa085421c79952ab1857267859d30e7839a1a5595766499a611a997d469c38646959532cb8b2a6524b271508b262cb8b2a2c48346158994bab4868d651d9463899a1e68183e2655594765299d267d83fe651594b685994a0f99951685c3e21059a15696c1e6a1e59ef032811d2c9cb2615099ee692c5626785a3f20794d967bcb2e2ca868e12f869565ada4a) (ReplayFast.packedGroup 6 0xad819e531475b1b8aa750adebce5a5419f96282b62db875a148a5720d183024a092722d5abbe464a37698e86a21d587621888fa2597819e5e3a7965f152832db83460c085222aa89ca49b9273af395f149bc27aaef9192466a37693fa63a0d686a2060875608185f2930475b96282b62aa889a5219282b05875a49b8e9a2d59492a52948949bc6da2268b6e188a6763a08e8e52a927249b8fa23b3a4a63e2475b2268b6e188a676398ac162aa8b56aef919a45e875a3a6a4965bf8ee91d6c6da1888b56146875a3e8956a06794f9245ca6224552832d59282925a98e53f52835458fa21ba92824a1a971521c2b62b0a38a8fdaa3e3a38e82521950a56d889ab058b56925948a3a68aaa3988b562e8919a45e8eea925889ab0596ff18694d157dc3169b1550b18886e254254870ada3f68e28e823a38e622b0aa3e2aa8b562e8919a45e95f63a68eea521861a53355f72d58aaa2e8919a45e8e6254595f617c8eea3a58fa2589c6eaa1a55f71ba950b3e8a382161839e929aa723e242b754296d25f4950a57d95ca2d58aaa2e8919a45e91923a689ea2dd96c69bba3360ad82ba99155f75a5862296396e1542d7d22aa8b5657d96fe54285225f8979218887561a8ac2e497a4baaef81c625a96255e4d1ea5e457e3b0297dd542d6fe5428b56b06550b226ac1654256ff5bf8522af3ac065f856ffb0a950957dd7d257d96fe148a5121488f522aa8b562e8919291eabf618887561a8ac2d944e512b02c62294b65132d595f25be819e5f056ffb0c95f62d5ac0957dd7d22d5889a9448622653ac365f195f606796fdb0dcfa27cb878a5f06513944ac36148876a1d58fa21a88aaa2d58ba2596919209e984a8dd830e0d76c375449daa56d6513944862295c97faa22cb1e3e8a889944ec32148a51294b97f9b0cc89ab0595115f4ec2a5f46c2f3a6a71eaf08f365806c2b188ac271b6ac231468755b07c6da1d5658f1b8a58db06e4965486c1718886ceaff6c13ac596cdb03d60247a9659b02e4965496bff0c7853e9608686161834ea23c146aff5dab1b88fa2a2357d35449daa5f4694f3358e3e2238d5176ac522b019da99c6c1829c65dab2d589565f5abf695c8b1aac557d3544833e05789ca1488aaa2d58b9e465913e76a9ef27a4847a5f488bd76ac522b01833e0579ef27a49daa57ca9022aa8b562e7919a45e919644f96fa186847aa538ee9b01cfa2a416c031ba875d5f4c87221dab165f4565f59796fe47a96e5afdd7965a591ea5fe6b17265ab15944cfa21b587598cdcaaa2d5896a2e7919a93f912a8cd878a94488263b78a4a8b8658b962abf66216bff023817dafec26e2dba929084c312084a2e9afde9e656a42130dd813e084658b96298859d6ca629d66bf32b7a51994ec25294e6bef3b386e20a5862e0cf82ea0bcabeb2b7807a1d585ea079abe70328125af8c252af8633725a878a8cd8b9daf8cacaac8a45eac3a33daf6c94225287ea2796bcf188abc5962d92a5b7abda593a58aaf8483332c8831962c62e962991e64a889a094a51a0cf82ea2b798ce653896a1e2abce7c86be32d597ee2aa8ba2a2f919264fa3769e9983eaf7c6d60c78f421a4825218ea7f21d584a2a066bdb64aabbe464919a8dd90ce45ea4feaf697ee188abc656a6bdb2aa8e9ea2fa5fe9e9993e60f86d6a2a852a48b9779ad0cade046ab0ead082edaf5c3921616bd325a955daf3c1ea2796bcb2b2ab05af1c6da6396bc36038f59aefcb56a56694b25a86c6a526bbb940a959ac6c0e6089ab19aedc256ada9b2e0bb6aebaba9659aecc50a1cf6baf09ea5b1653e7f687487c55aac6b21aa97995a1d68665396a9910cace264a4415b0c6ba4928a365b050570c386aa415aba147ed1fa3bb6b9f8dda47aae76bab1aea40e2c2a4498c4c27e0b1a31240f8b0a91ea459ae9c69e9026ba30c386aa95a524b3a686ba1cfa56a43a8b0a4926b9f1aeab9b9c78b0a98e6b971aba406aa06b938dda47a0d88b0a9c76b8f1bca4edae2cd3260f6a3b2d98abea8e6b872ae86163bb4f5721d87da3d56b830e6a6de051804dadfc99e3668bba2978945adedfcaa3ea0e5a39ce9e3a697b9874c2660cf5d677609d4e1149d65873cbfa0e68c06a3960ef83ba12a874865e88e60ef873a11e194a0ed873c66a195a1cdaddc77e27c8a8dab3cd3237763eb8fa8c3eab36b73adca1ba383a1c5adcce22385a1b1adbc4ae1298f8dadae0ca2b2a6c2ac16697299a695ad9c1a20f2ab31ad8c49a12585e9ad7c546ad55cb72958a720bb5bf772d8a026fd6b5b2f78bee33a6b570a28221ad4ca5629c82f19fcca629fc6b4f0f483d5ad2c2920386b472c78b460d06b43a1e8ade046816e9a68bea2fea3ba338a93dacfc78a32ca2a5acec39e0e585e5770e16a85f8a027705b0f2979b0dacdddd68948a028a06b331fc80e1a1ec11aa1e9a25653c6aa6536b2f21a885eacacc468ee6b27030807a0496b23094a0ca2db8acaac18c5a1f2a6e20cf6b1f1c09046966a819)) (q (ReplayFast.packedGroup 6 0x91ea74298e68172148ced9cbc71e0d580169cb95a19d6e9de162672f1458db23b687561da86ea3ee671b2f78be23d366c72db8a2a8e28b06a0566c37fca10a114a1f5944cbea3018d491afc6be09b8b6e2af889a99d8b869446677226aa8a09aa64709ba58f2afa4f69b0987d944c9ee0cf83469b88b469cf47cb2109b2e1f264c30cd8b49916d65a58096323d596391ddd93e593877660f46bf09b86bd0b2caba09e82c962ccd1210f46bf2dba5721af4af759199369cb97e51afcaf6188964660e86be5f948c734c9f5d22ec8ba2ba88c52bdc71e0d5801622696465f895a236c8eda0cf8d325e381e662c8af65f963f73e986d69d68bbd8cdc60a8c458bf1da87561b58fb962cc76a1d586e23ee57e336c8d4d5f4c31e3d086911b3c7f221945df1b385de94b57c7030811d5e4cfa6b00578f5bf9ed95dacbde2ff8e915c4c61a7b956ff76b82ba6b756e32f7843d59fcbdea9b565fa5da571566c07a4c9552331680928ee549311aa04949bcece3e24ffb3539f5d296ca5a2d24b0f2e3a37e0518b4a3cf843d2c1cc4e3148a292bdc60a7b6489f2a78ab262c475b32c8ff9005c016089a58a1d68af62be889ea19a8be596489f96280161d68af60898afa52982262be8aaa3a78b06596949227a86ca2d58b82580926e0c38f36494925ea288b0e331889d524c26e59041c725581c52bec286aef860a940a9852bdd64696280161d682262ae860a2bea8662bd99352bec75a00582261828286a61903e8dda7a660e4af71b2a3111d6c016962875a2bd8afa57c52e73e886d6a6c4afb96280161d68af62be86221b38246099853e1a185da4bb92e6a145327051817d2becaf62be489f2278a092beddaa2d5ac0d2bdcaaa089abbe466a4fe9788af618696f92bdebbe2aa8226466a4fe97885f2b09475b591a58a005875a09182665f9862214f86ce1a185da5169452a14475b2bd97e61888759005c0165b58afa005a58a5249646a19860a2ae82863a799361b2a84a52185be45ea4fe97f93260b355172698941542c6d2a6c54ff3138e91524d6461af9839521d05ea1146bf1af860a2ae82863a7a7a6417917a93f90d297f82ce16f93270ff9771476e12683a846a7ec51d31fe89492bec0162be96d542be58295c4d2f2db8b492bec0162be964531ec5221d547773a6abad1d6c7761d64afb005a58a5f98622af18622226ac161dd875a2bdd83a09ea6aa64d477718697711d6c6e23e88ece1d68f8a87d84a237d819f842846288a40b305384f5005c19e962801602c95ca2aa8776071896a5b14777466917a97f96c616eccb259f442f2f8855902ccaaa02c842e0cf815e16e8776071896a58c4777464a47a49b45bb3a78aaa2d5a98e596963259086ca25a878a2e7a8a24658b0244f88b510bcfa210b8522a4144932db8a2910bc0b22aa8b56a19842e2e791928dda7a6580442f25a949102cc2863a78aaa2d58b76aef860aa209192466a37645ea4fe9e9a5fe0b380b210b8492a6398268fb9711124d8be8fb976910bc9ea45b880e63740b32aa8e9eaef919a45e860a97f828693f82ce464a3769e98b763e880b214899ca7a9876245b84221b5880e5c140b3aef919a45e8aaa3a7860a97f828693f82ce464a3769e990ce2dd80b227a952645b86d6a2a880e14a922e5cf40b33e8abbe466917a8be8e6218282862aaa4fe0b3a5e23a79192433838e8dd8b56a208b7616e94fe1a8a386298a869005c19e962801602c95c902fc6d68c740b32008e9e2aa8b76182827e531833e057877602c8afa07189562bd925249590ae45e90d297fa2fa0e38c22398a38a5b493265a996e227a8e661b0916e16d85be02f8c7a14a87e616491d246083a232f8d2e10b83f21244afb464a47a2bdd6a698596e102cc33e05b89ca1488aaa2268fa21d886a22bd81c625580b25b34af709f860a3a7919246690ce45e85b697fa2fa14a8c9e39885925088e451ddc33e05789ca2aaa5725218b1a2bd877609f860a2aa8b56465919a44f917a93fa5fe327ab165b38afa255a3312bec786280a8712bdcaaa8be923692e87770718956b0440b33e88d92476a94e2bd40173a78aaa2d58b760a180161dd85222be80b2398a38ab019602596926e59086be0c38f36494925ea289232905895621c836a9c6963902cc0162aa80b2488a64257940b30058522b018afa2aa8b5602c526f580a6165964afb27280162aaa5722c6a88a5968afa46481c6255ab1658e4afb1b282863a7a37691e8afa9168f622c28d5a0daa81224996392c1c522b01477700594a502ce376a20a7a658140170a188023a78aaa2d58b76aef860aa209192465919a433913e45ea4fe0e3a5fe9c3a5e232780e6016950a14889ca082926e218815e2bf8b060c1830a1e188b645a89561dd8c6e02c8015542d1928dda7a6549a86656d54ff2aa860a466a4fe978a70e3a7828646490ce0e3a3769e98b7616e86a256695223e8a861521e98e5b45283265aaf549cc7ee32642b7a9ca869067c19e) (ReplayFast.packedGroup 6 0x488903e3988eee401a986aaa98362809526226aa8a608994e8a1881e7c889ce60f6bef33b9f31af7ce9e1acabcf513ab9b43b873dadfcece1c38f8da1acece1c3a869a11c6162ae8e9a1aea845acfc1b2adf6b173e7a869abdc7da8d7667709e8aba604a6aa624a676a9cea725516a770608d5a8c96a7361c8b5a226aa8a8c49856621878a25b8ca68db89a261aa9df21d87da208912644f8d3222c636f7c8a36e7cc667799d9545a5cd176416694f3e790fda14c9a2355670b110a011990e9ae355a3872738fbd8c4cf9e94d4af72bd96455face9e17f8ee9515cca647e544f185917a93f90d297fa2fa656900616d85be392820ea7751731ae86b25fa4c9746980ae32550db185aba52bde59a185827a2ae80162e08eda990a972516945651394525f98e9ea53864e0c78af63d08702ac7a8aa1a48a623b08eca14a843a30585b643590ce436904e90590ea488995a401a2f60d9873e97f82262bf830a02aa38645c991a108a7092bdd7e63a7861609e8aba64d8af66c7a852a12a312488903e392820e16fa5fe401a9df14e90ba46969731ac97e5a52c26e8e16643966a94e193a642a52694f96686169ba694b60ea59e64d69330fb873d9eec596313aa6d9c2c80e8d966ebae99839990e5925dc65f72d0834d966c01661e63873a3a385956cf829668f8d873c7fe3265b1f8dda47aae65a4b3cda6eaaa05517364951502ecb1e69240173b6801602e8b662b58bba95e825218ea53aac282f2922833e07a807a0a48126a92884216385868328392317a33e3028e91597cc920f551832f98bf6338511f80da21e0f7a0c539acbf63028ed6add4ca30e5a1cd2fecc0a30087826c747e72f98bf633747772198e0e21746bf2fa8bfa33840bb00580ba094863a94e833e1da81e656840bb1af80162268eda094863a94e833e9568016094863a1af991a2a789ea51394562e08eda64d8fba3a68776163852a5dca5f61a8965e39a8e661b697e60a1860616d90d643390d2905911e48892563bba71e3d88cb23288b0a3cc91820da80ba24987e597dc63ab0847773b68fba64d80161af991a2268e625dc8776597c6a2597a71e3cd86d260e565f2d68a9e4949256331917a281a6421e297e6afc98c51ddc63a094877631e965d95dcb0222d655baf7abee956807a97da57665483b210b858d97dc1e601e803e05f6577a9b842e161477731e87756e3c29617a565f94e82520cf807a654817ea9b858600b803e2f88126afc85591ddc2ea0cf959a597475b046a9311afc016095a98e2db9bd22b2a0ca22686be226ab2200546bf1eaab0e917863a98fabe2a92839228540ff33ba575005c6be00580fe1d6aa8a529475b1af801603f96421dd8db22268eda58c8ca61e2994e33b9f2503fc75a1dd8b6603fa8b636c8eda33b94f632a9f515c4caba55995123298d323a7860a47e40ff5c484fe1d687762d98fa61d49b8e2b3aad22ee894e56d8aba53d958e32a861a03f5b8f36c889a3b6994e33b95969c2973e32a861a7b557131d6877636c8b663b69712a2d812e33b9b8d5c4c75a2ae87762d98fa65c4a5f6ab495b63a685f256394f61888d5e32a95123bb86ca488a47a3d865f736c889a3b68cee65395969c2956596cc96e55957133e9875a2d9a5b23e9875a226994e1d5971255965b3ab4875656589ea2d686a256d86d28cdcb82549a3365636567027a7b95c4c27a565878a7b4860a5c4a6aa1b486da5e557131b697f91d6c5161ddaa8a36c8b662268eda33b994e5c4876a1d885f21a8875a95d86d21ba982295998dd95dcca697d475b1ba87595c4c89aaa2994e3b68db233b8aba2d98fa65c485f21d2875a9c2973e6378caa9cb9822188a5725f08d4e15d86ca511475b2ae976662e992632a80ee25b8e9a9cb8eee1d6a57660d5713226aa8a6538eda36c8cee1d597121a8a5b29c2cca61e29f255c4ea8a5c498b996cd8de95986d260865673a689ea09e8aba2e0830e3cda71e4949256497923245ba41621c88761f5836a62b8182268893d8a1cdb22268d4e34c9f295c4c75664997121b498355c4cca62aea72e182abc65f747771dd9712529852259357131dd971256a8b663eda7822f0812e38a9b8f53da28655957132268eda148aa8a5c4991e5de8cee633861a32c80ee1e2a2069c29b8d1ddc7765298b66959964d8cdc30e3cd88769baa71d1ddc77694b95b656a8fb69e0812e53da4e63a6827a226a94a653a33696c9821a52c27a96c983594bcfa6a4163371e280ee6f0628732c80ee6f547771dd97133b68b66959aa8a33b889a647977a633878a32c862265397eeacf8fa61d2993e1b2a2851ddcaba2d997123d4877694ba5721d5876a08986a23eda3365fb47771dd8fb61da57135c48fa61da571364f97863ed97119cbce9a3cd86c698840179cba94a1d4871e0d5801636c889a231cd4e231694b1c78356005977236c889a3538d321419e99a22cbde2fb8ce1a1ccd3247e68670229325a14e84a1b285b5a11ceea488a376)))) (q (q (q (ReplayFast.packedGroup 6 0x17fa8ad005ca0603f836a2268842005ab222b58256226a0ca2d98bba93d8c5a1f282ee0a482ea1de87aa9dd93ca8cf436b005836a61c884328180fe2b58b662ee889a0949166832a4f6ac887aa210a35a0baa7760c6817e0cf516728180fe2d9a57a0da8ad62ee894e51589c6273951a647850a34c9165546c61217f96f1515c36a565516762e97de3a78ab25154f5b832ab6a09580860ba436b28180fe2b58b662ee98160058eda0da916695eab0a3efa8e6273899e552942e5468b820c38f363d6925248c978b21d9869552c9ce552542f1b29789459c36a28180fe2b58b662ee98160058eda8e191660da80fe28180162d9ab0a2b58bba6058eda3ef899e1ae8b5a27aa335459c36a03f8a0600591662d98ad62ee98163b6a385459c36a56d512f1ae912d0dac0fe0da8a9e27f8016a9c436b459836a4bfc61217f96f90daca0603f8b662b58bba6058f9e459ab0a2a789ea253836a66a92fe268850a9168e9e1ac828650b8ca6a1c542f50b9821916ca9e5f097d65e5878a32987da1aaaaf298a88214bfca0603f8ad62d98bba6058f9e459836a66aab0a2a79566ac495125498ca63a78eee4bf923966aca9e27a8b825fb95aa6338e9e0a189a2643977a1f68cb2a0a436b28180fe2d998163e79166ac28a9e27aa35aab499aa56aab12549958e3a782860da59ab8d6951150bc36a62b51ff2d9ab09459c0fe95e8a05457c52aa2a5143457916691e914295d8f5944bce9a4928a3644b51fb3b4a67d47cccaa96251733b386faa0640ff03f95a143ccc521f0436b0c3895a2e0aaf214290ea43ca37645a91fe0da8926ab3475b2b782561eaab0e832877a1d6482b140873103fca0603fa59a20a917217c8252a02517328182523b68a0647e811a2b7ab0e0bb829645c8a9ea1e942e5dc97e660e850266a90ee45ea6023278caa47c992950bcadeac3811a0c78f420cf99d29a6517350b943245c51fb2268b6e6f487aa514abe120ac0fe9668a0647e882a227c6125dc482b28182522278a060058eda646945a51498c65dc878a140882a43b99aa60e831ead7833e059a55e9ffab1d66ac6aaaa9482b32c917a44aa6023bb97e6291862620a80e60ba53bf1fa899aacb475b8cfa65503fd5a228180fe4ef98c6094875a3b6889aad0833d4efca062db9bd247e95a21ea8acaac18b6e094a80aac3a776514a33d03fc75a3b680163f08a06226880247e991a64a994e03f5227ac391739a6833d1d6ca06489917263195a20948ade226811a2729b0e66a885e024875945cc0162818eda3f092264ef835698fab0245ca36f1c69f1d4efd3be4f0953a614811a2b79a4b094ab0e9a6875b1478759489ceda0058fc2281889a200987a47e95a2646878a6539772140851e86751fb226ab212bdc29618982f5281c0162818af544cc50aab34ee33a6a47aae4aa763d84b0325ba5e5281c8c228194a5282cece1c3ab15281d042230889a3b6aa8a58c8a063988a0a593aaaa590878a2c085fe57c8ee29678d4e3ef994e34ca2ad3b8c8c2410aa8a58c8a0a5938a06398aaaa5908b0217f95f225b8ca62ac8b82580830e3b88ece44c963a1c3a7a144cea8a58c96421e2964e25b889a268a36d3b8ea8a58c964e25b8eda3ef988a9164b031e2896e3298ab234c850a47e8de6291920644c8821282c8c24108eda8c4965a99086ba5908a0a4899601282ea8a58c8eda8c4a642590878a2d68b665968ab20c783460d282260578a0a457916691e91429c78b0222d89523b852272d689ea8c4965a2d98b820c39a4a21d8ee3acf9639281c8c24108a065938ee218495e53b8ea8a58c896e3298ab22d9a5625908abea14826eabd9639281c8c2aa296322ac8eda8c4965a9908e9a5908b5a1e28a0633192263b88cb257965b332a8ee544bd12e3ba489734888958a1cd1a2d2571345ea755410d61a230c8c25c4aa8a8a19042193a5b2967a43254465b32d9a94eaa295a95c4c8c2410a286a188616226a59ea11a5b21429711a18e2862309042185889a97795aaa11c702a2a8f420c78b662e1aaca0d1a97e158999a2d265df3e7a46f1c0a861656c73e977995990cc50aaf7513b2b387ea264885d230e43241088c28a14ff71df8ff5230ea8a185831e09e8b6691b8e9a492a84699dab9e398922240f913aae190066568c9e0398226910834e8e2815e11e95965638b5a2808876230646faa295b590cd0428a186160c7827a2ae8b66226abf291b8aba2d999266378b5a0d1822690c995991beb9e91b5043afd9041548d5221656bf7aa29545410d0428a16bf309babf1410d042a61c61a5cb50430c78b660d18226ac0827a2ae9856a619042331a8ce61c6bf32d9834e963cabe9b8a58d99dce9aaea635f3148c3e21662872aea676185a286436a35e5496bdf185827aaf769df1e298358d7c89aaa2a312608983e329896e8d798362d6878a8db89a2a77982d8d7ea8a6088b662af826e355a35e26887da60b628799d861609e8aba436984a3a686ba6c7a846) (ReplayFast.packedGroup 6 0x5d9836a1ae8f521c78eda3f097727c78b5247a84290a0c87a0da86ba3a68f521c78eda1cfab96492912e5b090ea43d8a3609e8282308a47aae4a4ba9c78f622bb8f323cb8ba214b86267b9a57a3f0452f31a8d5a060859a59195e658092e24ba8caa32c853e2f5964e58c8fe6270a32614b9eb6247963921ec87a22d8612185a57a57948b721ea57a21e836a22da6aa28d827a227a72e579a78232c963122dc87a0da88b62aea592ae7970e40fa8ca97848b714095e521ec36a1ae8f521c78eda3f09f1e22d86125dc905698f97662d491ea21e48b70da86ba3b68f521c78fc27c79ee618985c6792905696483f222d96462aaa72d415d772a1195e522de5929e8487b140842b1bc970d0dac36a10a830e1aa887a22d97faa4085fe0a1a2f6412905e45e90d25e1909616f48b721e92fe22d887a10a830e0da905641296fa32a8cb25fb97c23e7a90d457ca9e3bb48b70da88b66058f9e22748b721e842a1aaa37222d50079f8890521ec36a95eab4210a836a21ea57a436965921ec42a1aa887a10a836a4579056ae8827a3b3870eac59005457cece0da870eac5889d10ac36a10a85fe457a37247f9795457c42a18586125e1a89e57950971c78eda0fca60256d8a9e9909925412c6b20a1a569401d64e32a95e53a3c9ba355489f14285025de4743258abed10ac36a2e5842a1d0984a005990293d95b51d0c74247f8b96005982aa8995251d0c74222787027b3a872158a8a9227cb961ac80160c797ce9a195111d0c71e5e59602230982a281905e8bd83029a1952510ac36a2e5859a10a947a51f984a14f8b6695ea872005831eaba824609999020d2827a992816a637923e01383ca1bc978617b8e968fb442b967a57a10a871e58088c260aa64a6088ece3b6870eac5983e329a67d10ae59e1a88ece1c7960209e88c2ac5982a60fa64a608850a22790ee1d0983e6088ca65808eda5c38cee03b90066b6904a04b909605d842a1209c25227d17a93fa5fa5c3436b0da889e5f985fe1ac82863a3830e1a7a40d3a3d83a21098f693d95a1227c36a227836a64d954a60e86aa9ba964621ec626ab0436b3b68aaa0da887a5fea9028db85fe1ac8286487873e3a3a2eeac099253a3c2861ac85fe464919a433917a16f8eee0fc978521ec87a4bf869e1aa830e2aa873654692023988b5295d487b21e871e3b68e8e17c85fe5e58252aa94e8f3b6887a4de8aaa1c79382ac787023a3915e4354e8f1c0937e4e18e8d4e0caaa5e58286487aaf61cf537b1c786a21ac937e4e19796ac78e8f094ab0a0c7aaaa9ff833ea5dab5e01e8436957932521ee37221e86aa22dc8b68dd90eaabf4e6739d90b232f48b71aa830e8bdaade57c487b21ea3721c78eda22d87021929ecd22dcaaa5e596023a78286513905e466a38698e487b8dc8aaa1c78eda2e086a21ac93824df937a4e195f25e5ab1eac0831e09e8f422988a823a597de1a4a66a27a8b528bb843a0399192465919a952916a44f917a93f8c1aae18eea9788c9e31b880e3998a0208997c295c833e21a8b72057894e5f3887a22d436b1c78eda0da86263a38fc27b986125e14e8f0949456184a89e1aa871e3b6a41a2b7a63e1c3a9565d9973ead18e8e9fda8b25d3689f96d970d515c6263b6aad2189a5b698f82529468adeab0982260d8ece515ab463a3982a9fda8050dacaaaa27853e552965a185ab02649a2ee5e1919a46aa4fe43ea5e2089a57296085020da689fa27965a4369849a27eacaabcab420898aaaa27830e1aaa8eeac4689f5809836a27a5e1abceaf2ad0c61218595e5abceacaabc86aa0c3aba6ac4d6422d49202abfc69e1cd6af3ab28ece3b698368bb91aa43eaaf2abdc5025c36af31cf80ba5156acb09baac9ab4c6aaab06acb1c78eda2db83462d1a955ab0c70e7b36aab2dcab09aa9e7f2ac750bb14e90ba0ef69573b3870e95664a72dbaafd8dbc71e0d596aa3f0a36d281c27a2814e8f2d1a9551eccb6aaa9a4a63a387b228a6aa73a08e5da9dc9be0806a733d0a335a65c50a1ce697f089a8c5a53cb6226d8bb9a39c50214294ed906c6269065b2f239833d028c7b66cb80a1a32c226a1ccb6695c506343babb1028e996028435f418835d947c9529476863367ab7da14c02636768472aa86ba3a6827aae7980ea03d1928e18689a02c79e83267a31bc9601995e6562b28256832831a0c587b6013a55ea034ee798c8ee5627e7a26278cb25d167a332a8ca65cd677b1c0a8a99d5c616902669b1c39f1d99fccee7c4662b2d88986ab0a6bd979c9862ee65d72718d55966e77a46650d73a78286435657703f87365f7921eaf2827a57c65633058d3a916c88610e8d25435c5b6435a4ba905a45993dc31e9a1551b1cd90ee546921d5fad7ea48892368dda4ba916e2f68e1caf22e8635b2aaa8c98cdcd96adf59ab97592395c4cdaaadf54571c794555bccdaa276554b3b3871e3b6ab1d546ca365c454571a8a559459c50e1d04a073a786b2513436b1a8873d03fcaaa)) (q (ReplayFast.packedGroup 6 0x874c882a1f498b27b8b8a220898a362a1d1914cb8a969419f067a1f58c5cb8a220898a362a31634f8d3a69240a305e80a140ccaaa329922225d919aa5f9031903e1f688a84867fc63ef32f87928e1d106471636f8bb991d8d6d23e17a6327186a61d57dc24657d49832208982a0462872e28d8a69261d3a88a2856f1c98a2208d8a2e287ea9cd9a4a34f87a28c55a4b3058d1a91559d397d8905672c54e08859af257a59aa8559976f1a02a0f8a0b964dca720a4a525649c62609482e9612ca629ec582732aa6015e2c28a09082ed5d0c6f291451d705791d55b6cc528ee56c30c799d10b2c2260b2563baa296395aac45a796565b78783da79248432109ee558ec17626ea6862d09005588cfca7c1554b1a7a995546d0f692eaa11488c9762ea48432109ea521ed22221e9235545e8ee9788af2aee548746b909151ec6aaa93504b1429049515c7daa8491920b4a7a94e0c0165d0537ba0890f54bace9a4b88eee2bba8254b8ce9a988524746c91e1489dae278783e2792442b090842947ac2861ac836521ee47a92e887941bd06e0e051d707d820a060894e24b51631ae96a9439c50e32a96c13d6c6aa1ae98253bcc0165884ee70fbaa792e6c50e32a8ee51cac7221ca9e85263c16e87448339319ee91f5c1060aaab65181c39e0e686850d6c45279e419b0a0972e0d6828258688322b58ef262190e66158ca606697b63a782863d698722a789ea3b68b82181a82a1f587da61a89a2aaea6c920cc2823bc98864399856329819a5ed8e9e0a18f5a61c8a9e27a835a5868eda2e0987a3f38b522e68976464919a45a917a44a87da3bb986a17c8832618898e7d050e70a0835a5868ade04693ca4f382524894ef30a0819a5ed8f5a61c8a9e27a8ef2615972e3a782862e0860632ca82a1f587da61a909706c91d53bcc35a0a0961a2b7811a4f293ce692419b0a08f5a61c835a5869096a898ad6618819a62190e66158ef2ac6a419066cad65cb9872a8998624f293ce2738bba2c691ea6158cb23bca41a039810e0408226090804e458819a254986947ac11a3bc50970d682825868f5a42548332a7a6ee25a878a08982ea5cb80e620c509761c987a43998562d48a9e4f293ce094862642582ea5cb98620398cb225a878a9e28b9d439c11a2b78ef13d6c35a0a0961a3d68b96a8980166184f5b0d682825868f5a61e50572c78f813d6caca4f293ce2dba656ac1875aaed986239898563d682962d5896a17c90565ed50432b589ce9ad4f2b1f68952209419b066a6f92becb960054a071c0a31d231c43613e480f3148c4e28647433f09ee50d6c2820d6987a203a64a615a9122318f9e6218ca63b6988699298569418abe26e8a06099a4ce1d09869231c2826248282203827a9aaa4f6604480f0a082b20d6987a41098611eccc52351435b203a4f63b68b960d68fce0a082b21ec97b6182864a7b947b30a0827a604a6aa6248eda2e5835a3f3880e9a68ece1a88f822d1a6850d6c80e93d880e26f828205d93ca4f38aba09e82b23b698129aa98920d6905e8dda4fe464a2ee61ca98623187b27b98ece19247b305d8b720b188c60899ee6ad196da1ec8f7d0d6c30e09e835a060a5c1231c9be05d8b720b182ce08980e699e820a2d08e1a243480f0a08b963b6986220398863f388c5203c282618abbe466a4fe45e91922ae827a0ac8eda2e08f2a5eda2fa97f8afa9c3860a3a78e623278226039864a665916a203985627288628e085953cac2826188f2a604abbe4668b9609e90e695f98923a6851e7a9a98693f917a2ae82ce3bb84225cb50e73b6a59e3f04f2baef919a93f917a464a3764658b562e5827a0a08eda2e0a7a6ab7830e47a97b61a8835a6248ece060a55a3ca8b3e4918fce6728f8a4398daa5e252472d5951661a972e255887697e917661589ca66b515f1059e1d44bcbee3515097924a679415ce9e8d64f332dc8b429a4a33d3cbcb420d240d73018d45034c0d60344ee309b833d2f5ce0a3264197080820a06580c20134a079418a6226e8d5605daa8a2d98a0699eab468c48b42241890e3148d461f38d060218f8e08284b207e4a07aa28b66990817626ea91299e8fbe2d0a7d62418d3e38687ce021820922dc27a0a195f1210c72e7c1452f608a9de60a436b56595661e2957d0a0c2824bf852e0a0836a21096fa9d9970e47f836a0a096fa521a76628195e5210c52e0a0836a1ae8e9a210873e49296c243a828632c8caa91eab925fb97c23d889c23b897d6247924654448430daa59214b82821ae871e22d91fe14b871e0da86ba0a0a59222d8ad62e58f523b683561c69f1e3efa94e2f5a76621097cd2f5ce9a3d48eda5e595260a19486a1285be990917a0fc915e60d48b73a68f523b695f25298286521a84a16fa64245e83f2457964114bc2820da852e184836a0a0852e1ae85021cf924a43a90f628d828691ea4ba5f9887b58fa71d14bd6faa2f977110ac32ead742830a0861218595e695e82821848616579a63e) (ReplayFast.packedGroup 6 0xc4930a4c1a33d950c2924935b2f005989d1f2d12e08987ca0cf51830f9a3d91f2eb566058ad601e81ea9f581260a480ce0328b8e66387ca2a3512f0949da13ddc45a8384f732f6912d1f2cf763dc84f5139d8162e384e69b78f7aa3e46bf46086be9b747b70948ad66058b8e832aa3e6cb8f7aa3e87ca0bba6de1edaa751f2cb662b5a94a83282521f2ab556cbcb669508e822b5aa3ea52a0ca094ab56a1487cb6cb87c9a14cad62e3a7fe0bb8f8ea1484e70a282929b7ab820e584e59b7cb660a499369b768fb0e5839a13b647723c8d4d64dc28a64d62f31bda475897e25e8bca25636da259897e25e89a8dce89c436f076836d7e6df9aa3fa8fa8355f9b7eea0061139f99afac29618ea51a94e9a82298abe9afce1f680483de82c687f29fa87dafbc0221566be38a08ede89b6bdf10383f67dd60a782983de7ff4d7f35fa811af5c6323af85e1979cb629796bb709490b9a2ec9722e9537b3eda8b9084c266084473b4de8739ae7c99e9bf59433ad8f9641150e718490e5477d1de3ce9941a03cb66a036b93137a5a9377c92a3776b673e59815ad7c7169a76b572b5a6b5ad0c28eac9c2529d0c642928493324c91919b2caaa9bdaa8128cd0ea9b2920291e8a329d06b1b1b9a69d8cec292042a339912ce9a185a449934e27a804845a849583360c9a1646464c734f8c1566bcaa61f699ad20cce8630f8f151cac832931872a7b263b71b4843d555ceb63e24b072c18a2a93488fa2b0a791539cc368ed549b52694e603b9555ac4c8a22058791ac3cad62f16b0719fa3d58edca021e5a3b639e497b36e891e25e483b38a883a33b63bf392820e8ef45cf29985ce036435b787835a7c16af77979eea194866a7966af37be845279b4ce72fb8ce5abac4667965e5f194865e79740db03783d60368a8dab4c4867a663db8f68381ab2c02e0078125a75c91e55b69bf00b801e0475c3ba6fa9d6123846270e5de3280a051773c06e01d9de176dddb601b80767735db776d80727fe6ac35f180c29a781d1215c2e6215812d1e6c79a08d45373928535429c18e40a90a5aaecc2a0e068d317ea8d1aa9cc4633a6aa32b78ff6013810a21768c33eda8c158ec9ba58e81769a1833e2d0809a241563b3a396390c8c3220db5ad322689fe1e2994e6b4686f268a86da07c2f2a0782e9a9deb221eaabe1a6dc70a9a7698f095a98d7b1df1ea6d9ec51e6e5261e66a4f0838231a92c3e2101a081a88dbb6206a251a83c04600a817da77c042009817da65c88e252669b3d08fb9481d2069a669871b98765a5fc176a9d690302a805603d68ef30991a6766c792441908170fcc3a41b4a4b77f84427964a377669c3d20bca36292882d02cc0b210f68cf347843da32cb920c4a1d1a2ce89e91faa81a27caaa2ea49330b4a47a24c687f2d1831664d68770c4886e9e3836d9d1cad22f1669b77d9dfa1079e0d786c3120dd5d9b7669e1a11a846e73a5e1b7669cb2120aa0d766c48612284727285c3f7669e1a70f848ea835e1b11ea699766dfca71584768015207481840a1009ed5481de961049e812bade1a7668a027814a2f3aa85bd24ad1f648182d292e8ba62ea8aea28b892924dc71e066493324d8932291a745a1bc1aeaa88b1a2c8893e2a1836da18cc3e33a684b464a47aaa0919a3a6827e1ad944da09cf423df68232068791a03cad23e58bbd42ed0ba16343631ae8361984c1ca4746607937a86160cc30e3cda6122ea436391ea3760d857ff5ff86c61aa986d5ffd7fe1ae98315a1e606ab752430c7aa49458d1625a1454f2b692410cbc32e15367e32a6a8cd9f5c1d6ac967b32b7ab0d4d4c77e4d4424b09a8249361cf9236147b31ec8905589ceb63e696259d4ca5e9d45a170c3a47a8dd8f3668566230a1a6219eae59e54467a336aa6e99e2c2523f465039cea50190bc6ba90b43630d883662c28a419bbce2238289099bac702a064a4f8dda47a3d78f622c28a4d9b2c6ba43a90f6487a47a92e963e29066ab32b919d9a6c47e71165034648ba50b0e5020b066933e4a57d99ecaae17ea8ad40fd03e93fa376466a6798cae32a12e8981474c882474667f92ea41699ee95a2bca639990caae09e86ca3aaa8826038af21a266233aa8689935cac693565c333688618d4c0ee8d465b33eb8632a17487b2aa8879969c46a80c5b1f603827a2aa8e9a6c7a80d966c2660d36593140873d95ae212206a221335ccd695a657729985ed95accce305655b96795258bdc61640c61d327ca8755fac45e83a4d93364a1d1435c61296c50bba1b8585417c95e54d454f153ab55399c3caae34c6f0e7abd52b9c882250480b20285fe2aa82861ac921eaec480b2aa97ea17f86b24358e4a0a1921e1cf8e9e2e090ba2e8a2ee2ea8af22b9a2f6417917a434916e3bb85be2028c2231b83f239950bb17f86b21cf8e9e0a19192466a376433917a9e9a2f60d985be3bb830602d850231c90b9949d03644364f327e89f615664cf1a79525924cac2216645710da4f1))) (q (q (ReplayFast.packedGroup 6 0x4b80c6032ab26af29e320fe9761004c4621139e866549f0268e9ef615d856a7b29eae00488022069ace079825204b40133928ede118844e7a18c2e0049ace079838a14d8db21498e6e7c1874e4829eea414aa6914dccc232d83fa31a9e3212b9efd0e2ce4a30b877233f838a4709052461aa6a31a9eea12d9efd004cede30b806210980121e48d3239b90b23304013443921239b400b5aa8d2a77c8c622008e7a798800a7959c0a39d8576767400b34a96aa77c8c622008e7a7988c2e8f19e76702808e68e83b279a8bda3b78e76767856a7948e4a39b920a485908641491120049e224738792002806214d9ac2166aa9d473cd2a5aa9df2318880239e9e6230ba3c679d9c0a68e9e6a3b79e5a023847a7938e76767856a7948e4a39b9212473889a2288d327998cc207b842605f9ac2094a9bd39dda3a79a807239d63c731783b20239c091e5c0721e54e7b5aaa38277c4c635aa9df234a8c6279a9a3a7024c633189ac25aa9df28e09e622068e7a15d9e56109973d39ecc626b096aa77ca382798881a0188d2a7679c0a39de3827988c2e6549e762808796443921239e8e763b78e4a795855e7944c633189e4e11e9e59318d6aa77c808234aaad63178c6279d9e6270281e6ab2812e05f82b2094889a767823b8f1807228082390b6c0c60b6811da14c4b2ab068230f98c7202daa35935cc7202d912d658c20e6585c0b9359c16702846270a67d377c9e121189dfd9ecca027cb6743abc96ab12196a99b7cc7244b66979a59df21209e599a5c45e1159dfd996df46995c81a7ca655f79a845e7bd65277d6a7d27d164d79359e6e1179ef9935c48eaba64a329290bb42ea4a211d844a79664a3705844670250bb29290ba79363e32ff8d5142edc0e1179e85292e3328f890ba1118a4908ee52608e63e38cc9e4e77c846a7966333abb9cb56cbcc366cb5cb772da33279b84467be63bf28095958ccc47a1139e5972dde4e7a684627a15b2f28080728ef544f3a7944d494e356092505b8d5a935293e3822894a3f1ae8a4d28edf367cc8db67ce468b28f8a3a1a249932b38992a21a811290d2524168f36290a43d6c3c09ea665a270958aca0bd51d71f68876475a33124cc932a1558830a39881546d51a1cf516f09e916d665ce8a935588306aa345617e2ea12ca3455e2c28e8d184b29a7524b09e861649256e793fab995acd8160458fbd59ec5161d8428b2b8816605b967a040a55e093828a928567b9a582f91d6e6561d6ab6905ccb422c889b21e9817224156672b68869569cb723cb891154fc39e0e585d954ccc26a0854bb0ca8f421c186914ffd3fe7df83fe66553ff0e88416665512f0ef918e32e4f633a68f61445ca8229786423c850bb7939e861149df541cc7160738f8e2cf8b462528a860df42430a282429d04f7b9f684caa4b42bf0af8ba1139e37e344a3e210f4117045ab5613981ee6a047b70a3a345139c1166058fa63e78525045c1166058fa63e78b66ad9825213983420c487b614285025dd828259d47b72e587b6a898f7a141985e5ac80166204f7b42e9665139c25204598163e98f9e2b5ab66ad584e69ec82920bb81ea9f5a3461ed912e4ff94ad139cad6605ab562d98f9e3e9811641c825295eab0a3de81de07a816e0bb978a17594ba14284e63da9115139c1166058f9e140934e13954bb6058f9e0948f7aad9816ea898fa60458b96922930642e819a14198813ded8163e78fa63de81154ffc50a0a0977544bc50e569828253050bb5ca80165c550730598f7ba3987b753586bf141953d13bc55a42e423352e801654c4117094833e04582522b582ee6058b8e08c8f6e13b839202390729b744ef2e381160949cb62d9981608c8f6e8b7a57aac28ad60bb8f7a0a49b0e5e28f9ead9ab5613b84ca0d187b62d0894a1af912e4ff89da05e85d54ffc16e175512f2b582ee0a4a93e6898092ae046bf996859210f8bfe15644ef2e381160949cb62d9981608c8f6e8b7a57a2b582ee0a38f7a0a4978a3e7ab66ad5912e4ff86be33baa8626484ed4ffd12e05e8986ad384ef07484ed1afeb5695e81162b5978a09482ee0a4981608c8f7a3e98b66ac2828e2e39cb63dba2de44b82ea17c82763e7ab661af89da074a93e6898092139512f077816e445eb4e13b46bf2d98b96264a58e35391161af8cf36cb8cf1445d11644b9679445d1b60f58bf2156911544bd72aae89709445d1b60f58bda2fc8f773a485911afdfc63dda1b110bc6aa1ac96e508cc1162b582526c3a7fe5e2a57a2d9ab0a6058f9ead9ab560d18b463e382329b88092023817a05b842e21996f110be65a31f859210b8ce108cc1160948b660d18b460c68ad60bb829295e98163e7ab662e392421af823239885920e4a69641ccbe60ec423395e8ad609482ee0a48b660d192420ba82b279f9da27a59ea26b1820e15e805a08c9df640d841641caab9406d11640680f11f2cb8e4ff411744b82262d983460c6912e089833e1f28116992aa8a05f5307) (ReplayFast.packedGroup 6 0x51c8aa607191920b49406060919a93f917a2de93068d187b629982a6a8f8aa64bb93868f189ea50f530706693294bec2a60de492f24b92964f382761a7864e300804610f942a257800a4be9efa3859ef14bec00a7d09e7a7d78e1e23c9ea62acc44a70c4a53849a182113a27924be7c6506449309b849109dc27690f940909dc93250a93ce4a68bf62f98cea4d2944a32c89522ac87da27c877e09d914e454917a44aa4fe496a602208a5faaa093761e292d25178a5250c42775128cb225488761f6892e06080164c5a3467d49f3238b8275294caca1f242775128ab22de8a6609d82a64dd8e9e294aa3e50c5263047885d45dcac2a8f4f9b2afaa3d3e5deea7979eb1291d43635d93dd24cd2aa291893251f8f9a1ba9679291ca464f34a431de87822dc9a7524cd2fa3e58a461938f3624c93c24b1928e2ab8a424c2a5224d98eaa1b0930a4f08f5250a802a00e930645d93b62d5a9524f18d764f6a6b145dcb9227c8b722fe506746481c5290d2fa29189324b18f9629093c124cd06645d927624c8fae18f94e524cd066498917649d86e6786818250a929e2598d5e24ca733288959545de9e645d66b32d5a8a1498d0663e5929aa799315419e7320c3827a419a6b23e58a424dd506718ca7323e58a42af19299290c6c60c38aae98ea3764199192498942aa218a422ea67334be92ed70eceb63e6a9094c8d9ce70e52fb4be8646193804a3029322166855a00a8be609483b216159830f584f94bed2fa291928d4c8d2fa4a1802a2f999820ec97ad4beca4646b93cd45dc02a012804600e93213e5ca4690d93cd291ca464bb8f9645d8b8666093853e5d1763e592fa291a732045a76651f67331668ad22e182ae3ada7664bc468b2d6868990fe7c64a6517745d945966ecf3651f4f9745d8a46193ab424b48ad22e489f22d983129118f962fe473317d850e1cc52fb50a91764c58a464ac98324c6803a011802a0128b8666092fa1a9871e1938c022fd81164cb8dae1c68d5e7c658333ea981545dd17660c9329662c6aea215833662983251faa1e09da43e8dd91928bb877a832943d60cc6aa50a98322598a432909469662ca464bb5177291998a45d92ed662cb92291864e3008c0a51f92ee3d399824e1a616497a4ba6628b4ea32598b50aaa164fd8ba6253896629099ba56a51770a3aa1d290d42a257894e66293f51a2c6ae290868a45d65172b48faa9454d772729989291d42a9cc864e3008c0aa14a8f23cd86ae4ca8f4e0c4a8ca2d38b662db8b72a38945a50f941a8bb895621d9192a36a8a20b49386291870a24b82a69da48271f6895e35d82ce2098c26183917da3ce73251f68873cd8d5e3d7685304ca3764648a22a14945a8bb943da1dc60eae9685350aa73251f813241992621aa8f363d78d5e9c7cad29c794699f4c30e92767339cc932a09ea43e8dd9192288943e8bba80e51667339cca4be4e167431de87822dc89019ccc6a617ea80e9cc945a1a7a4859cce73250f516718391659cccac6a8f61d32e18b660c7a1d19c7cfaa9115bc31e29bc1994c502856644b1a7a44998dc31e1c64543150998198bcaca28766271de8c0a18ea0caaed5e772b29e7596ee7429f451af19193e135dcaa698d4113044820935ccd722f48d752edcb622ed50ab46b90a9406ccfa4066587308881a1e564eb2dc834991fc0960ec56ab098a585448cf369c7a47ea6a511b3eda535294c9521f689ea2d6878a446916a294913e44891525aa51bf97aa4e90e1c38631d91bd939dafa0fb9f75513d44e43b56e75b982cd91ac60a09f8e9e1adab96af364231f68962357a97a9cc63c709f8e9e97fa5ba9c3615f1c5a915823cb6e095abca2b283129dda42179dc2622895e6328fa469795cad63eda44506bc1ae8d15e23685a62d767c632af15bbb9e096b15d8cb668d345df18885dd5aacf2a03991d549bc71249b565f2d8a8f10bfc2fe1a6440378f841277b43eb0faa15e82383da7f943eb1009fc20fa9f7d100c3de100a07554cc22699454e7146a98535ec06254c4d2735e8d250abc03a01282aeadd52171b885e9484ebde6c8520b0948c6d477ceb64779bb9473c0ee989518777b840a78f510f02687c5262cb6a2625103146a4e542cc996a04486f0c4886ea1d808a0d150a7089a8d137acc3e37a8d45330c0aa20680f6a478cc1414cc262048dc21e4a38632d502f311a791004c13a24790a610c400b004800a11896aa34aa7d28e09eed174ca8e174965d406cdba31d891e0638d6e46b902d39ec0928e7a73d39dc0aa0188c2e205901aac44e6f2b28a1933fe7f26ee4c634409052658438b0ff838914dc07a079813e9f584baa14898205f438b31c881a0188c2ea3b91a634caa31004cd2a5aaa7d2702808e00284621139e8668e99527bd9f020049da60e29eca1579eae0839eca01c8a0230b9f061d485361e5a98a443453720688126b39ef20798e2e149438b7c08a023b78536200881a6b381e60e2453701c94e50e2df023b78126)) (q (ReplayFast.packedGroup 6 0x3ac92e35d8db213c852209e80ea50793fa4d68b5603b860e8b840eb09e8aae1db8d6635886ba6038baa487a67e40f9192465919a497836290b913e44aabc2062818624989222bc83063a885b24d0933e499887e20980ea99c878e20845b3183a591148c27a2ab82b200a8be600e93b24ed8b56071919a44a851e4ce812a0ec80ee97ca2e210784126bb44f313ca42a4b144f324b8d7600a8be600e85424b292f21ae851e1bc92ba04a83b2140951a863a18638885b1060d6263eb8d76060950a4e341832de87da2a98a424e493ae07191928dd82d2501818246b92c209e84f21a886da98e935e2bf8eaa45a44f31488c0213c466335d893224b8bfa22c86625159419198cfae1488d764f58b561b486624b2a6a246482d2a4681821d948b322c93d64fe93b22d58a3e2e948b351588b229193b52fecd762fe4a0f35d93da09d942a35689322838bfb4c494564c34a0f35d8a0e4f58d5a4f6827622c8a4629093b5291ea1228fca3e4644a0f35d93da50a8a0e290cfae5424a0f2888d5a35d8db22838a420b49192071a8562a98a45290cd5a35d8db29478a463659e624fe4a0f4ec93ba947a7aea1549334e4938e2a9a51e0b4906524bceb63e4a82522cd392913941d21fd17e3098c1e22c476713d8bf600ea5b20f546ef32ba5f1198c6461d9438f3869f4109dc93209d94710a3d8264d5427709d8932193838e198828e3ed937a94daa0e3ed8be6498a5362fd803a21f876a0cf857633a86220f586ed21fcb663ed8bc200a8c020118be6387843e0ec93211bbc02a00e812246d927d0a3c6ee0a386620e3892e21f864e0128c0a156827630080463e88a0e1a8843e7b14a0f954827524bc28e198838e09d9daa21fd2ee51f86c66c7466351a828e50a866221f8966a2791928dda7a64e1487f4aa942a19889660a3838ea2791928dd92ee09daade1a8862263947e36a192a9198c6621bbc28e005940a1b9da864a646c31b08ca632c934d1b0d3e632a933d198c2760a389320e385b63e9947e3a6abae4bb45b72d9877a00a803a7cba8b61f99f5204a9ae220693f50e3c27624c838e1b6abe90e3c64e0128c0a156a6250dcc63a4f8428f4ca837209d942a0a3838e14686ee92683122e4864e27c8bfa66e8b4e2db8b72283947e3a69386516941a1b0aa510e3c2763eda9a2911437309d864e27c838e2e18b664ca8372454438f4ca828e24c8be62fd8ce209d85b6198a4e20e3871e1de802a00e86e6047a93e278a7428da87e2a26a2b11f8d89e47c93511b9e9e609d46633008be635145b709da49a24c864e0128c0a15683122e48c0227c8be63ee8bfa2dc8d4216d9e1a1d8849ea26a0ed16dc6e609d438fa6882750a3eb1a09dc93209d892e0a392aa7e294590a3c92e49682764f3893250a8aaa39a85b64a7838e2b7828e2ea919249da3769e992850e3d29e2aa838e2ea45b739a925a2aa93ce24b827624c942a290a87a0e3a89e0718966503438f200838e45d943d0e3c76e4bb93861858b5227a91aa43e919a93f917a46490ce2aa8b7a3a786a697f827e9c3a8d245aa4861cf838e16d84221f8866221fa36539ace6a4aa529f259929d39ad42a4f382764968a424b3819a4b4a4be4ca4a4305d8a4124bd42a4f3827649692ae39a92aa9f1999e4b3892e92f930524be7c62aa892e64081c6464a37604c92d3948932d4b3e8b2255941924bc92e4bc8956a2c4e6b4ab925a09d8e6a49892d24b3a7c650292de517a4be00593154b7ce9aaeba5224c552cf09d8e6a498929939ace6a09d52af09d92ae4b38e6b9e0999e4a6428f2e4828e9a7871639a52cf5169263aa292614abd25a09d93ce50a93864aa85fe3a78aaa1de802a012877e011803a9f189ca4ab90ee43d917a92e8eee8bb81c6327a49250052af1a985feabf52a38bb9595498c77a00a877e00e8ace2709261496c93251c50331a9a7d13d5d3161a2c016502427724c94721a2945a3028be61a2942a24c93ce09d8fce3d5946a3a487e61de89664fd943e329a8568a9a2d24668a0277982524bb8616a314f5751a893251c8b6e3d589321f9942a6f492d24b29a32257a2ba2749a862784f572db861651690324fd468b2e1864e27c8b661a28f56454c3122fe4f571a28b9609d93ce24c8f564c6946251baa82005925e503a4169e592daa89929d3d5c68a4f3893250a8f564fb94764c7998a496925e454a416907a79650492dea8992a13d5cc0209d8bf61a28dae24c87e650a92ae4c3932e2588ca63578f568ad931226e92754abd3ce30082762fd868a36b89321f992ce066942a3299f4a35792ad4b3cb9600593fa4f5aa82497a4169e592caa8992911a2c9324aa868a4c194713dbcb661de87823008be63509a6e6c9468b2d9a8ca06aa3467868a663dba44509dd3ce24c942a09d92aa8c489ce2e1864e2de89f24b388762d98bfa35599ba0c083124c1947650e868a4c752cf1938b8627c8b669f18bfa504819a0c4931124be7c64b342774fd827624b942a24c92aa) (ReplayFast.packedGroup 5 0x1e5cc361e5482780e80e9055c15622548231848b991f9caae54547cb2d6a6f1010c042a0f478f2a992211dbcaae97847673b497411b0cb5e963468b1ae942d198c3ce17a45b72dc8b6e8ee45b302487d223ea962a0c40a32da80a1150c54216c9fc20fca02916cc3e60f6a1a1150e0ba81d840a7df452325595890dcdf6274e891e7d0428f7d89f4236e9f5d062e2fe2a2a4d9061cdaa41c40eb148818a03aa4f64aa40eb062ab0203a81861508372062942a4aa85de2aa943e50692ee4e18b52255a6a2a2f919a51f917a4b9828e51a454315081861a280e90dcc37216c802a011817e6a045b3aaa8189150c18a47f8c0a03a8eda062a1d23d08b8606183562fd85de3b582ae2b385424469a863db87e6a2686c27d1454306180ea2e5801606180ea06292960d58eda8748f423028bf62f98b661778ed62e182ae1de8782300937a35189022ec85b5148c522061828203a452303a8186066928d13ccace9114367453925690843632868582287430715a856e28a4277a8a92a9062c2764ea418709d932a4ea86fea4592a9060c626ae340eb03a947209d8182061a80e4eb4187060818651f418351c80ea9c792aa3008f522fd8db236b942a35780ea51c8ad23dba506060418703a994251c40eb03a9459060e89a7d540eb09d93aa4aaa6661f8941a09d93aa51c87e24aa80ea062818650a8eb69ba8d5a909895606093cd062c18650a932a09d939690993c62558b562e991aa43e8eb62e387029ba904635694564f98ada062a59e0ab418b2b6877a27c877e2fd803a1f2811a5fb88664d383d61ac8f0617da08aa4c9b85061d42a4ca818651b818a4f1830646b92d90c1c18a4f189562d58b7a2ab827a9a891928dda47a76797ee1b2a2e63aa83662bf8b0a3d99169062c9562d586ba2e98a32464a73a5fb85424b685b24d341873008bf636b8186a818d327d5418750a8d5e51f418324a913103ad32a50a827651c87e24aa8d764f68a0e1988b7a06093aa24b80ea06193b24ed93d24d987da2a982861b28eaa07191928dd916a2bfa6a5061c7e251c92aa35d93da09d942a2de876e0d8941e49a93fa4e28b561f68aa60a186b22e79192466a37643382d293f922a9a9818a0618afe0c1851e45a8ea613c92f28d485faa3482ce0168fd63f890823f9aa4614e85ad13cd3fa2a9941e2d58b9e465913e46482d21dea0ca51091d603999ad0d8c7e251c92aa35d93da0d893d64db8b56940436335d93daa8491929ce9385))))) (ReplayFast.packedGroup 2 0x25ec0b628348b322c8816442915625e4a0f04d901927cdbf672949330caa84124bc6ba28c45cf2a285cd24ac062a3b406f01b9c3d249caaa4ba49233cf8d251afc5021af48b330bab11010c04601048973418de9223c63a482487f2238d7d))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,87149),(4,2003333352067440134),(5,16265550367),(16,27553502854),(26,3523669570886154),(27,27016025885205),(40,14872049166469),(44,4295673070036801190),(46,128660),(47,17626474054331),(52,8670640303840903),(53,32274499747),(54,4439649723683007655),(55,52260007),(58,105667),(62,18151616032777),(63,4263983551901215),(68,7332185669703813),(69,66962073),(75,26883465353),(76,19662509981209),(85,27702433451),(92,14114511200901),(96,25146772633),(97,34290114207),(98,34288006815),(100,6838846670840452),(101,1921962380578309609604),(102,25807876639),(103,17623909749816),(107,27824827537),(110,3735817413582200452),(111,31998184587),(113,24202298039885),(132,6838846670842509),(136,12252775786643),(140,3681703572411826240),(142,8050397425685),(144,65352339),(146,14663329325702),(147,6836921314907270),(154,55911045),(156,7507624615810182),(157,26223132314),(160,31752735),(162,4492423663213421197),(163,17624191836273),(171,4439367833563511960),(173,4620674625356528802),(175,1750639672488634376),(176,12426134022531080),(178,5049282376677208584),(180,211791),(181,12528190827145),(182,12733407892100),(186,24736245896),(191,1182763120097559780877466),(193,15146924730021),(200,21380015758),(201,1792258112351080090756),(203,12875144177811),(204,6838640511356036),(207,75916),(212,6836920374337156),(214,67196068),(215,1173121463805031446),(216,15147331848357),(217,14786179920862793),(218,14595961987141),(219,6238580965450381),(220,17624184462415),(221,25543128206),(222,25543126158),(223,13078081645710),(224,20079519484420),(225,7335878853892539431),(226,7504533933577),(227,16593258111568),(234,31455794829),(236,59853444),(237,20210784423430),(238,21516454481445),(239,20217226874374),(240,201523),(241,20217230544390),(244,15896651830404),(245,30917873286),(250,3753480931387678761),(256,8174203784417830),(266,49099411),(267,6556808893976607),(268,20492646372874),(271,31455794826),(292,64072388),(313,4511953608862430379),(315,2291763221472728393874),(316,67224265),(324,20287294825000),(328,4330713533588480589),(331,7473132548426298),(332,21043475934259),(333,23794096777),(334,21043475932690),(336,4186670920545378345),(339,9024342274187465),(340,4151347050742367386),(342,16655125669522),(363,10911423485731878),(364,4277589541349825160),(365,30659676804),(366,10873945231902),(371,8107689538571927),(372,2051487104609277521030),(373,6556063871077508),(374,13081444705446),(375,50689719),(385,49903267),(408,8671255282675350),(409,114353),(413,2309849960702910756523),(417,25550480554),(418,6768205724679711),(431,16518481994281),(432,7931148401453197),(435,8177644760797319),(441,30118610528),(443,3027304756852862243336),(458,25549692993),(460,5768587832183516713),(462,1750639673706313776),(464,8953903055990840),(470,7507624616862340),(473,15899345904790),(475,9858297498448404),(477,4349823607406954632),(483,47274312265),(484,11406618723912196),(485,22280832846357),(486,1804400570150429700),(490,55939717),(492,2217886949581218223244),(493,41759374),(496,15696548434117),(497,14595962014340),(498,1948551218563944980),(499,15696547383940),(500,31865277069),(501,27025810055),(504,105155),(505,3417152224506388),(514,8328092872223),(515,16317309628629),(520,2183831380850931753),(521,59082385),(522,11263474171670569),(523,11547631627283976),(524,17625668504248),(526,2291836020415978103446),(528,34408063041),(530,11970669802986004),(533,16040811896969),(536,15970888681608),(539,15145707056272),(542,25924320150078),(543,16592989691593),(547,50677401),(549,62773993),(551,62947889),(556,1025760720694498038276),(557,24467488279),(558,11688643994617868),(560,7929694120066585),(561,8386962400025739),(562,2310120247737570400922),(578,16245767637132),(581,14937676148390),(584,8988608013636778),(585,4476744296070200),(586,3699591431343625),(587,11302923857330719),(588,17549017048223),(589,19493323295),(590,16383207118022),(591,14321487285390),(592,16383207117966),(593,16383207115918),(594,16383071587470),(606,3912966606691853),(608,31998188233),(610,2226677025043123094682),(611,74373),(612,17624188952265),(636,2254039801739206746124),(641,34426707131),(642,34288812727),(645,14663737762980),(648,127701),(649,16796599290004),(651,5588936221332884502),(653,31721605260),(654,8390129546748496),(658,46224525),(659,16796599274132),(660,17623907652668),(662,8811240487490714),(684,34396463659),(697,16383207119502),(698,8598477857663524),(701,14868009003144),(702,30230747679),(704,3027305320353377849926),(705,8601302889474189),(707,4601426637876966541),(708,114368),(713,61980324),(744,47270115416),(746,47270113360),(749,17622441763021),(750,30256771280),(751,34418833624),(752,34418833616),(753,34418831568),(754,8989158842413240),(757,2374846651325789080742),(792,22349548643861),(795,48318100),(798,16587347816593),(800,8213862748890262),(804,8142874722520726),(805,3699312250589700),(808,8953350880052878),(816,1108825956161720947204),(817,213845),(821,4367979984651125922),(825,16524276779208),(827,33349030600),(828,2291726912159299719776),(831,9024341591274132),(837,1201699009486669683989658),(838,8847113526539938),(843,8811377389573274),(851,63036108),(853,59091664),(860,25168269336142),(862,22279223282185),(865,4602449116050059426),(866,16592452820682),(868,17555867409038),(871,8988677133927586),(879,2199422119911302156368),(887,2039504747244854832),(919,17212950832818),(921,25147043463),(923,16797136160921),(925,3840672102620681),(926,2309849960702229946509),(931,30254930577),(952,109196),(953,20218437193225),(956,1885176131572788641304),(965,17625670340792),(966,1211226879289382419394722),(969,208757),(970,5911824375046506504),(971,57775756),(972,1922161172281818157702),(981,7895344335090272),(982,4582706887329611295),(983,26267917802558),(984,26267917540414),(988,63036135),(989,4476101144938629268),(990,6837541000781444),(991,17626477227246),(992,17626477227198),(993,17626477223102),(994,17626476174526),(995,17557085609150),(997,13080635931707),(998,59091651),(1012,29576997004),(1014,7154040715702963204),(1015,203559),(1017,204595),(1018,7298155903778819076),(1019,207637),(1020,13238067549745208),(1021,7085755747341444),(1022,34422757484),(1023,193345),(1024,15240887951174664),(1025,2032968233056112547972),(1027,203529),(1029,207625),(1031,201485),(1032,17140310936708),(1034,207631),(1035,16039071025805),(1036,3418733987786271),(1037,204565),(1038,20217230544935),(1039,19323208351257),(1040,32405533329),(1041,34426711227),(1042,3980308342652442),(1043,219929),(1044,1108807944036473145860),(1045,17626476165822),(1046,6836922119430797),(1047,3717731401039385152),(1048,28877363903544),(1051,27020186634756),(1054,1034912775658805414404),(1055,28642218644),(1057,199463),(1061,32400837777),(1062,166699),(1065,9861875215134233),(1066,188203),(1067,25550480532),(1068,16593392080073),(1069,4511953607518947994),(1070,46224524),(1071,203571),(1072,21035958691349),(1075,211767),(1076,215863),(1077,13237654560997929),(1078,8323796319769),(1080,204601),(1081,4476745495630367),(1084,16315023724741),(1086,222017),(1087,17624591612105),(1088,34423014075),(1089,201541),(1091,14595962014357),(1092,207685),(1093,17625667178137),(1094,32405553809),(1095,2180901626505864466473),(1096,4476743355235387),(1098,215881),(1099,1108825958437523312134),(1102,15489718126728),(1103,213837),(1104,1611500467848723836206092),(1105,4295601049061874729),(1110,207697),(1111,17614225297929),(1112,8949636802314815),(1113,11266773109199385),(1114,7444104811786046486),(1115,3885168639929294011929),(1116,34288006839),(1118,215929),(1120,2003299470813699588),(1121,8174203782320678),(1122,199535),(1123,185127),(1127,2039434103625912880),(1128,8989158429770905),(1129,39487557129),(1132,201581),(1133,8174891275718697),(1134,6767926818665001),(1135,32808988850),(1138,203625),(1139,9856648233628182),(1140,16383072345223),(1142,17615853013034),(1143,1211282273565070998979737),(1146,19662508932622),(1150,4169151857939541654),(1151,59078297),(1152,11300861594058266),(1153,15967660886057),(1154,48318105),(1155,32274502821),(1156,2996169743513440806),(1157,4602340263054888086),(1158,31858448013),(1159,11300861057187350),(1161,17614509248553),(1163,1466518283259347250729497),(1164,7516303142908367898),(1167,6838365632402564),(1168,12531010440324),(1169,188269),(1170,4476739048717849),(1171,4439367835568378503),(1172,14663329332881),(1179,17626474049183),(1180,8671741968487078),(1184,32400839310),(1192,47300288609),(1208,2292129433137478712),(1214,25549422222),(1215,24459379257),(1224,31720032396),(1225,14041762306692),(1246,32405560001),(1248,7895334386683935),(1263,1996074709655453241476),(1279,2143575159334315774473),(1288,62212740),(1297,16243344099390),(1299,2962884457302622745110),(1310,8949621073924127),(1313,188199),(1316,9023439091300913),(1318,7472851217065993),(1326,34274628767),(1343,17075377134292),(1347,1903479815300374883343),(1352,3826243658392348813),(1354,16314620021413),(1356,10765),(1359,25549696675),(1362,22005416229947),(1365,17626476960958),(1377,7895474917122637),(1382,14041762306697),(1385,31729223820),(1405,93843),(1416,8953905211867196),(1418,15420046226005),(1422,30256765585),(1423,47276933720),(1430,17614509204009),(1431,34418825881),(1433,8776879538801800),(1438,34410429585),(1439,8741901857540244),(1441,1750498386058690073),(1443,8531211577296034),(1444,27418237575),(1450,28636689046),(1452,17074701566105),(1454,2346201817042747686455),(1456,65631907),(1462,16315023723140),(1464,30784706186),(1465,812829860432145820680),(1468,4602132321279250576),(1471,8313700577473049),(1472,15350261906984),(1476,34291162807),(1478,4042487291338588200),(1484,8740414977567),(1496,65397473),(1498,33350342356),(1506,46481049),(1507,8316176096614425),(1508,34284602040),(1515,114340),(1521,10464725373572),(1524,34275423914),(1528,62232689),(1530,9019316715675661),(1535,4582918421183233567),(1536,16312470165133),(1537,8351983786350221),(1538,1116585389422719347036292),(1539,8465531026969),(1541,67224217),(1545,13237654151786025),(1548,33483506329),(1554,33200091784),(1559,46481046),(1567,30254925972),(1568,41759377),(1570,34418826897),(1573,7262026296771153),(1574,7895344994361935),(1578,8458432946422353),(1580,31858448010),(1583,4476030498768777392),(1593,25953923217),(1609,48050824),(1613,1182643179314186465122948),(1617,8494780439924777),(1618,17205014651546),(1619,28507738309),(1620,64309901),(1621,58548388),(1622,1117201137648353422356),(1623,29976774796),(1624,21043878585877),(1626,34418286756),(1628,8668436978551967),(1631,9023511720973965),(1632,4295532332009987206),(1637,33476156052),(1642,25915982639152),(1648,3806589404092940),(1649,29583837337),(1650,6592073953781907),(1651,31720020005),(1652,7754883076794508),(1655,3418733988048944),(1656,6836920775150724),(1658,59853453),(1659,11496591528580),(1661,8809174864835733),(1666,6891571704803900954),(1667,896254645896069791254),(1669,55465244191),(1671,14316511238224),(1672,8176613294420616),(1673,14661984791688),(1675,8742245595452099),(1678,61164173),(1679,7046784136531977),(1682,566865534806481813436712090),(1684,29576481434),(1686,12185801661065),(1696,78476),(1697,53839505),(1716,7046231695331848),(1731,16797136145029),(1735,4476743347355161),(1739,15721588245),(1751,6486037373407781),(1763,8668436978551961),(1774,17072682008729),(1776,4618591512634364424),(1777,1140123200426818990326938),(1794,61953164),(1806,34290916545),(1825,16243342514238),(1837,61956266),(1881,8315216172996622),(1894,10386271933336068),(1901,13491067975685),(1904,4402421487757457456),(1907,17618531535365),(1912,4620282286637860885),(1926,49888910),(1928,2290119863566098463),(1941,32405553817),(1949,32805062809),(2022,16241463478332),(2031,6697148184820784),(2083,55918233),(2084,4185825808144715817),(2089,3752846776486359593),(2098,55937177),(2135,66928273),(2163,8671741968469127),(2199,8390129546748476),(2209,298910405483810527054027113626),(2231,8811378329066123),(2234,49888918),(2235,92324437),(2236,33469329055),(2237,2032983180077932249625),(2238,25854794034713),(2239,34274623126),(2240,65367705),(2241,25543124622),(2242,6597218146120390159),(2243,33468265096),(2244,34288812689),(2245,1140123200426475392943258),(2246,34418825929),(2247,17626474052795),(2248,16383207117454),(2249,2183901753897931289),(2250,27836912305),(2251,6556962062936210),(2252,23666969229),(2253,34291180215),(2254,27026076295),(2255,13353362459780),(2256,2125489689979423114394),(2257,41757838),(2258,30253357703),(2259,33483506396),(2261,41755271),(2262,1163494918183321801921668),(2263,8354461990884038),(2264,8741764418586772),(2267,24221523697761),(2268,12527377613369),(2269,211743),(2270,25953919129),(2271,53310635),(2272,101029),(2273,185157),(2274,32805065364),(2275,3970004592727493764),(2276,16524543891627),(2277,32274499755),(2278,199467),(2279,2309849960703314965645),(2280,28506688165),(2281,32677944036),(2282,27432946341),(2283,33604335282),(2284,8354875116201114),(2285,16106311734922),(2286,15696548432516),(2287,14587887127061),(2288,8847524773337740),(2290,4277449768890374298),(2291,17205419664531),(2292,32275028708),(2293,4511953607518925965),(2294,2003119425784651268),(2295,17074301002407),(2296,32677152972),(2297,16524545479372),(2298,17074704732876),(2299,529875341137587553456132),(2300,8989087428081335),(2301,17553723327163),(2302,49102489),(2303,6697691338010143),(2304,8985096327357593),(2305,26328300023856),(2306,2291115287920153),(2307,17623909746744),(2308,193377),(2310,29039080084),(2311,11760322838567497),(2312,6893260554543341129),(2314,33469329049),(2316,2183722528258407961),(2317,65389249),(2318,109101653),(2320,15973171958408),(2321,67224280),(2322,2292129427896170009),(2323,34290918075),(2324,8811239547181722),(2325,3501384561233044614),(2326,8812479994763963),(2327,55915673),(2328,17144083741872),(2329,57750681),(2330,4476739050561561),(2331,34426708667),(2332,26267917779511),(2333,32274489997),(2334,211839),(2335,59853461),(2336,34289608379),(2338,59061396),(2339,25953136785),(2341,8740416812575),(2343,3418733584072218),(2344,90282),(2345,109210),(2346,17205419667098),(2347,25550483114),(2348,8777776389260450),(2349,15695473642133),(2350,220001),(2351,66940575),(2352,4511425704497851021),(2353,2236405857767107429538),(2354,32274502889),(2355,25002279485),(2356,17623906076732),(2357,2165675699789123087),(2358,17556546614943),(2359,8989294401258658),(2361,2996169743511343652),(2362,53818508),(2363,13081847623334),(2364,28368792755),(2365,53835409),(2366,8777913827689634),(2367,215833),(2370,16524007542949),(2371,34276210354),(2372,32274487459),(2373,33483506381),(2374,56716953),(2376,93855),(2377,8601235772994156),(2378,16524007018663),(2379,34284602032),(2380,59076255),(2381,34423030417),(2382,50672264),(2383,16589365548230),(2384,4439367835569164935),(2385,26289259703839),(2386,8989020060222626),(2387,4476745896717849),(2389,14038137640073),(2390,34273566778),(2391,31183130637),(2392,605607949624364869939197602),(2393,28507736741),(2394,4619862286484664329),(2395,4476739051877944),(2396,57767572),(2397,8670293209736358),(2398,59076249),(2399,34426681015),(2400,29712021170),(2401,11407790846519817),(2402,8459658733853248),(2405,15145839962245),(2406,29568342149),(2407,66942647),(2408,16792158029972),(2409,9021514938612273),(2410,25146769038),(2411,8422146373936299),(2413,34274635417),(2414,61953188),(2415,16593392079502),(2416,8777498014091400),(2417,34409579057),(2418,1700275777848295575077),(2419,6777679272675930153),(2420,4617465615406617124),(2421,30254928529),(2422,33484286660),(2423,34288812731),(2424,9857679023157780),(2425,30255718093),(2426,32797451427),(2427,11266773109730857),(2429,29581191308),(2430,13248581618389529),(2433,4602202074095644322),(2434,17625670340761),(2435,17625667169945),(2436,31998188167),(2437,51304494647),(2438,4620463520477192393),(2439,2183901753897938985),(2440,4476807367376410),(2442,32002907853),(2443,15146924716692),(2444,13268983380734000),(2445,8950050333473947),(2447,55930521),(2448,8740407098905),(2449,15490524221572),(2450,59087561),(2451,2996167613205465097),(2452,6486027832160297),(2453,8316995353481737),(2454,8319481066590729),(2455,10464724849286),(2456,2292093903012917303),(2457,49102481),(2458,3418732770896904),(2459,8318658069502604),(2461,2292090394560708118),(2462,3417358926102041),(2463,29493690908185),(2464,24603604110),(2465,53818513),(2466,8777846453801656),(2467,13558175830662),(2468,17556950054583),(2469,44648461),(2470,9059665564516539),(2471,49888921),(2474,2039433621913493545),(2475,23932512403),(2477,59093200),(2478,65389264),(2479,16383207119558),(2480,17616926754872),(2481,8601301947593876),(2482,4476743355236923),(2483,56966798),(2484,47270109209),(2485,6836922120737924),(2486,7366887130079885),(2487,2165675699789123078),(2488,15147331820165),(2489,17075377129621),(2490,34290130107),(2491,9058976347293836),(2493,51430864984),(2494,16589365548174),(2495,17143555274960),(2496,4511883240118262426),(2497,32946379498),(2498,17614213505579),(2500,27971127435),(2501,1178012902931971170184836),(2502,34157218490),(2504,17075374246100),(2505,7047339814490758),(2506,13081841052814),(2507,2292093078379196447),(2508,65347668),(2509,16592989691590),(2510,55465242143),(2511,2309849960703166847620),(2513,34425127632),(2514,15696547383949),(2515,16245767606917),(2516,17625667178168),(2517,4261783857282585),(2518,8601641915870372),(2519,17626476148383),(2520,7047339143139972),(2523,7050432593597062),(2524,8847524772546700),(2525,32941109914),(2526,66942642),(2527,59089097),(2528,63292105),(2529,59061388),(2530,29576999564),(2531,14038138165892),(2532,15695473642125),(2534,12710232039674982),(2535,65352328),(2536,34290114235),(2537,38401764895),(2538,34274615350),(2540,17618523433493),(2541,8177090298945577),(2542,8742039296493716),(2543,16383072373902),(2544,17551302691982),(2546,7226149638835332),(2547,32400841358),(2549,26881104521),(2550,6836922119429764),(2551,1792762621682012202116),(2552,23376050819604),(2553,16864778488452),(2554,8318658068952716),(2555,3699788614817092742),(2556,33200091796),(2557,14595962014349),(2558,1154438325033162529392781),(2559,33191962760),(2560,3811453721503374023194),(2561,6908792741859896),(2562,28642218649),(2563,66974433),(2564,16383207118025),(2565,17074703671945),(2566,17556546616507),(2567,3898159617423777924),(2568,2021313873752902159),(2570,572496579138410235064342),(2571,16520106268740),(2573,166693),(2574,17211460253338),(2577,4476743348141593),(2578,12428826978315801),(2579,2365785584796439774370),(2581,47270111824),(2582,17625667193528),(2583,17624583206584),(2584,17074301029576),(2585,14041763618957),(2586,34426708663),(2587,30253334161),(2588,59078292),(2589,4474695597593),(2591,2032642351959262435972),(2592,4475093415652895),(2594,33349031657),(2595,14041767813261),(2596,32274470565),(2597,3500820990655270020),(2598,32265832045),(2599,47276409424),(2601,29712021175),(2602,34275423922),(2603,1750497354997329439),(2606,24204447889485),(2607,8743639346719),(2608,16591650660033),(2611,33737496202),(2613,17479212528247),(2615,17615852960293),(2617,32250036785),(2618,15696548432533),(2621,23666968716),(2623,31719973413),(2624,9293627406424585),(2625,34426684080),(2627,34423030473),(2628,34418825873),(2629,49888913),(2631,185097),(2632,12706511497464836),(2633,529875341137308364835844),(2634,57753236),(2635,49888915),(2637,6836920374336134),(2638,7332188635868808),(2640,25550470798),(2641,8847524773337796),(2642,60141781),(2643,32405565645),(2645,8989228096651447),(2646,47270115353),(2647,12114126246023),(2649,16314218419850),(2650,8388202041261710),(2651,2198916836179791387780),(2652,5174431337616544794),(2653,29712021162),(2655,16588954739342),(2656,57767564),(2659,55932569),(2660,8777707397673111),(2661,16386830994574),(2663,50675350),(2665,4620674419198098594),(2667,67224277),(2668,17624583208081),(2669,48053913),(2670,34402489380),(2671,20438914697),(2672,7330466070831164),(2673,11704359483916),(2674,17615046121532),(2675,17622441762509),(2676,17623369205864),(2677,3718153615383500815),(2678,34402801725),(2679,27423219853),(2680,34404334093),(2681,50675345),(2682,34404386956),(2683,67130917),(2684,13764335571590),(2685,15966583986280),(2686,34405959820),(2687,4401716974616345136),(2688,189281),(2690,4258306848361576504),(2692,47270109257),(2694,9024343484254936),(2696,9020686553354812),(2699,31871047845),(2702,59091652),(2703,56732355),(2704,7258857692535430),(2705,20218434833926),(2706,9019316173556233),(2707,18973426985476),(2709,3500680253165605508),(2710,20218434833935),(2711,6489131755068493864),(2712,6489096157701104168),(2713,25140472974),(2715,8741420821203092),(2716,34288793271),(2717,14664679900313),(2718,20218434833929),(2719,6768202503454263),(2720,26267917517371),(2721,31320526470),(2722,59085457),(2723,8459670569719881),(2724,26746785123855),(2725,9293627406422532),(2726,31863166629),(2727,30917873289),(2728,984109663875323186975876),(2729,17073763356869),(2730,53835417),(2731,17694253765287),(2732,32125832838),(2733,3717731402918428687),(2735,17692773679281),(2737,9059181160132785),(2739,12955629014522416),(2740,16241434845221),(2741,59853449),(2742,61164169),(2743,19662107328025),(2744,61688461),(2745,25009408653),(2747,62212749),(2749,25545963059),(2750,27836125841),(2751,21998972991032),(2752,109243),(2753,1182781566489445767403149),(2754,57767577),(2755,34418827417),(2757,17556547420862),(2759,8989090389262523),(2760,28641955993),(2761,65352342),(2762,16040145816196),(2763,1996074744839839223940),(2764,7083486392946823),(2765,9023993152580156),(2766,16929735394966),(2767,16591650659985),(2768,65355417),(2769,65874060),(2770,6977933679333511),(2772,28368253588),(2773,59089049),(2774,33347719880),(2775,66928281),(2776,8668024525903510),(2779,17557085577895),(2780,8493819694731312),(2782,8315629300930608),(2783,34291178679),(2785,13237654827074073),(2786,16517667527226),(2787,25147043494),(2788,16449101713055),(2791,17143555274959),(2793,4474699529753),(2794,2291984841444441622),(2796,22005416229944),(2798,37740656665),(2799,47270107673),(2802,64072345),(2804,4330502427355947597),(2805,8774197058561174),(2806,2217904611242115932302),(2807,5851883828957705),(2808,9023997977327673),(2809,13766347526788),(2811,16655125669509),(2812,9019865961625641),(2814,109215),(2815,3681635201917462672),(2823,25952349872)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32299,get4 s32299 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32299 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f4d3fa56f4f5b51f947a3d686ba03b93d151fd3fa58786c657e5477005973951bc30ea5c546364a8d3263d545f307a6dd515dbf27078a0270b544f2f783a9510cbe28e94f4f3478f4d50ec00a7d554370029ef950cc8868dfa3b64ce542f11b9dfd50adcbe7f7845683c538b7be938a77f541f72f9fde122a1e9504c3ee7e3540f2f8a3e1198ced2198540b5938d3258d54076218d3261854038029cee115a121203ca36a3d880e8e453ff1b2a6214fed4d603b952d47dc7527c150d7140a181424e15a11b9fdd1cdc27e185944e1cd4d7f0ca8d7d35acc760ef948635a500700790053ffde2e0f89df90b4c96232982d10e1c38642447336098ffe1cc4eeb1438ee9401c88a4014eeb18499aa4354e9f4ca8901378ce9e17f99aa3ba42d33578de247d82d291ea4214fbc27e51353e731d8d6d24ec93aa5b53073d2a4594a5cebe4c15217073929541cc71e41c48b301888b1397cece48546e3370a309173ca72173462f1b8862d265cf46397404300b8041028caca028487f265887d4f8c8026b451df3e491dd4f7ca7e64d53db30aa8213dec39a3de486b3fd88694f5cd1a5a3a5614f4d6061aa95cd290c91e29053c7151a6ad4f0d3fe6b553bb1df87824c5435f1aa835d0bfcd1a0bf8c154b4e34a0cc92d12a9caa62e8425f03b860e6b240a309780a14ede4824eccd9e9ba52f31ad92f1459d0fa4594ebb3aea4fa346a7014ebc93e03a4ddf34c8ddd4eae3b2351539703a83514e4cdc27a74b7b2dea8014e3c6ba7884f1b93e8f194e2c48a70553871ab95494ddc9869af536f30fa5294d9cd3263f535f2d8898699b46fb3b38f421be90094d6e5c67a953533b3871265c41871c581860738a8a0de534f7699eee2809f014d2def24d29ace2059eed4d2deee76987967c0534393687062a2a729414cc6a4144d9f36a80ea36746ef25886ed49bc27aaea51373f3926d05cc1720cc5003400913518bc62e900533f34c991d277ebda277533b2cf8b421a3532f1b6abd54cacd3a931531f3128c5e3c7531725280e94c4ceb63e3530b8bf8a8a9d753070a58636ad850f31bc862a57d90f2affa45692b52f391c85fa901513344c977d4bacd325d352e74b992ea800848e71452eb121848a73952e7742a036120a2653a3c98e9758e8e99152df05586754b6e3aa0d846ef2ad80ee1bb52d32d8a4514b3e64e6be52cb0f9a0854b1c96aa8452c36eda012105a26d4a5c6fe4a552bb22a85314a5cd9aa5a42bf2ab82bd3fccff20f683e24a552af2c886954a7d29e4ab846a11b9cf14abe9fe85f529f8039fd211d9c5d4a6c0ae31ca9254a5db621149b352accab286097ea72e4cc30188cc1056cb1a2c881594a3c81a3254ab32aca12611d9c994a1d2864a3845211a9e4d4a3ddf61119df14a1ddfe79684427a151db47692869c2a1814a1e8de1119fd524ec77e1e0893a03a527f7e6927e4a1844611e9fa94a1dfca1189f9149fdf9aa3f8486ade527749d927e727847a733527f123847685852778569cbe11fa1e949ac5468f349a71df878203a89a694f4ccf3638cce3905267051a3b5498c07630ea3d9496d25a7f7a0f2110a159496d25a834846a7e5525b11484467ed4ff33fca05a110a06d3fcc46a114a055004cd02004487b21e8ff1490cd9a03a968d48cd65a7a9522b0f580ca61252230029ed922ec96e1e288b947cc00a79b51d7a338b49178ca7229b85e11f2c8761f251af7d19f2a2049f3545fcbda9c851771689eb1455c31e1a44da73698eca9ba4403455840278b51574559ed60f79e0d455c3e60fe9df9454cdb67c44e4f3ce8e4e3e351335de8ca65cf512f299a4453f5c5868cb834600c92413e5cf96abd8fd61959e51442cb662f050f314f83ca17650e33a7ab85397c54a39750bf2ee8bc22b48fbd1a6cf421a6509f7b09f1a16a9e4541cc60a8dc860e17d95ed419c2a61c2a7dd24cc70624c460b18295da8dc95e1182d0665ba860a5ca506717ea3725bd500b3e38e023e041630589009407c45611799e5325c3fe0158c95406cac61f34ce33128ce13f8cada2174fd7abd9ead3e8c3960e684e93dbcc7230a912d36bcdae6c84f6703ba6693a8ccaa89b4e6b008812537acc1e33ea79a32e4daf36ba0a91ecc7b23534daf1059f7535fc6fe9f74d779928fb9359cd123544d635bb975e1b2966d350c59a1924d2f69c9a7a3b79a55349cd128f94d0718790e24224c3727b8a6a29596da43c808621a4c2f42790be6584bfb48ca4392e9c0865b64b9f30a83e631c8cbd2e6c3e28f6492b20689292c2c5720d34aff2bf99fa11899d52bfc4861149a29296ca562964a470f88a41058d01e05848b322888b1290cc76a968a3f5218d6d28cea5a423902a0634a2b22994dd287ca1e28a8a3211e844e7204a33724844673a4a2b287847e11284768474a1f2878a2a71e84627284a2b12384668354a1f72ca0e6117a175286c9ee34b4a0f2dc900519ed17a93fa5f914cdcc673388a273043c342083c214c467719e8675) (ReplayFast.packedGroup 6 0x743c39e97a44ef5aa82ea74380328cbaad62f884ed743c2f22b7812600880828cb5cd736da1a971ac39e2fa83923038e9216259e31209c6962add0e7358ede7475433af8a1f50c1e3820c151f747d9e85062c18a77994b9222c88a50c568f02399e12c0ca9a2c04deb31a8de946ec60e46e551754598a92bdeada2bd52db2d792d920fc42220f55bf307968d29fc1d656f45cf29f85cd57ec8fa57e478307a81d61e0816e05999b93aeca6e3ae4fd795c8fd54a6c3fe4a64deb36d8de97d9c1ce03aa7d97b1cf4aa0e5ec3a3d98b228d5eb31d49e95798c7561d8863e3ee5e5f7b29eea1699e313cac78a3ca5e5b0029f15794c96a54b492f1ae892d772e6f698541978df8f4e2d24113272851e0448195682c2826114c8f3238e41138c4b21388e394edcb729654113272811124bd0ea24ba37691e8af22bb9a094ecc61a9734f33772a19a280a1c126fceb64ec8e7e4ed43532809e8d0d0c51e2dc817626fa97e08281a23cc83420998351788c00a7d740bf05180bd77cc78a6335db383383e26f65dab00594c55eed4c62be95ad1b1c6c652255031809501400c60e3cac0ee2ad90023ca524b76ca7b27d9516314292491a2d1621a25653268a29d179eb3aa9585e5572d5ca59443530918351584d6123ea961546ec2b246e86025ec56bb0ae9ac5550dac67a5841677d4ca307b8ca108cc232550468b1a296ba5ee468b1a29da9779c4d2a505daba9f9689767c00a5e35d9b9969add1cdc6169028735760d6de00598f9572d63600595c90d7c27a0d75d5f6b19e8e2069e9574ed1ba1825cf32d9a2ea2998bb96a9cb669b38bb965fd97e2515a9f6a99a9e0f99a996e8c00a6b7597f2508a5e2c68bb9528d56203b94a1004c0aa0045907536a5be538589765f91d9616dbb262558532f69851283e59a2834523148959d255c95661658532fb8d51115dd5e1159d45613dcf26a44957614896a255984d63cc17635358c32978a82a8658ab62a98c263c895264158978959ba2206a241545d8965455d0b021885973cdb421159af9736c12e9978ada0338859728c44a73859d32dc99d16fec54a1a343230a683214ebc31298d47831df87824eb53bb12793ba0e6849aa694f6f02d8f6d659d9e668d846e65958676fe9cde2809cf1614d8522549865554e54a554501f661901e6595c938009ce6115a11967be696705589b05a824e9f2582767b982681b4f0f3c3a17285684266d8524f6269fba6d8841685c4af731283b200680962bdaa85144c5123b94c83031924d215c8560b68c8125ec97a75c59ef60999ee7ee5c7b2c7a3c1717cb1e9dc5c3f2c8a7e965cc91227751d327891d2279531712b84a65554ce33228ce1367e582a6040bf128849a02f9971302cc0a1e08d9e4c55c2f079807aaf95c1f829a1e16fde0f287a845a7f752136fd92128215bf76fd83e2af79fdd6fddafa0f79b816fcc81a1e45bd3802845a8485bb36eca2462079b9d6ecc8122059ba569eda7a8995b876be9baa1169b4168ada2a8965b7f6dfa0026be84267f75b7f6df840e1049ba56dfe1e61059b816cde10e7fd845a88e5b272c6a5f569bc5760cf4daf69b8dad6b4dd826fa848a7515ab71229cd969ee002116a11969bda6e0f983fe6be5a77751845a7575a6f8009ba60f8a0a9695e25a7ff848a7385a330f88a4168ae1161169ffd67ec81a4f6533f4cf98ed4b6cabe4b659ef0f89b61678da3a0ec863ea1659d75ff96ad66ee6d68d159af77f9d2a7bd93da78c437f9b5837d66ac6823968559667c08267b45e748f85e54ddd376297a9cd662e31e65ce8ce3e159430868559554cc9aa135497538949603b955164dd81613c812d638ccfa29058a76ec9ab66cb9b7d521c3ca5214f0f3c39ba6106a1e53c3c4221079b813becc8a3c38ef9627c47289945d3032807a07a85d1626d89a6be8422800589b10284066e9582793984060f69b215faddfe2e7c4727be479330e80761e4a3862e753171df931520fc81a20f576f19d91d528fcc7628faa795d7c39a346a8cd5d0c07a07982d95cac48a73d56f730e80760f880ae2059d9aa915107344a4c932fc0aa063416301da3d9000cc7232f91c2471908644183be000879104dc8124f640570158136058a9015bbce0e93255770fb83bd213c5b68f2483f0188c26aa5a91ea9845d30b6812620f884e17445231489575521d5f601353e73b994864f956eb125a0b15a3cdb6a97565b4f6a0b1589cc56ab5406b04d8069587cc4a0ec80960cf4c7f31fa509553d54e25cabd13cbcb1a3cb56070b7833d01ac8122298c2601a554f55d897655355fb314a7913becefa03655db1e294d9570e2526eda0b20e2a26d40bcc4640ba4b60d34ef33bc95c1573e9be95555bf01e97c5562ea2289b551b26399e1545d89a629896e638550b25b9571539c3e282c548f09e861699d547f54780ee5344ef33bc962d1cdc6b21cd547b192a1f54e0d3825db435f0c3835d4fec6aa54953d34fe948d3d6cf5a4f494b61ab94c9)) (q (ReplayFast.packedGroup 6 0x1bb9781452cd3222e914a907878a25b8d323a3aa8a58e994e90d911a353965264448bb44f8cc622e53cf90d8e8e648a9e63a38b9600596d14e6ea8a58e98a2a79aa8a5b18b96005aa8a90d98d54e2e436446993a2e5911a58ea9e67605357077a3454c6d30244c52ef3538cee4c390964bba38215d85065679ddd4c3d30264e8cb2633530332a9fa94bbddc615d9095223c63a09482ea22381e66a0488f00a9a82848a37a223828a4c092ee8cc5303165a7ba5da926649f52ef67a8bde49998e5035cbea03552cb1239fee7e183f66c252c712192c66e483de6ca52c710383e282552b34ac84866a5840e73352b36a29c360fd9c414aad2aa80d845284f52ab12184627e952934a484124b252937dd83fa7f7521f879a0e68004bf72fd9a5547ae2b282f83fa8854bf72fd84861239c4d45adbd645a84121059b9545ae5d27fc5097425a002627a171425d09611a848686c509780d847a7f1462f18b8fb940fc4861239c41409c51e49f4feb8c78eb63f34f9b2b88f1d3d5ca6e29ea3d53abcdda7834ea78549dbe280a131337ce1a7fc4c137eb84827254c0b300a012718848e8124c03300972a89e4c0312184827464bf780b84827404be7025808a2e2dc024e24ac37bc848e7084a535fb8d325f349e7ae29829269d6de34c96c9148c52256189a62599571269d58655b48278389c8e11da1191f8c00a7cd469b0e6839e0c786991dfd3020a093991decece0e5839e1c482a617b46e73d096c119ec2ae07681ee6a946332d9a6b607ba9810c2c39a0e4a8f509dcb66a4a405b92791920c2a37601691e906bcb1ea51412300a839aa2540eb1209fa5012c2861ac8a9648740479d691beafb83b100ecaae09e86b217e903e0b3402b26982764f3802a00e87e209d877e18c80ea1dea0caa8f8b6e3e68a6606b804a06692b24c3a2f64c6403b18c804655680e900ac6321dea0ca18c8f9a1f8827618c80463f3aa3e18c80461de802a2fd8be600e8ac2048950a33789e68aea2a22949bc909dc67a18c8f9a09d86e6012467b18caa3e2b093f619e92c61f8941919ec632a8f8ac24fd877a83292ee1df919a19e93551dfc04651c46332098632516464711e9e8d18cc0ea1df863242592a918cc63250f80463ee92aa51a8c022f98d4603a877a6a1a89a506a2ae25c878a8b0899a4fd463355392a9175c62215642af0c4a78509dc31209d404b0118f5651240474aa9a862698c022f98d4a01192aa6a188262698c12302a89a3f19f5d011d2aa145803a012804600a82ae17592aa2699a863008be635283b249f42af4aaa9e603a8b8a92386d219186321d88f0a3bd82ad209c8264aa49a726992a92edcb66ae74a5320692911f7c4d2287475b871a18216fc4867f545af82e8a5283a8462871453b156858d08bc8f22ed422b09a8759010c42a0948b72010a7ee9e2418f1bca4ad016c0aa08a805a27a827e08b8fea409908e02a90ce063853a45a85be1f7957514ed0c64238ea63ab853a55d85ad849c9ca97055239599521848c26e2db8aca832863a6a0888e9b8877a0bca87e9294ba31838a962d48ba246a90fa46490ce1ad827e28b873e0fba6691f5c53e57d831e1bc87d6181a4ae1a3933a10daafa03aa9360138266ad14f671838f65847c3129a160efa4b9f667864ca32d983120d2a86e06a816603a9aa666e89ce3284327263a3560a995f60c960e70f7a0a91b7c2a61b78379834e4ae14f862a96b60c77dfa495487d21e97b470792b84c693b46c3355826ea8e833e23986c1062c706062563b2d99639417c4fe4178dbd82eca52111847a85260a720d88462a35fb3934a0a681284627ec60a711484868525d4f83183e26f35cd7735a1a286c8dba86d5cd77358dce370a1bd735dcd68694dbf36f8dca375a2c9417cdc6376a2bd255d05e2555d431189d416fbdbee6f7848e7535bef12184826fb5c0370084861209c29700dc021239e11822c88624357eb1d497ea81de07611aaad181dddf611e9e11816c48e87160577039c1611a9c015fad7ea47d603b8b0848e89843638e083617f4ccee04b840577cc4a268be696a7199ed39bcb6a39b539706c9395567ddf263e555b2669a2d553cc12302550b553955a542959d4eccaba4ec5fab32b98d56f0c016640553354f94868d648bb22e95329f84fdb04b9bc108bc22e08a8fd951bc9829d84b832e0946eab75f9b16582161625f8b7e293517e4e7d613d5f8bae491716f5e03e888840e6f542fb2978a860be5f7f2d58b5263b5b333eda9ad550def23769ef5101d5421019aba1089e0d504db327dfaa4a5045b337df9b160f69b317dfdb7aa929fd559cd6d663d801664b53834e096715d1e58a5d1476faee876d6afc3f26af4407550840a1019ad97accb529874e8b7ac9f51293c2622b28e8a1658a4e16342c32ab827a0b0a959302c0ea06c8c09293c56a2935de739a82f5747c47e85b532f0a5932d39ac03239a4c0b2f98c09096c25a0ba808201f859554bccd2319505f417952d) (ReplayFast.packedGroup 6 0x11bc09e12784c2267846e1e1942e7dd9f6e11e9f86382910950bd42e81b848681f8e0a820542f11a847282b8e0a82c478781e9f8211aa0a911bcb662678d9a127912602781ce13081b2072814e2e5839a3278e3a62c831e26091b6910878650b846e204947659a4983344899ead5959e9db8c522608d51567c31e2d9839a452959a9e1478732791b6910942e11b8786204914a5cd542f32791b668f9ae511bc46e81ca06e57e99e111bc46a11ba0a257e9c714b4e24211aa02149ad26a815847650b526b8159e861209df5449cfaa9458e3e3908ceb34489f330f8d51262c6423c641230918266048487f1fdaaa5027c99e1278d9a053809e62c8e3e3ea8e3a4b484c213280b22fb887e33a409f2678d9a12792d206c81ca053843a2629126354843a2678d9a12792d2132839a0278b1a9608d8a1528621027cd9a127899e07281b2262843a4b484ca0e6959e2cf933a15b809e49a8121027c0960279b0e27c959566edd0211e9ca9567c99e0c78ff94b4cc5656751270e6a6be2d8935e2208a6a1fd8c5624193d602792d1262c39a023a88e0cc8b6226291268e89149340cd0204e8431645ca6295d591314f8626161590f3f09db9639cebe3e64a3302d8a31627e1fa126a0f9626def27088482782588b2008129619c8a6414576b20688126e2575f3e482b509ce71209c48cb23a88c95cacb521db56d33b385ed54ede5254e56c3305a6e95a1de167819d226ae88b2782564b127849a786526f6d6a0668509bf284c51df3868e129834feb3faa8193aaceaa49b505f2ab96853cccd964774de73798f32862844684a4f3311e8f31379e23a843844e8594bab379aa022ea4dbf735905e3748dbd571d4220ec959f3128e39527ce123868f154d5cc262048c6a8fb529b309881a4a6531f4c78e8616252d72e586450d0c2765b082ad0c9cf52191991e98f8f52288964a5278b964b583265718282066a58a0d04b83a12a2ed191d38a64a93565679886593993e2b495aa9ad86465198e8e5b746472b4a6b6268aa8a58e8b661ae898e28887c663e98ce643991e21d89ea2d686460c7983e3cd8b81191c78a7bb894e0d1834a08981ee19187c9567d92a4e2959e5b3c39e0e482521908585567d59e60556c31bf8211328c16e32853574e2992a3ef95aa64ea912760a4464428a664d582ad3a3ce8e0ab538b64a84eb4e295a902cc0b213a428b6a086420a2567b0cea2dd594d6b23f3541705e9415567da820948fc65ac8b66922ab269e78b4601e923d561d2ee3c7538f1a7938d425d09623ca9f555dc2761a255738279b9a88ca2360e2a23955bd45a8159e8677d921a55b45d70c78316175556f1149e4d556c08a0cda3d69cf5553703847a70a54a333ba31a8fa547352894f13ccc46283649f351c89f211d847a73f9d162809bfd27ccf3212389f1553c582317aad60ba5533176891615aa419546c1eaa6f817d521c16a4fd421f087867e8cb5473770986611f9dd28928a0289d546b0cea4c1516e0767be9dfe11c9e8508acebe3bb85e900ac02a08a404300a80410c9c02a0c9505b00a9059512c02a54c41bb00a81b950fc02a981411300a8111179c02a179541b00a9551505c02a62653f700a94854f7c02a54653d700a975d4f3c02a66e437f00a837d3c6c02a3c64e9f00a8e9d0bfc02a0bf539b00a93d54b4c02a4b44ebb00a8eb905cc02a05c532b00a932943cc02a43c52ef00aa4f9419c02a4194d7f00a8d7d0adc02a0ad51df00a91dd494c02a9b54f7b00a8f790a2c02a0a2523f00a93dd48dc02aa9d51a300aaaa1335c02a335516f00aa935452c02a8c5512700a9bc5413c02a6924ffb00aa285262c02a262421300a82113bbc02a48f433300a8331092c02a092419300a8191361c02a3614e8f00aa6d9346c02a9f24ca700a91a131ec02a92c424f00a824d09cc02a09c455300a8551305c02a9524b0300aa4dd2a6c02a8e349a700aa33d223c02a346480700aa341188c02a305404f00a804d0d0c6223b6802a9a1831a05d833e93d82ca145830a7b0834215d8fba1da462364082ca63d880663e888ea7996ca9909b1e5f386a21888c79223c88e58d480722396366408db23b682ca3ee802a36c880651894162a68b0249489a52c0db1e1a896792a6cdb25188e9a7dfa3265d3480736c8ff90b2d63a2c099022df939a3a3963a2c098ee2a689ea4e2a9e690d888e0b298ea1f696ca63f96363a6836745b83650b2cb7e4e68e8e58e8b0263b8a9a27a938aa798b6690d8b9622396ca57298fe09e8ca63a691269cb8eeea0a9236413914a60a88060b2a571452d63a2c0a436622a9e62e5888e57298fe449938a4e68ca63a398eeaa2994e2d9911aa0b89e695c914a08987524bb974d452ccee8815127186974d2c0d39a4e2a9e63a3aa8a58e994e4468b9634c896e4f3878a22e91264528ca62c087da0058d4e59496cd452d38a4e68d324f388ba449878a25b8e8eaa2963a653a436446888e45296564fd99162688d4e8a753f7))) (q (q (ReplayFast.packedGroup 6 0xaa2994e2308faa61098d6648878a1a79eed328c8c23288faa56b4ca32e59da92f5cb9600596a50dac34e9e0904206eab226538f521c7a57a1a2871a0da9f09283cb1e4ab482b1a78829172cb3a4eb82960bb82f201e8126172a541230cf5223089b70ab8ca206e49932fa83923018d5249f48c30d396ca0d388c21c7819a55f48c30d38faa63f41bb06ea78255941bbafe86923e782760ab808a05782262d9a34e9e0834e56592a60da957e56b95b60848b5a9f88e9a1a89142253895209181ba6a9469309d82ae0228b660d386922ef479f2d9834e3ed912e21b4693299a78e8d1434f1a482b20d341bb06e958d1a4c9b6ad5963a52946630898275182dd3a41c8662182444f661844e1118462690444f68d844e698466346e9615154c0f62408d3e486855214f876503dc0f68df44e3a3d8e1a4c842731e7827241f410b042a74e01344db3038f75110c0e201343cf7f7a1f63898e1a6dfa1e687a92921229a5a72f434f26da5162d8937aa538ace58e812e0d38abe8e8a7120f38a62241817aabb9a3a24081ae2d08442ac59cf251284da13899f6a1c44e328f868a55c44db26d9cf2a538a62ac58abe2b3834e8e88b62241aaee2408b4206b9a3a05ea5164de963a04ba7120f38db2136849612b869238c8a3e1a288c287644db57184c61a4868a37944432af8ace8e889b62d88906abb9a3a05ea7120e48a6629784e211080e213684a6571444311c8d190f3c3922998a5e11b864a157890605eaaee68e804e4fd80e213899150d3e94e2af8ace2998a624de8b6294589b636c84420f3831e0d3839a10d866219283ea1bc933a17b8a0e05e93f5198cdb226da5164de84420f3834e10d839aa538a5e2b3963a04b8a6619889924f4a87211c80e212584be1ca49932998a5ea1c84360e6831e099824611c80e212584be0f480ae4ca8f466fe466326da5162d8937aa53963a2978db211083ce0c7834e10e839a2b3812e2988b8613484c212786624f480ae34f8992236910a2f5904d264cb62a6046630d384ca12787290d3cdb226da5164de84420f3a94e2b3963a04b8abe2998a5e2d8899271a8662a3d831e0d3900628384722cf869212984b2038466305aa5164de8db226d84420f389920c7a94e2af8b6244283461988e1a38f88c271a8e6611c4663945937a36c89b611083ce264831ea538a662d88b8649f8fde34f8d3a23686f254f8662413444394c82766a982ae73c910a0228f7a12c8fdd0f3e94e2b38abe2d889b63ce817a0f3a5ba0eaa37e2f798090f3cf3a05a937a58ea94e2b38a3e04b89b662c83ce6be9b421109b62323ce1a44243cf3ce816a62ca94e2b3a5164de963a28f8c8e04b93d23d68e9e53d85024939fba7efa8623fc83ce1c64e9f4de963aa538ace28f812e3a74f3b4de963aa538ace28f812e2af8b6226d90067b0890e3a7ce1a38492c253d490f243a37e4c84c8fa538ace2af8a624de8b6294589b63658f9e977a86a3df864a2cf8b463ce8a0e9d69c6a05e917e9f98e9d322cc8a3234fdf19288c24964f4f0ff9d3d241e38224289065088b429664ee76e484626cf4e3f6fd8e3e7e584868404e3f11484627fb4d431a08f4d2f3c1ce53d4a3f9339545264c18e192445b2bf9986698845a679498365d9a124f69a5d25fc862216a65e2a08c81230c60a41c9d3a230491b05e81460e6846e1928ff63bb885a47e87a24f58e79230d1ba584487f8c88e6a24e479753288c256c47877a49e9a2289e8d027c99e366809e65f45436bb9b666ac9b766db8382204a8361e544730998246013446f57d8649073e0924a481ce4b183fe1099f710fac53e19241cf4b1a0926bd83fa6b940f714f933902bc0ae03d8e3e6bb40f711c847a6be40af6dc9b0a11a9ba9027cd9a267839a05381ca06c84ca130849e0279126ad58b6602b80f6264846e15081ce0faab5a192843e048853e0c7933a1648c423fe45432d9a8c1073cd9a06c849e0278b6603d81ca264846e073814e2d9899e449839aad6843e0c785429af887e452454326791262e594de52b801653c446f2e190b243f913a2cc8b3e2d08e0a39e8a3503dc0ae267849e02784c206c854253d40af2678d9a127809e13081b2072814e02b8e3a62c898246d94f502bc46e2d9809e12781b2072814e366891a2e58db22648d4228f846a11c83da1e19baa89c80ae3b993e6017908e33d9016456843e03d897e0c78802205889a40ba24928fcd42366846e1e18d9a07281b2127809e264891a2f38a3e6dc8e3f1219b612f3e17a121a1bd28fc3e20178db2a9e8a3e4208bce41b4d4336681ca06c849e027899211b899ead591262468db238f9aee7f380ae31d9fd63ed8e0a7f28cfa35b8a3e47983f63f79fb635083c538fcd9a07281b2127809e264846e132891a36c8e3e6bea00a0fb8a3e33ea006382a011264cb66267ab5605393767b08a360c78e0a0d389929c9537701e946e5664e3f11e899e1e18e3e5119b0a3ed87260fb94d51e1cd123828c3e4dd8d51) (ReplayFast.packedGroup 6 0x84d845280b462f12a82fa17883ca12b8496145851a1d386c62788752254825a0ec8bda17883ca1258516146862d278c2fa17883ca12a84ae1258516146874e4cb999e1b1d43650e9e5a47c9ba2702800a74c8656004808e1f8817e05289dd0bec3ca125a5ba12b8af670e874e17883ca12a8496145851a1d4a3823388d7a254825a0ec8bda0be862f1b1aa9e2b7a41a15a862d0bec4aa12b82fa6129a229efab6e27881ad35ee382226999e50d943a79691f26e8800a74c9f2a1958d792bdc89a17883ca12a84ae1258516146874e1d4932e8e08fba2bd999e50d943a79691f26e89c0a0029d327ca865668e8d7b7d18d024268d792bdc9522b8825a2bd83b26398f9a2f692294cbc3ca125a5b94abdaea1189b093bfdd4275945e31468fb2178a64a33b83ca2e5938a125931a0029f45178c7521d383ca3e984967028b861258b6696e85165a4839602399ea2698bda0d183d615a85de17886df9c6a73d1b1dc2eaf980824c8462f4cb862d0f2c4963bf83ca5899a2d0f2c51a3dc83ca3bf84aa1258396145851a1d387521b79eea67b9eca6b38c560ec930e510801a76982ea0f582ba177943e52086c652a445711592ad3bfeaee0f284ae145851a1d499a67b29efe6689dfe3f8889a23f88f223e9ef27bb936e7bda3de3bfa4ca342955a165536f01d84123ae4fe31468d4d0f2c51a35387524f7aaee3f8839623f817a346a57200c83ca8cb4fe312593deabb9376696901612b8516146942235388f223e941e0378fe24db91f650b964e53b80ee557542f50b84527858dc2782542f79c8dc27995423125aaae47d93de4dd9a5a146826e1f48d4e23c8862379541f4f7808a0e5851a5218d4d4f7c49668b937b4c3833d4ddc4961d4937a2b793de68b8af64dd53df1d4937a8ce83961469416353537b125a53a5899c2e68b51fb2dc941647e53778e09626688530f315a47d1b7c6de0de82a20f5529b1059b3d47de55e79a9c26114aaee78349db83fa1e61178452732aaee7fa41bf1e78eda47d937a06f87523e98d4e0b2903e38f93262d98092022987e95c937506fd41e4de91f61e781be1d7930e0b2a44613c910a4a68a5e27693de38f530f02f8d4e38f41bf507937a1e7874606f92aa33c81ee415cbc62f08a624154cf313c96f244241bf4de87461e782ca13c930e06f84a233c41bf1e7941e0b2910a13c89da9118a5e4de87464c38b6606f817e02283462d0894a1278cf33b68cee2e58cf2a74541f4a68b894aacf8a3e18a622c78bbd40fd03e50740eb72480ea11792a94fddf9671f848283c53e7a4182c94f7d26613384caa65537b1e7937947dc79e47d937b35394594b2dc560f79c7547dc79e2e5938a3538eda2d992ca47da9824c8834a128831a4d5843e34ca88a5d38caa4b9537759f83a94c3de1a0ab8276022a78d4b2c79e3538b964e28b6647d8edaa6093220d2833e0c6843e2f78bfea22a6e64b98ede36d930d47dcb6647d8fa60b285f23b692ca3ce9326051831e0cd809210f987e59f535f851a272114a0414d5dd1289c8482810530f8119d16120a2754b2c79e353a5b94acc21209d52af6f89bde1149be94aac45271451f747d929b1e78d4d47ec9a60d251f717c875e1269fb1446d2aa69e479f0d3911a1e78b9676a957d473c01652b4b5f50394fd0d8cabe2d7836146ec44672b48b37339cd26f99cc26a388b2731503f40f9cce1209fed456c462746514b71f8452710514368b84e62e2513b126875d44cc4960734da3410921103ac0ea72348832d8935e98a888236887b144bdbee6b4403f00f802205f51271189f6943dc45284b50ef43b8462114a01943bdf9e121a12942cc8fe95c508f01e808a0ba5083860a05a72e50434ac92c64b2502f5a19e11409e5ba9a5956e3868359405dac21149ab9401ce2a3838a353fec9a60d14ff31ad873e43a90f691ea4ba58fa4713f7df067d784867874f7b18391cd3ddc16605b8f4706a93cd3cec346a1983490f1cb56a2e43870e183c53aecdc24d54eab17e8ea908ad53e08a4e9f74395851c1c6f21c14de74c39131350d1f67b24ca30189299254c57a55347cb25487c92f5c6f28344a4f3968d4108fc642293410f043810226983460d2823e45b4a7b0e78e5618849b729e8eb9230c3964fd46933158c4a38c436b0daa53660594a60da88c294d869253148c30daa53653d827a1ae836a2d990fe94d860e140873e43ba4fe473956516ece1e302436b26d8faa0da85ba5ee88c1296d4c600595ad26dc34e26d8bea0e4839a3018d5296e49b72d9836aa60816e05989ce9ad8a560c78346410871e3d48faa0d38b8609193deacf89b605592de296851e4e58f46350872a081864a032991526dcb660da831ea6081660d1ab3e273a6b60d389b62968696a59856a40949b70da90421c78faa0d38db23d2851e0638fdea8b9cb516ee66606e436b3d489b6328836a2308de62f58e9a2e588c2005834eaa28faaaa0925645e95ca5b185baae14de70d38ca22738d56)) (q (ReplayFast.packedGroup 6 0x67a8b722f789020ea8b4267da57108ac94e148a322542414b0ee851a167862e5fb814a1d4874e10385a22e281460e6817a08a8eee3978fb918bc7521688bb2052851a145859e53b83f61d39e5e1219e021699ded168c40e146851616794ee0528752344a4ca168440f146851616794ee052874e1d4800a0fd85a20c19a2e103853622584f9103d2124058ffe1038ba9167c3ba003851616745a30c184010fddeda79085a20fd83deab69e11167d5a225c896625d957e563a32a55943bb003894e052851614687523ec84ea18b83ba53d89e216743bb146851600384ea253a77e0ee462f36e8d32373800a55f84a29928cee7d2459f1688402353aaee22043bb563896255941cb320a65d058c7fa072893d003c00e058830731583b5058c306003814a1468752100859e0ee8c5230684a2127816291d8d4e180cb72177e4eaa60831a62c41637ce9d2e7829e3a0589f21167c00e146a396003851a0ee4307003851a30f83060ed83bb68ba47609643b710c83b10c1c00e1469105096de667bc84527824217094a7b9003c30670283ba085800e0c18752254825a0ec8c4a052874e54c851614684a216885de0ed875216745df7bd848e709430708587520ee895209683b22f8814a1d395320c185de91943071d4895209683b23128be2052874e54c8516094a53a2dca7f2163959a3e6a9760c145df0cd831e0c585390eec216003814a1d387520ee44ef320811d0eee3820e4851614684ee02399ea6549a3a2f78c1a168800a128932605183aa2dc85de95c856a11c80a60ee9e2e7b39ed27b59ee27aa9ede31c877216a8e4a33e83850eee3820ed9ef678f9f267d29eba7d383ba1dc8cfa31d8e4a0e143b70fe9e320ed9e4636d97ed13be3820cf95a62f9856a0ec85da312861e13b940a1808a51187c59e7b645e310f8bde2ff8045168c4ee7b6459f7b2848e70443f77b69e420fd9add13bde420fe9f4510cc096023833d0c1d94213b400f085800e0b4c582654833d003c752085800e052851a1d382d22f9856a0ec8c4a0c143bb0ed85a645d4307176977a5df96fa949800a128909e36d9e3e7b585a27ae42d38e0858e0b49eda7c59f2a7909f5a76b85a628096fa5d9891628942d35de800a8e092ea0c197664d3848e51599ea2f78b720b443072da8305003ceda085814a1d3875213f871e00394363509e3279784a2127861e7bf9d2aaa490dd003ceda00392227b69e2e128849e1239ede7499c1202d9a3a7b58db6517400f145851a00383b61699e5a7c584a21239f1a7069a3a45497790edde3678e9e42167800a1239e2a70199eaa23856a2f788ee0b4e5720ea400f3b6871e18790de421a39a0039e42002848e701808e051822a5be400f0ed903a00380b62f48c760b491f210c865679642d3128849e74d4217052874e1d4871e96e84a212782163b68bb20b483ba1789e027859d2277b85a6341aa59178c71e1219f162bd9e410eec14a1d387521c79e3279783ba77f42d31d48bb205282d21d4814a1008a3a2e28516214812e085a5ba0e685161d487aa4238ae218b8252a0742170858b890b4d2124b18ba9085e5ba17882d212784a20528516146817a2eb82161b381264748a391b3c80228e88e6a0586ce7849d327d59f2a7909f4630981611b3c6ce7859d2277b9e0ea96918e56f46cf1219ef678c9efe74a8db64f6421796e849e17882d2128814a145851a2c982162338d7a28e88e61b391d128ede0a7cd84867bc48cf052a5ba0e6849e05185e205e84420b485162eb8b260858b72128851a26988ce33891d5110ca7229a89fa11048cf2338a3a53b4d7b2978a66038421705e8b72051849e0e6814a1468ceea2283aa95c8d7a33888d622288ce085804e3fda93aacc4d7b29c89faacc804d338c31e9a68b492ecddfa7b684867b24baf052851a1d48bae2ec9292487a8167074bb31d4851a0528bae2ec9dfa121a216825a8160f9911d2ecc752146814a2eb8bb2100a8167824bb312184120f7911ea05a0bd18be33a47e45e396e862e1784baf48492c677e8bab77b83f66ae47ab423932518bc14a145851a1d484022e28cee4c987aa022a361178c2d2146871e17897465dd45e314587521d3a5ba0b48b8a1279e1a4e093260248052128814a13f85e22aa92ea7849e4274c9f567ca8baa309a3d9178d74a2e28d324c9959a7b6908e02296fe57842d396e84a2052851a1d387521c78b963ec938a178862e0b481be4d99e127909eda7c58af716983bb0ee861d0b4cbb21468fa62e5938a3ec84fe992a5e65cf975a5df82d25e1462f2e5938a9df8cee8979f36121931a80a45e31468b964e28fb296e84a205285161d485e218b89e39df8ced18bcbf689793c247a959a121a64a4c0a029178cfb296e814a145851a1d48bae100a81633ba88a484a64a4108f3a0c783a90f2d0ee6cd42fb7599a761218efd052c516146875212584ae12a83ca17882fa278862e4c8908e05f814aaf689de14886c768a86c611884867e846c7) (ReplayFast.packedGroup 6 0x161821e66a90b5241cc062fc88823448d5237d8e1a4ee851a0e6849622586661828e1e46f8046293867e42d8e6e2414c07220839a3448d52199932a27d8c0646f854a3968b721394c07220839a3448d524ca89f6199851e29e8e523a08c06abb88fe5568585301c51a220839a1258d122258d521828e1e241cb722418215225cdf63848e1a5278832223e7524bb8c9a31e48832208e1a4dea9e9220c51e146aaee1998882182821627b8acaa52a0ca2db88fa3fe8d51220c51a1478e1a38488822238ea6535488f0948cfd220c51e3018f1a614803eabb8e123868666220825216585868cb8c4e29e888e0c78d0e2868cfe0854883199851e3018f1a5a498520f5803eabb8e1e37d8e123868db241c95ce527883231e888233d8d0a45a8ffa0cea32e45584b2225a9ee7874ffb342803e8ec955a0c7a32d3c6eaee3878df63848e1a1478d3a34f88fe23e8ffa41c92ee5278f1a9d49cda31e8a6645a8c9a12a84a64c5837a3ee9f1d3fed9c6085898b2b88989301ce1e3848e1a147851a2fa83923018c0e31b9d0e3548ffa23e82529b99cda4a2916a4cc85fa4ad4ffb0e4a9e91c7c71e50a4fe31ad86b25324fbb53386b61ac96813ece1da87f84867f84f832558cf1004c7e20029ba247c943a0049d3133cc12e4f49ad52efc496295e03e7e383fe6c5491314d84f9168d1b637d84a2446891210583e6168491319589120ff92ae6be49137da846220ed2ce10583e66c846577e1a0360ff9b09119c83a1958466123a0f1195dc7e118865520ee102733845e87a46eb11c8d7a2ef4363051849a66240af5e48362a4187464aa86ea38180ae07b8cf102bd79269b80ad1bad792a41874641540bf5a48b663fe40af0d886eaa0381be02f8a3620e807a02b93e6222d81613c947102fc6ea5e487464aa80be128932120ec3621ba8a3649f93e64c9436394b836220e99ea02fc6ea02fa5b90d8e31a2d886ea5e48a5628d8a1e0d8a3a2244855e2224a572d886ea5e487464aa8bbe1288a624c88f828e09c5d20ecd4626e8b621ba9792a038b8e3ec874602f8bbe8fd8a562988a6620ea5ba597a31a04b834e167855e3e58ee53eccbde2d886ea8fd83aa72d4d472d88bc11bac2060d38b622ef8bc229888f23518c561ba8f8a77c8761379c4a27ec459f379859d3e6dd9275f84627584d47351a3d23cf8f7d3c8d4a618385fa5334ee751f94893b7dfb6972a0693a9d5025294e5f529827a09f94b1373e4ce4f442135298212531a87653d42130ab82764a9821134bd2b20ab4b331a7a75656b475f1d7800e1d54b17142938d27eca224a840c3030804d217cc8226945e7113885e179858215a89fa2c58b320024d070ae9641220c9f627b8e1a2208e912c5ca6e2958b1668e8f1e2cc99866938d2e698865e6104b33023839212581460ea849e2f7aad61104b172c58b3a69449fb2ce8b3665240978e0809526ac2521824097025844f2ce8b160d2409717980961138a6a2959a3a219885a0949519217d30e179444f11385e72ce8b160d1444f2cc8b164c3891268e8a5621789b226b85762cc8b164c3891205a856a09485821138d0602589aa27e8a6a29b8a722198f1e17985e262fab1e350c60a1d04d07149800e44e444f21789ae26c998611385260039a6611899bd217ca6a295885eab688591c7c71e11793f5081cd4e146820531dd8667fe42070818c7649a4ce3160833d31dd30e31d4827209845e112a17131dc2060cf4c130039f052f9dc8e46e9ce52f4cc063544baf6809a062d24bab50c98aa1209ff28148ede80f4af72bd909212084767ed4af77279cbe11a9c412bae16e1209fc1278e116728a16d258d402304845e1149c59225e06675aa13a290a14d0e0c8621f485b21fc8249081cfe2abb98960e08896081833a0cd874a1fe839a0518f3a0758d4e37b84f60328471081c3820ce833602289621fe839a3ce8d4e38582060919395258eaee62543832588d12225aaee5038d5231383822784543680846a69143832bd8896258921a0c78d123548c4e9b18c5230f8c1a3539852600839aabba5821d88dee3858baa5a4838213d85c20f54383051839a9608baa05f84c246d8052218863a0e09ad6537949a7a495da4b4438346d88622ba838241a907642191124d2846a7898542a9e9e9d2badaba2ba94992eac16e08185464e54af722589624868d4e614980256681d695ca9b29608dee13d8a27170aa9d278c3461758591258eaee4a14897353889600398061fe8897225a85e48648cf3a99595225eaee0d648832958a6e69999863c884461148e12abb99d90eecbee2f683b91fec00e928477347d9ef51d4ce1a96e474f66f997a12199a11c7d14a72f46cf8069cfa120a239104d03e4b984121099a8a6df848e6c2465787a846672f462f3b99b81168db2a6c884626c6459f6f39ba61189b49148c81e5daa201103c0723ae43bb2b18e9d052df161239c19003c74e1468516003894e0ee840e128849e168822a052a38224281ae)))) (q (q (q (ReplayFast.packedGroup 6 0x2ef83e65baa9e92efc536696965a7614ae30e892c26ed8efa53949f726d89f528acdae1259b86105911927dc51e14694d63ea8ad20d380520e8801e14789f628a903e38f8bc6566883528ace1e2f149f73ea805209886423ea8ad20e8851e27d8a2a67384a21258ae204b89c29864ae33ea883a4b98e2a9d14a2b0d3851e1468bc65738e2a27093d26e19ba6125883927dcfaa2b4851e146845212189f64f4812e6d38bc61258e2a6ca83e66f34053147851a014954527dcfaaa434263387a745014c262014801e147836a3eaa80e0d38a2260ca7462ed81ba27095965299592397956a3ca958126de80e147836a56d4263014a80e147851a535836a5e1405314780520988e263848e2a26da012898a38267aa2522428a2a73d49b7014801e2544263014801e09889531fd890728884fe1a797665dc96fa5c38a969138ff25e142630ed87f63b68db27f78906800a0123c08e02386a00e802a0063088c6a33e8dea32e91c2421918a35b891e75184aa12c9f767fd86b640e40530ed80527874087147812e098903e26b95cd014c086099825200783b60148a22199851e38b8e1a389838604b97c60478ada4a080ce216a8ea2ec80ce03280363898e2e380851a3bd8c8232689f667f99f265b939a247982e1a798690e1ce1a3899e0e38b8e0209182660148ae22ef8c6a26a9af66c292ae3c0856233e8c1e0e6849e12589526c49af224e9a9a6b98e4a16a891e02d94260e149ab3868e2626d408700783b601480867878e1a38989aa12783ff12a92ae44686560ff912526ace2638689aa6a68efe75284963d349ab26a8e1a3898bbe1688ae23b68db224789b66c29b061238cfa3078c6a6a28d6e47991e247291b232d8d362008812226a7926c04bbf1b184964f04ae3451a04212584627eb45a312b8dfa1684ac754e9051254c49a125895126ace1e38a8e2e2ef9fb1254c952805483738a8e1e25391321ea40870ed8086190859626a883529ac7aa29a903d26ac642007851e38689aa38f8a6b0bd959920dc01e0ed80861909ff10b6cae23369116216408700783b60148a22199851e04b8ada33682da20d894e29aa752021885929ace1a2ec48370b683b60079fe638b88350b6c3b620d8e2e0b64837147812e336801e0ed8052288866620d808629a4837147812e26b95ce16e4087147812e3368ada021811e0cf80361f48e321288d822bf92ee32042db147812e3368ada28886663808f023bd85920e78ac620d80860b6a3ba0478a8e03289f693c8c9a4e64ac7147812e3368a6b736833d0dec49a1278379014c6663b6851e7f78906679a0121908e023868e263bd8f0a802a00229a8c82997811e71180520218c7529ae002802894e6be883a12584aa03782fa25196662479495285d5a254495b656589d72a58ff126de5ba78384960ff9ded26accde40f49537de83fe6bf49077ff8e2e80447f7147851a53546e31b890aa34047ab38f8e1e8789fe6114a0f91b3dbd24d7462371c9cee6389ce9007c5f200742ff1a29c85098ce323c58e7e490401f0ed801d052c14a7ba401f028801e2e240471b38046123848671240476ad9ff5007c01e028851e011808a4c9a5b9011c01e147803e8cb85961618e56ac08e92a1c80a296e851ea779242028851a12587aa10e86224bb8cca32687ee1fd89d628e8f22255401f028801e09899ea2dc817a01183363f54047028801e0bf80450eec5fa57942ff098816a05e8b7267a8e7e1998fd696e874e15c82460e684a21268496013975e06582fe26d8a690bdc26267a8b72094817a3f542633388b89011c01e0d380a2147851a1828262254834e147851a0bd93220118d960e6849a3938f863e38e9238b8c162daa089098c60a19999ea01189aaa9b858627b8b6a98b82620c78e79098c57293caa6e8cb8b6a98b83168e740472c78e523a482622b2907e98b8a16010855a0869de5010cf421a08fc27ec401f0d380a21469d0e46f801e39680464e68f421a083ba3f0804267a9fb10eecb462c79d0e22589b633283ba71e81ae9a2a749007d1be74380a2007890667a88821659f9a1288496051808a178804e4c1854a4bb862229accca8734907007889674380a22429c3e8e085964c8809a3028e2624187ce2b18b6a3c789b624349072b6a68a3a78eb210e8045225ce2a38b8f15220d9ea96e401f028851a182801e087804318291be4c8aad615a82e9007dd0e0d3851a08788820bd83b2006801e01085e1220c49a1289d0e3e38ec23b2939a01142f73f08c09087d9ea0948595028c51e1468e1a37d88820e6849a1258d12225860a199821e2978a862a08a6a3e282f63548c060288bf245f91be0118906293ab050bdc51a220839a1258d1222582f6182421f14688820e684963448896182821e0bdcc4e3148c5679d8215087c51a220839a1258d1222586661828df63848e1a14793ba3548c062fc8c9a2988a8a29b80a245f91be0118906293867e3d540a3098907e0288b6a0bd83b298b8e6a) (ReplayFast.packedGroup 6 0x8a3423b07399ea7ec84a20d88496127849a0e68052007851e1468db2605978a0ad868a0c7843a08e8e2a12b80924c985b69f388d6136a27a699a26289fa012761a0b269a8cfa247904e2908a46afc88566ed44db1a284da121a04e80c9f8e7548bae24780427f685aa5f544db8b59d968b0891e54d8fe25f544af7ec82b2aaa959a0f8c4ae136a04a6f6a2d6765a0ce8aba2c2205891e0f89905136c486809a0327548e766c544af89ea2628949d8639d9bb5103cd6e4918d3508ec1ce67a9fb21288496127851e36c8e320f383a6566889a08e43a70e883a61219bda765a0ce8b399fa8ab43cf23980924c943a7570a2790e8e03e8099f8e6c5838a81242b7807a23e121a29508ec05283282525e281ce67a9fb2128836212682b2007851a0878bfe4c18e921a2a29a776823a8a2421faaa83a9073c052007851e3868e1237d8e1e04799ea0e88a060d881ce2268d3a23f88fa671817a094821ea74851e36c82b630584a63df941a2c087ee1ff81260e983ce1039db90e9e26289fa25276d84ad0e8c052047808667a851a0078e1a14783a25e2aaaa0e943d30e583d24134483a74848277383ce898a27e89484af4b08eb9120d90e103e04e809a032295840d0f3c45249b43a35e282520e883a7486871a1a2a01e43da23d0e8c6660c78d523448d0a3438a1a0bdc7d22d7959623382f6114ab350bdd90e778a0250b6e0328aea2c68988c2a1149dce84e849e125959a763a0c24f0a3d9087c39e13641cfa77803e094940e156859248d8b5d04dc69e4e8411f6a08051019dcf6a7aa01212784960198c2a761918282c40873878e1aac34053007851a182864a0148e1a87d851a007860a192811e67a80860148136386a10a1149ff104dd9ea3878e1a36c849e1258d1235488fa884a21a75ea09a88881367fc411f0148e1e37d8e1a021851e87d811e1278d12354a7ce886a22e75e891e563411f1c789da8e0aad6218811e1489565047da8e1179b3d014c08636c8052125811e40fa382ab581cb07381ca821a1e6a829b8224aa1dd073e0968879b92328a209072c48e6a39c6e732838a730411f67a8bb1021ce263848dfa38a8052127808667aa40d021d03e8e0aad622ca22a123a1f5014ce3e67a8465007c51e0078666014821e16e81ca07380862b882da0478e12336812e2bf411f12184520e8811e37d84ae44683e6818411f1208452147851a0bd84aa037811e28a8e1e25196664f48cf26d4aab66a8411f147812e2ef80ca2b68e1e742811d0bdccca04b82f657389ae3088e310bdc3a203a83e671942db0e8851e146839a128849e12582da3848e1e34492ee0bd93d204b8cf26a7914624795362b98d510bdcada32642db12584a212084860e8851e14682da38c8a2a04b89ae57392e60f99c750b6ccda4f4812e6f640870e8851e0f384520b6839a128849602182f638c92c6336812d0bdc39a3848d12223949d0b6c3a21ea8e3e4fd894e3848c224a689d9073c1ca01485ba0e9821e27d83a20078eda147851a190823e0bda1f611481ce1ea8e3e4fd8e1237d87d2276a1060b68ac683d41cf00781ca19080520e8851a0e6849a2628f3210e8d123ec978a1a241cb16e80520e8801e1478e1a38981ca19081cd072ce2e16e8052199801e072898116ec7f6087c9f6014801e13f821e1688f9228896fa5dc97662759785168c5a2190890687d45a316e83a214785a2241a9ca7ec88373b68db23848df689fa26e31a8c2a3088cba6ed91c6017906d168ceda36c849e12585a23848906761a26e3dba0b1168c4a21269556125849e16e8db2168a26289ea27e76198e282c45bb0e88eda36c8e1e3818e2a16e9fb20d8849a1278496168a27a761a26e82c8c3293545a312197868a586b65be421f01483a2199801e0878e1e38a8e2e0bd85a238f845a673911a2b883e6114848628a85d281845a308782f638b8e2a38780520e88666007851e0e680862b88a2a04b89ae5738c01021ce2e38a8e1e02188350bdce2e38a8e1e25380520e8801e14786429828a6a20d421f01483a2007851e16886423018e1a38981cf40f8e3e08784960bd959a0734c07190a1f6114848684286420e6898a344a229168c0520e88666007898212181ca30185a231d8e322bf849676c4aff12184520e88e3e2bf9b4e3be83e28184c771148e1231d8cb5332ccca81783e26d24ccb10583e66c64cb785084166d64c770e884964894c071218452147812e2b68cda3018df63088c760e6849634492ee326cf1249c8c7931dc3a2a7a4c2357388fa7364c0738c84a285241cb12084860e8851e3868e2628a812e2ef8ada30183e68259a1a71d8ef60724c0704ba21e4b99a723bd9cda5d0a0a528ac48628a849675384160f99b2928ac48611483a244684166d3498301483a2199801e0f38ae23868e2628a8ef63898e1a01486661478db204b8bbe301880273685365d089828294c0738680520e88b892efc49669699cd2b8c3a21478db26998ae204b8802336a26e)) (q (ReplayFast.packedGroup 6 0x2f7851e36c808712784960ea83a656689ae23bab0a04b406b6999a021219a7d011c05231080123a1801f1468fc23798e31004c0522f6851e146834e004801e01a8046ad5969257383d62d9a6fe1828c8e38f932602285963108bcd011c06a00780464c880a21c7404701a801e004834e0028052147851a36c84a2127849602780463868e1220c8c4e2ea95ad011d03e2fd804644b8086049819e71c9c460f78621067c48a22aa9d680241274d5a0ae801891e0f78d61021c722021848eaad9355021c72202184864d592ca2478d61021dc3671685a6543406b00780120d3800a014851a8e08c5631281263808faa021819e127849602781ca073806a14c9cc66f99cd224798e901ac48e882a21e75d806a88541cf8789cbe87ba1ea25ea085072c51a00481263ea81d1067c1d211940870148c560d38bea2f6851e146ab5600fa88e023a78e182893a02141270148c4a3178c56007801214686923c584a2ad5860a067401f004851a0078faaad58649007c012146ab562f18ad219240131468e2e04980126058649004c1262678e2a3818e1e0d3800a014851e14681ca07385762fa8bde2f68b660eb801e5a49326004401f2a68fd200b843e00741cf270834e3198b66288a7f644380463f48689072c0522fa8bde2f68c79049ce2e38a8e1e0d38052147851a0498c5e0958496302959a2f3412726789c238b8e2a3818e1e0d3800a0148be22f6851e1468db22258ed60988b862f6808612581ce40fa38217981ca020812604b8ad632041cf0f3a88e31940871199692004ea42660400b014851a1a8849a12984b212d871a02181ce002801238b82562259222098d81618242572fa8bde2f68c5e38f981631e8609004c05214680123348c4a0748e3d004c052306851a38c8faa00481d3ad58609004c34e193851e36c8e3e11982568e091fe00495ce879a086877838a18b400b1a8849a02181ce146871a19384b612c80523068db27888e2e38981d28e0800a0958012879a1ee83ca1e21b89d71095e102889a21e75d86e28854013118a0fe6279d5a841a0f631a8cfa24788a2103400b146851e014849a12c84b602181ce78881d2317aac61798fc23898e2e1298bea0eb871a4eb800a0cf834a15a8a0d002d3ae8e0871a193800a163869609481ae5738011002e382976871a15a854624ea5722dc969209581269e79d9e3e0800a0fd83ba57442572b6a7160bc897d074c51a147805212680860739e223f08e261c6932211693ae1998e861628c6616586720ce8e79073c0523868c56028a6c1021c51a021864a0738faa098851a021864a0738faa288834e0148e8633484b61268e3227081d29fe9321074c08614781ce014851a1928cd23ea84b638c89c204b8e86126a38215d855e07482566ab9b466d59b2e6ce41d3126805214680861928e8633481ce3ea84b2129851e12d8e32270812e157871a15da3821938c1a07484620b898a66e742e3270851e146825726d93d1074ceda09582e20bd99620748fe63e69d566aa908a46942f73eaa2d90b8cfaa77a42573eaa1d5074ce4a65890ca3f98f264288e723408a028aa41cf014851a021864a3a185f21c6864e12d84b2126800a073a5ba47c9f5674c9f5a15d855e3409dae30b9ebd073c4b612c84a61268052147851a3868e1e3158d3e15398c20969a2e573894625592262419f05021c64201481d231481ce1478d3e83280863158e1a126851a09482f508ee9d220e8a561148cb5074c51a1c6849a19091fe3f09e21073c51a1c6849a073855e283a789073c49a047c4e2a7a4053001811d007c71a0bf400707380061268881001c23a380851e0148e2ead584da007a9de0748c160018b4640241d31479692a77978a2fb8f3e0f5900a2a0a736a9084fa051959a03cc24e9ff400708e8e02147805238bab56136801ea77810a5a4978a3d48e2667a81ce0ac851a36c83aa30586c6446900a2cf8b02362aa420be84fa0378a3e1b3891e35c91e647b900e40a81d26e1881e02a8cbe00180f1074c07a0498ade216a45e8ee410b1c0831e7b196c1007c05208e8e2ead584da38081ce00787021a68521007c16a05e80525e2823a1478e2ead584da3898e0267a81ce007851a04280360e783960e68c0e1b182521648e92a0281260748d9212c83ca0958dae28a83fd095d33610b92f5074c39a0e580360748a3e0be86ce36b891e4d1410b2dc817a08e851e0148e2ead584da3d48e2638099ea073851a36c810a33d88863cf892212684964028a6e2c389a60298a3e7bd9efe78c9dfe0f98d69042c05208e8e2ead584da073810a00c9415042d9ea0ea845a305816a05e8b8e38b8e26380804e0a482e204282562b78869095c17a1f38aca09582ed042c04e0428c822b287cd0b8c04e98486c61168b722e3890206b91a22d0900aadb84b20be87aa32082e20d147ab147851a16ea4ce1fd9536247914516ecdae6ec94d9148d3065b044db08e801e1468fc110ede02121a29282d9d8a6ef9a32) (ReplayFast.packedGroup 6 0x2dc810a2c9800a39e8eeea3386823f08ebe17b40f7386a5ba12784961478e0238b8e1a38980da0398db22188a3a40b85ba072848646b400701081422d180da0398e263868e2e380851e1468db20c783120cda5ba0e6849a12784960ea8bde33d80068cd80f63d6843a7ba40f7218809205f8d1a3bbab31036ce263868e2e3808042147851a36c81ce03d81ae0748b420c7831225080da28ea5ba696812e126880266b81ca7859e02748891e67541d30108e1a146851e07380f60028e2638ba5ba1d38b2603687f6125a65e573812e10080c62dc81d282988463af8919074c51e99780c6573849a0e68e2e15441af12781ad073c51e01080a238680da99795ce04b80362dc81ce042ce1a96e874e04241cf3e48e1a38b851a2d08b46240a9561e88051042c49a2e38e263868e02010851e0d18b0e3d0868e0428e7a15c8c6503dc00a386804203d83120a9a6820de81af14d81ad03dc00a3898e1a010851e36ca5ba1278496036a65e573812e0aa8b7220099ae200804201e8e1a96e849e380839a1478e2e21f84961268b2628e874e0028e261468db21a780f6240a0a61e88ed23b1939a0729e167809d2224797fe5a841cb1219d3279093da7d140db6ae9ace1219add028c51e146809e02880da019cfaa06e834e2e58065036c0a2010851e0d3809e5a4a65e2d9851a43f910a38780da06b93d20da811f047956906bdb864ab84861149b4d047d4fa03b94a5036d10a38a8e1e0d380421478b6643fa9ae9fd80a20279692997851a12583a202993d20da94fa28a8dad029dbb61219bd9028c042027851a3658a0aa038f9e192860a0d88e3e3878c8d027eb5638b9815019d4a608c836a1e59901010c11e01984a2127809e0288e1e010851e146837254d40a3302809f3868b89019cb8a386851e7c19a2e126a4ce91b8d9e14f8009010cf2e25040131568591002c01214781ba002401f38b8c09004c00a0148bea147851a007801201080663808e1a3898fc2027849a12784960dea3062998a8a0a88e863198f1e17ca68e02880a628f40a30148e263868e86319809225480a219589aa1239a89027ce1a389845a4c88b920148bea2f8851e3a18c66027809217c8f0a3bd84ee02892ae26a8951019c0666178009019c012007800a0198a722e480522f68a662a280da0a88bea147851a36c8c0a7eca65e051849e494809202283a63348c421928595019ca8a2a18a66004801e014851e1468e123878c528d7aa1a04b864a182916a6e5a56a5cf4043004801e0028b920148c1a2fa8bda147851a06b9a6601980422998a8a0a682a2036a0b20728df63138c52a8680a6124864a099a7b9072e0123029fb299784a21279bb689f9d860178b99019c0522f7806630283aa7ec406780480522f8851e1468e1237d8e1e313a26e89fa75a019864a2b88835010c0522fa851e14686fe0caa72a12781b607086864559fb211c80423148d3e9b19dd68a0a3be89441af002985e1468fc20148be22fa800a0078e263a18e1a319809e3bd8f0a38b80122e4851e29c8a860a682a206ba71a1568592026804e13b9666a52967a4438b7224341af0148bda2f88bea002801e389851a3f08e863868c6602785ce0a685f238b8e02004851e13f921602987ba1eb87be2858f81029c32a1bf9f66231837d027e75a1659f9a0268d7e299a991010cbea2f78bda3138c7a010401f146851e014800a3158bea0eba0ee12686fe28f9435004d78a002c052147851a00280120078c560298fc206b809d067c2526a0aaaa067a57106bdf5e7c19f1e788848e1a29c32052eaaaa2340a7014801e3178c560028bde146814a2258576157833e42b80a5052c51a14780522f7800a0078c568e081ae052833e1a2856a36741af0298127049a5722dc819fa23a975049c31e15a833a67d868606b8f39029c68a0ea9e59021eb468eb401f0078b8a007801214680866a0809f1928d41021c51e01480120078e1a3848e1ea7a84963138832982854e17c812e027401f0078e1e0148c52384851e0028df634f8bda5a483d601188623138e1a004808620ca60a17c809f147851a4899e1e6b885a24f440870078e1e0148c52384851e0028df634f8bda5a483d6011886238680122fa851a36c8086127813e08e84724e082da120896a5364087014801e314851e34f8c4e124800a37d8bda5a483d63868bea13e814611c924a56540475668911007c0120148bea2f78bda147851a36c80463108c5a31e8fc200780867ec404796e80522f783aa125849e1288046147851a02980924c98b7202740a73198e2638a8cd212b8649027c0522f783aa0c7814612584a201185f2004800a2fa851e1468f3a95cab0a11c864a0298cd231988e61e88e3204b809e0288dae1fd8fba7ba40a30148cd228a8951027c0523348eda3068db277b9e0e0e1a6dd011c0522f7851e1468046165808a96e83aa4c98b72199ab0a0278bb254b8609027c31e1628a4e1d38e79011c04638b9fb238b80523168c42))) (q (q (ReplayFast.packedGroup 6 0x90d8bc2a6b8a662a4888a261949a27aa99e3a68b7e52994da52594ae1f6836508bcb962d9a44690d8a6622294de21b91cd05ac16a081a43622281bea239e2105acb96039834e4e2850605aaaee08b8ad222294a232a8e8a45a416b9118b960d3938a141a31a2d880e62b4888a33b8caa86ea2ce1218462a6ea14205a817a125849e1ba8d7a34642e30398f0e30480e10b6df027d6847a7a842b731093d629e868d0aad6ce0a242a300194590a6ce2630242977c18296852848e7264297117915904fd252a9940c301e813e0304263313a395095c16208188f2351424f02b82ca10c80be0cf4127049908108ec39a2644233790847a7894223088998d08acfb613a421f4cea37d072e0de1179ca9065c8262f94163003822a1d587fa0588b3e8dfa3ae1578195058c00e07299921fe998e087814608c833a0cd822a1d5808a0e68b4aa338d1e06b85765169df608188fa23c889a7a39e9211c8246058823a0938e0a34f9e960f488121e49e25093c00e13a9e6108ed98e6648db29328f7234593927a5422b08c800e072998e664821e1fe81468ed8d1e3489469072c21e00387fa08a821e1fe814600381ca62c843eab89459072c00e1b481ca1d5422366f847a66841cb088a53a087833a1fe800e15d97ea072863e08188f294381760938d7633b9fd208e9779093ce0a10194f5088c7fa087800e0888196516820648698021d582320b78176a2a8a7e04ba65e99280ca7988dee13d423b550846a3ab9e0908cc00e1fe821e08ac222516921a42c8205088c7fa087800e088874a67a855e15d8bde42b83a9088c1461d5aae28ed421f00390ba00381d21808205074c1d27be9e9a11d9c29074c1d21239551074de8611f9c15065c00e06581d2a3d8a3634481ce0818c4e9c18a7a3eb917e2da8b09074c00e06587fa5168e56003820631388fe07398020d1a4629b941971fe821e06582062dc800e486854a07281d1087c196073a4ea081421748686828f541d31d5866e1b6a759073cb462cb8b3a2c8867e13941cb158a5720d183aa2ff85d5065d7ea06541af3d0a8cd065c00e49f819619b8755065c00e49f8a360ea8bfeb07a759060c94e242822905fc53222992ba882415b2c68b72277414b8d583124f3832245b815a0d240af3e980ad050c7120a996d1049c126746847a73d412711f847689e410b00184a24c48fcd03dcf023f340f37bb9efe6b39ef67a1883e74a40e30018525036c2261f240a31429545027c0a2605ab565ac809e38580e203682522b58b662e1833e0d1ab529fc82ea423885d038c3920e6927d036c0daad580a25ac89ce6ee8ad60458b662e1825291985ca6a040db036811609491fe95e9575036c0a25ac9bbaad5981637f809e2b58b662e182529199a822ce80da0bb85d27e440db2d9a4662d19a82605ab56385809e48f843251140a32d982529199a82190ab2631b8b46423923d011caea72a400b11c93c5001c00a0c18005002c00a00180a267a8bde011814610f851e05240a36a0800b0118496126800600280a203685da15a80c5036c576031c3b6513833d028c53e93ba582014c57695c400b011849a12880060e4851a014800a2f780a2031864a3e49555031cd86182861d028c04612684a2001a38214783620ea8e2e049406b67a808e1b7404750d851a1478a3e063803e00240430c4906500fc7025f4401305e816a23040070018e1a011a5b9001c00600f804200482964778626689862608540130018252004404300f8df6010806a014800a2f88c4e281a75901ac00609480421658586395803e313800647782965aa8e91010c0060b78626004c03e37d804214780520028be234f8c4e281801100fc0467ec401300f8011011c0060ac8042147851a0e684a2126849e125814601180da0288e2638a836200282964a5806a0ad83e2311809216d80c6269824e013832e03882221558195038d9465c040c7acc80e2321aaa5028c0da0118042125849e128851e36c80a238c83ce0e940a3028804205180f2031800503cc0460108146125849e128839a00180520028bde0eaa6ea2a0ab4a03c40db0108006128849638683620028182486404701180061268496189891694640470018042147849a12584a201180522f7821d031d2961468fc2a5586faa3340070018fde036851e01080f6126921a031831ea298f39031c04203680f60318496384800622688fa7cb9f526b8892a79240c7486849a0e68e1e147959a99788fe23e80c60c7855103dcdf6036804213f80f6696853613e86f240940f701080f623e8e1e38480da0019f06405886204240f7147804200180da3848e1e03d9f06a7796925739016042886230d85b20248a76269884d042c51e14693d21a7818e3b940f709687727c18d3e31495ce4058862207915e53640db001851a1479f0601080520028d96281836296e8e123878d3e31495ce405886237340071d4804203d8092146851e0288e1a0368006039839a126849e12581464c98442) (ReplayFast.packedGroup 6 0x6682265fc833e2b6898e05781764ef97ce54897d68498a5267040275f796fa05e8112006969622d95f25f9860e99a401b044817a2d9aa8a58e801a009994e00b80365a5893600c4037003a80e9ae81f207a872a4eba78500cc00e18297be5f6a8065f2402f00397b5009cd562af92da27381f207a880d006d63aaa2817a00686c200396fa5e795ea03b97a24f897a9006c02600c8b6600b833e0d1831e00699ea2f88c5e14e401b00b80260068b663f5402f009802e2d98b8600da786a60844e2d1814a054871e139903d054c5824c385e21194037aa296fa04480261b0963a140814a00daaee15a81529ae81828c4836a5a682825fd4183003aa8a58e994e2d98a5242f9efa882a77a1a7852d054c9ce07b8a52858414b05e96fa18395f100dc03607b81529ad8e3e12581bd00dc5021ca925a12f8edd009c17aaa2802600d898e2694037aa2817a0098b669e183460598471009c00e5be803600993624af936a04a825d044d37e003a356847817a5be81820678782a7c807e0ab819206a87160c8814a044964a5fb8fc63538506420419f84796fa3dd81aa78681fa07d819e06e8d4e1298da106ed0063878411067c1aa3dd81f610c964a05241833dd833d05ed8820aa9696003817a24d97f1058c6ba058417b06697b1058c92e1cf415ba4895bd054c00663c411f2fa8bd1038c6ba038828264c40e31aa86ba68280e204782821ae95b1038c00e1ae86b21a880e2181815206697f66a0842a1898e6645b415303886ba1ac86a2094819e64497f9038c00e1aa86ba1ac86a25e6984606686260388729047c00e1ae86b293d819a64097f659587d609eabbe5e098da466a4fe3de40af3f09f05029e20288588ae14c40532c78b460d2400f01480ae00386d20294053145805102fd5161b140af01480ae0b240a70588761022c08a04b405305880a600391020148fde029800e0c781520148206344a396226a4ea93282e2314a476128849602f40a70548b6664d80a6081825617740a70148c0a04780a5054c0520d640a70299b1504ecbde339412f1d6812e2e7a01104bc13a52440bf7d09f527929f2e7d89e1e0f980763ae405301480be0c19c0902fc05269b875e126817901ae3820c195a5014d9ea2f7806aa2383aa4998b72014875d01ac16201a981601a863a056406b8cc816206e875e05481628cc81ba1d7818219985e668e808e5a3aaee0e4811e04b80be0ce86d201a41bb68e808e5a3aaee0e4874615d855e1a1800e04780be04be31a0d3812e167418302b86d6003415b1d781531b4800f0038306056400f054800e05891d9054c162056921aa7e800f05682062dc800e48698b20548349003c00e0d6415b060815a06e418305885ae056c162056aae63f7415b093800e1458296128849e8df8c0a8e08006060815a80e9d05056c15a65c424f058812508bc22e0939d1e738424f12399b908bdefa869847674041bb0039e2105ec1621da413b11e85bd015c45661380562479c8271c813a28c408b0cb822e476817a081808a94d824e39081ba1338d9a48c935a5c6424f022832e08ba9fa476817a37c822a0cd81de504824e0bfa19e7f59d6e8209262872408ba7e91da486831e08b817a081959a4c99412024808a0d88c4e9b1859219b935a492971d0d8d1da344817a354432f4768d1205e89f106ec1ba898422f4768d1205e89f247684c2131a9fa05e8e4208a83360cb822d0cdd5fa27283cd0cbc17aa7e91da1318e4208a84c236c8d2a0bfa19eadc9fd687283366de8c3a01d9b5e31a832d0cdd1da131a9fa65a8db234aa19eadc9a467f5a1ca30e80761748c6a6de84160cbc81a41e42ff11aa0266c5a03e813883e75442f7313859108ac1ea566417b05ea9fa476921a23f88f22368d3e34ea9fa476839a65a832e19d822a085cd8e3338c8a7e441cf073821505ee9fa476921a23688fe23c88fa34f8d3a0bd817a5eb831e476839aa7e81462268db24138d8e32282fe0d88336898a0126eda25289f96f682c43638679b7a7f5a1ae82096f6872433711a9b16807a04e7e38726144432f1509a650bfc39a5db84ca11042f7a7e91da486839a23f88f22368d3e34e97ae5048c8a08ac31e41341bb969a1ad019cdb20d3806608aa4361e784f27959b32653957a558959651c8fd9019c09e06e8f9e01941bb0bda80e06e834e2e58a5a55f42f72d990fe02794a606e834e2e595460da956a56094ca09e82f60bf8bb656595921e2900253e42ff2e5834e06e95460da8a220bd42fb18294790bdd5b26f094c90bcc1623ef40033098001020c082aa78bda0ec42ef913ab1d02dcc7202d85aa0f083bd011e9c2011846a11d9c4d0b8d2661d8424f3858df238381ea08be2528609d8689ba27e20f9bb506fc1da0798d7905adda25ae9e81002c1668d5800a416411f05a811e08ba9de90d888a06f9a3a0b88576093422f047816a2e5834e8c6938a90d888a33b8ea105ac16a047c0ae039a53a08ba31a0478b960d3938a2d8a446)) (q (ReplayFast.packedGroup 6 0x19142130f784da2e582a20848eea19141bb06e82f28604213136809e0f7821295644db0a88eda06744b318594d295b94f90a8c3de01984da13c84ee0018eda13da15a85fa18215e85660d882a2855aa721c3921a859a0d619a84b113dc3de14094f513bc4da00180660f78eda13c84f613b833d13dc00649d8af687d8dee4c38362ad1ab7d13cc61218594a60a0a9b652b44ef15f85764a744e318485fe53344db01983de3b692fe136a28287c83620ce84e254444eb531880a56844e301984e1136c3de4bf80060198eda136833a15e808a0d89512138d5a2ad780fe53144db87d800685682d20a89fde382a1e610294f512cea7254944af0c78da600f81ba7b1840210da1720ada17d122c48234b44871208d2e02783de53184860849525121c09e52995ae9ea864e90c83dd120d5ae02794a60f7871653190da1c0952511fcace004417f253896e08140a705f80a50bbc7de38e400f00382ed0bec00e0be410b0038109028c00e028409f003809d03dc00e03d446f0038609119c00e11b43eb00383e9118c00e594445b0038fe9114c00e1d0444f0038689110c00e5c6443b003940510bc00e44d442b00390bd104c00e588440f003a3f1100c00e1af43ff003aabd0fdc00e5c843e300397150f7c00e55143d7003986d0f4c00e5ab43cf00397a50f2c00e61d43c3003960d0efc00e3f343bb00398690e9c00e62143a300398790e7c00e61c4387003988d0dfc00e618437b00397250dcc00e5cb436b00396090d9c00e58643630038fc10d7c00e3f1435b0038fc90d5c00e6244353003969d0d3c00e5ad433b00386490cdc00e1c6432b00398110abc2ae2c88b3a2cb8b46001832a23ea382a3d831e139432b001a3825164323a789c310bfc44a6d0409700380962c490b504dc00e04d93c90b8cada40642af0aba4e90b2ce0a0cb42af8e088fa0a8409727b80968e8428b0038b110a1c862004425f0038fce2ac8126a24a9f9095c32a1bda4a9093d07e0044207a048011066c00e0d38b6242f418b25caacea8083c5050d58a3859859045d3521578141004c28609396c604598ce0049565058d6ce329401300498220038162062830e09786aa631828606698d658c8a2209598ba92797c1062c00e066818a5b393e9062c00e066828632998d5058c2868c48065004c012058811663340130a2800e081811600498d206296bea03819a632428b081811655742079778285058c2066358162097424f8579565045d56609381165b1424f8578285045c24e5f0825e045880a0a282ae58b95624fa802a62d804a5ce42af09781162e5828636c8eb655982ae93da6ea9e88d5a14298ae5458dde62842af045825e55982ae5b3802a0b2903262e42cb045825e5c1804a60642af58c828b09781161ac81ab1428179045c286631a80e045825e0d581aa17e828a6318286a03825e0ababa660742af003825e06687361a7951d0a2d8c60a1a80e045835606a825e0a1864ea0386b2142873e4fb98d506ad8c606a94a5093c24e0a1c012637426b1aa905d093c25e093a80e635826a24d956509ae4be5b1424f093a4be5b19566095c00e09798c606698d6967982204ca3764648a228bb98b9093d632559800e92f96c606693f20a298d506ad63a3bc401306a825e004836a093816263540134fc825e06a98ce09598c609398d6ac098ba2a595660a2963200497c21428181004d3f2097825609398d600481a9095c00e3d48b6642f8256635956600393f20668e8e5b1425709781aa0c7a7866338ad2559863258e98f214298a234c9e9906ad82206a8256003809e58c98ce097850a1a7835e7a196c619e81b906ac25e06a869e60841ab00382563d481a9095c26a001825509ac25e0da824e63542570038f520978256ad0a302190871a1ca425728898ba608825e0da98c62d4962a5cc96c6772a5225f040871bc8606004c086095862aae3801243c425f0039855095cebe1bca4ae18a808610d816e512424f093825663183129a786a2081a4666088b4e448425709596323cd86ae91242570819821058d8c6095a69290a98de58ca2f25b1973e18385020584257095a44e6374257631825609797c25b1a64258c425f9999565095c2aa5b38ca655a82aaad08a22565a2ee464a37691e950695196c5081ceda0819565093c2825b14207635a666003819a5b140af00380ad021c53e18a86f20638e66021843611c41bf93f906106ec00e14941ab3f19f05043c10e8c3419f0038fce7c141930038199060c5fa3fc417b0a18aae17e9a0d054c00e24c83ea7e2414b7a88352768402f3828e0e00b41131648f0216140370038f423f0808900cce1691d402f8949bb6205a261009c3120df401b044817a5be801a009803200b95b900cc026006817a00c828228895ed00cc02600696fa00bc60e09a8b6e09bab023b88fd6abbaae64884027003801a044968a0668a225ec401b00397b6006811205e96fa009969603997de57c97e618380ee5f0800e2d4876e) (ReplayFast.packedGroup 6 0x289512019808e56b40a301995ae18a8041019c02600395b60f780a2568806656a80b2544a53245894c502cc3de00395b602895a201995aa009850a91a40a30098aba3b6804217c800e56d83de2e5836202895121ad8182249887a13f8b82a128c9e39895969b48b6e09b894e376833e2c18e4656a40a300395b60f78026a1194c60c48b923b68b960d88e9a0ac804217c92a60a995f653d80a25658b527aca6ca56a95260faa5aa1bd825692b933a96087663d2849e419808a0eb904d028c04253d800e56d83de009a8465318aba3b685f209b80a2249887a32c8e628e28011028cb6e00982b209b833e57d80420c4800e56d92a60f786a21ab92fa549818e41983ea13099169b8402701083de529809e00995ae02884ea1899511009d4a602795a201086360099511028c3de01085f200395b69a786a202795a282395968bb91aa43e873e13f919291e8a962d48eda249887a4488f620d88c9e39895263568dc60949a82492aaaa56a80925b68e35010c042529809e0284043003804202c82f256b83de1859ee502cc066028c0a201095ae00383de114a52213840a3010800e0f780a201980060d88841028d4c601095ae00395b60f795aa43994f5010c04202880b20f795aa00395b65498b1653140b300395b60f780a254986ae01080b2544a616495925e93fa4ba288ab4256594a68bb85fa09f8aa256886620b140b30c48ebe0a9a5321c2a68217aa8e60d784aa86340a30219512023c04256a800e56d83de288959602395a22d48a96a2094c6ad094a60288181023c00e56d92a602794a6023a73a0d094c5023c3de17e800e56d86b643aabb1010c00e56d8066568808e54480b2529804256580c2531973290a9525030c0b2ad094a502cc066568800e56d83de28895968bb91aa43e80b254986ae53d860e20a40b302c808e8bc951102cc00e56d80665688a22565808e54494c65cc8086549408f01995a200395b60f794f60098ba29cc402700395b6529804200995962a5a88277294c68fe9525010c23e529402700395b62bc8aee2d493fe565a08e531400f02c95a202394a62ab80c25318186563800e8bba6d20719596257957e09b824d003c3de02394a6010800e54495261a985fa46a90faabf400f03094c6061958e02c87160c495a202394a62ab804254492a60f794ba10d800e56a845a259850a35684d29b4818a009919a55fa4fe42993b5003c0b203094c64c2893214a818656395a202394a62ab804254483de3658f92003934256b8e960708116464919a433917a93f90e248b94f5045caae4a9a89e8bb81c6253895e565957e09c8011030c08e529804254480b256883de20286b256b80c2549a44e06a95a9030c04254483de52985faae983dd023c04254480b256883dead794c613a95ae023952640ca731023c04254483de02cab5e13a95ae05895aa3ad94c61ac8f42411803e1c0850a0429e89010c3de3b3a4be531870e030804202395ae1aa86365499b8e45c84c600f40c392f83de53194a603086aa95640c392f80b20f794c6568a59e549aade8dd919227e8b3102ce80e02c40af1fa8011023c04256b94f60f7870e18aa3027b3860e52940433b680b20f7840e933808e0108eda02b404302380423b683de53184ea544870e10393fa7ba408f3b6808e02cc0664a9848656a408f02794a60198b9601083de191808e52b94ca3a693b24599239023c3de0198b96191809e5298eda52394fa14381b9010c2123988eda0a8835a010a53234b833a74340433b68042104800601083de53d8eda0d890d5010c3de0a894a653d861a0d683120848e623b680c20018d963e881169a081528cd81b60708f3e100846611c8042ad180b2023a5a1045c0c200182a252994f61868eda0cea651030ceda0a894f603083be0be40c30c4842e9a0877a12e84d2137811657d9826030a8f50d6c2a252987161bf83de12c870a1c5a8d60f78eda0a8846e1a894a60d68b960198646143a6324ec435b1c2833a11b871687d835a100c00699442a33b6809ea6dab5e9a7a08e8fe87b65e283de1a8959613584e22a795b6549836253d8f36860a0b20fc92e1084ceda0a88482084809ead78411084c48a08482a20f784da0f794a612282a22ae8402378448312283de08484e20a88eda12b833a1368eea530880a1ac992a191848287644af12282120a883de12b84db3ba97ed12bc09e12282a20f784da12b992a52f86b220844af12282a20f78aaa03f94c25328caa1cc86a21a984ae52d44db1ad882256a448b08483de533848a53e84da52b880a3aa94ea02794a5136c48a53e821253383de13884da027a3fa53a94d22aaa661136c21253383de12294fa1ad84e23b694a60cea54e87686fe534448b0f782a253b8212533927a3b684da52b848aad7818653a94a653889668bea4129b444db53384e23b6880a1ac94ea02784820cea1d9084c3de136809e94c94a608494ae9d5948e534a59e53e42131368b960a883de08486a21c38822))))) (q (q (q (ReplayFast.packedGroup 6 0x7802635388ea177402701b8056344801e009a4ca045405770580569a54077078800d01bc0562e2401f015800a01b801e015806e00280260a6811501bc0260028e1e3848115015c3066b38056009961e7be807601b9cde8288c96891406f01b9ef64a39e3101bdce60e29c71019c012271800d015c00a125937a50d4027009800d006c146006402700280060098092026833d009c066015800a01ba3a21f1963a7c1802605d932258e849a014810901bc0660159efa00284feaa29f060ef80262b6806e10ea3ba4cf9462aca99de31685f2025406f26c81761e8a3822dc890e1b989bd019c00a01981ee3b84067355806d015c05609b8065025df060ef8bca0094067015811a353800e665963a067405704680f231480568e887c223888f6234a3960049a1e613881e1ec813a03a405704680562388d4d015c0ce002a32a0468c528f480ce1e98c520488b960ec80960c6831e62c83162cb8b3a314811a23d9f0601987a6226880203c800a687984e25880d60ef835e2698ff60b88eb65998f064c480d21c784a6af78055025cc5204688f67c1806603c800a8e58095019cb362ca8065048c12204980cd025c3fe02541279929909048c11a0339f0603c800a04887a623488f631487b2035a3960ff83be0d78d0a0b88eb60258b3a26980d28e08456687891e258412358e800d025c09640790b5046c00600240f323e80cf0028006353402f2198011002c00e7c1800a00b81d101bdf0628883bd00bc02ea3d811a049952a049801200b8122065806e033881a03c4127046800e26c89ca35341230468122383800e26c8d4d048c11a383813a932411b082800d03cc2fe6a440cf737844a84440672d193a900bc0f200b80660458c528e5406700ba892003802e7c180660339966657835e0468f420c788c9046c0f2003802e7c1806603389b249399660d788ea65788e2425801201b84e63da81523719779033c02e353406726e8d4d00bc0f2003806604689ca0338012022a3aa00b411b07f84d2390406703c800e38581160ab806503ccd12932811a004800e344812207f814e62c81a20c28cea05c84ca0aba6ee3338cd603c82b6265412330f8e0e26c8d49046cd12003811a5bb81fd046c11a2008d1293282ae382a3aa0cb411b30f8d12046802e352411b046800e0688122674411b34496ed033c8e23838e1626b958a00440776b39ef62069eed01bdb6205aa171019c1fe0bb8c5235940330cf80c601f830a091825200c93965f14033003806e0cf8032080806638581d1019e4ea080833e094811a031807e01d8f2e04980660338f160d78eb63c78a5e2b6a7c227440cf214813a04a89d28f980ce2528c7e28d412701d825d019ce861608065046c33e15d926903cca622a08775031c33e0318a1e4c3a8f5031c33e02a8122a57800d02ac1f600340779e1806f0c7831a0cf9ec210c930e0ec96e22874033a7e930e049401b06b835d002c05e05d80aa0028a4a0e6801a51680c6017800a29280aa0e6801a5169dfe7a1814207a95427bc80be07580e67bb80fa004aa8a046810601d824a01b8379006c1ea7bc816605b8176abb83b28e09efa3179eee03e8492228801263b810611c934d002c05e0029286abb9435002c05e02a839a00c9efa516a382ab9811600281de7a19ace7bd80627bb9d2a03c8dd2108857637f84ce1c196760de8cc28ff801900cc39a00c81160e095f902ac17668e92865168e0a349405f07b9ef20769d2a0799ace001805e68e9dfe63c9efa50d84a21259efe78c8cfa36e9a31017c1e66b381da74a80aa07b9ef20459ef68e098f2207a5ba77f9efa1288416017815a7bf416b206a169050ddfe1029ef501dc11a041aaee7c181e607581ea03980beaa285027bc9dfe4a1839a09287d27bb98f201bc07630e9d2a2008dee38292827bf9ef6a98891e3ae91c6577966e5d597522d6806e0b040fb7bc9eee2049ef5031d5fa2e98106092402f00b8141018c33e06083462dc8b6e95980c6193816a070818e7ca80620b68a0203e866e157872a0ba81860f040fb070a56668e81b9018dade9599f2a0189efa070857a15b82ea0619eda7afaa4e1cb841a40d83c20da90121e280f9063c16a0b4847a070a5660b681b615782ea06341c376b847a76941bb06d9f2a6b79f467af8c6296141b711e9eee6cb9ead05ae5667a39da205a855e15e9e7e6cb82d905ae5660ba816a59082d205241ab11e9d99061d78e11e8185063deca7699ace4d38d05061deca76982ba6b341830c6831e10f8bde0ed41536eba24e206a269045c862616801102fc16605b8f460e6839202f9285030c9ca00440bf0c4a4a60e6839205d816e0db81e607b81da19e8a662a18376acb800612da51225180bd02ce24e2299ced028c81a004408fac982420a4804d019ca368e4a8f5010c26601e833d009c35e7c1400f00395b60f7804217c802601995ae02895121ad827e02395263cda6164bc925693f90d22888a2e56594f60fb8aa20b3408f) (ReplayFast.packedGroup 6 0x7af9efa79b806e197803900bc47a00d9ef67ab9ef2307857a15d9da6083a3827699eee4d388a20474023928802200b405b3209889008c02200dda3a00c402f008945a34482ca932402300b945a008802e016918600da4a1016c3f20f69e0d00dc02e10180ca344839a008814203f995649a8502141846a13084c60ea807a05c81460219e0a748997a785813e0cc84be013891e780803628981ce61440371a3821e3d0a6fa03383ce091813900bc02e00daaee315a4a2130aad602a403700b80fe15da4a213181d203b8172018402f008802e00d847a08c83f27d1403758980361089abd00dde3e0fb9ad900bde320fc9ef5008c0fe7a5802278983e677d855e79f80fe0089e9678983e677d857a7a885768e09da26cb9e8d008c0fe008855e01f803600880fe01680de020a382757802e02f80920ce405b1939da279f820e16690c2431a38215e8fee7a3814a01c8235008c0360e59e8603f8406032802217085c679f80e6019865200e843649a807a0cc813a0134023032998e664aa9e2fc805a023855a008821a32490220b98339023d98e664a4a219f868249a945a8f59851016ea9e2fb8bda032aab20e5807e5b0808e016926a51698523dc821606681120d8407f79f9e8600ea4a219484be7a240370e5998e66480fe15d840603282de01f8036aa7833a4088c920b5808e83b403703f857610180ca01f82de62283967a59e8617085c679f80e60198652131803a7a7805a0cc868e96080d60318dc2021862a00d40ff48180feabb803103fc0fe7a59e821099ac60fe9e26074a4a2131817203b40ff03f847a7b6841e7d140ef36f80ed03fdeca1079ef503bce3a02140e73e5868600e408f12fa4a1019df12780840a7a2405b1a1849649a945a23c822900ec03a5c3809603f808e00c833e089805a03981829ae983a01982be0b0860e0d4406703f803a00c805a060a6ba60e81022d49835016c03a0cf8226040970e02580fe02380660ca983a18396a65ca983500ed70e03f808e00e80be03b81620ca9ae21838f0a6b2403b059815a040970e025803a03f808e058832a0a2806618397964e896a660d983a3af95f63bb862a09e804e6668f66016416305ea4a2486aae651641372d980c5040ca2203f403b0ca810203f976200e41030ca81ae02340ff610832a0a081a1036c0ee1e3897632b919a44aa4fe20b8f79031c47e06c40af1899209023c08e580407702b810e25140670ca8a222d98ad25d880fe2ee807660d806606580da031982d036c19602180aa91d850a2799e99031c01e279833e036982901dcb662b48bba01d818e03140ff2d98ad20648bb9030c0c202140e33668085023c09e6a0815a0598176038810205e823a01395f602340e30279926023c32a00e9795016c0e22a3403b60e80fe00e9a82056816604d81a2202808e610403b60e8b7606886b20588a2258093a64e7983617e8aae00e814e1f9805a8bb416360e880a61040ff02596a605881be60ea67a03f95fd058c1be058877e00a41bf288816302581be60d85f617f85fa60e8b522a5966207086b2071808657581625c241c760e850a1ce41c316683361139ee906fd83a02598362a5a8ae5a941bb0018085004c0ae00441b702b894506bc5fa02181a21ac81ae2d981b608983460c0904906dcb6606d81be97841b72a48ab606cc0662ee41af60e8086069caae17e827e142814e06886a61a796e60398009068c0965a9408702580860e9419f02b893d003c1fa003410f043800d030c0c20034107041800d065c9ba0034193268800d05dc176003418f077800d061c1da003418307c800d05ec1e6003417307a800d05bc1b2003416b069800d059c16e003415b059800d040c1020034097025800d042c49a04240f303c9ef5035c0d67bc41530c89f05053c6b205e412720087c5004c85a004410f2668011041c10600440e31fc801102fcada004408703897ee5b781260038086519993aa03992a02f8b7293d810e60f964e04ca3764648a228db40bf5b78086049993aa03992a03897ee00398fa0aa964eaef91928dd813202f983d038d6de0218126038a80e64e40e35b786b264a80e2593889e05e40e35b781260489939021d2d6021402b00a800d021c0860d7992a0e9993a5b7993ea2f80e2a1197ee7c783261bc973260f40875b7992a048964e02197ee990993d021ca22647992a048964e02183a68bb91928dd813260f413b0a799c904acdb20ef4127064800d048c2aa003411f01c8799046c9e207284761119c89009c862004811a04780266da411f204881e6d9411b21880128689b6e205a195045c46a78140f3783846a7a540eb133a3ad035de0a11a9e91034c69e00240cf0f486ca0f540a321880a102fe57e45c8bd60ef409785780be001809502fe9160c480be9e1a11e0d780961268d4e0a5409702f8031024cade004406f0c78695017e9da7c14057614811e3548d122014027864881a868401f07b800d002c00e007805e002401f01b8056)) (q (ReplayFast.packedGroup 6 0x15805aa0383a1000c14a008803205780c2000a856465913e2d580ce22f8872012803e043803900fc02200c815e0308002a15919644f8b5603388be21d83b900cc0220008b96030a8564658cc62a5833e089884a398805601280be00c8b8a01a801b15d856a3ad931e46f4003008804a2e580c200b810e00f8172010801e72d82225168002006815651a806100fc05600980ba2db83ca3ad803e074404b00880c200b80560168eb62e58049016c0260d54057025834e00883862be808600c404f034802d012c0d601440372fe8021009c0263d4809e00d4027009836500ec16e0674027009813600e402700880260ee8142453912a0588371009c02600ecf5200dc06a00cc14a0339f5d009cf522d9819202d4023020809600e8026008808a03c402309e8032012807a0168b660d1813a089802200d80561ac80a2013405b00980f1015c6166564037008a80e00d404b04ca37643a86aa056403300c9a1643a81a500cc0263d486ba03c8b862d980ba052813a02d8192007822272d80ca7a24027009803a00c80221ae980e99f925e3d78d5a04a811a05b8076036806500cc04a09a8056253808e01c804e00c8119012c0a2013814e04f8065009c04a009811601f802a02b8111009c9fe016802600e81a20084027016804a00e8b96008806a01386ba009405b012803a016807e026804d016cb521aa830e4808159012c04a1a9803a9e9a37643a8159012c03a01f80de045804a019403f024803e04280a9010c01e05280fe3f7400f0438205002c1ae010857e0318b9602782760ce805a01b80a2002869e00340c706b8086016c57a15f812e0cf801e001404306b857e031804201680e601b8ece0ce405b15e8059031c57a15f805a06b857e15e80ea2af833e054817a51640430a2857a06b81aa15f8042021805b04b817a0cf40432d980c69dd80422ce805906ac57a06b960603981a906bc57a3c0814a3f741ab05e812f052812d03bceb6035408b027807d000c0ee0004053000805202240db0368001015c0560004127014812505fc17e000401b0068001069d38600041a3014a0c5062c18a00040eb03a8001066c3c600040e70398001012c04a000419722e8001063c05259c41779aa8001033c00201480cd058c6ee00040cb01480c902dc0b600041570148155056d54a00041530148b5d052c0525f88001051d19e00040e30388001050e41e000413f143800104ec50a000412b3578001047cd32000411b01498e9045c05263b41130149371041cdd600040fb372800103dc95a00040d325b8001030c972000408f25d8001021c12a0004083014837d01fc05258d4073259800101bc072000406b01b8001013c0525f3403b01496c900dc05263f403336a97122cf8205009c06a7c740230149901000c04e03e816605681ba03d803a001802e00080321a7807a92980221f4807e00d9e8e7a580262048105008c05200e81ba00c869e01ea4a60008022516a5661e18065013c05200e81ba03080fa0598172034807a9298126021808e020804d021c1ba0214067014974d013c00a06a9d5d00ec1ba0404037014807a0138472019834600d803aaa682f5040c0220dc408702180ff0149f067a9844611e9e7aaa69f5d003c052003838503ec05206e81d242eaa9a49a40f7014823903cc05263d4047014811a011aa9a08b40ef2e18b8e01b408b36caa8d015c64e069401b36c801900ec05600e4087022808500fc03e00e40eb36c80f5039cdb211840e336ca3d1037e98e00e40d79e88039033cdb210e40cb4b7803902ee98200e40b736c842902ad04600e40a39678039026e5b600e40933d08039023ce220214083385808501fce0a021407b0c7803901ccdb20bc406f36c835d01ac6f200e40671518039014cb7205da98293a8b2e2ce805201a9141017c09a2378a120494037283803900cc0027a1400f0d380160df400700c805e00d8006003849e0544007001817635340370018036021405f7c1817a70c805e1239f5d017c17a589805d00dc28e1289e2100cc0027a9402f00b8032096402f00c9e667bc802e1f8845e5899c2268e803623e838e35340377cc9ad60289f2100cc03200d8086001802d00cc032626403736c80322b0a8927cd403300b849e74b802e12584a27ce99b266d9e3a00c8d124868006126864e353920e93282627c381ce7cca7b67cf9eb639280b500cdf3628e9a3a7cc8db606e402f7a4800300c80024a1945a344802e05d8d5100bc002035945a00b8c3e31480f203e8812045402f00080320568176059823a4a1945a353921a34482ca3548c4e3148286041804e11c854616440030088032abb802e0009efa7cd9eda1cb803601983f605d9a3a0f8844203b89720384037abb9a3a8e091ad000c0320009a3a8e0847a03e400300c800200d40672d9847e2ee403768e847a7bd40030088032abb8c9e37480ee928a382131847a7bb9ef278c88a2000402f1578032abb803603b802e15d80ba01980eaab94067) (ReplayFast.packedGroup 4 0x590803200840272db801b001801200c803a0529efa006803e02e400b009abca00a800a482402701080062a9919600c803a05d80225d9401b7cd801e7a6400f05280327d7400700e80320529e9a0018136003801a007802d006c03205281367d7808602f833e05280327d78b8a01a8582006400f003802664240230658021000c132000404b0568001011c78a00840432d5802100fc69e000403b04e800100dc6aa00040330478021009c0f600840130348021003c0c200840070438022005813602580065b580c200b40070058012001800e06d8b1a2d081860d2400704d800636a8069005c04e00840130008022009814a04e811e86980d20308136005992e51680be8e09a3a004402749aa3820099b2600e80220348045009c002008804615d803204180fa00d872e029803e2298026883403f0099cd100dc0227be802602c40330088046034830a00d9ca622a803286640370088046034830a22888a672c8033009817e06d889205a8471009cc5603840030158026000a80e0d540030dc83a200c80220308b562dd809604084fe000805605280ce7be81760d9834e288819a062830e417839e4648d5a19689ea00d8b7a21c800e0ee40330488055000c002))) (q (ReplayFast.packedGroup 2 0x13f8002010800600c814a00681466b7805e995400b00c803a0529e99000c00a02596d6003800200da37643a8049003c0960638006004805203b806a00340130058005002c00a5919452001801200a991a00b80466a08006059801e00c803a0528126866400b01080062a991960028026) (ReplayFast.packedGroup 0 0x22d98019000c012002801e0cf8182))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  intro h8 h16 h22 h62 h64 h78 h80 h84 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32299 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 11 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z1000,(zp true [37,41] [16] 1 0 (by decide)),Z1000,Z1000⟩,⟨Z1837,(zp true [28,31,41] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z172,(zb 33 0 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),Z172⟩,⟨(R u22 Z1212 22),(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1990,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1990,Z1990⟩,⟨bk49.2.2.1.2.1,(zp false [5,39,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z403 u80 80),(m.conC 9 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),(R Z403 u80 80)⟩,⟨Z1421,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1421,Z1421⟩,⟨Z2175,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z2175,Z2175⟩,⟨Z2875,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z618,(zp true [14,28] [16] 1 0 (by decide)),Z618,Z618⟩,⟨(R u87 Z1613 87),(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3091,(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z3091,Z3091⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 11 1 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u22 Z1096 22),(zp true [41,62] [32] 0 1 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1876,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1876,Z1876⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,17,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 37 3 (by decide)),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.1.2.1⟩,⟨(R u90 Z1283 90),(R (zp true [7,31,59] [] 0 0 (by decide)) u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2046,(R (R (zp false [3,15] [46] 0 1 (by decide)) u16 16) u80 80),Z2046,Z2046⟩,⟨(R Z2781 u126 126),(zp false [6,17,20] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u90 Z488 90),(m.conC 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u90 Z488 90)⟩,⟨(R u90 Z1455 90),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk43.2.1.1.1.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨Z2891,(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk109.2.2.2.2.1,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 1 (by decide)),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.2.2⟩,⟨(R u22 Z1112 22),(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨bk109.1.1.2.1.1,(zp true [31,55,59] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z300,(zb 44 0 (by decide)),(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z300⟩,⟨(R u90 Z1353 90),(R (zp true [7,37,62] [] 0 0 (by decide)) u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2076,(R (R (zp false [15,18] [46] 0 1 (by decide)) u16 16) u80 80),Z2076,Z2076⟩,⟨(R u87 Z2817 87),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [7,26] [16] 1 0 (by decide)) u8 8),(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),bk43.1.1.2.1.1⟩,⟨Z1510,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1510,Z1510⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u90 Z2982 90),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u80 80),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [26,61] [32] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3260,(zp false [17,18,51] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 24 3 (by decide)),(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.1.2.2⟩,⟨(R u87 Z1186 87),(R (zp true [7,14,55] [] 0 0 (by decide)) u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1968,(zp true [35,47,55] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨Z2653,(zp false [5,27,33] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨(R u87 Z343 87),(zb 51 0 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),(R u87 Z343 87)⟩,⟨Z1388,(zp true [11,14,35] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2092,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),Z2092,Z2092⟩,⟨Z2846,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R Z587 u16 16),(zp true [11,28] [32] 0 1 (by decide)),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),(R Z587 u16 16)⟩,⟨Z1585,(zp true [14,35,59] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [15,24,54] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z960,(zp true [31,47] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1778,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1778,Z1778⟩,⟨(R Z2485 u80 80),(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R Z3313 u126 126),(zp false [17,23,39] [] 0 0 (by decide)),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 3 3 (by decide)),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z1004,(zp true [37,59] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1849,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1849,Z1849⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z180,(zb 33 4 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z180⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z1994,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1994,Z1994⟩,⟨bk113.2.2.1.1.1,(zp false [5,53,54] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 57 3 (by decide)),(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.2.2.1⟩,⟨Z1431,(zp true [11,31,55] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨Z2199,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2199,Z2199⟩,⟨Z2879,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [14,37] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1617,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z1617,Z1617⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,17,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3099,(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u80 80),Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z35,(zb 11 5 (by decide)),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z35⟩,⟨(R u22 Z1100 22),(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1882,(zp true [31,35,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.1.2.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 38 3 (by decide)),(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.2.2.2⟩,⟨Z1293,(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),Z1293,Z1293⟩,⟨Z2050,(zp false [3,51] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zb 62 1 (by decide)),(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1467,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1467,Z1467⟩,⟨(R u43 Z2225 43),(zp false [27,51] [46] 0 1 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1669,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1669,Z1669⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3211,(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 18 5 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R u22 Z1118 22),(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z328,(zb 47 0 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),Z328⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [7,38,62] [] 0 0 (by decide)) u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2080,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),Z2080,Z2080⟩,⟨Z2821,(zp false [6,51,53] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),(zp false [30,53,54] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨(R Z1516 u94 94),(zp true [14,26,55] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2242,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩,⟨(R Z2993 u126 126),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u80 80),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [28,37] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1754,(zp true [26,28,41] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,27,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3295,(zp false [17,20,23] [] 0 0 (by decide)),Z3295,Z3295⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 26 2 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R u87 Z1190 87),(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1975,(zp true [35,55,62] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2665,(zp false [5,27,54] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨Z348,(zb 51 4 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z348⟩,⟨Z1395,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z1395,Z1395⟩,⟨Z2096,(zp false [17,18] [46] 0 1 (by decide)),Z2096,Z2096⟩,⟨Z2853,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R Z591 u16 16),(zp true [11,47] [32] 0 1 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R Z591 u16 16)⟩,⟨(R u87 Z1600 87),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [3,15,33] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z981 87),(zp true [31,62] [32] 0 1 (by decide)),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1782,(zp true [26,38,41] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3317,(zp false [17,23,57] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 5 2 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1008,(zp true [38,47] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z1858,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1858,Z1858⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z189,(zb 35 0 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z189⟩,⟨Z1247,(R (zp true [7,28,41] [] 0 0 (by decide)) u8 8),Z1247,Z1247⟩,⟨Z2012,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2012,Z2012⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z455,(zb 59 0 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z455⟩,⟨(R u90 Z1440 90),(zp true [11,35,37] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2204,(zp false [20,30] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z2883,(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1626,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1626,Z1626⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3103,(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u80 80),Z3103,Z3103⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 14 4 (by decide)),(zp false [18,20,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u22 Z1104 22),(zp true [55,59] [32] 0 1 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1886,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1886,Z1886⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(zb 41 1 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),(R (R Z269 u8 8) u14 14)⟩,⟨(R u90 Z1336 90),(R (zp true [7,35,59] [] 0 0 (by decide)) u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2055,(zp false [5,23] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨Z2801,(zp false [6,20,51] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u90 Z501 90),(zb 62 5 (by decide)),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),(R u90 Z501 90)⟩,⟨Z1472,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1472,Z1472⟩,⟨bk107.2.1.1.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2946,(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z748 u16 16),(zp true [26,31] [16] 1 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R Z3236 u64 64),(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z87,(zb 20 3 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z87⟩,⟨(R u87 Z1178 87),(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1955,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1955,Z1955⟩,⟨Z2637,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Z2637,Z2637⟩⟩,⟨⟨(R u87 Z332 87),(zb 47 4 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),(R u87 Z332 87)⟩,⟨Z1362,(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z1362,Z1362⟩,⟨Z2084,(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u80 80) u94 94),Z2084,Z2084⟩,⟨(R u87 Z2829 87),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,59] [32] 0 1 (by decide)) u8 8),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),bk107.1.1.1.2.1.2⟩,⟨Z1572,(zp true [14,28,38] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk43.2.1.2.1.1,(zp false [3,6,20] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk43.2.2.2.1.1,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z883,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z883,Z883⟩,⟨Z1769,(zp true [26,31,37] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨(R (R Z2458 u16 16) u64 64),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3299,(zp false [17,20,39] [] 0 0 (by decide)),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z139,(zb 27 3 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),Z139⟩,⟨(R u87 Z1194 87),(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1981,(zp true [37,38,47] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨(R Z2676 u84 84),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z389,(zb 54 1 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z389⟩,⟨Z1409,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z1409,Z1409⟩,⟨Z2100,(zp false [17,27] [46] 0 1 (by decide)),Z2100,Z2100⟩,⟨(R Z2865 u64 64),(R (zp false [9,33,63] [] 0 0 (by decide)) u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z606,(R (R (zp true [11,61] [16] 0 0 (by decide)) u62 62) u126 126),Z606,Z606⟩,⟨Z1605,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1605,Z1605⟩,⟨bk107.2.2.1.1.1,(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R Z3073 u64 64),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z992,(zp true [35,47] [32] 0 1 (by decide)),Z992,Z992⟩,⟨bk43.1.1.2.2.2.1,(zp true [26,41,62] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,6,20] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3323,(zp false [17,27,30] [] 0 0 (by decide)),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 9 0 (by decide)),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.1.2.2⟩,⟨(R Z1068 u23 23),(zp true [41,47] [32] 0 1 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1863,(zp true [28,38,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.1.2.2.1.2.1,(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 35 4 (by decide)),(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),(R Z193 u84 84)⟩,⟨(R Z1276 u26 26),(R (zp true [7,31,37] [] 0 0 (by decide)) u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2020,(zp true [47,59,62] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u22 Z2750 22),(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u80 80),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 59 3 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1446,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1446,Z1446⟩,⟨bk43.2.1.1.1.1,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2887,(R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2887,Z2887⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1647 u64 64),(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.2.1,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u80 80),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 17 3 (by decide)),(zp false [18,23,33] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u22 Z1108 22),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1890,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1890,Z1890⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z286,(zb 42 2 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z286⟩,⟨(R u90 Z1343 90),(R (zp true [7,37,47] [] 0 0 (by decide)) u8 8),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2063,(zp false [6,20] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨(R Z2811 u23 23),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R u90 Z505 90)⟩,⟨Z1505,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1505,Z1505⟩,⟨bk107.1.2.2.1.1,(zp false [51,53] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z2970 u26 26),(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [26,37] [16] 1 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,23,53] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3242,(zp false [17,18,27] [] 0 0 (by decide)),Z3242,Z3242⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 23 0 (by decide)),(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk1.2.1.2.1.2.1⟩,⟨(R u87 Z1182 87),(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1964,(zp true [35,41,47] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2648,(zp false [5,23,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R u87 Z336 87),(zb 48 1 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),(R u87 Z336 87)⟩,⟨Z1382,(R (zp true [7,59,62] [] 0 0 (by decide)) u8 8),Z1382,Z1382⟩,⟨Z2088,(R (R (zp false [15,39] [40] 1 0 (by decide)) u16 16) u80 80),Z2088,Z2088⟩,⟨Z2840,(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z565,(zp true [11,14] [32] 0 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z565⟩,⟨Z1578,(zp true [14,31,55] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,9,23] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(zp true [31,35] [32] 0 1 (by decide)),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1774,(zp true [26,31,59] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨Z2478,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2478,Z2478⟩,⟨Z3309,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 31 3 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R Z163 u8 8)⟩,⟨(R u87 Z1198 87),(R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u84 84),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1985,(zp true [37,47,55] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨(R Z2680 u84 84),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z398,(zb 54 5 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z398⟩,⟨Z1413,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1413,Z1413⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2869,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z614 u80 80),(zp true [11,62] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u87 Z1609 87),(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,17,24] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R Z3078 u64 64),(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z996,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),Z996,Z996⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3327,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 3 0 (by decide)),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨Z1001,(zp true [37,41] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1841,(zp true [28,31,47] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z174,(zb 33 1 (by decide)),(zp false [20,27,54] [] 0 0 (by decide)),Z174⟩,⟨(R u22 Z1214 22),(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1991,(zp true [38,47,55] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z404 u80 80),(zb 55 4 (by decide)),(zp false [27,33,51] [] 0 0 (by decide)),(R Z404 u80 80)⟩,⟨Z1422,(zp true [11,28,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨Z2176,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z2176,Z2176⟩,⟨Z2876,(R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [14,31] [16] 1 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1614,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1614,Z1614⟩,⟨bk45.1.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3096,(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u94 94),Z3096,Z3096⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 11 2 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R u22 Z1097 22),(zp true [47,55] [32] 0 1 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1878,(zp true [28,59,62] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 38 0 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨(R u90 Z1286 90),(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2047,(zp false [3,17] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨(R (R Z2782 u86 86) u126 126),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(m.conC 7 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1458,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1458,Z1458⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2892,(R (R (zp false [15,18,54] [] 0 0 (by decide)) u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (zp true [19,38] [16] 1 0 (by decide)) u84 84),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1656,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1656,Z1656⟩,⟨bk109.2.1.2.1.1,(zp false [3,20,33] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 2 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨(R u22 Z1113 22),(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z315,(zb 44 1 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),Z315⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2077,(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),Z2077,Z2077⟩,⟨Z2818,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2818,Z2818⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),(zp false [30,33,51] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨(R Z1513 u94 94),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u90 Z2987 90),(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1731,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1731,Z1731⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,27,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3261,(zp false [17,18,53] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 24 4 (by decide)),(zp false [18,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨(R u87 Z1187 87),(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1969,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1969,Z1969⟩,⟨Z2654,(zp false [5,27,39] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z344,(zb 51 1 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z344⟩,⟨Z1391,(zp true [11,14,55] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2093,(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u80 80),Z2093,Z2093⟩,⟨Z2847,(zp false [9,23,51] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R Z588 u16 16),(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),(R Z588 u16 16)⟩,⟨Z1588,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1588,Z1588⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z962 u23 23),(zp true [31,55] [32] 0 1 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1779,(zp true [26,35,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R Z2486 u80 80),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R Z3314 u126 126),(zp false [17,23,51] [] 0 0 (by decide)),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 3 4 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1005,(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),Z1005,Z1005⟩,⟨Z1850,(zp true [28,31,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u113 Z2521 113),(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,(zb 33 5 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z182⟩,⟨(R u87 Z1235 87),(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z1995,(zp true [38,59,62] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨bk113.2.2.2.1.1,(zp false [5,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 57 4 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1432,(zp true [11,31,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨Z2201,(zp false [18,51] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z2880,(R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [14,47] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1618 87),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3100,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u80 80),Z3100,Z3100⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 14 0 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u22 Z1101 22),(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1883,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1883,Z1883⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 39 2 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.1⟩,⟨Z1296,(R (zp true [7,35,41] [] 0 0 (by decide)) u8 8),Z1296,Z1296⟩,⟨Z2051,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z2051,Z2051⟩,⟨(R (R Z2786 u86 86) u126 126),(zp false [6,18,53] [] 0 0 (by decide)),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z498 78),(zb 62 2 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u78 Z498 78)⟩,⟨Z1468,(zp true [11,59,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.1.2.2.2.2.1,(zp false [27,53] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z724,(R (R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u84 84) u126 126),Z724,Z724⟩,⟨(R (R Z1672 u80 80) u94 94),(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk45.2.2.1.1.1,(zp false [3,20,57] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R Z3232 u64 64),(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 19 3 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R u87 Z1175 87),(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1939,(zp true [35,37,38] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u87 Z329 87),(zb 47 1 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),(R u87 Z329 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2081,(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u80 80),Z2081,Z2081⟩,⟨(R u87 Z2822 87),(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,37] [32] 0 1 (by decide)) u8 8),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),bk107.1.1.1.1.2.2⟩,⟨(R Z1517 u94 94),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2999,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [28,55] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1755,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1755,Z1755⟩,⟨Z2435,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),Z2435,Z2435⟩,⟨Z3296,(zp false [17,20,27] [] 0 0 (by decide)),Z3296,Z3296⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 26 4 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.1⟩,⟨(R u87 Z1191 87),(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u84 84),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1976,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1976,Z1976⟩,⟨Z2666,(R (zp false [5,27,63] [] 0 0 (by decide)) u64 64),Z2666,Z2666⟩⟩,⟨⟨Z380,(zb 51 5 (by decide)),(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Z380⟩,⟨Z1397,(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),Z1397,Z1397⟩,⟨Z2097,(zp false [17,20] [40] 1 0 (by decide)),Z2097,Z2097⟩,⟨Z2856,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z593,(zp true [11,55] [16] 1 0 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),Z593⟩,⟨Z1602,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1602,Z1602⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3047,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80),Z3047,Z3047⟩⟩,⟨⟨(R Z986 u84 84),(zp true [35,37] [32] 0 1 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1784,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1784,Z1784⟩,⟨(R u49 Z2505 49),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 6 2 (by decide)),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.1⟩,⟨Z1009,(R (R (zp true [38,61] [32] 0 0 (by decide)) u62 62) u126 126),Z1009,Z1009⟩,⟨Z1859,(zp true [28,35,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 35 1 (by decide)),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z190 u84 84)⟩,⟨(R (R Z1253 u84 84) u86 86),(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R (R Z1253 u84 84) u86 86),(R (R Z1253 u84 84) u86 86)⟩,⟨Z2015,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2015,Z2015⟩,⟨Z2731,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z459,(zb 59 1 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),Z459⟩,⟨(R u90 Z1442 90),(zp true [11,35,41] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2205,(zp false [20,39] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨Z2884,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [14,61] [32] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1627,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1627,Z1627⟩,⟨bk109.2.1.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3104,(R (R (zp false [15,33,51] [] 0 0 (by decide)) u16 16) u80 80),Z3104,Z3104⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 14 5 (by decide)),(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.2.2.2⟩,⟨(R u22 Z1105 22),(R (R (zp true [55,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1887,(zp true [31,38,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2574,(zp false [5,18,20] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R u78 Z275 78),(zb 41 3 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u78 Z275 78)⟩,⟨(R u90 Z1337 90),(R (R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2057,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2057,Z2057⟩,⟨Z2804,(zp false [6,20,53] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [19] [16,32] 0 1 (by decide)) u84 84),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1473,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1473,Z1473⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2949,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),Z2949,Z2949⟩⟩,⟨⟨(R Z749 u16 16),(zp true [26,31] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1676 u80 80),(R (R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,23,33] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3237,(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z88,(zb 20 4 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z88⟩,⟨(R u87 Z1179 87),(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1956,(zp true [35,38,47] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2645,(zp false [5,23,33] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z333,(m.conC 10 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),Z333⟩,⟨Z1365,(R (zp true [7,55,59] [] 0 0 (by decide)) u8 8),Z1365,Z1365⟩,⟨Z2085,(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80) u94 94),Z2085,Z2085⟩,⟨(R u87 Z2831 87),(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u62 62) u126 126),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk107.1.1.1.2.2.1⟩,⟨Z1573,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1573,Z1573⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,6,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk43.2.2.1.2.2.2,(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R u22 Z895 22),(R (R (zp true [28,61] [32] 0 0 (by decide)) u62 62) u126 126),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1770,(zp true [26,31,38] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨(R (R Z2459 u16 16) u64 64),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3300,(zp false [17,20,51] [] 0 0 (by decide)),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z141,(m.conC 5 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z141⟩,⟨(R u87 Z1195 87),(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1982,(zp true [37,38,55] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨(R Z2677 u84 84),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z391,(zb 54 2 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z391⟩,⟨Z1410,(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1410,Z1410⟩,⟨Z2101,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2101,Z2101⟩,⟨(R Z2866 u64 64),(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z611,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),Z611,Z611⟩,⟨(R u87 Z1606 87),(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk45.1.2.2.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R Z3074 u64 64),(R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z993,(zp true [35,55] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1807,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1807,Z1807⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,6,27] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3324,(zp false [17,27,39] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 9 3 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u87 Z1082 87),(zp true [41,55] [32] 0 1 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1867,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1867,Z1867⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,17,18] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 35 5 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R Z1278 u26 26),(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2021,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2021,Z2021⟩,⟨(R Z2755 u62 62),(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 59 4 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1449,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1449,Z1449⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2888,(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z702 78),(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨bk109.1.2.2.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 17 4 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u22 Z1109 22),(zp true [59,62] [32] 0 1 (by decide)),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨bk45.1.1.2.2.1,(zp true [31,41,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,18,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u78 Z288 78),(zb 42 3 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u78 Z288 78)⟩,⟨(R u90 Z1347 90),(R (zp true [7,37,55] [] 0 0 (by decide)) u8 8),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2066,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z2066,Z2066⟩,⟨(R Z2812 u23 23),(zp false [6,27,53] [] 0 0 (by decide)),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z512,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z512⟩,⟨Z1506,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1506,Z1506⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R Z2971 u26 26) u62 62),(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [26,47] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,23,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3244,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 24 0 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u87 Z1183 87),(R (zp true [7,14,28] [] 0 0 (by decide)) u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1965,(zp true [35,41,59] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2649,(zp false [5,23,57] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨(R u87 Z340 87),(zb 48 3 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),(R u87 Z340 87)⟩,⟨Z1383,(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z1383,Z1383⟩,⟨Z2089,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u80 80),Z2089,Z2089⟩,⟨Z2841,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨Z567,(R (zp true [11,19] [16] 1 0 (by decide)) u84 84),(zp false [39,51,54] [] 0 0 (by decide)),Z567⟩,⟨Z1579,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1579,Z1579⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [15,24,39] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z957 u23 23),(zp true [31,37] [32] 0 1 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1775,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1775,Z1775⟩,⟨Z2482,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2482,Z2482⟩,⟨Z3310,(zp false [17,23,27] [] 0 0 (by decide)),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 31 4 (by decide)),(zp false [20,27,33] [] 0 0 (by decide)),(R Z164 u8 8)⟩,⟨(R u87 Z1199 87),(R (R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u62 62) u84 84) u126 126),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1986,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1986,Z1986⟩,⟨Z2681,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z400 u80 80),(zb 55 0 (by decide)),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z400 u80 80)⟩,⟨Z1418,(zp true [11,26,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2870,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z615,(R (zp true [14,19] [16] 1 0 (by decide)) u84 84),Z615,Z615⟩,⟨Z1610,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1610,Z1610⟩,⟨bk45.1.2.2.1.1,(zp false [3,17,27] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3085,(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z3085,Z3085⟩⟩,⟨⟨Z997,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z997,Z997⟩,⟨bk107.1.1.2.2.2.2,(zp true [26,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3328,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 3 1 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.2.1⟩,⟨Z1002,(zp true [37,47] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨Z1843,(zp true [28,31,55] [] 0 0 (by decide)),Z1843,Z1843⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z176,(zb 33 2 (by decide)),(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z176⟩,⟨(R u22 Z1216 22),(R (zp true [7,26,41] [] 0 0 (by decide)) u8 8),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1992,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1992,Z1992⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,51,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z405 u80 80),(zb 57 0 (by decide)),(zp false [27,33,53] [] 0 0 (by decide)),(R Z405 u80 80)⟩,⟨Z1423,(zp true [11,31,37] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨Z2177,(zp false [18,23] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z2877,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [14,31] [32] 0 1 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u87 Z1615 87),(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3097,(R (R (zp false [15,30,33] [] 0 0 (by decide)) u16 16) u80 80),Z3097,Z3097⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 11 3 (by decide)),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.1.1⟩,⟨(R u22 Z1098 22),(zp true [47,59] [32] 0 1 (by decide)),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1880,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1880,Z1880⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 38 1 (by decide)),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.2.1.1⟩,⟨(R u90 Z1287 90),(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2048,(zp false [3,18] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R Z2783 u86 86),(zp false [6,17,51] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u78 Z492 78),(zb 62 0 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u78 Z492 78)⟩,⟨(R Z1464 u84 84),(zp true [11,55,59] [] 0 0 (by decide)),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk49.2.2.2.1.1,(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1658,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1658,Z1658⟩,⟨(R u109 Z2328 109),(zp false [3,20,51] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 18 3 (by decide)),(zp false [18,27,30] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R u22 Z1114 22),(R (zp true [7,11,28] [] 0 0 (by decide)) u8 8),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨bk109.1.1.2.1.2,(zp true [31,55,62] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.2.1.1,(zp false [5,20,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z318,(zb 44 4 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),Z318⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [7,38,55] [] 0 0 (by decide)) u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2078,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),Z2078,Z2078⟩,⟨Z2819,(zp false [6,30,53] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),bk107.1.1.1.2.1.1⟩,⟨(R Z1514 u94 94),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,5,17] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u90 Z2988 90),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u80 80),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [26,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1742,(zp true [26,28,31] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,27,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3262,(zp false [17,18,54] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 24 5 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u87 Z1188 87),(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1972,(zp true [35,55,59] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨Z2659,(zp false [5,27,51] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨(R u87 Z345 87),(zb 51 2 (by decide)),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),(R u87 Z345 87)⟩,⟨Z1393,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1393,Z1393⟩,⟨Z2094,(R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2094,Z2094⟩,⟨Z2850,(zp false [9,23,53] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z589,(zp true [11,35] [32] 0 1 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),Z589⟩,⟨Z1591,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1591,Z1591⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u87 Z979 87),(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1780,(zp true [26,37,59] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3315,(zp false [17,23,53] [] 0 0 (by decide)),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 3 5 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1006,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z1006,Z1006⟩,⟨Z1853,(zp true [28,35,41] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2522,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z185,(zb 34 4 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z185⟩,⟨(R u87 Z1236 87),(R (zp true [7,28,31] [] 0 0 (by decide)) u8 8),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z1996,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1996,Z1996⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 57 5 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u64 64),bk65.2.2.2.1.2.1⟩,⟨Z1433,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1433,Z1433⟩,⟨Z2202,(zp false [18,53] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2881,(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [14,55] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1621,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1621,Z1621⟩,⟨bk109.1.2.2.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3101,(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u80 80),Z3101,Z3101⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 14 1 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.1⟩,⟨(R u22 Z1102 22),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1884,(zp true [31,37,47] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.1.1.1.1,(zp false [5,17,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z244,(zb 39 4 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z244⟩,⟨Z1306,(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),Z1306,Z1306⟩,⟨Z2052,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u80 80),Z2052,Z2052⟩,⟨Z2787,(zp false [6,20,27] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u90 Z499 90),(zb 62 3 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u90 Z499 90)⟩,⟨Z1470,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1470,Z1470⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk113.2.2.2.2.2.2,(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1673 u94 94),(R (R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R Z3234 u64 64),(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 0 (by decide)),(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),bk65.1.2.2.2.1.1⟩,⟨(R u87 Z1176 87),(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1943,(zp true [35,37,47] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2626,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),Z2626,Z2626⟩⟩,⟨⟨Z330,(zb 47 2 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),Z330⟩,⟨Z1360,(R (zp true [7,41,62] [] 0 0 (by decide)) u8 8),Z1360,Z1360⟩,⟨Z2082,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u80 80),Z2082,Z2082⟩,⟨(R u87 Z2823 87),(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),bk107.1.1.2.1.1⟩,⟨Z1518,(zp true [14,26,62] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,6,17] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [28,59] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1756,(zp true [26,28,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨(R Z2456 u64 64),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3297,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 26 5 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u87 Z1192 87),(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1979,(zp true [35,59,62] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨Z2671,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z2671,Z2671⟩⟩,⟨⟨Z382,(zb 53 1 (by decide)),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z382⟩,⟨Z1407,(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),Z1407,Z1407⟩,⟨Z2098,(zp false [17,23] [40] 1 0 (by decide)),Z2098,Z2098⟩,⟨Z2859,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),Z2859,Z2859⟩⟩,⟨⟨Z599,(zp true [11,55] [32] 0 1 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z599⟩,⟨(R u87 Z1603 87),(zp true [14,55,59] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3052,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨Z990,(zp true [35,38] [32] 0 1 (by decide)),Z990,Z990⟩,⟨bk43.1.1.2.1.2.2,(zp true [26,41,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3321,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 6 4 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1015,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z1015,Z1015⟩,⟨Z1861,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1861,Z1861⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R Z191 u84 84),(zb 35 2 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨Z1254,(R (zp true [7,28,62] [] 0 0 (by decide)) u8 8),Z1254,Z1254⟩,⟨Z2017,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z2017,Z2017⟩,⟨Z2734,(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z463,(zb 59 2 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z463⟩,⟨(R u90 Z1443 90),(zp true [11,35,47] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2206,(zp false [20,53] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z2885,(R (R (zp false [15,18,24] [] 0 0 (by decide)) u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1630,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1630,Z1630⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3105,(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 17 0 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R u22 Z1106 22),(R (R (zp true [55,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1888,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1888,Z1888⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,18,23] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z282 78),(zb 42 0 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u78 Z282 78)⟩,⟨(R u90 Z1341 90),(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2060,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z2060,Z2060⟩,⟨(R Z2809 u23 23),(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [62] [16,32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R u78 Z503 78)⟩,⟨Z1477,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1477,Z1477⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2960,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),Z2960,Z2960⟩⟩,⟨⟨Z750,(zp true [26,35] [16] 1 0 (by decide)),Z750,Z750⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk109.2.1.2.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3239,(zp false [17,18,20] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 20 5 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨(R u87 Z1180 87),(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1959,(zp true [35,38,55] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2646,(zp false [5,23,39] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨(R u87 Z334 87),(zb 47 5 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),(R u87 Z334 87)⟩,⟨Z1371,(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z1371,Z1371⟩,⟨Z2086,(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u80 80),Z2086,Z2086⟩,⟨(R u87 Z2833 87),(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u62 62) u126 126),(zp false [33,53,54] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1575,(zp true [14,28,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,6,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1772,(zp true [26,31,41] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3307,(zp false [17,20,53] [] 0 0 (by decide)),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z156,(zb 31 0 (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z156⟩,⟨(R u87 Z1196 87),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u84 84),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1983,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1983,Z1983⟩,⟨(R Z2678 u84 84),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z392,(m.conC 3 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z392⟩,⟨Z1411,(zp true [11,26,31] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2867,(R (zp false [9,53,63] [] 0 0 (by decide)) u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [11,61] [32] 0 0 (by decide)) u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u87 Z1607 87),(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk45.1.2.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3075 u64 64),(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z994,(zp true [35,59] [16] 1 0 (by decide)),Z994,Z994⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,47,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3325,(zp false [17,27,51] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 9 4 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u87 Z1083 87),(zp true [41,59] [32] 0 1 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1869,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1869,Z1869⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 37 0 (by decide)),(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),bk1.2.2.1.2.2.2⟩,⟨(R Z1279 u26 26),(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2043,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2043,Z2043⟩,⟨Z2763,(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2763,Z2763⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zb 59 5 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1451 90),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2889,(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z715 78),(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,20,24] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 17 5 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R u22 Z1110 22),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨bk45.1.1.2.2.2.2,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.1,(zp false [5,20,23] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u78 Z291 78),(zb 42 4 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u78 Z291 78)⟩,⟨(R u90 Z1348 90),(R (zp true [7,37,59] [] 0 0 (by decide)) u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2072 u8 8),(R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u80 80),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2815,(R (zp false [6,27,63] [] 0 0 (by decide)) u64 64),Z2815,Z2815⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u84 84),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),bk43.1.1.1.1.1⟩,⟨Z1507,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1507,Z1507⟩,⟨bk107.2.1.1.2.1.1,(zp false [53,57] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [26,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3246,(zp false [17,18,30] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 24 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk1.2.1.1.2.2.1⟩,⟨(R u87 Z1184 87),(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1966,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1966,Z1966⟩,⟨Z2650,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),Z2650,Z2650⟩⟩,⟨⟨Z341,(zb 48 4 (by decide)),(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z341⟩,⟨Z1384,(zp true [11,14,26] [] 0 0 (by decide)),Z1384,Z1384⟩,⟨Z2090,(R (R (zp false [15,51] [46] 0 1 (by decide)) u16 16) u80 80),Z2090,Z2090⟩,⟨Z2843,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z2843,Z2843⟩⟩,⟨⟨Z579,(R (zp true [11,19] [32] 0 1 (by decide)) u84 84),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z579⟩,⟨Z1582,(zp true [14,31,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [15,24,51] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z958 u23 23),(zp true [31,41] [32] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1776,(zp true [26,31,62] [] 0 0 (by decide)),Z1776,Z1776⟩,⟨(R Z2483 u80 80),(zp false [3,30,51] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3311 u126 126),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 31 5 (by decide)),(zp false [20,27,39] [] 0 0 (by decide)),(R Z166 u8 8)⟩,⟨(R u87 Z1200 87),(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u84 84),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1988,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1988,Z1988⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z401 u80 80),(zb 55 2 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),(R Z401 u80 80)⟩,⟨Z1419,(zp true [11,28,31] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2873,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨(R Z616 u80 80),(zp true [14,26] [16] 1 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1611,(R (R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1611,Z1611⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3087,(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z3087,Z3087⟩⟩,⟨⟨Z998,(zp true [35,62] [32] 0 1 (by decide)),Z998,Z998⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3335,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 3 2 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1003,(zp true [37,55] [32] 0 1 (by decide)),Z1003,Z1003⟩,⟨Z1847,(zp true [28,31,59] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z178,(zb 33 3 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z178⟩,⟨Z1219,(R (zp true [7,26,55] [] 0 0 (by decide)) u8 8),Z1219,Z1219⟩,⟨Z1993,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1993,Z1993⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 57 1 (by decide)),(zp false [27,33,54] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1430,(zp true [11,31,41] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨Z2178,(zp false [18,27] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z2878,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u87 Z1616 87),(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2312 45),(zp false [3,17,54] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3098,(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u80 80),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 11 4 (by decide)),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),(R u65 Z34 65)⟩,⟨(R u22 Z1099 22),(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1881,(zp true [31,35,38] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 38 2 (by decide)),(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),bk65.2.2.1.2.2.2⟩,⟨Z1292,(R (zp true [7,35,37] [] 0 0 (by decide)) u8 8),Z1292,Z1292⟩,⟨Z2049,(zp false [3,23] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R (R Z2784 u86 86) u126 126),(zp false [6,17,53] [] 0 0 (by decide)),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u78 Z496 78),(m.conC 6 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u78 Z496 78)⟩,⟨Z1466,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1466,Z1466⟩,⟨bk43.2.1.1.2.1.2,(zp false [24,53] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1660,(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1660,Z1660⟩,⟨Z2329,(zp false [3,20,53] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨(R Z3153 u126 126),(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 18 4 (by decide)),(zp false [18,27,39] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R u22 Z1115 22),(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(m.conC 4 (by decide)),(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),(R (R Z323 u8 8) u23 23)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2079,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),Z2079,Z2079⟩,⟨(R u87 Z2820 87),(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),(zp false [30,39,53] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨(R Z1515 u94 94),(zp true [14,26,38] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2241 107),(zp false [3,5,27] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2992 90),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [28,35] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1743,(zp true [26,28,35] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,27,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3263,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 26 0 (by decide)),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.1.2.1⟩,⟨(R u87 Z1189 87),(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u84 84),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1973,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1973,Z1973⟩,⟨Z2660,(zp false [5,27,53] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z346 87),(zb 51 3 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u87 Z346 87)⟩,⟨Z1394,(zp true [11,14,62] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2095,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u80 80),Z2095,Z2095⟩,⟨Z2852,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R Z590 u16 16),(zp true [11,37] [32] 0 1 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),(R Z590 u16 16)⟩,⟨Z1599,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1599,Z1599⟩,⟨bk107.2.1.2.2.2.1,(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u87 Z980 87),(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1781,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1781,Z1781⟩,⟨bk49.1.1.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R Z3316 u126 126),(zp false [17,23,54] [] 0 0 (by decide)),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 5 1 (by decide)),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.1⟩,⟨Z1007,(zp true [37,62] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z1856,(zp true [28,35,59] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 34 5 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z188 u84 84)⟩,⟨(R u87 Z1237 87),(R (zp true [7,28,35] [] 0 0 (by decide)) u8 8),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2006,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z2006,Z2006⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(m.conC 2 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨(R Z1435 u26 26),(zp true [11,31,62] [] 0 0 (by decide)),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2203,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),Z2203,Z2203⟩,⟨Z2882,(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [14,59] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1625,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1625,Z1625⟩,⟨bk109.2.1.1.1.1,(zp false [3,18,23] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3102,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z3102,Z3102⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 14 2 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u22 Z1103 22),(zp true [47,62] [32] 0 1 (by decide)),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1885,(zp true [31,37,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z247,(zb 41 0 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),Z247⟩,⟨(R u90 Z1335 90),(R (zp true [7,35,55] [] 0 0 (by decide)) u8 8),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2054,(zp false [5,17] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2795,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2795,Z2795⟩⟩,⟨⟨Z500,(zb 62 4 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z500⟩,⟨Z1471,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1471,Z1471⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2942,(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z747 u16 16),(zp true [26,28] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk109.2.2.1.1.1,(zp false [3,23,27] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R Z3235 u64 64),(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 2 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨(R u87 Z1177 87),(R (zp true [7,11,55] [] 0 0 (by decide)) u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1944,(zp true [35,37,55] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨Z2628,(zp false [5,23,27] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z331,(zb 47 3 (by decide)),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z331⟩,⟨Z1361,(R (zp true [7,47,55] [] 0 0 (by decide)) u8 8),Z1361,Z1361⟩,⟨Z2083,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80),Z2083,Z2083⟩,⟨(R u87 Z2828 87),(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,55] [32] 0 1 (by decide)) u8 8),(zp false [33,39,53] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨(R u22 Z1521 22),(zp true [14,28,31] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,6,18] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [28,61] [16] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1768,(zp true [26,31,35] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R Z2457 u16 16),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3298,(zp false [17,20,30] [] 0 0 (by decide)),Z3298,Z3298⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 27 0 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u87 Z1193 87),(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1980,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1980,Z1980⟩,⟨Z2675,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2675,Z2675⟩⟩,⟨⟨Z383,(zb 54 0 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z383⟩,⟨Z1408,(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),Z1408,Z1408⟩,⟨Z2099,(zp false [17,23] [46] 0 1 (by decide)),Z2099,Z2099⟩,⟨(R Z2864 u64 64),(zp false [9,33,51] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z605,(zp true [11,59] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1604,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1604,Z1604⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3067,(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u80 80),Z3067,Z3067⟩⟩,⟨⟨Z991,(zp true [35,41] [32] 0 1 (by decide)),Z991,Z991⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3322,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 6 5 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u22 Z1051 22),(zp true [41,47] [16] 1 0 (by decide)),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1862,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1862,Z1862⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z192 u84 84),(zb 35 3 (by decide)),(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),(R Z192 u84 84)⟩,⟨(R Z1275 u26 26),(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2018,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2018,Z2018⟩,⟨(R u22 Z2744 22),(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u80 80),(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨Z474,(m.conC 8 (by decide)),(R (zp false [27,54,63] [] 0 0 (by decide)) u64 64),Z474⟩,⟨Z1445,(zp true [11,35,59] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,54] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2886,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [14,62] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1636,(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1636,Z1636⟩,⟨bk109.2.1.1.1.2,(zp false [3,18,54] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk45.2.2.2.2.2.2,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 1 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨(R u22 Z1107 22),(zp true [55,62] [32] 0 1 (by decide)),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1889,(zp true [31,38,62] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk49.2.1.2.1.1,(zp false [5,18,27] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u78 Z284 78),(zb 42 1 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u78 Z284 78)⟩,⟨(R u90 Z1342 90),(R (zp true [7,37,38] [] 0 0 (by decide)) u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2061,(zp false [6,17] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨(R Z2810 u23 23),(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1503,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1503,Z1503⟩,⟨bk107.1.2.2.1.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [26,35] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1678,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1678,Z1678⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,23,51] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3241,(zp false [17,18,23] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 21 1 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨(R u87 Z1181 87),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1962,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1962,Z1962⟩,⟨Z2647,(zp false [5,23,51] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z335,(zb 48 0 (by decide)),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),Z335⟩,⟨Z1381,(R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),Z1381,Z1381⟩,⟨Z2087,(R (R (zp false [15,39] [40] 0 0 (by decide)) u16 16) u80 80),Z2087,Z2087⟩,⟨Z2834,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨Z559,(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z559⟩,⟨Z1576,(zp true [14,31,38] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,9,20] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk43.2.2.1.2.2.1,(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R u90 Z929 90),(zp true [28,62] [32] 0 1 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1773,(zp true [26,31,55] [] 0 0 (by decide)),Z1773,Z1773⟩,⟨Z2475,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2475,Z2475⟩,⟨Z3308,(zp false [17,20,54] [] 0 0 (by decide)),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z161,(zb 31 2 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),Z161⟩,⟨(R u87 Z1197 87),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1984,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1984,Z1984⟩,⟨(R Z2679 u84 84),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z395,(zb 54 4 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z395⟩,⟨Z1412,(zp true [11,26,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2868,(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1608,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Z1608,Z1608⟩,⟨bk45.2.1.1.1.1,(zp false [3,17,23] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3077 u64 64),(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z995,(zp true [35,59] [32] 0 1 (by decide)),Z995,Z995⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,6,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3326,(zp false [17,27,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 0 (by decide)),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.2.1⟩,⟨(R Z1093 u86 86),(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1870,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1870,Z1870⟩,⟨bk113.1.2.2.1.1,(zp false [5,17,23] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 37 1 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨(R u90 Z1281 90),(R (zp true [7,31,55] [] 0 0 (by decide)) u8 8),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2044,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2044,Z2044⟩,⟨Z2772,(zp false [6,17,18] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z486 78),(m.conC 0 (by decide)),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),(R u78 Z486 78)⟩,⟨(R u90 Z1452 90),(zp true [11,41,47] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.1.2.2.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z2890,(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨bk109.1.2.1.2.1,(zp false [3,20,27] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 0 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u22 Z1111 22),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨bk45.1.2.1.1.1,(zp true [31,47,62] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,20,27] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z296 u86 86),(zb 42 5 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R Z296 u86 86)⟩,⟨(R u90 Z1349 90),(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u62 62) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2073 u8 8),(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2816,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z2816,Z2816⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u84 84),(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),bk43.1.1.1.1.2.2⟩,⟨Z1509,(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1509,Z1509⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u90 Z2976 90),(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z776,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z776,Z776⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3258,(zp false [17,18,39] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 24 2 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨(R u87 Z1185 87),(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1967,(zp true [35,41,62] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨Z2651,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z342 87),(zb 48 5 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),(R u87 Z342 87)⟩,⟨Z1385,(zp true [11,14,31] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2091,(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u80 80),Z2091,Z2091⟩,⟨Z2844,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z586 u16 16),(zp true [11,26] [16] 1 0 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),(R Z586 u16 16)⟩,⟨Z1584,(zp true [14,35,55] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [3,15,18] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z959 u23 23),(zp true [31,47] [16] 1 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1777,(zp true [26,35,59] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨(R Z2484 u80 80),(zp false [3,30,53] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R Z3312 u126 126),(zp false [17,23,30] [] 0 0 (by decide)),(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(m.conC 11 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),(R Z167 u8 8)⟩,⟨Z1201,(R (zp true [7,26,28] [] 0 0 (by decide)) u8 8),Z1201,Z1201⟩,⟨Z1989,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1989,Z1989⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,33,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z402,(zb 55 3 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),Z402⟩,⟨Z1420,(zp true [11,28,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2155,(zp false [17,54] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨Z2874,(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2874,Z2874⟩⟩,⟨⟨(R Z617 u80 80),(zp true [14,26] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u87 Z1612 87),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,17,30] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3089,(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z3089,Z3089⟩⟩,⟨⟨Z999,(zp true [37,38] [32] 0 1 (by decide)),Z999,Z999⟩,⟨bk107.1.2.1.1.1,(zp true [28,31,38] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.1.1,(zp false [5,9,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3337,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
