import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s16306 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14966833214) (lf 90119) (lf 90119)) (lf 130304007577741) (lf 6510321749) (lf 3440961)) (node (node (lf 7453250302387237781643) (lf 8707628891700623392780) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 35738356211743) (lf 15369543845) (lf 3441023)) (node (node (lf 97317584773257) (lf 936845490254381104) (lf 97317584773257) (lf 97317584773257)) (lf 121510062301325) (lf 62129856946225) (lf 12482723868)) (node (node (lf 352291) (lf 8707908134668730171440) (lf 352291) (lf 352291)) (lf 102762974726248130400632852) (lf 14020088513050675347548) (lf 17046683712))) (node (node (node (lf 872488965) (lf 1044923083607834632) (lf 872488965) (lf 872488965)) (lf 1466419) (lf 778271) (lf 3359055)) (node (node (lf 112711552835717) (lf 127552744914956) (lf 112711552835717) (lf 112711552835717)) (lf 1613893) (lf 16175145191) (lf 102265520652346)) (node (node (lf 46731190542357) (lf 1071984265401319528) (lf 46731190542357) (lf 46731190542357)) (lf 131405666967695) (lf 132507192074417) (lf 102262903357468)) (node (node (lf 11879637129) (lf 114362363281476) (lf 11879637129) (lf 11879637129)) (lf 103367511432038938879508502) (lf 3318163) (lf 8322023478))) (node (node (node (lf 11074183301) (lf 8560145008904202862600) (lf 11074183301) (lf 11074183301)) (lf 11437512784544503578646) (lf 1013431976714764448) (lf 3375457)) (node (node (lf 113810124955783) (lf 7674638246268285353998) (lf 113810124955783) (lf 113810124955783)) (lf 4765294601) (lf 68727060930605) (lf 1143993478646038544)) (node (node (lf 2080595987) (lf 96768029491236) (lf 2080595987) (lf 2080595987)) (lf 7583965261) (lf 16846315699) (lf 1080987063388209180)) (node (node (lf 102815948431499) (lf 130857722298476) (lf 102815948431499) (lf 102815948431499)) (lf 794713) (lf 3424537) (lf 1080987063388209216))) (node (node (node (lf 1677860873) (lf 792721504743063564) (lf 1677860873) (lf 1677860873)) (lf 9224227823600260169882) (lf 1990851) (lf 3252619)) (node (node (lf 44533509398537) (lf 747687708834709540) (lf 44533509398537) (lf 44533509398537)) (lf 13893197963) (lf 1957999) (lf 113254932676632)) (node (node (lf 88521357582479) (lf 104465013653546) (lf 88521357582479) (lf 88521357582479)) (lf 123709085556881) (lf 1693419988264583272) (lf 11543248940)) (node (lf 3288703013) (lf 104576584825608356753915930) (lf 3326245) (lf 116011631378500)))) (node (node (node (node (lf 1138821) (lf 6493884492663606050824) (lf 1138821) (lf 1138821)) (lf 1062946280693907596) (lf 6241820749) (lf 3260741)) (node (node (lf 42334217674763) (lf 7231916387398939181068) (lf 42334217674763) (lf 42334217674763)) (lf 69823216705567) (lf 16040927463) (lf 1335324)) (node (node (lf 7674566190327676371080) (lf 11812470832) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 130305886822541) (lf 62129722695761) (lf 14227767324)) (node (node (lf 1400995) (lf 129754184122416) (lf 1400995) (lf 1400995)) (lf 134704470204565) (lf 14093884496544365527102) (lf 139651667968076))) (node (node (node (lf 2483134469) (lf 6272631650169745866760) (lf 2483134469) (lf 2483134469)) (lf 133603213598867) (lf 1826975) (lf 3490127)) (node (node (lf 918828891648401546) (lf 81373390077966) (lf 918828891648401546) (lf 918828891648401546)) (lf 117111747289221) (lf 7449960491) (lf 116553870237760)) (node (node (lf 116558232961156) (lf 15839002732) (lf 116558232961156) (lf 116558232961156)) (lf 8191291231262545068174) (lf 132506789224625) (lf 8053587996)) (node (node (lf 11879620745) (lf 130855037943876) (lf 11879620745) (lf 11879620745)) (lf 2023641) (lf 3178765) (lf 954865381221597242))) (node (node (node (lf 1105927) (lf 127552476479496) (lf 1105927) (lf 1105927)) (lf 4228341811) (lf 106994141370981130044981282) (lf 3490145)) (node (node (lf 927828394321764486) (lf 107761669537806) (lf 927828394321764486) (lf 927828394321764486)) (lf 7046995977) (lf 132507057873069) (lf 112155286536216)) (node (node (lf 12550660251) (lf 8781587017975575740452) (lf 12550660251) (lf 12550660251)) (lf 62127843418129) (lf 68727597867109) (lf 10603642910)) (node (lf 1053936882281627786) (lf 729113) (lf 3391773) (lf 139646433427520))) (node (node (node (lf 1138699) (lf 1062937482385784844) (lf 1138699) (lf 1138699)) (lf 3959791645) (lf 7047258149) (lf 3449251)) (node (node (lf 88520417992845) (lf 936838893184614436) (lf 88520417992845) (lf 88520417992845)) (lf 100344237589254090412032012) (lf 132507192090831) (lf 139646432968728)) (node (node (lf 8191210140627843104918) (lf 129753781469226) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1080987069898670224) (lf 1693419988130267224) (lf 1015862)) (node (lf 59926672416781) (lf 1810587) (lf 3326247) (lf 1310803)))) (node (node (node (node (lf 1204359) (lf 6051171642093026263048) (lf 1204359) (lf 1204359)) (lf 62126769446957) (lf 6241755165) (lf 3408201)) (node (node (lf 80999653353768227677749252) (lf 9002803818478277361676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 17047216314) (lf 16040911047) (lf 10939269148)) (node (node (lf 7674638256168252833928) (lf 1062957274937262148) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707854109071898132620) (lf 13577312605488510992464) (lf 1015836)) (node (node (lf 10773348923200854310916) (lf 127555295051826) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 9002984002601856041108) (lf 1148555360443547838) (lf 16107143280))) (node (node (node (lf 4630814725) (lf 90169080578056) (lf 4630814725) (lf 4630814725)) (lf 2007219) (lf 1585320401457348696) (lf 3473749)) (node (node (lf 43432789811215) (lf 882793497424855054) (lf 43432789811215) (lf 43432789811215)) (lf 1026932878448541828) (lf 16846282987) (lf 79168461307920)) (node (node (lf 10671546515) (lf 7674611236765148987428) (lf 10671546515) (lf 10671546515)) (lf 1712209) (lf 1085498367919390896) (lf 1008918473160097820)) (node (node (lf 15637717129) (lf 8781713142954398154832) (lf 15637717129) (lf 15637717129)) (lf 1630359) (lf 3375377) (lf 1008918473160097856))) (node (node (node (lf 9597689991) (lf 720654015100207116) (lf 9597689991) (lf 9597689991)) (lf 105015911211163) (lf 1876163) (lf 3244397)) (node (node (lf 26939175854093) (lf 134149948997646) (lf 26939175854093) (lf 26939175854093)) (lf 12101532535098593296392) (lf 132507057627309) (lf 8321728536)) (node (node (lf 1946378253) (lf 129753378816036) (lf 1946378253) (lf 1946378253)) (lf 62128917192721) (lf 2023543) (lf 139648580960286)) (node (lf 26941055131685) (lf 1007709) (lf 3440927) (lf 14161084424))) (node (node (node (lf 9597722763) (lf 7231862344203410636812) (lf 9597722763) (lf 9597722763)) (lf 8389140525) (lf 6778560549) (lf 3187075)) (node (node (lf 97317584773263) (lf 11141382182) (lf 97317584773263) (lf 97317584773263)) (lf 130306155323595) (lf 1144046262788374758) (lf 918821190502694940)) (node (node (lf 123705863954577) (lf 7674728336952530599984) (lf 123705863954577) (lf 123705863954577)) (lf 1745107) (lf 8523833459) (lf 12483264570)) (node (lf 7315234829) (lf 1728715) (lf 3195187) (lf 950356289404665892)))) (node (node (node (node (lf 1335435) (lf 738678308946083848) (lf 1335435) (lf 1335435)) (lf 11879686289) (lf 14832804045) (lf 3539273)) (node (node (lf 112711552835723) (lf 107761535320076) (lf 112711552835723) (lf 112711552835723)) (lf 565315) (lf 1908841) (lf 1597504)) (node (node (lf 7748434236364146507923) (lf 1071971071261786192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100949364644900102929465414) (lf 132507192107241) (lf 116553870131228)) (node (node (lf 15369347237) (lf 8560226103384309628990) (lf 15369347237) (lf 15369347237)) (lf 974931) (lf 3162371) (lf 112155286831158))) (node (node (node (lf 13221568645) (lf 8560081958509419560968) (lf 13221568645) (lf 13221568645)) (lf 2007205) (lf 123709890896033) (lf 3490135)) (node (node (lf 87420906365063) (lf 7231862345302922264590) (lf 87420906365063) (lf 87420906365063)) (lf 15503843527) (lf 15772246187) (lf 9664200720)) (node (node (lf 1261056275853262868) (lf 7231916400593078714404) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 7583965263) (lf 16577896691) (lf 1080977167783411740)) (node (node (lf 1908873) (lf 8781713156148537688168) (lf 1908873) (lf 1908873)) (lf 6510288981) (lf 3277077) (lf 954876376337989696))) (node (node (node (lf 11208417415) (lf 81373255860236) (lf 11208417415) (lf 11208417415)) (lf 1126004372998078634) (lf 1892547) (lf 3441009)) (node (node (lf 44533509398543) (lf 96766955749396) (lf 44533509398543) (lf 44533509398543)) (lf 13893214411) (lf 8855504637150434525356) (lf 4295409688)) (node (node (lf 10551960965571011592206) (lf 8707655929791062081578) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 132506252353743) (lf 17114783987) (lf 86869472182302)) (node (lf 24741897609229) (lf 679963) (lf 3178789) (lf 14161133582))) (node (node (node (lf 11476787339) (lf 90169349013516) (lf 11476787339) (lf 11476787339)) (lf 1564735) (lf 16443613413) (lf 3441021)) (node (node (lf 114908697043081) (lf 1044928582776586282) (lf 114908697043081) (lf 114908697043081)) (lf 121510062301381) (lf 1144045712696983758) (lf 86869740339228)) (node (node (lf 123156108132496) (lf 8707800048277673082928) (lf 123156108132496) (lf 123156108132496)) (lf 1744981) (lf 17114816699) (lf 15033172032)) (node (lf 95119232770189) (lf 1663131) (lf 3506487) (lf 14966620196))))) (node (node (node (node (node (lf 155659) (lf 5239505895649074839560) (lf 155659) (lf 155659)) (lf 130303739076749) (lf 6510321741) (lf 3506497)) (node (node (lf 1155085) (lf 9002776796880513089548) (lf 1155085) (lf 1155085)) (lf 69823350956087) (lf 9003074085041038983332) (lf 3473791)) (node (node (lf 114909770817673) (lf 1044931881311469616) (lf 114909770817673) (lf 114909770817673)) (lf 130306155323533) (lf 62129856913489) (lf 524316)) (node (node (lf 417827) (lf 8781695110963702595632) (lf 417827) (lf 417827)) (lf 121510599237829) (lf 2089087) (lf 116561923440716))) (node (node (node (lf 1409359877) (lf 1062937482117349384) (lf 1409359877) (lf 1409359877)) (lf 11289920815357025861650) (lf 1843423) (lf 3408207)) (node (node (lf 774698310208405636) (lf 129751768203276) (lf 774698310208405636) (lf 774698310208405636)) (lf 5704884293) (lf 16175145189) (lf 102259078201402)) (node (node (lf 10182981046450943836164) (lf 1099005863165591656) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 131405532717199) (lf 132507057856721) (lf 112155286831132)) (node (node (lf 15637815463) (lf 8707908145663846449220) (lf 15637815463) (lf 15637815463)) (lf 1777875) (lf 3326211) (lf 139646432968758))) (node (node (node (lf 13221666949) (lf 104462731952136) (lf 13221666949) (lf 13221666949)) (lf 11437512780695877238806) (lf 1013431976714698912) (lf 3408225)) (node (node (lf 711647915559436422) (lf 8560081961807954444302) (lf 711647915559436422) (lf 711647915559436422)) (lf 7047012361) (lf 68726792233005) (lf 229400)) (node (node (lf 3959676955) (lf 104464611000356) (lf 3959676955) (lf 3959676955)) (lf 5436448785) (lf 9224480056519836713138) (lf 123153624596508)) (node (node (lf 129205167038635) (lf 134156257230956) (lf 129205167038635) (lf 129205167038635)) (lf 8120967257) (lf 3473689) (lf 123153624596544))) (node (node (node (lf 9731907719) (lf 882793497290637324) (lf 9731907719) (lf 9731907719)) (lf 4362559533) (lf 1990819) (lf 3375481)) (node (node (lf 10035389073414974177288) (lf 765702107344224292) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 8634004080183119200394) (lf 69826572574799) (lf 116553870213144)) (node (node (lf 105014166282391) (lf 107763548586026) (lf 105014166282391) (lf 105014166282391)) (lf 132505178579089) (lf 1693419988264583256) (lf 11543740460)) (node (lf 26941055082509) (lf 1810643) (lf 3162407) (lf 127557510103144)))) (node (node (node (node (lf 1204357) (lf 7231754255613330292744) (lf 1204357) (lf 1204357)) (lf 1062944631225090188) (lf 8389369941) (lf 3293509)) (node (node (lf 42333143965709) (lf 7674638245168773726220) (lf 42333143965709) (lf 42333143965709)) (lf 69823216672799) (lf 16577798375) (lf 1597468)) (node (node (lf 7674638247921714299016) (lf 1044939577892864062) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8707854109071898132676) (lf 62129722695729) (lf 15033171996)) (node (node (lf 1466531) (lf 130853695766576) (lf 1466531) (lf 1466531)) (lf 9003002018649834406084) (lf 14093884494345342271550) (lf 13825441870))) (node (node (node (lf 4630618117) (lf 6493992579054663139336) (lf 4630618117) (lf 4630618117)) (lf 1089973376418857106) (lf 1843297) (lf 3375445)) (node (node (lf 918828891447050372) (lf 738678309348737038) (lf 918828891447050372) (lf 918828891447050372)) (lf 125907840311429) (lf 16040960235) (lf 10939760704)) (node (node (lf 2080579607) (lf 15973220462) (lf 2080579607) (lf 2080579607)) (lf 8781650092566125297806) (lf 1085498367919587536) (lf 8322023452)) (node (node (lf 15637815461) (lf 8707908152260916215888) (lf 15637815461) (lf 15637815461)) (lf 1777815) (lf 3244301) (lf 102262903406650))) (node (node (node (lf 1006706695) (lf 129751499767816) (lf 1006706695) (lf 1006706695)) (lf 4228341803) (lf 1892581) (lf 3514795)) (node (node (lf 927828394254614662) (lf 114358739402766) (lf 927828394254614662) (lf 927828394254614662)) (lf 7047094281) (lf 130307900154029) (lf 113254932381720)) (node (node (lf 12550627475) (lf 114360215797796) (lf 12550627475) (lf 12550627475)) (lf 7584096337) (lf 68727597867093) (lf 102265185058846)) (node (lf 8633913990596238000266) (lf 8120901657) (lf 3440925) (lf 139646433460288))) (node (node (node (lf 1006739467) (lf 10738565132) (lf 1006739467) (lf 1006739467)) (lf 8389091373) (lf 7315693605) (lf 3473785)) (node (node (lf 114908697059469) (lf 1044925284241702948) (lf 114908697059469) (lf 114908697059469)) (lf 100344827885064449117683724) (lf 140203907735783) (lf 139646433460248)) (node (node (lf 8191210140627843104910) (lf 134151828045866) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1080987069898653840) (lf 2056315) (lf 17046683702)) (node (lf 3020201997) (lf 1827019) (lf 3162411) (lf 1728672)))) (node (node (node (node (lf 1335431) (lf 6272532570977943535624) (lf 1335431) (lf 1335431)) (lf 62126769446929) (lf 8389369885) (lf 3424585)) (node (node (lf 81000834017453136196747268) (lf 96766418878476) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 17047216286) (lf 16040911015) (lf 4496818204)) (node (node (lf 3422724115) (lf 13154648132) (lf 3422724115) (lf 3422724115)) (lf 8707854107422429315212) (lf 13577312605488510795824) (lf 17046683676)) (node (node (lf 1417381) (lf 7674728344649111994430) (lf 1417381) (lf 1417381)) (lf 9003002017000365523092) (lf 1148555359906676926) (lf 1015928))) (node (node (node (lf 9463472261) (lf 6494019600652427411464) (lf 9463472261) (lf 9463472261)) (lf 12013838485) (lf 1585320401457348688) (lf 3539285)) (node (node (lf 9961593089371192508422) (lf 936836692953399310) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1026937276495052932) (lf 16040943819) (lf 79169132396560)) (node (node (lf 10671546503) (lf 8560054952304818077732) (lf 10671546503) (lf 10671546503)) (lf 5436465229) (lf 1085498367650955440) (lf 1080976068271767580)) (node (node (lf 1450121) (lf 129756331606096) (lf 1450121) (lf 1450121)) (lf 2023575) (lf 3440913) (lf 1080976068271767616))) (node (node (node (lf 11208302727) (lf 6493893502061884063756) (lf 11208302727) (lf 11208302727)) (lf 138001528610987) (lf 1876131) (lf 3285391)) (node (node (lf 44531361898509) (lf 10738630676) (lf 44531361898509) (lf 44531361898509)) (lf 12101532535098593280008) (lf 130307497500845) (lf 139646432673816)) (node (node (lf 1946329101) (lf 7010555475006696325162) (lf 1946329101) (lf 1946329101)) (lf 123709085573325) (lf 8523817079) (lf 918821190502973470)) (node (lf 3288703019) (lf 761883) (lf 3473695) (lf 116009215295500))) (node (node (node (lf 10403029131) (lf 7674584201973245181964) (lf 10403029131) (lf 10403029131)) (lf 8389140509) (lf 15906709733) (lf 3219847)) (node (node (lf 114909770817679) (lf 792727003643379754) (lf 114909770817679) (lf 114909770817679)) (lf 130305886871749) (lf 1080995317913796814) (lf 927828389891653660)) (node (node (lf 10805821584) (lf 8560172052492199690288) (lf 10805821584) (lf 10805821584)) (lf 1728707) (lf 8523833403) (lf 13690830912)) (node (lf 97318390292645) (lf 2056403) (lf 3227955) (lf 936838888017231908)))) (node (node (node (node (lf 1597579) (lf 765699906710355976) (lf 1597579) (lf 1597579)) (lf 16174686381) (lf 794719) (lf 3391821)) (node (node (lf 95117487743109) (lf 8781587004781436207116) (lf 95117487743109) (lf 95117487743109)) (lf 1614019) (lf 8121032807) (lf 1335420)) (node (node (lf 1220629) (lf 1098992669026058320) (lf 1220629) (lf 1220629)) (lf 100948774286038799349235726) (lf 132507192107217) (lf 131948911968284)) (node (node (lf 1368103) (lf 114361960628286) (lf 1368103) (lf 1368103)) (lf 974919) (lf 3252619) (lf 113254932676662))) (node (node (node (lf 10000375941) (lf 96766150443016) (lf 10000375941) (lf 10000375941)) (lf 2007189) (lf 123709622460577) (lf 3391835)) (node (node (lf 113809185431687) (lf 7674584203072756809742) (lf 113809185431687) (lf 113809185431687)) (lf 13893165191) (lf 1941613) (lf 9664692240)) (node (node (lf 1261056275853262856) (lf 7674638258362913259556) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 5436465169) (lf 16846332147) (lf 113258019799068)) (node (node (lf 1044931881714614408) (lf 129757942218856) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 729173) (lf 3293461) (lf 1008919572671742016))) (node (node (node (lf 13356032135) (lf 738678309214519308) (lf 13356032135) (lf 13356032135)) (lf 1126004372998078618) (lf 1990891) (lf 3457393)) (node (node (lf 26939175837705) (lf 107762072190996) (lf 26939175837705) (lf 26939175837705)) (lf 15772262603) (lf 1080994218401956012) (lf 8321941528)) (node (node (lf 10551960982613777399830) (lf 9002803834970951778346) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 123709085573265) (lf 17114783975) (lf 86869740617758)) (node (lf 59926403964965) (lf 1007691) (lf 3227941) (lf 116009483894820))) (node (node (node (lf 13624270987) (lf 91268860657676) (lf 13624270987) (lf 13624270987)) (lf 35738356244535) (lf 15906676933) (lf 3359103)) (node (node (lf 97317584773261) (lf 1062942981286101034) (lf 97317584773261) (lf 97317584773261)) (lf 130306155323589) (lf 1974385) (lf 1144001175226662940)) (node (node (lf 15033704592) (lf 8781587024572645507120) (lf 15033704592) (lf 15033704592)) (lf 64327135043605) (lf 16846315707) (lf 16107044928)) (node (lf 130303739125925) (lf 2056347) (lf 3244349) (lf 14161362986))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 720652915320127496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 792728653582860428) (lf 8389402717) (lf 3522881)) (node (node (lf 24740957888523) (lf 93467883945996) (lf 24740957888523) (lf 24740957888523)) (lf 69823350956063) (lf 7047274535) (lf 3506559)) (node (node (lf 114910844690577) (lf 1062946279820984368) (lf 114910844690577) (lf 114910844690577)) (lf 130306960629957) (lf 62129856913457) (lf 13690830876)) (node (node (lf 1351843) (lf 127555160834096) (lf 1351843) (lf 1351843)) (lf 119311307415701) (lf 14093884496544902529118) (lf 123158993305676))) (node (node (node (lf 2483101701) (lf 1071944681372106760) (lf 2483101701) (lf 2483101701)) (lf 12550824083) (lf 1827023) (lf 3440975)) (node (node (lf 918813498284261508) (lf 130851279847436) (lf 918813498284261508) (lf 918813498284261508)) (lf 97926681115943859833552900) (lf 131957033582820) (lf 102265521143866)) (node (node (lf 14295408787) (lf 15570567272) (lf 14295408787) (lf 14295408787)) (lf 131405532684431) (lf 132507057856689) (lf 116553870213148)) (node (node (lf 1908903) (lf 9003056050843736145988) (lf 1908903) (lf 1908903)) (lf 1827033) (lf 3514795) (lf 139646433460278))) (node (node (node (lf 13221798021) (lf 114358336749576) (lf 13221798021) (lf 13221798021)) (lf 11437512784544503480342) (lf 1013431976446263456) (lf 3440993)) (node (node (lf 927820697673220230) (lf 96766553096206) (lf 927820697673220230) (lf 927820697673220230)) (lf 7047094341) (lf 110016382146554406048989228) (lf 3624108056)) (node (node (lf 10671579283) (lf 8560172045895129923620) (lf 10671579283) (lf 10671579283)) (lf 62128917192781) (lf 2007157) (lf 8322482204)) (node (lf 837764100167843978) (lf 6510288921) (lf 3490073) (lf 131949717749824))) (node (node (node (lf 9731907717) (lf 936836692819181580) (lf 9731907717) (lf 9731907717)) (lf 4362559517) (lf 8929278100447367282850) (lf 3408249)) (node (node (lf 10035389090457605734408) (lf 792723705108496420) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1679437) (lf 13503584177088541573222) (lf 131948912050200)) (node (node (lf 105014166282383) (lf 8781587021274110623786) (lf 105014166282383) (lf 105014166282383)) (lf 132506252353681) (lf 13872496543863466164312) (lf 12482723894)) (node (lf 3288702989) (lf 1810635) (lf 3211559) (lf 129756533358700)))) (node (node (node (node (lf 1335429) (lf 76974940848136) (lf 1335429) (lf 1335429)) (lf 1062946280693858444) (lf 6241820701) (lf 3342661)) (node (node (lf 42334217707533) (lf 8560081960708442816524) (lf 42334217707533) (lf 42334217707533)) (lf 140200551866527) (lf 15638257863) (lf 102265520603164)) (node (node (lf 7674638256168252850316) (lf 12751994942) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8117504253868195217548) (lf 62129722499121) (lf 16107044892)) (node (node (lf 1351717) (lf 134152230699056) (lf 1351717) (lf 1351717)) (lf 8117540287063797563540) (lf 140204578824383) (lf 14228095060))) (node (node (node (lf 2483200005) (lf 7231862342004387381256) (lf 2483200005) (lf 2483200005)) (lf 1466533) (lf 12986944728738600517712) (lf 3391829)) (node (node (lf 918828891648401540) (lf 765699907113009166) (lf 918828891648401540) (lf 918828891648401540)) (lf 1026937276964839618) (lf 15906726091) (lf 79166716444688)) (node (node (lf 3691192343) (lf 16375873652) (lf 3691192343) (lf 3691192343)) (lf 8781650092566125265038) (lf 1085498367919587504) (lf 139646432968732)) (node (node (lf 1351817) (lf 8781695128555888640080) (lf 1351817) (lf 1351817)) (lf 2023635) (lf 3293453) (lf 927853678659469376))) (node (node (node (lf 2617319431) (lf 130851011411976) (lf 2617319431) (lf 2617319431)) (lf 3959840811) (lf 1925349) (lf 3539297)) (node (node (lf 1187857) (lf 127552879132686) (lf 1187857) (lf 1187857)) (lf 12101532535098593296452) (lf 132507057823949) (lf 116553869918232)) (node (node (lf 12550627467) (lf 8707908128071660404772) (lf 12550627467) (lf 12550627467)) (lf 6510223377) (lf 16443547861) (lf 10603724830)) (node (lf 1053944578863022218) (lf 15101272277) (lf 3359007) (lf 1144026463994871884))) (node (node (node (lf 2885787659) (lf 6272631652368769122316) (lf 2885787659) (lf 2885787659)) (lf 8389091357) (lf 7852564549) (lf 3506553)) (node (node (lf 88520417992841) (lf 1062939682751217700) (lf 88520417992841) (lf 88520417992841)) (lf 100344827939109294114947084) (lf 132507192058063) (lf 10603446300)) (node (node (lf 8191210140627843072142) (lf 7674647272159237783600) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 696403) (lf 8523849851) (lf 12482773050)) (node (lf 7315234853) (lf 2056415) (lf 3244337) (lf 1310815)))) (node (node (node (node (lf 1597575) (lf 6493893499862860808200) (lf 1597575) (lf 1597575)) (lf 1369129474381414416) (lf 15101305045) (lf 3457353)) (node (node (lf 95117487743115) (lf 104463000387596) (lf 95117487743115) (lf 95117487743115)) (lf 4362592305) (lf 16577781927) (lf 10939760668)) (node (node (lf 10403094675) (lf 1044949473497514064) (lf 10403094675) (lf 10403094675)) (lf 8707854109071898083468) (lf 13577312605488242360368) (lf 4295409692)) (node (node (lf 1876133) (lf 8560172060188781084734) (lf 1876133) (lf 1876133)) (lf 974937) (lf 1148553160883421374) (lf 17046683772))) (node (node (node (lf 10000343173) (lf 7231916385199915925512) (lf 10000343173) (lf 10000343173)) (lf 16443138213) (lf 1585320401457315920) (lf 3359063)) (node (node (lf 87420906365067) (lf 1044923084010487822) (lf 87420906365067) (lf 87420906365067)) (lf 8412670172895966150788) (lf 16040943787) (lf 954842291477118992)) (node (node (lf 1261021641035644936) (lf 8707628904894762926116) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 62127843434573) (lf 1085497268139327664) (lf 1144026463994478620)) (node (node (lf 1908913) (lf 130855843250256) (lf 1908913) (lf 1908913)) (lf 9076798002143725928598) (lf 3457297) (lf 112158508154944))) (node (node (node (lf 11208351879) (lf 7674485122781442850828) (lf 11208351879) (lf 11208351879)) (lf 102816351084699) (lf 1925351) (lf 3342703)) (node (node (lf 26939175854089) (lf 93468420816916) (lf 26939175854089) (lf 26939175854089)) (lf 1663051) (lf 1080994218402152652) (lf 524312)) (node (node (lf 10478164980977407000588) (lf 7674638261661448142890) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 132505178595533) (lf 8121147447) (lf 927828389891932190)) (node (lf 26941055131661) (lf 680011) (lf 3490079) (lf 14161117196))) (node (node (node (lf 11476770955) (lf 8560027917512914272268) (lf 11476770955) (lf 11476770955)) (lf 8388976669) (lf 16443580645) (lf 3391869)) (node (node (lf 88520417976457) (lf 882798996190953514) (lf 88520417976457) (lf 88520417976457)) (lf 112713566560397) (lf 1144046262788374734) (lf 954849988058529820)) (node (node (lf 123156108132496) (lf 107763951239216) (lf 123156108132496) (lf 123156108132496)) (lf 1990867) (lf 17114816755) (lf 13825065024)) (node (lf 97318390292621) (lf 1728667) (lf 3359031) (lf 1062965521542905892)))) (node (node (node (node (lf 7158066364012550996100) (lf 792721504474628104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 132503030833297) (lf 778319) (lf 3440973)) (node (node (lf 112709673787525) (lf 114358605185036) (lf 112709673787525) (lf 112709673787525)) (lf 1630403) (lf 7584161893) (lf 1597564)) (node (node (lf 15944596496403) (lf 13959954512) (lf 15944596496403) (lf 15944596496403)) (lf 100949364644900102929465358) (lf 132507192107185) (lf 8321941532)) (node (node (lf 1324114368157466630) (lf 127556100358206) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 581655) (lf 3260675) (lf 116553870213174))) (node (node (node (lf 11074117765) (lf 7231979435594699227144) (lf 11074117765) (lf 11074117765)) (lf 16443023509) (lf 1013431976714764496) (lf 3440987)) (node (node (lf 113810124972175) (lf 7674611224670521081870) (lf 113810124972175) (lf 113810124972175)) (lf 1035941177349128326) (lf 68726792478797) (lf 79173159223312)) (node (node (lf 1261056275853246472) (lf 8560081973902582349860) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 62128917192783) (lf 16443662515) (lf 1080980466318344220)) (node (node (lf 10994736881380184383522) (lf 130857453863016) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 8120901717) (lf 3375385) (lf 113258019799104))) (node (node (node (lf 1122313) (lf 747685508469276684) (lf 1122313) (lf 1122313)) (lf 1126004372998013082) (lf 1925315) (lf 3482023)) (node (node (lf 44531361882121) (lf 8781587009179482718228) (lf 44531361882121) (lf 44531361882121)) (lf 13758980235) (lf 1067481769849749676) (lf 102258876825624)) (node (node (lf 10551960982613777367054) (lf 96768432144426) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 132505178595473) (lf 139654554599654) (lf 1144001175226941470)) (node (lf 3020251149) (lf 614427) (lf 3260709) (lf 122606553661476))) (node (node (node (lf 11476885643) (lf 6494019602851450667020) (lf 11476885643) (lf 11476885643)) (lf 35738356244511) (lf 15906676901) (lf 3383707)) (node (node (lf 114909770817677) (lf 11409817642) (lf 114909770817677) (lf 114909770817677)) (lf 114912724033677) (lf 62129856946281) (lf 11543085084)) (node (node (lf 303139) (lf 9002947953457562779696) (lf 303139) (lf 303139)) (lf 102762974726248130400632900) (lf 16846250171) (lf 983104)) (node (lf 130303739125901) (lf 9224371956932425629850) (lf 3350935) (lf 1062965522348212272))))) (node (node (node (node (node (lf 1106053) (lf 6272523563778688778248) (lf 1106053) (lf 1106053)) (lf 1062946280693907620) (lf 6510321693) (lf 3547567)) (node (node (lf 42333143932939) (lf 7010555458514021908492) (lf 42333143932939) (lf 42333143932939)) (lf 34638576148511) (lf 7449927719) (lf 13086752792)) (node (node (lf 6493974569610265067656) (lf 1071953479075741744) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 121509793800333) (lf 62129856716849) (lf 13825064988)) (node (node (lf 1368227) (lf 8781713125362212110384) (lf 1368227) (lf 1368227)) (lf 121510330671253) (lf 14093884496544902398014) (lf 13691224140))) (node (node (node (lf 4630585349) (lf 10738532360) (lf 4630585349) (lf 4630585349)) (lf 16308986035) (lf 2089183) (lf 3457359)) (node (node (lf 7527046280383705464964) (lf 134149814779916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 125908377247941) (lf 7449976939) (lf 116553870213155)) (node (node (lf 14295408773) (lf 1071986464424575084) (lf 14295408773) (lf 14295408773)) (lf 8781650092566125297862) (lf 132507057660081) (lf 123151745286172)) (node (node (lf 1450149) (lf 129755526299716) (lf 1450149) (lf 1450149)) (lf 1777863) (lf 3547567) (lf 918836583665762362))) (node (node (node (lf 7231862348606289805445) (lf 8707908112678497615880) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1531963) (lf 876647) (lf 3473761)) (node (node (lf 927828394321764490) (lf 104463134605326) (lf 927828394321764490) (lf 927828394321764490)) (lf 5436383241) (lf 132507057873101) (lf 4295196696)) (node (node (lf 10671579275) (lf 8781532974780047196196) (lf 10671579275) (lf 10671579275)) (lf 53331750395921) (lf 68727597867123) (lf 139646433460252)) (node (lf 1053944578930204834) (lf 991321) (lf 3522841) (lf 8322482240))) (node (node (node (lf 79174032212100) (lf 1044923083876270092) (lf 79174032212100) (lf 79174032212100)) (lf 8389140539) (lf 1876069) (lf 3424633)) (node (node (lf 79724190736521) (lf 882795697656070180) (lf 79724190736521) (lf 79724190736521)) (lf 100344827939109294114947140) (lf 140203907735787) (lf 8322023448)) (node (node (lf 8191075032088930599054) (lf 127554758180906) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1080987069898670284) (lf 1693419988264484952) (lf 524342)) (node (lf 7315267629) (lf 2056413) (lf 3227943) (lf 129757338665068)))) (node (node (node (node (lf 1138823) (lf 720654014831771656) (lf 1138823) (lf 1138823)) (lf 1450033) (lf 8389369933) (lf 3375433)) (node (node (lf 42334217805837) (lf 8707655913298387664908) (lf 42334217805837) (lf 42334217805837)) (lf 12819316894) (lf 16577847527) (lf 4295254044)) (node (node (lf 7674638256168252850312) (lf 1044942876427747396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8707800064226900869260) (lf 62129454063665) (lf 983068)) (node (node (lf 1315106069726666786) (lf 104465550524466) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 9003002018649834406036) (lf 1148555360443678942) (lf 15033401440))) (node (node (node (lf 4630683653) (lf 8781388844198808289288) (lf 4630683653) (lf 4630683653)) (lf 1466517) (lf 12986944728738600517712) (lf 3424597)) (node (node (lf 1171471) (lf 792721504877281294) (lf 1171471) (lf 1171471)) (lf 954875284410613892) (lf 15906726059) (lf 9663905808)) (node (node (lf 3691241495) (lf 6494019616045590200356) (lf 3691241495) (lf 3691241495)) (lf 8781650092016033906830) (lf 8892402629997261095088) (lf 927853678659469340)) (node (node (lf 1908901) (lf 127557308317776) (lf 1908901) (lf 1908901)) (lf 2023623) (lf 3162383) (lf 954875276826345536))) (node (node (node (lf 2617368583) (lf 134149546344456) (lf 2617368583) (lf 2617368583)) (lf 105015911276715) (lf 1990885) (lf 3309923)) (node (node (lf 9346855575561) (lf 129751902421006) (lf 9346855575561) (lf 9346855575561)) (lf 12101460473105837752328) (lf 132507057823917) (lf 8053293080)) (node (node (lf 837756402512576650) (lf 127554355527716) (lf 837756402512576650) (lf 837756402512576650)) (lf 7583965201) (lf 134706416615636) (lf 10604216350)) (node (lf 1417261) (lf 761931) (lf 3408159) (lf 116009215262728))) (node (node (node (lf 2885804043) (lf 6493992581253686394892) (lf 2885804043) (lf 2885804043)) (lf 4362444829) (lf 7852564517) (lf 3539321)) (node (node (lf 114908697059465) (lf 11007164452) (lf 114908697059465) (lf 114908697059465)) (lf 100344827939109294114897932) (lf 140203907735759) (lf 86865713807388)) (node (node (lf 8191210140077751713934) (lf 104465416306736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 679955) (lf 8389615675) (lf 123157785346106)) (node (lf 59926403915789) (lf 1826971) (lf 3162419) (lf 1826976)))) (node (node (node (node (lf 1204363) (lf 78074452492296) (lf 1204363) (lf 1204363)) (lf 11216124835161333661712) (lf 15101305037) (lf 3490121)) (node (node (lf 112709673787531) (lf 7674728317161321299980) (lf 112709673787531) (lf 112709673787531)) (lf 175926223028272) (lf 15503777959) (lf 1335360)) (node (node (lf 12013707411) (lf 1062963872007028816) (lf 12013707411) (lf 12013707411)) (lf 1695823) (lf 13577312604388730732592) (lf 112155286749212)) (node (node (lf 11611185285) (lf 107764890763326) (lf 11611185285) (lf 11611185285)) (lf 729111) (lf 9408965512754617893054) (lf 102258876825654))) (node (node (node (lf 11074084997) (lf 7674638242969750470664) (lf 11074084997) (lf 11074084997)) (lf 1351829) (lf 123709890961569) (lf 3424599)) (node (node (lf 113809185431691) (lf 10738581518) (lf 113809185431691) (lf 113809185431691)) (lf 647239) (lf 16846250155) (lf 1080943082922541072)) (node (node (lf 10330573011789929414664) (lf 93469494558756) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 44535523155985) (lf 7852679219) (lf 1008919572671741980)) (node (node (lf 15637815433) (lf 134154378182736) (lf 15637815433) (lf 15637815433)) (lf 1777753) (lf 3522833) (lf 1144026463994478656))) (node (node (node (lf 13355835527) (lf 78074720927756) (lf 13355835527) (lf 13355835527)) (lf 855786745484361882) (lf 1990887) (lf 3375473)) (node (node (lf 44531361898505) (lf 7674638249566820237332) (lf 44531361898505) (lf 44531361898505)) (lf 5302231115) (lf 1080994218402152620) (lf 1015832)) (node (node (lf 1302559) (lf 8560081977201117233194) (lf 1302559) (lf 1302559)) (lf 114912858316945) (lf 8523800631) (lf 954849988058808350)) (node (lf 3020251173) (lf 1007699) (lf 3522847) (lf 14966423564))) (node (node (node (lf 13624254603) (lf 8707601870102859120652) (lf 13624254603) (lf 13624254603)) (lf 1423205656265326620) (lf 15638241477) (lf 3416479)) (node (node (lf 97316510998665) (lf 936842191719497770) (lf 97316510998665) (lf 97316510998665)) (lf 130305886871693) (lf 1144046262788341966) (lf 1008893184392282140)) (node (node (lf 15033704606) (lf 8560226095687728234544) (lf 15033704606) (lf 15033704606)) (lf 1728659) (lf 17114816747) (lf 14227767360)) (node (lf 130304007577771) (lf 2056395) (lf 3424567) (lf 14161313828)))) (node (node (node (node (lf 1089541) (lf 882793497022201864) (lf 1089541) (lf 1089541)) (lf 16174686353) (lf 1040479) (lf 3457357)) (node (node (lf 112711552868493) (lf 8707908114877520871436) (lf 112711552868493) (lf 112711552868493)) (lf 1663171) (lf 8121098345) (lf 102258876825635)) (node (node (lf 15944596496389) (lf 1062977066146562152) (lf 15944596496389) (lf 15944596496389)) (lf 100949364644900102929432590) (lf 132507192074449) (lf 102258876825628)) (node (node (lf 126455045701766) (lf 130854635290686) (lf 126455045701766) (lf 126455045701766)) (lf 974871) (lf 3293443) (lf 131948912050230))) (node (node (node (lf 13221601413) (lf 7674701293364533772296) (lf 13221601413) (lf 13221601413)) (lf 134152365310100) (lf 8302034753247350751392) (lf 3318163)) (node (node (lf 113810124955787) (lf 7231916388498450808846) (lf 113810124955787) (lf 113810124955787)) (lf 7047012421) (lf 68727060930637) (lf 1143993478645547024)) (node (node (lf 2080612379) (lf 8707655926492527198244) (lf 2080612379) (lf 2080612379)) (lf 6510223437) (lf 16577880243) (lf 1144030862041055260)) (node (node (lf 10994736873683535806474) (lf 134155988795496) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 5973385241) (lf 3408153) (lf 116556554731584))) (node (node (node (lf 1677795335) (lf 765699906978791436) (lf 1677795335) (lf 1677795335)) (lf 1126002723126591642) (lf 1925283) (lf 3506545)) (node (node (lf 44533509398541) (lf 127553281785876) (lf 44533509398541) (lf 44533509398541)) (lf 15772278987) (lf 1080994217999302828) (lf 112155286831128)) (node (node (lf 88521357615247) (lf 97867943788586) (lf 88521357615247) (lf 88521357615247)) (lf 132506252353741) (lf 13872496543863466164312) (lf 1144001175227432990)) (node (lf 7315234859) (lf 1007643) (lf 3309861) (lf 116010289201200))) (node (node (node (lf 13624500363) (lf 7010528436916257636364) (lf 13624500363) (lf 13624500363)) (lf 69823350956091) (lf 16443547845) (lf 3408255)) (node (node (lf 114910844559501) (lf 882802294725836848) (lf 114910844559501) (lf 114910844559501)) (lf 130306960662733) (lf 62129856946257) (lf 442396)) (node (node (lf 319523) (lf 114361021104176) (lf 319523) (lf 319523)) (lf 102762089264516544363790356) (lf 8389566573) (lf 1015872)) (node (lf 130304007577765) (lf 1810525) (lf 3375425) (lf 14161526846))))))
set_option maxRecDepth 524288 in
private def p16306 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x107418f4319883a0c6218ec41d0639168e32585a28c2f192c30b461f8cba187a2dac65d0b690e8633483a08c7319a433346378cee18da30dc6770c3517f62fe86548c1b17f430645b98ca616e22ccc6710b3116be33885ae8893193c22443e18c7a0f8231bc63b07c10e8631b83a08b4718e41d040058b4600122cec59d000910b620d842c82b710840ad442f883610ba2c5c41f0b15273e2aa89ce939b10844e6402f805e283a4f4c189144d125e0c4849693b706244fb4543892627aa27bc18913d1111621389da855b062427b429b85360ab2159c29b05650dde1ba854282330ddc08c419f830e067a0e2c1890389110e21184428883108c220443f884610fa21ec42308790e4e1b88392871b0dc41c6439186e20e42171c29f05c50abe14d82ae85630a6c1584329884a0ca215ec42308890a7614e82bc839b06240e641c78312071a0e5c189039507260c481c8865710941954327884a0c9a196c42506590cbe212832e8b2f109c2cb458f884e163a2c9c4270b2508ae0c5822a82db10a40b641678852059a4e8c42913a105a6214816882d710a40b54591884e16422cac4270b29293e2ac8a4e93af10a44eb416f885205ba54ec15907ba0c6a4e5c3c5083604ec52a89ca95130b641884a7194e2158a51fc429147d18fe20d8a888c2718fc3094a5b8846296a308c6110c35290652082cc9453106c51446158cba0e6c30a82d08acb29d42b24a778796104c53b4431883610c254dc5550ac52a6609d8a330acd2a5e210812b02b52a561a58514826b046c09a467d8236292a33dc6690c25198633e841f0cf6161a2f9c6610be5299e211817114cd2a4e2aa85668c1f1884307409d813a00721bfc36d06fd2a461b281728b9b10842e64a8f856e0b42540c41115012a3628b86670c7f19a432c459f800a18fc2cf4a8b880e04fc2ebc4210bad27fe0c489fe940f04ac09c460793e6170a2dbc6070b6d188633e8620827b06245034135827a0e5c09a465b8cba196a544c12d14ad180e20d8602950f0a544864a6b877e29aa301c60314d129ee1e58a7a950b0f2c209836d0242152c1c08a8394ea158a53bc36d024229da092c127024a0072540c08b02a929fe16c83fc94fb0fe41894a7b827228cc2b14a5d94ba157a53cc3e707d2096a53bc54b070117360ad85cd052d29d64f0866494e7127c4ce45f58cfa17d2538ca470cc518d633e8635074129be2ac855b08c9180e30182968c0b181c30246838d06189e32e8626947b04842a58a3c94db018409d4a6b824204e2534c3c3080e10c2533c36508852996214828d13a1298e1e38a61893e159a216c3c1069610b252fc37507f929761cd82d094b7105c1af843c94b3018409b4a4387820d342174a29880e290a326c3711451175e521812b0c9a056c30385d68bef19a42fb4a57880e0f14521813914ab19142e0c6690b81294e19084f294a315dc2ba8464949f0dd42ba8542949b109c2bc828d0b2d0e3e1b88419071d292e1b8838e949311cc26b438b86e20e2a324c64b0c91096612c813889cf139c2758464947f051c05a8166947b0efc1b68a3c8c07192432586028c5b28fc3164a478cfa19ea522c41f0aae0a0c2c34a43878a10c233ac6770ce9290631686118cee1842317c6690c5d28fe33b867e947b0e0409c8a3b8c5a19dc2df45cf8c5a19dc2e745d58c9617522e4c6770b9128e6324864b0cd917362e6867d0bfd137e21184de832300c40c84a37879604ea24bc07513fd125624b8495076928d625a84f0946719b42e2c64b0b8928c603a80a28bf7124c27840ad80fa0ff2054c0a9001202b22edc5fb0bb528be25781c6945b12ac10549f5874e0ea44fa4a2b891213c2037c06f037d28a620a838e944f01e40e4460b8c7e182a512c5e30bb1288e03680929443062c22a845b033e00441154a1f8316003c00b819f08ae08aa50ec06b01a2024250dc4fb09a9286625584d6942f05340a5801c8b3316640024a158296096a509c47d09ad17ee33085fa942312dc1fe42b585360c2415a4a0f853211b41bd82a48bdf0c1417983fc8b8f19c42f745a78b4e171a506c3f70621179e14d82b48bc719c42f1459b8b36179a505c29d00ae0c9424882bc941312ac2784a07895e0722502c29b008a120415845bb8536011424082b28b4316842dd45eb8ce217aa339c4af09b117c62f283158ce617c2187c31507ca0c3a501c2dd062116b631f85ac8ca31944500c6610bb527fe25a81c889bf10541e6843e89b7136c22684de93fb0604027819c819319f42e640c7818e003c06449fb8682127c4d549f9809a12140ce49f780f212bc0e649f5884610ec2c783f7064d27ce32e861493e3108c1b883cd076927be211835305b20ca24f6c07503ea028a4f5c4b509e527a625b81c893cf097c4f2c57d0af61192259c147003912c625984b107f9278e32189e18cee18b24efc40d06fe055431786690b9527762038155085e172433b86428c530b5c17445a58b4a18a24edc5790b25276616c830a89ef12d40e644f589ee115427a42598b9a19f42de425784b20fec12b49d7826205140b749d588ea12924e9c421027e27324e8c14902d1273e1e58562939b0a044e643b988360ee42008430939b04bc0ad49cb878a10b203bc07300ee0ff24e4c17d0321271e4e38029004a202a4e3c871004220b24e2c03b0149) (q (ReplayFast.packedGroup 6 0xa243c04b63809a2d8a5b3c44d03992d9606680c69003109421384f4830312a40c0476b807e0c2457a4751819a0292145c28b1002109c21482928517109c214828b0ed61d2414287668517109c3a8828b05021e023a8c42708521d44141874c96c7121c0ce4b5789f62d5a5b0c04f090a06725afc07905592d7627d84f496b7016c02a83288ca312bc0fb89e8898b19442624a538956124c28d8a5296b300a44e44b3b8066039c59d4b57895613525aac4ed05720c9a5a9c41905b20d5426682a706152d4623b803905652bde19b8af695570eec5554b4f8782181a0dfc3c1037d2d361ae821d0a5d2d2e02a85969693071c0e6807504191366257847d03f61362490c927120e142c4904957839a081249ec93d128207ac449493d83c2079443c4933927a074c0f08932927b24f40eb8956911b2d2444681e110e92d260f581e5127921de43b893703d6221243bc1dd03ae21e200ac01503ba07ac49a40159102075c43b4013802600545374a01940227224b0c24d12c12d1e04580e4968b0d4c21e4b43928221e40f4895096472c8c2b3407780ee00ec0514ae189262b825a0c3c308612cfe2c985950ab62942060c0c1017e007259ec03f167701c40524a6180ea0292020c041008a0e324fbc44d09e5165e0cf855b0926165a313c97f01fa224a258c6390b8212c224dc3c3069627dc53040238936008a303c405085d174e2e986270ba2108459d42d38796127c030813b0c0e0b4a59dc0b1056e0e841eac3d5063504e61e5813888830f3420a844096730f2c57e44b1879612c44e7431987b60c62258c4b1027116861f383e904b9125624a819e81c7022c1a180e285c30b8400e459f87f205ba256c4ad05c500ee01d803f071912f624f89bc89672ccc0b6816b026612ca224ca6f0b290dbe032806300390b9e03880c480bf0f142184023867e10141e2841b139604e401182c300be0b2431a83d506de0ba417384bd089216842cf4b37829205aa51cc9cf147228a259ac2bb017702ec1944a2588d22724512819c966705140988168953f051454f4b2f80ea00cc0524aa782662a9a32ec34105ae0adc32e4b19882e2cba2d1c5a30acd2a0e2a58a828acb105c58c4381877a15941c04b31893e2492597c36108852cb61e5806115652a162a98a8495072a0c1be4aab88120a8c5554b2b838a21ba2d5ca010b552ca610289db0419256e2aa85530f4921be43781e103ae07ac43e486f92b621bc0ee892e92b7074c0f2886c912322440ee895a84b304ac12c8a968bb7075c0f0895c84ef063c2ed82769627155c589842e964f04b409c4a7185460dfa2c3c56d14e2161a592c563164728e42174b21879618e42e08567073e04e2314c2a30c512c7e1ac8442963b07f409e4b1b8386119258cc35f08852c5e16489128b3f048c043859e962b214440780db115d2c4e33086409623152c2b14b0f8012019a556c3bb15592c36151864a961700f40514b0980f20072509c4af14252c1e090864e960b0f9421e4b0380ea072214fc29f07f92c062a58ab895ff0ecc0b74afd80c2127c55f4afb897201fc0e44af98af2096a57bc0b101c5178630685e091b325d41bd88d895eb11ec1584aab86fa2aac1774629881218a4555837c95e715941be45a38b4619b2566cacd02b1225e151889695e30b741894aef80e2028a576c5790b2d277e31c867b13bd2bae01f82ae95d30fe41884ae7807e11fc1594671856e19c2572c0bb00392b8e159847b06212b8602a819e93b30d544ec4adf81d20ca256ec4810bcd2b361ce831a8b7f16fc0458acc95b704b45354683807e0ac22c2c3190d061612312c5c10c49289e513838095b30bb41ed8580956f0f242a2839305422adc1674ad787ee0c4a56ac28d15a715e42c84ad18ada1612567c03900660c3a566c4110b92186c0aa83dd05d12b2e01d80a295930f6c2c24ac787be161a32ac3cd0ca92b1616f84e9064d2b0e2b68ac18aa6161255fcab314662a4a55ec14902dd275623a89d51577115c2a7465380f227fa312c5d10c4a194a55ccab31466273a55bc39d02752ad61ce82ce8cfb154c2c344b18a8a19f2191c4b106460b8a1dcc2a307712ace096813a94bb127c52e4ab187620ca24f1c12b027e0562200c56d0b010ee6200854b0772278c1be4aaf880e10c409f864101920562556c2a306fe0b9c555c61f0c61290620482a314820dfa554c3190a2216962d2865e8c230b3430882e6954f04c400e4aa58aa615b42c34513897e144a53aca7506f92a8e16c832693c315541df836d0a96102c4e786630cca18d44f082c106f92a8623489c8953f04c408c4a9d8926067a534c4b109e5199e208812114d60a8c3334a57858618d2521c477056128be1e5812114ee289e51d813693bf277c2af4a0f8276170433b49f7947206fa4efc39b0599277624f85688cef19140df467185ae0c62334c2d90651199e51d837e85e30bc41fe465d89c60c6232ac4150879194e20e8a9c8c9f106c52b464b86da277a31ec41b13b918ee20d8a42832311c40c84435883629a2111c189145d01be0bf806e837f106c21a41838306088a0cec17f033906060c081be837b06040de42a585320a920c7c17d031d0c6e20e831a87030db41c0437d86da0df2219c41b0865161e20f858682b310840ac415d884205722c4c41f0b11161620f8584863f) (ReplayFast.packedGroup 6 0x47c48e41438db21b942aa849a823f2c9432285c10c820324469813f02562a2c08f813b02b20174057814310d6041c04782190ec1050e13c80cd01fe050c484822d04ea08544778a010bd902ee1bc83c3009e008c2618b250c8a18e42eb80bb0ac615543b345d7964a19142e08641019204fc10f81090dbe04ac09d8b7702b1042659286450b82190406481090da902ee2a283c3164a191431c86430c361904064813f043e101413a857f0ec2064c11f818b044a1dcc041833f05d60bb415082d505ae0e441d385d70d0e1b8453a835d0175175e19f82ed05ae04ac4e5815900ba2e3c0578b81021e0d743cd44c3880a1c8c349868f0d8e1c5419f812b00be155432086430c8a1ce430d86390b821ac2084c13f025604ec0ac805d015e04240838527043a130c3b0414384ea08fc12b81f90ec1008e01181430e3e1b7451c87968047008c0a1c26d02861b1c38a82870bad008e2a485470e3e1a8c34f87a70dba1e5c0958a290aaa190432186450c3618e42e080231701115622a84d68abf1a0431c855e8d6f0aa418645d7880a175a35ac40517191ac65c085470a92008a319c3c7150517c6095812f0db5174e0458b0c8b9b04fc32543d395c60c320a0cb1f0d75013e0a0804f04ca1c420a0c3d3028110c6140812f0b990f4e02787690dae274c2e985d085a70d8426f415d8f1602c435d41418e22013e13982d304e6099c1e18b250c8a18e432085f501921bfc2aa8281025e0f4c21889cd048a159c0ae85470282013c24281830be20672302c2731789174e095863285a70b4c38545698b7a28da2b0c41706be10fa261c4c3011e21a2210c3bd16210b4e54d8565153609cc16983c70d861adc2b085690a9604ac21085d313c21ac22e9c12b0bed15a635a8afd0e31158635b812b06c21814205854b093e15842b4866d0b8a28dc16385d28c0b04ac38c849f05022f0c55f86630cde0174064860502ba0a5c057820f021d1ade09584210e7a278438d45d39236275448a42d38ba609cc26f836105ca1adc095833105a5174e26f835306c20cc413986cb0d5a174c3624a9b953609cc3824a9b84e62a6c22083cb0dfe15545418708978b099c3804bc38aaa298a5e0c05501850b4e16986ae953709cc36149f593ea13bc1ac83e507ce0c9c1d7858e8ce30ccc33845f987862c92153c2a716f90f4e2aa812f048217e432485d507a510c654d86630cda032432483d3939a0f4c2184b25880a10c2563c4050e730f0c592473385021da22d2c5150b4a0c7a2e9c0b1078e1554140812f0ba6057235bc12b06621ccc35b835300c22b1c39c4bbf8736298a3a0c4bf0e8118ce2aa82810bc90df6151837c8b6f16dc319437d877a10241be483b912620ec06788c4814f07e40534bbd88f60a6a5ddc3590ca92bce1de8af285c712e41714bb993ca0ff25dbc28515492e762a58b9c976b127c5c049e193c22c02326c3cd0c992ece1a180e495b3186c33a8ad8966b0a8434e4b1f84261e42563c0b1056e189451b4a998796154c1428ac68c2b2a6430a85c293eb13bc1ac8b1f13ea10f2519c35b16690b4e16985f7054215145be45f78796018424f813b14660e522f2c6390b8217dc5c089cf027228dc12082450a6e044c0c185f102fd0c562f28315030519f60648a470cf92e962258ba4976301440614baf948e162a56ec04515b9146e28d858e958f158c33180c9148e2b1c54b4bad80e2030a2aec53f0ab92eae03f81cc879f07844a842ef830a062410242eb85d60f3c1774ba9893e26ba5d3c4af09a92e9622a84d4974712bc0e64ba18afe26ea5cec56d17412e6e5ce8b9a974319fc55242018402136a1d2c3a507f92e7e23c847b07252e76227845b09a92b962aa812f14f5029e03a80a6816f02dc5724b9b88f2153a5ccc95d03c224da5cbc2bb065d2e560cb820c9727132423244018a96130c2004b8f88060cfc5c74b9180a6067a5c7c2c905dd2e365038a5500bd2e1e2a58b86951b001c00480c28cc32a342b345ff8aa60a1414b85cd0bfe0f7c330467d8cfa0f7c54b4b8b8796159a54cc3cb15312e2649f81d712b129d604a809b003915861de8a74872b15841ca8568970f10241de849f054629d653a8568955312fc24f834105ae0adc5544a83881e0a8c541416d82da05ac1d583e9087d0f5e20f8a470c6a0f5c33e4b8586b610fc1d383ab06520fe40b34a71881229c25c1c19303752ae61e58ab887730f041dc4abf87962afa03dc3e500f529061dd8a4093bb0f044ee4b8187962a4a559c3cb15650e2623f8388968b15b45224a51882e2d120c8c17d03211a761e6869c8ae715cc13f867c947b089c5274593882628f2170c32d06560aec17045598ab6156452884e70b250c8e1fe807b80f60c8a5bfc14902cd19fe33f86750b012df61e68415071526b64d589770a0226b25bbc0af00ba041a547c18d03da00523f3c25107f9184e19c8a8f0c26145a289c3490a251a7620a838c87130e2415942b5807e11ec15a40cb800e0024065469b8d361a7423247d796ee1f5a3eec7e703da1f7258ec18b0312097a4fcc075163905fe0bf89f896d30fbc1f6842708522da25bdc07503892de629b818296e700a45b94b7783d61fe25bac02900d62dce5b589c896e30a8c3ab4a9982562a625b7c4e30e0d2db6116825a96d716ac0484b698526096a144c76d0e9a))) (q (q (ReplayFast.packedGroup 6 0xe8c1d2487d911e07c40ef887c911f223c0ee8958912f0d0c44b48d987ca0c9a42cc07901851f9e0b280f102e51d6615187be8d4f13c451a8a2c86fb094c3f3428782922be213ec54b06f900b613e8286800b00b400246a387921a9a0dec1d303791a6e1e58b2686ff0efc1bf41e383c62d62152c4710549111e0fd8a12804f017401342e381d6111a03dc3f100f501fe03f82e28d330f1c3514401881e10021ebc55307ad10262048aac8937027c24d42a580620a92154c41905511a2e46c898c80370624004801b00f212ca2d7c9210b5e1404282891e8b5f241427e890283df22744d981ef129512a62d785a8849b1d6c3ab854b0eb106f6254824d0379118653283b314990c663108a47063111761d98ad4871b15540968634847b0e2c11e838c88b30dec42c445188ba118422c84510d361a2c34c495582f62cda3b1c1db1209199e09686668d1709cc345426f84e609bc3b1439987321a72498c95503c224c20acc12d02b127560b88b1881130d8c04f8088939b0d940b884de93971a7411e8b7c802b2a3c00a46c5962e249214fc42902920a7a343c6870d89271e20b843c9237133c5c944218b02108433c460f81a22012201c70505461c2218dc0070805047e15b82a305ae047c307831a8c3f187c174464b8242192a09cc12d027229545a0491584da1e3a176c283025a0bb41eb85bc86330adc19c84e306322b02479c061093e0d3c531866b0cda27cc2e282d08c13046c30445b1825a15545c08a5715650f6619b85b087430f641d048db87922962312c0b106760adc095862505d921b609586668b6f048403087970b6e2d1a038c0711389175e09f83bf0bad1a4e20c86928f670d7c32a476188822a4432a44338866031a3a5c32909f1076e0ef81db11c6069c0f388f28e93019c37ec00f0145044e0898b7883b7076c47e46c591c6077c476468783da075c47d467190d624240ea88fc8cbb073c054461582560f2c24f834f00c2185417642d185a20bb2258c12d096117862f081908bcb17943cb4587877a152c2a9858686ff04841bf463782ee008a315c6c51451179631586210ce116c604585e50b622bda314c03300ce029600780a482ab10340908154826b04d455b4623878e152c31445ff825617fa210c6390841111e17e8b3c80df178c2f589fd088e01ba306c84d137a0b244d4458b8aa6162a013c027138d182e23d82fb056104de06781368b3b046c3264431827e10c2130c18b031209822ccc861019e207213ec27d0e9209ec3a5445588961152143c76d0e9a0a1c3b345858dfa1d8413987628a7f1ecc29cc28d029215e412e439984762df20a3c14702cd0e4e5d089be853311ac0f78b5885031334232417d973e0e4c1848682811f11dc159408989a20c3a043c0d310c1005600a81f103be21b2042c02d0062236a017c5390a7e08fa002c37b02fa11b414c808713920214002859d0c1a16e4017808f0245021604280890502048a043c37b053217642ee85df0b3216e43058123010e00ba176c3c914d905160a2816682a312fc16b841309c615b420f82b70cba161431183990c3618dc0a882ec8bcb1884064813f0d0d0cbe1ad85e485030a0415242df85be0cba434c011002e03120a7c115029d21561e18b228f670a340a48ad3088a0ecc329816e8f5f1ebc4c2850312fd1ebe2838505135d1ea603c81cc88070024062439d88062d0a1cbc32315fd0b461cb839d05a1165e2cb8b4b026605ba3cfc4b703950c763108a4706391e6e2a58a988b47046c2d14433864e0cac15d80c2880707840f681eb111d0e6e2ab8244868f12dc0e3431f88060d1c219431d863e0c741cd8ac88bcb02f43cd817107ca0fa419483b102cd15ce3208a470ae619142a9812d050617922c7c5790b1d1e7625789e88f3705c45c2407b87f201ea3cbc3bb14e112e625c8baa8ecb093c50f8a21039901de1b880768e7b0ef45804739878e277a333c3bf0ccd1c6e1df8a268c77101431d47158a660bec29646e5892628d2371c07917811b6e52a81368db3215406d88c085730ae419446c785b22e5a1b9c3c51649029e01e80a6853f0dcc14f46c5975e190235ac3570d630b641954609825604e2140c5b90c1109f613e82808d270dc421282d906aa2d5434946a9884a29fa154c2a907191a9e1a68061141d1a8e0308a5c8d3f10945aa868e8d272d4c5dc468f88ca279452f468785ae02c45664669949e139a2acc5590b21179e23d85e68c9f11ac0c7438980860e222fec3a7065117a62fe85e88c7b127c54a45d782420962140c2810ec9168e2a2864c8ac7062c0c482568987054c435449b89a20ee610e820c859f09b43d4411f856e0ccc16740bb88f611e41c54023823e013c3bf80bb0256164c02787770882008a0acc3cb0aaa168a011c04f0ef2008c0ac421586ae19a2011c04f0176008c10a812b10d6054c3274215813e04220acc04f0efd050e136876c823f013c36a410984ea1d8205dc04f0e05008e1e1804f004602ec59286410c86191430d86390b8204240958b070f5e1a9c354879d0aaa1ac451c41098dbe0ee437140bb8e460ee439240238786013c011811b0d6a1b1c36f813f067e18f4041814307860422011c3790786013c05d802309862c9432286390286056408f8a3913ba1e7a08fc3c30a8a152408f41598f322ed43d9411f867e) (ReplayFast.packedGroup 6 0x57636a801384de0994009411d8326086c0dd4013945a0bb414f86450b821904064811d07aa1e4c0098a3913a62acc2a2805d04e6067413c845113be1d3c2bc8a3d0a7205240ae81c30b2e295c1cd419d87aa0a7c32285c10f262acc02e83cb0c722a4c24c812d0aaa19042fa82a9048a083c0cd8b82823b09cc176876907aa04743ca40a9890e06742f484e480ef02a420c80768633002418c42ed802615d2174c38f14090986271831c82bb11745278ad514aa14e452e817a82b7293c56a8a550a7202f42ad81c309e505065158a6508c204cc277878e827710342088782818f0ce424f82e880271e4c00986a5077a09cc06385530dae1da41418adb025a16f42d383d706fe19bc15f8566818f277c063813f04e60bb439985f102b617442e086d70f260ef40908a06818f050413980c70d7609cc09d414184e6031c17686c10ebe05c458c8666827725343a740c7827609cc1308157019a1e540a089f5018e05740b988b6827709cc09d826087a3022c44b431985ba0f4a130c7cd04e6277c3a782610f221da43c9855511e61b5a130c45d15aa0ea452d839708720a340a4857904c211444fe838d04dd0a06140830a85db004c35542e989c6145418c865685c32c6c12e42db88a20b8204bc0970aad0aa63018792854f0094550417f8af605fa0f1c46903c501ee1f5807a853f10d43c94297879616c212cc34f0d31049e1998622813b2c542cc80d50c1d004e22089df00260f5409382590c41004e1398769029205c43c9812707aa09cc0098415079a0a0c25886010b961a0430e8297148a0f7c1e883db0ad60a7c58e86bb013a1e1c0458a8102361a7432682a10a8a0ba40708ab8813b154c1e5809d0f160adc176412784e6049c3ca42598f260f2c09f8a99050a15142ce8258847b0f2c176409d8d260fec0a4809d02e505360a682dd0d1d049e139801313ea0f3452d8761024e1dc20a5c0d1102d04ee2188768802709cc3b8813b002609cc3c882730dae1e4c3ca855311e5049e0a48579051a049a09dca4b0caa10541e68a35020a03f411e813b09b60e742c2413b882a0f343484013882a052c0b98397051a05242bc841506e2004c354813a829705c451682730dae10541e68793096217444e9874e824f10541b8842307fa01fc12e405782362cd41744013884610541b881490af20ff416d82dd051a098414f83cd024e2a9c00e8abd00ae27c4009854d054d049e09382a8813b0d8420a837105b21784519814b013a1adc50b455786c6280a1b7c28d0af2052413084510a720a1c0e081c3044a089c1b7839b84c21a842518a1e866b2b545278a550ab602f44f58538862b0cd45a2424186c6263209dc86913ad047651486450b82190452385f5078a155c141812d0c7e0e6c522862b048204ec08e83148777132c4ab411f87760ccc08f478d8f1a02222dbc3430b6d0c4e1f183f106251e96228801c8ccf199c3d247cd84e61e52375c3531545199e3e686670dd5174e1dd85d294830adc1998a4094b32b5452c8a548f2709cc3c9438d84360e3251dca8712110dfe2068a6b14760dfa52ec0bd14b3156c4f54a5788ba05ec0788a4e949b05ec22e4a37946e293252ac28d0889293e56a8a37851a0ecc55e445788ae28da525c2730d751dc61328770946f116c27946b5817a1ad210ac0bd042928d61b089c6945b09cc3b449df84ca277a310c2730e9d0f5613986d6871b133c2518534867710741e58b2d06760adc2de862107aa0e32515c28d12a925360b8845c913f055c0b9804e9123298410343358d0a192418f40a5800e02920a8c33502a115661fb83f904b5023e4488531011e0b6444f408f8a6a0c2c0478310889311242ac493587ce0fdc186489f85b613e2140c4c7050121d60508b948bb724f44fc85da8f1b16ec24d46ab84e61e3218ec33d0639027604b809c8d4b1e3413987768d432db40dd457185fa083218ac571062a2d8a22ec45d14c90e5e2bc814908520a3456a839708891a5634a81ed03e221d234ac89f03d62532348c20d040a02ec5d3423d940a08f22f0c4170d510a962f082a48d1b1a4434686a504e61a82348c6910d2a0994355469184ce09b4348433f867e06fa42ac55510a924c649881d7126924fe0eb883291f70f941f480809103220447d895c926b24c40e9893a8bb72e642ed81d3128124be515892f03a6079c49a492f927e077c4974a2b83c207b45c44a15844a2852055c0750155289e1938a218ca62bec1944a1f89421192448c531091214d2441c89103ca074c44148fb83ba224a440c1d303ca221243ec87d03a6079c0f28880815700cc055442f83b623ea1e1c3c3085d284e25585191455002e00b800b0145023e01f808e88130b5c2044a0f841e038406a86d89403247c48882c5122d0dde2258aba82ff089c1bb4113822605fc12149fd8af215624f4cbbf059927861418b1293bf09cc3b849dd893e0d3c28a49c989fe141c48241c783922bec0e3814d07f90e5e1d68396850f0a34143478f80f203122bbc577108a22cc06a89008aef15dc06c80e1101d15de40e80d7115d15d6139878e89cf153452544498aea15dc273844885cf2bbc00382e6931b134404f83108f8312fc3e0438b88ee11d41c54491956205ba14ec491053925661b885ba8b5301bc2d4492188de27222f3c0390bcd223e25584f2874b)) (q (ReplayFast.packedGroup 6 0x16120fbc1f70b09070e0e18584813302642c24193832616120e2c1cf038913262648584843b08742c2421b84361612268c4d10b09136e0e784da89bb073c26e41cb839e072a106c20d0b09134e2698584899f133c2c2419983321612102c2050b09135e0e784d6843308642c24095812a161204dc09b0b0907060e08584817702ec3488584813f027c2c24147828e1e9237bc6f703ca074c40346f990d607c449446f7901207744194597896a1192228c4510b2d0076228801c81831144060436f88a20dba37ac451167d1176228845c89cb1144272428188a20a020a6c451029919a622886688893114422446f188a2246a05bc451016d1bae2288aa68d1f1144347469f88a21a7a349c4510d251b762288a748db7114450b44b388a212ca36bc45114dd1b3e22889e48d1711444f3446588a2119222cc40b17390ee60e98828839300541dc81c8873f27fc00a439b8ea6004c378437b873e004c1cd41d58d160dec0ea88a708b222621bdc96b11aa0dec4b146cd8d9a21e40f889508d9b07b40f588a28d13004c34445278a4e0052177c189030a0bbc4378584840f081c49785848d83112c4fb462d88a206245844627958618b413e4609858a21022f9c1ed1281082643e82090b09082e2f9895d03be262200ac20b002a16122fac8d10afe233a2e0cbb715321a042a285c10c121932132c2651689157e107855f0ae117ce0e981e712d117b62f6895103be24da2f6c1d703da25a22dfc7b100261cc22cdc0130e5d165e0c48b1a8b031ebc4c589bd0a1e26d2281c1090ad5085e10b8977130213fc4c14217842e14242818986842f085c4bc4571935a141c28689b88abf141428789b0885f1d8c0e9842e8987130c0f081ed1209130e47281e711d90ef60f88988877707744a943a580f22bec27b83fc853f095457d83a484670e74518892e829708d411940418776083201dc0410076083206dc83b0296035406d885684530ef40e6401d93ca285c00e825b04520a7a254c5530a96157c552442192c2263a20dc70b122a1dba047c35f09a2105c047439185f615c21b7ca6f15a50ba6451857f114d0b3e2a9856d0a96108214bc40f0b0109ce2df869a80bf0f1409586db00bd08ce11982e9072109be18589f9061904de0c9849a819319142e086430b921904064813f024204ac4f1813702a902ce25480b28487296429c42219122083210bc4fd12f5067626188d28337209c48480db10d5056e1a6827282a7004c36e826d0dcd050600982cf0f7d044e00987b504da1e9a084c2e10856044c29c8153021205ec0a041098856044c170815314ae04242bc8149051a165c1b7415385c2044c2158a4d02120b840ad81138856044c0bd815d0fd228a432285c10c72190420d80130ece0a5c0ce41138be6057451486450b8218e432085f505c2091c084801302261e8c3e4812d0aaa28e45c0869b1566151424c811b00ba166c110819b0485044e137821d039e13ec0668a290c8a170431c8641148e17d400987670efa04b42aa8a3917021a6c5598ac30932044c27085ed0a66085c198890902a6189a2f9c15d1452191431c80130ece06745da877a8b37064c11f42e180260aa63bf81438026050a134c26905510426009877f00260422092c4510249044e2f9859b0225024627d82e080430084048414d80320532169c2d30f191aee37d80130eb919ee07885308c6f0fa453e46318f96004c3a3461f84de1c4212cc1771219066e0cd811c809f1c9c02786f682af055c31b4135869e018431c867b0b8204d412c43dd8c620f7430f414b8296203235bcb3b10d51abe0308bb28d571d1400987c68d431cec00987bc8d331d6c00986f88d0f01841a788448c57102c315467380261c02337c75700261bd2333c4f510490b86170878084ff004c13f465780261c1231fc49f00c20d3c168463580261bb2315c40f0f05188e06c80df1005037606e8852857f0afc31a462180c21b52307c0130e1d180e00987108c030a1437645fb80261b0a2fbc32d06560e9c1f2843e8b1b04ac1e28aae828b12ac2fd407d884e163403e4131826205122f8c00f161d17a6074805502ca2eb22e8c0070df916f60e781c88153129c05441f980ea07e4585407d87fa0df403e82ac8b631ae42cec0130d5d0916122870c8147073c051459987ce28322bdc3e715ad15d61f48ae882d705ec0b5456b8ef2004c385456781f61a1a2abc41713b1145603086d2881b103438644f387aa1caa272caa702dd138e24784f889732d7c25a84b90e9502c605886ec890f1bac1d38a5081870334061445d831227943cf41f5896a07d221cc4390b562d6221cc029144507d60fa8b02854f07e424b4025804a2dac153406f80de17640c8409180d6033c0484435864227aa1efc3df0d9909ee381870104f61bfa218c70304ff1c0413f8712881b1c0c10986ae87d72dbc38943df8d9e1b4c2c386d081631abc058870687b70a8c39a43d7895e12e405681cc87370e6c3e143d58e52152c39243bd897228421cfc7430e821cc21cdc7c10f610e3e009841108261ed21bfc7c700461d6a18ecb710ea509ce03083c90cf61704139403380661d2205dc1cf073a21bc05d867285db23cc1cf85f685c31dec27187748553004c3b6429f93ca0b82139cab511b509be009877e84cb12c4340424580261dea0cec0130ef9) (ReplayFast.packedGroup 6 0x23c3bf83790aae105c05f808f00ee108c06a80d702e20524044856107460eac4e88b7f04f20e940ed845881af2a1437740d586f2098404440bf817e0aa431840bf811e003415480bf026e1afa05fc08f055209d4396408f80261c44138800d0b3a0aa41698171050501de2fd86d4801b00342b2401180261c1c008870e801b187c006803384e209d4381400d84360032008c7130d860adc2a9823d0dfd003604780cd04de01dc263835f082e0ea415480bf04c2052401982ef0da6133400680cd01ba019c00880d50caa0aca06ac86f04c2105c18689cb07ee04a412f823511060754352828080670d7c05f826100ee131c20b8423099a033400680a3029a12843b5803313f2020c09e80d5118a035c2cb82c912ed035606a80e103a622f209ec845027a074c06c8812827b20d4162883880ef0d7c1d482a904c2052400680cd082e108c18d823306220c2c0c285bb03f217442408371079a01dc0a586930d9e15f412b84a102c614b414e829e801b033420b835f0012138c006831b093615dc188400d86be03341d484e309e602fc1308149001a002420b8423099a131c09e80dd007a00fc17b89310d1e128413483d301b214ee49f882a81bb037437b44f3801200cc5678037027a21ba271c4d10e810f4e38f881486370b74382849a817f02fc10d808f94b60aa41e6808e853f138c1da40bf819a0ea405f869102be05943d9841706be098421e83d307ee156414f825c817f0ea40af80bf019a0c6a24dc2090e62081a140c4f304e21a8435586310e3a1b444ad82b7047902fe1af8655075202fc1af82d916aa033420b849b001a1624398873b007e0a041ba86a90a8214ec11f458985b2105c1af8a89061a04f42dd886f0a3a121a24dc2d9082e0d7c34883d2875303342c442a98aca126c0b982a900261c4452d83a915aa1814154ca5b06be1c0c24d83a9082e180456a82a88b1305cc2b2449b89361c0c1af865514b6126c3bb84170112299c1d482750dce1d6c1308ad304f2175a2abc77d09370d7c32a826b011302242dd849a86330c643f881e70fe90c660f081ed0ff909be20b835f0e0a09bc18c80750aad15de03a835f082e1c141378557807e028a18cc705082e0d7c188813d14b60f3418c4433909e15fc42540a786b2029c20b860081a3014431640a7886609940b98359014e034435c411d87ca17f2068c21b01a201e43718bb1023903462bb8b2f010f0344043885101be22ba043c0d9010d10ce1ac81730e0a1ccc110c3a70579029e1ac80a70a420cb4300807907ca10ca053c35913ea029c2ab858900f22a341108a130e5116261ac85890e4a0ca22c4c359074e05cc15e45578d6a155a053c26506b2029c0c9870503621ccc15d885901a61af413a86b281a70374422858901a51ca6219872587ca18060b984428507004c14186c2874304ac1e583a1152d034e06988148b83004c30087128b0f0d64196428380261bb438987110e1e1704009870f0e221c4c384879b0dd90996009870f0c0627d413280130e121c4c37f82830b0d09960098415079a1c4c36182650dfd1c7e0f0881084d309a406b80d50e1725dc164897084d309a436cc8bf0592230a134c0e103c222ea06ec26901b91b4e16c84cd0d3d155e1ce82330cba00fc2ab46b5895e11cc26e46238e521c92196c32d06560e9c58245978b2e25c4184888a8b2f0c0c17d88888b131624507884483d321ac49481e91211162650786228ae312242cb455f8e0a0c42216c42d0a0e14344e0442d936614044da43c5928e0b2441742ff8dae163a178c97712e60b1c41c40d381b2034c404426981ae09a206ec6d901c2037216ac2ff05e10346480886501a222ca120c2d504810cf600986d284d3283c36c80cf1115098e084870084c309a4131416f82de157c13a819282df1c84122816f09c21ad41f5421588fa1d120b7c7130e06157c2b68721048a2754130816f0762085438584050d861c1c37f83c5067a2782130c9d50e1615b40a484310b121a143248245080a10b20b7c2450ae210140b78641085905be2b68a470b1209e40b780af017a0984383457193aa1c2a2afc9d50e3e1c4210bc2170abe142c2b84721826e2754390871104e21c0a390c2750e3f004c08487c284d7004c390426384c61c7c135872a8e531ca439584590e591c861388710846f08dc1168a9e84c709c413187208e3704ac38d439f82ee04320e7c1cf073d1d160e78a18874b073c1d24585839e2caa01dc03b0b090a7e0e7829e88a311442c2404180821612119c1cf0465007600e85848e872ca42c2474190ea1612047c08f0b0909061208584826f04dc2c24221844216121c8c3910b0900ce0e7803288ab073c22a40ab839e02aa2e8c1cf0ba11cee0e78aca88bb073c22e4077839e01da08ec11d0b090b4e1698584827b073c09e438d871a161239ac1cf14411cce0e78a268e63073c58541c7839e071a005c1cf00151cbe0e78a488e4f073c5bd46a78d4e1612173c1cf05cd1bc637885848e1b073c3ce40898112161229fc1cf0a7d0d1e0e783468e0b073c57d449b89361612111c1cf04451b7636e85848ca7073c32946fd839e27fa37dcb4d0b091a460e78aee892f073c24b44f7839e13da265c4cb0b09080e101858483ff07fc2c24197832e16120fec1fd0b090286050858483f707ec2c241f383e6)))) (q (q (q (ReplayFast.packedGroup 6 0x28e1ac8655001a0cbc2f3805d097627d405680ed0b0e138413287770676028c35d80fb0d31028e051877f01f7154c2a5840b0ada19fc56840ad86b20d7a051c6310e5a1ba40958a2e812f0d6404b80e701ea0af408e8442812f003431440738896113427c83590caa00342518aeb0905002e04b84c7061201cc00583fb07de0fd41f481c71101025e039823d00e6025c10382fd092e14c204bc2fd00e60a1429840738016028c01f8073012d028e051800b001a15d41b183ef07ea0fa40e280ad029205e437c40a380160c2426381a707de0fd41fd83e9038e21da04bc21f0145002e0ee80970016256414585ee8017077404b800b01f5025e0ee800b03ae176c10f83ed07e60c1400688770ca2097c0d9816b03ba0bec0eb800b012e176c10f800d02f20b3c1e78268812f149404b41d783ba11ec17d800b001a07b410f872103ae1c540d884a11102042c03c845c83af087c0eb888083db002c00681ad034e05ec338826104a60f7451d86b883bb002c0ee81a70479077600586cc81f71f5c17986cd060a17bc161829c812f176c2cc400b81f60c2417e821f0016120423b81dd040d002e18480fb060e025c00582fd043e14d4250845d041503ee07d81f90612082c0d380fb861200fc1198309007e27b42f6400b86120e5c1b8895901f62b9c00540fb872e2564184831901f607b21cbc2f5060e0a2c1fe413d827a179427e8a4086db220411e844712790b9e229818508c6153c173435f924a247416289128677183c3be401b80360d7c136833b0efd0d7e381833b8c06099c00d42ed901e22c416488b485a70db400986050e210aa6154836c81c70874298401b81c6004c00d871081c7006c07186b90f5625341b640e380361db406680e3149a1aac4fa8a4f015e1b9c3d0833b0d41038e37386ab0f8a127c0308abf0f41006e00d80e30ed90a1e24f8213078e0184176857f0c25038e339801b850e006c2b580e30b3a0a1c00d856b01c6183c00986c30dfe018439e8b390e12091420a82d281c72b5435c828d02920ecc1d68abd015e1df438185790ece188436a8b2d0676170c3ba85b50bc2038c3b94335869e2ea2143c01b04c625342b542638ce61db200dc1090036098c19a870084c7006c08482630e0604241468445081a138430785f90c8e196c31e824480370d7c00d860504e210ac2bc828d0a720a1c2b18aed08c2070c50a8a37044e156c36b86f103320f7c0bd401b84ce004c27584ef0e020a342b182710a720a1c113845103320a342bc8a15038210ac378839707be0314003817b00350f7e10e80b90dba02221cbc28d029228ac59b821d072e0222188c12106210a06498893305960a021eec0cd02f6066a0edc4c903b50f4e15c8a090d610f3e1658826873f0f4c1cf83ce87a726241cfc1e70be50ae616c82b8860302fc181820685cf062c11f428984fe0a22153c50304f50a1611e82a704150956253846b098a193a052c0a51539093e0148aa0845711d406e41f183be003422341d78ca60e7a0e5c28503c20794439400b8bda1b3403a873b047e002c0e5865d001a1c9c38284f704aa07c4180835505ce25540bc81d70fba0ff20f8c6cd092e14c43668497036a14aa0eec4970a5d072e127822b08b6072a0e2c1c512d207c444241c583ba07121dec6eb16fd0eee247855c8773293c5708a5483a323f447781d112110ea6286890882df05dc0b7817a874b114c22f84d505ed076e0ed82088743105c2214347895e135a11ec34704790e762668448853f0a7c41f89930592266214fc29f107a0b2c4ca429f858e1822137c26f053d0e5e0748095013613921b6c77906bf0424381434783ca079c451431b885a26244c584ff12fd0c4604584110ba61e5c15183dc840b08141eb8088861711bc23889a485ef06140c48206850b0a1444542d3801a0e5a0bec92d0afe24a40fe85a102f90b3e4a581eb11390b0e0f587d4856b12d425582068553004c133871083b712d4296408181021e920ebc37103ae07e40ed87fb056a1f840e987df035606a43f182c90f9d075e16181d705510b0e0f681db83f2076c3f242a993f21fea137c26f07750a7e1378886853b1fdc3fc83fc850b07ac49d428383c221c2140c53b03c20ee4415426f83ca074c43f41ed8fca07b43ed401b93a2006c375426991d607ac43341d783ae1f6a12fc70506fa02b2120c527017d077e257847d09b907160ef88a2815b1c141a380ad038908f61de8892846b14a42918088841b24a40f688ee80ff01fc256820683b3033432e41d5801a19720e4c1d9087102c606680b0829b1704381414b9692081a09ec333081104de20582ce80e303a40384129831215c206ec18b0a7a119206bc4150cdd03561f582448023099400840bf91020812008c08f0b060042047c013001a023c2ce83650caa18d40b882bd075628fc06a8403017d03565de8add15d60a6c22681c8817f05c4489408f817e183c047828506ca1954009858307bd02fe307808f00261ab2047c89f0aa60a1433e86631716126404785ff041e107c1b2853309c2162c34086850baa0b0c1d0408f82560a1433e856881130e74106400d801a022404786b88113023c3bf80890aae105c05f808f00ee1ecc3bb80d508160db42b6841f14ee04fc13a862f04820f8206ac08f0e05022604780890eee2734047874c8113) (ReplayFast.packedGroup 6 0x3c610b824481d3211c16389a281cf163c147859481c7039c071821c81cf09ac10e40e38e06037613a877e8153140405440d7902e232416488cc81ab1c3444040d38e0e004c3ba409181aa004c04840b78f76004c39b40ad811211e404b4087821a021c2d840ab8112276c05f409d820e02742d840a7890a2892052c1210e35028e0988146812f02245d380be803b014401c801c811f1d5400986f280f7091425e833a80e71b2400986de80e3004c0478712808f195c3b94023801a0d644fa8047012e008c03885b100e6087404480a301ea138403d833a80e70d6403885b1008e025c0118073001a02ac38280890e6604041104073840e03dc00a4071819a008c04b8047001a01c4314821b011101c604b804703aa1b32017c2470295008e5dd8265012e011c4fa800d00460e9c1db80d706761ddc044808300e2126405285b1065e01cc01786990e561ed43738759027e192a052c777067602dc01780d280e30d6401183a701ae01c2017c62b005d01ce39686e90f121aec09082a30b9900be2a585530159008e0118bbb014a025c0238359001a00bc0fa85210436073c34a81ef00120b2c16282af105a07ac405402f814a008c023809709d2052c017832507622eec13289f506b2003421e853507ce126403985b1014e2af413c833b0eee0f1c05b84a901a501ce02380a50046025c044849709d2052c15d818913ea0cbc36e8293142900be04b804706b2035c044802f087a0af41f28ade805f011c04b80d70112003405289f506b2008c27684b90e6a07044e280a709d2108c21e82bd0a6a0f8c1f2832902c205941da8a79005e08ac039812881af008c1ac80a50e6a086a011cbbb06b209940118777067616c402389f5001a02dc2a980d30c56152c05684990a55034e39587b5038a1b9a05bc72d0dd207143c440ad95e60e0415186df02421c8a011c04706b202b41f2832b0cf602b41ff832f1776099402389f5001a0cec011837f07361aec06b831d049a09f42a9862f15e619e424c84010df502b60238359014a025c056870501c502b6193832b074e10fc07880e90111029604b8047002a081c00680a50ace0872052c65d0435025e0d38359008e06bc29a407b865e137c011839b0d761a64313866e80e314d4023c04706b201ec28c80a5065a05944fa8292808f01c404b80ad00f614641ac83e5064e0aec5aa83e907ce003432a8bbd014a0cb42398525097627d417381af016e27e408e807913b6011c00e40b7801a097405f80e90b6202dc069800d0026004439f83db132d034e0e38622816f0cec218827f0daa1a940e2813680e301ec292800d06b2146419680a500e20bbc04b83e5064e0ebc5aa83e907ce11cc06984af0f5202dc06e8a7881a7097405f8261032502de25787a9023a05fc22840ad837201ea04bc07b037201ec28c8359087a0e9c19383f907ee2b140068655177a0cb423980970ac6097412d89f9015a089405b807b08e60d6421e83a7158a02b432a822513f214640068bbd065a034c06040b78c0202dc069c22f008d025e03d851906b210f41d3832707ee0e8c052832d0a4a27d421183d7012e0cbc0748289017e09bc0c9409786b219544fa85b1097600340e384310c46004428a884280f727d41ac800d012e19545de807b041e14741968651014a03c43f385b1053e034c21e8601074e057c19383f704ba075a069c6550b4210c408981410b6e054a052c2bd08860e9c46c407b812e0d6429980a507ca01ec0dd8b5b153901ee05283e9012e05a403d83590a6613b425589f508fa02b42328291044e1a2a052c07b13ea0a4c0528359088601ec04b800d065e05942d880d30cba080a052c359012e003432a8bbd0a6610f41d3816901f60e8c221807b09da12ec4fa8423037602944fc84b904a2094c191810b02f102964fa8359001a02fc2f4832907ee0fe414880e7065e02920b4c187030a06ea07dc4ed095605aa03dc3590a6613b4255800d012e19545de829f00f603ec21e83a702d2158c0b5c6f108ca1cd423e828082d30d64006865513ea0a24218827f065e1a9436a86b9038a044a07dc07b06b214cc27680fb0d1a098437840fb87d20f9c03d83590a6613b458e85a10de207c407d407b801a025c1ac8655177a0a7c29984ab13ea113c03d8169051216844fc80a7015a06b4085416987d20f9c1ba83590caa27d40068423065e16c40b58a0b02c205a421b83b50776096c0eb41618756058415e416b87d20f94248407b801a025c1ac8655177a0a7c29984ab088610f41d383ab02d601ec2cf832880f70cbc2d88463089e27d41ac800d00f6057c34f81d78862071e0898153028207161a1831082d70d6421e83a706ea118c227800d012e19545de829f0a6613b44fa84230c020a24367816b07f20ca40e2822704ad071622784ab015a06b657081ba82d70c8c12e89f90215039e149825c8147039c07a85f6812f025c25d8359001a028c0b584cf0caa179c0d685f104360bbc29980bf09da0ab437886cf02f302fc13283590caa16c44fa800d014e089c3be81490eee096c13c862307a204de3db81370f6905ae1ac800d02d605e40d481c50a6505e60b5800d02f2071625584dc82f30d640bc416b86b211f40b58179865a14cc328887682d711f407d411d895e16f43868009002e0b6a07dc51d0bb502b600684dd03f5)) (q (ReplayFast.packedGroup 6 0x127c3bb861105421a745be86d50236151457287668147015c016801309be028c09d874d0eee187c05a805d00260cec2a580a50da902d600980a30ee6187c01684df0eee0cec05c8083016a0914011812701a502e630f811101c6091419d80b5802600b426f8777170e1dca057c0230489028e02b802d09be003420b843f0d4a0cec1d3824500261d3436a891d0672034c4f780af0c3e278c2e78a7680af00b402b817102020e8402b8101014603dc06e802d02e2004c05a809b017209140f786eb0daa04840648b7f05c10326009877301ee02f409e80d28173020c07b80c9067502d602b80b9020200b40b880dd016a043410480890222065c11b80d0816b015c06e8218814703740168171001e002400c80b5012a028c1d5843f11f6187c0e081428203015c0168171044e087410f824500261dcc06981010676187c55484e108c2050a080c0d3048a004c3c081510c3d02e602b802d01720cec1e3821d048a127c10f8227066212ec009877301a6104416b82b70c220a8415183990eed02e602b80f70172187a07bc02d02e2137c35240b98676015c07b80dd005a05c40098101166605b405780bd017202d40f7877301a61e9404d82190222017408f41018976004c13c84590f020a340a140fb87560af207bc02d02e2089c1d040e1805a004c36a81d70ecd037e00986d50eee07143b940578676015c00986d516721d9a064c02d0046034c009800d0ee6049c30f4057805a0914006802300260cec02f80570c9a2df408d82a10daa1dcc3b380d3066e09ca02bc02d001a0e3c2a2802d082a0f34006802300261b543b9876701a604b419b808b05ae15542588a7b0c3a015a02fc33b00261a9436a8767025a164c30f402d80261b542b5810902ee004c06e874d1516017c3bb81390059017e09f8a290c86172409080c902aa086404184070b1a017c057814681b3099c07d40878592219a01ec203031d007604380f7048a247401e810112120e3407088ef003a24a426880df01b20196158809b00c90386484891d0362065c41380e1058e0444489809f0561007608084bb05ee021c07b8245094200f41c68909123a06341038089003a036648982c70372209a00ec0750fde1fac48e803f05660ac426f8419013e0bd407080d9069a209c45b841b06fa0072080c0f7048a021c10d803d807a14940d5820c807b00f4484408781ee0914043835f0016134410d8534810f03dc122891d02022424043803d099e037c0a9806506bd054e48e890901be0914043803d099e026c158835e81bf038406c80df104e1adc45b410181ee0914071821b011b076430f886b04e209d4046872281ef0cec48e861f0202054c49480f7098205fa0a9c61f06762cc40b0891d030a2424283892b0912054a0c2c4fb069e129422a821882ff08641a8856a82c311cc23a825c82a70cec08084fb123a0d3c1a58341094a16fc239847704a224a2080c91d09be110c15e83e5082e0e9c24f8339068224940b08783064e152c244892d08ea07b207dc26d0e05019608880650561021e0808152807b021c07d803d03a2130c25784db09ba128c0c2403d810e03ec0bf81e9030e00f40ca82b082ff021c07d81df08fa19c401e82b103a623d416282c711f206c440d40fb82fe079c0e9891703be23da043c08703ce074c0f2891711ee27e4432408784b6021c0f4842f00ea061c00582450dfa03ea0c3c1e7140224440d882c71045021e0c381cf010d061e12d8309030e074c13289f911e9099616289f911f1061e0d88827058e244a0c2c47b030a0b140c340fb81f62724483850d124d097e03a875084bb24a42bf892c84b7176c26142578b8a185c1684251897613041284253801a0912051c0b50145094604f830e819b086c1224067819a019a126c0cd06d508ce0668368818b03340624175819a05d20bdc0cd02f505ce0668172822304442d8410d821a16c2087c10f0b61027e04f85b084570d8c2d8422786c216c2112c3570b6108861ae85b0843f0d6c2d840eb81d616c2079c0f30b6103f607e85b0820b04142d840ff81fe16c210ec3650b6103be07785b08207040c2d840f981f216c2032c0650b6105c60b885b0843308642d8406380c616c205cc0b90b6102f605e85b0816b02d42d84095812a16c204dc09b0b6103d607a85b081db03b42d840e381c616c210bc40f15b1082e153802c83f7158c1b740c9877e032209cc1090271077e0ef81fa840711a418541f98f32004c38b41f58dc2004c36541f1867a1ba20f7c6890d2d07b601184a4833b200453440418b0a01020bec80d16ea205a0bcc179108904e630f827500261d9c3a6842b0daa2a2c13c8177080e0cec09c8a39023615140be819c83d7004c3a641e1867226d20ebc33b03ae273c2d1869a83bb15fc30f41d780262b6c3bb40f18a5e03c2085c10b0b610246048824483ab109c2ad83b4839f1c3433841c785e2071c3858836838f0b141658834826f04dc1418888830f0784473418591d60784481417f91d207844804179935e0b244d0416b9376212c16489a682d30cd419d41618b361eb20abc33901a5054e29a824482970b24406414780ba02720a0c12b02ae1a8c2d8413783ca07ac49c411d89b61b32089c1990111041e36288268203242448e850f124903ee48b89190a02240207bc91d075224a206ec01301b9) (ReplayFast.packedGroup 6 0x56e0a8811506d9055e44080b7895e111c39780b701010546006812c829f1c34085414789a201fa03ec07d0259039e08a80e280fb04541b6807d01c7064c05f407d848a0cec24f89c70746045420b836d01ce01f416c80e302ae26ba073c11505de01fc26984cb0dae039a0a1c2090abe01fa065c0cb021505061be83d6826f070c131412b8b1e1812094c489111d038e3608457091204a444780e2824b084401d4115813e00ce019861e81ef0f8c1f8830c81c7064c00a405f8672017a060c23d042a24f2040c1cb026e0b14446407f83260222027c1c10db60202012c5330255008e4cf896f0a0e266a010c47b08ee03c200fc26708c2098a009c43305d2033c2fa4007832600e402781050722050c0c98039009e03f408280890c16002405f8ba3072211ec14d837106f2010c00f800701e6040c0118235044206ec03f8177085200ec009816d02c60df41c18494802703040718013052a2612009c469154217742ef85b90b5a004c01280210006037c45440e3852a224a060c2951281013e01c802302f500e60c980f7018203dc0278193022a007c01f8039046a0494071808908f60a6c1bc890910d6234c4778925104e078c01285dd000616e406f4125822a00fc07b80390046086c1ee411581ee049419d804f0046064c3058187056211fc11f8a430c160624071808905c603e40dd87650966038c51d856b0e9a050436a40f7824a0cec02780230326091424f81470c16045412682b11486119c23f823f0432022407c81bb0eca240c475890b1246247c14a857f01ed04560a3802303260e442b5860b0676091424f8331022a0f1c15085450e7219da0a3c33b048a127c011833103260a840a382fb072204542a287390c8a06fc2b54147807e008c0c9824d02fa04940c9847b03ee051a092c33b078e049419881930542053c01f8015048202fc25d8245041e127c28b865f0cb2185c31c89e8829f182c103801501fe0bf43a8412583260024305814f024a0024305800f0046064c12682fd002a01e4033815082a72cc419d4151916e209c067886a824b002409240c184360e42027c0c1009e064c021860b02a20bf400a81c10236008c15081530c3e098c20d82670c7619140ad86d482a7064c0a8821907210546060804f0086182c0118193024a09340a7c09502f9049630581930316025407180888183010c17c8387055d013e021860b0046053c027815d04360932027c043029e290c1c4860b0182008c198819302a2038c04482e301f2013c1178b68809f064c07181bb00860ac422983bd0112020c157838506e2187c150812500b601641da855106760f1c0278607158e190c30d857f05d6011a0a8c1530489053e1c480430c16064c1c8821b022b091430f81b502a103060c980430c16008c0bf818505fa00540c481cd055a113425b82b306e2063411986a9022a053c3d280c10d8d0636021817f0317182c0c3c21b02b9061612682b10ea22d9c120415d83260e440ae417f8086182c0c9817f05fa03fc1588b67040d05fe021860b032605f610c808882db250c44a88c7133a210c035802481b71f543e880cf0fb101d645088cd019e2122011c075048a086c03a8245043a008c006819302ba133c1588007001200fc01c80c501b505760448207007e097a0acc55501b9055603c8051018901d603a807701ba2ce419d4075843201d20a9c61f02a30e4c0a6c49f067501d627d81930722051c23d84770112081c01f80750ea2087c0a180f90376150c2d74147856200fc04b414381fa0414044847b012d04fe014813d8b56024a09dc06100ed04e60718244826b187c06cc0d904c504b60bb801c825716041224013802605f2093c01316e9048e0098b728243004c0e440b1802602c208fc0130299013e009804e804b004c012410980260f52010c01300410406009827a81ef004c13b40e18026287206fc0130245024e009809281bb004c37f40d180261c62064c0130e2502ee00987088173004c37640b788f6135a05ac18b0312158c13180b5049609244af40b5831606242b1842104c5029610d811281470f34159408b812226f2016c0130059017e1a580b680af05ec00e403b80261c0a016c2130e05004e06e815d0076017c17280df0026015c3a6813f0076015c0b9802d082a0f3402f81c500c2028c052824501160b9419d81350b9616cc0c98a810d5e046c10784e70d3a1a0c05d40a5805a004c01184410f71028e01d8057005a004c1ec84410ead017e01d802d00260294312805f048a008c064405f80760294312805702e600b4009834f123a034c1a98772807703740c9821901720adc02f802d0146004c36a87730792104416b833301a21ddc1e68415016a0384044803b01fa03dc2a6838b137e07744d540f7805a0ac41cc40e1897618441508398816b004c068877700ae0cec24f80b504890346009805f0ee61b5402b886d0e99017e02f802d06f20034122833b093e0f1c05c82b70672037411382e5083a004c36a819301a20a94166861913e6169c33580e081a30cec00987f302b21d9a05cc01301721b52064c00d0f5902e619d861f014a04ac05c85930d4902e601680d3043e195205ac7610059029602b81ea8147187c01680a3044e004c3b9802d01460874198821f048a12fc2098057005a004c3a680d305ae0adc19d8b87078e))) (q (q (ReplayFast.packedGroup 6 0x24a44778255125500c60048033001605ec0508193019e019c02980490372244c47888ef124a00c405340c783e2031c0fa40cf8066001a065c4fb0499030e27d8366812313ec04840c189f61292056c4fb015901c60388244817b091c5d140ab848e02aa04bc4fb012d02de27d811c814b076c12240a38772098a04fc4fb0749027611a824481270bfc131401180220912045c4fb09b5021e27d837a810313ec372407f94aa098a03ec669048901ee3b0824480eb146c122406f89f62e92027c4fb1735011627d820080832dfc13140378db6098a015c4fb09b1007e27d854280330d5412240178af2098a00ac4c90489004e28f8244801f133c122400d8a460912004c00d0066002426980a4801b00240078475089a003401984d3033200543d4844b086a001c005801302aa2d943068a550121004e004800f08ea003401984d303320054225843500160d4c04481b3048a001c306816b09fa05ec492400f80121134006803309a6066400a80890f52112c21a80070c3e002c24181b702c21f9c222800f06a605ea007c3310139003601980070012134c18986370016003c0448015001a005c20b835315e2187c211844b04520674009808b016228dc048807a802711d40db8012802f002c0bd8016801b005c005800d02f5005e0198007001e0b94489801910d5003e01981990013002400f80750066001c005800f01860144020819a801f003c1aa824500ea00cc003809f002e00dc0fb804f0056216c428885f00de21740d081a3010e2012015c00b05ca00ac03e88e31156011403681a1012616a4470407d805611c40c881210bbe22b42d6807c809f002c17288b110c6239c47a80cf0242207c24e81b7121d00de0078355013e005c03a8033000e0b94435803711622444473806b027e0a6201bc07500660b9400cc02b11de22dc0408190802f00cc00381ff03e615ec31b8036801f007c03a800b16ca02c445b4009803e00cc005800f0012005c00c82dd00fe2d94027813480ff0064004800f00ea00cc00382e506aa04d436d81c1013e00dc2bd81ff122621ac477807f11f900de1aa8425013e00dc03a8033000e0b940ff82d50fa61f843fd807f0fb5027e04f800a803f007c0518075016b00cc0038041836a041a00fc01f06aa028c12280750066001c17281a9036e244c4358041124a23bc01581f7049e24a42ef84fd0b5a24ac049832100d622da011c6470045028e005801f06aa027e122802d00ea242201bc1a70029007e005801f046601d401980070016134431b821b011208240cd8155006e059c099806680eb007c0bd800a803f00cc0038331001600341a98245013e007c21d809d0676127c05180db00ea1294245848d091207542ca816302e5028e006824500160cc4019800706a6027c00f809d0676127c20b8b650486057c0b28101016a1bd43ff899d0912067204ec245005a024427a88a50c1a21344d480cf0932018416085a503e9007e00f813b0015007e04f800d06a6002c05b80a30c3e129424481b5013a2d9400f803a814700341a980a2816f027c0068245029a2082051c0910ccd027e04f84bb00ba003412283530662002c016833b078e127c309851703ea095c32f409f8016028c006809e814706c40db8088813f0914016833b093e06cc4c2408b848a0534466408180d604f203fc471024101f6035809280bf1b6440a4045903222ac067885a8083249447788fd10d61274090400b808a0104005822b02a60912022c0450326002c113822b048a01040818105008a0c0411281bb0a8603f4044814d09a6132c177808b02ee0bfc1694045801603f4115810506d90106022809f0932002c1158245044e0894198805f097611cc26581290c3e0104177856b169e191c32d8511012200ec36b812a808312ec24c82450662083c020405f808a0864022809f035e0222022c499001608ac12282270662187c09284c10083145c32f864900472d3c2b5400b801600cc10c400b822a01040058023008a105c221814308f6017c27a8745028a284c1e9819301da06ea02fc023022a011420b814308f603644e38655090e00940518b5101950116022805f0259011600581150182064c03f812c8047010408a800b061e0114265807d0102008c27a84f1057202f408f82588047002c020808100fa091402f811f0045020603e8041022a002c20b80d9061a047c16c84f50122267a03ec11501ee24d418780410016091403e80bf0102108c20b814105b213d404881e101a5020603e804500820a4c03fc00b0082045402f84f50d4e02f415c405f8016010402f80bd0d61017e122809100be26d203ec193008b045418781570017010408a800d028e002c1878045010205bc06a810c808b04540a3800b061e176c44081b1029d010608a82ef0082051c005830f073a010408a814700160c3c03e828d04462202020c07d01b2010414682d28083045403e80d9016e0914020804506da064c3a1810b041606e4539833a808b109c2bc81490a7e01fc26985ef06e20aca020c115016e002402282ab0082022405f834702b903660b883a0816f045449a82ef061e036405f84af016e134c36b8591022a0c3c06c80bf016e03dc49a807d084e0a34102841705a5036608a830f088e01f429c826101cd01f608a861f02a201f40ad80d902bb01fc26984cb03f5) (ReplayFast.packedGroup 6 0x6bc0da808a802300140058009137e020410c800101c5002e0058643002200b419f856a802300b40048047136e020c25d804715560204003800d96fa02ea005c0830976187c0168047042d00262a2800d093211d430f833b072a199400881af011a020c005800900de0242005c02d0046016410b4009802200340d7839f011a020c2a284990c3e0cec1ca866d0c92199423a809b012200241bb848907320de4013800b12a2269c1988217054900460da800d806a187c19d80050472005c10c800d08f2013c037805500e6009407c80eb01fa06ec015819f00b60b7c04b400d806a001430f833b0472005c10c800d01fa007a006c0050c3e0cec01a8239002e0864103808701360254118823b01e20ad4006812d153e1e9403181bb005e028c03e400d8472001430f833b006a005c10c808701360254118823b0a8a003400d83950cca19d4014801100c603d43d2803701f6046200bc08104d60e7c02e801701fe01c201ac00504720234044821880570e6400384de805315bc133801700b20a5a013c61f0bf201fa00fc929121201844924011838e05e4020804901d1001600a803a800302040fe80110002019c0028469003e049c44e88a5000e22640c885d90bc62d8443d84931722052a00fc027003e040c07788b6804f020400f80070932035c040800100ce00ac0fb8499006a03cc495401f803e004424c817900020014033808103fa07dc085802703c617742dc84690246000c0148011093211ec018809300860de401f80df11b9009e04081fd0022126401f889a803f004400f88ca800b00ac00880051295007e076891c800b0014081802b11dd00160008067010207f401581f70932001400383c5006a014400f831710620b24013887111720384035804b0165014624c81ba806b294c0dd40058002019c04081fd005607dc0088499021600fc4a44001810200ac0fb8941010207f400081f70022222c002880902062182002c08103ee00040fe80111116001c16488888003020425781f7093200040028077038d00160408005010207dc003806b006a22fc07988fe806b01ac24c808103ee000400382c900be03cc40e4001805602040fe81f7011a0002002c469024500062348081024e004404081f7095e01dc03d84690002230408188ae800300a404081fd005607dc0c480ef00f225f449081230bb2000400185c700a2001446b80350f4a045c4b685370156060a03dc97101de22fa008c041058a004404081f7095e01dc4ba403f805602040fb81ac8023010401f8989001e0864023801080ef11ec02a4015802a019600d833a8043152c05d4015801e008403280770c3e0cec1e5809d002a01ec32c85550c722c841ca811b0a8a152c32680d0813b0164016402182f615ac01080991239002e18d800a8013002415840998012032c005409780160024061409380120a6a048c0c10015023e00481f8811b002c00480ac8117002c00480968113002405b800a810f002c004809e81030024045800a80ff0024043800a80fb0204005406f80160024037404f8012013c005404580120114005407b8cc2002a03ac513001501ce005800916ad00ae0058009005501c64fd800a803f007c00540678a0a002a032c21300150186285800a80bb13040054059897e002a02ac0091436002a029c0090f05013600480728093143400540478682002a020c50f001500fe284800a80730d1400540238692002a010c35100150076288800a8037127c00540198696002a00bc0090ee5005628b800a802700243c24011801209ac3b9400f80160d24016400b8076002c2b5800f00220322005c00901ba187c005800f008e0c54064400f803602e406e8009001e002c0ba801d011a001c48987ed0fd204bc2b583c10676004c18f80468027155432086450c720afc549400f801602bc0588b65116e05cc005400d801200fc15782b108fe1932005c03b002a187c1338271003a006400b800d027203e4177800f0026002c11c822d00fa024a009c2ef013a029404486d700e9003601d826b0272003401080230326004c0dd4023801a00544894021827200544898009007211dc088809b0561004e00a813900720084570810e801b0a8400a8023123a003408380131255003600a8023123a0a8400c8583104e041c09c8015001a24a448481a511e201340544023802a0cc400e4021801200840324019804600642b540238076008c03b403180122bd200ac03b002a10ac018817700360322018c015067600b419f80770ae60372016c009008d008e30f83730c82291c06e8b450191005600a833a803301c401d40158ad6187c0b8807b0012011c05d81590c65003e0078112801704dc00a8208801300641298023001205a40054023803206e40da82530012002c1a7868712fe084c36a40198012015c005400986760024129800b005a006427089dd0cbe171430b863f00ed0066005800906a6094c00c833b0c3e00ec03b82870c2a023c133807e803300b419d849f018e02445ae898b137a01840db884c8013002c0bd8009016a0062004c019041e002430f80830662002c02e80e50b6a008a00cc019001600b4484401980120c0c01980cd05ee00640508099019e002c172819302f600c402480410f4a03140bd813101620bb2020c1bb02f6015402c82ed01620aa402040498026)) (q (ReplayFast.packedGroup 4 0x1941c94001800202040c940018006000400b80048007001c040800b002e019400680010c3e002419d854b001e00f42ec85dd0bd616e4008822f0102237c04280df00060604091896703fa2282008c0170c3e002c032833b00120204007803d0bb2171c2f58547000e08640068001130a26440de896703fa22840918069000602f40c1400f802e01944a7400d88de11b44a240078c3e0054005800902122df404c801e800b138404080070076005410c8024800300340008045010207dc005861f06761524002800f04310016040847b00e6001c4a48965113601b40028122801b0004107800b0c3e0024006802d002a008c03a840f0021003600080810431000600580810976187c004801903fa022c23d801d004e0004009800c804f0054084801f96fa015a00ec0090c3e002c00c808103fa022c23d84bb0662007c032802d081e005400e80118cbe1924008401f866212ec000800d803a196431c833b0a9600340268b81011d003632f8649081e0f0c006856a80371054003843c803302fc01d80190036007c00a80bf002e05e407a891c803f005400b80fd01f2041a00dc76b017d006605f80810076005404d800b0c3e00240188013808e00640098b7d00a6152c19d401780de11cc0484011867604241e18b7d0ad5002e005801108e6) (ReplayFast.packedGroup 1 0x833b0006126430f856b005a101401c885501b900060198009000a187c04e833b0002187c0048021138500165be83cd0035000e000861f0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16306 : (runProg 6 (evenMask 217) (s16306,get4 s16306 0) p16306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h36 h64 h78 h84 h87 h90 h92 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u90 (R u84 Z1441 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1450 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1453 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1454 84) 90) 92)
  have u94 := (R u30 Z1519 30)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s16306 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6628 u64 64) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1137,(R u45 Z2330 45),Z3616⟩,⟨⟨Z244,Z6967,Z244,Z244⟩,Z1578,(R u113 Z2558 113),Z3883⟩,⟨⟨Z396,(R Z7337 u16 16),Z396,Z396⟩,Z1984,Z2844,(R (R (R Z5104 u23 23) u78 78) u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7678,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2178,(R Z3179 u64 64),(R (R (R Z5550 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6774 u16 16),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1254,(R u45 (R u43 Z2395 43) 45),Z3680⟩,⟨⟨Z292,(R (R Z7030 u64 64) u128 128),Z292,Z292⟩,Z1731,(R u84 Z2661 84),(R Z4514 u96 96)⟩,⟨⟨Z472,(R Z7389 u16 16),Z472,Z472⟩,Z2032,Z2873,(R (R Z5146 u78 78) u126 126)⟩,⟨⟨(R u84 Z1021 84),(R (R Z7822 u64 64) u128 128),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u43 Z2225 43),Z3326,(R (R (R Z5670 u91 91) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6858,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1383 u28 28),(R Z2484 u128 128),Z3758⟩,⟨⟨Z344,Z7112,Z344,Z344⟩,(R u36 Z1841 36),Z2749,(R Z4903 u126 126)⟩,⟨⟨(R u45 Z631 45),(R (R Z7433 u64 64) u128 128),(R u45 Z631 45),(R u45 Z631 45)⟩,(R u36 Z2061 36),(R u113 Z2937 113),(R Z5183 u78 78)⟩,⟨⟨Z1076,(R (R Z7850 u64 64) u128 128),Z1076,Z1076⟩,(R u43 (R u36 Z2247 36) 43),Z3434,(R Z5779 u96 96)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z6920 u16 16),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1518,(R u113 Z2518 113),Z3854⟩,⟨⟨Z372,(R Z7293 u16 16),Z372,Z372⟩,(R u109 Z1931 109),Z2787,(R (R Z5014 u76 76) u96 96)⟩,⟨⟨Z755,(R (R Z7611 u64 64) u128 128),Z755,Z755⟩,Z2090,(R (R Z3074 u28 28) u64 64),(R (R (R Z5421 u23 23) u87 87) u96 96)⟩,⟨(R u30 Z1106 30),(R u45 Z2312 45),Z3496,(R Z6266 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6719,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1145 u94 94),(R u45 Z2334 45),Z3637⟩,⟨⟨Z257,Z6975,Z257,Z257⟩,Z1588,(R u113 Z2602 113),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z401,(R (R (R Z7342 u16 16) u64 64) u128 128),Z401,Z401⟩,Z1988,Z2852,(R (R (R Z5109 u23 23) u78 78) u87 87)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7684 u64 64) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2201,(R Z3235 u64 64),(R (R Z5565 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6780,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1299,(R u109 (R u107 Z2421 107) 109),Z3686⟩,⟨⟨(R Z297 u78 78),(R (R Z7052 u64 64) u128 128),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1775,(R u49 Z2694 49),(R Z4567 u96 96)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z2044,Z2885,(R (R (R Z5154 u78 78) u96 96) u124 124)⟩,⟨⟨(R u84 Z1027 84),(R (R Z7831 u64 64) u128 128),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u107 Z2229 107),Z3372,(R Z5711 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z6877 u64 64) u128 128),Z88,Z88⟩,(R u30 Z1467 30),(R u49 Z2505 49),Z3762⟩,⟨⟨(R Z351 u87 87),(R (R Z7157 u64 64) u128 128),(R Z351 u87 87),(R Z351 u87 87)⟩,(R u36 Z1853 36),Z2764,(R (R Z4913 u76 76) u78 78)⟩,⟨⟨(R u109 Z660 109),Z7476,(R u109 Z660 109),(R u109 Z660 109)⟩,Z2065,Z2957,(R (R (R Z5223 u23 23) u87 87) u91 91)⟩,⟨(R Z1091 u87 87),(R u43 (R u36 Z2251 36) 43),Z3452,(R (R Z5787 u96 96) u124 124)⟩⟩,⟨⟨⟨Z194,(R Z6928 u16 16),Z194,Z194⟩,(R u30 Z1527 30),(R u49 Z2526 49),Z3861⟩,⟨⟨Z381,(R Z7301 u16 16),Z381,Z381⟩,Z1965,Z2816,(R (R Z5020 u76 76) u96 96)⟩,⟨⟨Z773,(R (R Z7629 u64 64) u128 128),Z773,Z773⟩,(R Z2100 u100 100),(R (R Z3078 u28 28) u64 64),(R (R (R (R Z5530 u23 23) u87 87) u91 91) u126 126)⟩,⟨Z1111,(R u109 Z2317 109),Z3506,(R (R (R Z6289 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6733,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1216,(R u45 Z2338 45),Z3653⟩,⟨⟨Z268,Z6980,Z268,Z268⟩,(R (R (R Z1620 u87 87) u91 91) u96 96),(R u113 Z2613 113),(R (R Z4150 u78 78) u96 96)⟩,⟨⟨Z405,(R Z7379 u16 16),Z405,Z405⟩,Z1993,(R Z2861 u64 64),(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126)⟩,⟨⟨(R Z906 u20 20),(R (R Z7726 u64 64) u128 128),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2205,(R Z3260 u128 128),(R (R (R Z5582 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6792 u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 (R u90 Z1337 90) 92),(R (R Z2458 u16 16) u64 64),Z3712⟩,⟨⟨Z309,(R Z7061 u16 16),Z309,Z309⟩,(R Z1780 u100 100),(R u113 Z2718 113),(R (R Z4756 u78 78) u91 91)⟩,⟨⟨(R u107 Z551 107),Z7417,(R u107 Z551 107),(R u107 Z551 107)⟩,Z2049,(R Z2890 u128 128),(R Z5167 u78 78)⟩,⟨⟨(R u84 Z1031 84),Z7837,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u107 Z2239 107),Z3392,(R Z5763 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6885 u16 16),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1506,(R u113 Z2509 113),Z3813⟩,⟨⟨Z356,(R (R Z7172 u64 64) u128 128),Z356,Z356⟩,(R u36 Z1862 36),Z2776,(R (R (R Z4919 u76 76) u78 78) u126 126)⟩,⟨⟨(R u30 Z679 30),(R (R Z7485 u64 64) u128 128),(R u30 Z679 30),(R u30 Z679 30)⟩,Z2069,Z2999,(R (R Z5234 u23 23) u87 87)⟩,⟨Z1096,(R u45 Z2300 45),Z3463,(R (R Z6026 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6939,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u30 Z1534 30),(R u49 Z2532 49),Z3866⟩,⟨⟨Z387,(R (R (R Z7319 u16 16) u64 64) u128 128),Z387,Z387⟩,Z1972,(R Z2835 u87 87),(R Z5065 u78 78)⟩,⟨⟨Z812,Z7667,Z812,Z812⟩,(R u109 (R u107 Z2129 107) 109),(R u45 Z3117 45),(R (R (R Z5540 u23 23) u87 87) u126 126)⟩,⟨(R u30 Z1115 30),(R u109 Z2322 109),Z3555,Z6302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6764 u16 16),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u84 Z1239 84),(R u109 Z2360 109),Z3660⟩,⟨⟨Z283,(R (R Z7021 u64 64) u128 128),Z283,Z283⟩,(R u49 (R u1 Z1688 1) 49),Z2628,(R (R (R Z4384 u23 23) u87 87) u96 96)⟩,⟨⟨Z455,(R Z7385 u16 16),Z455,Z455⟩,Z2017,Z2867,(R (R Z5132 u78 78) u91 91)⟩,⟨⟨(R u90 Z927 90),Z7803,(R u90 Z927 90),(R u90 Z927 90)⟩,(R u43 Z2217 43),Z3317,(R (R Z5664 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6824,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u92 (R u90 Z1348 90) 92),Z2476,Z3722⟩,⟨⟨Z331,Z7075,Z331,Z331⟩,(R u107 Z1827 107),(R u113 Z2726 113),(R (R (R Z4816 u23 23) u87 87) u96 96)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z7427,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,(R u36 Z2055 36),(R u113 Z2921 113),(R Z5174 u78 78)⟩,⟨⟨(R u92 (R u84 Z1035 84) 92),Z7843,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,(R u43 Z2243 43),Z3417,(R Z5768 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6916 u64 64) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1514 u94 94),(R u113 Z2513 113),Z3828⟩,⟨⟨Z363,(R (R Z7237 u64 64) u128 128),Z363,Z363⟩,(R u109 Z1918 109),Z2783,(R (R (R Z4992 u76 76) u91 91) u96 96)⟩,⟨⟨(R Z746 u16 16),Z7574,(R Z746 u16 16),(R Z746 u16 16)⟩,Z2083,(R u107 Z3037 107),(R (R Z5274 u96 96) u124 124)⟩,⟨Z1101,(R u45 Z2308 45),Z3488,(R (R Z6166 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6945 u64 64) u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1572,(R u113 Z2553 113),Z3876⟩,⟨⟨Z392,(R Z7327 u16 16),Z392,Z392⟩,Z1980,(R Z2839 u87 87),(R (R Z5071 u78 78) u126 126)⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z7674,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,Z2155,(R u109 Z3147 109),(R (R (R Z5546 u23 23) u87 87) u96 96)⟩,⟨Z1127,(R u109 Z2326 109),Z3578,(R (R Z6348 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6713,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1140,(R u45 Z2331 45),Z3618⟩,⟨⟨Z247,Z6969,Z247,Z247⟩,Z1579,Z2574,Z3884⟩,⟨⟨Z397,(R Z7338 u16 16),Z397,Z397⟩,Z1985,Z2846,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7679,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2192,Z3211,(R (R Z5560 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6775 u16 16),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1279 u26 26),(R u109 (R u107 Z2409 107) 109),Z3682⟩,⟨⟨(R Z294 u78 78),(R (R Z7033 u64 64) u128 128),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u36 Z1742 36),(R u84 Z2667 84),(R Z4515 u96 96)⟩,⟨⟨(R Z484 u26 26),(R Z7390 u16 16),(R Z484 u26 26),(R Z484 u26 26)⟩,Z2038,Z2878,(R (R Z5149 u78 78) u96 96)⟩,⟨⟨(R u84 Z1022 84),Z7823,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u107 Z2226 107),Z3327,(R (R Z5671 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6862 u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1384 u28 28),(R Z2485 u128 128),Z3759⟩,⟨⟨(R Z347 u87 87),Z7113,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u36 Z1847 36),Z2754,(R (R (R (R Z4907 u23 23) u76 76) u78 78) u87 87)⟩,⟨⟨(R u45 Z634 45),(R (R Z7467 u64 64) u128 128),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u36 Z2062 36),Z2942,(R (R Z5185 u78 78) u126 126)⟩,⟨⟨Z1077,(R (R Z7851 u64 64) u128 128),Z1077,Z1077⟩,(R u43 Z2248 43),Z3436,(R (R Z5781 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z6925 u16 16),(R u84 Z173 84),(R u84 Z173 84)⟩,(R u30 Z1521 30),(R u113 Z2519 113),Z3858⟩,⟨⟨(R Z375 u16 16),(R Z7294 u16 16),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1939,Z2795,(R (R Z5015 u76 76) u96 96)⟩,⟨⟨Z756,(R (R Z7617 u64 64) u128 128),Z756,Z756⟩,Z2091,(R (R Z3075 u28 28) u64 64),(R (R (R Z5429 u23 23) u87 87) u126 126)⟩,⟨Z1107,(R u109 Z2314 109),Z3498,(R Z6274 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6724,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1146 u94 94),(R u45 Z2335 45),Z3639⟩,⟨⟨Z262,Z6976,Z262,Z262⟩,Z1591,(R u113 Z2603 113),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z402,(R Z7372 u16 16),Z402,Z402⟩,Z1990,Z2853,(R (R (R Z5110 u23 23) u78 78) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7686 u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2202,(R Z3236 u64 64),(R (R (R Z5570 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6781,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1306 u91 91),Z2435,Z3707⟩,⟨⟨(R Z298 u78 78),(R Z7053 u16 16),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1776,(R u113 Z2708 113),(R (R Z4582 u96 96) u126 126)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z519 43),(R u43 Z519 43)⟩,Z2046,(R Z2887 u128 128),(R (R (R Z5155 u78 78) u96 96) u126 126)⟩,⟨⟨(R u84 Z1028 84),Z7833,(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R u107 Z2230 107),Z3375,(R (R Z5715 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6880 u64 64) u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u30 Z1468 30),(R u113 Z2506 113),Z3763⟩,⟨⟨(R Z352 u87 87),(R (R Z7162 u64 64) u128 128),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u36 Z1856 36),Z2770,(R (R Z4914 u76 76) u78 78)⟩,⟨⟨(R u109 Z663 109),(R (R Z7478 u64 64) u128 128),(R u109 Z663 109),(R u109 Z663 109)⟩,(R u36 Z2066 36),Z2958,(R (R Z5224 u23 23) u87 87)⟩,⟨Z1093,(R u43 Z2252 43),Z3454,(R (R Z5788 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u30 Z1528 30),(R u49 Z2529 49),Z3862⟩,⟨⟨Z383,(R Z7302 u16 16),Z383,Z383⟩,Z1966,Z2818,(R (R Z5056 u76 76) u126 126)⟩,⟨⟨Z774,(R (R Z7632 u64 64) u128 128),Z774,Z774⟩,(R Z2101 u100 100),Z3105,(R (R (R Z5531 u23 23) u87 87) u91 91)⟩,⟨(R u30 Z1112 30),(R u109 Z2319 109),Z3517,(R (R (R Z6290 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6735,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1221,(R u45 Z2339 45),Z3654⟩,⟨⟨Z272,(R (R Z6981 u64 64) u128 128),Z272,Z272⟩,(R (R (R Z1623 u87 87) u91 91) u96 96),(R u113 Z2614 113),(R (R Z4151 u78 78) u96 96)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1994,(R Z2864 u64 64),(R (R (R Z5114 u23 23) u78 78) u87 87)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z7797,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,Z2206,(R Z3261 u128 128),(R (R (R (R Z5584 u23 23) u87 87) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6806,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u90 Z1341 90),(R (R Z2459 u16 16) u64 64),Z3715⟩,⟨⟨(R Z323 u23 23),(R Z7062 u16 16),(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1781 u100 100),(R u113 Z2719 113),(R (R Z4758 u78 78) u96 96)⟩,⟨⟨(R u107 Z556 107),Z7418,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u36 Z2050 36),(R Z2891 u128 128),(R Z5168 u78 78)⟩,⟨⟨(R u92 (R u84 Z1032 84) 92),(R (R Z7839 u64 64) u128 128),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,(R u107 Z2240 107),Z3394,(R Z5764 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6889,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1507,(R u113 Z2510 113),Z3823⟩,⟨⟨Z357,(R (R (R Z7187 u16 16) u64 64) u128 128),Z357,Z357⟩,(R u36 Z1863 36),Z2779,(R (R Z4920 u76 76) u78 78)⟩,⟨⟨(R u30 Z688 30),Z7570,(R u30 Z688 30),(R u30 Z688 30)⟩,Z2077,(R u43 Z3005 43),(R Z5269 u96 96)⟩,⟨(R u30 Z1097 30),(R u45 Z2301 45),Z3464,(R Z6038 u16 16)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6940,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u30 Z1535 30),(R u113 Z2549 113),Z3868⟩,⟨⟨Z388,(R Z7320 u16 16),Z388,Z388⟩,Z1975,(R Z2836 u87 87),(R Z5066 u78 78)⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),Z7668,(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,(R u109 (R u107 Z2139 107) 109),(R u45 Z3121 45),(R (R (R Z5543 u23 23) u87 87) u96 96)⟩,⟨Z1122,(R u109 Z2323 109),Z3557,Z6325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6766 u16 16),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 Z1240 84),(R u45 (R u43 Z2383 43) 45),Z3672⟩,⟨⟨Z285,Z7024,Z285,Z285⟩,(R u113 (R u65 Z1714 65) 113),(R u36 Z2636 36),(R (R (R Z4414 u23 23) u87 87) u126 126)⟩,⟨⟨Z459,(R Z7386 u16 16),Z459,Z459⟩,Z2018,Z2869,(R (R Z5134 u78 78) u91 91)⟩,⟨⟨Z936,(R (R Z7807 u64 64) u128 128),Z936,Z936⟩,(R u43 Z2222 43),Z3322,(R (R Z5665 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6828 u64 64) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u92 (R u90 Z1349 90) 92),Z2479,Z3735⟩,⟨⟨Z333,Z7076,Z333,Z333⟩,(R u107 Z1828 107),Z2734,(R (R (R Z4824 u23 23) u87 87) u126 126)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z7428,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,(R u36 Z2056 36),(R u113 Z2924 113),(R (R Z5176 u78 78) u126 126)⟩,⟨⟨(R u84 Z1038 84),(R (R Z7845 u64 64) u128 128),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u43 (R u36 Z2244 36) 43),Z3418,(R Z5769 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6917 u16 16),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1515 u94 94),(R u113 Z2515 113),Z3829⟩,⟨⟨Z365,(R (R Z7277 u64 64) u128 128),Z365,Z365⟩,(R u109 Z1924 109),(R Z2784 u126 126),(R (R (R Z5000 u76 76) u91 91) u126 126)⟩,⟨⟨(R Z747 u16 16),Z7576,(R Z747 u16 16),(R Z747 u16 16)⟩,Z2084,(R u107 Z3042 107),(R (R Z5275 u96 96) u126 126)⟩,⟨Z1102,(R u45 Z2309 45),Z3491,(R Z6234 u16 16)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6958 u64 64) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1573,(R u113 Z2554 113),Z3880⟩,⟨⟨Z393,(R Z7328 u16 16),Z393,Z393⟩,Z1981,Z2840,(R Z5072 u78 78)⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),Z7675,(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,Z2175,(R u109 Z3150 109),(R (R (R Z5547 u23 23) u87 87) u96 96)⟩,⟨Z1128,(R u109 Z2327 109),Z3601,(R (R Z6446 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6715 u16 16),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1142 u94 94),(R u45 Z2332 45),Z3619⟩,⟨⟨Z255,(R (R Z6970 u64 64) u128 128),Z255,Z255⟩,Z1582,(R u49 Z2579 49),Z3885⟩,⟨⟨Z399,(R Z7339 u16 16),Z399,Z399⟩,Z1986,Z2847,(R (R (R Z5107 u23 23) u78 78) u87 87)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7681 u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2196,(R Z3232 u64 64),(R (R Z5561 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6776 u16 16),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u90 Z1286 90),(R u109 (R u107 Z2419 107) 109),Z3683⟩,⟨⟨(R Z295 u78 78),(R (R Z7035 u64 64) u128 128),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1756,(R (R Z2675 u100 100) u124 124),(R Z4546 u126 126)⟩,⟨⟨(R u90 Z495 90),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u90 Z495 90),(R u90 Z495 90)⟩,Z2041,Z2879,(R (R Z5151 u78 78) u96 96)⟩,⟨⟨(R u92 (R u84 Z1024 84) 92),Z7825,(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,(R u107 Z2227 107),Z3337,(R (R Z5707 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6873 u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1385 u28 28),(R Z2486 u128 128),Z3760⟩,⟨⟨(R Z349 u87 87),(R (R Z7117 u64 64) u128 128),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u36 Z1849 36),Z2757,(R (R (R Z4909 u76 76) u78 78) u91 91)⟩,⟨⟨(R u109 Z657 109),Z7469,(R u109 Z657 109),(R u109 Z657 109)⟩,Z2063,Z2946,(R (R (R Z5190 u78 78) u124 124) u126 126)⟩,⟨(R Z1089 u87 87),(R u43 Z2249 43),Z3437,(R (R Z5784 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z6926 u16 16),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u30 Z1522 30),(R u113 Z2521 113),Z3859⟩,⟨⟨(R Z379 u16 16),(R Z7295 u16 16),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1943,(R Z2809 u23 23),(R (R Z5017 u76 76) u96 96)⟩,⟨⟨Z758,Z7620,Z758,Z758⟩,Z2095,(R Z3076 u28 28),(R (R (R Z5521 u23 23) u87 87) u91 91)⟩,⟨(R u30 Z1109 30),(R u109 Z2315 109),Z3500,(R Z6278 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6730 u64 64) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1147 u94 94),(R u45 Z2336 45),Z3641⟩,⟨⟨Z263,Z6977,Z263,Z263⟩,Z1614,(R u113 Z2604 113),(R Z4146 u78 78)⟩,⟨⟨Z403,(R (R (R Z7376 u16 16) u64 64) u128 128),Z403,Z403⟩,Z1991,Z2856,(R (R (R Z5111 u23 23) u78 78) u87 87)⟩,⟨⟨Z883,(R (R Z7687 u64 64) u128 128),Z883,Z883⟩,Z2203,Z3252,(R (R (R Z5575 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6786,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 (R u90 Z1335 90) 92),(R Z2456 u64 64),Z3708⟩,⟨⟨(R Z299 u78 78),(R Z7055 u16 16),(R Z299 u78 78),(R Z299 u78 78)⟩,(R Z1778 u100 100),(R u113 Z2713 113),(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z522 43),(R u43 Z522 43)⟩,Z2047,(R Z2888 u128 128),(R (R Z5156 u78 78) u96 96)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),Z7834,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,(R u107 Z2233 107),Z3378,(R Z5761 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6882 u64 64) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u30 Z1471 30),(R u113 Z2507 113),Z3764⟩,⟨⟨Z353,(R (R Z7166 u64 64) u128 128),Z353,Z353⟩,(R u36 Z1858 36),Z2772,(R (R Z4915 u76 76) u78 78)⟩,⟨⟨(R u109 Z664 109),Z7479,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u36 Z2067 36),(R u90 Z2992 90),(R (R (R Z5225 u23 23) u87 87) u96 96)⟩,⟨(R Z1094 u87 87),(R u107 Z2269 107),Z3460,(R Z5837 u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6933,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u30 Z1529 30),(R u49 Z2530 49),Z3863⟩,⟨⟨Z384,(R Z7303 u16 16),Z384,Z384⟩,Z1967,Z2819,(R (R (R Z5059 u23 23) u78 78) u87 87)⟩,⟨⟨Z775,Z7637,Z775,Z775⟩,(R u45 (R u43 Z2103 43) 45),(R u45 Z3108 45),(R (R (R Z5532 u23 23) u87 87) u96 96)⟩,⟨(R u30 Z1113 30),(R u109 Z2320 109),Z3547,(R (R (R Z6291 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6736,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1222 u20 20) u23 23),(R u109 Z2356 109),Z3656⟩,⟨⟨Z276,(R (R Z7015 u64 64) u128 128),Z276,Z276⟩,(R u30 Z1627 30),(R u113 Z2616 113),(R (R Z4182 u78 78) u126 126)⟩,⟨⟨(R u65 Z437 65),(R Z7383 u16 16),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1995,(R Z2865 u64 64),(R (R (R Z5128 u78 78) u91 91) u96 96)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z7798,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,(R u43 Z2213 43),(R Z3262 u128 128),(R (R (R Z5586 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6822,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z1342 90),(R (R Z2460 u16 16) u64 64),Z3716⟩,⟨⟨Z328,(R Z7063 u16 16),Z328,Z328⟩,Z1782,(R u113 Z2720 113),(R Z4762 u78 78)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z7419,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z2052,(R Z2892 u128 128),(R Z5171 u78 78)⟩,⟨⟨(R u92 (R u84 Z1033 84) 92),(R (R Z7841 u64 64) u128 128),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,(R u107 Z2241 107),Z3395,(R (R Z5766 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6895,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1509,(R u113 Z2511 113),Z3825⟩,⟨⟨Z359,(R (R Z7226 u64 64) u128 128),Z359,Z359⟩,Z1890,(R Z2781 u126 126),(R (R (R (R Z4969 u23 23) u76 76) u87 87) u96 96)⟩,⟨⟨(R Z693 u16 16),Z7572,(R Z693 u16 16),(R Z693 u16 16)⟩,Z2078,(R u43 Z3009 43),(R Z5270 u96 96)⟩,⟨Z1098,(R u45 Z2306 45),Z3465,(R (R Z6098 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6941,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u30 Z1539 30),(R u113 Z2550 113),Z3874⟩,⟨⟨Z390,(R Z7325 u16 16),Z390,Z390⟩,Z1976,(R Z2837 u87 87),(R Z5067 u78 78)⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z7672 u64 64) u128 128),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,(R u109 (R u107 Z2140 107) 109),(R u109 Z3143 109),(R (R (R Z5544 u23 23) u87 87) u96 96)⟩,⟨Z1124,(R u109 Z2324 109),Z3572,Z6334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6767 u16 16),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1243,(R u45 (R u43 Z2393 43) 45),Z3674⟩,⟨⟨Z286,(R (R Z7026 u64 64) u128 128),Z286,Z286⟩,(R u113 (R u65 Z1720 65) 113),(R u36 Z2640 36),(R (R (R Z4416 u23 23) u87 87) u126 126)⟩,⟨⟨Z460,(R (R (R Z7387 u16 16) u64 64) u128 128),Z460,Z460⟩,Z2020,Z2870,(R (R (R Z5136 u78 78) u91 91) u126 126)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z7811 u64 64) u128 128),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R u43 Z2223 43),Z3323,(R (R Z5666 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6856,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u90 Z1353 90),(R Z2482 u128 128),Z3737⟩,⟨⟨Z335,Z7101,Z335,Z335⟩,(R Z1833 u100 100),Z2742,(R (R Z4866 u96 96) u126 126)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z7429,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z2057,(R u113 Z2928 113),(R Z5179 u78 78)⟩,⟨⟨(R Z1064 u23 23),(R (R Z7847 u64 64) u128 128),(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R u43 Z2245 43),Z3432,(R (R Z5772 u96 96) u126 126)⟩⟩,⟨⟨⟨Z141,(R Z6918 u16 16),Z141,Z141⟩,(R Z1516 u94 94),(R u113 Z2516 113),Z3830⟩,⟨⟨Z366,Z7280,Z366,Z366⟩,(R u109 Z1925 109),(R Z2785 u126 126),(R (R Z5002 u76 76) u96 96)⟩,⟨⟨(R Z749 u16 16),(R (R Z7577 u64 64) u128 128),(R Z749 u16 16),(R Z749 u16 16)⟩,Z2085,(R (R Z3047 u91 91) u124 124),(R Z5276 u96 96)⟩,⟨(R u30 Z1103 30),(R u45 Z2310 45),Z3493,(R Z6236 u16 16)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6959,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1575,(R u113 Z2555 113),Z3881⟩,⟨⟨Z394,(R (R (R Z7331 u16 16) u64 64) u128 128),Z394,Z394⟩,Z1982,Z2841,(R (R (R Z5088 u23 23) u78 78) u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7676,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2176,(R u109 Z3151 109),(R (R (R (R Z5548 u23 23) u87 87) u96 96) u124 124)⟩,⟨Z1131,(R u109 Z2328 109),Z3613,Z6478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6718,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1143 u94 94),(R u45 Z2333 45),Z3620⟩,⟨⟨Z256,Z6974,Z256,Z256⟩,Z1584,(R u49 Z2588 49),(R (R Z4084 u76 76) u96 96)⟩,⟨⟨Z400,(R Z7340 u16 16),Z400,Z400⟩,Z1987,Z2850,(R (R (R Z5108 u23 23) u78 78) u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7682,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2199,(R Z3234 u64 64),(R (R (R Z5564 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u90 Z1287 90),(R u109 (R u107 Z2420 107) 109),Z3684⟩,⟨⟨Z296,(R (R Z7036 u64 64) u128 128),Z296,Z296⟩,Z1774,(R u49 Z2682 49),(R Z4565 u96 96)⟩,⟨⟨(R u90 Z505 90),(R Z7392 u16 16),(R u90 Z505 90),(R u90 Z505 90)⟩,Z2043,Z2882,(R (R Z5152 u78 78) u96 96)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),(R (R Z7829 u64 64) u128 128),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,(R u107 Z2228 107),Z3339,(R Z5709 u96 96)⟩⟩,⟨⟨⟨Z87,Z6874,Z87,Z87⟩,Z1466,(R u49 Z2495 49),Z3761⟩,⟨⟨(R Z350 u87 87),(R (R Z7151 u64 64) u128 128),(R Z350 u87 87),(R Z350 u87 87)⟩,(R u36 Z1850 36),Z2763,(R (R (R Z4911 u76 76) u78 78) u96 96)⟩,⟨⟨(R u109 Z659 109),Z7471,(R u109 Z659 109),(R u109 Z659 109)⟩,Z2064,Z2947,(R (R Z5192 u78 78) u126 126)⟩,⟨(R Z1090 u87 87),(R u43 (R u36 Z2250 36) 43),Z3439,(R (R (R Z5786 u96 96) u124 124) u126 126)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6927 u16 16),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u30 Z1523 30),Z2522,Z3860⟩,⟨⟨Z380,(R Z7300 u16 16),Z380,Z380⟩,Z1964,Z2815,(R (R (R Z5019 u76 76) u96 96) u126 126)⟩,⟨⟨Z772,(R (R Z7626 u64 64) u128 128),Z772,Z772⟩,(R Z2096 u100 100),(R (R Z3077 u28 28) u64 64),(R (R (R (R Z5522 u23 23) u87 87) u91 91) u96 96)⟩,⟨(R u30 Z1110 30),(R u109 Z2316 109),Z3501,(R Z6280 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6732 u16 16),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1201,(R u45 Z2337 45),Z3652⟩,⟨⟨Z267,Z6978,Z267,Z267⟩,(R (R (R Z1619 u87 87) u91 91) u96 96),(R u113 Z2612 113),(R (R Z4149 u78 78) u96 96)⟩,⟨⟨Z404,(R Z7378 u16 16),Z404,Z404⟩,Z1992,Z2859,(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124)⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R (R Z7711 u64 64) u128 128),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,Z2204,(R Z3258 u128 128),(R (R (R Z5579 u23 23) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6790,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 (R u90 Z1336 90) 92),(R Z2457 u16 16),Z3710⟩,⟨⟨Z300,(R Z7056 u16 16),Z300,Z300⟩,(R Z1779 u100 100),(R u113 Z2714 113),(R (R (R Z4754 u23 23) u78 78) u87 87)⟩,⟨⟨(R u43 Z531 43),Z7411,(R u43 Z531 43),(R u43 Z531 43)⟩,Z2048,Z2889,(R Z5165 u78 78)⟩,⟨⟨(R u92 (R u84 Z1030 84) 92),(R (R Z7836 u64 64) u128 128),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,(R u107 Z2238 107),Z3382,(R Z5762 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6883 u64 64) u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1503,(R u113 Z2508 113),Z3773⟩,⟨⟨Z354,(R (R Z7169 u64 64) u128 128),Z354,Z354⟩,(R u36 Z1859 36),Z2773,(R (R (R Z4918 u76 76) u78 78) u124 124)⟩,⟨⟨(R Z665 u78 78),(R (R Z7482 u64 64) u128 128),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u36 Z2068 36),(R (R Z2993 u124 124) u126 126),(R (R (R Z5233 u23 23) u87 87) u126 126)⟩,⟨Z1095,(R u45 Z2299 45),Z3462,(R Z5966 u16 16)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6934,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u30 Z1533 30),(R u49 Z2531 49),Z3864⟩,⟨⟨Z386,(R (R (R Z7306 u16 16) u64 64) u128 128),Z386,Z386⟩,Z1969,Z2821,(R (R Z5063 u78 78) u96 96)⟩,⟨⟨Z776,(R (R Z7666 u64 64) u128 128),Z776,Z776⟩,(R u45 (R u43 Z2115 43) 45),(R u45 Z3115 45),(R (R Z5537 u23 23) u87 87)⟩,⟨Z1114,(R u109 Z2321 109),Z3553,(R (R (R Z6292 u16 16) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6747 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1225 u23 23),(R u109 Z2357 109),Z3658⟩,⟨⟨Z277,Z7016,Z277,Z277⟩,(R (R (R Z1650 u16 16) u28 28) u64 64),(R u113 Z2617 113),(R (R (R Z4382 u23 23) u87 87) u96 96)⟩,⟨⟨(R u65 Z440 65),(R Z7384 u16 16),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1996,(R Z2866 u64 64),(R (R Z5130 u78 78) u91 91)⟩,⟨⟨(R u90 Z926 90),(R (R Z7802 u64 64) u128 128),(R u90 Z926 90),(R u90 Z926 90)⟩,(R u43 Z2214 43),Z3263,(R (R Z5653 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6823,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u92 (R u90 Z1347 90) 92),Z2474,Z3719⟩,⟨⟨Z330,(R (R (R Z7067 u16 16) u64 64) u128 128),Z330,Z330⟩,(R u43 (R u36 Z1789 36) 43),(R u113 Z2725 113),(R Z4764 u78 78)⟩,⟨⟨(R Z587 u16 16),(R (R Z7422 u64 64) u128 128),(R Z587 u16 16),(R Z587 u16 16)⟩,Z2053,(R u49 Z2902 49),(R Z5173 u78 78)⟩,⟨⟨(R u84 Z1034 84),(R (R Z7842 u64 64) u128 128),(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z2242,Z3399,(R Z5767 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6900 u64 64) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1513 u94 94),(R u113 Z2512 113),Z3826⟩,⟨⟨Z360,Z7232,Z360,Z360⟩,(R u45 Z1892 45),(R Z2782 u126 126),(R (R (R (R Z4977 u23 23) u76 76) u87 87) u126 126)⟩,⟨⟨Z724,Z7573,Z724,Z724⟩,Z2079,(R u43 Z3018 43),(R Z5271 u96 96)⟩,⟨(R u30 Z1100 30),(R u45 Z2307 45),Z3467,(R (R Z6100 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6942,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u30 (R Z1545 u26 26) 30),(R u113 Z2551 113),Z3875⟩,⟨⟨Z391,(R Z7326 u16 16),Z391,Z391⟩,Z1979,(R Z2838 u87 87),(R Z5068 u78 78)⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),Z7673,(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,(R u109 (R u107 Z2141 107) 109),(R u109 Z3145 109),(R (R (R Z5545 u23 23) u87 87) u96 96)⟩,⟨Z1125,(R u109 Z2325 109),Z3575,(R (R Z6346 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6772 u16 16),Z35,Z35⟩,(R u84 Z1246 84),(R u45 (R u43 Z2394 43) 45),Z3675⟩,⟨⟨Z289,Z7027,Z289,Z289⟩,(R u113 (R u65 Z1723 65) 113),(R u36 Z2645 36),(R Z4513 u96 96)⟩,⟨⟨Z470,(R Z7388 u16 16),Z470,Z470⟩,Z2021,Z2872,(R (R Z5138 u78 78) u96 96)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z7816 u64 64) u128 128),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,(R u43 Z2224 43),Z3325,(R (R Z5668 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6857,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u90 Z1358 90) u94 94),Z2483,Z3756⟩,⟨⟨Z341,Z7111,Z341,Z341⟩,(R u36 Z1840 36),Z2748,(R Z4867 u96 96)⟩,⟨⟨(R u45 Z622 45),Z7430,(R u45 Z622 45),(R u45 Z622 45)⟩,(R u36 Z2060 36),(R u113 Z2934 113),(R Z5182 u78 78)⟩,⟨⟨(R Z1065 u23 23),(R (R Z7848 u64 64) u128 128),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u43 Z2246 43),Z3433,(R (R Z5777 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z6919 u16 16),(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1517 u94 94),(R u113 Z2517 113),Z3831⟩,⟨⟨Z369,(R (R Z7286 u64 64) u128 128),Z369,Z369⟩,(R u109 Z1930 109),(R Z2786 u126 126),(R (R Z5013 u76 76) u96 96)⟩,⟨⟨Z752,(R (R Z7587 u64 64) u128 128),Z752,Z752⟩,Z2089,(R Z3073 u64 64),(R Z5312 u126 126)⟩,⟨(R u30 Z1104 30),(R u45 Z2311 45),Z3495,(R Z6246 u16 16)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6963,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1576,(R u113 Z2556 113),Z3882⟩,⟨⟨Z395,(R Z7336 u16 16),Z395,Z395⟩,Z1983,Z2843,(R (R (R (R Z5103 u23 23) u78 78) u87 87) u91 91)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7677 u64 64) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2177,(R u30 Z3176 30),(R (R (R (R Z5549 u23 23) u87 87) u96 96) u126 126)⟩,⟨Z1134,Z2329,Z3614,(R (R Z6626 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16306 ok16306)
