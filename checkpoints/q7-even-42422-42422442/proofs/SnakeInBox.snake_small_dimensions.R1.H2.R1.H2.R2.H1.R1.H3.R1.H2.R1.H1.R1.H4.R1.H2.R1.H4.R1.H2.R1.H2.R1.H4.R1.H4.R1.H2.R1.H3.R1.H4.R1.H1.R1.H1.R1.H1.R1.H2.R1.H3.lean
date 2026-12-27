import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s23009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (node (lf 90067113590792198824411146) (lf 109964048269376) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1925323) (lf 8560118002699601379364) (lf 1925323) (lf 1925323)) (lf 70926084202605)) (node (node (lf 7379454317793297612932) (lf 1008913531397734458) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403384938639) (lf 1008911877701107776) (lf 131403384938639) (lf 131403384938639)) (node (lf 972894631594852500) (lf 7231979454286396899370) (lf 972894631594852500) (lf 972894631594852500)) (lf 113643749955258445950943320)) (node (node (lf 10268893319) (lf 6862972508620426952734) (lf 10268893319) (lf 10268893319)) (node (lf 105016045559987) (lf 8707529810309797806088) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843423) (lf 9445831947411052724284) (lf 1843423) (lf 1843423)) (lf 1157564758318907584)) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 4362592313) (lf 140746078683148) (lf 4362592313) (lf 4362592313)) (lf 15503777959) (lf 3506497))) (node (node (node (lf 1597587) (lf 107212585271320) (lf 1597587) (lf 1597587)) (node (lf 33538124898317) (lf 13825409102) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197556295) (lf 9445831934216913190948) (lf 61028197556295) (lf 61028197556295)) (lf 70926084153393)) (node (node (lf 147337511018500) (lf 123158389555296) (lf 147337511018500) (lf 147337511018500)) (node (lf 91882494649641645491191848) (lf 113258020143182) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 2023647) (lf 1098979471933243440) (lf 2023647) (lf 2023647)) (lf 114852675792889672658419772)) (node (node (lf 101715094462613) (lf 8264961087021922041886) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115557187757) (lf 7010528434717234380808) (lf 106115557187757) (lf 106115557187757)) (lf 1892581) (lf 3326221)) (node (node (lf 100617059377319) (lf 7822320301741961707564) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 1153029265336860684) (lf 565315) (lf 565315)) (lf 1049465172316979368) (lf 3424597))) (node (node (node (lf 882795696851320965) (lf 1144008874291871788) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 130304812884133) (lf 17046683772) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192783) (lf 8781478932684030279718) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367919587536)) (node (node (lf 96217938911367) (lf 100065759117336) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015777091751) (lf 140752454680588) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901657) (lf 1044949469739221040) (lf 8120901657) (lf 8120901657)) (lf 9445881521099733975230)) (node (node (lf 10671579283) (lf 774711502937882664) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 9445795890026731372552) (lf 69823216705591) (lf 69823216705591)) (lf 1876069) (lf 3195173)) (node (node (lf 31338833174537) (lf 11677925422) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 9445498659048394145812) (lf 1630279) (lf 1630279)) (lf 68727060930605) (lf 3473761))) (node (node (node (lf 9740205152082650513412) (lf 15033172003) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026184060943) (lf 8855446063959214129210) (lf 61026184060943) (lf 61026184060943)) (node (lf 16174948553) (lf 855777391849898026) (lf 16174948553) (lf 16174948553)) (lf 16443654356)) (node (node (lf 7748434236364146507923) (lf 954846691940007960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 950367284923760682) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827019) (lf 9002947957855609290808) (lf 1827019) (lf 1827019)) (lf 70926889590881)) (node (node (lf 999886538786652302) (lf 8855446054063609479208) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200686117039) (lf 846767993437601804) (lf 140200686117039) (lf 140200686117039)) (lf 15906676933) (lf 3211569)) (node (node (lf 101716168335497) (lf 113261912113206) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 6936741473815424745508) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 140203907735787) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 8633913991695816810658) (lf 131954281152576) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15906513099) (lf 8560136017098110894116) (lf 15906513099) (lf 15906513099)) (lf 62129856913489)) (node (node (lf 2885804043) (lf 1008913531800387648) (lf 2885804043) (lf 2885804043)) (node (lf 1071952929991475342) (lf 1080969472007602240) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 974937) (lf 9003074050948594499626) (lf 974937) (lf 974937)) (lf 113643749955258445145505848)) (node (node (lf 10671546503) (lf 109961766567966) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393259) (lf 8560027915313891016712) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 9445831948510564352062) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 10773348923200854310916) (lf 139649520484396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8657575993) (lf 1044936275599491084) (lf 8657575993) (lf 8657575993)) (lf 62129453998121) (lf 3227973))) (node (node (node (lf 2483101701) (lf 13087522846) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 14228062292) (lf 26941055082509) (lf 26941055082509)) (node (lf 100948774286038799349235726) (lf 9445498668943998795814) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 111225898279995991730552880)) (node (node (lf 9961593105863866925062) (lf 13087244408) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124835161333661736) (lf 1080987064193646688) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 2023575) (lf 1044938474622779440) (lf 2023575) (lf 2023575)) (lf 114852675792886373586534460)) (node (node (lf 972861642219094152) (lf 9371783745845017919518) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105565801365676) (lf 855758700152225800) (lf 105565801365676) (lf 105565801365676)) (lf 1876131) (lf 3375385)) (node (node (lf 8486322024707362447522) (lf 927836089292013612) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 6936723447322287325198) (lf 1613893) (lf 1613893)) (lf 7315742763) (lf 3359063))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (node (lf 129754989961386) (lf 1008906380142968886) (lf 129754989961386) (lf 129754989961386)) (node (lf 16174948559) (lf 8781496947082539794470) (lf 16174948559) (lf 16174948559)) (lf 16577896691)) (node (node (lf 1163400) (lf 113259898847256) (lf 1163400) (lf 1163400)) (node (lf 9076653869361651925158) (lf 1004396186398179364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 1153051255569743920) (lf 15101272265) (lf 15101272265)) (lf 2105473)) (node (node (lf 12550627467) (lf 109962437656616) (lf 12550627467) (lf 12550627467)) (node (lf 34638307647519) (lf 855765297221763084) (lf 34638307647519) (lf 34638307647519)) (lf 7047258149) (lf 3162407)) (node (node (lf 26940786647049) (lf 8855446057362144362542) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 9445795896623801139220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507057823917) (lf 3178857))) (node (node (node (lf 11342520455) (lf 16107462768) (lf 11342520455) (lf 11342520455)) (node (lf 61026049777679) (lf 1080966173204283450) (lf 61026049777679) (lf 61026049777679)) (node (lf 1745107) (lf 1098971775351783466) (lf 1745107) (lf 1745107)) (lf 8523817079)) (node (node (lf 10268876947) (lf 1080947481775046680) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719513) (lf 1153014971685822506) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 9003083065844430651448) (lf 1728667) (lf 1728667)) (lf 70926889394241)) (node (node (lf 4362330137) (lf 1080956277599633448) (lf 4362330137) (lf 4362330137)) (node (lf 140200551866551) (lf 846770192460890124) (lf 140200551866551) (lf 140200551866551)) (lf 15369543845) (lf 3359031)) (node (node (lf 128105521160357) (lf 12214796342) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 9002776810074652622884) (lf 114912455598217) (lf 114912455598217)) (lf 132507191861423) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (node (lf 13960298692) (lf 8707718976887310499876) (lf 13960298692) (lf 13960298692)) (lf 62129856716849)) (node (node (lf 11476885643) (lf 1144021520621748288) (lf 11476885643) (lf 11476885643)) (node (lf 35737416622125) (lf 8265096218100487585864) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777875) (lf 1044932977064558640) (lf 1777875) (lf 1777875)) (lf 8389615675)) (node (node (lf 1253401) (lf 131951999451166) (lf 1253401) (lf 1253401)) (node (lf 7010609527555859234970) (lf 6789149491433807593480) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 140752589668568) (lf 9445795942803289505896) (lf 140752589668568) (lf 140752589668568)) (lf 3211529)) (node (node (lf 8412490009117514285188) (lf 7379535393577343860780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744829) (lf 1153022668266995724) (lf 141300197744829) (lf 141300197744829)) (lf 108807751488355205487591464) (lf 3375433))) (node (node (node (lf 4630683653) (lf 107213658980392) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 15033368672) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297862) (lf 936839987327270950) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192107217)) (node (node (lf 13892706443) (lf 711652312329994264) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376620322978) (lf 1144037459111149664) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5973385289) (lf 1153024867290284080) (lf 5973385289) (lf 5973385289)) (lf 115457138711704186097745982)) (node (node (lf 972878684850651272) (lf 8855392005370522796062) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35738356244511) (lf 8560117987306438590472) (lf 35738356244511) (lf 35738356244511)) (lf 1892515) (lf 3490073)) (node (node (lf 1384489) (lf 100067235512366) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 8781496933888400261134) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15906726091) (lf 3359067))) (node (node (node (lf 10134610055) (lf 12886237248) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349415) (lf 100063880609846) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206735) (lf 8560226090190170095654) (lf 15101206735) (lf 15101206735)) (lf 16846315699)) (node (node (lf 13959807112) (lf 10201530392) (lf 13959807112) (lf 13959807112)) (node (lf 1515577) (lf 950352991003951142) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 9445777898717966041138) (lf 778333) (lf 778333)) (lf 70927023841345)) (node (node (lf 1540250) (lf 131952670539816) (lf 1540250) (lf 1540250)) (node (lf 106115691405495) (lf 90163174998028) (lf 106115691405495) (lf 106115691405495)) (lf 7852564549) (lf 3326247)) (node (node (lf 57727112224777) (lf 1080959576134516782) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 6936723459416915230756) (lf 40136939708425) (lf 40136939708425)) (lf 1957999) (lf 3342697))) (node (node (node (lf 10268778629) (lf 1597564) (lf 10268778629) (lf 10268778629)) (node (lf 105015105904807) (lf 1144016568390189114) (lf 105015105904807) (lf 105015105904807)) (node (lf 1744981) (lf 9002839863767970807850) (lf 1744981) (lf 1744981)) (lf 17114783987)) (node (node (lf 14295408773) (lf 756691607138664478) (lf 14295408773) (lf 14295408773)) (node (lf 105565532897448) (lf 140752454680624) (lf 105565532897448) (lf 105565532897448)) (node (lf 1126021966727823514) (lf 8781587031169715273788) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 70926084087873)) (node (node (lf 303139) (lf 95669054717996) (lf 303139) (lf 303139)) (node (lf 105015642808479) (lf 1153014971685486604) (lf 105015642808479) (lf 105015642808479)) (lf 7449927719) (lf 3359035)) (node (node (lf 1044936279962468516) (lf 109963645616186) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035209) (lf 846766893926055972) (lf 128107132035209) (lf 128107132035209)) (lf 9372026984762366017742) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 878304192119652376) (lf 1597575) (lf 1597575)) (node (lf 59926672416811) (lf 13422788680) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 8781532974780047196196) (lf 1695823) (lf 1695823)) (lf 70926084186193)) (node (node (lf 147335430619140) (lf 1008922877850550356) (lf 147335430619140) (lf 147335430619140)) (node (lf 62126769446959) (lf 1080973869785677896) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777815) (lf 936849882931986480) (lf 1777815) (lf 1777815)) (lf 17114816699)) (node (node (lf 31337759285257) (lf 6863008537417445982238) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 9445480638052814864392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 876645) (lf 3178765)) (node (node (lf 30239724199943) (lf 8855274919476792344620) (lf 30239724199943) (lf 30239724199943)) (node (lf 1153027620231151800) (lf 1044939574134423564) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 132506789159081) (lf 3457359))) (node (node (node (lf 13221568645) (lf 13087637548) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 16107143280) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092016033906830) (lf 9445534697741017825318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507057856721)) (node (node (lf 11745353871) (lf 6862963498122637312024) (lf 11745353871) (lf 11745353871)) (node (lf 34638441930803) (lf 139646433460344) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120967257) (lf 1098982770468175920) (lf 8120967257) (lf 8120967257)) (lf 141304358953151)) (node (node (lf 1302683) (lf 86869741076510) (lf 1302683) (lf 1302683)) (node (lf 69823350956079) (lf 9445579717244617195528) (lf 69823350956079) (lf 69823350956079)) (lf 1990851) (lf 3440927)) (node (node (lf 57727112241189) (lf 113261375242286) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 6272631656766815633428) (lf 117111478853765) (lf 117111478853765)) (lf 16040943787) (lf 3318163))) (node (node (node (lf 13356032135) (lf 13825761358) (lf 13356032135) (lf 13356032135)) (node (lf 34637904994343) (lf 7600923351756606799930) (lf 34637904994343) (lf 34637904994343)) (node (lf 16175079633) (lf 9445831935316424818726) (lf 16175079633) (lf 16175079633)) (lf 68727597867093)) (node (node (lf 10134659219) (lf 7822320290746845429784) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 122606955397162) (lf 31339772715033) (lf 31339772715033)) (node (lf 680011) (lf 8707709980683172020280) (lf 680011) (lf 680011)) (lf 70927023743073)) (node (node (lf 4228112411) (lf 8265006128515753967656) (lf 4228112411) (lf 4228112411)) (node (lf 106115691372719) (lf 855774093314916364) (lf 106115691372719) (lf 106115691372719)) (lf 16443580645) (lf 3326251)) (node (node (lf 57728185999369) (lf 1144009971320455214) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 9445480653445977653284) (lf 44535120437257) (lf 44535120437257)) (lf 69826438094895) (lf 3342701))) (node (node (node (lf 11342651529) (lf 1008913531129298998) (lf 11342651529) (lf 11342651529)) (node (lf 131404458746027) (lf 8855392024062220468288) (lf 131404458746027) (lf 131404458746027)) (node (lf 102762974726248130400632852) (lf 8707709972986590625834) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926621122665)) (node (node (lf 3691192343) (lf 8855211861385427648542) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 1153035862406750288) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 9445777904215524180028) (lf 794719) (lf 794719)) (lf 141303419248833)) (node (node (lf 1351843) (lf 105564659515436) (lf 1351843) (lf 1351843)) (node (lf 7084410014100092207262) (lf 104457765781516) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15638257831) (lf 3350935)) (node (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 1062939679261065252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9372026984762097385646) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 113262583201856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663115) (lf 8707691955289546227748) (lf 1663115) (lf 1663115)) (lf 62129856946257)) (node (node (lf 1138699) (lf 1080971125435793466) (lf 1138699) (lf 1138699)) (node (lf 131404458745999) (lf 1008911877969543232) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098997070630109332) (lf 9002866885365735079978) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 113643749955258445950943288)) (node (node (lf 12282175639) (lf 100066161770526) (lf 12282175639) (lf 12282175639)) (node (lf 105016045559979) (lf 6125057697579801018376) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827023) (lf 9003056047545201262654) (lf 1827023) (lf 1827023)) (lf 141303352131776)) (node (node (lf 10773096719422698307588) (lf 131952938975276) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 4362575929) (lf 1044932977064558604) (lf 4362575929) (lf 4362575929)) (lf 1908841) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 774708756708950046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723179) (lf 13825441870) (lf 59927477723179) (lf 59927477723179)) (node (lf 43435743043599) (lf 6936741474914936373286) (lf 43435743043599) (lf 43435743043599)) (lf 62129454063665)) (node (node (lf 1171471) (lf 1144037463741677664) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795126824) (lf 1008922872817385556) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1826967) (lf 1153022668266995760) (lf 1826967) (lf 1826967)) (lf 114852675792889672658288700)) (node (node (lf 101715094446217) (lf 8264979101420431556638) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559227) (lf 8560054936911655288840) (lf 12953559227) (lf 12953559227)) (lf 1925349) (lf 3162383)) (node (node (lf 127005875314855) (lf 8855337969871575646252) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 1153051255569743884) (lf 1614019) (lf 1614019)) (lf 1080992019110232232) (lf 3473749))) (node (node (node (lf 1006706695) (lf 11678277678) (lf 1006706695) (lf 1006706695)) (node (lf 103365704237220) (lf 8264979114614571089974) (lf 103365704237220) (lf 103365704237220)) (node (lf 62128917192777) (lf 9445561719338782097446) (lf 62128917192777) (lf 62128917192777)) (lf 1153054011731837136)) (node (node (lf 113811198828687) (lf 102264782405656) (lf 113811198828687) (lf 113811198828687)) (node (lf 101717107859607) (lf 950352989795991572) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 1099005860212703280) (lf 15101272277) (lf 15101272277)) (lf 9445881521099197104318)) (node (node (lf 10671579275) (lf 100066832859176) (lf 10671579275) (lf 10671579275)) (node (lf 34638576082975) (lf 9445831918823750402056) (lf 34638576082975) (lf 34638576082975)) (lf 7315726437) (lf 3227941)) (node (node (lf 57728185999399) (lf 11677958190) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302198343) (lf 855765297221992468) (lf 5302198343) (lf 5302198343)) (lf 13429734148749317144620) (lf 3490145))) (node (node (node (lf 9740205152083657170950) (lf 15033720928) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 25841409253391) (lf 1008908579166224442) (lf 25841409253391) (lf 25841409253391)) (node (lf 16175079633) (lf 882798990016774186) (lf 16175079633) (lf 16175079633)) (lf 134706416615636)) (node (node (lf 1220629) (lf 8855446045267516456984) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 1044951123436044330) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826971) (lf 9445777902016500924472) (lf 1826971) (lf 1826971)) (lf 70926889590849)) (node (node (lf 999903581552459926) (lf 1008898683561574440) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200686117023) (lf 93461709930508) (lf 140200686117023) (lf 140200686117023)) (lf 15906676901) (lf 3244337)) (node (node (lf 128105521160359) (lf 116560447045686) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877768) (lf 7010528450110397169700) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140203907735783) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 12885884992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906463941) (lf 8707709969688055742500) (lf 15906463941) (lf 15906463941)) (lf 62129856913457)) (node (node (lf 10403045515) (lf 1080971125838446656) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176664260750) (lf 9372026958916594040896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 974919) (lf 9445795908718429044778) (lf 974919) (lf 974919)) (lf 113643749955257345633878072)) (node (node (lf 12282224791) (lf 113260301500446) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 8781388844198808289288) (lf 105015911276715) (lf 105015911276715)) (node (lf 8657838161) (lf 9445795923012080205892) (lf 8657838161) (lf 8657838161)) (lf 3514795)) (node (node (lf 95119098552453) (lf 6863008545114027376684) (lf 95119098552453) (lf 95119098552453)) (node (lf 8657575985) (lf 1062950674377408524) (lf 8657575985) (lf 8657575985)) (lf 66527500509225) (lf 3260741))) (node (node (node (lf 4630585349) (lf 11275624488) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 14228095060) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465358) (lf 828753594659766310) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 111225898279994892218925104)) (node (node (lf 9961593105864873598986) (lf 139651063988344) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 32439284424723) (lf 9372026976508780085344) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002143725928598) (lf 1062952873400696880) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 2089087)) (node (node (lf 972878684850667668) (lf 7600959365160463040542) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 1044909887320358920) (lf 1564735) (lf 1564735)) (lf 1925351) (lf 3408153)) (node (node (lf 8486285992611741450374) (lf 9371900847131911159852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734143692805) (lf 846754799298150414) (lf 46734143692805) (lf 46734143692805)) (lf 7449960491) (lf 3424599))) (node (node (node (lf 10134560903) (lf 13087719478) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674276) (lf 1008906380411404342) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712335) (lf 9445579733737291612198) (lf 1712335) (lf 1712335)) (lf 16846332147)) (node (node (lf 13959807112) (lf 116558433779736) (lf 13959807112) (lf 13959807112)) (node (lf 9076653869361651925142) (lf 122606552743972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 1153052355081388080) (lf 15101272217) (lf 15101272217)) (lf 70927023841401)) (node (node (lf 12684845205) (lf 113260972589096) (lf 12684845205) (lf 12684845205)) (node (lf 69823216672815) (lf 1044916484389896204) (lf 69823216672815) (lf 69823216672815)) (lf 7852630117) (lf 3211559)) (node (node (lf 57727649128485) (lf 1008901982096457774) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 9445831925420820168724) (lf 1646665) (lf 1646665)) (lf 16175177901) (lf 3211625))) (node (node (node (lf 13490004103) (lf 1335416) (lf 13490004103) (lf 13490004103)) (node (lf 91277957943850287122169894) (lf 1080966173472718906) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728707) (lf 1153014971685535786) (lf 1728707) (lf 1728707)) (lf 8121147495)) (node (node (lf 14295408787) (lf 83571206193176) (lf 14295408787) (lf 14295408787)) (node (lf 101717107875993) (lf 1153037514493132842) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056395) (lf 9445588753031174275132) (lf 2056395) (lf 2056395)) (lf 70926621089889)) (node (node (lf 6509813785) (lf 1080956277868068904) (lf 6509813785) (lf 6509813785)) (node (lf 105015911243935) (lf 855777391849848844) (lf 105015911243935) (lf 105015911243935)) (lf 9003074085041038983332) (lf 3424567)) (node (node (lf 128104447385737) (lf 12214829110) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 9445498667844487168036) (lf 119310502109321) (lf 119310502109321)) (lf 140203773485231) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 774708756306296856) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 123158724870216) (lf 26941055131685) (lf 26941055131685)) (node (lf 15839396042) (lf 9002866882067200196644) (lf 15839396042) (lf 15839396042)) (lf 70926084186217)) (node (node (lf 13624500363) (lf 1008916280780783688) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688749) (lf 8855446071655795523656) (lf 62125695688749) (lf 62125695688749)) (node (lf 1827033) (lf 846777889042399280) (lf 1827033) (lf 1827033)) (lf 8523833403)) (node (node (lf 1677910037) (lf 10604183582) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 6936723444023752441864) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589668560) (lf 9445831971600308535400) (lf 140752589668560) (lf 140752589668560)) (lf 3227913)) (node (node (lf 1026913085091496068) (lf 7600896322462261133356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197744825) (lf 1062952873400696844) (lf 141300197744825) (lf 141300197744825)) (lf 108807751488355205353373736) (lf 3424585))) (node (node (node (lf 4630814725) (lf 107213659013160) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 15033401440) (lf 33538124849165) (lf 33538124849165)) (node (lf 8191291231262545068174) (lf 1044926379994775590) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192074449)) (node (node (lf 10671480967) (lf 92369177608216) (lf 10671480967) (lf 10671480967)) (node (lf 1089971177395601554) (lf 131949717815408) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901717) (lf 1044939574134423600) (lf 8120901717) (lf 8120901717)) (lf 115457138711701987074490430)) (node (node (lf 1269787) (lf 9371954882630858309662) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 9445561702846107680776) (lf 69823350956091) (lf 69823350956091)) (lf 1990891) (lf 3522841)) (node (node (lf 26940786663461) (lf 102266258800686) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295834821) (lf 9445579720543152078862) (lf 14295834821) (lf 14295834821)) (lf 15906726059) (lf 3391835))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (node (lf 34637904994347) (lf 1144014369366933558) (lf 34637904994347) (lf 34637904994347)) (node (lf 16174948559) (lf 8781695105466144456742) (lf 16174948559) (lf 16174948559)) (lf 9224480056519836713138)) (node (node (lf 1704072) (lf 10201563160) (lf 1704072) (lf 1704072)) (node (lf 35737953558569) (lf 122606686961702) (lf 35737953558569) (lf 35737953558569)) (node (lf 761939) (lf 9445795913116475555890) (lf 761939) (lf 761939)) (lf 70927023808625)) (node (node (lf 12617728148) (lf 11275272232) (lf 12617728148) (lf 12617728148)) (node (lf 106115691405487) (lf 801730896981164044) (lf 106115691405487) (lf 106115691405487)) (lf 7852564517) (lf 3162411)) (node (node (lf 31339370061833) (lf 1080959576402952238) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729796874311) (lf 7674593222366639472676) (lf 57729796874311) (lf 57729796874311)) (lf 69826572574799) (lf 3178861))) (node (node (node (lf 11342520453) (lf 17046986878) (lf 11342520453) (lf 11342520453)) (node (lf 96218744414351) (lf 1144016568390221882) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 9445561721537805353002) (lf 64327135043605) (lf 64327135043605)) (lf 17114783975)) (node (node (lf 954846693886673028) (lf 94568603549726) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532897432) (lf 1153037515701092412) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321749) (lf 9445669817824467091516) (lf 6510321749) (lf 6510321749)) (lf 141304358904033)) (node (node (lf 319523) (lf 783720901215895596) (lf 319523) (lf 319523)) (node (lf 140200551833775) (lf 97859890708492) (lf 140200551833775) (lf 140200551833775)) (lf 16040927463) (lf 3391803)) (node (node (lf 1044928033423917192) (lf 113262180548666) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7969930299079227113608) (lf 855774093315014692) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9372026984762366017710) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 1008913529116033048) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 116562057658446) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523139655) (lf 8560226089090658467876) (lf 44535523139655) (lf 44535523139655)) (lf 70926084186161)) (node (node (lf 1206988890263601156) (lf 1080980471888609364) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62125695672361) (lf 1080973870054113352) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728711) (lf 1044936275599491120) (lf 1728711) (lf 1728711)) (lf 1144052310303654074)) (node (node (lf 3825410057) (lf 7379517371482252951582) (lf 3825410057) (lf 3825410057)) (node (lf 1548349) (lf 765686706665242632) (lf 1548349) (lf 1548349)) (lf 876647) (lf 3195149)) (node (node (lf 56628540203047) (lf 837764096744439852) (lf 56628540203047) (lf 56628540203047)) (node (lf 140750441922748) (lf 1062953972912341004) (lf 140750441922748) (lf 140750441922748)) (lf 1080992019110461640) (lf 3490127))) (node (node (node (lf 11074183301) (lf 837764099630121004) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059301) (lf 139654083887216) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 6936804525309719674918) (lf 1712209) (lf 1712209)) (lf 141303419347153)) (node (node (lf 13892837519) (lf 7600833261072361553944) (lf 13892837519) (lf 13892837519)) (node (lf 31339772796967) (lf 950352988990685192) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 1153025966801928240) (lf 6510288921) (lf 6510288921)) (lf 141304358887615)) (node (node (lf 1269907) (lf 1144001175227400222) (lf 1269907) (lf 1269907)) (node (lf 69823350956063) (lf 9002866866674037407752) (lf 69823350956063) (lf 69823350956063)) (lf 1990819) (lf 3473695)) (node (node (lf 31339370061863) (lf 116559910174766) (lf 31339370061863) (lf 31339370061863)) (node (lf 15369674949) (lf 765693303735009300) (lf 15369674949) (lf 15369674949)) (lf 16846250155) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 13826023502) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189316623) (lf 7822284280641524072506) (lf 26941189316623) (lf 26941189316623)) (node (lf 1843409) (lf 801734195516145706) (lf 1843409) (lf 1843409)) (lf 68727329300565)) (node (node (lf 10403094675) (lf 900803496679899160) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 950357389318963242) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007691) (lf 8781496956978144444472) (lf 1007691) (lf 1007691)) (lf 70927023743041)) (node (node (lf 4228112407) (lf 864783495485456424) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 1062939679260966924) (lf 106115691372703) (lf 106115691372703)) (lf 15638241477) (lf 3359023)) (node (node (lf 101716168335525) (lf 102266795671606) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 765702099828031524) (lf 57729259970569) (lf 57729259970569)) (lf 110621361578709332567834670) (lf 3162479))) (node (node (node (lf 13490135177) (lf 878307492936286266) (lf 13490135177) (lf 13490135177)) (node (lf 131403384971407) (lf 954868682172563520) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974708232082422267924) (lf 8781496949281563050026) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 70926621122617)) (node (node (lf 3691241495) (lf 774706005379743774) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487979) (lf 846751500762972168) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 8781713131959281877052) (lf 778319) (lf 778319)) (lf 141304291786976)) (node (node (lf 1368227) (lf 109962706092076) (lf 1368227) (lf 1368227)) (node (lf 9371810785588751548590) (lf 127550328537100) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16577847527) (lf 3375425)) (node (node (lf 32438747504683) (lf 12483231802) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560262142083443753096) (lf 1098968476816900132) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9372022478413690945710) (lf 3375485))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 96218878664843) (lf 116561118134336) (lf 96218878664843) (lf 96218878664843)) (node (lf 13893197963) (lf 9445561718239270469668) (lf 13893197963) (lf 13893197963)) (lf 62129856946225)) (node (node (lf 1006739467) (lf 107214866972730) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 9371954901322555981888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098995421161226388) (lf 9445588743135569625130) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 113643749955258445950812216)) (node (node (lf 10671546515) (lf 102265185058846) (lf 10671546515) (lf 10671546515)) (node (lf 103916399648939) (lf 738665108900970504) (lf 103916399648939) (lf 103916399648939)) (node (lf 2089183) (lf 9445777905315035807806) (lf 2089183) (lf 2089183)) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 11543707692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362543153) (lf 846777889042399244) (lf 4362543153) (lf 4362543153)) (lf 66528037642313) (lf 3178821))) (node (node (node (lf 1089541) (lf 878296495940796446) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 123159530176596) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556239) (lf 7010528451209908797478) (lf 61028197556239) (lf 61028197556239)) (lf 70926083956785)) (node (node (lf 43433863667727) (lf 131954482544752) (lf 43433863667727) (lf 43433863667727)) (node (lf 11216124835161333678124) (lf 116556555026516) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 2023623) (lf 882808885621522480) (lf 2023623) (lf 2023623)) (lf 114852675792889672121417788)) (node (node (lf 119309428007061) (lf 8855274911780210950174) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685107373) (lf 828737101985349640) (lf 12685107373) (lf 12685107373)) (lf 1990885) (lf 3424531)) (node (node (lf 100617059360903) (lf 900814491527741484) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 1153052355081388044) (lf 1630403) (lf 1630403)) (lf 1080992018976014504) (lf 3490133))) (node (node (node (lf 2617319431) (lf 13087653934) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674276) (lf 7600923349557583544374) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027448521) (lf 7010609516003201613862) (lf 14027448521) (lf 14027448521)) (lf 1153054011731804368)) (node (node (lf 7600842271574514024582) (lf 105563317338136) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 135802102669479) (lf 1004393987374891044) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 1153049056546455600) (lf 14564368585) (lf 14564368585)) (lf 9445881518900173848766)) (node (node (lf 12550660251) (lf 102265856147496) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705583) (lf 1044913185854963724) (lf 69823216705583) (lf 69823216705583)) (lf 7852597349) (lf 3309861)) (node (node (lf 57727112241161) (lf 139649654702126) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893181639) (lf 1153002877057630228) (lf 13893181639) (lf 13893181639)) (lf 132507057873069) (lf 3514795))) (node (node (node (lf 9740205152083657170948) (lf 15033172035) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61026049810471) (lf 1008908579434659898) (lf 61026049810471) (lf 61026049810471)) (node (lf 696403) (lf 1044928579018031146) (lf 696403) (lf 696403)) (lf 16443539668)) (node (node (lf 46730922074117) (lf 1008889887468552216) (lf 46730922074117) (lf 46730922074117)) (node (lf 66524279021593) (lf 1062965521945559082) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728715) (lf 9003074058645175894072) (lf 1728715) (lf 1728715)) (lf 70926889525345)) (node (node (lf 999903581552459918) (lf 1008898683830009896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015911309487) (lf 801734195516096524) (lf 105015911309487) (lf 105015911309487)) (lf 16443547845) (lf 3309873)) (node (node (lf 128104447402121) (lf 123157516910646) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 8560054952304818077732) (lf 110514274869385) (lf 110514274869385)) (lf 140203907735759) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 12885917760) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906513093) (lf 9002857874867945439268) (lf 15906513093) (lf 15906513093)) (lf 70926084202577)) (node (node (lf 11476787339) (lf 107215269593152) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 105561438748736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 974871) (lf 9445804915917683802154) (lf 974871) (lf 974871)) (lf 2056315)) (node (node (lf 12282159239) (lf 116558836432926) (lf 12282159239) (lf 12282159239)) (node (lf 105015911211163) (lf 9445471630853560107016) (lf 105015911211163) (lf 105015911211163)) (node (lf 106390194929471084095537232) (lf 9445831951809099235396) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3547567)) (node (node (lf 774711505958748292) (lf 819749698234925100) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 96718788228421268288241712) (lf 1071957873766367244) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 108807751488355205487820840) (lf 3293509))) (node (node (node (lf 2483134469) (lf 13087604776) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350157) (lf 139652204838996) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929432590) (lf 846767993437683750) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192107241)) (node (node (lf 10671480971) (lf 139651063988348) (lf 10671480971) (lf 10671480971)) (node (lf 11289920813158002606098) (lf 123153624793184) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777753) (lf 1071960072789655600) (lf 1777753) (lf 1777753)) (lf 115457138711704186634747998)) (node (node (lf 7969822186296669536392) (lf 900806794946347038) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244535) (lf 1152996279987863560) (lf 35738356244535) (lf 35738356244535)) (lf 1990887) (lf 3424537)) (node (node (lf 8486322021408760414342) (lf 1080958476622889004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940559313576148996) (lf 855761998687109134) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040960235) (lf 3473751))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (node (lf 129754989961380) (lf 9371954895824997842998) (lf 129754989961380) (lf 129754989961380)) (node (lf 123709085573321) (lf 8560145025396877279270) (lf 123709085573321) (lf 123709085573321)) (lf 16443662515)) (node (node (lf 13959807112) (lf 123155503644696) (lf 13959807112) (lf 13959807112)) (node (lf 9076653869361651826838) (lf 1004403882979688484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 1153055653616320560) (lf 14564270233) (lf 14564270233)) (lf 70927023841393)) (node (node (lf 1261716) (lf 116559507521576) (lf 1261716) (lf 1261716)) (node (lf 69823216672799) (lf 1153002877057400844) (lf 69823216672799) (lf 69823216672799)) (lf 7315693637) (lf 3227943)) (node (node (lf 31338833158153) (lf 1008901982364893230) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 747687701318516772) (lf 44535120453701) (lf 44535120453701)) (lf 15906676909) (lf 3228009))) (node (node (node (lf 92919001325703) (lf 1597560) (lf 92919001325703) (lf 92919001325703)) (node (lf 91277957943850287122169870) (lf 9372026955618059157562) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1990867) (lf 7010591503803715354666) (lf 1990867) (lf 1990867)) (lf 8121147447)) (node (node (lf 10268876933) (lf 1143997876692516888) (lf 10268876933) (lf 10268876933)) (node (lf 106115288604825) (lf 122607894986800) (lf 106115288604825) (lf 106115288604825)) (node (lf 1663131) (lf 9445615774628938547260) (lf 1663131) (lf 1663131)) (lf 70926621089857)) (node (node (lf 6510092319) (lf 9372026945722454507560) (lf 6510092319) (lf 6510092319)) (node (lf 140200551866543) (lf 1062942977795899404) (lf 140200551866543) (lf 140200551866543)) (lf 7449944167) (lf 3473719)) (node (node (lf 128105521160329) (lf 139650191573046) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 801730896981262372) (lf 128106595131529) (lf 128106595131529)) (lf 140203773452463) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 10939990040) (lf 1204359) (lf 1204359)) (node (lf 33538393350187) (lf 131954818023496) (lf 33538393350187) (lf 33538393350187)) (node (lf 15839346884) (lf 9445588739837034741796) (lf 15839346884) (lf 15839346884)) (lf 62129722695761)) (node (node (lf 909820593553129611) (lf 1080973874818842696) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 35737416622121) (lf 1008916275747618888) (lf 35737416622121) (lf 35737416622121)) (node (lf 1777863) (lf 855785088431358000) (lf 1777863) (lf 1777863)) (lf 17114816755)) (node (node (lf 1677893641) (lf 10604216350) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150620029082) (lf 8560036922513145774088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564909264) (lf 9445804952201567518828) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293449)) (node (node (lf 1026915284114751620) (lf 7822257251347178405932) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197728441) (lf 1071960072789655564) (lf 141300197728441) (lf 141300197728441)) (lf 132506789404841) (lf 3457353))) (node (node (node (lf 10000343173) (lf 783720904101576748) (lf 10000343173) (lf 10000343173)) (node (lf 59927477723173) (lf 139653010145376) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125297806) (lf 1153012772662280230) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303419363537)) (node (node (lf 11745222791) (lf 756688308603781144) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376418857106) (lf 1144046255204139120) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385241) (lf 1062953972912341040) (lf 5973385241) (lf 5973385241)) (lf 115457101795695841518534718)) (node (node (lf 3959676955) (lf 1080950780041494558) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211759) (lf 8560136001704948105224) (lf 35738356211759) (lf 35738356211759)) (lf 1925315) (lf 3359007)) (node (node (lf 31338833174565) (lf 105564793733166) (lf 31338833174565) (lf 31338833174565)) (node (lf 15369576645) (lf 9003056021156922195982) (lf 15369576645) (lf 15369576645)) (lf 16846282987) (lf 3440987))) (node (node (node (lf 13355835527) (lf 13423108168) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349391) (lf 1144014369366966326) (lf 26941189349391) (lf 26941189349391)) (node (lf 16174948553) (lf 9445777892120896274470) (lf 16174948553) (lf 16174948553)) (lf 2007157)) (node (node (lf 3422724115) (lf 139648178307096) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 1004403883113906214) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 9445831941913494585394) (lf 761931) (lf 761931)) (lf 70927023808609)) (node (node (lf 1540244) (lf 11275305000) (lf 1540244) (lf 1540244)) (node (lf 106115691405471) (lf 828752495148040204) (lf 106115691405471) (lf 106115691405471)) (lf 6778560549) (lf 3195179)) (node (node (lf 57728186064937) (lf 95665834098734) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259986953) (lf 8560036937906308562980) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574767) (lf 3244397))) (node (node (node (lf 13490004101) (lf 17047249022) (lf 13490004101) (lf 13490004101)) (node (lf 131403384971431) (lf 7822320312737077985344) (lf 131403384971431) (lf 131403384971431)) (node (lf 102762974726248130400632900) (lf 7231970447087142141994) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783927)) (node (node (lf 1237015) (lf 6862963501421172195358) (lf 1237015) (lf 1237015)) (node (lf 101717040758936) (lf 1153044112770859068) (lf 101717040758936) (lf 101717040758936)) (node (lf 8389402717) (lf 8707908141265799938108) (lf 8389402717) (lf 8389402717)) (lf 141304358904001)) (node (node (lf 352291) (lf 100067101294636) (lf 352291) (lf 352291)) (node (lf 140200551833759) (lf 101158828245004) (lf 140200551833759) (lf 140200551833759)) (lf 16577798375) (lf 3440955)) (node (node (lf 1044936279962468488) (lf 116560715481146) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560226109437932765320) (lf 936838887815643172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8855513644349823500462) (lf 3539321)))) (node (node (node (node (lf 1335435) (lf 1080971123154092056) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 123159127523406) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 8781695104366632828964) (lf 44535523106831) (lf 44535523106831)) (lf 62129722499121)) (node (node (lf 147337511018506) (lf 1080987068958376032) (lf 147337511018506) (lf 147337511018506)) (node (lf 62126769446953) (lf 109959485259848) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023635) (lf 1062950674377408560) (lf 2023635) (lf 2023635)) (lf 70926889558125)) (node (node (lf 84628054252196339615170568) (lf 7600878300367170224158) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311931) (lf 6789167505832317108232) (lf 68723839311931) (lf 68723839311931)) (lf 942183) (lf 3244301)) (node (node (lf 88859811084653856798556166) (lf 9371783753541599313964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922744) (lf 1098982770468175884) (lf 140750441922744) (lf 140750441922744)) (lf 1080992019110461608) (lf 3375445))) (node (node (node (lf 13221666949) (lf 94568939716652) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 1015928) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 7010591501604692099110) (lf 53331750412361) (lf 53331750412361)) (lf 141303419314385)) (node (node (lf 13892968591) (lf 774702706844860440) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 116009885581324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901705) (lf 1044942872669356080) (lf 8120901705) (lf 8120901705)) (lf 140204578824383)) (node (node (lf 1269899) (lf 1144001175227432990) (lf 1269899) (lf 1269899)) (node (lf 34638576148527) (lf 9445588724443871952904) (lf 34638576148527) (lf 34638576148527)) (lf 1597603) (lf 3490079)) (node (node (lf 26940786663433) (lf 123156980039726) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295801989) (lf 6789167512429386874900) (lf 14295801989) (lf 14295801989)) (lf 15772246187) (lf 3408225))) (node (node (node (lf 1122313) (lf 14228414548) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 9371810782835944980538) (lf 61026184060967) (lf 61026184060967)) (node (lf 1974481) (lf 828755793683021866) (lf 1974481) (lf 1974481)) (lf 134706416615636)) (node (node (lf 12013707411) (lf 927825094444171288) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 950360687853895722) (lf 66524279136281) (lf 66524279136281)) (node (lf 614427) (lf 9445579743632896262200) (lf 614427) (lf 614427)) (lf 70927023611969)) (node (node (lf 4228112399) (lf 864783495753891880) (lf 4228112399) (lf 4228112399)) (node (lf 140200686117047) (lf 1098968476816801804) (lf 140200686117047) (lf 140200686117047)) (lf 15638241445) (lf 3457327)) (node (node (lf 92919941079177) (lf 105565330604086) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 6567806592340562624548) (lf 57729796874249) (lf 57729796874249)) (lf 110621361578709332567638062) (lf 3285391))) (node (node (node (lf 13490266249) (lf 900827140340645946) (lf 13490266249) (lf 13490266249)) (node (lf 105015105872015) (lf 9371900858127027437632) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704470204565) (lf 9002857878166480322602) (lf 134704470204565) (lf 134704470204565)) (lf 66528306077753)) (node (node (lf 10268893331) (lf 95668115193886) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 855758700151930888) (lf 34638576115755) (lf 34638576115755)) (node (lf 1040479) (lf 9445795918614033694780) (lf 1040479) (lf 1040479)) (lf 141304291786944)) (node (node (lf 1400995) (lf 113261241024556) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 129749620228108) (lf 1581121) (lf 1581121)) (lf 16040911015) (lf 3408193)) (node (node (lf 32438747488267) (lf 12483264570) (lf 32438747488267) (lf 32438747488267)) (node (lf 1663051) (lf 1153011673150652452) (lf 1663051) (lf 1663051)) (lf 1974385) (lf 3391869))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 123158187999296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027415749) (lf 7231970443788607258660) (lf 14027415749) (lf 14027415749)) (lf 70926084202601)) (node (node (lf 2885787659) (lf 1144021520219095098) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 1080969471739166784) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778329) (lf 9445615764733333897258) (lf 778329) (lf 778329)) (lf 113643491687329514818043960)) (node (node (lf 12282159251) (lf 105563719991326) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 6936714436824497684488) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826975) (lf 9445795919713545322558) (lf 1826975) (lf 1826975)) (lf 3293443)) (node (node (lf 10773348921001831055364) (lf 11543740460) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 70922862534705) (lf 855785088431357964) (lf 70922862534705) (lf 70922862534705)) (lf 66528037642281) (lf 3195205))) (node (node (node (lf 872488965) (lf 10940039198) (lf 872488965) (lf 872488965)) (node (lf 33538393350181) (lf 131955623329876) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465414) (lf 8560054953404329705510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 111225898279995991999184976)) (node (node (lf 9961448981879698046982) (lf 131954482577520) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11216124835161333678120) (lf 1080987063925211232) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1630359) (lf 936852081955274800) (lf 1630359) (lf 1630359)) (lf 114852565098911132447113276)) (node (node (lf 828746454143238280) (lf 837756400431480862) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 846751500763267080) (lf 12953559213) (lf 12953559213)) (lf 1876163) (lf 3277077)) (node (node (lf 6715398561535624495238) (lf 8855364991469339918380) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663171) (lf 1153055653616320524) (lf 1663171) (lf 1663171)) (lf 7449976939) (lf 3539285))) (node (node (node (lf 2617368583) (lf 878304193596047406) (lf 2617368583) (lf 2617368583)) (node (lf 129753983303844) (lf 8855446061760190873654) (lf 129753983303844) (lf 129753983303844)) (node (lf 15101206735) (lf 8560136018197622521894) (lf 15101206735) (lf 15101206735)) (lf 1153054011597586640)) (node (node (lf 14026924169) (lf 109961363914776) (lf 14026924169) (lf 14026924169)) (node (lf 7010591510958326464662) (lf 950352990869733412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 1099008059235991600) (lf 14564368537) (lf 14564368537)) (lf 9408965512754617893054)) (node (node (lf 12550627475) (lf 105564391079976) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705567) (lf 765693303332175884) (lf 69823216705567) (lf 69823216705567)) (lf 7047258181) (lf 3326245)) (node (node (lf 31339370061861) (lf 6863008546213539004462) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490512007) (lf 9002866873271107174420) (lf 13490512007) (lf 13490512007)) (lf 16175177957) (lf 3309923))) (node (node (node (lf 10268778631) (lf 15033983072) (lf 10268778631) (lf 10268778631)) (node (lf 61026049810447) (lf 9371954898024021098554) (lf 61026049810447) (lf 61026049810447)) (node (lf 679955) (lf 1062942977795948586) (lf 679955) (lf 679955)) (lf 2023543)) (node (node (lf 1243039678253408260) (lf 1080947481506611224) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 106115288719529) (lf 1098994318964588586) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056403) (lf 9445795916415010439224) (lf 2056403) (lf 2056403)) (lf 70926889525313)) (node (node (lf 999903581552427150) (lf 9371954888128416448552) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015911309471) (lf 828755793682972684) (lf 105015911309471) (lf 105015911309471)) (lf 16443547813) (lf 3162419)) (node (node (lf 101716168319113) (lf 131953610063926) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614601) (lf 8707628904894762926116) (lf 114912455614601) (lf 114912455614601)) (lf 140203907735727) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 139650862661696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129756332376260) (lf 9445579732637779984420) (lf 129756332376260) (lf 129756332376260)) (lf 70926084202545)) (node (node (lf 13624270987) (lf 107215269625920) (lf 13624270987) (lf 13624270987)) (node (lf 26941189365801) (lf 1144019866925072448) (lf 26941189365801) (lf 26941189365801)) (node (lf 103367511432038938879508502) (lf 9445831937515448074282) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523849851)) (node (node (lf 6715326495144419672198) (lf 123155906297886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001528610987) (lf 747672308155727880) (lf 138001528610987) (lf 138001528610987)) (node (lf 123709958062288) (lf 9445831958406169002064) (lf 123709958062288) (lf 123709958062288)) (lf 3178761)) (node (node (lf 1026915284316102818) (lf 9371765739143089799212) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691421881) (lf 1098979471933243404) (lf 106115691421881) (lf 106115691421881)) (lf 108807456308923179341512744) (lf 3342661))) (node (node (node (lf 4630618117) (lf 1008913530189774888) (lf 4630618117) (lf 4630618117)) (node (lf 59927477755949) (lf 131956428636256) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405666967695) (lf 855775192826642470) (lf 131405666967695) (lf 131405666967695)) (lf 141303419363565)) (node (node (lf 11745222795) (lf 86871619387416) (lf 11745222795) (lf 11745222795)) (node (lf 837769598262853778) (lf 1144037459111116896) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510288981) (lf 1098981670956531760) (lf 6510288981) (lf 6510288981)) (lf 115457138711704186634616894)) (node (node (lf 972878684850667656) (lf 927828392710619166) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356244527) (lf 6936804508817045258248) (lf 35738356244527) (lf 35738356244527)) (lf 1892547) (lf 3473689)) (node (node (lf 8486322024707295297670) (lf 1144008871808794668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 1152999578522746894) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16846266603) (lf 3490135))) (node (node (node (lf 13355786375) (lf 13087752250) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 1080963974449463350) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 9445588740936546369574) (lf 14027448521) (lf 14027448521)) (lf 16577880243)) (node (node (lf 1704078) (lf 131951596797976) (lf 1704078) (lf 1704078)) (node (lf 9076653868811560468630) (lf 1153044111160246308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627771322520) (lf 9445579740334361378866) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 70927023841377)) (node (node (lf 12617728148) (lf 123156577386536) (lf 12617728148) (lf 12617728148)) (node (lf 69823216607263) (lf 765702099425329164) (lf 69823216607263) (lf 69823216607263)) (lf 7315693605) (lf 3309863)) (node (node (lf 57728185999397) (lf 9371954891426951331886) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 6789149506826970382372) (lf 57729259987013) (lf 57729259987013)) (lf 1080994218402152620) (lf 3309929))) (node (node (node (lf 110511187370119) (lf 1335420) (lf 110511187370119) (lf 110511187370119)) (node (lf 91277957943850287122137102) (lf 102262903865402) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728659) (lf 8707691958588081111082) (lf 1728659) (lf 1728659)) (lf 8523800631)) (node (node (lf 14295441557) (lf 92369580261406) (lf 14295441557) (lf 14295441557)) (node (lf 864792845495894168) (lf 122608163455024) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2056347) (lf 8560226102284798001212) (lf 2056347) (lf 2056347)) (lf 70926620958785)) (node (node (lf 6510092313) (lf 92367299215400) (lf 6510092313) (lf 6510092313)) (node (lf 140200551866527) (lf 1098971775351734284) (lf 140200551866527) (lf 140200551866527)) (lf 7047274535) (lf 3506487)) (node (node (lf 828755251310133384) (lf 105565599039546) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 119311039013001) (lf 828752495148138532) (lf 119311039013001) (lf 119311039013001)) (lf 140203773255855) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 13422755912) (lf 26941055131661) (lf 26941055131661)) (node (lf 15839396036) (lf 8560172045895129923620) (lf 15839396036) (lf 15839396036)) (lf 62129722695729)) (node (node (lf 1206988890263601156) (lf 109964250021960) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62125695688745) (lf 1008916276016054344) (lf 62125695688745) (lf 62125695688745)) (node (lf 2023641) (lf 882806686598234160) (lf 2023641) (lf 2023641)) (lf 17114816747)) (node (node (lf 3825410069) (lf 139648580960286) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 8781397851398063046664) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 843877) (lf 3326217)) (node (node (lf 30239724216359) (lf 8264979109117012951084) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115624304824) (lf 1153024867290284044) (lf 106115624304824) (lf 106115624304824)) (lf 132506789388457) (lf 3359055))) (node (node (node (lf 11074084997) (lf 11544059948) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 16107110512) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125265038) (lf 7010564480006927826982) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419347177)) (node (node (lf 13892706439) (lf 94568200896536) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 1144046255204171888) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 1071961172301299760) (lf 6510288969) (lf 6510288969)) (lf 141304358985967)) (node (node (lf 3959644179) (lf 1080950780309930014) (lf 3959644179) (lf 3959644179)) (node (lf 69823350956087) (lf 8781496930589865377800) (lf 69823350956087) (lf 69823350956087)) (lf 1925283) (lf 3408159)) (node (node (lf 22542605918217) (lf 109962840309806) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495621) (lf 9445795893325266255886) (lf 13490495621) (lf 13490495621)) (lf 16040943819) (lf 3490139))) (node (node (node (lf 11208417415) (lf 13423370312) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060971) (lf 7379562422871689527354) (lf 61026184060971) (lf 61026184060971)) (node (lf 1712329) (lf 9445795906519405789222) (lf 1712329) (lf 1712329)) (lf 68727329415253)) (node (node (lf 82814444134824463330082835) (lf 837753101896597528) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023607) (lf 116009885630506) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007709) (lf 8560136028093227171896) (lf 1007709) (lf 1007709)) (lf 70927023808577)) (node (node (lf 1302559) (lf 139649252048936) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 846766893925957644) (lf 140200686117051) (lf 140200686117051)) (lf 15906709733) (lf 3309867)) (node (node (lf 57727649128457) (lf 1144009971320422446) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 8781397866791225835556) (lf 57729796874309) (lf 57729796874309)) (lf 62129856700463) (lf 3309933))) (node (node (node (lf 92919001325701) (lf 878304194132918326) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015105904783) (lf 900825486644019264) (lf 105015105904783) (lf 105015105904783)) (node (lf 102762089264516544363790356) (lf 8560136020396645777450) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1144050111280365750)) (node (node (lf 2080579607) (lf 7822194193255813709854) (lf 2080579607) (lf 2080579607)) (node (lf 105565532782744) (lf 1153029265336983620) (lf 105565532782744) (lf 105565532782744)) (node (lf 8389369941) (lf 8781695117560772362300) (lf 8389369941) (lf 8389369941)) (lf 141304358772929)) (node (node (lf 417827) (lf 102266124582956) (lf 417827) (lf 417827)) (node (lf 140200551768223) (lf 103358119936012) (lf 140200551768223) (lf 140200551768223)) (lf 15638257863) (lf 3506491)) (node (node (lf 1044936279962452104) (lf 123157785346106) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262138234951729288) (lf 1044925280483147812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9372026984762365821102) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 107212585238552) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 131955220676686) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806735) (lf 9445795905419894161444) (lf 61028331806735) (lf 61028331806735)) (lf 70926084153425)) (node (node (lf 1206988890263601156) (lf 123158389522528) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11215908654132681343016) (lf 1080977168588996686) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1728663) (lf 1071957873766367280) (lf 1728663) (lf 1728663)) (lf 114852675792889672658419804)) (node (node (lf 84122774184073) (lf 7822239229252087496734) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860077) (lf 6936741458422261956616) (lf 68723570860077) (lf 68723570860077)) (lf 106994141370981130044981282) (lf 3293453)) (node (node (lf 88859811120682653817520134) (lf 7600959372857044434988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441906360) (lf 1153025966801928204) (lf 140750441906360) (lf 140750441906360)) (lf 8855486620552901755048) (lf 3391829))) (node (node (node (lf 13221798021) (lf 107213927415852) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884139) (lf 17046683768) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434569) (lf 8560118003799113007142) (lf 62127843434569) (lf 62127843434569)) (lf 1153054011731837160)) (node (node (lf 96217938911371) (lf 95667712540696) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957927) (lf 122606955347980) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973286937) (lf 1153029265336860720) (lf 5973286937) (lf 5973286937)) (lf 9445881521099734106334)) (node (node (lf 1532059) (lf 94569274638376) (lf 1532059) (lf 1532059)) (node (lf 34638576148511) (lf 8781695088973470040072) (lf 34638576148511) (lf 34638576148511)) (lf 8929278100447367282850) (lf 3522847)) (node (node (lf 57727649128487) (lf 131953073193006) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 7010528441314304147476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1941613) (lf 3440993))) (node (node (node (lf 9740061028098481635332) (lf 14228676692) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 34637904994319) (lf 7600959380553625829434) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 846770192460939306) (lf 15101206729) (lf 15101206729)) (lf 16443654372)) (node (node (lf 12013756563) (lf 8265096191712208519192) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 950363986388828202) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608356753915930) (lf 8707718987882426777656) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70926889590897)) (node (node (lf 86441664369572064459407374) (lf 7822320299542938452008) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691307167) (lf 1153011673150554124) (lf 106115691307167) (lf 106115691307167)) (lf 16443613413) (lf 3178801)) (node (node (lf 128104447402149) (lf 109963377180726) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 6789167521225479897124) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 110621361578709332299202606) (lf 3342703))) (node (node (node (lf 110512261243017) (lf 954870335869190202) (lf 110512261243017) (lf 110512261243017)) (node (lf 131404458746023) (lf 8855446067257749012544) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098997070630109380) (lf 9445579735936314867754) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 70926621024313)) (node (node (lf 10671562903) (lf 6715398556030482104350) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550600218) (lf 6272559592575707807752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778271) (lf 9445804925813288452156) (lf 778271) (lf 778271)) (lf 141304291655872)) (node (node (lf 1466531) (lf 116559775957036) (lf 1466531) (lf 1466531)) (node (lf 35738356228145) (lf 134148203610124) (lf 35738356228145) (lf 35738356228145)) (lf 16577781927) (lf 3440961)) (node (node (lf 58827831894059) (lf 139650460008506) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695947) (lf 7010591500505180471332) (lf 1695947) (lf 1695947)) (lf 62129856946281) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p23009 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd46904e6381f20af26dfc6731b7d374e078814c8f27141c6e947078e0e1e4a730c7a51005397e2ae859e9cbb02b405980229cb712e437087fd0d4539663f686809caf10f47204e559b760e32729c7f10f25394607f807b0251393e34487eb100b201c27e88050d5d393634984fd068219bc3574e158a0238526f3c627084e16fc6f34e4b85b63926336868888ef119423b4e478a021442722c48d0d11390e2c3858b134539061e183e29c7f1fbc383c7f10fc1001e00387b90e0d36be2828dae9c7b04a408182f0962f1e5439747a58f8a1e92585cb3f161606e458b4797900e1e5a6e8c17d1ba138ee1a58e3688ff11a423f474988d21d223f2c3b5082d1f8e3f287e29ab30dbc2828d589c73141c6ac4d258a0e3492695cc3303b234aa71bc19705791d763f2875c8ffb1a14164c2c90ff938d671286849c6716141f14e3187fe13c2717c5e70e051e7e27b879e85931ffc3f642c7858e12a4164479f8d1e19a423284b30cb21e7a6ffcdff0d0138b60778103098e04aa715c4650cb211e26e1c5071b8536be1b48dae9c5301ec69a4e278a021be470a479f88f21e7c3d287ff0f8a1fb440488030d021ab42ff869e9c4b164c3f64e2380e2019c710cd370299387e038806700451dce3ff87729c3b1a3c6e64d8f8bd638623b4cd8f0ed1375e6eb81269c37373c3f547a9900e1ea42474e198ce219cc29f4e178a0a37cc1b184a90d81203640687998fca1e6270ac4630a25384e283836f1a49376627e834f1bb138461a88e0f86460e5a706c13906b5382e25b84430a19382605d8d309c0f00d40338e059a6e0542701c0bf0045380622984369bff122c1f14dfd8a0e37f2250c4a1095237f61aa8d248f0702f4698473f8f061cfa6fdc45b0a1d1dae3f8876a8e5b1fc43964df981d6008a6fbc7ff0ffa1a926ddcdbb100937d628283630d8213bc0b14df38a0a0d8c6904df18d2e1a5429f4def88da1a543294ded8a0a1a641b786c6890711a4241447f876611fa6f5c44b07fe10426f4c5570b9d379e1fe84149bcb11a423f47c38f8a1f0a6f1c50506ee179c3624de1878e12aa3e6c5730aae1f326efc5eb0bda14fa6eec691063a1a8a6edc5e10bc614fa6ecc5d50d610d6e283835b0216058a6ebc06700e234da6eac13902a135360848d4c9ba7050c05681609b8337043cf4dd18b66082a6e7c80710090cde27e866f066e1aba6e6c4fd0cde0d343574dcb8cde0cdc6db4dc981da03a40114dc78ffe1ff23d0c7a10d461fc44004dc58fe21e826e1c367021634926dbc4fd0d1e1b446db86af0ffa37063ff88089b7f15cc35f473d8f8a1cf26dec7c30f8a1fca6ddc8070ef536e60818675059536de3688db58d1e1a8a6acc0ff1a4906162808d58806700cc0c24db3898a12023a4c3b30901160603087490fee1c3a2bfc5810afe12aa6d8c5b90be536be34c86750d8101660bd858100b1037e299853701be0ad26d6c7f30e631f14398447d8aca11f26d5c5570b3936a6296865e9b4715e46d14da7812213c26d2c5330b9d368e02981ae9b431aec37e4d9f81ba0abe0bf82ae9b3b15cc2f94d9b82fe1944159478d8f721e320c4c171031136662af865e9b2f156432f4d95878e008a1d7c3a108e60eba6c9c085012d364626284aa8f9b18b42cf447d88fa199202cc059035905263f487cc828f05240a380228e371fe438d4d8f900e1faa6c6c35d0be5362e1398053041614ac0d74d898b66173a6c3c5630b9d36166b782a68aa30e842a884730761346e0bc8d1a8ecf102c27847338fee1d9a386c70d0e65064e0bc855d0325360e2b18d8182f2064a6bfc5790b3935f602c84aa9af7014c0d54d798e361fe43b04d77834e06a4009852b041d1f662b3818f82f2063a384c7090fb135d63fb87489ae705e401f856903251d362b9859c8e0b1c143a64d718b5e16c42784d6f8e921fdc3af4201810e085c1004d6d8e961d563fc8754832b05e400581949ad705e40ca4d69874600fc2b483be9acf05e42ae818e8ea71fdc3a94d658806104a6b1c7d70e3f1ee438f4d618e3a1e263f48788831b05e40c64d5f82f200fc2b481908e871fa43a14d5d8b7a024c1064d5b8b861d4c3fb87d29ab3130c2874735900e1cd26abc4ed082135560bf813b027e0ad234ec6790d392696022856f033925064a0858913491a76309869d1565354e0fa81ef0aba166a6a8c08d0b66083a3cac7e50f29117e28084c908be143a6a7c909122616144884d4d816635122d2c63d0b47169429085a29a97140423484c309552c260df81b316113526079814c9a8f140422383ff0865351609c81609a8709d46a0c5b90be934fe2dd820a9a7b34e42f843fb8286008a1fac3fb092a0fd269dc1790ad2065269cc5b70b6a13c269bc13b027a008a69ac4cd025d34ce3de85938ffe1e7a2c8c5930a2e16423cdc1430129101620284388e171c2c3cd4d318a060f141ff8445086534be34c86c29a5b1a6432882b49a572c3c59281c3165517e62dc820e8bef17e429585f686271cf43e2880e8263081c105813f0b7616f42784127826212640934307860e02441064311862613bc1884d29850206ba693c5590b3534960a281629a4721b4435853e89a3130416e8684890f119424384d108f1348609c81629a3f234450582d513d1347629b85231a3700ec0ca4d1981ba0aca68bc1710309) (q (ReplayFast.packedGroup 6 0x234479dc16b12253ce6512890d02d6232a734c68f1cd21aba79bc16b12293cd62308a189e6710ec0694f318f861432797c6851e5b36f42864f2b91a63ca632c8eb09e4f04fc0a84d3f86460e6a18ac3151a7e0c42792c6cb0dc228d2791ca330daa2902790c13f1e3f0c8c0a84f1d91d605ac49c4f1b947a0b4446889fb13d228fc51480f909fa19bc7268465096a13dc404880b101e164c39687ab08ee04741e083d100ba285c78e8f1b0272244a78dc7c311a23c744898f111e353c760b5845f14613c6e4688a29096a058c24c83f3087614340a88a31072a391a78cc4b31e2f196427b8eb09e2b28b4259865909ee3ac433689ec9e271b7c36586e11476389c51a4f11871e0542787c2eb0cb2290436a86d31466389c51c4f0d8d9a1b3c51b8e1514611d563aa87609e1713bc0a64db38fda371c351831b029d0bae5148a2d0d9628aa03fc07f05d6040c69a43b9877203c46d94f098e12170a783c5e70d893c162f386c2900b20143dd4f038cb21a12780c579035d3bfe22e80cc9dfb17543594efb811a008a3dcc08d0f713be61a883989def16e413a820a9b0f16cc6c34e9f9d3e10b277ac3a709e13bce2f38d2e879f0f3c3434ef188ea3bbe1d484109ddb0d842f786c49dd737c435f4ee98cd21a12773c1a103e13b9634c83149dc70a042fa4ee18d1e19a434f86810bfe1ab276fc1c919453b762658e469db70f242554e259c4a1a0276cc6910f5d192e325865e9daf1a643634ed5878a10c2769c103025d3b4608081289d9f09ec6a04ecd80f6049a765c45d08253b2624b84a902513b1e27684129d8b02dc0114ec387fe03b46f584130b8e0efa760cdeb07fe03061df8561082502fe05f80c100450ab602982ac9d7f162c7254ebd80f2049a75dc0ff0f2635346e44e858cde3a126ffce530f6e37fa75cc0ff1a8939de0808e769d6f129421c4eb586ea058a759c5730be93ac671a84789d5f045c3424ead9cc21a7a755c4a902c53aa627584149d4f19d41ba86c69d4b1b7c3478e9b8cd23a6a751c36f1d431a643604e9f8f321cea6f0c0511bc13a762ea86b09d37174c3564e998072105a74bc4db0d593a36334868f0f561c9440588010fe63a3274ac68f0cd21ab26e6cdcd1c361342749c6930cd21b543574e4985ba3922748c403082137fe32c85851bfd3a3e2af85ce8fbb04343ee4e8d8d5a1a0434f85d10b0616fc3204df981a601a40398df89d1701f406943b79bd605341db8d369bf30ffc6f58d370826033c0a685c7016237e41df470b8e161f9a719c3c31c653a2608280229d0f19a4742c68f0d5d3a0e24c8d449d031eac40586b49cff389423a4e7d87fe10c2332c5d70859198633285250cc134ce27986e10cb2143469984788a3f04e40a64007800e147a72dc6930d5d38ee33a86c09c0306841464d779aee1a026f3c655090937662dc820c9b171b8432c84d09a7700fc69d4d7789160f7a694c5850dd61a2a584c3ff086526962ea834b0d65201e1fe87ff8b7e104a3fcc1a1058d1fde3478dd88fe31d1438f80a08fdf013c21947e9806a00e424047df821a013c25547dd820e008a3edc4fb1bcd1f4627a8e5a826305f409847c78cde38ea3cfc6d30f3d15562818e008067155401947c582fa35da3dcc17d1b150eb60de8b08840307144d2417582ea0802156c17b1a5105de0bb82ac833b05cc0ce420382ea080a1d0c3a107590ec61d083b088f7119423d442989f610a223cc46508f111d623284748a1b13e428646af89fa1aba0afc4ff02bd1ac627e86b08d5b13f435646b589fa1ad2216c4fb0859109e27d8426885713ec215418782e2061a0c1c17103051ec63e287b08e4b1f1439247138fd21c4a3c3c7f90f0d1d063fc87408f571fc43d540d78fe2035a3dbc7f10fdd1eb63ff87ac8f5f201c3d74771900e1dc23adc8070eb51de63bc87de8f6b1de43e8478f8ef21e3a38ac7b90e291c9e3ee87268f671fdc3ed47238fee1c8a28fc7c70a3d137e3da84de8f631edc26f47af8f62137a3d6c7b309bd123e3d6848e8f571eac24747258f5e123a06bc72501ad067e0b9819e9c1713e47054e7b80360ad223fc4c508fd39e609c80ff02c51ace27e86b289a319b42684dbf8a0a36fa6fdc5011bf539462668e509b6711a46d94551806215426d1c17b1b4535ee0bd8d7a9a9b141c6a64d458a0e35126a8c17d1aa1350e2be8d429a7f05f469f4d2f8a0a34ba202c503080934b60bf8d2c8bf305f42fc43bf87460efa329c46d0ca50c1e0be830681c311bc070419182f206420d6c17b035906be0bd81ae840f05f410345138a02144a287c5010a1d06ae0bd81aa835305ec0d441a782f6069a242c4690909120623484808867140c21945158a0214521e4c3a50791083e0be820e841305f4104420d82fa0832105c17d041510d628184348863140c21844378a0610da21cc50308711b1e28286c68d7f141435f46c38a0a1b0a15ac17f05690ace0bf82b2856305fc1584d1982fe34620b3c50702cd0586283816082c7141c0b146c18a0a1b02362c5050d8937be3388dee9abb05f46ae4e778046372407e81288a23140426485109aaf355c0a64e7580721042690c5071a4139ce2b08df09ce3038c0a64e6f802a03ca736c3ff082539ae05c814506d6059628381649cd3386c3424e658a0a3992733c4f50d1e19a472d4e658216) (ReplayFast.packedGroup 6 0x1efc2c987b70f6a19646c5868508ea11e434589e70cd619a407289ed0dea2f2c1eb845d1a1d2f2e2a3858f0f961e1c1d047b5830e1efc3db87bb1b9e11940f684bb09f20b9c4f5866d01f239243d48e09179612643da8f36979705ac5e589149c1328e479a83c308a6288a5e5c3c10b062f2c50c83c31446343605d80ce979701f41fc47b59bfa37cc4fe87479c9a29020c3c1ed05d605ac0c383cf8a3e24520c3c1ed02d60bac0c3851f1221061e32c81ed02d612ec279850d0876198417382d1030e11d42c987ed09a21a14345884b1092240c33386690b0627b437a83630d8a343470b86470bc639ca0c3c6590cc20bac16881871e322f2c24683ce830f19640f684bb09e6143433081b101ca044c08a83cf1e562d0c2a383d703c2079c62c8c210ade061c2c787b50e8d0f3e1d4865903da05ac25d84f30a1a10ec23284f905d60e5437a8f57122e3a341fa83cd121107b63308cd505d60bb417382d111a2233446588c111a61acc23284f30cda1b8432c86850fd61fb43f98dcf0b261f0c23a850d1d1622bc70488cf03da1bd446a8e4d079e230a0f6c3a907ea231c1eb83d903da344a704ce0b088238244634e8b88760bb446882e7118219b427c80fb0f520f3474588c69c1338244644f6786aa0e6a7b2c69310093d8e0a281649ec3126425383f687eb01f41fa4f5f828204140b14f5d88c2034a7adc1051bf93d6634282c90d513d5e09c814e9eab163c03087150f9d3d4e34c84a10d813d460a084f09e8713ac3614e8982123a22190c35506420e6a79cc0b902c9236625984bd11b13c3e37b8f0e9e57344c08a81ed83da2d0a794c35f0172059a787ce471beb125c24c8df49e1b0d8c3604e9f8186059266ac2eb08b6144c1ca81548ad73a7c0af43cf827e0c8c0a742eb85d615ac17383cf12060b9c17683cf13ca108e0b588c0879f0bb478786b30ad63c8407182d119aa3ce407d84ff0cda0bb416884651e1a13dc32c8f1908f21b7c370879d1b8a1cd43d483c113ee23345178691026a0cfc1e784df02be284c1fe8423014611842198a1c9e1b28cc6f7c16b11a5335648689150cda3c64370890e8d0f1a2c34386df0cda279a175cf0d05d5166622880c48ad70bac6f984990ad61bdc723456b85da0bac79088df06c604e40b28df309520414079803b0b323c8c78780e305ce0b44789856b130225fc4ba86e10d4f19b478c456b85ce0bb479082eb1e1e04e41b181651be612a408280f30076166446f8f231e261acc01e8011001e367c3308def01c60b44737831b072a385c362868d19aa2794512866d09ee196478c84790dbe371451788011bb61a9c2cb85bf0ad533563708f2913b6278c32c8cd51a120bf46474f298dc219b478c89f51e4a02e44dd4f25867a07ec6424f1393fa27ac78989869e47081c106827b0d2e1b1a789c36301723c4c4e14f1b96fe08746344f158e861c72787c2e713d23c844fd82eb05da3c8478781390b3226146f9810501e600ec09c836302ca237c6ea83951c2e1a5c10680b913823c4e19e81fb17c631841148b6a9e1f2344489816b14623c3637b8a4f88b6144a2ccc32702a10bae79082ed05ce0bac5278a3c87eb166423083f4949f234451489e909ee28fc52786c91e19293e4fd84b501c63934404859308ee0ea478d42eb9e2a3c4c5208f231e2a1b2417386d305d6385452742eb85ce0bb47918f1501c63c3c46986c91c8e12b42648f2505d613f416880f9079e286278acf2305ce3c8417680e305a23c5451589fd1e4a12cc2328a4113d6234c27e8e4d01f2202c3db872d0f561a2408e83d508be2862792c66d0cd2295278acf2301c60bb417382d11e2a19a478c8f251e5213044654f2985a2038c78a86691e32278c726880b0f6e1a24713845f1e853c9616880e30cd23c647944f2385ce3c8417680e305a21acc7918f2513b619b44fe8f171e533c844fa4f2585ce0bb40718f2305a21acc7928a2b1466119427c84f313d619b479580f914821a4c1a08e4d100a2024405843b0b261edc39687ab08ee1a2408e83d50752160c02e83f514313c9617382ed01c63c8c35982d11e2a19a479284f51e52278c16880e305ce0bb479186b31e2a19a479284f51e521a441a08e4d100a202c21d872d119603e47a7c11d00ba034a792c66913ca393440587b70d0a29ce32c8a24924f3c9453986d514c9235e49388d702d62992792c6cb0dc2299a791cf251e4539be7378f511e9e317c1198b629ea3084c114822716d13d3e10d821d16ed39be7378bf116a208845ed4e6f9cde2d3c1168be09cdf085c10a8b56938f084c1148b6e821f03640874929801239ba48cc03b0ace35aa47fc8ff069e0d1448c48ff91fe0d1c4e3490192520d041a6890092530d2419e834b12513a064df89f903f6260a46fc00b003603ca3fac8c302d62412359c4b911bd0f3e23283cf0f3a1e9c2c987a90e1a1fb408e83d50d0d121e051815e81a302f4068447b87863a021e8c6b31c361a221e7c465090e11ec1e8811d0e521c343d487f5079d0f461e883db0f521fac3434f4d8ed6202c72648df8966130446f45778aee15d42554aa389e611e2470c8e109762a8a45ec16b11793d2e10d822718d52016402850c9e933d2437586d514753d2651786d314693d1e0b588ce9e8b03740794f43944e16145084f419cc236d279fca311e7b))) (q (ReplayFast.packedGroup 6 0x7b425d818701ca123c48988270fa21efc3db8e531c920ecc4848d4f08ba37e4069890b00ba0f0c21e83e08fa3061c1d18bc703da03941d987d109ea24523e8c909104e1434705843b087a24446fc890a891f02dc1d180e502720f540a8817d072a0e3c191832702ca213441b80b91e4a210a1eac1391ba63534408838f1c0903d63348e5a816f03941ea8de5090203c45e381ed030e11a417682e7016e03d4251848f1baa043c034805101911d1e29d865e89ab149c29c865e89a70d8c408448f8caa038c168831b071e0c8c193814b1232123c0b280b9015a04c426a84d30cda212c424881089ab21b4435881089a712ec16886850fd61fcc6e787c30e62047402e80d30876143427a89eb13fa3c4c3a340b781ca0f546f28655030e2f1c0f682e705a202dc18d838f06463484247c915120a244c57c86910fa102de17380e5030e34a407c83d51bca195424080f101c62f1c0f684bb05a2123c33684d10fe61f0c398811d00ba375441488271c0a02dc3da8908891f21b443589131a9a38121eac18709320f5466a891287ab0b9c0c384991a5219b407c80e5098a12645e381ed0976061c27c82d11a1e3354414882715ee1cfc702815100d204fc48280b70f761efc6e787b71c9a134472489170caa353c24286f501c60f5205bc4f90192034c05180b70876242c28683c309a613542474af78cda12ec27c82d106360e541918915120a13d434887d10caa121407183d50f7e200428686a5087616fc20b43d58cda03e43db872d1c9204741ed83d515ee1eaa694ccd51205343e26284991212335669081391e2132e601d848495f3244c3368902884706bc339857d0d8d0fd603980d2830f2f1c0f6816b030e2f1c0f68d2909ea32e437084230cda12e407282ed102a205c46a834d0d1e201421d83f5071e1cfc702806901a50fd61768bc703da32e4211818711aa34a43708e1d1012371c3b9868f069a13d466a839b1a7e32ec18d832711861a9445b813504320bfa0c3cbc703da34a427a8cb90dc2108c3368cd501ca0bb416883f51a1e233c0c3839b1a7e0c6c19388c3116e1a442e087d10d4a1954401847f0f86382c463418785da343c5e381ed07ea233c40b88151a5213d465c86e1084603ec25c80e506560e3c39f8e0500d2061a1fac2d119722f1c0f68d290dc2108c27a82ed01ca335457c816b102a205c34388c9087a231c1d983f495f303ec33684b909f214343df87b70d0a195423f816b102a205c463868711920f0c3d5845d15f134a65e381ed05da37ba343c4490d0d343e5e3816b03d9108e5e381ed05da0b9c2114cd599aa0e545e381ed1972039417682e702d6205440b873f1c0a01a44698815102e1cfc70288c11a1e0d2445f80b50191343e27a88c101f61b2425c81878192028c05a80b7117e232422085d70a1a1eec39a8797030e057a66ac3950d922f1c0f68cb90972039417682e702d6205440b88c1119e19b437a873f11a6235470284f5069a1a3c0348f33100932e65e381ed05da304e0b588d0978f03945e1c4c31bf504267af851f1a4204e40b280f10212380a5cec65f0aca12025a4c5630b9e14cc68e840d0cbe121259dc6cb0d1e1a1470d86ac8e9313143a443d387a61ea226cc20b0b7216cc32141ed81ca07b426c873f81e2055226cc1ed05da233417389e501f228c433684c10e7e0cac43388631c0a05446a680690266243c06480d309fe028c05b80b502be28744de87390e761e6459d84d90f560f0c5a44b3b887610ac21485d7078628bc2308a128e7f07b439f839a90233d7c59d473f8d9207b417688cd05ce279407c8a310982219c4318e0502a235340348133027e243c06489f701460cfc0af87390e7e1edc4088e491c9a28d437a8a2f0b0a2d263da8a12891f10a43cc848e967739741fdcf5f02ce059408483fa85d7386436241ed871e0c6c17688cd1462130417389e510ce218c0728327064628cc4c089f70d220bac071814b01e203ac0f6890f1a42059408480ad004507b607c82d1067e04d459d80c900ba078408e87290ee20bfc0fc81fb03d92cee09a886710c6028c0af87370ee60bfc0fd89bd165302bc05a802285d7147c48789f70d22260418d80f90cda219c431833f026a0bac0fc82ff0eee1cf40af80a3029a0324590c13d02762bf6039806900450bae19f886710c60bac5908afd022a2f0c10b8b4895fb2ca410b8afc964301cc0348e2085d704d419f80f905a22efc17f8c61022a1dd43bb8b210ed61cf40f082bd02be028c12d81ed850a26f2072c2e705d6335433081ed01ca28c451289e514661964687890f1a520e3c1938323130227dc19f8bc71972045459d81e7182608a45ce4d2985d60552687c2eb0a3d2f2e34886a281cb03940f682eb0a3e3cea3dac45701a51a1e2f283ff0c8a10c42ca8597094a3baa1e7cdf1076f1b046c786c2830f137421540e583da0bac07286e1030d03960f682eb01ca061e0b583ce81cb061c32c84f301ca17f40f684bb05ce0b440b583b70f761ef43df8dcf0b26371c3db84751a52362c77086870752240c4ef89ed0b0601f47b08df2876f07b40b584bb05d6143470584410f6a0edc28f89088f6b147c48543b79a62147c4148827016e0eda072c0e5030f07b417581868cd7114c686418782d6147c48640e583da12ec33082e705a206c427981870f7a) (q (ReplayFast.packedGroup 6 0x35a687c6d71f1933562798eac866f1a3c19b48d98ae6343a08fc57d19a9012e025811e8ca3130446c417182163ad2019c1710065193e32785330a5a17d432886c68f3f13f43cf4fab81fe37f27c6c693066638d272dc2e90206396a71ac6690d5d36d633986711be2376c3614d9188d23642454c6591c6a11d2213c43d0786109a3fec6690ffa36d2027c04f07ca0f22447c3a30a72149c7d1488d911e1ba4370888c911f223c37788a89e7304e479c481d827239ca090c81d064e055479381209e63217c32c88709a47149c29c85350a5e348a40ec5350a4e3e742e787a187460e9c22e84108243048407183a3090214d429c852f0a4e213c42f8871063e1a4427b881d0d92348c32c84b30f412b367988802903b1a441d1848110be038c29a85390a5e149c76e88671a46206e25784f70cb21b843d0c7a108f1048641c8121064e0e8c6f58dd51035048609083271071048629a801f0a5e00647d68fab041a3e34090839707360ba41768123035a2b3440e412186c209dc06780c9024604841cf4fad8022149c6b58d811f1a0bb403c839f072e034c1b081218c76044472e81209f57090c41c4f8d802214d400f8527064e0924126820f1b020bb403c8f8d072d3ea618d81549dcb0c8c09f83571dc93e4e4048dc70d3d2f5e1d38535074a14bc2288f9308652cfe1d185390a4e130c7d14b0b8cb2344a0e8cb3f161607140e88bd69f4f0d841ce4fa5874614e429384c71f47197c6f24fa19cc2135a7cfc45b082120b634d84f0903f0e8c1d3841108b6207c0b5886690431964354481f874614d429383a70b9e10440908deb08ae205c1938151027e0554008852f0a4e00640ab859b10360d841cb812305da0ba46c081ad103b0eb4416481b802214d400f85270032083c0628243019201e46c04121874614d429383a70b9e104421d832710ea054427181550a7214bc37d839f073604841958821103e206c40e86cd0d1e13d425c866910093e761d183a708293e4e05e85f30861314e22b8410983b17cc21c4121824a048259fcb3f18a606dc60e4893912622721d6caf71f260eb45ea81c916293e6e1d183a5099a0fda0c0c18117c208d469f430d861a13c2090c46b074a0ba409086770955120626384809f330e8c1d2807b099a0fca455cf990dde1b744554f99911a1b544484f9796ea2e2c10c8b669f272bdc5958bf7036e30ca29fcf970dca14fc7c988a89f2f14fc7c9889e9f2b0a4c6334f938dd61b7c450462b887e3904383862a9d5b12bc28646a989ee3ab423c436583420d9416643378da20cda350c36d1d41135e35084d70d5134ce25c8d329e2302342dc8f1093170d341a3898a80b709dc02d4f918012002c0624f8f877e10426b7caa715661b3c55a46538ca614fa100c0471add05ce0b982009f1b09dc0644f8b8af206a2796c55d03d600dc0c84aed83ca3e2a56ac2171e592b4e2be81ac959b18dc6d5418986b20e5a04bc09703112b2e2bc81ac958b2b145768acb036a2b4a562cacd158a071c56a4acd837606cc5664f8b8af23e2602681ac9f0f16a41014f858afa06a27c1c053034d3e062d385c29eff1b2c4e54f7d809a06aa7bdc04d034d3de62bc81aa9e2b010c02f41838e86060a04bcf15012d3dc60228f70833f01140cf4ab18dde1b8c5584f7787ba163a7bac5ab04053dce305856d0b1d3dc62b8819c9e27022478947558b561d527b7c6d515513db604685f88eab1d5414f4f6b8afa35ea0c1c02d03053da60e581d11649047e08f810e9ec30234139820a9e6b00bc1d08d6101313cb60438f129dc716b42be8631085e3b8a795c02d1a2d3c4e2d5825705461d563aa82029dc3011c7704f1184f6082a775c2a31af2026a770c56f1adf096c1518d6f03393a2e28b851b0b851c5e3c787169d0f021c12882029ce70d7c79c4e5d899637ea358c5d90d6110a61e1843d0851396e265812a9c871b2c74343ed87da156c01c83be9c3712dc21e850c8117036c04580229c2f12dc704c4f50a19380e077814c9b1f12dc221880497e32ddc5f88237195534661268208961f08f41ea4b05832e0d2c61e4b0381ca0e62240c0ef090125264a8858512912bde57b81cb037e075c5814af795ee07440dc8b0e95ef2bdc5824b8397fa08cc5c0421b843631dc60482131951086e10d8215044e2f9210dcbf7043631925a5cb831a322d2a4d6c33d032e31324a0c93f1c8625044d64d8b806a02025f0cd8b17c22da410f8b5697c308945f04d8b9726302c10e8c789a7f34fc110823317cd34fe5b6821b16b534a60dc81bf17e1343e3168daa9127227c2c2889299ab09d40d44c8593d2250c2c389e697c308dc5f04c5b81ca0bd25f6c0b705e92f7619f833d11f92f1e5fe8b5f0462307a5b9cd5d0b720c1c2784b65990a32ec10b8b9e96a73cb43444af9937a07ec4fb40778b720822036c07700da008a57bc1c5179915d62ba8b5304262dca2bac21d042e2fb21f0cb6518b608a45ee43d58ac6063a156c57d055907b62618e46830f15d433b40b7816e0bb40c388af01ca205c40a83d4816f061c5e381ed016e0f8448cc9130dc224521f0c0b7178e07b448c83e110da1b844384919978e07b405b886b0dc221ba3e8ca3d0d9e28fa247c6c30d8a19cc6f843e187aa039205bc18701ca0b9c05b83a307c221241ea890287c302dc1d483a3178e) (ReplayFast.packedGroup 6 0x3c0e2598f028b8f117c820845b149e053437e84ed1d9610442e38ff7877e00e40694ebf897a3afa78cc45d01a53bc622f8dfb08b6054426180d309da01cc060c0c108213b4632c8ddc9c7b149c011433188ba0cc2681c45d019d0e0e1ff844b08250cc60a68b2101a5053e0718f1880cb05b40b4833102ae01940b681691da20cec334904d10161edc0a78e3d10ce23347018a73144a12cc27b8685070636da0a7c37d00ca05b40b48ed1029e132c6818e469da328d472e88d49d6713dc7fb414fa09a20246e38593067619a4032837d20823acc27b86591fee36dc6ee816901c60c6c461813f029d3ace0b488ca9a1301ec3da4d03a07e143a032c16d02d20194198ca331cba234a032c16902da055c6818e3d10ce23347018f59144a12cc27b806513ca19b416b90391e321fb40718dc7029a377409f89f680cb05b468181571c7a219c0b488cd1c0628942598f590cc20cc422e8eb300ca27da198c37d0e0628bc6d789f7066234241b990351379340e0b48bc30cc2117c22d8e5d149e37ec46588c70ca21bcc24884970cb2233c2c28e7705a20b841c08eb305ae230c68188c09d6713dc2328ddd0ff6200c76c87a507fa3bc2681c5050d320da409f905b09e23b5c681840107fe3aca73bc65909ee122473b87ed0752164c2088ff709da39c2701ce03098e03bc240813d02760ef40118e1f1da1418e22e84168e170ff476c43f3876613146ca806b07e501966d7867506d23b5c31785e506fa019438581571d96034c067840300ce0312830c4f71bb93f561ff8fd4a0bf19041f6841688a3111c2288e7ca0bb111c287505b9cba22cc1b28dfa878f0ee41e38f8ca0b30ca4829c5cb08253cbe25c8f2e8e1736bc82987028c5318a4385842c9a9738840808d4aa0af0b5c17188c0a0ab132c231850e8f4716143d150538dfe18d4828c67506d23b5a3d1c4bd0f453d665128659146535de3368f588f5b04fc701451587fa1eb2264c7050e391136264844d0a291e8e23a87a30b261e543f68d76a09f161c244504d8676390a825ce6109ad3bce2c28466937719644dd436d86da3bca693cd27147136561d28d94a0930b744ee50478e361c42822c67506e61b1a783c67506e63c1a53cc6750d7d1a2e34f8821100229e43458a74a087084c607504183da061481fc4630df940f6347869114b940ee3798e14a07319b416b8684a06f155c2cd458182e601142c0503585323332819c6590d4540c633a8064a05f17e4049813d09e138fe2448e3f0c4d3f562f28fd49b53148c2e4820f048d35566aa814c8fbb14846d443c78fba0f1a816ca2d142227d425e9014a057149c297859ca05314bc29c86771cfd20b629c8535074e20b2813c5270a5e166a6d1c1ef1b4607da812c6591459307629783a50a6a0e9c60e50238cda3ac62598eb0a0433c645124f5d80f63d7280fc5852029407614d8cc4a0371cf40af90198146033a26fc7ab09bd405e16e89eaa02b19a434983471c9d404e01d8d80a0230fc42d1500f84ee3542806c03b1fc1402e1498c9c81bb037415a500984522e4a803cc9d180608a45c55005834e06a402b857ea007130407b811c8127024c10743c7878e36425dacd0302ba2ed2800c5b30419299e0bc817d048529365338347067e2932533ca67069a290a7ffc4ef02a13ff61cf839706ae1bea7fdc39f072e0d7437d4ff98bfa161c4a441a5834a0b3a696c9f7026a26f47ec8fb096e714140d080af058e0a341428d2d16e53fde2598e2a93db235416e89ec8d1716143db868a9feb0d741cd4ff3892e126416541a383de068c0fb4ff1864e3c9a7c9c68f1f253fbe37b8fed86ba38ea580c11702362c027edcfdb11993fa67f488cc820f0b1c1668107056929b6348868f14d93fae33a86c49f273e4c7214493892613c2326c64d1f693eb62c28fac9fd30b744f24ed989fe3b62548c4b3097a2a427f3c049015e3e327f2c5b304113f8e09a815e9fc3158c6b545978b2e1a12762c0b11d893f7e37a839c9fbb159c6c04fdb85ca253a7ecc9f7068626f27ebc36107353f5622984349fa7157c32e4fd198fe31ac1138bea973b17a405e843489072e742414fcf811a0a327e6c35707353f2e1ab8d2e9f930c9c0aa4fc7864e09327e2c11710353f0e32c89f49f8319644f14fbf868a2012757c6591d5e38aa7dec34701e93a861ab8ea09ca33aec7284fbb9c1a279a7dcc0bb1a891a0e1b180bb02c901fe03f86829f6f23641d64fb58ace197a693c659144d068e0d18d269f6703bc0aa4ee1898e3b827d8c1fb05fd0d9624b849906c93ebe09f832502a13eb616484889f1b03ac07880229ed3130417186888b2f0b2434f45958b2a165c6f84f53941a19645024f23827a054273fc3a508d612aa73bc4b31cfd38f6413816d10c538be24c8e768d43148c29585a081c303f40704683899a01ec71e8ecc81a3114c068406586da1a847178ed680c7018c000806489131a0c244868a9cff39fc3454ed9826a3b62410c4b310413b8607784829cc3398423a4451892a143a21bc0bd0bde10da1b8c10b06e234820b0c4510a1e125424c843309da058275ac0b500d20322756c1bf1dc12cee3348b3a9d0f02347914e49842e3a1a4d2c1cf1ed1240633789a4820b04140b048ff86de3d4a470c6b311c11fde47f86ab12011b3636687f688cf130472440d788ce)))) (q (q (ReplayFast.packedGroup 6 0x1fac20783fd0f5d1d1e81d8a0e8e5302c423181850d5f019450245c7816240ec22f8463098203dc03284ff207a1d1c23284f70cb2171c334873b0d5e1ab41a385d114ae114439445c789ee119481d8065207a29742e380e31c5620843ce85bf1db20ff47654747a076118c0c28a7d14b619a409a83470d5e406c407473b89ee1304404880b0b261edc75747299d1a0f0c52c43bb88962c22065c46107f102c605880cb0e760eec7908729024229cc43189f7144a1d1c348846509ee038c4108eb30b7e1e7476c83fd08263b2c20a843b08ae28bc1d487a314251ca65398f2105a20ba451284b313ee2794348866d029e1ca239dc0650196281a39bc52b0b9d19960a681270e8e13b403885291f1d032e0658f210162342405880cb07761cdc39d81210cca34cc07181550e8e0c6c42a884d0d22385a332c73b0cb212e421d866501c61e444f8843d088627cc76189f88f233acc3ce846509ea1a4476c83fd0ffd199621d812109ea19943a3844310a91cee32c84f509720b4417482ed0e7610ec22e850d1e5e1efc33687b7190a122239dc2ed05a2196427a84b91cee3fe4332812301a519960a681551cc213b418d86910cca27e239bc0b101960eec27a84b90e6e217442f89f5026a1a4439d850d0f761ef43df87351b8e394c3a38791144e1e647038ffb01920e5c4f180a3065603ec0af479986360c9c35285c112fd1e46508845d1d86034c50d805d00f239042c5894c8e8f375c0a6473b9422217c42e843b088610f45138a1b1d86034c0a6806707c51cde16882e905da0eec4fa8a1113c6253409a80fb067e162c75f902d0fd61fcc39a87c302be386c70580a314363f54513472f90161edc340470b8f861e94286847508763bba1ddc4811dc23e9470183bb0e8d0ed603c80d2819702c4032870b027e1eb4428885302a205347a98a050636038c0748d331d66206c21d8dc50d1e200450784d70a0a16fc20b841309ca100420183ff1b92387c5018101019610f402a8a01099a0ed470c84aa8e1713d4058806510a2214c4f78e030d223d4c50284650e5e038c75987ff0e161e72397c4f509720554730831b08ae385c50043078b660c1a332c45d1d9610442df83a9209502c6058813f1e3e019450380b11e421992395ce431b823aca332c16b016b019446240b1816a233405a80b120c90f8e2768e751a6d03c62768eca816312e446186910162232c32c80f101c6206c3ff831b07bf13b40a840f189ea3f240aa8e61116e0c6c39540b189ea1a4439780eb01e2205440b84b9016210ec225845d08ae143446488cf118e1eec3df87c1078616143cb8e530fc60f7c1f183a900ba1f6c06485d7165222fa058c0eb01e204d440a88170cca034c06781511fce012418d8327117e008c45b834303f63a4405882ff076623243bb88c70f86386a397c815102e12e47e4814d02aa22dc18d86650e5713d421d845d0a1a233c3de85c11bed199683480d30092033a2b5c3430bae15aa0d1c5bf1f2e08941188c5c816b05ac83284ff13ee04d4348866505a23fa47ed80b514e6289423284f70346038c75988210f3a37142df87af10020ff43518ecb06363fea0d1c4f710ce218c2608fc902aa39841988981063610ec22b8a2f0b821a8c5098821100204646ff40b58cca0b444fb869110ce218c26080f708d2068c07880eb0e5610ec225845d08ae28745178ffb14260f0c2c283271302170405a805d00d20f8c3158f8d0f220a4c6e789bd1d4a0d645b98a34816b03246f387370e761dcc3cc80b48e5703ac078886710c6034c0678b211fce379c0a8873706360c9c3b98d2d1301068e168886710c63f240a68749066226045908a2f01a61704580840d1692068c242466593ee1a4409a84c109fe19945398a2508ca13dc39480e31d6620843ce85930b7e1ebc3f683fd09123b2c2098a2f08ae1614509472989ee0554730831b08ba115c3518a2f1f5a284a332c9f70d221ca451787ef01c603c4075872b0e6e1ce439d87730e5a1e64801805d019202d64fb869110ce218c05a8981063e2ca469640b58146219c431832701a61ed4702843b0896284c05a8a1d137a0f0c332472b8fde03ac07880e313ee1a443948a2f098203dc6f380c900ba400c395872f1b8e1e5471f8981063e170426b8655019e11fc21d844b142638cc50e4e3f80ba219c4318327019e054421d844b08ae2c8450e8a131ff239026f3c9f7026a219c43180a302be2ca47ec47ef93ee1a443948a2f10ce218c2608fc9029a1d240aa898114260c6c2e085850fde379c39b87731b8e34b426b86550192121405a83bd1a6d1fbe276886710c6017471f8b21129e0a6c3158a1d08961fbc8344e3f818e01248344de7898227dc3a48a130b0a405451a80f70e92284c2c28f0b029a27dc09a886710c6032406980a30876057c19f8fd913ca02d48228d370ba20ef46f38e3e8e53219c431845d01a6033c02e804920d205440a6831b064e038c7f38981200634b43b88728a0d313b469b83bd0821419e18f86a4a0cb0194462806502d6281a82dc32b06360e5a826c07301911ffe699882108761ffa820c8030f86382a70bc65909ea12e440d86a301c6200c73087c30876385a730c155029a0c6c73050358f3a16fc76c83fd0825398627684110d460ea47304ff788b6061422f814d09da104420985611fed) (q (ReplayFast.packedGroup 6 0x13e2658481111e120c3f4804f0a76352a7ecc1011c413f5632c890c9a4f349c51b4fcf93823ec64dd89c29f5b048c0644fa18ea223f27c7cdaf1c9e01dc35f472f8cd21cbc7de4f2b8dbe2732752c54f046e3caa406c5d3101a3a92708c2e91c213cb624b8e469d3f1a4418f8fb09d3b3a7474f838f19453a7e65d8e9d872a0e4464a4dbb8d1e3a7269fc4cb0a1d34d621587ba80df04040378d34950b36ec72647ef868a1fba525c20b06a60832141c6bb050617da523c2730af235ea2adc55b077d25a64b48a4714961bac3698a849563172c20b405780b206b402b84aa913f28fc5588a0e8eb3223444488a10dc6227a100c571036608023a8c6e300c91d2611e8f2c8c0b048c0aa460397c234fc11c8223169d0fce3028f8082ef180c7c0408b857605da03ac7510eb200160ce8005040501ae06980cf02a2055403a806b01150ee622b83b90e920ecc74880eb07e63e32557c3271ba92aae1af8e9e8f47116c3d1815102aa13b401e84108f472f0c3d14a8f81c616f20c4c2e9031106de0db81c9186925a64b48a8f0db61bc45574a8f954e1b7455a4a4b948e2a2c36a8a7e948f1b5c37686ef155525a65478a8092af002c4b4479f92aa254c4a889570f3e25324b5ca47149524ee49d86eb0dc225aa4b4c08d1bad24ee4b486e512dd24e649d86cf12712d4e25c8b5294d302341074a478dc21b7c52347338dca29a228ec1f703e201340d741779aea1ccc0cf851d02ed1c5e2a383db00c61c5c1d04f2f803e00740098dfe9e3f1b8436586df15553c1625984b914491a0625c85851c1636f43404efd81fe37ca71ecf290166211442180229093212c42480bf136134160bc8e3d1b012cf665d8c4f037e06f40d98d05167a305477ac0370325302e6058e789ddf065c4a74edb811a081a605c363142a302a76bcebd00f2346c0f74c0b86c6302c51a4a158daa1b8452049499ff225242c58a149dab28f437487d106c6282a406c80d08593b0e09a80fb067e057a3cdcf2108d2141c09c8d4d1baa20740a68f8d064e02b4201879b1c9e13c2760c0431d7f009c0304b5796ae0934807824296af00ec6c18d810492148c0468277041d08ce1198b569d6f08247e7820c94b716ec10644a3824e04bc076849f0946040452d4eaf8a0e04e45394e8d81da0552215c7971b9e10aa73bc2e91c5939d60cb826e98171b543658a329803072c7954047808e096c0ce4bf197de30040df8bce846b04e40b24233846a08cc1139008846708d45be823317e108d611a823704562dda5abcc0b16ae2d4411c8bf096af08bc5ab4c0b97f22d6c1168c0a8aff15fc76d4e6186fa415c68f4e4f8b76082271fc66f0dba2012331c46908da198a71bc3391df938ce1be86d7016138c633682db06912fb65f682f2891719d4363442b885a10ac2458e9682c302ec0b04e2b85d238a2712c6990d7d0c16006800b060a08ec10685330569316e013854316e70f6c1d0430b861617e258bc23d1fc12a365b986e91519291627a86e514892a8e62d82f295230d8458b45bd895e2a8a0a0c4b9152104160a08104812716f40494e1789fa3a326fcc44b1bf1363e36c8d8e9bff1cfc702434f869e10426fbceb70d89379e0d08106951b2a3436e8ab89baf09246c1824296af08c45ab4dc1804200440794db58aba346a180c301059936a634786a49a5b17bc21a47e588ae1f92642ca8d0dca2a1a547ca8f0db22a1a5b9ca8f0d9e2a325a4cb4914821b9451d4b498db21b3c51c47c785b21f1a590c44b01992a9627a84f315492c5e37a8f04961341244624437889e10da580c45d20b129f6201809494e711ac77a4a5d85c2413a52dcd3709e129665f58c1f044a2d7a21ac0bd08960ffc21a4a5789a223123c5cfc113d51c9e393878a948b1a442e0906694370ffc22484128a07140c71845cd8b9a09342b4841494071964340444587fe111476a49f38cea0d7436240b5816a39024f8c2470c8209ec6d4456b887e15aa454cb290191201e3b988088fff389423c43138626057a3f9c43b1e5d1fbe34987988fc7161c72547db8752038c23b47c180fa1ed23d7cdb50d8115ae149856a8ee71dcc17f47ad918a0b944a347a388be116c0a884ed01811de622e83b487571de43a840078756001a3ccc6691c9d1e5601d818c8f23112c760474785c20b8c459473b837a3dc221bc3c5086d1ca60bf817d06211abe01d8fdc82b302f42f48554816301940588a0c816b1e543e040b18162056405a40b19cba02c2356c5cb04990da633a83691dae0b3c6a183188d170a1c342c28b0c53014c0d6434981f60d2471b45c78ac2157c6f24597887e15ae1e180a50bae18a2210c11d162e39020acc15900ca2832207c43f078602942b54365a06e155c39b415981621304032836509ee196420781591f5e04fc4bc8ff702a21704071831b1f4238aa0acc365081e13dc2328159016237ec261845b08be13040328421022e38ac3ce89ef0d223b6440388208843196427b84651cee161452b86911cc2038c71590350d15103e0ac806514110d960588dfb09861aba1a7c5610b9d056626080f700ca13fc05884631bf6171c394846509ee19643a3868f0cd21cec72186ad02b20d3c2e88451081e0b4417281171c561e743d787a906ca37342108a4486cb26d41b28946881f196427b84651152165c34283a90b7e) (ReplayFast.packedGroup 6 0x5fc2748143093212a402b852b0afa0834145417f817239ac7398285051a050c6ec412b82fe04ac49f82b7049e065c15e879705b2094c17a8c3c84a7094c49f812b057a093c16c833d069626247af82b71e1e1bd44c38235017612f40a284a11bda1a6478883190c9e0aca25ec727132e26644cd899309ea19b417dc5871899094e49f82bd056e05fc1278797032e1c9c627833d0696094c4ce83231ecd094e3938c4f049e23fc4218edb1852094c61a42bd927e04ac195836306aa0bec15e82d985b222da17dc7271172267407c87c70ed6202c7428986857b0d8c4c4832b127e065c09587270cde3934405876b057a03e445b417f825624fc393881301f20b6441e866d167a20d40cb817f06560d8c1aa82bd10823d3441d417f967a20d449f812b10260b640be817902f605fc39384bd10760bec3b844bd967a20d449f812b10260b640be817b02fe051418c84bd0e521a641ca8b0510810bee17d833d10be0e548014b3d82fa05ec05c835f05090bee0cb833d188630e46148c4f05f60e3c62544bd894205ec49f87271cd63a8c1aa883510820d2c59e42bb838e30d2095c12b1eba24fc7d580ff1e5225c415d898512ee309c393897b097a1fbc77e8988984f162c4bd412b907224fc7d580ff1e5225c40cb8793040e04ac6688c27106e3942626c44116a5309e39385a31282309c62a8393189a094c6194cd181fe3ca415b8f831d7104ae49f82bb01fe3ca44b881970e4e0adc71485a3128204ac265883719c630fc37d83630f2d0aee16d8984825703fc71489410b463ca415b812f1ef620dc3938fab056e03fc0958d9f057604bc03884d31cba1bea15dccd119c60aec62a4d3583de3c040fb4cb9835e354a0e8c4410ba6074200bc017116d1e662c28798988b06d464d4c3788c60612612c4cb0df2391a605c3771e712dce25986591aed211622f897a8e4f1c9c422457f9afa15fa580c46f1ea121ce27b887295ef0d641ce49c5856a0b2a422c845130d26de0158b7290eb30fc0e58c2a90e712c423c487188ae104a131cc2d1756098c62f48559302215445b485f832e0cf461282fb18891dc60cb877090b309fc7c2485785823e1242ac16b11e5213609d884b806a03ca424c35f021121164c286e11301210e0b38165095213bc786479783523e0c0d3852f00120fea3b8c33d186d1c36386811c8e4f1b2452746dd8d9238520f6c1ed01c90ebe2ab862d0b9d03562638de4806300c41d7408b81aa022a073c47301cd1ac606e8d5481cf1c9c073453182aa3c2c1ca86c089b71bb4058442d803a2332215c03f197110a60b884ef1d4d0f4603c80c8830f0d847ef401d9cba147c00b886710c63aea00cca330dc628c200bc019030e3564215851f01de038c8048017003a214442e903d109a0c74348881b10d500660c38e6508560f4428f80ef01c6006400f885f10a621b4425903d095e19b416b8f16830f061c214442b830e03fc6f9842887a303fc73c83d11be610b2214c51f10ea21cc75d43d19e8639e20e8cd3519a9061e0e884290a3e03a40768e5d01fe35143b884af030e05ec00e817910a22154714807b1c7a3eac16880b7109a21ac4158c0b15ee1fba0c3c4290a3e061c42b8eba830f074435584cd0a3e03fc283807b1d763e6c29c88531cfe38340c341d189b610a4215843b088241143b884af03a23e6480441d18d563a5c07f8d450a6205ec0bc853710d238a405c807b0ef20b4442185fb105617640e8858307a221aa215c6dd09b610a428f80e901da03fc6a280a31cf21dc466a87bb085617643588843108a39444db47718a3e03bc82446b18dba33543dd8dcf06fa0cac1b8836b10921ac4726884e8d6313cc25786ab1c7e02fc349884c89b7147c74b84da8853147c74b842909b7216c42c8eba885339e421484db06c63d0a26ec6cf0dd2283a26dce79085b285476a44298a3e03bc81a80ff1a8a028c73c832b1c361eec3b887971b9e10a426e84db085a3eac6f9835f10e2290435889c290e3383482589ff138a2abc74f8988885b21c443684b70a3e03bc81a8e1b01fe351405187bb0f2e0f0c21e842d0852136c1fe8871160203a40768e79065638fc7a9504b9d0a1ac44d84e3f849e0dc405f884910e638fc4284f539382176451f4b01827235647a9904b1086175c0a88b0110d1412e436900890e3147c21e904b10de21c475d504b8a3e03bc0718d332093217c42e8ebaa08b215c42a9008a06b13cc81a503d90de21c46e4503589ea28aa816c6dd0dae28c27a1ced50dc228343778a3c9d2f03fc7dc4e698cb219a473444279c3617643dd87971b9e3a5c2134df78bde3d0c6fb501b806e049a027c04f1dc138be717812ea01304e475d814ca0072ffc61e81b319293fe621785f687bf0f7c20a4fd98da61b544b04b738a8e2dca002c5710b56099400243d18672176436b866907a13ea637a8f06990b014c13981a68a77321437086eb151113566ae85b31b4e0832027c4cb0cc21354077804f0a76120a1dec915063a24120a7c66d029d04a60718fa8809f132c24080ef009e0ef47ec81289fef02c44834fe981da05327eace1f11513d4e1bb8e789e6328842eb89c09a973f5448a44479e6221b2027cd3f099603bc77084830fba1924223804e942f162450b4097810a08dc2a7809697b708945ed47378a421cda3f4cf531415))) (q (ReplayFast.packedGroup 6 0x11a444b866115cd225e56b889704522af244bc98708d222464c2865912fd198e121893e85970b2c44a456589d20532030c04300c10e1631c903685972af4234856515ce0b2c1938ad7070a1fa2165c8910596198c1c28ad685970c8c165489195d6224439342cb88da11bc15a8adb05a2127424f839115ae2b7c1658229057225d2331cae708d21fa200bc16f02da005c4794565910e13943318565082915662ac8662912b13a40a845538a82154c3318ae6912308a456b44938922124a446c71b0131088e10a8b92844308844468b6304462dda446c239044a317a110cb7d18ce088465541a383463e5c10b8c6e9117068c64e4889911208a4118821717cd22264448b5b04262db2444c21904562d3a443c55f0cc50b7e16f8952910b148429185f2910711a4278488198b2344c0e28b4290ff227c43c86d50d962a0a43ec6d1156a1b9c55c46d18da21b6c559487b953a1ba454a4879a05a227a43bcf59146121d618680fe861f16ac1328f711ada080a186c30f06190b6616c887517de085c5ef48758452087462e4097805a025a38bc02b0e2d1a06375868090cf009c78a485f8476145a369c6d31d35136e1be84da90b719d47c7485784523002427c6db1c6d0ee642183b8811308640444847847a361a41dc27f10ad0ebe2d683ae906b1b2c74a46498c92365a185c279061520b660e801090532f5c0084307847e0c1a40fc2731af614ac7b048198d96385a385c4af0e15204e81c8a56884312fc210480d8b7240ba3ffc7a11bf11eb625987fe86d31a641b447a98d963e4a3a3c6ed14b91ca63a387ac8d1b0a047b5408984aa02247c3453f9e6228da29ecb491e9228c229ac8cf11aa234c46888c711920f0c40641b98a6a06e45fa81bf183506e60dc81b3198114d66288c3103962f4a0e1c1c30a6a34ac0ea81d3162914d60e18b111856075c61f41c3838614d40de81bf166114d60e18b25038a326a0e1c1bb0386070459541cf839e14d45f881bb03862fda0e7c53d10ea071c0e78c328a7b2f3c5e681d517a914d60d981b91889058e28384f1093e058a00fc17d0016007c04683fa8a2f063c0c685230016083227dcedb040e050c0b2444781723b6a21ecd170a2e011a07fc27b1ed9008637383391b7500460088f210041004601080111a4603fc21e8889106a1a644458890887b03fc0088d23087a1d44450443d8042004469188350d3213ec05840ff9a46223405880108043111c42740119a4603fc22380111032130421e8881105204e4757868d004221ec171853502e2221459f88770dc621fc3368f1709ee196478180e31b6514d6008883b105100864148447087a004444081390a0e204a008c011087a219a008c0ff10522cfc0a280110042352227dc6e30dae22b207fc8290a0e03fc27d85350a7a132c44a453d8a6a20a427d8fab01fe10f42838d231112228c36b8dc31c7221e4814832b05ae12b426388991cd2228229ac8291ab213ee21e84471cba220221ec8290a7e04844168d23088e216c29a853d103221f427d8e0d10ee19b416e843d103a211a21ec43d110a13d45a984270b0a221c394888289f7216c29a84470a7a21f421e83c3103220b469184b909f621fc2328cd50f76207c33680f90f5114f66fe8499111e0d546e18aa31c1d14d629a882d1a46111c40c853d110a13d442f887f0272383443b866d05ba39c4758481f9c1a21da29ec4471a4614f443f8659110914f632a83a30a7914fe223853510f614fc40f48959b8640a2429c8531bd920b669184470d921bbc416887b1156224e75188538952384a416cd230dc2111c4428d230daa1b8445686c911fd207e0b7881886a70d4c70745358a6a149c3d08f9d1f5e173a394c3a30a72149c37a8df51f4511ae33484b90d261b547df444788d6207c223446b90521ca4223853f0272141c17c846b105a38346f983630dea12641ce888f1545204e2358f0f10591ca641484471f3a14d42938aaf0b9d19767ec8728888f210c223453f803a20a229ec4c51bc914be32c86a2888f21b429c853d0a4e265c29a852f10b6214c3d087031336204c29f865d204e111c44988a116162262223c5390a7a149c4cb85350a5e216c42987a10e06266c409853f0cba409c44a88970b0a111c689489590b6214c3d089971336204c22081410a7214f429385350a5e14fc27a850d0f7a371c2238ddc90272254452889d114e226c21e86ef19aa196440987bc9337266c7d28816933705bc433499787460e9c7cf4971983e2e8c10e8c8a92db31fc658821919f9259e22e8ab0911702c436486d31c2a222a42fc4c5111d103e09a840e8d471a8c6e38e5890870e8c1d38c52903f3e743d0881e8c070d841cc41818302180a3cbc79717e62f8c10b8b5890830b4c14e838c907714d429c869b1d5d20d6280813f14e5204e6e390608f8f07ac77a44b7896e395a3cbc79704520874630479796f2084c5b547718b663d822efcb5516ce087c5c545dd8bba146c2ef472992da1bac4b3467f993619ec661464f8cfe32822a2cd711bd100c62a283db006112f630e82a8894316b42e785210ac237ac2fa43158962161450142d996ea2d541098b66857b0af436a86e113b10af64eb86cf13a9094e3658e68825704ac129835f12e1094e09582b700ae25c20bfc315041614cc15940578a0e02e47358e731e52) (q (ReplayFast.packedGroup 6 0x3a1a3c0c35d0f010c6634c83188a93152442b470b89e61c2a56bc4f716e51e860f2901086631e84198407f820601fa18ac6df062907063718ed0811707040454ad185c622ba563c45d1ac90ede1d283a708710bae17583b687670ecc20b4ac38c72034a55ec01108a608e206fc0df1a712aee68c824495731b9c5194a859ae2173a162c96708be0b12097c011165104060808067025d2106542884088f33d0423c437f99d60dfc66e423f847e3f9241dc83b17550c661b78145063114ce2968532956b17bc0088dde95633bbc4f245338a6617d21ddc0bb07752abe22c9052914b19a442747af88a62e723c0c2e91b711ad609a8693068e1ad2352c8a50f5d103e07d840e8c2b12e437884f50d220c741c6877d0efe1e046e387b70f861a9434486150a191ab622e85cb12ce0fb432341b5836a073a2bfc9671ae61ab221cc43900210b166b486ac85870b14161857e952b05f47378243106d198e73786628387073c0e1888d806e360a394c2d31181177e4468c6f0bbe087460142df8e52234416f8a0a951b333461081c916852a2e3368b52949b084c63e457585da3af21f0c57507c124ce7c18f7b0191154e0df825b1b0a154a491c0450ade3d52111c3a704450aee58f8c7b045b1cec611421595f62e5439d8b60837706ec63f822d16e106ee10b8215172d06d60dd892315da06d465181b3188506d60da82ba837730145fe81d303762c345768bd89247248c59981c71659248e0e68ede88633f442189043196110c67a5821517f908e61d283a708620042117c92304722dd41178b8a847308e41168c9c9247324c5c2823119b12486526892112460d044994a8983ce0e7a219c08d019d089e32185730c8d088e1d28433002108861108b83044e08b45af4221972e303c1148cb08433088410c8a89042e088a544c21918f208b45b64219845e08c410c8b68915722ac47e4a87916629d64a7816b11dd14ae0c68037019110ce2298432856b081c1048013003614ac29981ab056a0b1a539c0371fc10fee05f83fa80af0dc402b80b9209922b60c6879511fd04564568115022e2c72456caff02362ef2444c889115929761a0834d1209295e6348b6f04623222501cd1b0a4a03720cac209040e148c0ca488b9fc2068e0d1888a93b3084c1148b7093af2ff4635821d170126c62d6862d1b3922b645689b1046e2f6a4d8cb51043e2d8a1a2c34513660d044d84345868a0d2c4ed49c596ba085c5f445778aee16824cdc99b16f126865af8bfd042e2faa3b9c5230a4a39ec10641f98d2604d41a38fbd16ca20240fc8772933b077c6b342b1806e0632157c2b1055e14cc00d820c93372e6c1158b588cbb2f1c1158229174510a6336868082cf19d408582cd08521a340b343178cba254a188c3111b360c5a4afc03b01ba14946c04107820e38ea49fc93f1276258a49fc93b12ca1b7c4b048ff80e2049a289c6fd0a25239603c8ed703de15740fa46b5886210cc2e880a306261ad2470c8110272374a036c2ed00da049a456c88917f2319c10e8b7c911b177c112823717bd17fe2ff8f808e23153401783a08ca722343884581804e1602185c17d0616194a455c16b117d1abe3578154879f00442fa83cf0be11ace0ef868c8483158c1208d1a890712b4241869791c21acc25784b511c909161228be10e4d0bae34a86971bbe0baa451cbdd1146240a083c6950d3219d408389f30afa06ac00a810d1389227e675889f199d229e36f86e1145d229634a86971bb60baa451c33f068626c2450cc131461227e17e8c7e913b048c1d6489b9c9622663b48e30912f0b9c773488785ce379a081c1031c550b3e0d082ce9097090c7378726832700ec0c9483b985a09a4656478f964e0714654478d84ee3b6a36bca8b15121b2c54346d18dae1b423c2cd7905451d5613a8f7c8acb06fc2a9455983b620ea24fc1bf0992154a11dc27904760c0c03b447387223682236c5430b850b2e160827d1f05095e12b8754825b095c7ba409b84ae16ac10187570e3e026a018c03105962b1c09684e50ac61052018c2cb158e2254018812d006e13942368d6a825b11a41658ac71ad200c41f4889509ca104c1208d3a80630b2c563812d15ba00c42ae855903d21d145738d671ae6404c0128abd04222b84561855106031e3c39080a080630b2c563889515762b5c57181d7157a00c4108824115ca150c30b830115c20f6c62d878d0fae1f3c745858e86030b2c56384e508d221c46b4403195c60b2c563849b092234ec1fb8301110e4034573803115850c06272841480632aec1658ac7025a2b7469d8ae107b62b5c0eb846908e600c44af89a10f0a03940ed8d7514ea2b441488172825b0c041658ac7092211a424d812d1ad2115c1fc412d95760c0457182cb158e0b442b28ac30232124424f812d09362b841fb83db118d0c0655d82cb158e0b442b28ac3157a0c040ef889505962b1c2728d671ae611b6120841486032b44022802715ae074c16888950232017c387830101162b6a180c46d08de127424f82b506020aca3a2c1e903251596234846f093e124401d812f01e5154e2b7804685970b2c56e8553109615922a9cad7157600a40e485530e8a1c7c44b821101422af243fc5570c72167a39dc25d0e75154e44b82110aa6345a425c46908de048c425487990fe21e45468a80912f) (ReplayFast.packedGroup 6 0x33cc20f861104e233ac5cb8085013a1c6438f87230f661d9405585dd06760a92031c06119e632c467f861100c6312c0d9825d172e00b43c280a080c733fc0148cb1008e31fc5cb802d00c501860148061008600dc59e804300c2158c0148b97081a33b40178cb1013633fc31885ad011233e40538c7f010e027c38e87050152312c2b28b30815305e40ee857d1efa09fc22583ce814f00a4030809b19fe022467c80430ac600dc5cb840d19da00bc658823d018e06445d981dd1b26127c625409b808601842b18029006e2e5c2068ced005e10246588af315ea018c63f85b30e9208f467c81910c1606c40ee81e71896060c12e830d041a020c7754063810e026a030c0430442303c5cb840d19da00bc658806100c633e2030c04304422e5c2068ced005e00a465883f10fe2248a023c1e5148d010e0148cb119fa010c0bc8037014e33e430b8543015233cc5cb841704620e8c0bb8cff008e312c0df856f1d5a01845d98c7f009203fc0a3815082ef150c1ba81770fae000c0cec71f0139011e67e8cb103ba1a342be8bb31efa09d463f896d008d02a667e80a719f232c430b804300522e5c11880a9033a33fc0e48c4b018e3ab45d941c983ba15f47be845d128209d4124419d99fa00a40538b97196208c467c83750fae1c7c0638bb3010a0272054c02919620c041f440a78086025e3e3802881130fc43e7407599f22e5c01680638fe21522030c5a904a23c2403a404399fa32c40218cf30c3a303c115854f172e093401680a102ee1c743908cff08261d0c38484031d4a170c0d985a918963bdc63f40478b52356c044404399fa2e5c04b80288057048c6c5402999622ce4014804700c208440158cf3172e06ec2d9804319f2075c1ee806317663c447b08cff189609742c04063804e02143298ec080872ce46588029008e0184108802b19e606ec4ce8c4b168606f40228b97004e184439d825d0e961d3c6ba871b0e2a1d7c04c8ebf054e020c04283d91ba22ecc67682771abe07a41bf402b8422158c0bc840d19da2e5c0dd802b0b66018c67f86311e222ecc021808501321c7438c87890e4626dc67c829f0ae6312c12d80a908320f3c13c85f480c716cc5cb840d19da1d0467c86391bd101860238029167232c40538cf3172e009c050871d0e321c7c0a487050e261d4c3b281c9033a33e40eb83dd0c4616441548ebf00c2018c17180451766337462581db0d190676014804719622ce40538b97004e028438e87050e321d4c0e4825918fe080c28d829f189601140de825103390a7e31685730b5a158c0bc86b303be1f3469885f504bf09fc1e74259808e00a46588b39014e2e5c01380a10e3a1c1438c8753039218b442341c9972e2ce46588cff0e76312c599823d0ee203320cfc19d04a231fa053c40d19da2e5c01580a10e3a1c6438f87050f121c4c3a98765136e33e40cf8c4b008a06f439d8cff014e31fc10182510a3606720cfcb97081a33b42bc81df10fe0f2c1d0851904062c3c63f404780522ce46588cfd172e009c11880a10e3a1c64390871f02921c143c487130ea61c243b281c918fe011c67984170c3a3a2c0cf8cf90a86075c7bb419f972e08c401380a10e421c2438c871d02921c143c487130e3e1d943a981c918fe011c679861d1d1600fc12c8c4b008a06f40cf84bd00be0b543a28cdc84b3077c6b941c9846216a41018cf90c2e11b2023c231039233fc5798af5014e33e430b854303ae26dc74582a3055233b42c6840704be312c0238259176621d4675425f849e0a7c5d9886704be0b8c675855919b90a7e2be85b9085e03fc1568daf0bf5029e39180270c6615cc58a8bb3008602141cc8c4b037a096c02f829f02d2029a1ccc5730aba350c0ef8d310b3d07261f9873b06ea15342a58c4b19f233b468081df007e3f720c1ccb106fe0e644bc4029967232c4607802903922e5c11080a103061c725a1c3af19fd1d0630587408f9f18cc3e74431996231fc2188f1284ab09541288bb3189607743464061804e364c82380608e23084469d430187960c02101c0871c92080c625824f04aa15e40ef8d7b17650c06017823106021c4259fc03b02a92cf61088fe0966731fc043812c9247303c0198549036206cc67c8c4b0aae15e42d04097981e031c04b8bb28f9f15cc0f58e5e8e83075c56a8c7f0b66009c1ed85471ee6248c3e587cf18961d0438a85491d82303c5d9823d1ec105de0508d6302ed0fa61f48cec9663031c5d94b2b95a2244a0f6c1ed073d2c9646682d513c92c763ca8154962b10bc7674b119d5a312a585c52320252c162d980931b4e083a557c5251b4916ee2dd869a8a5f19a4347852e94d3007c800424792ce117c2e58aaf1a0635a41238401017229a257fc0d30c7608ca575c2111a3608cc6c48e6e950b171c5424ae7837a2f6250fc34b1d0926e66c0824c8ba717644df85d3137117662ea85d9143d0a5e14b8e7495cb08dc6644ae39efa0332416c66d05ae1a22065c07b019516ae4de8299145d088e00880bb044620b22b8cfc313f90eae2d580450ae209940ce83ab0bb52aa637686e315512b860058adc95bf168c6544add88060302427c299109e0ce472a4adb917e39ac46144bd846212f254acd4b12250b7e1be82de8bff05e454a43758a8617fa0b3c37502cd070627b81c084a712cc12948578f1a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b84549407580ea32a464981d9164d06f665283db195106ae0eb82ac814f029c6d8409d8a42148c04e81aa82eb05d429e41bb94960e6a0cfca3105ba23320bbc5950d7d051e0bb8d8515f61cec5ca4047808e20ea08fc78f037e06f459a4107808a3afa048c0910135029e2be811f014e06aa054c35d020d029e0098daf0bf1028679185f8812f23a447186e111cd010e29c83a7156a010a048c09113961b944ea40918dd63caa044c0a10392022454086e715590226376819e810b0bac43c406190f61bbc3718a9680b72e545b0826516d100e66978e4f0d8500ce02d85051fd61b1424b9004804f02140008027014e024403080331956072c04485ed06c217bc2f583cf0aba159c01c8ca8811301840198cab0112184c1008ca8812301840198cab012e02440dd8ca90d3a32bc3268ee5028e17e4054414780163f72048ccab00c2025c01980a915de16e40318ca90d3a32bc32685671dca083c04980910cc2192c4414097812e22140ea80890c2618646548ca70e9a3fe40ef826280c300cc1228061048a00cc655814703ab36c404485730c2632a2019ccab039602844b486130c3232a465387590ae600cc2ae859b03d2075417541e98152113c6a041d584f202a20e5c17902fa09120e3c013001602020a9c153036606fc604415397a2072c6234085804e00040538085006602a452781ed02a606ec0f481d5038d07b605081d503d908062ae839f03d21d320f6c0a1073e05541cd835d06ae0bd407f8fac83af36bc07f41d5873e079c064839b03a70d5c07f41c98de214ea0e3c0a10c3633641c3853b1502067e36f8a82828f09142dc8fcd157502160548033033e06ec0a9814701120184042419f833e054c0a381ed0111067e2dc85730aba36c42cd85f104f211340cf41bb8aba1d320cfc39b12d1054e30d862119e9052669d83de814f009c0008149006602a422e81790c8e105c209855d09d613b4201815308fa029a0a4c0270002067c05480610291067e50d80a90b7217ec22e82268293385443c412d87ce0fbc25540a78bca00442f185e11c320c2c352409d8026082a042c5011c8e1244793815109de2032030c279073500b60f8857d0a39009e0308001004e00b42888cab1de2052456f4061805a009c00080611956021409680a7195102166558cad0c02022404e81e9010a32a20a4c69d195e391c2618660814f1a743578cae810b1a746578567010a3ed2050c0a7033a2a9c3748ab2813b0e7c6498cab0c020e24053406383d20e7a016c45d0c8500a6031895900c62574370895a804f0004030802d004e05241be802907be0554527839b011215a41b080ab15d6026c0d881db055205dc001c7610e36027400180a082eb0d8404d4149829205d2013c39f005a000401381499ffe00a40a38f2d0d7d009e000802d004e00a44b486ab014e0e1c1178cd719b633641ba85430b4e15b43e987d50f6605242ed82950b1a06763778aa8804f01842ae8001005a00a44b480a7070e08bc66d80270b3a168c6df84eb10e1009e00080a7070e2e140f581df004e2cba02dc49d09ce1afa016c0610c7e157401681e9015500b600080a90c86112400884590c7e01841cf805b03d600b202dcd7307bd00b62ae81790002077c01688790a0a165435f8a79095212742528e1908021054278830d007e04e469b805b06f1064e36a893c82eb00a40ba4183927625820bbcb9504ba2d820bac38b014d051e36b86d110fa1b8c55b412d83260552023c0471892096c5d840279876009c39d84c9014100b601680008157404c0aa40a984920864393409b8136274a053c53b14fd027e04f8b35037e2c4a04fc1d7037a311a04dc9c90dc2274204bc2bd139e3dfc4e640899ade3c7c7b78ab6810b192c33886be80c7018c4b186e912dd001658f8b371626094415087630ebe1c143a9800480eb01d459a81d319ad01d60eb81d5165d018e37186ef12c901860198000809b09c41cd404784ba09845d44043874a10e201cc69d195d00ce119824d0e4d00b635288788053186c3078cfa80032bcc57a8cb10052010c0308cf300c600b401b8563006633e43118039042206440d881dd03ce312c0008ced081606ec7888bb30aca096c6ba875f054e0dfc13c830d1fc900062b786230a8e0f5c2c787c90f9635d43c3856507422ecc0008f11033d00e6658806119e600cc67c8623005a018c0218029172e00e463f8255010e027438c871f0ea61d940ba82a3036206fc0ea8c4b19ba01345698559057e227a01cc563006e08f47888191176607745884033812e00b61108c0f196201d4607804300c600b410883ae805b32c4014804300c600e462581b3006631fc5cb802d01421c7438c87430ea6345c28c8e48807318b42b985570b5a05ec0f287cd1efa1a34698825e8067018c021802919622e5c01680a10e3a1d0c3828033176600e462581b3087900e62b981e50ea900ce0be8af315ea012413d80ff008e26c46258699036600cc67683a30072051c3b34063808600a4031821114e60882031ccb119fe018c63f8b97010e0214096406380c6010c0148037162d02160ce875680c732c46078075181e01846798cb119fe18440318bb3010a0804625408580c233cc6588c0f00c62ecc67f8611005215e457681e51efa0214218828b038e0b0466e408599fe32c45d9826100c2) (q (ReplayFast.packedGroup 6 0xa042f941479612347a08fc4cb1da5041e1398598819b1a4c40340ab88d22a12053ca2d121a27d480f8a1081433d7c1fd409b8cda398a047c8af0ea22342044c10b06f5021635586fc80eb02e40644063893639f2030c45b01a5013619290590b96023c20b814d007a35a41df855b13e1011e259865909ee11e2019c3671cc100a669084990a1d009e27b9032800b3a0c287400389ee196425987fc800300040018005004e011c014804d111a026c044402980060014023868d00a6018c7bc8f8300c2021401982c100ea00a2042c06110f1018e0018005008e009c13980a680c3000c0028047009b0e7c165839a808f000c0028027008e07740f0839f01360132023c06300c2011c0028003004e021404dc84b0ee2172443c81ab02e5021642580530ee235440468321018a114c04281e305ce0ab432240859df2368a031c061008e0014001802710963544044853d03563f2a030c0630006077c03081e880c7000c0ed809a80c3000c00280271dc6034a023c005000609cc0558003000a09f4140827302f6009c0318089010a078c0ed88790eb21b141758497094a15842af85c907ee1c9c10d80470142018433c8a76810b0014001828104fa018c044817b004e03340fb85570c7208e404240cd8112000c0bd80270ac621e43ac86a480c7000c031800481570774425406384fa0e6a026c1e10135011e055821b07b6011a002c0cd00c600140018027009a047c0f4404d819a018c1db8005000605ec013804d1e0e051c08386a504e2212c0c880371dfd041e2908563035a212c0098106828f03340318003004e17241db817b03b2013643c8003000a01341cf81c91265047e2bc863915c503360448063000a000c026853d13e624ca026c003009a00140f640a78406212a031c0050006009c2be80630c6203347be8275111a212a031c003000a029c01385ad1096158c08f814700c625a20a3c57d0bea3df459040a78afa09d4053411f8006001401385ad073615f442c827f1b1902ae08f8afa814332bc5268c0c808f301c0238ca4800b02840028003015607940f440ab9dfe0012050c00500b6009a002c003000a026e1cf808880c715f40bd85ef04bd00160f080c8800702840318005000617942f3809b009202ac0a3884a81570284055888d004d02ae0318005000617942f380270c5a026c05581f3109601a40a3c0ff011a224c06240ab804e02840398fe1004e172c00140a18006009c002863101a5026e0018027000a016e31880ce8007022400280270006016c04d88d9028e060a04dc05b0429024601b80d280b7000c03180050136212c1cd81d3019d000e013800500c605d40bb85ad089617d42bd8ea10006016c0a980a10cc5016e0018005004e16b40ba844b0bea1484055400380c6001401385ad02ea112c2fa857b1d4214b42908457081a05dc1be850503620e7c072846907361af4582884b05da0d8c0f380c91f223f84108865f012206ec0df81bd00b6000c15441bb8376072c6578ca90cf228c20e5c621188e094463b41bb8dca1bac78e41778b5a15cc81b85f5085e34c20bacfd700c5051e0a386250c3e32a20a3cca70c4233ba08fcb1f043a2c1a031c0630a79026e1cf81e701a5018e01385cb004e3c645398727004e00143188e6f1e22033a02dcb6104a22da2023c21318e9001601380050b66018c08f8fcb02ee08f40dd80471aa20d8430186c5092e19cc02d80e5111e171c0a3405b927e36ac0a94047837600140138063023e05f41db80470396016c04d81750519072e2ab822d091d060e0a981828377001401385b300c6047c7e58177047a17240dd81471aa2004411c83611dda18e424b81530396223c58141cb905e20cc37088308377009c00285b300c6047c7e581770b9205f41db81d682ef3adc1b08208823f0014013811f108e0014013811f047a018c083800b162d047e0448063000a009c08f808d02e61724083411f823e009c00280630b6605f41db81e90aae05da08fc027023e1724031800502e60edc0be85b303ad05ce3ac81478b6605f470c848f1c4a403a08fc027000a018c083808d0052054c31c80ce820f37441b6900080c714f40f480630a79027e7e4884d02a1018e01385cb004e18e443c8005086616cc0dd405b828e016a002c84b000a080454481ec80b732b43038ca8800b018c08386ab023e027c0a3820106fa016c002411f985a317c6568b271952047c30383aa828f183c3108cf6800b027c0028146820f05cc29e406382e6212c08381cb0402018c2d1818308ae075202dc05b0c1e31ec10b8b94839706c43da85a2820f08ac0b980271096158c0bc8c2d18be32b40e58b2716ee021c11781b1061e3dc4108874f0e2a041c1e58364845f40ac2478089045b0d84048422b82e6212c4b4822b00c60c5a115c0271096158c0d880aa840305cc04441ed842a212a0b9c20103d1001615480050ec61c140f68c4918f633dc1288172842b009c101c56301550806013884b0ac62b0c0f580aa83db2b54116405b80b60a9c3b18705042a085c15d41e988ba19120dec1bd164d07662e281d79c323ffc35f405b8396016c10b81d8828f2ddc0a38b6083ab075c0ea41d99846097463d41779c3205da0ebc60d0c4a32b20eac60f19e1072e6168c5f04ca32b20a9c153185a34a465441c985820e6a0dfca991536) (ReplayFast.packedGroup 6 0xc420f9c6db109d04de36d81f281af04dc06b41d18db2074204dc2dd0135080682b8b08828f39840a340038d96000a023c6cb008d032e26680ca83cf00140f3405786be015a0f9c333108107b61ac888683cf2f0c16241c38362070a0f1c2ed11c9030e4e389c4817f030c00880be83c339bc8008232834338040d08dd905090566582824281e3172c07840d181a21ebc0ac80bd0bd201e46ae80590511072e25881ca83bf3b3422e8664839703ec337846509fa072c23d41838462060a0eec21103b23f940edc65d178e2b945c041d993ae27644d041d789f631b20eacb71046e2faa0e9c11717762ee41148b4681af0aac06b41cb81f6119409a84b107861eac26f8739084a3b0a044cd45011208d20e4c68f0d9e3f1400141bfa08229120dec6590d0105d63728174826304d409841bb8b823e520d5cfb9094e0eea0c2c2d70cda0cbc14c861482eb13d45228441159905861bb8eab1bc5055e7c58c2a82630d0c74f411b817a37da06fc5ad0915030610b8c8a81270bcc0a385de810f0bcc73085de807301dc01c40858c6201dc444404f99962e9410b8c8c800b00145274033965a046c65140298cb213dc78182c9179500160028033009e39744624005800a117c04281110066013c030805d0d9237ec5e1845b132e125c24c84ad001e038c01a8f450f222b740148157016203dc53b8a7b0fd224a44398081037e1e9c0a3870c805300cc02789070222018422d8bc308be265c00780351252020402780df065208440d880050cc200cc3f480c10de600a46058e6508e6024c0a382f3171e31c46508ce9010e095a06fc04f006600146fd84991c26241a002c033009e1b24002804d8162282a002c45b08be2f0c0308997001e00d456e814b009e144c6fd8491022200cc2808907000a02e4026813112f20ca46e1814705e605ca042c04f141a00ce06f81611cba023c027803302c21bf472e806101be0614364831b0052302c732832b08e60bcc7308dfb08b62f0c256866111a2021464c8ce1053226ea042c085071a327c650877f0c121e2c3db882c82c300cc06f818502ea39740b0417580c206ac0ba41859cba233a0b0c8b109b623aa06fcbc302c205a40de8a950cc20444595804f00661bf422f806100ba1b246fd845b132e003c24b849901c600d40a589291e8a237c3c88d8b01be06fc17981bb19c20614496843f125d06fe06780c506e60b3a0ddc2f3123a246c21f8ce081bf2a540888b2b0dfa1b2449a80df030a0da44f340df926a249449884c10cb2037c0e04161809e06f401986fd0222117c03086c9063604e40148d4d18163994195847306de0bcc0a680351b1606c40b0418581f2044426081ba82c30444730816108be2f0c22d80c10cc2024c0df818503920a644e041c98a7e327a0c2c185071a32843bf86591f821edc7798a10837f19846938ca119d22e3c56a8c70837b05a448a811102e906ee08e8dad102505d60b080610052117c019804f1786116c00280b905061bf43308e6505e6398451c8175153a2a844ea843f053232620bac175030b0a640428fb119c105d66508c9f1f62175c5114085853218447d88ce8801f053400784ed00120302019d055009e00cc22f8463030a0ca40dd80ce80671bcc019804f0d92021448b80b102d223b2042c325027e02143798033009e01843648dc305e639840148c37065605d40a689af1356263c44880e309ee408a042c0330de62902019c033009e02120ddc5cb1d8e01320bac325027e053401a8173060632545c382310452337c1208bfe806705d401984631a7e244c0b488d0801f053427683e3001e0302019c061006606ae69f80c71d7100ce355804f00660c9437e8c37048d00ce0308029027205d402783291b8600cc18182f3029a00d40b98984830708dc5f941758d56013c0ba903f1a7d05d6364804f016205d4355806106361bf456884630a1e06142568a951dd21fb46e389151676135c2e885bf20bd05d6355804f0dfa05d40278c37048e0ca20bac01d009e1aac37e8dc3064a04e403086c906360bcc7308029186e0c0c0a6803502e6261c001897e82e7222c16c40a7897e0472027c6f9014e28e405383230df21bdc364831b14da013c5e18d27146e117c5e18651144e009c06fc8030f4a05ca027c0a70dee1be41918a6d07221b2418d8e79009e28ec51b8a27008e009c07187fb1cb6373c4f38a5d1c69029e37b80a71482029c19386f70d920c6c06f8e5d08be2f0c32890251312170426b88030f4a28b40b9c45b09ee3acc23a80e30752355a06fc0a70dee28fa053c323072201843648029014e037c72e817308b640620b9c8d313fa245407b8fbd026a0d1c18940df947a029e18d86c906460c9c5e18061072200a40c18e5d08be19440ba85c10dee1be4414839508b637ec067804901be1944465885d014e0b7417283e313c625340a68ff300e63d1206fc4f70cb205cc3d480df017a1fda0bac6690d1e211444885850d4613dc0ba89948307397419389850b82060a014c235018e00a20c1cbc306460e44364831b08b600a406780a3145213dc6d487fb0e6a234448989fb01ee0d1c7f14177a02e234a0bac845112223dc2c2872e82e713dc34784b3004e14bc3fd85851b9e1b4c4958fbd14bd054e2e0900681bf140482e84510922125424b84991fe6351c16680df0afa))) (q (ReplayFast.packedGroup 6 0x37c2e7409f85ca08b2015c02b064e01ae078815080c305ac46a402b864e00aa02ac19f13c900ae6ea802a80a312ec704403d817a04ba015c051007a3cfc7e4802b072e0e7c37d835d1f5e03bc0908e8d06c200f41958a670d9203fc0a88f231c0e0f440998e2f1e66028c2568a3112262a9428687bb0e6a057c07d89e8807b00f4028c02b1f92299c1cf86f71052054427684ef00a2036c5e180f3006a0182028c4cb1c0e128a025c84300d500f608e802b072e0e7c37d86b906c20d742828faf1f92299c3648895013e3cbc075803d021e012c7c68afd0192034c028805300aa10ec25581f5095a160c48a890f1c121efc3db890308ce22ba025cfc900560e5c7d7839f0df60d8408e809f0e7e3cbc533850506ba1ae444a804b007a054409980eb021e3e3457e80c91d8a0144029805503ea12ac2c184ad025a069446b412d94ce043c57e80d308760324051802b072e0d74195839f0d9204b446680f702be1ce43db846713c904b60b58e090f761cd40af80fb1181043e1d18deb0021012e07584c51b2a223c6c88f8d00963784064409f823a22540158397073e1bec35c836106ba14147d78fc91252043c0968fc912523704533802b02a2027c10a8d36825b2d5c11580cf025a362a08ecfc901de0564515802b073e3ebc1cb86fb06ba3f240778159144a34241b084f5023a24c454a891f0852242208ecfc901de050401583970656038c1cf86c9142200f403c83d101a6028c21d811d0266054208ec4f5023a14343dd873502be123407d878b0d0105667e480e9005604846848e8d072e0e7c37d836106ba3ebc5338159007a0f4476289fd122a06965118a391386286420789ea82b33f240778d09028200ac1cb839f0df60d841ae8faf01c61b2432c84f71d661e742c98dc50e6a1ef44008159007a01e4069843b1c12243a0accfc901de0504015839706560e7c364803d00f20f4406980a31b4610ec6b48e0902a20f7c09985bf02be1a7c07d86911485049633f86790c9d00f60a8815501fe13a427184ef007a00ec0ac83de823b34cc513410d84c228ca083c21d04cd03fe0a88f231bae13b410785b30b9a26e205ac4550765025e118823c80570c9c6ea80b7005602d47138097150d02d61938a671f923fc41768e8d01d2048c05a8dd70192034c1cd80ff12ae18ec55e8fd5041e2c2c7e340b59f920c9c7f881230455025e0158327036215fa021c69101f20d043378e85100a202c21d872d1e9d00ae1938dd5008604941738953012e049417382e9064e3c8c7e48bc308be299c0a88dc11252168c69b802b007603240698243020e0eb204bc043012e3cec5184097824a0ba44688043824a0c9c0d280430d923fd429e4043834a025c09282e705d2010c478896502d622d2021c1a5012e3f24071832714ce0494174889505ce3fc416880b50e7e3cbc0a88dd704a2138c277810d1f8e16fc582835907361bec33a848b0086174407f85ef1bfe0324067805d0fbe10ec2568277023a24dc54d8a9f01ee162c210427791d2236c46e85870c4e1c1c72040b5816a06967e4812505ce0ba45e1845f125200ac0304097812e049417388a714ea025c7e480e3064e049444a82e71fe20b4405a873f1e5e05446eb84e309de04347e3811d122205ac517411d8b0e0472086c0eb05ce35cc7ee90131a0a257c6f28523021a125c10783590349047626085bf160a0d641cd86fb0916174407f80c9019e017421d86270fce1f8439887b71c8a0472132c16b13ed094653383b8816b04941748fc9125237041938a67112a0b9c0a8809f00d6138c69b80d3099e168c01d844b05860eb204bcfc9024a0b9c1748327012e2f0c22f88df1252054401584ef0192034c7f780a30b3202f421d8534812f049417382e9012e02d445940978dbe025a05acfc901c60c9c533812505ce0ba47f882d104a21cfc6eb88cf115e161c461815109de138c7978895102e233425c84f5202a23541ae867509160f1c07f880d118e03242f784431c16017405a88c884a30ba416888cf119619641288eb2824b02dc09282f480d7115c03542518b261fb48274125864e3ecc17683271fe20b441288fc91d1a34242ff80e301d204940918dd70b4608e411580c9011a321413b89fb12a609944f4427784ee37ec4f2427784ea19b472e9021146509d63648edd04cf28cc4538a3084a30bb41938ff105a240d410e8fc91d1a34242ff80e90246375c2d1823904560324069808d190a10ec13389e7128609444f44267951627ec4a9826590da26b47ea89c084c722cc174894284c328c43658a3484bf249c531425d832e097212ac2551869097661787c51f0a3e0c6308cb704ce2eb212ac7c51f0a3e0c12a8c6a84b3298436f8a62847b08f452442559996099c5d741b78ed2026a0d9c1b304aa06dc57342578d1a3eda0d9c255161a06cc58c4255965a06dc5fe425189721e2c2c3850d1b7a1222123ca8d0aba2202122c8990fc508f6118896a847325244a98a17146d010e00880bd0a4e010a0c9c9390dc2064a11bc2370dc21bac53542378e6629ba118c9e70dca1bac528422f8a12249c53786cf14e1086e10d86e104361b3c529422d8b161fba050c35f014108ae5ab80c8843b087451e86eb1471087637286e1146d086e52a86d514a108560c58d34842728543e84203888616145a9417f82fe) (q (ReplayFast.packedGroup 6 0x912090c11f0d923b7410e8a32823f02a406889550056005c08e89c3051e047c0ac89c312aa27ac0cb8a3d0cc20b6c0ab8124823f3094519811d138603444aa80a913d6065c00e89150056005c14788ad10de044c51584af147a226c16d8bef18563dec4d240a9821e21bc0818e2d001e02a40a081268153043c06889550206286451c8589023e38b408e89c3003a2454015801710de03b469b80f11466048436480a91691048650c856b0265047e0818a191c5a03444aa802b002e04744e1828f003a24540048067023e28cc51e858b024228e410e859702671e445114121821e040c437800e81bb043c015800f0e6d034601580170aea01e40ad811d01ba07dc06885791c22040c06983d11db60e1444440dd80f200ac2ba815b1a361494290811d01de270c09081af01a6384408f843b13fa03745198a3d0f0240d42358a40824315d4015807902b6014c1e840d180f204740c040a5821e0adc4378e031456007448a811105f239745199035095e0344052816d141a00ac00b8121147204cc08e89c3147a09144aa857500f2056c0bf81819b460f420bfc29303f60be469d8195133a318c58d871718c9056e0fa8db503dd04ce16882ed147a25543368203048a0bec50c89c3086e288a090c02b002e0adc37a839b073e0d8417689c312aa065c1478254814b3974519801d122a02940b68a0c814b043c364801d122a21bc7018a2b1cba28cc06884af067e03ec23284ff0056005c51e821d0cda0e6c1cf836105a20bb44e1895503f60d240cb828f0ede1db439e87250eba3b0c1e0826b014602942e885551445034619f8a410426034208ec10f00f606244f5886f1c06007448a8397073e0d4c19583610d9227f452080d11cba28ca068ce4d101e202c404866f0d2603ec515846509fe40d425788050f5610ec09083c1023a288a03dc32313fa056403d89eb05d20d64099839c80f7043c0028a3310de056481a8a2b064627f400e89150056056c07480ed16520324067812300f610ec50c80d11f4e04ce51e86c9026503464fe833f056e12bc52086930cde20140e58b4901a2288a0adc159064627f40028a33147a04cc50a821d1e162a420acc10f10de380a099c86f0256255400e8915000a28cc782831b0056005c0998f0b0282049c764838f072a1b040fc8a408283043c4378e228267043c81a886f01d203b459480c9019e017403d843b143214342c587bf1ca61e4425b8a228257043c2ba807901d203b445440ff8466005a07ac2190492005a06dc24b0302005a039c3231eb60d5406d8f62802f03fc07a85090e4e262441b8839002e26144bc813310aa22dc732836309a625d44c388e1025619b416e84f5112201cc3f980d282670074479801712f220e441b898702660c6c19189770282380c4bf41418d2203d427a89850e4e119432c80270ff6200c76c83fd0e1504ce00b897902663c844bb4133907220dc701897f112203d44c287270d2212e40a8815501c634cc354843b0b7e3b1a096c88311bd004609c8aab0022212207fc6ab025a005c4bc80ff12fe207411188370f3504b607a850910aa03fc4bf8837022712041d18e02802f005c07a40ff81ea03fc4bc811302de22da089c01d11e603fc4bc816d01e903fe07f897b0226040c096412f89da1c2a096c12d01ea05ac45b412d8226383447941139e42044c4ba812d0cde03fc07a84af09e6119427c872712ee39341a0880f1eca0484479812b0f8225ea096c0ff01ea12bc2798727025e14343dd8dcf1c9a26644c88461025904be07f80f509e6119427c8727087604bc4d18999134e39341e28809023a343447c411d8d2619bc08e412f887603fc096812f11e604ac3e08d0d133d04be3938e4d101e1cf476180a31a0504b607a89911326343447a816b1eba22e2090c73d01f604d40af841d0e49047607d81350a2a1ad2089c97501fe03d425784f30e4e19bc0898991130e1a3c08e88f5069a05ac40288b9087601ec069411d81fe044c4c887c10255044e33785fd01fe03d425784f30e4e0d047b2844112fa25ec22283830f06128207fc987022603d4279872701fe382c3dd8dcf023a26344808e1d12e6207447d411d81ea142435580ff0bfa1bec4c3811309e61c9c70587bb1b9e383447d811d0d9a0ba457b8972822703d4279872701fe382c3df87b70cd20c544c340ff81ea12bc2798727130603fc09089870cb204bc66a8e1b025a11d408983a91bd622ea096c6690f3a164c6e28dcf0fda20040964113887619642328eb308ea044c1e68818825f19a43dd87bd0f7e373c6e387b7025b04b41688f02824303d425784f30e4e261c347812111f604e41ad881d131a25cc337834b100a109c21d8d0d1351048607f811d917a03d207fc98301fe261c08e83cb08e20b44174812104a63c844c54121907e04ba07fc983023a03fc09083cb08e204be41e800e81ff04844c380f508e21c9c07f80e303bd04b63478e4320b6009a08ec01d079611c44118825001f117478c8ae100ce372400740ff8cb219a425784f308ca13e42de872b0f5a34cc0ad83d30f3903d605e898081e300140a840cd868e033407a40eb9a9a37fa06fc0051ba9036e056817e817b00143d1409387ca0fac2554087810e024a05ac02b0341020669d90628093117478c80b5019e3a6402480808157141405585c709de) (ReplayFast.packedGroup 6 0x1060158017005e00dc557803306461ac416c83910f2e0f8415c873703ee0104041c2351c1a250c31481ce808300dc0fb802b002e00bc557803306461ac47e980c305b20e443cb83e10572057439b80050082031437d8db90192250c0fb825701050316071802b002e0e443cb83231252237c3da80c901a6112c062843b049e05fc17e8239034a2f940e68b228083043c0fb80df024e0324069840d0082388454a805302d6073c459403782ba00ac5578033064600bc0b38d3b1fc20f542b1824102b20464004803703ea173c0a68f0b0b5a16c409c8411087600ac55780170b7e01cc81a8157032e06dc40187c300a2335446541b7863636a452289fe82af40d41c880050b7e122c36384830846199c0ab850d05161eec3de80a30e6a371c0db8f3d206a06ec54a8ec30ae106ee18d84d70d0228620dbd03513d227ac4ef81bd13c505760158aaf036e34ec120811902b906de0158aaf00660c8c358802f0722005c00282d90f2e0f8415c81af13ca3fcc055815c835f0c8c00289f7146a0d1c1a0890f033b38344f2415d80562abc7e9802f002e04ac061810f005600cc09580050df60e440b3873701be16fc69d856302b2173c6f886970b5a16c42458411087606bc519412b800a21da04ccf5f1b860acc18c40838362073c34281a8805f00ac2d985cf0ac215047478307108e00cc1c88167155e005c00285bf0df614141918a69200235743b9814d0106023474880e3087604ac238847f0b8e03544418495095a3fcc35b8405019201740db8073005e02640ae8c9b197a32cc6488f35057218ac4f0415d80e600146a788a10b0a19f479a8c9681332dd404c8b7a805f00bc0ce8b4b17122e645a282b902ba240a0cec60b171a026633e819c805f08a40dd802f013235841d841bb982e182c60c41b780e606bc50c8915147a16145da41af800a0c6c26b880310021f0c3db8e0913ca28c426888cc825700ac19185b30b9e15848008e91087600cc183814d01c61dcc11f8391000a1bec423873701be237c6dc812b2002004c0d681cf034b00144aa894d12a634cc4a7403380562abc6cc832300660e720d0cacf158208a45784033805600cc0b38aaf002e07640ee85b31aba0d841388de90b9e1a6c0e781f1060e053407184930b8e1e7a019c167005634ec7f088470482009401b802b002e00cc0d08c8f178204540738c868343085c5d38ba1169a06840734033978a333465f803301cd06865c881171699039e0738550823336642424079933a0a1a016c02b002e0e440ec8119021e0e3c0158017111201e41c881d905b2037c1b1835d005a16541d786bf0c92030c33d819d800a3cfa016c02d03d10466002810c80f301e41da863903ed0436109810c81832afc564822915b1022e33a853080bf00ac1e88f6103c5011602f81b1005634ec685801706fa085c0178c8b0f1a08ec0ca8045176e34541388d110c16154c62b405f8056005c28b80c1174501162ae87c7133a36d46b58b4118ae2f2418280450232334c02f808b0e1d065e79b88d2831328cc57c81bb137904b6608899b045232d200fc323005604e411a801f025906064828265118505fe00288c313ee26cc0b58f39120905ee0ed8167800a041a0b1c23704b229920acc24120363f820abc497094a0fdc20683f88187030c78d8bfa825b35743c68a5b02c5037e096885101be055c0ac402185320ce472a802082b305b4413415781be00740b7881481bf218c72e8157102a05a406f882682af2144096c537025a05641ca8529005605e40bd81570b9e18dc0f881c3105505660bc886f025a0014431802b002e05f40ec86e110d5055e015801702fa05e44444133805604be7378016825b00ac00b817d02f239ba068cd5d1c9e04b41034073804e02f45174027804e28240688027141200740b68910804f01cc10e802680e708740158f4712222074706813900e6043c7a38911103a26fc7dd8139005621a44fc833d025e204427d802b002e053401d8796825f3d1c488881d137e3eec4fc833d00563a0409c8a3909ea233c25d8363147619bc7b2843b019e343422385d90bee05441c88c8c804f043c43480271c06289a013c02b002e28e400e8911026627e418f869108e228e451b8d271036009c0718803025e0532099c1331e422822099c37d02da282203fc19d026601fc4888a2f003a03460b788ce80ff04cc03f894f121e03442c388cd0982055c51a8e65181627944de8e4b066a065c0db415781a223343348f690fd6373c4528d0f137a39ac4fb407f80fe00740ab816f1165055e16f837d00fe0a742c381570e060df417b816705be224c0b788c1118619b4196861511a5055e25c816f11aa19a434487eb1b9e22946878ada80ff04cc47782e1053a0df403f8703194501fe087813311de161c0ab882706fa0bc4701890d0e06352c33087471a261fb42d18593151e01fa0abc133028305bc457413386fa136c05886ef145d0496087817d1df504861ea80f4823f043c71140d189b6007448740a5814a283400e891501a228e426d8a3c81a30294506801d122a41540b68a3281530c9400b40a581520ba44f580d1014a3c844fe40d1803a245417489eb05da25540158017064601ec1c789fd13860cfc147825c815303444aa886f003a047448a89c3015227ac08f8a390242044c5158a3d0966)))) (q (q (ReplayFast.packedGroup 6 0x81c11f81dd158e1bea019cf210056005c0a8813d03c205548068148804f3c84017802b002e037c0b58915120a13d418f81c9121a0ee4013803311f9009e48480df09721b54334846b013e109c22188ef12161ffc013403381be0ee4484802b002e3c84482831f09ea1b540198da90ff6200c6e787c3106a386c2e88435121500ce08780df001200ac00b85bf0b82009c6818f1900923f9c198402f948202f451a802f00122352017c16b021e3c84004802b002e037c48b85070f3604e4706881d0cc22a8c812814d13da03445c78c71042e3282007cc9f00ee3172004c00905da003a004c02f0012254a017c02f001204440158017001e0b4406f8263014a254401981130b82253456b81290d4d00be06f810f1c06016a007c10f008203b406f800f1c0a003c02080ed005e003c1cb839f0202132c009804101da00f401586fb06c2081c07a802b002e3f840f0400f821e0164033806f0026010406f80ed01de03a401e802b002e3f54064820700a6056c3ca8889001e009202cc10f0082037c6e480ef0806016402dcf5d001d0166020800501da03bc01e80090056005c012838310e210546b483bf1112148c02f8209023a253c4a2894d00e6252c25781748083043c093806711fe037c710403d8646055409f80f106463a347fe802f872e0e7c015802f1fc2347445680f500820f42019c21d04e900560158b1c801300ac01981b100b60f5400482e9002a00141ca8059002e00f429e81d90b660c1c2e78323029a01ec44e403d821e016c019802b001206c41ea82e9002a0e3c1ca805901be141401e86c30d8216b424b849d1c32171c087802b155e366400280170646402426a87970186076454a8097067e058a01ec0df036213bc0a68fe9024603a41d680c9007a24ca02dc033002a0e54004802b002e05ec004803305d200540158005071e0e5402c81b1002e357c3ec87950a560ac40c78ea901aa3b2429086c10c5214f41238d2705362cb461a81c5198901660d88058802b00240d8801500b334242d14015836200ac00a8059006606c40158605075a207c0644059836200ac090812e806706c401588ad006501060468a4a806700cc0158017046600cc00481b100561cdc72e804100b2073c7fd81a880b31cdc6d54041801239740198397073e0d8437d4033821e01041c880df036200ac4568009002e3c847018033111235743c6841510e2032403883ed077e073c138809c8083043c06f81b1005622b40048005002e0e740128041039e3c8470188891aba207c20a8871019201c41df807b0ee61e0437d4041801200941ce81b1005622b401580171e4222246ae841310e21692004c10f001239dc081806c801306c4015804100120056746818c8013010400a8009184a00ac00b80590736181457f405987260d5c0158017021a088200ac1b1005622b400a40418646002606f8c25036200ac00b800900820e3c1ca805900f20abc041810d03ba043c1ca802b071e005c04281b30246019c0388d3701c2076c092805b051902161398d0280f71484291807a8107043c35280390a42148c2f38eb700f7083400981ac80f301640048041071e00ac73c80df184a005c03c8797010a01ec490808303250216087802b002e22241ca838f03621a9429085570ac2157c24080c30256142c04285e70d1502160d8802b002e24cc1d681b90246021478586c281070cfc10d407980b2002402083950056076400b4059805606c469d83d520c501060d8802b0082145c0904041984a00ac00b8059073601e40868361008101ee117825e80f300ac110801680b300ac00b8233005618ec0998433200101060208fe51cdd010601580fe802b0e7c01783968013043c0d8804100b2002406580df1c06003a004c10f0362037c5658f8b0012004c00a8fd48083043c02084cd098e01b606f800e808300ac0d888ad039e2b1406f8c251eba01040c3806d0c7a04340da406d821e1a840158017019e034c05780711faa083423780fd1112155c2bb4041805606c445680df0d42082401885570b421f7477080dc806300ac4448016805f0e4401580171cde08cc2d9863b0866292a012c323005600bc6f485b30b5e0ebc0198391155e005c35880250482052c16c879707c20ae402082fd018200c42a24041800a276c24586fa804b00ac55780330d6200bc6f485b30b5e365c1d785570722005c06f8005029a04e4012804113ee24140b588c3023e049a020c02b002e0b643cb83e10572053409e813b0272037c17e8041050e0a2c029807903a601b203cc10f029a049c3d083e280db22bc460834709162352020c10f01be228c1638d7f03ca01b408a88af068622fa012c3af1a763f840ac87c7133a01e401282c7008201ec4518c8319022efc08a80e680f700140c04041800a2be43fa803783f622aa017c02b155e36640398041005e00ac00b803705b200cc1c88797155e0c8c35883e1057205740b3800508fe01ec4f589db13be13d40df407b9fe602ac37d4041805e00ac00b803705b200cc1c88797155e0c8c35883e10572057439b80051fa6030c020807b0106383444b86fb152a3f3c6dc816b0686230a041c9eb1f8227a203dc391010601ec4a18f89039d01ee0398323072200ac00b8005058e3df4127807b0df62a546dc8d2d02fe05ac34b8175119101ee48a807b1bdd) (q (ReplayFast.packedGroup 6 0x14487890d00f601cc0478917122a004c09f814d01c6018c48584411a66244a031cd2d00c5023e047891480f72434483890300f604fc48a845d029a0ed407188ef05a61a9c489408f8122240a03dc013005f0014487831b0056241c0548915120a13d4374816f115e023c06f802f02262432017c02b120e001448789150dd2037c66a843b00f63b1c7368413029a242c20180e9088200bc78c807280f700ac4838005121e245437484f500f634240398e0b12110246002890f0dd213d418d83371b96202440786550b26371c3e18ee11b5224342df84af19aa10ec76384170fb60532047c7bd1b8e2f2c03bc6551dc22a5201cc077001200144878039122501de002890f001201dc48b8027122501de002890f001222bc25d802b011e3ea4191807300ee2412047c00917da00144878009115e12ec0158323120a061c039807782ea34b44854039864624140138917115e1b8401584b911fa07ec01c8bed1206228c16e8e9d052601cc37a8c7301da08fc32e40398646241401588fd03f614241ae803905a23f7c039802502ea0e0c485403986ba00ac03b8a75051e023c1ca803918d5023e1ae802b01e2317203bc02b016e3f7c03980250b82402a013c02700ee01e60cb816f011d009e355802680ef23140b5890680cf0c8c0028067141a282c50386e11b863fda033c0a90522270c4e08dc31f41006e056801a80b302ec03b40538b7201e2006c00d02f2015c0158f2101d900360068059016605e402b802b00b604e40298e0d1baa05340728025013e1c4420b85210fca031c65c405b8056027402d80c10829016e01584ed01ba053202cc1790036351402c803b0a3d015e015805700cd00fe52b8cc7044a2dfa00dc14314f9003622e80cf00b600346b980d8801b016c00d800d007e117404e8416807f158c041807a8037016c05680b308ba05e400d803f01b20206060841680b7024422e805b0c8207ac78c405b88ba0244040805b044e178c01581030dfd016e048845d0102025c02d86470f8e3c6202dc17908ba016c05c80bb0bf602b402c86bb1a41016e05680b30b6e16d402d409180f611740488b3c80b7141c5808179003600fc208402d8272353406f850708ba05340168053009202b4201809511060c2482c402d8272053406f805b08ba19ac28388df1a06034c05c8035008603cc02c846f005a105c76583ed0802190432386bb0bf614842bd8093077d00b609c814d01be016c22e80d3006a010c7a28d030172237c002807b167a040407e802d00260c640848879015d042600286fe81fb01ec09c814d08ba034c01a8b3d01be016c46f8d03017204040218119072218dc0098dc305de24cc08481cf01a203f44a341198272053406f805b08ba034c03d8d030172237c00280af0232004c44988788233037c09c814d08ba034c01a805b11be01640028df3021903f60b78729116503460028b25140d02be22e80fd015e0764062808080c70844031406b84220342007c211001d005e0358016822b08440f0408184220202015c02b002d043e10881d68073084401c4109842205ca081c1e7002d04061088dd081ff084415840578422015a07ec6ad002d03c610882b481df084450140ed84220652075c21109a9039e108878c81c308442a240dd84221e5206cc967002d0356108885a819b084452540cb8422296a062c2112019030e1088f10818308441ea40af84221362055c21110ad028610887b8813f084468d409d8422357a04cc2111ab9025e0c58016810b081400b40838422064203dc5cb002d01e6108820a809f093400b401384220ca2005c3b90cea14147908013001604f40578403009e220c064869503da362a03bc5330131018e1c1844b07fe018c2d7834e80c70e0c22585030942018a038c99b030604b2029c0df00a5009e013800280df043c470406d821e03aa033c10f0141017e0878afc80b7043c8044059821e3a22029c10f0f35013e0878e208093043c7c64047821e1a1a021c10f102100f60878108805f043c70f4023821e34da00dc10f0045000e01780bd001200ac00b803d056e010c365868f119a00cc16e831b0006011c00d890f1b9a2fb4512865502e610ac16c4047821e037c05e879b1449010e05e8a32807b02f45198f21005e02f401580170d9600cc18d8043003600f448789e513ee06bc07b8fbd026a03344078af90e7a0d640af8b650146340c37d4043817a0672013c10f005e002401580270a0e3c8409c8e0d103a37540a6831b01c6034406f879b008627ac02389e28087002455186d50056005c0218177068a27f44e181fb03ae0e4463940438636002402388cb0636011c27a84b90daa0b7402189f4804f00bc36a8027007b00bc004802b002e3c84019801b007a07641c88797115e0d1c461404192e2296410f81d4807b043c01980df005e02f4004802b002e34ec6f5803d082e1054831845709ca138427684030df605343ca8d1b007614842928d3d009e174c75a80231f1a0f2406c80e5099e12ac1ce83590ced00f60158d3b01be09041ea8331004a2abc08c80e480373c840158d5d003634ec20a841108ba211a00dc02b1e42357405e80170036400476586fb03b5006e0878f21006600f406f80bd001200ac00b80130016006c0578e2101e6340c23486fb03b6068426a8aaf0b7500f605e802b002e) (ReplayFast.packedGroup 6 0x26f419780d1071a1dfc0398a330efa371c0a680e301ae06ac50e85d70b261dec3ad8d4d10ca218406f80a3015a0a5c136826f0092253c0ff81fd0336066451287c1096a13dc83086570cb611dc0038a12801f00140068003140e002c2d589bd001202a40398a350e0202242ea80bb0bee332a005c005001a000c5038009015227dc03980df063602e4605837100ea041451a89e5026e253c02f8085003500260398005001a000c503801d063628cc0098dc31cd603444de8021002228d2001c00d000a007c487802b14660c8c4fb8691000601cc2e0800f072a00941c88009119a009c06f802900e2054c01881af067e0d0c08b89e5137a28c433a88211fb602ac512800b016900a60018323001e0e54015802500e60e440048005001a1c4420a84ed013205340d1818901de03743fc8054803f000c191800f072a00ac01280730722003406f80050272007c7af8235029a00c40c4803b017d000e007800d000a1bd4001400f8052009c015800d000a0c8c4fb800f00e600bc4878037035e0d0c19f8505137a27947d38fed011602dc06e8a3109ce13bc4a781db0b0e038480e4037805600140068a33001e01cc2e083230052009c6838025016e00dc65d402f801a001419189f70052009c01580df00ae383400f89bd1e4a2792007c00d004e00bc16880391d3a06bc002802d001e243a01cc00d000a00bc05b894f064600a4013802b051e26f440e890f006e003c0d7403796ca217c02c402f873a00a60068005005628cc01b80290b8200bc0394037871e0094017c00d000a00b4487802f137a0d84001c003146100be0068005064627dc09a8009119a03dc195802b146604c43bb873d090e340a014c027071e339c664802b064619740228ba2804f00340028027005e10b40b38111004e00bc364802b001a00140868363064604e470689f702c227945f689bd15f2067c19e810e804f1b24002810d02ce003e0068005064627dc015800f06ba3ea406a839d137a2be405b834318c20a3c4a7400f801a001400488cd01ee27dc09a8a31005628cc4f28bed067e067c0c389bd15f204c43ba87770ed61cf404d815f04b609a40074011807e214a006c00d064600340088027005e370c18d8a0d13ba02a427a802906560dbc50784dd00ce3a12014c00d004e00bc008801d1cd602a46e1814501be34940b2806f008612a40568a0500523a8c429803f0c5e014c31a808701a60fd407f4029801a0044013802f015228346e18a0f09ba01ea013c00d00220c8c5068a0b0dc202c2006c029001a009c01b803d007100de01589fd13f6037c706801d06c62fb44ed88c305ba00b40378073004a3f0c33085c119c9009e014802b004e28f4006800911a212ec0b5802f027200b4341807302ea2882013c0270dc200a4004800d005600dc0208bed008e1bd40c380ed03b9011e014800900822fb401580370132009c37084b900e6009452281750706104c40188c908761f0c0284041806e00a4004800d005638341ae8675007202ac0b58041072a02dc7f680cb0192033c22b81c6806f009c3708029001212e4006802b006e38341ae803902d601041ca8b65068622fc08d8f0701222322020c0270052002425c800d00563f7c039802502ea0e0c4644037804e1a4437084f50052002425c800d005613e406f831b17da010401686f5030e00e44518037026a05ac6398ae905fe230416d87750eee19b407d88b30f561f0c3d880471c12106c4644041805200245f68027097200ac039802502ea0e0c46489e105ba068a013c0290012003401588d302d600bc7068363005a2fb40bb801f004a068a006c029001200a400680391e7a009c030400d805200ac10980050a0e383409c801d17da00b440e86fb004a00340a6806b008100a600889ef00c600bc008801d118a282c18d8a0d0052283c33481c9140a1a4427a801101be00b403780730656363c03b40298022282c50686e109ea007406f831b1cca2774100866d005228140168073040601de1dc8a0080c7004450580630dc22832031c0110099016660a8229173d00f60b580091185004601e801d002205bc4684011807a0164008801d02de230c46a8e651816230445f802d00e6061446940598022018c017801d015201f46e18bed02de39ac6e1801d118222fc46a833505220dbc64a40118dde00440548063005e00746e1805909ea01da031c6ef00c900460b78011003a00f2008c66900fa1bbc1be88c301620ccc749802f101e1f0c03180b9019e10ec66a88cb005a0042031c31b117e07cc031407d86fa037c171803d027200740a3810b1a9a39946a28fb90f262354051808f119601240a6403d82da00ba008c07301be004400e800506e200f40a3832b06d60ddc0b788c311aa234434980b9097201fc3cc80c900fa231a048c17500e5023e00e816f11920744031403f86de00fa03dc323141a2774279831b1cd626d40338a1e80ef05bc00e831b11820cdc033c8091b8e36a42e08063805a01ca02cc16f11a500fe79c8f6301860162017c039000a018c01780130636243c48a8907122601ec03b808f122e36bc828903100ce1c0c31780df1a06044c0618661007d023e27a86691b6e0e04733407b8072241c0028141121d018e002890f00c622bc01c816f120d00e601c891480c7001448789190012037c0898907005e))) (q (ReplayFast.packedGroup 4 0xd44050401b800603d4003c003005605540a8813f09d2138c27780eb000d00660bc817d01b5005e59f8082801b05540a880350045001600b8013000a00640068a0680331b7400bc013000a000c50580b11baa241a009c003006500160028011827e000c0a84005801e004482a8005002e244a002c00f000a004406f837d20aa21e400c8113002638cc687890d1012371c0e080a48033245c0328a3e8023003c05e8011001e01e200bc16d1461004e0078905017a05b44fb4005800a40ec5188017002623341718a330022000c06f8e6500da3d5c4f2814f1449005e002903b0031004e81d8005003a243c0328a30802323340b4890e800b0014007c0031ba9001600180df02da05bc45780170226117402587790009003650686e11415002e066802a801308cc027400781ea031473740059e4e2b8408a809d0101000e0068005146200340028007121e000c50387511465001e0038005001a000c503802d157201ca003c02d000a00340018a071a9a00744668139063601cc00480a913ee002c4de85ab065e003c0b889e501a203e41c6877f0e5a06ac0a68a1d01c6175c003823500220bbc0d38ab118861aec6204011801a00143e080c9142601740534007801a00140018a07001202a44fb801d119a04e4007817113ca03e400585ab0636) (q (ReplayFast.packedGroup 2 0x2004c3bd0001000e0098003001e241a001c013017a0014083804c8003000c00040078e06002c0018007002a0022005c00b0006001c03480190019002e00180070012016c05b801b000600ac1cb801d017a0324069808d01ce002c29180170c7a3ff200bc02b03ea005a00ec01b00060e5c064802b01ce) (ReplayFast.packedGroup 1 0xa02f400380bd000600040b6800f00220022000c0bd000600444fb8a33063a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23009 : (runProg 6 (evenMask 217) (s23009,get4 s23009 0) p23009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h70 h72 h78 h88 h90 h102 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1063,(R (R Z5608 u26 26) u90 90),Z1063,Z1063⟩,⟨(R u109 (R u102 Z1924 102) 109),Z7448,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2842⟩,⟨⟨Z191,Z4536,Z191,Z191⟩,⟨Z1193,(R Z5780 u124 124),Z1193,Z1193⟩,⟨(R Z2203 u110 110),Z7605,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3073⟩,⟨⟨(R u107 Z547 107),Z5224,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1493,Z6760,Z1493,Z1493⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7796,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3314 u126 126)⟩,⟨⟨Z883,(R (R Z5438 u26 26) u90 90),Z883,Z883⟩,⟨(R u16 Z1631 16),(R (R Z6981 u70 70) u88 88),(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u113 Z2617 113),Z3618⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4116 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R (R (R Z5635 u26 26) u90 90) u124 124),Z1103,Z1103⟩,⟨Z2008,Z7488,Z2008,Z2008⟩,Z2858⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u38 38),(R Z4704 u126 126),(R (R (R Z273 u8 8) u14 14) u38 38),(R (R (R Z273 u8 8) u14 14) u38 38)⟩,⟨Z1223,(R (R Z5850 u124 124) u126 126),Z1223,Z1223⟩,⟨(R u107 Z2236 107),(R Z7650 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3180⟩,⟨⟨Z594,Z5253,Z594,Z594⟩,⟨Z1547,Z6810,Z1547,Z1547⟩,(R u113 Z2506 113),Z3380⟩,⟨⟨Z967,Z5475,Z967,Z967⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7021 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2678 u124 124),Z3710⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4366,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1139,(R (R (R Z5652 u26 26) u90 90) u126 126),Z1139,Z1139⟩,⟨Z2057,Z7528,Z2057,Z2057⟩,(R Z2889 u88 88)⟩,⟨⟨Z343,(R (R Z4979 u26 26) u90 90),Z343,Z343⟩,⟨Z1391,(R Z6100 u70 70),Z1391,Z1391⟩,⟨(R u43 Z2252 43),(R Z7673 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3260⟩,⟨⟨(R u109 Z657 109),(R Z5324 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1585,Z6880,Z1585,Z1585⟩,Z2522,Z3489⟩,⟨⟨Z997,(R (R (R Z5518 u26 26) u90 90) u124 124),Z997,Z997⟩,⟨Z1784,Z7226,Z1784,Z1784⟩,Z2749,Z3761⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4449 u26 26) u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1158,Z5743,Z1158,Z1158⟩,⟨(R u72 Z2094 72),(R Z7570 u88 88),(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨Z455,(R Z5044 u124 124),Z455,Z455⟩,⟨Z1431,Z6422,Z1431,Z1431⟩,⟨(R u109 Z2319 109),Z7757,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3276⟩,⟨⟨(R Z772 u80 80),Z5408,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1607,(R Z6950 u70 70),Z1607,Z1607⟩,(R u113 Z2554 113),Z3546⟩,⟨⟨Z1023,(R (R Z5591 u26 26) u90 90),Z1023,Z1023⟩,⟨Z1859,Z7414,Z1859,Z1859⟩,Z2815,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1090,(R (R Z5613 u26 26) u90 90),Z1090,Z1090⟩,⟨(R u102 Z1972 102),Z7456,(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2846⟩,⟨⟨(R u1 Z206 1),Z4572,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1197 u88 88),(R Z5784 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u43 Z2213 43),Z7628,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3077⟩,⟨⟨(R u107 Z556 107),(R (R Z5238 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1501,Z6788,Z1501,Z1501⟩,⟨Z2435,Z7817,Z2435,Z2435⟩,Z3328⟩,⟨⟨(R Z908 u26 26),(R (R Z5442 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u16 Z1644 16),(R Z6996 u70 70),(R u16 Z1644 16),(R u16 Z1644 16)⟩,Z2647,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4204 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,(R (R (R Z5640 u26 26) u90 90) u124 124),Z1107,Z1107⟩,⟨Z2018,Z7500,Z2018,Z2018⟩,Z2865⟩,⟨⟨(R Z323 u8 8),(R (R Z4724 u124 124) u126 126),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1227 u8 8),(R Z5864 u126 126),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2240 107),(R Z7655 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3184⟩,⟨⟨(R Z613 u80 80),Z5267,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z6821 u88 88),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,(R u113 Z2510 113),Z3432⟩,⟨⟨Z984,(R Z5491 u124 124),Z984,Z984⟩,⟨Z1731,Z7086,Z1731,Z1731⟩,(R u49 Z2688 49),Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4422 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5699 u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u102 Z2078 102),Z7536,(R u102 Z2078 102),(R u102 Z2078 102)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(R (R Z4984 u26 26) u90 90),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨Z1408,Z6300,Z1408,Z1408⟩,⟨(R u107 Z2273 107),(R Z7684 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3264⟩,⟨⟨(R u109 Z664 109),(R (R Z5343 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1589,(R Z6909 u70 70),Z1589,Z1589⟩,(R u49 Z2526 49),Z3498⟩,⟨⟨Z1001,Z5577,Z1001,Z1001⟩,⟨Z1833,Z7289,Z1833,Z1833⟩,Z2773,Z3793⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4454 u26 26) u90 90),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1167,(R Z5747 u124 124),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7576 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u78 Z486 78),(R Z5052 u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1445,Z6445,Z1445,Z1445⟩,⟨(R u109 Z2324 109),Z7766,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3280⟩,⟨⟨(R u16 Z783 16),(R Z5412 u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1611,(R Z6962 u70 70),Z1611,Z1611⟩,(R u113 Z2558 113),Z3572⟩,⟨⟨Z1030,(R (R (R Z5595 u26 26) u90 90) u124 124),Z1030,Z1030⟩,⟨Z1876,Z7421,Z1876,Z1876⟩,Z2823,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R (R Z5619 u26 26) u90 90),Z1095,Z1095⟩,⟨(R (R u102 (R Z1991 u70 70) 102) u110 110),Z7464,(R (R u102 (R Z1991 u70 70) 102) u110 110),(R (R u102 (R Z1991 u70 70) 102) u110 110)⟩,Z2850⟩,⟨⟨(R u65 Z237 65),Z4588,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1203,Z5802,Z1203,Z1203⟩,⟨(R u107 Z2226 107),(R Z7638 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z565,(R (R Z5243 u26 26) u90 90),Z565,Z565⟩,⟨Z1513,Z6796,Z1513,Z1513⟩,⟨(R (R Z2484 u80 80) u110 110),Z7845,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3352⟩,⟨⟨Z932,Z5455,Z932,Z932⟩,⟨Z1655,(R Z7000 u70 70),Z1655,Z1655⟩,Z2653,Z3652⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4304 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R (R (R Z5644 u26 26) u90 90) u124 124),Z1111,Z1111⟩,⟨Z2043,(R Z7506 u88 88),Z2043,Z2043⟩,Z2869⟩,⟨⟨(R u72 Z330 72),(R Z4935 u126 126),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1302 u90 90),(R Z5868 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2244 43),(R Z7659 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3235⟩,⟨⟨(R Z617 u80 80),Z5299,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1575,Z6843,Z1575,Z1575⟩,(R u113 Z2514 113),Z3437⟩,⟨⟨Z989,(R (R Z5509 u26 26) u90 90),Z989,Z989⟩,⟨(R Z1756 u38 38),Z7142,(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u113 Z2713 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4430 u26 26) u90 90),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1149,(R (R Z5705 u124 124) u126 126),Z1149,Z1149⟩,⟨(R u72 Z2084 72),Z7552,(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R Z4988 u26 26) u90 90) u124 124),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1413,Z6350,Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z7726,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3268⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R Z5348 u26 26) u90 90),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1599,(R (R Z6934 u70 70) u88 88),Z1599,Z1599⟩,(R u49 Z2530 49),Z3506⟩,⟨⟨Z1005,(R Z5581 u124 124),Z1005,Z1005⟩,⟨Z1841,Z7402,Z1841,Z1841⟩,Z2787,Z3800⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1185,(R Z5751 u124 124),Z1185,Z1185⟩,⟨Z2155,Z7595,Z2155,Z2155⟩,(R u107 Z3037 107)⟩,⟨⟨(R u78 Z503 78),(R Z5206 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z6492 u88 88),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R (R u109 Z2328 109) u110 110),Z7784,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3284⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5418 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1615,(R Z6970 u70 70),Z1615,Z1615⟩,(R u49 Z2588 49),Z3589⟩,⟨⟨(R Z1037 u88 88),(R (R Z5599 u26 26) u90 90),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1882,(R Z7425 u88 88),Z1882,Z1882⟩,Z2834,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1099,(R (R (R Z5623 u26 26) u90 90) u126 126),Z1099,Z1099⟩,⟨Z1996,Z7471,Z1996,Z1996⟩,Z2854⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z4676,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1210,(R Z5811 u124 124),Z1210,Z1210⟩,⟨(R u107 Z2230 107),(R Z7646 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z579,Z5247,Z579,Z579⟩,⟨Z1518,Z6805,Z1518,Z1518⟩,(R u49 Z2491 49),Z3372⟩,⟨⟨Z953,Z5460,Z953,Z953⟩,⟨(R Z1673 u88 88),(R Z7011 u70 70),(R Z1673 u88 88),(R Z1673 u88 88)⟩,Z2673,Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4320 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1115,(R (R (R Z5648 u26 26) u90 90) u126 126),Z1115,Z1115⟩,⟨Z2048,Z7521,Z2048,Z2048⟩,Z2878⟩,⟨⟨(R u72 Z334 72),Z4955,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1361,(R (R Z5872 u124 124) u126 126),Z1361,Z1361⟩,⟨(R u43 Z2248 43),(R Z7665 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3244⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5310 u124 124) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1581,Z6855,Z1581,Z1581⟩,(R u113 Z2518 113),Z3463⟩,⟨⟨Z993,(R (R Z5514 u26 26) u90 90),Z993,Z993⟩,⟨Z1772,Z7189,Z1772,Z1772⟩,(R u113 Z2720 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4442 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1153,Z5710,Z1153,Z1153⟩,⟨(R u102 Z2089 102),Z7566,(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2958⟩,⟨⟨(R u65 Z434 65),Z5023,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1421,(R Z6404 u88 88),Z1421,Z1421⟩,⟨(R u45 Z2306 45),Z7737,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3272⟩,⟨⟨(R u16 Z727 16),Z5377,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1603,(R Z6938 u70 70),Z1603,Z1603⟩,(R u113 Z2550 113),Z3525⟩,⟨⟨Z1009,(R Z5586 u126 126),Z1009,Z1009⟩,⟨Z1850,Z7410,Z1850,Z1850⟩,Z2807,Z3817⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4496,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1189,Z5775,Z1189,Z1189⟩,⟨Z2178,Z7601,Z2178,Z2178⟩,Z3063⟩,⟨⟨(R u43 Z522 43),Z5218,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1466,Z6669,Z1466,Z1466⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7790,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3310⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5433 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1619,(R (R Z6974 u70 70) u88 88),Z1619,Z1619⟩,(R u113 Z2605 113),Z3613⟩,⟨⟨Z1042,(R (R Z5604 u26 26) u90 90),Z1042,Z1042⟩,⟨Z1888,(R Z7430 u88 88),Z1888,Z1888⟩,Z2838,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1065,(R (R Z5610 u26 26) u90 90),Z1065,Z1065⟩,⟨(R u109 (R u102 Z1925 102) 109),Z7449,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2843⟩,⟨⟨Z194,Z4540,Z194,Z194⟩,⟨Z1194,(R Z5781 u126 126),Z1194,Z1194⟩,⟨(R Z2204 u110 110),Z7610,(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3074⟩,⟨⟨(R u107 Z548 107),(R (R Z5235 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1494,Z6779,Z1494,Z1494⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7810,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z904 u26 26),(R (R Z5439 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u16 Z1637 16),(R Z6987 u70 70),(R u16 Z1637 16),(R u16 Z1637 16)⟩,Z2628,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4194,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,(R (R (R Z5636 u26 26) u90 90) u126 126),Z1104,Z1104⟩,⟨Z2009,Z7492,Z2009,Z2009⟩,Z2859⟩,⟨⟨Z300,Z4708,Z300,Z300⟩,⟨(R Z1224 u8 8),(R Z5854 u124 124),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u107 Z2237 107),(R Z7651 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3181⟩,⟨⟨Z605,Z5263,Z605,Z605⟩,⟨(R u78 Z1548 78),Z6813,(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u113 Z2507 113),Z3382⟩,⟨⟨Z971,Z5477,Z971,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7033 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2679 u124 124),Z3712⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4370 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5658,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2066,Z7530,Z2066,Z2066⟩,(R Z2890 u88 88)⟩,⟨⟨Z346,(R (R Z4980 u26 26) u90 90),Z346,Z346⟩,⟨Z1394,Z6182,Z1394,Z1394⟩,⟨(R u107 Z2269 107),(R Z7680 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3261⟩,⟨⟨(R u109 Z659 109),(R (R Z5340 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1586,Z6883,Z1586,Z1586⟩,(R u49 Z2523 49),Z3491⟩,⟨⟨Z998,(R (R (R Z5519 u26 26) u90 90) u126 126),Z998,Z998⟩,⟨(R u43 Z1789 43),(R Z7230 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2757 u38 38),Z3762⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4450 u26 26) u90 90),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1160,(R Z5744 u124 124),Z1160,Z1160⟩,⟨(R u72 Z2095 72),(R Z7571 u88 88),(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z459,Z5047,Z459,Z459⟩,⟨Z1432,Z6430,Z1432,Z1432⟩,⟨(R u109 Z2321 109),Z7762,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3277⟩,⟨⟨(R Z773 u80 80),(R Z5409 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1608,(R (R Z6959 u70 70) u88 88),Z1608,Z1608⟩,(R u113 Z2555 113),Z3547⟩,⟨⟨Z1024,(R (R Z5592 u26 26) u90 90),Z1024,Z1024⟩,⟨Z1862,Z7415,Z1862,Z1862⟩,Z2818,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1091,(R (R (R Z5614 u26 26) u90 90) u124 124),Z1091,Z1091⟩,⟨(R u102 Z1975 102),Z7457,(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2847⟩,⟨⟨(R u65 Z231 65),Z4576,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1198 u88 88),Z5785,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u43 Z2222 43),Z7629,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3078⟩,⟨⟨(R u107 Z557 107),(R (R Z5240 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1503,Z6790,Z1503,Z1503⟩,⟨(R u16 Z2455 16),Z7829,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3337⟩,⟨⟨Z921,Z5443,Z921,Z921⟩,⟨(R u16 Z1645 16),(R Z6997 u70 70),(R u16 Z1645 16),(R u16 Z1645 16)⟩,Z2648,Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4262 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,(R (R (R Z5641 u26 26) u90 90) u126 126),Z1108,Z1108⟩,⟨Z2020,(R Z7502 u88 88),Z2020,Z2020⟩,Z2866⟩,⟨⟨(R Z324 u8 8),(R Z4728 u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1266,Z5865,Z1266,Z1266⟩,⟨(R u107 Z2241 107),(R Z7656 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3211⟩,⟨⟨(R Z614 u80 80),Z5278,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1572,(R Z6824 u88 88),Z1572,Z1572⟩,(R u113 Z2511 113),Z3433⟩,⟨⟨Z985,Z5498,Z985,Z985⟩,⟨Z1746,(R Z7109 u88 88),Z1746,Z1746⟩,(R u49 Z2694 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4424 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1146 u70 70),(R Z5700 u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u102 (R u72 Z2079 72) 102),Z7538,(R u102 (R u72 Z2079 72) 102),(R u102 (R u72 Z2079 72) 102)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u80 80),(R (R Z4985 u26 26) u90 90),(R (R u72 (R Z401 u70 70) 72) u80 80),(R (R u72 (R Z401 u70 70) 72) u80 80)⟩,⟨Z1409,(R Z6304 u88 88),Z1409,Z1409⟩,⟨(R u107 Z2275 107),(R Z7686 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3265⟩,⟨⟨(R u78 Z703 78),(R (R Z5345 u26 26) u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1590,(R Z6912 u70 70),Z1590,Z1590⟩,(R u49 Z2527 49),Z3500⟩,⟨⟨Z1002,(R Z5578 u124 124),Z1002,Z1002⟩,⟨Z1837,Z7292,Z1837,Z1837⟩,(R u102 Z2776 102),Z3794⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R (R Z4458 u26 26) u90 90) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1170,(R Z5748 u126 126),Z1170,Z1170⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7577 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u78 Z492 78),(R (R Z5054 u124 124) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1447,Z6446,Z1447,Z1447⟩,⟨(R u109 Z2325 109),Z7775,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3281⟩,⟨⟨(R u16 Z784 16),(R Z5413 u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1612,(R Z6963 u70 70),Z1612,Z1612⟩,Z2574,Z3575⟩,⟨⟨Z1031,(R (R (R Z5596 u26 26) u90 90) u126 126),Z1031,Z1031⟩,⟨Z1878,Z7422,Z1878,Z1878⟩,Z2828,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R (R Z5620 u26 26) u90 90),Z1096,Z1096⟩,⟨(R (R u102 (R Z1993 u70 70) 102) u110 110),Z7466,(R (R u102 (R Z1993 u70 70) 102) u110 110),(R (R u102 (R Z1993 u70 70) 102) u110 110)⟩,Z2851⟩,⟨⟨(R u65 Z239 65),Z4604,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1205,Z5807,Z1205,Z1205⟩,⟨(R u107 Z2227 107),(R Z7643 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u16 Z566 16),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1514,Z6797,Z1514,Z1514⟩,⟨(R (R Z2485 u80 80) u110 110),Z7848,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3353⟩,⟨⟨(R Z933 u90 90),Z5457,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1658,(R Z7005 u70 70),Z1658,Z1658⟩,Z2654,Z3654⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4308 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R (R (R Z5645 u26 26) u90 90) u126 126),Z1112,Z1112⟩,⟨Z2044,(R Z7507 u88 88),Z2044,Z2044⟩,Z2872⟩,⟨⟨(R u72 Z331 72),(R (R Z4939 u26 26) u90 90),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1304 u90 90),(R (R Z5869 u124 124) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2245 43),(R Z7662 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3236⟩,⟨⟨Z618,Z5306,Z618,Z618⟩,⟨Z1576,Z6847,Z1576,Z1576⟩,(R u113 Z2515 113),Z3439⟩,⟨⟨Z990,(R (R Z5510 u26 26) u90 90),Z990,Z990⟩,⟨(R u102 Z1768 102),Z7144,(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u113 Z2714 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4432 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1150,(R Z5706 u124 124),Z1150,Z1150⟩,⟨(R u72 Z2085 72),Z7558,(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2942⟩,⟨⟨(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),(R (R (R Z4989 u26 26) u90 90) u126 126),(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u70 70) 72) u80 80) u88 88)⟩,⟨Z1418,(R Z6356 u88 88),Z1418,Z1418⟩,⟨(R u45 Z2298 45),Z7729,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3269⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R (R Z5349 u26 26) u90 90) u124 124),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1600,(R Z6935 u70 70),Z1600,Z1600⟩,(R u49 Z2531 49),Z3517⟩,⟨⟨Z1006,(R Z5582 u126 126),Z1006,Z1006⟩,⟨Z1843,Z7405,Z1843,Z1843⟩,Z2795,Z3810⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4466 u26 26) u90 90),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1186,(R Z5752 u126 126),Z1186,Z1186⟩,⟨Z2175,Z7596,Z2175,Z2175⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z509 u90 90),(R (R Z5209 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1462 u90 90) u124 124),Z6598,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u45 Z2330 45),Z7786,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3298⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5428 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1616,(R (R Z6971 u70 70) u88 88),Z1616,Z1616⟩,(R u113 Z2602 113),Z3591⟩,⟨⟨(R Z1038 u88 88),(R (R Z5601 u26 26) u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1885,(R Z7426 u88 88),Z1885,Z1885⟩,Z2835,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1100,(R (R Z5632 u26 26) u90 90),Z1100,Z1100⟩,⟨Z1997,Z7474,Z1997,Z1997⟩,Z2855⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4680,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1214,(R Z5812 u126 126),Z1214,Z1214⟩,⟨(R u107 Z2232 107),(R Z7647 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u16 Z582 16),Z5249,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1519,(R Z6806 u88 88),Z1519,Z1519⟩,(R u49 Z2495 49),Z3373⟩,⟨⟨Z954,(R Z5461 u124 124),Z954,Z954⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z7012 u70 70),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,(R Z2675 u124 124),Z3686⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4326,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1126,(R (R Z5649 u26 26) u90 90),Z1126,Z1126⟩,⟨Z2049,Z7522,Z2049,Z2049⟩,Z2880⟩,⟨⟨(R u72 Z335 72),Z4959,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1362,Z5978,Z1362,Z1362⟩,⟨(R u43 Z2249 43),(R Z7666 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3246⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5311 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1582,Z6861,Z1582,Z1582⟩,(R u113 Z2519 113),Z3464⟩,⟨⟨Z994,(R (R Z5515 u26 26) u90 90),Z994,Z994⟩,⟨(R u102 Z1774 102),(R Z7215 u88 88),(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R u113 Z2725 113),Z3758⟩⟩,⟨⟨⟨Z139,(R (R Z4444 u26 26) u90 90),Z139,Z139⟩,⟨Z1154,Z5711,Z1154,Z1154⟩,⟨(R u102 (R u72 Z2090 72) 102),(R Z7567 u88 88),(R u102 (R u72 Z2090 72) 102),(R u102 (R u72 Z2090 72) 102)⟩,Z2963⟩,⟨⟨(R u65 Z437 65),(R Z5027 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1422,Z6406,Z1422,Z1422⟩,⟨(R u45 Z2309 45),Z7738,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3273⟩,⟨⟨(R u16 Z730 16),(R Z5379 u124 124),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1604,(R Z6942 u70 70),Z1604,Z1604⟩,(R u113 Z2551 113),Z3536⟩,⟨⟨Z1017,(R (R Z5587 u26 26) u90 90),Z1017,Z1017⟩,⟨Z1853,(R Z7411 u88 88),Z1853,Z1853⟩,Z2809,Z3818⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4516,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1190,(R Z5776 u124 124),Z1190,Z1190⟩,⟨Z2179,Z7602,Z2179,Z2179⟩,Z3065⟩,⟨⟨(R u43 Z531 43),(R Z5219 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1471,(R Z6722 u70 70),Z1471,Z1471⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7791,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5434 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1620,(R (R Z6977 u70 70) u88 88),Z1620,Z1620⟩,(R u113 Z2612 113),Z3614⟩,⟨⟨Z1044,(R (R (R Z5605 u26 26) u90 90) u124 124),Z1044,Z1044⟩,⟨Z1889,(R Z7432 u88 88),Z1889,Z1889⟩,Z2839,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1071,(R (R Z5611 u26 26) u90 90),Z1071,Z1071⟩,⟨(R u109 Z1931 109),Z7452,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2844⟩,⟨⟨(R u1 Z195 1),(R Z4548 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),Z5782,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2206 u110 110),Z7611,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3075⟩,⟨⟨(R u107 Z551 107),(R (R Z5236 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1497,(R Z6781 u88 88),Z1497,Z1497⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7811,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3322⟩,⟨⟨Z906,(R (R (R Z5440 u26 26) u90 90) u124 124),Z906,Z906⟩,⟨(R u16 Z1642 16),(R Z6992 u70 70),(R u16 Z1642 16),(R u16 Z1642 16)⟩,Z2645,Z3632⟩⟩,⟨⟨⟨Z35,Z4196,Z35,Z35⟩,⟨Z1105,(R (R Z5638 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2012,Z7493,Z2012,Z2012⟩,Z2860⟩,⟨⟨Z320,(R Z4712 u124 124),Z320,Z320⟩,⟨(R Z1225 u8 8),(R (R Z5860 u124 124) u126 126),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u107 Z2238 107),(R Z7653 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3182⟩,⟨⟨Z607,Z5264,Z607,Z607⟩,⟨(R u78 Z1553 78),(R Z6819 u88 88),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u113 Z2508 113),Z3405⟩,⟨⟨Z979,(R Z5478 u124 124),Z979,Z979⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7035 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2680 u124 124),Z3713⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4372 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1143 u88 88),Z5665,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z2076 102),Z7531,(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R Z2891 u88 88)⟩,⟨⟨Z352,(R (R Z4981 u26 26) u90 90),Z352,Z352⟩,⟨Z1395,Z6296,Z1395,Z1395⟩,⟨(R u107 Z2270 107),(R Z7681 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3262⟩,⟨⟨(R u109 Z660 109),(R (R Z5341 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1587,(R Z6896 u70 70),Z1587,Z1587⟩,(R u49 Z2524 49),Z3495⟩,⟨⟨Z999,(R (R Z5520 u26 26) u90 90),Z999,Z999⟩,⟨(R u107 Z1815 107),(R Z7237 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2764,Z3763⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4451 u26 26) u90 90),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1161,(R Z5745 u126 126),Z1161,Z1161⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7573 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨Z474,(R Z5048 u124 124),Z474,Z474⟩,⟨Z1433,Z6434,Z1433,Z1433⟩,⟨(R u109 Z2322 109),Z7764,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3278⟩,⟨⟨(R Z774 u80 80),(R Z5410 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1609,(R Z6960 u70 70),Z1609,Z1609⟩,(R u113 Z2556 113),Z3550⟩,⟨⟨Z1025,(R (R Z5593 u26 26) u90 90),Z1025,Z1025⟩,⟨Z1867,Z7418,Z1867,Z1867⟩,Z2821,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,(R (R (R Z5615 u26 26) u90 90) u126 126),Z1093,Z1093⟩,⟨(R u102 Z1981 102),Z7459,(R u102 Z1981 102),(R u102 Z1981 102)⟩,Z2848⟩,⟨⟨(R u65 Z232 65),(R Z4580 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R (R Z5786 u124 124) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u43 Z2224 43),Z7631,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3105⟩,⟨⟨(R u107 Z558 107),(R (R Z5241 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1506,Z6792,Z1506,Z1506⟩,⟨Z2456,Z7832,Z2456,Z2456⟩,Z3339⟩,⟨⟨(R Z930 u90 90),(R Z5451 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1647,(R Z6998 u70 70),Z1647,Z1647⟩,Z2650,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4264 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1109,(R (R Z5642 u26 26) u90 90),Z1109,Z1109⟩,⟨Z2021,(R Z7503 u88 88),Z2021,Z2021⟩,Z2867⟩,⟨⟨(R u72 Z328 72),(R Z4732 u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1278 u26 26),(R (R Z5866 u124 124) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2242,(R Z7657 u88 88),Z2242,Z2242⟩,Z3232⟩,⟨⟨Z615,(R Z5282 u124 124),Z615,Z615⟩,⟨Z1573,(R Z6828 u88 88),Z1573,Z1573⟩,(R u113 Z2512 113),Z3434⟩,⟨⟨Z986,(R Z5503 u124 124),Z986,Z986⟩,⟨(R Z1754 u38 38),(R Z7110 u88 88),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u113 Z2708 113),Z3721⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4426 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5701,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2080,Z7541,Z2080,Z2080⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R Z4986 u26 26) u90 90),(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨Z1411,Z6312,Z1411,Z1411⟩,⟨(R u107 Z2277 107),(R Z7687 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3266⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R Z5346 u26 26) u90 90),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨Z1591,(R Z6916 u70 70),Z1591,Z1591⟩,(R u49 Z2528 49),Z3501⟩,⟨⟨Z1003,(R Z5579 u126 126),Z1003,Z1003⟩,⟨Z1838,(R Z7399 u88 88),Z1838,Z1838⟩,(R u102 Z2779 102),Z3795⟩⟩,⟨⟨⟨Z175,(R (R (R Z4460 u26 26) u90 90) u124 124),Z175,Z175⟩,⟨Z1172,Z5749,Z1172,Z1172⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7589,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z496 78),(R Z5055 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1456,(R Z6456 u88 88),Z1456,Z1456⟩,⟨(R u109 Z2326 109),Z7781,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3282⟩,⟨⟨(R u16 Z787 16),Z5414,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1613,(R Z6967 u70 70),Z1613,Z1613⟩,(R u49 Z2576 49),Z3577⟩,⟨⟨Z1035,(R (R Z5597 u26 26) u90 90),Z1035,Z1035⟩,⟨Z1879,(R Z7423 u88 88),Z1879,Z1879⟩,Z2831,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4070 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1097,(R (R Z5621 u26 26) u90 90),Z1097,Z1097⟩,⟨(R (R u102 (R Z1994 u70 70) 102) u110 110),Z7467,(R (R u102 (R Z1994 u70 70) 102) u110 110),(R (R u102 (R Z1994 u70 70) 102) u110 110)⟩,Z2852⟩,⟨⟨(R Z244 u70 70),Z4608,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1206,(R Z5808 u124 124),Z1206,Z1206⟩,⟨(R u107 Z2228 107),(R Z7644 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5245 u26 26) u90 90) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1515,Z6801,Z1515,Z1515⟩,⟨(R Z2486 u80 80),Z7850,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3357⟩,⟨⟨(R Z934 u90 90),Z5458,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1664,(R Z7006 u70 70),Z1664,Z1664⟩,Z2661,Z3656⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4314,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1113,(R (R Z5646 u26 26) u90 90),Z1113,Z1113⟩,⟨Z2046,(R Z7511 u88 88),Z2046,Z2046⟩,Z2874⟩,⟨⟨(R u72 Z332 72),(R Z4950 u126 126),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1305 u90 90),(R Z5870 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2246 43),(R Z7663 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3237⟩,⟨⟨(R u45 Z634 45),(R Z5307 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1577,Z6851,Z1577,Z1577⟩,(R u113 Z2516 113),Z3460⟩,⟨⟨Z991,(R (R Z5511 u26 26) u90 90),Z991,Z991⟩,⟨(R u102 Z1769 102),Z7165,(R u102 Z1769 102),(R u102 Z1769 102)⟩,(R u113 Z2718 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4434 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1151,(R Z5707 u126 126),Z1151,Z1151⟩,⟨(R u102 Z2087 102),Z7560,(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2946⟩,⟨⟨(R u1 Z414 1),(R (R Z4990 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1419,Z6364,Z1419,Z1419⟩,⟨(R u45 Z2299 45),Z7732,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3270⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R Z5350 u26 26) u90 90) u126 126),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨Z1601,(R Z6936 u70 70),Z1601,Z1601⟩,(R u49 Z2532 49),Z3519⟩,⟨⟨Z1007,(R (R Z5584 u124 124) u126 126),Z1007,Z1007⟩,⟨Z1847,Z7406,Z1847,Z1847⟩,Z2796,Z3813⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4468 u26 26) u90 90),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1187,Z5755,Z1187,Z1187⟩,⟨Z2176,Z7598,Z2176,Z2176⟩,(R u107 Z3044 107)⟩,⟨⟨Z512,Z5211,Z512,Z512⟩,⟨(R (R Z1463 u90 90) u124 124),Z6600,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u45 Z2332 45),Z7787,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3299⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5431 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1617,(R (R Z6972 u70 70) u88 88),Z1617,Z1617⟩,(R u113 Z2603 113),Z3593⟩,⟨⟨(R Z1040 u88 88),(R (R Z5602 u26 26) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1886,(R Z7428 u88 88),Z1886,Z1886⟩,Z2836,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4108,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,(R (R Z5633 u26 26) u90 90),Z1101,Z1101⟩,⟨Z2003,Z7480,Z2003,Z2003⟩,Z2856⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z4696,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1219,(R (R Z5814 u124 124) u126 126),Z1219,Z1219⟩,⟨(R u107 Z2233 107),(R Z7648 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3169⟩,⟨⟨Z589,Z5251,Z589,Z589⟩,⟨Z1523,Z6808,Z1523,Z1523⟩,(R u49 Z2496 49),Z3375⟩,⟨⟨Z959,Z5463,Z959,Z959⟩,⟨(R (R Z1676 u80 80) u88 88),(R Z7014 u70 70),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,(R Z2676 u124 124),Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4358 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),Z1128,Z1128⟩,⟨Z2054,Z7523,Z2054,Z2054⟩,Z2883⟩,⟨⟨(R u72 Z336 72),(R Z4963 u124 124),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1385,(R Z6050 u70 70),Z1385,Z1385⟩,⟨(R u43 Z2250 43),(R Z7668 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3252⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5312 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1583,Z6862,Z1583,Z1583⟩,(R u113 Z2520 113),Z3465⟩,⟨⟨Z995,(R (R Z5516 u26 26) u90 90),Z995,Z995⟩,⟨(R u102 Z1775 102),Z7217,(R u102 Z1775 102),(R u102 Z1775 102)⟩,(R u113 Z2726 113),Z3759⟩⟩,⟨⟨⟨Z141,(R (R Z4446 u26 26) u90 90),Z141,Z141⟩,⟨Z1155,Z5716,Z1155,Z1155⟩,⟨(R u102 (R u72 Z2091 72) 102),(R Z7568 u88 88),(R u102 (R u72 Z2091 72) 102),(R u102 (R u72 Z2091 72) 102)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z5040 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1423,Z6410,Z1423,Z1423⟩,⟨(R u45 Z2310 45),Z7740,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3274⟩,⟨⟨(R u16 Z732 16),(R Z5380 u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1605,(R Z6944 u70 70),Z1605,Z1605⟩,(R u113 Z2552 113),Z3540⟩,⟨⟨Z1018,(R (R Z5588 u26 26) u90 90),Z1018,Z1018⟩,⟨Z1856,Z7412,Z1856,Z1856⟩,Z2811,Z3823⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4520,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1191,Z5778,Z1191,Z1191⟩,⟨Z2201,Z7603,Z2201,Z2201⟩,Z3067⟩,⟨⟨(R u107 Z542 107),(R (R Z5222 u26 26) u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,(R Z6723 u70 70),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7793,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5436 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1625,(R (R Z6978 u70 70) u88 88),Z1625,Z1625⟩,(R u113 Z2614 113),Z3615⟩,⟨⟨Z1056,(R (R (R Z5606 u26 26) u90 90) u126 126),Z1056,Z1056⟩,⟨Z1890,(R Z7433 u88 88),Z1890,Z1890⟩,Z2840,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1089,(R (R Z5612 u26 26) u90 90),Z1089,Z1089⟩,⟨(R u102 Z1970 102),Z7454,(R u102 Z1970 102),(R u102 Z1970 102)⟩,Z2845⟩,⟨⟨(R u1 Z200 1),Z4552,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1196 u88 88),(R Z5783 u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u43 Z2211 43),Z7617,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3076⟩,⟨⟨(R u107 Z554 107),(R (R Z5237 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1500,Z6784,Z1500,Z1500⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7814,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3325⟩,⟨⟨(R Z907 u26 26),(R (R (R Z5441 u26 26) u90 90) u126 126),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1643,(R Z6993 u70 70),Z1643,Z1643⟩,Z2646,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4202 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1106,(R (R Z5639 u26 26) u90 90),Z1106,Z1106⟩,⟨Z2017,Z7496,Z2017,Z2017⟩,Z2861⟩,⟨⟨(R Z321 u8 8),(R Z4716 u126 126),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1226 u8 8),(R Z5863 u124 124),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u107 Z2239 107),(R Z7654 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3183⟩,⟨⟨(R Z612 u80 80),(R Z5266 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u78 Z1559 78),(R Z6820 u88 88),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2509 113),Z3417⟩,⟨⟨Z983,Z5490,Z983,Z983⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7036 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2682 49),Z3715⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4380,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5698,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u102 Z2077 102),Z7534,(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u72 Z386 72),(R (R Z4982 u26 26) u90 90),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1407,Z6298,Z1407,Z1407⟩,⟨(R u107 Z2272 107),(R Z7683 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3263⟩,⟨⟨(R u109 Z663 109),(R (R Z5342 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1588,(R Z6904 u70 70),Z1588,Z1588⟩,(R u49 Z2525 49),Z3496⟩,⟨⟨Z1000,Z5521,Z1000,Z1000⟩,⟨(R u107 Z1819 107),Z7270,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u102 Z2772 102),Z3773⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4452 u26 26) u90 90),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1164,Z5746,Z1164,Z1164⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7574 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2999⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z5051 u124 124),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1444,Z6442,Z1444,Z1444⟩,⟨(R u109 Z2323 109),Z7765,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3279⟩,⟨⟨(R Z775 u80 80),Z5411,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1610,(R Z6961 u70 70),Z1610,Z1610⟩,(R u113 Z2557 113),Z3553⟩,⟨⟨Z1029,(R (R Z5594 u26 26) u90 90),Z1029,Z1029⟩,⟨Z1870,Z7419,Z1870,Z1870⟩,Z2822,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1094,(R (R Z5616 u26 26) u90 90),Z1094,Z1094⟩,⟨(R (R u102 Z1990 102) u110 110),Z7460,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,Z2849⟩,⟨⟨(R u65 Z233 65),(R Z4584 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1202,(R Z5787 u124 124),Z1202,Z1202⟩,⟨(R u43 Z2225 43),Z7632,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z559,(R (R Z5242 u26 26) u90 90),Z559,Z559⟩,⟨Z1507,(R Z6794 u88 88),Z1507,Z1507⟩,⟨(R (R Z2483 u80 80) u110 110),Z7842,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3351⟩,⟨⟨(R Z931 u90 90),Z5453,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1652,(R Z6999 u70 70),Z1652,Z1652⟩,Z2651,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4296,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,(R (R Z5643 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2032,(R Z7504 u88 88),Z2032,Z2032⟩,Z2868⟩,⟨⟨(R u72 Z329 72),(R (R Z4924 u26 26) u90 90),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1301 u90 90),(R Z5867 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2243 43),(R Z7658 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3234⟩,⟨⟨(R Z616 u80 80),(R Z5295 u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1574,Z6839,Z1574,Z1574⟩,(R u113 Z2513 113),Z3436⟩,⟨⟨Z988,(R Z5507 u124 124),Z988,Z988⟩,⟨Z1755,(R Z7117 u88 88),Z1755,Z1755⟩,(R u113 Z2712 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4428 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,(R Z5703 u126 126),Z1148,Z1148⟩,⟨(R u72 Z2082 72),Z7545,(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),(R (R Z4987 u26 26) u90 90),(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88),(R (R (R u72 (R Z403 u70 70) 72) u80 80) u88 88)⟩,⟨Z1412,Z6348,Z1412,Z1412⟩,⟨(R Z2294 u124 124),Z7704,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3267⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R (R Z5347 u26 26) u90 90),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1592,(R Z6933 u70 70),Z1592,Z1592⟩,(R u49 Z2529 49),Z3505⟩,⟨⟨Z1004,Z5580,Z1004,Z1004⟩,⟨Z1840,Z7401,Z1840,Z1840⟩,(R Z2782 u126 126),Z3799⟩⟩,⟨⟨⟨Z176,(R (R (R Z4462 u26 26) u90 90) u126 126),Z176,Z176⟩,⟨Z1173,(R (R Z5750 u124 124) u126 126),Z1173,Z1173⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7593,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u78 Z498 78),(R (R Z5195 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1460 u90 90),(R Z6460 u88 88),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2327 109),Z7782,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3283⟩,⟨⟨(R u16 Z796 16),(R (R Z5415 u124 124) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1614,(R Z6969 u70 70),Z1614,Z1614⟩,(R u49 Z2579 49),Z3578⟩,⟨⟨(R Z1036 u88 88),(R (R Z5598 u26 26) u90 90),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1881,(R Z7424 u88 88),Z1881,Z1881⟩,Z2833,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4072 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1098,(R (R (R Z5622 u26 26) u90 90) u124 124),Z1098,Z1098⟩,⟨(R (R u102 (R Z1995 u70 70) 102) u110 110),Z7469,(R (R u102 (R Z1995 u70 70) 102) u110 110),(R (R u102 (R Z1995 u70 70) 102) u110 110)⟩,Z2853⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4616 u126 126),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1208,(R Z5809 u126 126),Z1208,Z1208⟩,⟨(R u107 Z2229 107),(R Z7645 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u16 Z577 16),(R (R Z5246 u26 26) u90 90),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1516,Z6803,Z1516,Z1516⟩,(R u49 Z2490 49),Z3359⟩,⟨⟨Z941,Z5459,Z941,Z941⟩,⟨(R (R Z1672 u80 80) u88 88),(R Z7008 u70 70),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,Z2667,Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4318 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R (R (R Z5647 u26 26) u90 90) u124 124),Z1114,Z1114⟩,⟨Z2047,Z7514,Z2047,Z2047⟩,Z2877⟩,⟨⟨(R u72 Z333 72),(R (R Z4953 u26 26) u90 90),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1360,(R Z5871 u126 126),Z1360,Z1360⟩,⟨(R u43 Z2247 43),(R Z7664 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3239⟩,⟨⟨(R u45 Z637 45),(R Z5308 u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1579,Z6853,Z1579,Z1579⟩,(R u113 Z2517 113),Z3462⟩,⟨⟨Z992,(R (R Z5512 u26 26) u90 90),Z992,Z992⟩,⟨(R u102 Z1770 102),Z7169,(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R u113 Z2719 113),Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4436 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1152,Z5708,Z1152,Z1152⟩,⟨(R u102 (R u72 Z2088 72) 102),Z7563,(R u102 (R u72 Z2088 72) 102),(R u102 (R u72 Z2088 72) 102)⟩,Z2952⟩,⟨⟨Z429,(R Z5010 u126 126),Z429,Z429⟩,⟨Z1420,(R Z6402 u88 88),Z1420,Z1420⟩,⟨(R u45 Z2300 45),Z7736,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3271⟩,⟨⟨Z724,(R (R Z5351 u26 26) u90 90),Z724,Z724⟩,⟨Z1602,(R Z6937 u70 70),Z1602,Z1602⟩,(R u113 Z2549 113),Z3524⟩,⟨⟨Z1008,(R Z5585 u124 124),Z1008,Z1008⟩,⟨Z1849,Z7408,Z1849,Z1849⟩,Z2797,Z3816⟩⟩,⟨⟨⟨Z181,Z4472,Z181,Z181⟩,⟨Z1188,(R Z5758 u124 124),Z1188,Z1188⟩,⟨Z2177,Z7600,Z2177,Z2177⟩,(R Z3047 u124 124)⟩,⟨⟨(R u43 Z519 43),Z5216,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1465 u90 90) u124 124),Z6649,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u45 Z2335 45),Z7788,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3300⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5432 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1618,(R (R Z6973 u70 70) u88 88),Z1618,Z1618⟩,(R u113 Z2604 113),Z3595⟩,⟨⟨(R Z1041 u88 88),(R (R Z5603 u26 26) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1887,(R Z7429 u88 88),Z1887,Z1887⟩,Z2837,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4112 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,(R (R Z5634 u26 26) u90 90),Z1102,Z1102⟩,⟨Z2006,Z7485,Z2006,Z2006⟩,Z2857⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4700 u124 124),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1222 u8 8),(R Z5848 u126 126),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u107 Z2234 107),(R Z7649 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3179⟩,⟨⟨Z593,Z5252,Z593,Z593⟩,⟨Z1528,Z6809,Z1528,Z1528⟩,(R u49 Z2505 49),Z3378⟩,⟨⟨Z960,Z5474,Z960,Z960⟩,⟨(R (R Z1677 u80 80) u88 88),(R Z7015 u70 70),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,Z2677,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4360 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1130,(R (R (R Z5651 u26 26) u90 90) u124 124),Z1130,Z1130⟩,⟨Z2055,Z7526,Z2055,Z2055⟩,(R Z2888 u88 88)⟩,⟨⟨Z340,(R (R Z4966 u26 26) u90 90),Z340,Z340⟩,⟨Z1388,(R Z6052 u70 70),Z1388,Z1388⟩,⟨(R u43 Z2251 43),(R Z7672 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3258⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5314 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1584,Z6875,Z1584,Z1584⟩,(R u113 Z2521 113),Z3467⟩,⟨⟨Z996,(R (R Z5517 u26 26) u90 90),Z996,Z996⟩,⟨Z1781,Z7219,Z1781,Z1781⟩,Z2734,Z3760⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4448 u26 26) u90 90),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1156,Z5718,Z1156,Z1156⟩,⟨(R u72 Z2093 72),(R Z7569 u88 88),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u65 Z449 65),Z5042,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1430,Z6418,Z1430,Z1430⟩,⟨(R u45 Z2312 45),Z7744,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3275⟩,⟨⟨Z750,Z5384,Z750,Z750⟩,⟨Z1606,(R Z6945 u70 70),Z1606,Z1606⟩,(R u113 Z2553 113),Z3545⟩,⟨⟨Z1019,(R (R Z5589 u26 26) u90 90),Z1019,Z1019⟩,⟨Z1858,Z7413,Z1858,Z1858⟩,Z2812,Z3825⟩⟩,⟨⟨⟨Z187,Z4532,Z187,Z187⟩,⟨Z1192,Z5779,Z1192,Z1192⟩,⟨(R Z2202 u110 110),Z7604,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3070⟩,⟨⟨(R u107 Z545 107),Z5223,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1490,Z6751,Z1490,Z1490⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7795,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5437 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1630,(R (R Z6980 u70 70) u88 88),Z1630,Z1630⟩,(R u113 Z2616 113),Z3616⟩,⟨⟨Z1057,(R (R Z5607 u26 26) u90 90),Z1057,Z1057⟩,⟨(R u109 (R u102 Z1918 102) 109),Z7445,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2841,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23009 ok23009)
