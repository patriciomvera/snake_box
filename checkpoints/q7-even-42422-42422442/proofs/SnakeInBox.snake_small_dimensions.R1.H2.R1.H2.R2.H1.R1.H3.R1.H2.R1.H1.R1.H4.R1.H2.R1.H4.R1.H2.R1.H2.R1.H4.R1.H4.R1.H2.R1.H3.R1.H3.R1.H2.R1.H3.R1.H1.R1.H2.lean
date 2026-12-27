import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s39483 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528306159669) (lf 8559955859918876213260) (lf 57349)) (node (lf 88255274414891845003001860) (lf 3211625) (lf 93462515351594) (lf 88255274414891845003001860)) (node (lf 1098977826827436180) (lf 1135009369000722448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1712335) (lf 7379562415175108132908) (lf 1712335) (lf 1712335))) (node (node (lf 79791760605864921497911300) (lf 136905708437720) (lf 882782501369053196) (lf 79791760605864921497911300)) (node (lf 128104984289417) (lf 138546787147792) (lf 1062977062656868408) (lf 128104984289417)) (node (lf 1126004372998078618) (lf 6862972505321892069400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 761931) (lf 7822284277342989189172) (lf 761931) (lf 761931))) (node (node (lf 1140973581) (lf 3350935) (lf 765693304271880212) (lf 1140973581)) (node (lf 8707655931444491223180) (lf 837769597188259894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 140200551768223) (lf 6862963501421172195358) (lf 140200551768223) (lf 140200551768223)) (node (lf 7315726437) (lf 9372081013107238862932) (lf 7315726437) (lf 7315726437))) (node (node (lf 3825410069) (lf 3359031) (lf 801730897383931940) (lf 3825410069)) (node (lf 11215908654132681310224) (lf 900806791724777488) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 99135754527527676485877828) (lf 6641602578033813061672) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943819) (lf 7674584199774221926408) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1597575) (lf 139104933028069) (lf 747674507715854348) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 3178869) (lf 9003074050948594499626) (lf 88858040197222780681601030)) (node (lf 105015642742935) (lf 116553870311440) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 1135001672419475500) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 1006739467) (lf 16846315707) (lf 738668408241160206) (lf 1006739467)) (node (lf 102816082665643) (lf 1116999920173121560) (lf 1098992666072973372) (lf 102816082665643)) (node (lf 68723839311917) (lf 9150395792063801491480) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056395) (lf 9371810780636921724982) (lf 2056395) (lf 2056395))) (node (node (lf 5435957257) (lf 3408153) (lf 882786895388934164) (lf 5435957257)) (node (lf 25841409253391) (lf 1144021520219095098) (lf 25841409253391) (lf 25841409253391)) (node (lf 35738222010417) (lf 6715425577628246376478) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676901) (lf 76974404558860) (lf 15906676901) (lf 15906676901))) (node (node (lf 12550660251) (lf 3211583) (lf 1062939679261163556) (lf 12550660251)) (node (lf 63225878470707) (lf 1144006672784883728) (lf 63225878470707) (lf 63225878470707)) (node (lf 8560226109437932765320) (lf 7084360464600666636328) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590573) (lf 7674638242969750470664) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 4630814725) (lf 8523817079) (lf 9002776796880513089548) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 3506557) (lf 1098975073886765104) (lf 8486322021408760414342)) (node (lf 66524279136297) (lf 6420178589958019465240) (lf 66524279136297) (lf 66524279136297)) (node (lf 974919) (lf 9297969756748374245422) (lf 974919) (lf 974919))) (node (node (lf 3020038157) (lf 1139548161054703836) (lf 882783596854050830) (lf 3020038157)) (node (lf 26941055131661) (lf 927848736225869854) (lf 8707800059272789360708) (lf 26941055131661)) (node (lf 69823350956079) (lf 864774696439644184) (lf 69823350956079) (lf 69823350956079)) (node (lf 778271) (lf 9371900854828492554298) (lf 778271) (lf 778271))) (node (node (lf 99516071190675) (lf 3195173) (lf 9002893894868871446548) (lf 99516071190675)) (node (lf 131403519221927) (lf 116559171977292) (lf 131403519221927) (lf 131403519221927)) (node (lf 614467) (lf 7084387480700872769566) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 8590614588) (lf 15503777959) (lf 15503777959))) (node (node (lf 105014032031895) (lf 3440973) (lf 1071946879858491428) (lf 105014032031895)) (node (lf 8929061901273685835922) (lf 864786790262095888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 59928551661581) (lf 9298059825442386935848) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718383) (lf 1098953083654209544) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 9597689991) (lf 70926621139001) (lf 1062926485121597452) (lf 9597689991)) (node (lf 31338833158153) (lf 107214597963792) (lf 8560172053591711318066) (lf 31338833158153)) (node (lf 94300641436780481642561560) (lf 7822176175558769311768) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8120901717) (lf 9371810776238875213870) (lf 8120901717) (lf 8120901717))) (node (node (lf 81604190059559036492267526) (lf 140204511772862) (lf 8560226076996030562318) (lf 81604190059559036492267526)) (node (lf 59926403915789) (lf 94568939356204) (lf 59926403915789) (lf 59926403915789)) (node (lf 140200686117051) (lf 9371900836136794882072) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925349) (lf 9371873836529263165504) (lf 1925349) (lf 1925349))) (node (node (lf 3691241495) (lf 3326251) (lf 7231889378995314442276) (lf 3691241495)) (node (lf 8781442908838841073806) (lf 837753097467133968) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6912811079) (lf 9298059819944828796958) (lf 6912811079) (lf 6912811079)) (node (lf 16712016073) (lf 8781280757807751200776) (lf 16712016073) (lf 16712016073))) (node (node (lf 532497) (lf 3539285) (lf 91268055531558) (lf 532497)) (node (lf 64325255864357) (lf 1135006070465789968) (lf 64325255864357) (lf 64325255864357)) (node (lf 131405666967695) (lf 7822230229749414133804) (lf 131405666967695) (lf 131405666967695)) (node (lf 130857723297968) (lf 1098953084459974664) (lf 130857723297968) (lf 130857723297968))))) (node (node (node (node (lf 155655) (lf 68727329300565) (lf 6493992581253686394892) (lf 155655)) (node (lf 125905692598437) (lf 3342697) (lf 855777391849996330) (lf 125905692598437)) (node (lf 31339772796967) (lf 927847081589604368) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 9150449846254446313516) (lf 1745107) (lf 1745107))) (node (node (lf 92919001325703) (lf 2056315) (lf 9002947933666353479692) (lf 92919001325703)) (node (lf 1044928033423917192) (lf 878297595049787416) (lf 882809985133166652) (lf 1044928033423917192)) (node (lf 4362575931) (lf 7600842268271616311320) (lf 4362575931) (lf 4362575931)) (node (lf 679963) (lf 9371900851529957670964) (lf 679963) (lf 679963))) (node (node (lf 26939175854089) (lf 3227913) (lf 6567833605142233874452) (lf 26939175854089)) (node (lf 1433647) (lf 927848737836482614) (lf 1433647) (lf 1433647)) (node (lf 9371810785588751483038) (lf 7600833264370896437278) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7852630117) (lf 116007604027400) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122707067016) (lf 3211577) (lf 90163980468260) (lf 84122707067016)) (node (lf 106114751783081) (lf 1134993975837704208) (lf 106114751783081) (lf 106114751783081)) (node (lf 99135754527527676485861384) (lf 7379472340983537303592) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9224444023324234301610) (lf 6494001586253917896712) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 1335443) (lf 136905641074869) (lf 8707610877302113878028) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 3252619) (lf 801737494722134064) (lf 88859811120685952352403462)) (node (lf 1107989974220161174) (lf 954876376337989648) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8117540287063797563540) (lf 9298086849239174463532) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 9597722763) (lf 70926889607229) (lf 8781397854696597929998) (lf 9597722763)) (node (lf 129205167038635) (lf 774708756708950046) (lf 1099005860212703292) (lf 129205167038635)) (node (lf 8389107765) (lf 7379517368183718068248) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 9372080996614564446262) (lf 1810525) (lf 1810525))) (node (node (lf 1204243) (lf 3391773) (lf 855765297222090772) (lf 1204243)) (node (lf 61026049810447) (lf 107215269232704) (lf 61026049810447) (lf 61026049810447)) (node (lf 70922862567473) (lf 810734799445983262) (lf 70922862567473) (lf 70922862567473)) (node (lf 9003074085041038983332) (lf 116008006680590) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 221205) (lf 3522881) (lf 8707718976887310499876) (lf 221205)) (node (lf 102816619602099) (lf 837764092583575568) (lf 102816619602099) (lf 102816619602099)) (node (lf 1663051) (lf 9150404808059149271080) (lf 1663051) (lf 1663051)) (node (lf 13503584176538450182222) (lf 7674647250169005228040) (lf 13503584176538450182222) (lf 13503584176538450182222)))) (node (node (node (lf 13221568645) (lf 16712130803) (lf 7231916387398939181068) (lf 13221568645)) (node (lf 31338833174565) (lf 3408255) (lf 9003074054247129382960) (lf 31338833174565)) (node (lf 66524816023605) (lf 7084261376612771282968) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777875) (lf 7084387489496965791790) (lf 1777875) (lf 1777875))) (node (node (lf 81000834017446539126980612) (lf 1139548161054703836) (lf 882783596854083598) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 1135014319085289502) (lf 8707908152260916215888) (lf 59926403964965)) (node (lf 69823216705591) (lf 9298023787849274884120) (lf 69823216705591) (lf 69823216705591)) (node (lf 1802456) (lf 7822320312737077985344) (lf 1802456) (lf 1802456))) (node (node (lf 117110136316053) (lf 3326245) (lf 1098959681529741332) (lf 117110136316053)) (node (lf 105015105904807) (lf 954876383787122766) (lf 105015105904807) (lf 105015105904807)) (node (lf 1613893) (lf 9371783745845017919518) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 6051162634893771505672) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 104464276209814) (lf 3359055) (lf 792724797909237798) (lf 104464276209814)) (node (lf 31339638579221) (lf 954858784151683088) (lf 31339638579221) (lf 31339638579221)) (node (lf 100344827939109294114947084) (lf 6862972516317008347180) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9372022478413690945710) (lf 8560145008904202862600) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 10134610055) (lf 70926621024313) (lf 855760899175579660) (lf 10134610055)) (node (lf 57728186064937) (lf 105557613084688) (lf 107756703416376) (lf 57728186064937)) (node (lf 33539064487979) (lf 6641602569237720039448) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 9150539919346505515054) (lf 8120901657) (lf 8120901657))) (node (node (lf 96217938911371) (lf 70927023841401) (lf 1098956382994857998) (lf 96217938911371)) (node (lf 97318390292645) (lf 1116987273641484332) (lf 97318390292645) (lf 97318390292645)) (node (lf 106115691307167) (lf 6346436652957855711262) (lf 106115691307167) (lf 106115691307167)) (node (lf 1925351) (lf 9298276011418640646208) (lf 1925351) (lf 1925351))) (node (node (lf 10671562903) (lf 3178801) (lf 8781415881189735350308) (lf 10671562903)) (node (lf 1450033) (lf 927825091356721168) (lf 1450033) (lf 1450033)) (node (lf 13490512007) (lf 1134993975838081054) (lf 13490512007) (lf 13490512007)) (node (lf 9150634525732254580904) (lf 639585917903945736) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 319523) (lf 3359067) (lf 1098969577134391334) (lf 319523)) (node (lf 64325524299797) (lf 100060658843664) (lf 64325524299797) (lf 64325524299797)) (node (lf 936862535504150670) (lf 7084369473998944649260) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 129757943038128) (lf 6493893502061884063756) (lf 129757943038128) (lf 129757943038128))))) (node (node (node (node (lf 1106053) (lf 112434676543674628493180980) (lf 7010501415318493364236) (lf 1106053)) (node (lf 125906229502117) (lf 3260781) (lf 1062942977796046890) (lf 125906229502117)) (node (lf 93694038668630720082395158) (lf 1144019866924613648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 7600959372857044434988) (lf 1744981) (lf 1744981))) (node (node (lf 110512261111941) (lf 8255266875) (lf 1044912087954685964) (lf 110512261111941)) (node (lf 32438747504683) (lf 878307490654584856) (lf 936856480001851452) (lf 32438747504683)) (node (lf 68723570860085) (lf 9371729699350954491928) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608356753915930) (lf 7822257256844736544822) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 44533509398543) (lf 3162383) (lf 8560081965106489327636) (lf 44533509398543)) (node (lf 61026184060971) (lf 864793393975787578) (lf 61026184060971) (lf 61026184060971)) (node (lf 35738356260921) (lf 9371720695450234617886) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852564517) (lf 116007872430092) (lf 7852564517) (lf 7852564517))) (node (node (lf 118757524684936) (lf 3440955) (lf 1062939679261130788) (lf 118757524684936)) (node (lf 11879686313) (lf 810740295393411088) (lf 11879686313) (lf 11879686313)) (node (lf 128106595147913) (lf 9297933724652820332584) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429720636300764741676) (lf 8707610875103090622472) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 872488965) (lf 134705544077493) (lf 765688906225369100) (lf 872488965)) (node (lf 127005875314855) (lf 3449251) (lf 1044931877552980016) (lf 127005875314855)) (node (lf 35737953558581) (lf 1117009263874179088) (lf 35737953558581) (lf 35737953558581)) (node (lf 729171) (lf 9371900847131911159852) (lf 729171) (lf 729171))) (node (node (lf 10403045515) (lf 68727329366077) (lf 6567833601843698991118) (lf 10403045515)) (node (lf 6862972516324592599178) (lf 878300893987373086) (lf 129750962896956) (lf 6862972516324592599178)) (node (lf 35738356244535) (lf 9371765728147973521432) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369933) (lf 7822284280641524072506) (lf 8389369933) (lf 8389369933))) (node (node (lf 12013756563) (lf 3522845) (lf 1062930883168141332) (lf 12013756563)) (node (lf 61027123585039) (lf 1116999922857476160) (lf 61027123585039) (lf 61027123585039)) (node (lf 96718788228421268288241712) (lf 9297969747952281223198) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449927719) (lf 950356289404665892) (lf 7449927719) (lf 7449927719))) (node (node (lf 499733) (lf 3293509) (lf 8707800041680603316260) (lf 499733)) (node (lf 133603213615283) (lf 927836086473162768) (lf 133603213615283) (lf 133603213615283)) (node (lf 13893197963) (lf 864783492532666408) (lf 13893197963) (lf 13893197963)) (node (lf 13503584176538181550126) (lf 1062924286098341896) (lf 13503584176538181550126) (lf 13503584176538181550126)))) (node (node (node (lf 11074183301) (lf 17114783987) (lf 9002803818478277361676) (lf 11074183301)) (node (lf 26940786663433) (lf 3539327) (lf 97865125265458) (lf 26940786663433)) (node (lf 35737953443865) (lf 9150296712871999160344) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728711) (lf 9150422825756193669166) (lf 1728711) (lf 1728711))) (node (node (lf 11543879818) (lf 70927023726655) (lf 1071934784022216718) (lf 11543879818)) (node (lf 33538393350181) (lf 774711505823563816) (lf 1062977063999078504) (lf 33538393350181)) (node (lf 34638307647519) (lf 9298059816646293913624) (lf 34638307647519) (lf 34638307647519)) (node (lf 876645) (lf 927847081589702720) (lf 876645) (lf 876645))) (node (node (lf 954862087250813074) (lf 3260711) (lf 747687702123823140) (lf 954862087250813074)) (node (lf 131404458746027) (lf 1135023667417153620) (lf 131404458746027) (lf 131404458746027)) (node (lf 97926681115943859833552900) (lf 7822284265248361283614) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757233557544) (lf 6567671468958578475016) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 253977) (lf 3539279) (lf 91263492096038) (lf 253977)) (node (lf 64325524299827) (lf 819754091852234768) (lf 64325524299827) (lf 64325524299827)) (node (lf 61028197556295) (lf 7600842279266732589100) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040927441) (lf 8707800026287440527368) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 13356032135) (lf 113643749955258445950943288) (lf 1062926485121630220) (lf 13356032135)) (node (lf 92919941079177) (lf 13086851088) (lf 130849266171960) (lf 92919941079177)) (node (lf 94905178115550791936065562) (lf 7379472332187444281368) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564368537) (lf 7084369478396991160372) (lf 14564368537) (lf 14564368537))) (node (node (lf 113811198828687) (lf 1729453183732744256) (lf 738671706776043540) (lf 113811198828687)) (node (lf 130303739125925) (lf 864786796906020910) (lf 130303739125925) (lf 130303739125925)) (node (lf 105015911309471) (lf 7084306415907579953182) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990891) (lf 1117002666804346952) (lf 1990891) (lf 1990891))) (node (node (lf 10671546503) (lf 3326257) (lf 792723698397610020) (lf 10671546503)) (node (lf 35737416622121) (lf 1143997876691730448) (lf 35737416622121) (lf 35737416622121)) (node (lf 1646665) (lf 9298086841542593069086) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 666607515668217864) (lf 7449960491) (lf 7449960491))) (node (node (lf 1368227) (lf 3490139) (lf 7674638261661448142890) (lf 1368227)) (node (lf 93091568025198314593222676) (lf 1135007169977434128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 7822239236948668891180) (lf 1712209) (lf 1712209)) (node (lf 111830139851395719213236274) (lf 8559928838321111941132) (lf 111830139851395719213236274) (lf 111830139851395719213236274))))) (node (node (node (node (lf 1597573) (lf 136905641320629) (lf 8707601870102859120652) (lf 1597573)) (node (lf 8412526037914533249156) (lf 3285391) (lf 8560145027595900534826) (lf 8412526037914533249156)) (node (lf 93696104730989123407757334) (lf 1117002666804314128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 9371846803936382615596) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 900812293645844612) (lf 16980598971) (lf 1098955283483230220) (lf 900812293645844612)) (node (lf 90068884532267570048622626) (lf 107212584878104) (lf 1098986069003108412) (lf 90068884532267570048622626)) (node (lf 35738221977645) (lf 7379508360984463310872) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810587) (lf 7600923349557583544374) (lf 1810587) (lf 1810587))) (node (node (lf 3288473613) (lf 3227925) (lf 7231925398996240449556) (lf 3288473613)) (node (lf 34637904994319) (lf 927848738104918074) (lf 34637904994319) (lf 34637904994319)) (node (lf 70922862583865) (lf 7379481342685233922078) (lf 70922862583865) (lf 70922862583865)) (node (lf 15638241477) (lf 950373879980359692) (lf 15638241477) (lf 15638241477))) (node (node (lf 483355) (lf 3195197) (lf 855774093315112996) (lf 483355)) (node (lf 1466419) (lf 927833887449874448) (lf 1466419) (lf 1466419)) (node (lf 128107668971721) (lf 7379481348182792060968) (lf 128107668971721) (lf 128107668971721)) (node (lf 139104127639725) (lf 7231889363602151653384) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 2483134469) (lf 9150688575524852891828) (lf 7674611223571009454092) (lf 2483134469)) (node (lf 127005875298439) (lf 3375485) (lf 936845484885508144) (lf 127005875298439)) (node (lf 35737953558569) (lf 1144050653250650128) (lf 35737953558569) (lf 35737953558569)) (node (lf 729111) (lf 6715425586424339398702) (lf 729111) (lf 729111))) (node (node (lf 13624500363) (lf 114852565098911132447113276) (lf 792711608333107214) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 864780749256523806) (lf 8560172060188781084734) (lf 8633913991695749628042)) (node (lf 35738356211759) (lf 9150422813661565763608) (lf 35738356211759) (lf 35738356211759)) (node (lf 2072797) (lf 7822320309438543102010) (lf 2072797) (lf 2072797))) (node (node (lf 5704458261) (lf 3473695) (lf 7231979442191768993812) (lf 5704458261)) (node (lf 97318524510351) (lf 1144021520621748288) (lf 97318524510351) (lf 97318524510351)) (node (lf 12953567408) (lf 7822239229252087496734) (lf 12953567408) (lf 12953567408)) (node (lf 15638257831) (lf 116011630624828) (lf 15638257831) (lf 15638257831))) (node (node (lf 1302559) (lf 3457353) (lf 1044925282094219300) (lf 1302559)) (node (lf 6863008549520194945170) (lf 1144008871808172048) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 59928551710733) (lf 9298023796645367906344) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718439) (lf 936823494652952584) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1105927) (lf 16577781943) (lf 855760899175546892) (lf 1105927)) (node (lf 57727112241161) (lf 107212584452112) (lf 1071954575231516722) (lf 57727112241161)) (node (lf 94298575369917379513745432) (lf 6420223625954293252120) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2023575) (lf 7600923345159537033262) (lf 2023575) (lf 2023575))) (node (node (lf 25840603766799) (lf 115457138711701987074490430) (lf 8560145012202737745934) (lf 25840603766799)) (node (lf 59927477755949) (lf 878301994438541356) (lf 59927477755949) (lf 59927477755949)) (node (lf 96111964126363120197550110) (lf 7822347312344609701912) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 942187) (lf 1144019866924712000) (lf 942187) (lf 942187))) (node (node (lf 1237015) (lf 3195179) (lf 6494019616045590200356) (lf 1237015)) (node (lf 131403384938639) (lf 774702701744422928) (lf 131403384938639) (lf 131403384938639)) (node (lf 8412670170696942895236) (lf 900806791993557022) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016101) (lf 7231754255613330292744) (lf 16712016101) (lf 16712016101))) (node (node (lf 4362330137) (lf 3391829) (lf 1044926379994873894) (lf 4362330137)) (node (lf 33538930286629) (lf 98961147199504) (lf 33538930286629) (lf 33538930286629)) (node (lf 100949364644900102929465358) (lf 6715425585324827770924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906709681) (lf 8707908112678497615880) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 40133852274697) (lf 113643749955257345633878072) (lf 7674701295563557027852) (lf 40133852274697)) (node (lf 128104447402121) (lf 136350381572112) (lf 104462195081272) (lf 128104447402121)) (node (lf 102816351084699) (lf 9150359763266782461976) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 9371783757939645825076) (lf 16711885001) (lf 16711885001))) (node (node (lf 927837191354310794) (lf 3219847) (lf 9002749779680795328532) (lf 927837191354310794)) (node (lf 130304007577741) (lf 837768497676632116) (lf 130304007577741) (lf 130304007577741)) (node (lf 140200551866527) (lf 9371702681051725103134) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990819) (lf 1135023662652096588) (lf 1990819) (lf 1990819))) (node (node (lf 13745439023113) (lf 3277107) (lf 8707655926492527198244) (lf 13745439023113)) (node (lf 35737416572945) (lf 810734797835190288) (lf 35737416572945) (lf 35737416572945)) (node (lf 57729796874309) (lf 9298275992726942973982) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846266603) (lf 6272631650169745866760) (lf 16846266603) (lf 16846266603))) (node (node (lf 29140078370853) (lf 3162467) (lf 9002803834970951778346) (lf 29140078370853)) (node (lf 134702322458773) (lf 102259682131984) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535388905489) (lf 7084387488397454164012) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 666609714423037964) (lf 16577880243) (lf 16577880243)))))) (node (node (node (node (node (lf 90117) (lf 68727597867093) (lf 666609719254876172) (lf 90117)) (node (lf 88255274414894044026257412) (lf 3228009) (lf 936842186350592042) (lf 88255274414894044026257412)) (node (lf 134152566636692) (lf 1144016568389681168) (lf 134152566636692) (lf 134152566636692)) (node (lf 1712329) (lf 864785691555921964) (lf 1712329) (lf 1712329))) (node (node (lf 79791760605869319544422404) (lf 1121531563521933528) (lf 8560226075896518934540) (lf 79791760605869319544422404)) (node (lf 792726454291169416) (lf 138551552344080) (lf 1071986461069115448) (lf 792726454291169416)) (node (lf 1126004372998013082) (lf 7084333434206809341976) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007709) (lf 9150449850652492824628) (lf 1007709) (lf 1007709))) (node (node (lf 26939175854093) (lf 3547567) (lf 765693304540315668) (lf 26939175854093)) (node (lf 1062946280693907596) (lf 878304194132918326) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7084410014100092207262) (lf 7084324430306089467934) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7852597349) (lf 9372081032898448162936) (lf 7852597349) (lf 7852597349))) (node (node (lf 31337759285257) (lf 3408183) (lf 801730897652367396) (lf 31337759285257)) (node (lf 97318524526761) (lf 86866519113744) (lf 97318524526761) (lf 97318524526761)) (node (lf 99135164195684672269221896) (lf 6715389554328785485864) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 8560027915313891016712) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1204363) (lf 139104933028053) (lf 747674507984289804) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 3195253) (lf 1062942979138617386) (lf 88859811120685952419553314)) (node (lf 135802505322663) (lf 136347495530512) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206549) (lf 1144008871808434220) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 2885787659) (lf 16846250171) (lf 8707601871202370748430) (lf 2885787659)) (node (lf 96218878664843) (lf 1135014318682636312) (lf 114357799878716) (lf 96218878664843)) (node (lf 8389140541) (lf 9297969744653746339864) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 954863182198439990) (lf 1663131) (lf 1663131))) (node (node (lf 44533509398537) (lf 3424537) (lf 1062930883168108564) (lf 44533509398537)) (node (lf 61026049810471) (lf 900825489529700416) (lf 61026049810471) (lf 61026049810471)) (node (lf 4362575929) (lf 6862999530218191224862) (lf 4362575929) (lf 4362575929)) (node (lf 16443547845) (lf 116007873019916) (lf 16443547845) (lf 16443547845))) (node (node (lf 12550627475) (lf 3277119) (lf 1071946878650122276) (lf 12550627475)) (node (lf 92484965266054652776169490) (lf 783720896249823248) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8560262138234951729288) (lf 9150395800859894513704) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1135037413930598572) (lf 8560081958509419560968) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 9463472261) (lf 8121147447) (lf 765688911057207308) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 3539325) (lf 96765613670448) (lf 8486322024707295297670)) (node (lf 66524279136281) (lf 6641539518842936737816) (lf 66524279136281) (lf 66524279136281)) (node (lf 581655) (lf 6863008546213539004462) (lf 581655) (lf 581655))) (node (node (lf 5167521805) (lf 139105000128748) (lf 936826793187803150) (lf 5167521805)) (node (lf 59926672416811) (lf 954870333990141982) (lf 936856483223175236) (lf 59926672416811)) (node (lf 69823350956063) (lf 7600923333064909127704) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832836817) (lf 9298276008120105762874) (lf 14832836817) (lf 14832836817))) (node (node (lf 117108257235091) (lf 3227941) (lf 882786899415564308) (lf 117108257235091)) (node (lf 105015240155279) (lf 116561319460940) (lf 105015240155279) (lf 105015240155279)) (node (lf 1614019) (lf 7822257243650597011486) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 14161018940) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 105014032031887) (lf 3457357) (lf 1098968477622763556) (lf 105014032031887)) (node (lf 1482805) (lf 900815587817930768) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114947140) (lf 9371873823335123632168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040714415) (lf 74775381114888) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 10134560903) (lf 70926621122665) (lf 1071933684510556172) (lf 10134560903)) (node (lf 57728185999397) (lf 107214866432016) (lf 8781532982476628590642) (lf 57728185999397)) (node (lf 1531963) (lf 9150341748868272947224) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 9371846805035894243374) (lf 5973385241) (lf 5973385241))) (node (node (lf 81605370723237347941498886) (lf 140204511707326) (lf 936826796409225230) (lf 81605370723237347941498886)) (node (lf 59927477723149) (lf 927848737165393964) (lf 59927477723149) (lf 59927477723149)) (node (lf 106115691372719) (lf 9298275989428408090648) (lf 106115691372719) (lf 106115691372719)) (node (lf 1990885) (lf 9150539929242110165056) (lf 1990885) (lf 1990885))) (node (node (lf 3691175943) (lf 3375405) (lf 7674611236765148987428) (lf 3691175943)) (node (lf 8781505959783715651726) (lf 864774695634010128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6912794631) (lf 9371846796239801221150) (lf 6912794631) (lf 6912794631)) (node (lf 16712016041) (lf 630578723212591112) (lf 16712016041) (lf 16712016041))) (node (node (lf 4362280977) (lf 3359063) (lf 855775197255942182) (lf 4362280977)) (node (lf 64325255864341) (lf 1144013269854748688) (lf 64325255864341) (lf 64325255864341)) (node (lf 131405532717199) (lf 9150395803058917769260) (lf 131405532717199) (lf 131405532717199)) (node (lf 1071986469257216176) (lf 6051171644292049518604) (lf 1071986469257216176) (lf 1071986469257216176))))) (node (node (node (node (lf 548871) (lf 68727329169461) (lf 6567779557548658819084) (lf 548871)) (node (lf 99517145063557) (lf 3178861) (lf 882798990016872490) (lf 99517145063557)) (node (lf 31339772796951) (lf 954868679756480528) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728707) (lf 9298023798844391161900) (lf 1728707) (lf 1728707))) (node (node (lf 110511187370119) (lf 8523849851) (lf 936825696897597452) (lf 110511187370119)) (node (lf 1044931881915957384) (lf 810737553325326360) (lf 1062953972912341052) (lf 1044931881915957384)) (node (lf 68723839311931) (lf 7822203197156533583896) (lf 68723839311931) (lf 68723839311931)) (node (lf 1007691) (lf 9372062981116543303732) (lf 1007691) (lf 1007691))) (node (node (lf 44531361898505) (lf 3293449) (lf 792714902036152340) (lf 44531361898505)) (node (lf 26941189349415) (lf 954870335600754742) (lf 26941189349415) (lf 26941189349415)) (node (lf 9371810785588483047582) (lf 7822194193255813709854) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315693637) (lf 950373879711924232) (lf 7315693637) (lf 7315693637))) (node (node (lf 972861642219094152) (lf 3277113) (lf 855774093315080228) (lf 972861642219094152)) (node (lf 11879702697) (lf 1144001175226662928) (lf 11879702697) (lf 11879702697)) (node (lf 114912455614661) (lf 774711499985092648) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 747672308961034248) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1597587) (lf 139104664461525) (lf 747674512547692556) (lf 1597587)) (node (lf 100617059377319) (lf 3375481) (lf 7231925414389403238448) (lf 100617059377319)) (node (lf 1107986125593821334) (lf 1117005965339246608) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002018649834406036) (lf 9371873825534146887724) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 10403029131) (lf 70926889558125) (lf 6494019603950962294798) (lf 10403029131)) (node (lf 102816082649227) (lf 878296495940796446) (lf 127551939608636) (lf 102816082649227)) (node (lf 8389107757) (lf 7822239225953552613400) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 7379562422871689527354) (lf 6241820749) (lf 6241820749))) (node (node (lf 3422724115) (lf 3440925) (lf 882786895388966932) (lf 3422724115)) (node (lf 34637770711055) (lf 927847087293972544) (lf 34637770711055) (lf 34637770711055)) (node (lf 4362543153) (lf 7600869293167915466782) (lf 4362543153) (lf 4362543153)) (node (lf 1892455) (lf 936826793389326350) (lf 1892455) (lf 1892455))) (node (node (lf 1812111373) (lf 3547567) (lf 8781532974780047196196) (lf 1812111373)) (node (lf 100617462112403) (lf 864785690750451728) (lf 100617462112403) (lf 100617462112403)) (node (lf 5302231115) (lf 9371765736944066543656) (lf 5302231115) (lf 5302231115)) (node (lf 13503584176538450182190) (lf 74770817679368) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 10000375941) (lf 17114800375) (lf 7674638245168773726220) (lf 10000375941)) (node (lf 22542605918217) (lf 3441023) (lf 1062946277673500720) (lf 22542605918217)) (node (lf 31339638497305) (lf 711652309108768792) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777863) (lf 7379535394676855488558) (lf 1777863) (lf 1777863))) (node (node (lf 94567463469188) (lf 139104597410012) (lf 936826793187835918) (lf 94567463469188)) (node (lf 33538124898317) (lf 1144001175226703902) (lf 1062963869859545168) (lf 33538124898317)) (node (lf 34638576082975) (lf 9371810764144247308312) (lf 34638576082975) (lf 34638576082975)) (node (lf 1802448) (lf 9150485886046581620800) (lf 1802448) (lf 1802448))) (node (node (lf 117110136283269) (lf 3162407) (lf 6272640672762163413028) (lf 117110136283269)) (node (lf 96218744414351) (lf 1117005970372755534) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734412161093) (lf 7379562407478526738462) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282128667113555558440) (lf 6124949611188743929864) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 104464276209806) (lf 3408207) (lf 792724802472640550) (lf 104464276209806)) (node (lf 64325255864371) (lf 1116988373152940048) (lf 64325255864371) (lf 64325255864371)) (node (lf 100344827939109294114897932) (lf 7084333445201925619756) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960233) (lf 7674728314962298044424) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 11208351879) (lf 70926620893241) (lf 882782497342455820) (lf 11208351879)) (node (lf 57727649128457) (lf 107215269134352) (lf 114354578489400) (lf 57727649128457)) (node (lf 34638576115755) (lf 6715389545532692463640) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777877) (lf 9298113871936450363438) (lf 1777877) (lf 1777877))) (node (node (lf 113810124955787) (lf 70927023841345) (lf 6493992585651732906004) (lf 113810124955787)) (node (lf 97318390292621) (lf 1116999921515298860) (lf 97318390292621) (lf 97318390292621)) (node (lf 140200686117039) (lf 6420223629252828135454) (lf 140200686117039) (lf 140200686117039)) (node (lf 1990887) (lf 9372062987713613070400) (lf 1990887) (lf 1990887))) (node (node (lf 10268893319) (lf 3211569) (lf 765702105196740644) (lf 10268893319)) (node (lf 26941189365801) (lf 954846689523597328) (lf 26941189365801) (lf 26941189365801)) (node (lf 15503843527) (lf 1144001175227039774) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 7674485120582419595272) (lf 1925227) (lf 1925227))) (node (node (lf 352291) (lf 3391835) (lf 792726996664057898) (lf 352291)) (node (lf 64324987297813) (lf 927841584031383568) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071971074416656526) (lf 7379517379178834346028) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1990771) (lf 639588116658765836) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1138821) (lf 112434676557187076642734132) (lf 7231862344203410636812) (lf 1138821)) (node (lf 6641602578041397330052) (lf 3162479) (lf 1071950177185005610) (lf 6641602578041397330052)) (node (lf 93696104730989123407855654) (lf 109956263641104) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 7822320301741961707564) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 110512261243017) (lf 17114833147) (lf 8781713105571002810380) (lf 110512261243017)) (node (lf 58827831894059) (lf 900809545872900120) (lf 1044942872669356092) (lf 58827831894059)) (node (lf 4094124077) (lf 6715425574329711493144) (lf 4094124077) (lf 4094124077)) (node (lf 1810643) (lf 9371783759039157452854) (lf 1810643) (lf 1810643))) (node (node (lf 1140957193) (lf 3293455) (lf 9002803822876323872788) (lf 1140957193)) (node (lf 34637904994343) (lf 878307492936286266) (lf 34637904994343) (lf 34637904994343)) (node (lf 70922862583869) (lf 6641611579735509680158) (lf 70922862583869) (lf 70922862583869)) (node (lf 6778560549) (lf 76971384471564) (lf 6778560549) (lf 6778560549))) (node (node (lf 118757524668552) (lf 3506491) (lf 1071946878650089508) (lf 118757524668552)) (node (lf 12953460909) (lf 864783491727163408) (lf 12953460909) (lf 12953460909)) (node (lf 128107132035269) (lf 9371720700947792756776) (lf 128107132035269) (lf 128107132035269)) (node (lf 110016824868412175078228012) (lf 6494019600652427411464) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 2483101701) (lf 9298276040563618513108) (lf 765688906493804556) (lf 2483101701)) (node (lf 100617059360903) (lf 3539321) (lf 1062946276330897456) (lf 100617059360903)) (node (lf 31339772813353) (lf 1135023662652096528) (lf 31339772813353) (lf 31339772813353)) (node (lf 778329) (lf 9298276000423524368428) (lf 778329) (lf 778329))) (node (node (lf 11476787339) (lf 114852675792889672658419804) (lf 792711603501269006) (lf 11476787339)) (node (lf 8633913991695816810658) (lf 819744752982736926) (lf 130850474541116) (lf 8633913991695816810658)) (node (lf 35738356244527) (lf 7084387477402337886232) (lf 35738356244527) (lf 35738356244527)) (node (lf 761933) (lf 9150449853951027707962) (lf 761933) (lf 761933))) (node (node (lf 7748434236364146507923) (lf 3359007) (lf 1071938082557100052) (lf 7748434236364146507923)) (node (lf 91277957943850287122137102) (lf 1135012670153392192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12953567408) (lf 9371756724247253647390) (lf 12953567408) (lf 12953567408)) (node (lf 16040927463) (lf 116009483075620) (lf 16040927463) (lf 16040927463))) (node (node (lf 499725) (lf 3375433) (lf 8707908128071660404772) (lf 499725)) (node (lf 102816619585683) (lf 954857684640038928) (lf 102816619585683) (lf 102816619585683)) (node (lf 1053955576127045770) (lf 7600923341861002149928) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114718443) (lf 74775381082120) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 13221666949) (lf 16577880247) (lf 792710508821479436) (lf 13221666949)) (node (lf 57727649128487) (lf 3178881) (lf 855781789896507442) (lf 57727649128487)) (node (lf 66524816023593) (lf 9297870665461944008728) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023635) (lf 9371783754641110941742) (lf 2023635) (lf 2023635))) (node (node (lf 94567463469188) (lf 115457138711704186634747998) (lf 1098956382189092878) (lf 94567463469188)) (node (lf 26941055082509) (lf 878296496611885096) (lf 1099008060041363564) (lf 26941055082509)) (node (lf 69823216672815) (lf 954846689524023320) (lf 69823216672815) (lf 69823216672815)) (node (lf 942181) (lf 954868679756578880) (lf 942181) (lf 942181))) (node (node (lf 7822230218758660702340) (lf 3309863) (lf 7674593222366639472676) (lf 7822230218758660702340)) (node (lf 131403384971407) (lf 1144052856904466556) (lf 131403384971407) (lf 131403384971407)) (node (lf 1026937276696404162) (lf 9150449838557864919070) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16712016103) (lf 630578718380752904) (lf 16712016103) (lf 16712016103))) (node (node (lf 253969) (lf 3211601) (lf 1044926379994841126) (lf 253969)) (node (lf 29140480991253) (lf 837768490630152208) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028197523471) (lf 7822203208151649861676) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040927409) (lf 8781587002582412951560) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 7305658333200028598407) (lf 113643749955258445950812216) (lf 1071933684510588940) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 113262784528400) (lf 134148203708472) (lf 128104447402149)) (node (lf 105015911276715) (lf 774702703892070424) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777865) (lf 9150404814656219037748) (lf 1777865) (lf 1777865))) (node (node (lf 783713206178758790) (lf 3162371) (lf 7231862348601457147924) (lf 783713206178758790)) (node (lf 130303739125901) (lf 927848737299611694) (lf 130303739125901) (lf 130303739125901)) (node (lf 140200551866551) (lf 756691603917439006) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925315) (lf 9298276015816687157320) (lf 1925315) (lf 1925315))) (node (node (lf 12282224791) (lf 3162419) (lf 7231916400593078714404) (lf 12282224791)) (node (lf 26941189333009) (lf 756691601501437968) (lf 26941189333009) (lf 26941189333009)) (node (lf 57729259987013) (lf 9150539910550412492830) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266859) (lf 7674512142180183867400) (lf 8255266859) (lf 8255266859))) (node (node (lf 1400995) (lf 3539291) (lf 8560081977201117233194) (lf 1400995)) (node (lf 99517816152213) (lf 1144014369366392848) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523156041) (lf 9150404810258172526636) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577896691) (lf 8707502790911056789516) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1138823) (lf 139104664576213) (lf 8781388846397831544844) (lf 1138823)) (node (lf 8412526040113556504708) (lf 3342703) (lf 8707718980185845383210) (lf 8412526040113556504708)) (node (lf 105015642841255) (lf 1135017065582231568) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974708232082422267924) (lf 927836086473424940) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 900812294652502150) (lf 17114816755) (lf 666610814203101198) (lf 900812294652502150)) (node (lf 90068884478223274941366282) (lf 927831143637172248) (lf 107760730013756) (lf 90068884478223274941366282)) (node (lf 4362575925) (lf 810731500911099928) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 7822284278442500816950) (lf 1728715) (lf 1728715))) (node (node (lf 5435957261) (lf 3277077) (lf 9002812830075578630164) (lf 5435957261)) (node (lf 61027123601455) (lf 954870335869190202) (lf 61027123601455) (lf 61027123601455)) (node (lf 4362592305) (lf 7822203200455068467230) (lf 4362592305) (lf 4362592305)) (node (lf 15638241445) (lf 1044951121422778380) (lf 15638241445) (lf 15638241445))) (node (node (lf 3959676955) (lf 3244349) (lf 882795691481989156) (lf 3959676955)) (node (lf 32439284441139) (lf 954855485616750608) (lf 32439284441139) (lf 32439284441139)) (node (lf 128107132035209) (lf 9150368779262130241576) (lf 128107132035209) (lf 128107132035209)) (node (lf 16980484325) (lf 7674611221371986198536) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 4630618117) (lf 9298262528114529304756) (lf 8560054939110678544396) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 3391869) (lf 1044931877553012784) (lf 6715398561535624495238)) (node (lf 35737953558553) (lf 1144052852273938448) (lf 35737953558553) (lf 35737953558553)) (node (lf 680007) (lf 6862999539014284247086) (lf 680007) (lf 680007))) (node (node (lf 1155085) (lf 114852675792886373586534460) (lf 801718803024461838) (lf 1155085)) (node (lf 1417261) (lf 878307491057238046) (lf 8707746012778725933118) (lf 1417261)) (node (lf 35738356211743) (lf 9297996766251510611992) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980353237) (lf 954865381221695546) (lf 16980353237) (lf 16980353237))) (node (node (lf 46732801155093) (lf 3522847) (lf 7674728321559367811092) (lf 46732801155093)) (node (lf 131403519221931) (lf 927851487487967304) (lf 131403519221931) (lf 131403519221931)) (node (lf 12953567408) (lf 9150404802561591132190) (lf 12953567408) (lf 12953567408)) (node (lf 16040911047) (lf 129749620514876) (lf 16040911047) (lf 16040911047))) (node (node (lf 4228112399) (lf 3244363) (lf 8781713118765142343716) (lf 4228112399)) (node (lf 8929061901273753084066) (lf 810743593928343568) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 59928820162629) (lf 9371810772940340330536) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911055) (lf 1044909887320457224) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1006706695) (lf 9372063017957968363702) (lf 882782497342423052) (lf 1006706695)) (node (lf 31339370061861) (lf 107212987154448) (lf 1098976173398392882) (lf 31339370061861)) (node (lf 94300641436780481776877608) (lf 6641584554839210524696) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1108004269683425430) (lf 7822284274044454305838) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 43432789811215) (lf 115457101795695841518534718) (lf 9002866869972572291086) (lf 43432789811215)) (node (lf 59926672416781) (lf 878304193461829676) (lf 59926672416781) (lf 59926672416781)) (node (lf 106115691405495) (lf 9150512885654113337368) (lf 106115691405495) (lf 106115691405495)) (node (lf 942147) (lf 7822347334334842257472) (lf 942147) (lf 942147))) (node (node (lf 2080579607) (lf 3244331) (lf 6567806592340562624548) (lf 2080579607)) (node (lf 131404458745999) (lf 783709901133381648) (lf 131404458745999) (lf 131404458745999)) (node (lf 1026937276495052932) (lf 7600959365160463040542) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241481) (lf 7674476113383164837896) (lf 15638241481) (lf 15638241481))) (node (node (lf 4362330129) (lf 3424597) (lf 1062940778772791334) (lf 4362330129)) (node (lf 33538930286613) (lf 927840484519739408) (lf 33538930286613) (lf 33538930286613)) (node (lf 100949364644900102929432590) (lf 6862999537914772619308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906513073) (lf 1044909888931430408) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 40134926016521) (lf 136905775554793) (lf 8707718963693170966540) (lf 40134926016521)) (node (lf 97318121808009) (lf 136347495456784) (lf 936856480001851448) (lf 97318121808009)) (node (lf 138001260109995) (lf 9297933715856727310360) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564270233) (lf 7379562419573154644020) (lf 14564270233) (lf 14564270233))) (node (node (lf 927837191354310790) (lf 3227907) (lf 738671711339446292) (lf 927837191354310790)) (node (lf 130303739076749) (lf 864790095440904244) (lf 130303739076749) (lf 130303739076749)) (node (lf 105015642808479) (lf 6420241643651337650206) (lf 105015642808479) (lf 105015642808479)) (node (lf 1597603) (lf 1144030862041055308) (lf 1597603) (lf 1597603))) (node (node (lf 31337759301653) (lf 3424565) (lf 8781442902787499622436) (lf 31337759301653)) (node (lf 91880723694654925561987088) (lf 819741997224149008) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 44535120437257) (lf 9372062969021915398174) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 6493992579054663139336) (lf 15906726091) (lf 15906726091))) (node (node (lf 88253503491431971867082756) (lf 3228003) (lf 792727001495896106) (lf 88253503491431971867082756)) (node (lf 99517749035156) (lf 927843783054671888) (lf 99517749035156) (lf 99517749035156)) (node (lf 12396576851988690042896) (lf 7379535393577343860780) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16846315699) (lf 666609714691473420) (lf 16846315699) (lf 16846315699)))))) (node (node (node (node (node (lf 155653) (lf 68727597867061) (lf 6125057699778824273932) (lf 155653)) (node (lf 99517413531813) (lf 3260777) (lf 1044928579018096682) (lf 99517413531813)) (node (lf 1499191) (lf 900825483422728208) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 7600923344060025405484) (lf 696403) (lf 696403))) (node (node (lf 79791760605869320014209030) (lf 136905708339416) (lf 8707800028486463782924) (lf 79791760605869320014209030)) (node (lf 1044931881915957412) (lf 139651063988240) (lf 1099008059235991608) (lf 1044931881915957412)) (node (lf 1126002723126591642) (lf 7379481339386699038744) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 680011) (lf 9298023803242437673012) (lf 680011) (lf 680011))) (node (node (lf 44531361898509) (lf 3178761) (lf 7010528441314304147476) (lf 44531361898509)) (node (lf 1062944631225090188) (lf 864791194952532022) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9371810785588751548590) (lf 7379472335485979164702) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7047258181) (lf 950336496316022792) (lf 7047258181) (lf 7047258181))) (node (node (lf 3825410057) (lf 3424567) (lf 9002812838871671652388) (lf 3825410057)) (node (lf 106114751783085) (lf 954849988058529808) (lf 106114751783085) (lf 106114751783085)) (node (lf 99135754491495030974873608) (lf 6862963506918730334248) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16846250155) (lf 8707601867903835865096) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 1335435) (lf 139104933028021) (lf 7231871351402665394188) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 3228021) (lf 1098971776157646890) (lf 88859811084653856798556166)) (node (lf 855784546461073558) (lf 138546787221520) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134704470204565) (lf 7822347323339725979692) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 5033271307) (lf 9372081034555501134010) (lf 6272640660667535507470) (lf 5033271307)) (node (lf 129204361732267) (lf 1144021517937393688) (lf 1062977062656868412) (lf 129204361732267)) (node (lf 4094074925) (lf 9371756720948718764056) (lf 4094074925) (lf 4094074925)) (node (lf 2056347) (lf 9371900852629469298742) (lf 2056347) (lf 2056347))) (node (node (lf 5436219409) (lf 3522841) (lf 1098959680723943444) (lf 5436219409)) (node (lf 34637770743823) (lf 900827140743299136) (lf 34637770743823) (lf 34637770743823)) (node (lf 70922862567481) (lf 7084360459103108497438) (lf 70922862567481) (lf 70922862567481)) (node (lf 16443547813) (lf 76974404657164) (lf 16443547813) (lf 16443547813))) (node (node (lf 12550627467) (lf 3350935) (lf 1098968476816998436) (lf 12550627467)) (node (lf 92487031319406406334308386) (lf 810742494416699408) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8560262142083443769480) (lf 7084369471799921393704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 792708309798223880) (lf 1957999) (lf 1957999)))) (node (node (node (lf 10000343173) (lf 8523800631) (lf 792710503989641228) (lf 10000343173)) (node (lf 1384489) (lf 3359103) (lf 8560172052492199690288) (lf 1384489)) (node (lf 35737953542185) (lf 6715326495137909162008) (lf 35737953542185) (lf 35737953542185)) (node (lf 974871) (lf 7084369475098456277038) (lf 974871) (lf 974871))) (node (node (lf 42334217707533) (lf 139105000128732) (lf 1062927584633225230) (lf 42334217707533)) (node (lf 33538124898341) (lf 1116999920575774750) (lf 1062957272789778500) (lf 33538124898341)) (node (lf 34638576148527) (lf 7822284261949826400280) (lf 34638576148527) (lf 34638576148527)) (node (lf 14765719760) (lf 900825483691229248) (lf 14765719760) (lf 14765719760))) (node (node (lf 99516071190661) (lf 3260709) (lf 9003056024455457079316) (lf 99516071190661)) (node (lf 131404458762415) (lf 136352529055820) (lf 131404458762415) (lf 131404458762415)) (node (lf 1630403) (lf 9150422816960100646942) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 5239505895649074839560) (lf 1908841) (lf 1908841))) (node (node (lf 105014031999119) (lf 3490125) (lf 765703200144965670) (lf 105014031999119)) (node (lf 33538930286643) (lf 95662612267024) (lf 33538930286643) (lf 33538930286643)) (node (lf 100344237589254090412032012) (lf 6641611587432091074604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773485231) (lf 7231979435594699227144) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 11208302727) (lf 70926621122617) (lf 1098955282677432332) (lf 11208302727)) (node (lf 57727112224777) (lf 105557411520528) (lf 1062947377185128498) (lf 57727112224777)) (node (lf 34638710399027) (lf 9297915701458217795608) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 9150512897748741242926) (lf 8120901705) (lf 8120901705))) (node (node (lf 81605370723245044590043146) (lf 140204243271870) (lf 8707908115977032499214) (lf 81605370723245044590043146)) (node (lf 90673421238059478307651596) (lf 1116987273641295907) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 106115691372703) (lf 9372062965723380514840) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876163) (lf 9298113881832055013440) (lf 1876163) (lf 1876163))) (node (node (lf 84022336846697872777953286) (lf 3522861) (lf 8560054952304818077732) (lf 84022336846697872777953286)) (node (lf 8781505959783715618958) (lf 900803493189845008) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893181639) (lf 954849988058906654) (lf 13893181639) (lf 13893181639)) (node (lf 15638012073) (lf 6493893499862860808200) (lf 15638012073) (lf 15638012073))) (node (node (lf 1297071879068254224) (lf 3424599) (lf 8560226090190170095654) (lf 1297071879068254224)) (node (lf 33538661720085) (lf 837769590141796368) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405532684431) (lf 9297969755648862617644) (lf 131405532684431) (lf 131405532684431)) (node (lf 130857723101360) (lf 6124958620587021942796) (lf 130857723101360) (lf 130857723101360))))) (node (node (node (node (lf 155659) (lf 112434676557187077582389300) (lf 738667308461096972) (lf 155659)) (node (lf 125906229469349) (lf 3195245) (lf 936842186350624810) (lf 125906229469349)) (node (lf 34638441930791) (lf 1116998268757737488) (lf 34638441930791) (lf 34638441930791)) (node (lf 1990867) (lf 9371810775139363586092) (lf 1990867) (lf 1990867))) (node (node (lf 92919001325701) (lf 8389615675) (lf 8707908114877520871436) (lf 92919001325701)) (node (lf 1044931881915941000) (lf 878301993096364056) (lf 1098982770468175932) (lf 1044931881915941000)) (node (lf 33539064504365) (lf 9150368770466037219352) (lf 33539064504365) (lf 33539064504365)) (node (lf 614427) (lf 9372080995515052818484) (lf 614427) (lf 614427))) (node (node (lf 3288473615) (lf 3326217) (lf 792714902304587796) (lf 3288473615)) (node (lf 34637904994347) (lf 1135014320695902262) (lf 34637904994347) (lf 34637904994347)) (node (lf 9371806279240076607646) (lf 9150359766565317345310) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7315693605) (lf 950349690724188172) (lf 7315693605) (lf 7315693605))) (node (node (lf 118757524684948) (lf 3359035) (lf 936838887815708708) (lf 118757524684948)) (node (lf 12953460911) (lf 774711497837576208) (lf 12953460911) (lf 12953460911)) (node (lf 128107132035271) (lf 7822194198753371848744) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792233005) (lf 7674593206973476683784) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 7158066364012550996100) (lf 139104664461493) (lf 6494019602851450667020) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 3408249) (lf 8560090987698906873904) (lf 96218610196615)) (node (lf 1107989974220062870) (lf 1135020364117164048) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9002984002601856041108) (lf 9150539918246993887276) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 11476770955) (lf 70926889558077) (lf 765690006005432334) (lf 11476770955)) (node (lf 129205167055019) (lf 878297595452440606) (lf 1071986461069115452) (lf 129205167055019)) (node (lf 95509714830349899919687724) (lf 9150404799263056248856) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8389369941) (lf 864793388137316410) (lf 8389369941) (lf 8389369941))) (node (node (lf 10403094675) (lf 3473693) (lf 936830091722719252) (lf 10403094675)) (node (lf 61027123585063) (lf 927848738507571264) (lf 61027123585063) (lf 61027123585063)) (node (lf 70922862534705) (lf 7822230222052832739358) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449944167) (lf 78073916186638) (lf 7449944167) (lf 7449944167))) (node (node (lf 4093861909) (lf 3195205) (lf 882795695508586532) (lf 4093861909)) (node (lf 133602945179827) (lf 900814488306286608) (lf 133602945179827) (lf 133602945179827)) (node (lf 99740291179273090748661770) (lf 7084387486198430908456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 936823494652919816) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 11074117765) (lf 16712130791) (lf 8560081960708442816524) (lf 11074117765)) (node (lf 57727112241189) (lf 3473791) (lf 97860561862706) (lf 57727112241189)) (node (lf 66524279119913) (lf 7600770210677578252312) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023641) (lf 837765193303277614) (lf 2023641) (lf 2023641))) (node (node (lf 9463480452) (lf 2089087) (lf 1044913185855340558) (lf 9463480452)) (node (lf 59927477723179) (lf 1144001175226966046) (lf 1098992666878574672) (lf 59927477723179)) (node (lf 69823216705583) (lf 7822320290746845429784) (lf 69823216705583) (lf 69823216705583)) (node (lf 1769680) (lf 9298059838636526469184) (lf 1769680) (lf 1769680))) (node (node (lf 810731505810817156) (lf 3211559) (lf 6494001601647080685604) (lf 810731505810817156)) (node (lf 131403384971431) (lf 1135020368882270286) (lf 131403384971431) (lf 131403384971431)) (node (lf 55531042054213) (lf 864777994974527518) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807751456828358694338600) (lf 6272523563778688778248) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 104464276177038) (lf 3440975) (lf 801731996895559718) (lf 104464276177038)) (node (lf 33538661834789) (lf 1135002771930857488) (lf 33538661834789) (lf 33538661834789)) (node (lf 1695823) (lf 7379481350381815316524) (lf 1695823) (lf 1695823)) (node (lf 16040960209) (lf 8707745983091911983112) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 13355835527) (lf 66527500640313) (lf 936825693676208140) (lf 13355835527)) (node (lf 57728185999369) (lf 109964249595920) (lf 127550328635448) (lf 57728185999369)) (node (lf 94905178124558541550665754) (lf 6862963498122637312024) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 9371900848231422787630) (lf 14564368585) (lf 14564368585))) (node (node (lf 96217938911367) (lf 70927023808577) (lf 6567779561946705330196) (lf 96217938911367)) (node (lf 130304007577771) (lf 810743601377476654) (lf 130304007577771) (lf 130304007577771)) (node (lf 140200686117023) (lf 6641584558137745408030) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892547) (lf 9372081002112122585152) (lf 1892547) (lf 1892547))) (node (node (lf 12282175639) (lf 3244337) (lf 6567833613938326896676) (lf 12282175639)) (node (lf 35737416622125) (lf 1116976278524854288) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893165191) (lf 7822347315643144585246) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 8707502788712033533960) (lf 7449976939) (lf 7449976939))) (node (node (lf 417827) (lf 3440987) (lf 792726996932493354) (lf 417827)) (node (lf 93091568025198314593337380) (lf 954863182198259728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071971074416623758) (lf 819749695282135084) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852679219) (lf 639588116927201292) (lf 7852679219) (lf 7852679219))))) (node (node (node (node (lf 1204357) (lf 139104933028083) (lf 7674584201973245181964) (lf 1204357)) (node (lf 8412526040113757855906) (lf 3211631) (lf 1098971775351881770) (lf 8412526040113757855906)) (node (lf 93696104730989123407855638) (lf 927851479636181008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 9150485875051465343020) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 756688309476966532) (lf 16980599027) (lf 9003074034455920082956) (lf 756688309476966532)) (node (lf 58827831861259) (lf 900827138058944536) (lf 1062957271447273532) (lf 58827831861259)) (node (lf 68723570860077) (lf 6862999526919656341528) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810635) (lf 7379562420672666271798) (lf 1810635) (lf 1810635))) (node (node (lf 26939175837705) (lf 3326223) (lf 801722101290909716) (lf 26939175837705)) (node (lf 26941189316623) (lf 900827140340645946) (lf 26941189316623) (lf 26941189316623)) (node (lf 35738356228145) (lf 6862972508620426952734) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906709733) (lf 116007872462860) (lf 15906709733) (lf 15906709733))) (node (node (lf 1269787) (lf 3522875) (lf 1098968476816965668) (lf 1269787)) (node (lf 12953460905) (lf 900812289282998288) (lf 12953460905) (lf 12953460905)) (node (lf 114912455598217) (lf 6715398561528040243240) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484331) (lf 765686707202113544) (lf 16980484331) (lf 16980484331)))) (node (node (node (lf 4630585349) (lf 9298276040563618513076) (lf 7010528436916257636364) (lf 4630585349)) (node (lf 127005875364007) (lf 3187075) (lf 96765613637680) (lf 127005875364007)) (node (lf 31339772813337) (lf 1144030862041055248) (lf 31339772813337) (lf 31339772813337)) (node (lf 729159) (lf 9372062976718496792620) (lf 729159) (lf 729159))) (node (node (lf 13624270987) (lf 114852675792889672658288700) (lf 792711603769704462) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 878301993499017246) (lf 134149009473596) (lf 8633859947400709554314)) (node (lf 35738356244511) (lf 7379535382582227583000) (lf 35738356244511) (lf 35738356244511)) (node (lf 1024093) (lf 9298023806540972556346) (lf 1024093) (lf 1024093))) (node (node (lf 1220629) (lf 3408159) (lf 1098959680723976212) (lf 1220629)) (node (lf 97318524510375) (lf 1135014321366990912) (lf 97318524510375) (lf 97318524510375)) (node (lf 12953567408) (lf 6863008537417445982238) (lf 12953567408) (lf 12953567408)) (node (lf 16577798375) (lf 116010288382000) (lf 16577798375) (lf 16577798375))) (node (node (lf 4093812749) (lf 3408201) (lf 8781695104366632828964) (lf 4093812749)) (node (lf 133603213631667) (lf 1116987273641295888) (lf 133603213631667) (lf 133603213631667)) (node (lf 59928551710789) (lf 7822284270745919422504) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 855758700152324104) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 13221798021) (lf 17114783975) (lf 801717703512834060) (lf 13221798021)) (node (lf 31338833174537) (lf 3211649) (lf 1044932977064640562) (lf 31338833174537)) (node (lf 66524816023577) (lf 9371657641756916432920) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023623) (lf 7379562416274619760686) (lf 2023623) (lf 2023623))) (node (node (lf 11543879812) (lf 115457138711704186634616894) (lf 78073915998222) (lf 11543879812)) (node (lf 59926672416805) (lf 810740302842593320) (lf 59926672416805) (lf 59926672416805)) (node (lf 69823216672799) (lf 1116976278525280280) (lf 69823216672799) (lf 69823216672799)) (node (lf 876647) (lf 1116998268757835840) (lf 876647) (lf 876647))) (node (node (lf 954862087049461892) (lf 3326247) (lf 8560036937906308562980) (lf 954862087049461892)) (node (lf 105015105872015) (lf 711652306021711888) (lf 105015105872015) (lf 105015105872015)) (node (lf 954873085387358340) (lf 9298023791147809767454) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257865) (lf 630578718649188360) (lf 15638257865) (lf 15638257865))) (node (node (lf 532511) (lf 3244369) (lf 1062940778772758566) (lf 532511)) (node (lf 64324987412517) (lf 864790088797028368) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929465414) (lf 9150368781461153497132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040730801) (lf 9002947931467330224136) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 1122313) (lf 113643491687329514818043960) (lf 1098955282677465100) (lf 1122313)) (node (lf 97318121824393) (lf 116559171977232) (lf 8590426168) (lf 97318121824393)) (node (lf 105015911211163) (lf 7600833261072361553944) (lf 105015911211163) (lf 105015911211163)) (node (lf 2040025) (lf 7084387492795500675124) (lf 2040025) (lf 2040025))) (node (node (lf 927828394254614662) (lf 3187075) (lf 7674584206371291693076) (lf 927828394254614662)) (node (lf 97318390243469) (lf 1135014320159031342) (lf 97318390243469) (lf 97318390243469)) (node (lf 105015911243935) (lf 7600815249972386922526) (lf 105015911243935) (lf 105015911243935)) (node (lf 1925283) (lf 954876376337989708) (lf 1925283) (lf 1925283))) (node (node (lf 12282159239) (lf 3195187) (lf 7674638258362913259556) (lf 12282159239)) (node (lf 35737416622097) (lf 774706000279355408) (lf 35737416622097) (lf 35737416622097)) (node (lf 40136939708425) (lf 9298113863140357341214) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 8707529810309797806088) (lf 7181262891) (lf 7181262891))) (node (node (lf 1466531) (lf 3318163) (lf 8707655929791062081578) (lf 1466531)) (node (lf 134702322573477) (lf 864793387331960848) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523155985) (lf 9297978762848117375020) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 639588121490604044) (lf 16846332147) (lf 16846332147))))) (node (node (node (node (lf 1204359) (lf 139104664576181) (lf 9002749775282748817420) (lf 1204359)) (node (lf 1368103) (lf 3482023) (lf 8707800044979138199594) (lf 1368103)) (node (lf 100617327796375) (lf 1144024264971190288) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 954857684640301100) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 900812294652502148) (lf 17114816747) (lf 6125057700878335901710) (lf 900812294652502148)) (node (lf 90068884532266470469812234) (lf 927848735823216664) (lf 1044949469739221052) (lf 90068884532266470469812234)) (node (lf 68723839311925) (lf 7600869289869380583448) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056403) (lf 9150449851752004452406) (lf 2056403) (lf 2056403))) (node (node (lf 44533509398541) (lf 3277079) (lf 801722106122747924) (lf 44533509398541)) (node (lf 61026184060943) (lf 1116999922454822970) (lf 61026184060943) (lf 61026184060943)) (node (lf 70922862583857) (lf 9150368773764572102686) (lf 70922862583857) (lf 70922862583857)) (node (lf 16443613413) (lf 1062926485121818636) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671579283) (lf 3277117) (lf 936838887815741476) (lf 10671579283)) (node (lf 63225610018867) (lf 1116985074618007568) (lf 63225610018867) (lf 63225610018867)) (node (lf 8560262142083443769540) (lf 9371729708147047514152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676909) (lf 792708304966385672) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 2483200005) (lf 9298276040562678857908) (lf 8707628891700623392780) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 3416479) (lf 1062946276330930224) (lf 8486322024707362447522)) (node (lf 66524816023607) (lf 6198817661073102192664) (lf 66524816023607) (lf 66524816023607)) (node (lf 974931) (lf 7084360467899201519662) (lf 974931) (lf 974931))) (node (node (lf 1140957195) (lf 139105067245805) (lf 8781451897892126474254) (lf 1140957195)) (node (lf 26941055131685) (lf 900827138461597726) (lf 8560226103384309628990) (lf 26941055131685)) (node (lf 69823350956087) (lf 9371783742546483036184) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 7822347331036307374138) (lf 778319) (lf 778319))) (node (node (lf 5704687637) (lf 3277089) (lf 8560172037099036901396) (lf 5704687637)) (node (lf 105015240155303) (lf 1135017070347386952) (lf 105015240155303) (lf 105015240155303)) (node (lf 1581232) (lf 9297978755151535980574) (lf 1581232) (lf 1581232)) (node (lf 16040911015) (lf 129756532932668) (lf 16040911015) (lf 16040911015))) (node (node (lf 86441664369572064459407374) (lf 3375437) (lf 9003074047650059616292) (lf 86441664369572064459407374)) (node (lf 8929043885775664726162) (lf 819750793317302288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388872717) (lf 7822320299542938452008) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 1062924286098374664) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2617319431) (lf 2039929) (lf 936825693676175372) (lf 2617319431)) (node (lf 26940786647049) (lf 98959536447504) (lf 97865125298226) (lf 26940786647049)) (node (lf 94300641436780481776877592) (lf 6715371531134182948888) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1777753) (lf 9150449847353957941294) (lf 1777753) (lf 1777753))) (node (node (lf 43433863553039) (lf 140204578824383) (lf 7674728318260832927758) (lf 43433863553039)) (node (lf 33538124849165) (lf 878307491996762156) (lf 33538124849165) (lf 33538124849165)) (node (lf 106115691405487) (lf 9150539907251877609496) (lf 106115691405487) (lf 106115691405487)) (node (lf 106994141370981130044981282) (lf 9150512907644345892928) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3691192343) (lf 3260715) (lf 765702100364902436) (lf 3691192343)) (node (lf 7010555477762724118670) (lf 810731499300257808) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1630279) (lf 7822320294045380313118) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 8559919828922833928200) (lf 15638241449) (lf 15638241449))) (node (node (lf 204817) (lf 3473749) (lf 1071947978161750054) (lf 204817)) (node (lf 64325524332597) (lf 954862082686615568) (lf 64325524332597) (lf 64325524332597)) (node (lf 100949364644899552838074382) (lf 7084360466799689891884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15638077617) (lf 9003074032256896827400) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 40134926082057) (lf 1121531563521933528) (lf 7674728317161321299980) (lf 40134926082057)) (node (lf 128104984289445) (lf 136352529055760) (lf 1062957271447273528) (lf 128104984289445)) (node (lf 855786745484361882) (lf 9371720692151699734552) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711884953) (lf 864790089602433076) (lf 16711884953) (lf 16711884953))) (node (node (lf 7600842271574514024582) (lf 3252619) (lf 747678906030800916) (lf 7600842271574514024582)) (node (lf 792728653582860428) (lf 927848737702264884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 140200551833775) (lf 6641602572536254922782) (lf 140200551833775) (lf 140200551833775)) (node (lf 8929278100447367282850) (lf 1135043453861691468) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1677910025) (lf 3506485) (lf 9002803831672416895012) (lf 1677910025)) (node (lf 11215908654132681343016) (lf 837756396002066448) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 57729259970569) (lf 9372080983420424912926) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 738665109437841416) (lf 15906726059) (lf 15906726059))) (node (node (lf 88255274414894044227608610) (lf 3342691) (lf 801734196187250730) (lf 88255274414894044227608610)) (node (lf 134152566751396) (lf 954865381221548048) (lf 134152566751396) (lf 134152566751396)) (node (lf 14027448521) (lf 837764093791649836) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 7231790286609372577804) (lf 9224480056519836713138) (lf 9224480056519836713138)))))) (node (node (node (node (node (lf 90119) (lf 66528305913909) (lf 6272631652368769122316) (lf 90119)) (node (lf 95119098552453) (lf 3309929) (lf 1062942977796014122) (lf 95119098552453)) (node (lf 34638441930803) (lf 105558217064464) (lf 34638441930803) (lf 34638441930803)) (node (lf 942163) (lf 7822284272944942678060) (lf 942163) (lf 942163))) (node (node (lf 79791760605869320014209028) (lf 136905574121688) (lf 8781587004781436207116) (lf 79791760605869320014209028)) (node (lf 8560081976655523119240) (lf 878288798956634136) (lf 129750962896952) (lf 8560081976655523119240)) (node (lf 9224227823600260169882) (lf 783709903146827800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007699) (lf 9371810779537410097204) (lf 1007699) (lf 1007699))) (node (node (lf 1140973577) (lf 3211529) (lf 7231889370199221420052) (lf 1140973577)) (node (lf 1062946280693858444) (lf 878307492667850806) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9371810785588751548574) (lf 774706002426953758) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7047258149) (lf 950356287525617672) (lf 7047258149) (lf 7047258149))) (node (node (lf 84628054252196339615170568) (lf 3178809) (lf 801730902215770148) (lf 84628054252196339615170568)) (node (lf 11879702701) (lf 1116979577059786768) (lf 11879702701) (lf 11879702701)) (node (lf 99135754527527676485877768) (lf 7084324435803647606824) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 738665114269679624) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 1597579) (lf 136905641205941) (lf 7674593209172499939340) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 3277173) (lf 801737494453698608) (lf 88859811120682653817520134)) (node (lf 1107989974220161190) (lf 139646433067024) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002018649834406084) (lf 9150512896649229615148) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 2885804043) (lf 2072701) (lf 747675607495917582) (lf 2885804043)) (node (lf 102815948431499) (lf 878294296917508126) (lf 1071984262045827132) (lf 102815948431499)) (node (lf 68723570810925) (lf 7084369463003828371480) (lf 68723570810925) (lf 68723570810925)) (node (lf 1126020867216195738) (lf 9298276005921082507318) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 82209907429028706310520840) (lf 3375389) (lf 81372450848788) (lf 82209907429028706310520840)) (node (lf 61027123585067) (lf 105564055633984) (lf 61027123585067) (lf 61027123585067)) (node (lf 4362575921) (lf 7379508364282998194206) (lf 4362575921) (lf 4362575921)) (node (lf 15369543845) (lf 78070896099342) (lf 15369543845) (lf 15369543845))) (node (node (lf 837756402512576650) (lf 3440961) (lf 90168543903780) (lf 837756402512576650)) (node (lf 92487031301390908245950482) (lf 819749693805658128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8560262142083443753096) (lf 7600878305864728363048) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438094895) (lf 801715504489578504) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 11074084997) (lf 7986798647) (lf 792710504258076684) (lf 11074084997)) (node (lf 26940786663461) (lf 3383707) (lf 8707908134668730171440) (lf 26940786663461)) (node (lf 35737953542169) (lf 6862900447727854010392) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038938879508502) (lf 9371765740242601426990) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 5167751181) (lf 139105000063196) (lf 1071934784022183950) (lf 5167751181)) (node (lf 24741897609229) (lf 1134996726899245086) (lf 1098986069808808004) (lf 24741897609229)) (node (lf 34638576148511) (lf 9150449835259330035736) (lf 34638576148511) (lf 34638576148511)) (node (lf 14765719760) (lf 7600959383852160712768) (lf 14765719760) (lf 14765719760))) (node (node (lf 117108257235077) (lf 3309861) (lf 1062930884510711828) (lf 117108257235077)) (node (lf 131403519221903) (lf 139651063988300) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663171) (lf 9297996769550045495326) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 5460866824533992112136) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87421510402190) (lf 3539277) (lf 8560054953404329705510) (lf 87421510402190)) (node (lf 31339638579237) (lf 927837185984806928) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344827885064449117683724) (lf 6715398563727063498796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773452463) (lf 7674701293364533772296) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 13355786375) (lf 66528306077753) (lf 76974404337676) (lf 13355786375)) (node (lf 31339370061833) (lf 105564055535632) (lf 104457765879864) (lf 31339370061833)) (node (lf 34638710399019) (lf 6420241640352802766872) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 9298086850338686091310) (lf 5973286937) (lf 5973286937))) (node (node (lf 81605370723245044590043142) (lf 1148555360443678910) (lf 9003056021156922195982) (lf 81605370723245044590043142)) (node (lf 90673421238057828838834188) (lf 1116987276527599660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 140200686117047) (lf 9372080980121890029592) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876131) (lf 9371900858127027437632) (lf 1876131) (lf 1876131))) (node (node (lf 10268893331) (lf 3457327) (lf 8707628904894762926116) (lf 10268893331)) (node (lf 8781505959233624260750) (lf 83567984181264) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15503794375) (lf 1116979577060163614) (lf 15503794375) (lf 15503794375)) (node (lf 136904835670185) (lf 639585917635510280) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 303139) (lf 3490135) (lf 1062940780115361830) (lf 303139)) (node (lf 64325524299813) (lf 864791188308672528) (lf 64325524299813) (lf 64325524299813)) (node (lf 1071971074416656582) (lf 6863008545114027376684) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 130857454665904) (lf 6272532573176966791180) (lf 130857454665904) (lf 130857454665904))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112434528969722038816768052) (lf 738667308729532428) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 3244397) (lf 1044928579018129450) (lf 99517413499013)) (node (lf 34638307680295) (lf 1135012667535654928) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 900814488574951468) (lf 1728659) (lf 1728659))) (node (node (lf 110511187370117) (lf 8523833403) (lf 9003056020057410568204) (lf 110511187370117)) (node (lf 1400875) (lf 878304192119652376) (lf 104462195081276) (lf 1400875)) (node (lf 4094124085) (lf 9297942723055982067736) (lf 4094124085) (lf 4094124085)) (node (lf 1007643) (lf 7084387493895012302902) (lf 1007643) (lf 1007643))) (node (node (lf 5435957263) (lf 3293453) (lf 7231916391796985692180) (lf 5435957263)) (node (lf 26941189349391) (lf 1144021519950659638) (lf 26941189349391) (lf 26941189349391)) (node (lf 1581121) (lf 9297933719155262193694) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 950356287794053132) (lf 7852564549) (lf 7852564549))) (node (node (lf 972861642219094152) (lf 3391803) (lf 1044925280483213348) (lf 972861642219094152)) (node (lf 106114751766697) (lf 783718697226534928) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912455614601) (lf 9150359772062875484200) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788191944845590572) (lf 8560036922513145774088) (lf 13429788191944845590572) (lf 13429788191944845590572)))) (node (node (node (lf 1089541) (lf 139104664330421) (lf 6567806579146423091212) (lf 1089541)) (node (lf 127005338443943) (lf 3424633) (lf 96761050234928) (lf 127005338443943)) (node (lf 9076653868811560468630) (lf 1144027563506122768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 9298113870836938735660) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 13624254603) (lf 70926889492541) (lf 8560054940210190172174) (lf 13624254603)) (node (lf 129205167022219) (lf 810737553727979550) (lf 1099008059235991612) (lf 129205167022219)) (node (lf 1564735) (lf 9297978751853001097240) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 7600923351756606799930) (lf 761941) (lf 761941))) (node (node (lf 12013707411) (lf 3490077) (lf 1044916484390223892) (lf 12013707411)) (node (lf 61026049777679) (lf 954870336271843392) (lf 61026049777679) (lf 61026049777679)) (node (lf 8657575993) (lf 9150395795362336374814) (lf 8657575993) (lf 8657575993)) (node (lf 7047274535) (lf 81369430982676) (lf 7047274535) (lf 7047274535))) (node (node (lf 172045) (lf 3227973) (lf 8560226089090658467876) (lf 172045)) (node (lf 102816485367955) (lf 94563100622864) (lf 102816485367955) (lf 102816485367955)) (node (lf 15772278987) (lf 7379562412976084877352) (lf 15772278987) (lf 15772278987)) (node (lf 13503584176538449985582) (lf 1044909887320424456) (lf 13503584176538449985582) (lf 13503584176538449985582)))) (node (node (node (lf 13221601413) (lf 16712130743) (lf 8707655913298387664908) (lf 13221601413)) (node (lf 31339370061863) (lf 3506559) (lf 1098976173398360114) (lf 31339370061863)) (node (lf 66524279119897) (lf 7822131139562495524888) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777815) (lf 7822257252446690033710) (lf 1777815) (lf 1777815))) (node (node (lf 94567463469188) (lf 70927023792239) (lf 1062927584633257998) (lf 94567463469188)) (node (lf 59926403964941) (lf 1144021518340046878) (lf 9003074085033454960744) (lf 59926403964941)) (node (lf 69823216705567) (lf 9150485864056349065240) (lf 69823216705567) (lf 69823216705567)) (node (lf 843877) (lf 9371846814931498893376) (lf 843877) (lf 843877))) (node (node (lf 954846693886673028) (lf 3227943) (lf 747687701855387684) (lf 954846693886673028)) (node (lf 105015105904783) (lf 1144027568137027662) (lf 105015105904783) (lf 105015105904783)) (node (lf 97926681079912863791333380) (lf 7600923336363444011038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757367775272) (lf 6493884492663606050824) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 855771350710796430) (lf 3457359) (lf 801731997163995174) (lf 855771350710796430)) (node (lf 33538661834773) (lf 1144009971319816208) (lf 33538661834773) (lf 33538661834773)) (node (lf 61028331806735) (lf 783720898263105580) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960177) (lf 8560226073697495678984) (lf 16040960177) (lf 16040960177)))) (node (node (node (lf 11208417415) (lf 113643749955258445950943320) (lf 1044912086343712780) (lf 11208417415)) (node (lf 97318121824421) (lf 5100822544) (lf 129749620326456) (lf 97318121824421)) (node (lf 94905178124558541550600218) (lf 7084324427007554584600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885013) (lf 6863008549512073887796) (lf 16711885013) (lf 16711885013))) (node (node (lf 113810124955783) (lf 70926889590849) (lf 738671706507608084) (lf 113810124955783)) (node (lf 95119232770189) (lf 878300895061114926) (lf 95119232770189) (lf 95119232770189)) (node (lf 105015911309487) (lf 6715371534432717832222) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892515) (lf 954873077803089992) (lf 1892515) (lf 1892515))) (node (node (lf 10671546515) (lf 3309873) (lf 792723698129174564) (lf 10671546515)) (node (lf 26941189365777) (lf 1134990677302771728) (lf 26941189365777) (lf 26941189365777)) (node (lf 8486430125394151096454) (lf 9150512888952648220702) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 6272559592575707807752) (lf 7315742763) (lf 7315742763))) (node (node (lf 1351843) (lf 3473755) (lf 7231916403891613597738) (lf 1351843)) (node (lf 93091568025198314593337364) (lf 1116992771199516688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071970524325265550) (lf 7600878308063751618604) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986896947) (lf 7674485122781442850828) (lf 7986896947) (lf 7986896947))))) (node (node (node (node (lf 1335429) (lf 136905641320661) (lf 8560027917512914272268) (lf 1335429)) (node (lf 8412490009117514285188) (lf 3244399) (lf 93467078787114) (lf 8412490009117514285188)) (node (lf 93696104703966975552176150) (lf 954873077803057168) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 9298059827641410191404) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 900803497552822404) (lf 16980599019) (lf 1062926486464200716) (lf 900803497552822404)) (node (lf 90067113590792198824411146) (lf 89620398833688) (lf 1071964470836232252) (lf 90067113590792198824411146)) (node (lf 8389107771) (lf 7084360455804573614104) (lf 8389107771) (lf 8389107771)) (node (lf 2056413) (lf 864791189114060854) (lf 2056413) (lf 2056413))) (node (node (lf 44531361882121) (lf 3375377) (lf 801722101559345172) (lf 44531361882121)) (node (lf 61026184060967) (lf 107214866579514) (lf 61026184060967) (lf 61026184060967)) (node (lf 4362592313) (lf 7084333437505344225310) (lf 4362592313) (lf 4362592313)) (node (lf 16443580645) (lf 950367282910494732) (lf 16443580645) (lf 16443580645))) (node (node (lf 253979) (lf 3178813) (lf 90168543871012) (lf 253979)) (node (lf 864788446912544936) (lf 92364077334544) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 128106595131529) (lf 6862972514117985091624) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 765686707470549000) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 1409392645) (lf 9298276040563618382004) (lf 7231889365801174908940) (lf 1409392645)) (node (lf 127005338427527) (lf 3219847) (lf 882802288551755824) (lf 127005338427527)) (node (lf 66524279136309) (lf 1135043453861691408) (lf 66524279136309) (lf 66524279136309)) (node (lf 974937) (lf 9372080991117006307372) (lf 974937) (lf 974937))) (node (node (lf 11476885643) (lf 114852675792889672121417788) (lf 7674638246268285353998) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 878304192522305566) (lf 7674728344649111994430) (lf 8633913990596238000266)) (node (lf 69823350956091) (lf 7822257240352062128152) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810645) (lf 9371810782835944980538) (lf 1810645) (lf 1810645))) (node (node (lf 3556974613) (lf 3440927) (lf 81372450881556) (lf 3556974613)) (node (lf 105015240155307) (lf 1144019869408149568) (lf 105015240155307) (lf 105015240155307)) (node (lf 1581246) (lf 7084369466302363254814) (lf 1581246) (lf 1581246)) (node (lf 15638257863) (lf 116011227922492) (lf 15638257863) (lf 15638257863))) (node (node (lf 10478164998019837231116) (lf 3424585) (lf 9003056033251550101540) (lf 10478164998019837231116)) (node (lf 133603213598867) (lf 1135001672419213328) (lf 133603213598867) (lf 133603213598867)) (node (lf 42336231399437) (lf 9150449844055423057960) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 882780298319200264) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 7231862348606289805445) (lf 17114783927) (lf 76969840934924) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 89620398407696) (lf 1062947375842558002) (lf 57728185999399)) (node (lf 66524279021593) (lf 6346436649659320827928) (lf 66524279021593) (lf 66524279021593)) (node (lf 1630359) (lf 864786791067549742) (lf 1630359) (lf 1630359))) (node (node (lf 1171471) (lf 115457138711704186097745982) (lf 7674701296663068655630) (lf 1171471)) (node (lf 33538393350157) (lf 864783498371137576) (lf 33538393350157) (lf 33538393350157)) (node (lf 69823216607263) (lf 1143997876692156440) (lf 69823216607263) (lf 69823216607263)) (node (lf 942183) (lf 1135012667535753280) (lf 942183) (lf 942183))) (node (node (lf 954862087250813060) (lf 3162411) (lf 8707610890496253411364) (lf 954862087250813060)) (node (lf 131404458746023) (lf 756688302966505488) (lf 131404458746023) (lf 131404458746023)) (node (lf 1026930679425286276) (lf 9371810767442782191646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257833) (lf 7010393326728413020168) (lf 15638257833) (lf 15638257833))) (node (node (lf 2080579601) (lf 3375445) (lf 882796790993616934) (lf 2080579601)) (node (lf 64324987412501) (lf 900818886352863248) (lf 64324987412501) (lf 64324987412501)) (node (lf 100948774286038799349235726) (lf 9297942734051098345516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906709713) (lf 936823497874341896) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 22541666230281) (lf 113643749955258445145505848) (lf 76974404370444) (lf 22541666230281)) (node (lf 128104984289447) (lf 116561319460880) (lf 1062953972912341048) (lf 128104984289447)) (node (lf 138001528610987) (lf 7822194189957278826520) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777817) (lf 9297996781644673400884) (lf 1777817) (lf 1777817))) (node (node (lf 927837190347636870) (lf 3195139) (lf 8560027921910960783380) (lf 927837190347636870)) (node (lf 130304007577765) (lf 819754099167117364) (lf 130304007577765) (lf 130304007577765)) (node (lf 140200551866543) (lf 9150341752166807830558) (lf 140200551866543) (lf 140200551866543)) (node (lf 1990851) (lf 1117009263874179148) (lf 1990851) (lf 1990851))) (node (node (lf 1253401) (lf 3227955) (lf 8560081973902582349860) (lf 1253401)) (node (lf 26941055115281) (lf 783713199668314128) (lf 26941055115281) (lf 26941055115281)) (node (lf 57729259986953) (lf 9371900839435329765406) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 6125057697579801018376) (lf 16040960235) (lf 16040960235))) (node (node (lf 1351717) (lf 3514795) (lf 8781442906086034505770) (lf 1351717)) (node (lf 134702322573461) (lf 900822184887795728) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523123217) (lf 9371765739143089799212) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 6272559594774731063308) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1335431) (lf 134706483601589) (lf 738667313292935180) (lf 1335431)) (node (lf 30239724216359) (lf 3359091) (lf 8707908131370195288106) (lf 30239724216359)) (node (lf 135801968418983) (lf 113254932774928) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771141) (lf 1116987273641558060) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 1138699) (lf 17114816699) (lf 6493992582353198022670) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 954870333587488792) (lf 1062963868517138492) (lf 90068884532267569981440010)) (node (lf 4362575917) (lf 7822230218754297856024) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 9298023804341949300790) (lf 1728667) (lf 1728667))) (node (node (lf 3288473609) (lf 3375385) (lf 81367887446036) (lf 3288473609)) (node (lf 34637770743847) (lf 1135014320964337722) (lf 34637770743847) (lf 34637770743847)) (node (lf 8657575999) (lf 9297942726354516951070) (lf 8657575999) (lf 8657575999)) (node (lf 15906676933) (lf 1062926485121916940) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671579275) (lf 3162431) (lf 1044925280483246116) (lf 10671579275)) (node (lf 32439284424723) (lf 1134999473395925008) (lf 32439284424723) (lf 32439284424723)) (node (lf 7969930299079227113608) (lf 6715425583125804515368) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16980484269) (lf 792708305234821128) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 4630683653) (lf 2023543) (lf 8781415867995595816972) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 3441021) (lf 1071953475719888944) (lf 8486285992611741450374)) (node (lf 31339772715033) (lf 6346391613663047041048) (lf 31339772715033) (lf 31339772715033)) (node (lf 679959) (lf 7822230230848925761582) (lf 679959) (lf 679959))) (node (node (lf 1140957189) (lf 139104664527069) (lf 78069352562702) (lf 1140957189)) (node (lf 33538393350187) (lf 107212987531294) (lf 8781713133058793504830) (lf 33538393350187)) (node (lf 35738356146207) (lf 7379562404179991855128) (lf 35738356146207) (lf 35738356146207)) (node (lf 1040479) (lf 9298113878533520130106) (lf 1040479) (lf 1040479))) (node (node (lf 83418980840614172431630340) (lf 3178789) (lf 8781532965983954173972) (lf 83418980840614172431630340)) (node (lf 97318524477583) (lf 113262784528460) (lf 97318524477583) (lf 97318524477583)) (node (lf 565315) (lf 9371765731446508404766) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 129749620613180) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421577519247) (lf 3391821) (lf 1062939680603734052) (lf 87421577519247)) (node (lf 8929061900174174208146) (lf 837765192095219728) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 59928820162573) (lf 9150485872852442087464) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718415) (lf 1071931485487333384) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 2617368583) (lf 70926621139049) (lf 1044912086343680012) (lf 2617368583)) (node (lf 57727649128485) (lf 98966985670672) (lf 8707718984583891894322) (lf 57727649128485)) (node (lf 94300641405253634983526424) (lf 7084306412609045069848) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5973385289) (lf 9298023799943902789678) (lf 5973385289) (lf 5973385289))) (node (node (lf 43433863667727) (lf 140204511772910) (lf 8560172033800502018062) (lf 43433863667727)) (node (lf 59927477723173) (lf 94563100622883) (lf 59927477723173) (lf 59927477723173)) (node (lf 106115691405471) (lf 9298113859841822457880) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892581) (lf 9298086860234290741312) (lf 1892581) (lf 1892581))) (node (node (lf 2080563219) (lf 3309867) (lf 765702100633337892) (lf 2080563219)) (node (lf 8781505959783715651750) (lf 819738698689216528) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5302198343) (lf 9150485867354883948574) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899561) (lf 8707493781512778776584) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 532505) (lf 3490133) (lf 1098969576328626214) (lf 532505)) (node (lf 31339638464533) (lf 1116991671687872528) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858267791) (lf 810742496027377708) (lf 114912858267791) (lf 114912858267791)) (node (lf 130857723298000) (lf 1062924287440945160) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 79790579942186610048679940) (lf 136905708437736) (lf 8781532961585907662860) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 138549404860432) (lf 1062963868517138488) (lf 128104447385737)) (node (lf 1126004372998078634) (lf 6641611576436974796824) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778333) (lf 7600923348458071916596) (lf 778333) (lf 778333))) (node (node (lf 9346855575561) (lf 3285391) (lf 7231871355800711905300) (lf 9346855575561)) (node (lf 1062946280693907620) (lf 1135006073083625524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 140200551833759) (lf 6715389548831227346974) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 9298276019115222040654) (lf 1876069) (lf 1876069))) (node (node (lf 1677893641) (lf 3522869) (lf 792723702961012772) (lf 1677893641)) (node (lf 11215841098488869093392) (lf 864777994168942608) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 57729796874249) (lf 6420241649148895789096) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846282987) (lf 738665109706276872) (lf 16846282987) (lf 16846282987))) (node (node (lf 88255274378863047984037892) (lf 3178857) (lf 8707664936990316838954) (lf 88255274378863047984037892)) (node (lf 134152566751380) (lf 1116994970222805008) (lf 134152566751380) (lf 134152566751380)) (node (lf 14027448521) (lf 9150422824656682041388) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 7674512144379207122956) (lf 2007157) (lf 2007157)))))))
set_option maxRecDepth 524288 in
private def p39483 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f543928f8d13f23eb498e87d90f9e3f3c7e98257271e3e6c1919391a7220e2c1c68d86a723372c1ca8d7ea71f1f3c7e989f903de1df419b82b5002602cc10b8f6b072a0cbc6e553859f1a4b744fc81ef1f724e147e7827d0e36085c9c6c04d27014e167dc937d27094e2e2918c6ea70b3eb4433870304ae1cbc9c28748a713150c02a87270aad4e1e30886131f96150c02a87270ab14e167d688670e064b747b98a0111f2288c40986110c263f2c9c1c54300aa1c9c2ad5381a6ce3d6a9bfca3512ad4dee4328fd6a5bb27e40f7805125ba3f443908217043609f41e183f307f23f3c7dc8fa91faa1c0c9bd937d915a3f5a9bcc94d26d728dc4ba52dd80a227e47d681ef26d63d6c96e83c307e60fe47dc8fa91faa22c40f687ed0e124dec10b86df0dc21c6c7e78867101a288447a894b12e64de47c6937d074a118c2348f9b015a0ada9bec405080e08f419e8fc6a6f307b412b840926f14dee3f681ed26f63eb296ed36b1eb601444fc8fad03de086c10986ff0e361c941378fcf1f1a4b747cd8fd510ce0914065872f01523dac9bbd32726df252c47a89ff0e914b764fc81ef00a24b74109936b1eb602b41c582b4a6d74dac9b782e31f714dae9b58f9b00a227e47d683c307e60fe47dc8fa91faa0b8c45881ed0fda1c249bb935926f70914137827d1f1a3f3c2048867101a288447a894b12e64de62d3800980120e9a9bbcfd51f5227e47d681ef1f9617049bb821704de09f47c68fcf0812219c6f68e1f109e10ac3278882a6ef27e47d681ef0dbe1b8438d820d1f9e362c12b8f8d066a4dd611f937380360ad29b5c0a3059e4dbc9b58fb8a6df01444fc8fad03de086c39387251f963f542e0936f1f714dc6327842ca6df0f746ef49f983de0aec17b82f505d23f447dc8f5b1f361dbc051936913f23f2c393936f04320914137827d1f1a3eb47e7872f26b63dcc9b881550e02150c30886251faa22c41ee88671026288c47c8a010e9a15c42ab537183d604a40978fa908d2102414e895b14520f144bb83a2a6df0bdc7e88fb905ea3d6c1748f9b01460aec9b59366921f27d4487536d8d6e18aa9b5c3c30ede07ac1f983f91f5a3ea47ea84690e1222c43f6829d12ae256c47a88fd132e28844bb84ad101a10f41d249f985ea3d6c1748f9b01460bdc7e8876f03d63ee415d870b0b8227e499d8fa908d20a744ab88f514161e4c0da88b11ee60fe47ea533b87e64d9a4d7ca29135d27e617a8f5b00760bdc7e885c10e1614fc7dc82e91f364da4051876f03d60aec0f789f904321b8c3928fd511621e4c5058a0f11ea23f44ab89af053a154423184690c263ea499d8f7293f30bd47ad82f71fa2170438582e91f361dbc15d81ef04de09f47c68fcf0e5e27e447a8a0b0f2127e67e88f5b0e1614fc051876f03d63ee44ab89f9053a1b7423184690fd63ea41df812f26cd4da60289367836a3dca9b2c7f7077d4d8e19b82b0a6c301449afcf7326bb01349adcf5b036a3ee29acc1ef00aa1c9c10b535781463d6c04f8ae185ea1ea602680ca855f373c5708323065e3e6c7b582af01660ac2157c7831fa60ab46e782af1f1a0cb47e384731f524d543d48deca6ab10247d65353941e4d4651489428f53136c2788e0303aa341a157c7830f0e0ab46e79351055e3f4c3be8fd10ed61ba4570806b048608fc9a98fc706363e8413782771f023f3c386872d0f22282c1ca88f501ee380c50985cd09821ea29a9c4db1f723eb42918e02a6a33f4c7b585eb0662386c7e387a701be388c27c8d06a69f1c3401e8202a69b1e1c05c82b6a6973dcc9a4cfad268f0f6c7dc53458e4a4d0e3fb83bf002a086a9a0c21b0e4a4cfe7d6933d9faa0f747dc533b825e0efa99cc0b306d21d14570821b0dc21c8415a83530fc54cde47e89fb0db94cd618a831726673dac7e980b30f060ad2998c79112ae28d4505532f87720eec00a86e304354cb63968748a6573d6c7b58103175d4ca635b866b0d8d4c9e0f5805f06420892499ca4712654c96391855281f7191c49b8a3113c903e607c801b01f54c8e3fb83f510714c86229843d08aa317298fc44108ae329a98ecfb91fae14947d6531b97be30c44058c36a63301743978224a62f1fdc38b8832a62b02cc3be82b8934f28bc51889a6a6270afc2348dc8937328744dc53119f1a3e841858f9aa61f1824335865aa61b19d4364530b815a0bac065530988e60f0437882b8a60f1e1415a5305890a4c0e45188a10df94ba697481cf2603067c01645a78e5e089a2d0c5a70c96168297fc5430c4a1c8c2ad47818612036497f477f8f021dfc35352ff9882037462652fd8cf606423a8ca3d13b11d3e3a886cf0e9d4bee4ed8a3112553c8e2d585c49e233c4478a85251e454be644c92f78542120a97ac5fd25e715942f652f1913e238a977c6b70d7235d2976c7830571274e33e819083270664247846c8313064c327818888ff26b451b89d288fb11fc352847ca5d71cb43b887aca5d305bc0ce81ce8f430d6412147998f321e8437e52e783420722972c39b0829168e32a864d0126168a971c669088621ca33fc6050c6619fc30c4e73a5c639cc74e84351d054b8e6638cad08623282739c447087639ca970cf7303023eb296fc0ab015e1a9a96ec6f50dc2014410d52db83d60c9c2338298a5b304bc1de52d783ce07fa96ac04b0199) (ReplayFast.packedGroup 6 0x115c09f53b9a6963f547dc8fd111621c243b780371f4228363c7837d272e28329dbc0370e361fa29dac03703de085c38d87210fd14cc63b781eb01461704998534ba6963ee29ccc06b047d4e5e51b896aa6d30c2401b8fa103de0c5c18a935f9fa63dac05992eca6974d2c9af82ef1eb61c940f79369272e08629c6c7391f9d4da69b48f5aa6bf1c940f78215042e0fe49c6534b8e4a07bc9a58215042e0fe49af534ba6923e6c0f58725047200dc7d081ef26963ee41819399009a4b7410c895712b60fe41fa88f511fa3dcc7d68fa912d225dc29083a306fa101420482691f1a3f3c39c80cd00360902998d33105354e667cd8725006e07bc23483031f5201341fa8218a6970bec7ad8fb926964e5e1fc9366a6933e6c01b8fa126220c3c9a4806b1ed54d2e17d8f5b1f721c940f7936904314d267cd80371f4207bc1849311062208fc39e8fd2a68b00740aa534183de4d12997c1ef265d4cf613987e884733ee49da8239025e4d2a11cc2392682118c1e181ef27314ce651a894a84730f0c0f781eb03da3e6c7d493391f5a4cf41048fb907b60f747b98fd5025e4d943fb82a7055211cc23d847904714cf67d683c303de4d247b9805104361c9499e534ba72e3dca9a0d34126714cfe0f780550e4e086299cd33f078607bc392821900a24d2a995c8fd129d27f60f7821b0e4e3f2c3908fd1006e3e847ad85c126724caa480c6dd120227f29a0d341276b3ea49d9d3b31f5924f650c893ca7670f147dc46218c42189432d85a12763151403685e50e7615ba9cdc76f05314d069a48f7303de0f0c028939b2681188e3118fb8a7373eb49a48f73078607bc9cd92d90fee4cf29d7c297275b255c9d5c8f5275325a41be47798ef21dec353539ba7363e6c01b93a325ba255c47a89691f720aec9d3c245006e3e849d2c52106f94b7615d803725ba3e829d1cf9b1f424c44186841b1f8d4e8636d8fc6a7374d247b9812f078607bc7dc939b27334d949cc539b9f720824239847b08f20a9c154939b0fee4e629cfc37d273b252c51a8968a7373ee41e1823927333f54311c3dd1f5908e60f792d9025e014478582390a8e1a9c311815484731bf401682390dfa00b442c817508594e5e1ed8faca70f0b5c7dc538592d20dfa9c0c1ef0e4a1fdc10d801507794d1e294837ca5bb27e414c8f5b0ede0bec7e849f981460b0414b46db8a2a0df201bcfad25ba3dcc9a3803688bb253401fca3712b100de4fc81ef006e09bc9ba8f9b08ba3f1c19e803f042e004411d841b1f521b6c511c4691f711b6e4fc803726ea3e6c137845d1f8e0cf40f7803f042e004411f873d1fa61dc411d841b1f5201347ad80a3080a1b6c96e8f73074625dc7dc88fd0596256c14e445d806e1b6c9c0845c807f4b747b987251faa27e401b826f26b21c6c2d093871f5a3f3c43386ff0dbe4dd47cd86db1f9600fc29f81ef047a08fc02c806b1ed6029c9c293611f8e106c7d4812b0fda003c4078a2311e54e1620292dd1ee61c947ea89f9006e09bc9ac871b0b424e1c7d68fcf10ce1bfc36d845d1f8e106c9c2537584de07bc19a9393042e1b7c37093748db709bc36d89f903de07ac0f68f9b1f520cd49c982170dbe1b8411e83a926854e4e0088013047e1ba415a538184de27e40f7846326c23e6c19a934305621b840098216a6c3119c7dc5343866a0aca36dc9f903de4d84109445da5ba27e401b826f26b23f2c9a18fd51f5a07bc9c0804d042e1c6c3908fcf1fa2219c36d845d1f714e167d487ed0746203c4b98a23946a288222ecf730c261c3c7d685111162204c51188f913124b8422e46db8e423f4436f93431faa00dc1378fad03de1014120823d00d60c2419a8f6b1f363ee405382cd0a2222c436d84aca7034b749aed3811f714d5e3ec8fcea68700dc13792dd1ee627e40f7872526ba085a01bc0371f710e8e09583a2a6671dc43b78fd306571f3c7e8431f863e0cac7cd4037806e3f1c9c28fd50e4a27e40f7933308c611947d483f526854cce9ab8f9b25ba3dcc9c9939486570c24196832b26654e4e7c689f91f5a00dc7e3840d270a3f5439281e925ba3dcc0f7804d015a085c10d824504fa0fd47e78fa90e5e04ac1d1897511f225341118309065a4e3e15a87831fa54d5e4fc8fad006e3f1c7c6840d270a3f5439281e925ba3dcc0f7831f08ce06d47ad804d042e086c122827d07ea3f3c7d4872f0256088c9bc83a28db70a5c157d37f132d00de96e8f731f7200dc0269394806f4e147ea938f1f723f4401b8f9b059a1dbc3928f8d03d24b747b989f91f5a07bc10d83f51f5204ac2048469074625dc47e895b26ae0a7201bd3851faa4e3c7dc87251f1a07a496e8f7313f23eb40f78337055e085c10d824504fa0fd47e78fa9025610249c9809f016602b47b58f5b00be00dc2d3894d11f223dc4ba800f0db60e9a9c9cf731f5204ac39781e91e160ad415886f30f0e1e0c23184751fa60e8c4ba88f9129a088c2d3832f00b23dac01681330cae07142f380fc855f3f440f78013009a015415a8f5b1f961e0c2e082e3055e3f4a9c7cfb9271e3e3496e8f7313f23eb40f787d91f9e3f5c98e825710d24e4c7cd877d066e0ad40569395836a3d6a9c9d3851faa1c947c681e925ba3dcc4fc8fad03de0b2c7ad804d04360fd47d4812b081211a41d1845b12e628d44c3538fa70a)) (q (ReplayFast.packedGroup 6 0x23fc01b931100163ea4387895911f22534450cf8d1f3607ac006824526aa088a387c8ff1f3607ac51192dc8017027c47f803726223e347cd81eb276e0034122933500163f44181876f01520a6c7b586dd92b64cac993400ba66a3ee400682050e56027c01188ff006e4c447c68f9b03d64edc12281ef05f63d6c99d8223044a4c9c202800b1ed60ee41de80b108c6228424187eb0fee0a5c1ad8fd512b63f4c47e877113f61b74381870f1f9e3f2c3b29388a677003447f8f9b03d64edc12280371f42252c4a688f511f225a44ac92dd0536119c3b88fc71fa60d6c7d68f6b0a424f0299acfb9013e23fc01b93111f3607ac9db800d048a3e8436a829b12ae23d47d689fd92d24e92395cfad001a1cac10288ff006e4c447c68f9b04723e844fe8fa9081238e47dc84690a4238ec71e84db08f927f6006872b040a008c47f803726223e347cd81eb048a3e840f793351f72148499d83b9080a088c4a588f512d227f29aec7711fa54cee006809f11fe00dc9888f9b03d64edc1228fa108c64eba99ac09f11fe00dc9888f9b03d64edc36a829b2627255c47a896913fa3ee2577d2e108b127f69db93a700191cae04f802711fe00dc9888f8d1f3607ac9db800d04723e840f78dc5041a27f4231829712ae256c47a88fd132e25dc57786d70e561cc47e98fad27923ea41fa83b11f723f5437e85210eee12b44588fd095df027c47f8f9b03d64edc01b931113fa118c14b895911f2253411c8dc51f1a00341228223264e3dac054935d14bb0fcc9aa8fa893fb00dc47f931113fa3dac9db80371f4204345d148f391e6003a4fec8ff1f364edc11c8dc5006e3e840548f5b1f724c4c99d8fa891ff00dc7d08fad11fe26662908fb891ff23fc9db80371f4207bc4cc8fc713fa3e341a48a5d003602b40598f5b1ed6040c5d18bab063a3f4c3c1873d0566136c1214a5d93323f1c4fe8f8d0692003413988ff006e07bc52e49fd93323f1c4fe88ff1f5a4edc0068245006e3e840f78aef08123ea423983f51f724da47ea9335056e1dac3be8fd10e1222c4506533593323f1c7d68aef08123ea42399369080a07a447f93b7001a091401b8fa103de008c05680b307823d6c7b586f102060acc1bd939d27752bbe4cc8fc711fe4edc01b8fa115de02b40598f5b1ed6040c18a8ba31756138c5d34aef83d226647e38fad276e003412280371f422bbc184834f1ed64e7c9dd4aef93323f1c47f93b7006e3e840f782b1056a1e0c7e983171b96136c6e34ad9869601ac15a86e9048526669e288f5129623fc7d693b7001a091401b8fa1133202b40598f5b1ed6040c18c8ba327723e34139933493334f1447a894b279612bc00689fd041a082c47f8fad276e091411c80371f4207bc15b82b508c60c249dc837d1f1a25ac116822b045e23e44cc8ad9080e3ea41fa8fb91faa4df42564ad995b200b437e83af15dd4f2e7d6800d048a00dc7d0877d0f063f4c3f1831b04e63e340f4840d0e62088a9e2c8ff276e003412280371f4207bc4b493c506fa0c2418d938ea78b4edc0068245006e3e8405680b31eb63dac18c93c182060dea4fec8ff03de27f49e0871b043601349e3834f278a3f1a9e3cf5b276e08e401b8fa11ed6040c5d253c5801a4f041398f8d13fa0c247d693b7048a00dc7d0851527894f064fe800d006e0a2c99ac34d0fcd27f647f800d006e07bc99a8f8d04e63f3c4fe8a5d856a1df43c187e293fb23fc9db89fc91ff003401b82f1040a297447f80b327824f1a47fc03705e2003447f93c7a67a3e32577c6f7114200b4508c1a3090123fe52e80371f423eb47dc852105e23f449db823903de4f1c976846315de0c4c7e384731f523f5c45784ad132e267447a88ff12e628449e486d30f1f1b643c74aef9f5a003410482f1040a3ee452e8037043a0a2c9e387830e663e84290823903de2bbc71e86fd27963ea42048e3909b6214c21353cb88e60ed47e3840d1c714f260f4840907494f1e01b87e494bb00dc7d08fad1f7214849db800d048a0c2452e834b069e3e347e393c586fa4e749dc4a5d861200dc7d08fad1f7214841778f5b001a081417893b7048a08e47b5810314ba0dec4b488f512964eec7c68273069a1f8a9ddc3092772017c7e393bb044927f600980ad13f923de47b800ea7871fdc7ea53c1a66a0bbc7ad8239006e3e847b58103062a2eea99ad3b7047200dc7d081ef266a37129dfc1c501e54ef60f4830904460894207805f1f8e0d3c7b553bb8e620d447e953b785763ee401b8fa1057e3e6c16b93b71eb54ee618481e9081a088c110873100be3f4c1a98f6aa70f4e741c0400d806e3e840f7800d05764ee410b804d270e3d6a9dcc00d057600dc7d087211fa20b6c1618f5b1f364ede02693b5815a034a492ca3512e5240e4818924801b00347d648c391861a5c465534b80da196a48cc91910214d2602883fe944b01c432d4a0b83663d6a006c00d1eb606cc7dc42af9432289a006c0371f423ee4290934b1faa08e40f7804d276a0bbc17d8f9b26923f440f588b1276e08640068f7307e63ea423492dd055e12b2006c04d276a0bec9a58fd5276e003448cc6110c263f2c409c5430ab5003601b8fa11f72148402693b505f64d2c7ea8fd111621c241778f9b0ede07ac9a4823927721e3c5058a0f11ea23f44ab8919144a0a6c4098003001a) (q (ReplayFast.packedGroup 6 0x8e601b8fa1001a3eb47dc8521001623fc7cd93b7048a028c9d6800b001a0a54102800911fe3e6c0f593b703de1c3c96e829b1f52118c3b8841b07720eec7e9801d0dd60d5c121400b91fe3e6c01b800b27463ea45118359006e23fc00593a31f5200247cd8fa1061a3f1c2118421080a0c3c7b583111fa6003414a8205041209cc7e78fad03d64edc12282391e161cac36c876f074a3f444b982fb11ea3ee47ad8987132e116c256885d10ce229c0da8fd51ee6188441e472b86b200dc47f800b27463ea4202800d052a0814104800904e63f3c7d68f9b03d64edc12282390e560bec7dc8f5b01460a744ab895b11ea23f44c3899712ee116c25683a510ba219c45387eb106a3f52395c037001a4cf40044359806e3e842958fac852b00247d688ff1f364edc11c80371f4207bc14a876f0ee23f447e987210e7a1cac10d8011009a4f1c1ac87a11b8a0a4c1868ddb1f8e136c4cc8ddc8e570a547d688ff1f3600dc7d0872b05260c340058fc727463ee42908ada8e573ee401b8fa11f5a148400482950daa1b4400682731f9e3eb49db8245006e3e841be896d1fae23f44348a030e910a56006800904e63f3c9aa872d1fa63ee414a8e4126260fd47e3932f0836118c005872a90ff21fc3268886a6ab3ee4006800904e63f3c7d693b7048a00dc7d08521052a39041fa8fd50e06219c9898fc70836002c1be8749267725b499aca2914054cbe004841b001600347d682731f9e3f5443393b703de0d5c39e8dd5048600741e087f910fd002e00488ff1f3600dc7d081ef00154c4e47f8f9b006e3e8418693610e55390614a80371f423eb429088ff1f363ea4234872b061a2b6c7e3472b801a00dc7d08fad0a4223fc7cd81eb276e09143954adb801a0834105800904e623fc7cd93b7006e3e840f7830906220c3c7e98f6b0e7a01ac12184231c821fa49db8adb00121cf4006820d04e63f3c7d681ef0eee1bf47eb88691bfe206443f4e4189b62b749828919834a068c0164295806e3e840048fad0a4223fc7cd93b7047207bc6ee82951f5211a46ed847d09b613740058dc4852b00dc7d0800d1f5a148447f8f9b03d64edc12282951f8e0c34233872ba75a0a6214ac00911fe3e6c9db8239006e3e840f782950836002e188830f1fa63dac39e806b0f41002647f803726223e347cd81eb276e003412282391f5a00240058fa90812088c4a688f912b225d47dc846927921b6414c400b801a09147d68f8d00163f1c20680371f42145447f8f9b03d64c440048223129623d49db93a8852b24646ee400b852a00347d6800b276e08e439593131c823772989c03711fe4c440068295276e08e400589191c83082c1f98f7301964d6a52ec1eb1296255c11289fd800e0a6a48ccdc509c61374997472b806e26647d0429580123eb447f803726223e347cd81eb276e00341228fa1052a3f4c3b8872b044a001c48c829a8e574edc0068245006e1cac7d04295801a002401b8fad11fe4c447c68f9b03d6091414a84050446252c47a8969001a23fc01b9311276e091452e4295806e23fc9888f9b03d6390496e9313052a27f2989c00d11fe00dc9888f9b03d6390414593b705361dbc3e58fd09c8300dc7d688ff26224c4a52ecfa100b314ac1be4009806e3eb447f93111f1a3e8436a87311fa6002402c8405081210347d48fc713fa24664ab88f512d2266448c49fd801a081447f8f9b03d64edc11c81ef25ba0a6c23180a3014e0eec7ad8f6b0fee0bec1ad8fd51f723f4445888c31c81246600688ff006e4c449db824506fa3e8202cc00d1f1a00dc7d688ff26223e6c0f593b7048a3e8402c800704421cae4a588f513fa3ee202cc00d001208147c687311fa61b547d688ff006e4c447cd81eb276e09147d0829b12ae256447a88f912d22534110805900be3dac9d0800b11fe00dc98882391f420d6c71c852b1c7a139407940099f1a1cc47e986d5001a00dc7d688ff26223e6c0f593b7048a08e47d08009009a082c7ad93c71b8a028c1ad829b1f8e255c28a93aa80133ee4395800d006e3e343988fd30daa3eb447f93111f3607ac9db824504723e84290800905320a6c9b08007014e3f1c1108f6b06b6252c6e58dc711ea13944b4898719f60dec450c1d708b1002601b8fa11f5a148439581ef001a0a2c38d821b1f1a23fc9888f9b03d6091411c895712b223d447c8987129a1164110800700123ea41f992e08e5700dc0f7800d05161c6c10d8f8d1f7229747b9800b036a032c7ad400b91423ea4005801311fe00dc98893b7001a09147d081ef1f5a0a2c38d821b07e63dcc7dc85210e56255c47a896906f624647b5810301aa3d6a48cc0a927291cae48c872b013e23fc01b93111f1a3e6c0f593b7001a091414b829b26c21b543b88fc7264e27ee7e9835b1ed524664508fa90016027c00988ff006e4c447cd81eb276e08e40f7894b129a23d447c8a2112b20a6c36886d90ede3f44390821b07e60fd47b98fb91faa4df448c48a1813e23fc01b93111f3607ac9db88a1129a23e44ac8a23052d228604f800911fe00dc98888a0801323fc01b93111f1a3e6c0f593b7001a091411c86d50dae0a6c4ac895b11f223f47d6894d12ee0022005c8ff006e4c447c68f9b03d60034122823900163ea4387895912b623e447e894d12ee27ec36b8fad00131024004822093f7) (ReplayFast.packedGroup 6 0xb47ad93c380964eaa9d4c99d1f5a00247c083d90f2624fc51a895703ea08fc11d873d08362b6a9c6c33f0e7209dc9cc499d9f5a07d40048f81048a098c9c6823e8e571fac7c681b51f363dac395832506523f1c7e9873d0722283a395c1b51f36029c15d8fad00123e040f38fb907b21cac3c9893f146a255c999829a90231f3c7e9479380123e040f388108e573eb40048f811f720f643f58f8d0f2606d47cd82bb03ea079c12282631f9e1ce45078fc70a22119c14b895b12ae28a451a8943132e08e439584ad1eb6010417c8fcb1fa2150c38c88b127861bf247ec05f0642079c47e82250d9e1b540fe93a9278123f60f3894b129a28d451b893f12b207f436893c0902307f447e81fb0e1a3f542ad8fd08fd73eb40048f81049206d47cd87eb133a3f4c7eb82bb1f5a00247c08fb9263a0f6440893c58fa63f3a4cecfad00123e0412482bb03ce1dc41918731269e088c51a894d127e28dc4ac829b00061cac406c3d91f711fae7eb8393080a3eb40048f8104920aec0fa852f278a10d422192e1055e118c7dc87eb1faa1fdc1fb92d88fd723f44568945095a28644ce42af825e07d40048f8107821fac3fb8fd51f721c4447e88ad128a0abc40653c59f5a14bc0048f8104920e4462f53b783ba2e7222dcfad03ea116c22c886525c23f54513c12f07ee4d92408c1e70e0e21a40fe845b128228dc4c4479385763eb40048f810f263d6c17c8fd11f7220447c68249144e10149db53c1814e0c8414d53b780123e040f3870d1f5a0f640fe8941146e2624291845925c204bc0259329029d289e15d88111f1a1e4c7ad82f9144e3f429a7c323269d289e7dc86f103ea289c23183c126cf04bc9d5534f8e622972513c0091f02079c7d68fb90e1a0f6412481fd128628a44cd8fd7263a22bc25648119f5a00247c087931eb63ee41ec82f91fa21c343b586e9036a3e6c15d81e71022080c9a781fd005e000c7b98245025e283c7e3851108ce0a744ab8a35132e12b44588fd507ee0532507c1f5067a106c11e48119f721dac15d80091f02079c49f8a3512ae283c14e84631021283e37481f5014e3dac035833f072208fa408c76b00123e040f3829d0536119c18488111f8d1e4e3b581b51f360aec7d680091f02079c01c80a30f263f443bb8fb91fa60f64395893f146a255c14e829b1446118c18483231f8e3e34408c41b1c811cae15d8fad00123e040f3820303f61c1c1248fcf0e563e323c9c1b5001202ec3c58304836b0bac7dc8f5b036a4d9a3c7c8af1fad1546038823e836b3eb40048f8103ce0aec1768fd10e1a0bac7ad80391f720f6410181b5128628a450781f50aa20fdc7ea88b10f2622c409780091f02079c38680391f5a0f6410189451432289c4a18a29141e053c308878f10214dee0f38249065a088a4d8c0091f020cd419b8f8d1f8e09249dc479380123e04386801300a63f2c2e087930ed61db415c833b1fa5154609782bb1f720bb47e882eb1eb606d40048f8103ce1c3401c8fad07b2080c4a28a19144e07d41df93650fd63f54458937b101906d60048f8103ce1c3401c8fad07b2080c4a389f51362250c514899b08c611cc7e38511095a22c40da8fd51ee60fdc097814d02a2014c2a853a581664e929d9c0091f020b140f38a23052e3f4c05383471ed54ebe36a82288aa33f2c308853f0b8215429d6c1bb09b14eae0d88f72a7534dfc49f53a780123e0416e8fb8a74b0ce415a53a1a67224fa9cac8d11b754da60048f8103ce0c241a2935d05314d862b385a4a6b709347c65355836206cc7b98f5b267b04bc025814ca65f234477652dd80123e0416e82df25ba3d6a989c2dd058a0b7c7ad8f9b25bb3f44056877d25b94bfe02f8228a5bb0bac15b45698ad200b296dc8cd0a0939060fa86e90de2090c00e83c095b73f4c7e38a238ee24b6a506c941272e0df2443c1f50612221c501c01b0046090c37583c0910f0c240fa8a030486007403583c11ed61bc4187888694070c24374873d05723f4c1888f9a933300247c0802f008200f47e58f730c4a04bc0aa455b8e3a00247c0802f008200f47e58f730a8618942ad48fd83ce1c441f381fc91f3255c4a58299052e1b540038224910f0ae47cd4239814600247c08fc703ce08e49b082968473256c47e897704723e344ac88f9129a24fc0048f8100723f1c0048f8103ce221c96b86cf044610347d6488780123e04311c2491f591886336865a847324fc0048f8100723f1c0f882391f9e1ce43108fa90e56221c96b86231f964cc47e880091f021f644b9cfa104b63eb2311c3c300123e043118fd51f5a0f7c7b988ff825e23d6029862502a9221e1e180091f021bfc38687110e263f447ea8fcb0fee150c3cc883b0c4a3eb41ef8f728e571ce40f880091f02079c10186ff0e1a1c443898fd11faa3f2c3fb85430e1f1e5c37e4621927e00247c0803903ce11ac9d982030da614861d28359880e3eb214ac3c71f5908e649f80091f0200e438392d704c63eb201bc0710481003602992fe80171fdc96c4009806e3e840068245276e23fc7cd81eb1f5a0a540058fb90a4200247e38467275a4b72004c0371f4200340048fad1f7214840058295040a09cc7e788ff1f3607ac9db824503de08e47ad82fb1fa21dbc3808a0d06fa22c44b48fd511ea255c38792dd1f52118c20d87f70775)))) (q (q (ReplayFast.packedGroup 6 0x2042068c1f51405027e20e80d5132e1e4c49f8a3512ae002c0fa80091f02079c3b7829701a2006c04f80a906620a6a14bc0091f02079c18483430536029c7b540d1836a034206ac00b08e63e6c0048f811f720b142318fad07b210743c9893f146a255c9b481b503ce0c9414b809f014e03547b5441d80163eb40048f810492098c7c6878f1f9d0c9600584731f3606d40fa8309064a006c05483319ed60ca41908fd31f1a1cf420d8242864b03447dc40d59f5a033c008804b01e6137c9708189271503469e180d2801706d40fa80091f02002c9d38f5b01a20c247dc82df058a3f447cd877d015a0ad2068cfb900164e9c7ad8fc7036a3eb40fa80091f020f6428882df058a3f447cd877d015a0ad419a80d31f1a012c124840d130e2bba006c0d100260352005cfad00123e04406841d00160ea4202800d0a1e06d47d68325141e25045d28a371312077422c4325883a002c1d48405001a118c7e381b51f5a07d40048f8103ce09241318f8d1f9e4e347b5832506120cd47cd80a706620a5c4d18a1912b90cc628793ac864b3eb40048f8104923e340fa899d1b8a006c1928331271e3e6a256c309066a4ecc7cd400b801a0e54005447b80d601c42f4400b801a143c20e8463036a11ec00583c31f721e4c4a18a29133612b49d583f726fa3f52005cfad03ea00247c0800b1b0111ee7d681f500123e0412482631f1a3f3c39c838d047900367e381b51f5a07d40048f811e16003423d8fb90a2237a46c3843f081a11041318c6f1f1a38247e7867d0e7208f4120834100e201bc7e9865b10963f5c4688e0c933319f40c7447b883a3f1c0da8fad07520c7c4d08ddc863f3eb4004880d1f01003620e84631f8e06d47d681f500123e040f3824508f63e6c4d88f8d081a0c7c47c8a35127e282c1d48a0f07be0f847b98fd5133207fc389800d1f95283e0048f8103ce07f40fd871113323f52505cfad0a2e37a24d8c24508f63e6c20e84631f5a07d40048f8103ce09dc7e7870713620c2411583411fa61dc414c895b1452250c0fe83c300170f7c1f08f7300163f524d8c0091f023f3c383847b1f3610747e381b51f5a26c41d48517101a37724d8c4631f8e3eb40fa80091f02079c4d882430e7a3f4c3b883270532372c6e3895b086228a44a181fc93633f1c7d6806b1ed60c946e589a18a223ee223dc41d1f8e06d47d681f500123e0423d8fb907b214443c98ddd127e0ea451a8de9129610344d88f8d1b96134c70685191fa6239c198873f2789146639e878326e6090a20ecfc7036a3eb40fa8009132e2684122851905123ee42888adb0f2624fc51a894b072a37e456e84671f3626c49a182b11b96390400d80130166132c20e92e91a0514661228997036a3eb40fa80091f0209dc7c6840d063e261c7eb851908b526865058fc7036a3eb40fa80091f02079c511824904c6283c7c68fcf1f364e347b58325014e3ee42888adb08ce31b414b843f12b228dc4d093ac94473f1c0da81f514463e6c7dc8adb08ce3612511c1f51f8e288c96e8fb89447265c0da8fad03ea288c4d8894b146a24fc52ec7931f71288e6bf82b105660c7c00d86e9047e3e32505c9971f8e07d47dc8adb1416288c7cd9313141f06d47d681f500123e0412482631f1a3f3c39c8a0e944707d456d8fad0a2206d40048f8103ce3c2c2338d850492098c7c68fcf0e724e347b58325014e0a5c4ac8a371342288c20293ac944736140fa8de70482110400e807100de37fc1e0867d0ff2196a505ca5d03ea3ee456d8fad1f8e14440bb8997036a09141c48793127e250451a8a371296255c4c48459141610142068f9b1f1a119c5118dc91fa60c949e4c73d278b3dac9d4c06b048529760fa8fb915b63eb47e38511132e06d46fc84671f36297412293138f2624fc4a08a35146e252c4c48a0a94bb3eb428881b503ea2b6c6fc84671f3600247c08d8714ba09241598f8d0dd2283a56dc00926263e0252ec51100123e046c38df90492119c7c683351f35289e32c818e930f079c4c3898b146a28644a589450446088436780010401283e19a82b1003608fa505c177132e3f1c0da8fad03ea26c415882b30036004c011802701661bc43c183c11ed63f4c202816d066211649748dc9096a33ea4cbcfad00123e041ef83e11ee614947ea478f83ea106c39c8277067a08f2292c1f5144d06d60da8f9b1f720bac50542f98e4620d211cc771269d06d615d8fb91f5a00247c083d904723e341248793128228dc4c481b502ee0be41918fd31fae00247c083d90a4a118443493c485f30aec7dc8fad00123e041ec82490f2624fc51a9333269e29747e9872f278908e67d680091f023ee41ec82bb03ea079c1c88adb04c63f3c39c938d141e3dac7e380a7064a1444233829712ae28d44cb8239095a3d6c17c878f1fa12b6e7d680091f020f640da817705761e4c49f8941146a28dc4ab89890fd64ea419e834115b54ea60fa80091f02079c9d4823d003a01ac375873d07823dac7e98463014e1dc4194829ea78f3f4c7b593678ee20ca4053829a8fd73eb40048f8107b2101420d84590a223f1a395d367048506d63f58f8d0e5601ac19f81b51f360aec7dc839127514d9e03593a9133a3eb40048f8107b21e4c49f8a3512ae1bac37682310e7a3f4c3b8936703ea00247c081e70782118c14e809f0146) (q (ReplayFast.packedGroup 6 0x1647e3830903ce080c7cd809f1f1a0cfc1108f6b014e0a7c4ad8a2912ee148204fc2031f36002c7d481b51faa1fb40048f8107aa01647e3830903ce103c1d28979143225444ae82391ed60d1c7e987710e62027a11cc0a700be4ebc14f420380163ea40da8fd50fda00247c083d500b23f1c18481e706720cd419d8f6b1f1a3f4c207805f0e620e949bc8228836b00247c08203036a1c3438393571fa1080e36a82031fa608e4195420380163ea402c8fc704060a562328fb884070c240048f8103ce08847c686d500163ea402c8fc7081e1dc47cd83391ed6017c114894d146e25d436c820284430cd41a0935d1f3506d602c8fc700163ea40da835900b23f1c184800b1f5200247c081e7052a3f4c19d8341068e3e6c7c68f6b08d6017c053829f12b628a44a7862304410a5636b80591f8e0c240058fa900123e040f387311f1a0cd419f8f9b1ed611ac053829f12b628a44bb8203852a0e920dac1b51fa208e41018fd2847301647e3830900163ea40048f8103ce0cec1a083471f363e347b5829d081e017c4ad932b0451080e0da8fd100b23f1c184800b1f5200247c081e7047228dc4ac829d1f360ce419a8f6b1f1a017c207820304510a760f3846b05924e6a11cc0591f8e0c2450a8fd711a21eaa0dac7d91f9e156c0da8fb884073f5c4a788d11452285c3d541b580b23f1c0058fa900123e040f383cd036a0b147cd8339066a3dac7c6805f081e09342d393a1040106d60058fa900123e041e680591f8e119418481e7040624fc51a894b12ae0a642568f9b1f1a0ce420792ff1ed5027e1148007053d016602c80091f0225cc02c80091f020cf43118f8c80b3002c7d480091f02079c04f8f8d067a0d241ab83551f423e6c7e98f6b057a4d9c4ad8a291286016204fcfb9013e3e6c0058fa900123e041e682c5013e3e6c0048f8114ba23f449f8f6b146a0d6c11c8fd2813f002c7d480091f020cdc1a88fa11fa61cc49de894b146a24fc20e800b1f5200247c08059852a2972005c0091f02079c7d6800b1f42096c3f582af127e28d44a581b51f1a016414e8fc7013e3e6c1a793bb1ed5027e14e8fc700b206d47c6809f132e1fac157893f146a3eb40048f8100163e8412d823911fa27ea14ec059061206d47c687eb055e24fc51a895712963eb40048f8100163e8412d81e7081a4ee411182211f361b544fe4059836a1fac1578fad00123e040058fa104b60a749888941146e25ac02c429d86623dac0da8f8d013e1fac157893f146a284c4a58fad00123e040058fa104b607d40f3829d01663f1c15c92ed0ed63f4c18b87310f1e088c3d5850f080a4b6a198c1b51f1a027c4cb87eb055e24fc51a894b1f5a00247c0800b1f42096c0fa81e7062a23f402f8f9b044a1cc47e992ed015a3f5c7ad852d0f2506d604f87eb055e250451b8a01127e28d44ab800b1f4207d40048f8103ce0cc47e3841b110e204472080d1101a0ae47b58f9b014e4d9c14d81b51fa520461988fc70fd60abc49f8a3512ae00247c081e706920d5c1aa93c71f3520360358459051a08ea3f5c00b1f4200247c0841d85a23ee2198cfad00163e8428a809f132e00247c0825b03ea079c20e830906623e6c1a58f6b0f263d6c3958fd10e1a0b541be846103f91e4e7d680091f02002c7d0825b0f251cae3be80ad05e60ada198c41d06123eb40058fa10a2a00247c0825b057a0cc220ecfad00163e8428a80091f02096c14e841d1f350a767d6800b1f4214540048f8104b60a743c78f6b0e5602b47ad879385a6040c157846106f51cae04f8fad00123e040058fa104b607d4395478f813e3eb40048f8100163e8412d81f501661cae15882bb066111869cb8940853b027c0058fa103ea0c6c18c935e813f3eb40048f8100163e8412d81f5013e3f1c7dc82d1053a250451b898908c20c4c18d83191f1a3f4c7b5873d00d61e841d487eb02ee4d52230c0091f02002c7d08fb905a20a744a08a3712d63eb404f8fc70a2a096c1be445b881a1cc49bd44598e724ea220ec2bd061a0cc67dc8a0d05390abe7dc829d9f5a00247c0800b1f42096c1ec8792813f118c7d680091f02002c7d0825b03ce11cc7cd8fb9057a0f643c9893f146a255c04f8fd306221dc414c409f9f5a00247c0800b1f42096c7dc83d91f360af43c9893f146a079c04f830906ae23e47c6409f9f5a00247c08fb907b2002c7d08f9b057a096c3c98941146e280449f8a3512ae027c0dac6d10daa1dbc7e88fad00123e040058fa104b61f2c7eb83311f9d027e0058fa100123e047cd82bd03ea079c14e8299014e4c449d193c880173eb40048f81101a00247c0809f1eb600e420e800b03ce06d42318473274e3e6c0fd80a3127e28d44ab9333053906d620e81f51f722b6c3c98941146e26247eb931d036a101422d41b59f723f5c7d681b510ca3f5429293aa836b07d47dc8adb083a1e4c4a08a371fae262415781b4866321a43a44325816e1a9a06ac3370efa0aca04fc1f501aa027c56d8fb8836b3eb4970852f08c1027e0fa81b50016035414b8f9b013e3ee214bc0ad26c5027e20e80d5132e1e4c49f8a3512ae002c04f834526ba0a5a04fc09f1fa2107406a89970f2624fc51a800b03ea0c943e78fd30ee24d3c7c6841b00d61caa192c09f1fa2107406a89970f2624fc51a895700123e040f38f6b26ce) (ReplayFast.packedGroup 6 0x2094440498f911e1afc264884511a9188e311898ea78b213c44253c3911e13240c953bd904a21fa9ddd37b18df31bc0ee8baaa77311049d9c84310ed4ebe27f8228a75b02ec2e453ab939226ca30bc6050c2d161e2af8586922f272448b53a983de0ff29d3c84b11014e6e1fe939b07fd4e8e3e588c2a737014410b53978cae062a4efc9f713bd4e3e03680f69393291c4e4538b91322094462498783e6261a9bec4d326ad4dee35c93798cee1b229b9c6050cc204f440386af0c314db63a3866500f6157c2fb8586a6d31f0447153638c9e1964440535f909a1d4c43e535d89f20cc29abc21f0831259e5268a1d12cd4d564398427884e28ea9a7c6690d6a181409c88030c324cce4bc887289e7181409c84f2a63b05cc989c1a1039d4c4632b865508514bfe1c68534884f28f45164425884a196421352e5925e27dc52052e1911a201496ec4911169371642b8d849b0f05b4569c67103192b4634b86990901267e30284f39006186211cc4f30471204634c881092f31d44516413192f23714098817315a22b4c33b899f1b0e06440c680451b114b6e420878e9faf10547eac46d1307260c7e9ca3d131d3ea6302854b0c293e86445895c9f37010c0674981948e26023e2c7c51bb93e364bb8a2a9bd3157c4f1ca4713c6191a6eec85110aa1bf26c9c6031b2319cc36249a9935626a26c7ca4d139f28744e74d85912623826c1c82f0d7623126c0c7ff07fd04c6098897898af210c21b92e4971b1ad43028803116a06c430c4131826219dc6e241319b0637740988d9309da1b2434b869911c218ae32c81c8826304c46c788430d7e0e946c8888b0d6a23a45c681dd18ae05a46748d850992125c46a8a451492291c51e8a39131e22d40c987ff100618ac6c041938736064a6eec99f1b0d363627c92e68c57363430486b7029218aa6e5c84f110137263ac86fd1b8f1e5444b88c0826304c46e2cc5703ba2e326c5c71b042936262728d8900c207326c4c4e511f20c7c0ce802c826325e4098867d110219640c68191008a04c4440865910fe1b243b08699038e35fe030809899d3137c9734aef8c124db256dc19f038d24ee4d5893a930b28c44c249239462248a52ec84d10921bf2511c6b9142b22644624a0f8f7e179a506c4ed11c21a940e44a0b913a226c37e4a038c1a226c3fe49fd913e13e447349fb8c1218aa313c6090c4d276e280809d8f82239204dc09b002202724d8c6b9118911863ac846093471a442eb89eb147a272a3e3c7c50f8e1bf24d0c819104e1bf2098c1311b26212c33a86c90d9a1a5c46f899f1b0e1f5429e499f83c22e324cec3a908f9266e446848b1169264e46f89578f661ee437e49218cfa063247cc4e5102305cc0e445518cfa1072098c9570aa236144908d91092e20440988c5703321ffc3028663027223e430c4921902204c462b85511b0a06643ff8823104a36346c08605027a198c30c848f11f1204635786b51b1a208c6c841318aa236143ff867d1022360424789211b0e12dc0988d8d0c0a1abc09e83a51b220dec3c78a410c6e27dc4ef8618826315446c284b7091e19f444787ff15a218244118d910d6a0dec4a5878f1472360c41f8a4702da26340c98399085210ac0ea8ce909f604c2490c9570aa236144088d81091e066444786bf0ffe1abc09e899b13ee264c4908ce90a6e12bc27281930736360a408c5511b0a06643ff8825105236446c6849712f21814356867d10221b3447c86030c32197c6c4499b8c0a24bc4ef89f1036e187434885b71b15265e33c87611109262631189d8930f1df415a45518aa225e64908ce892ef291c522437b89460dea4bac84f02e625ce1d484288f271afc42284bd11a915462a8894f1b1a25cc25784f109be360c6c384a30f2525ce1988c5703be14dc6c3495d8d7e211426a88d492b30ab437e49579b1a253e33786b70d91252e42284bd0f1d250e51e8a3a925728fc3f686189253276c45a8a31147d24860e98b8c91f31afc4eb89df13b6291c4fb8a3113d2290449581b70a4236444458d8b0d2216e445c48a18b12221e4ec8815947a26d2408c1350272315c406c67d09b11fb651889da8fd713c40b992e68f271abc3ff88450aa21e3e35f888b11d60dec46a873f9476188e51e8a488b4f276451e89208ab7227c42584e111c115466c885218cea0e9228ec6970d9113660b4818c895b1ccc46f446190961d4c37e889d0f66237a20ec16d0319103e40a88210df9101e51e8928874b1ae4364437b91d60d6644588b4866305a4973432b8cde220218fc19f039107fe02081fe855f020414ec94b146a241214ac7410e7e196a11cc89f0453215c47042218e06218c3a4403783e21d0401b41318cb61d042a840598de21bd409883be800b00247c080051f42107402c41b58096034a04fc2a50df9016618f81b5013e00147d080591f8e0c240058fa900123e047d6840704b6145452e893f128228d451b899f1312228426c42038a3a0df20dac0051f4201647e3851b1f5a00147d0830900163ea40048f81078e096c1bd846114b9027e0058fa900b20a547e3400580b23f1c184800b1f5200247c081e7036a3f541ea87110fda027c2358f9b06720cd419d8f6b1f1a3f4c02f840f0e6208a44a5894d146a28dc49f8975074e00143118200813f002c7d481b51faa1fb40048f8107aa))) (q (ReplayFast.packedGroup 6 0x4ee63a393b8a8b71964442545990962212a2bc84b11bd4e5e3259396a8ab2114a06531787f64c5c20154538cb20642a28c1690321513e27f81c89143152c35588a10c2d51369998618a897013c2ab5449a7b222caa15d42b1499511e05480cea7234e443c587e0a88b012404b544390ae13fc473544180c2025aa1fc4f9287550f604b801d029950ee44f88e0a873273c49c54378c8a21caa1ac65511094c7e27d931ea867214c1d687fca8630aac24145af8b5e1ed42f3542f9492250c998542d8cd2113c5c6542b939e1762a14c88b1082234a4aec95d1f1a4b8aa13c023029916262c48887910e18523bfc043019e006c04b45e38efe178c2d953b388864ecaa12d35f27aa2312a11c55f0bad50860248554a83f19d436245d59b1e1752a0ec54b0c2e170ca0dc9c313b950660bf8fb0a82f176c6c788d69c1b1aac2a58e0d0c2d50564f28a4ea82719ac1d2541182de00b2a07c841281b222c46a540b838e0684282540993da1d22a03c7230aad20f635c86ca906f20f43718836a80b19d436654038b56175aa00c70725ad4fae0b78132a783221c2c1539393c6275a9bec73d04854db644788d4a6871c642ab53318d6a223424b88b4a63f08ac216531980aa1c9c10d53099126237a6c4d3eb11bd2b662d585d4948f0ea42124a3d80a6155a51bc22b084928d638c85529463213c4414a2f808a0124314417582ea28a6033865a943f170c2ea8a1d939226f250dc67d103128660b98d88942721149be4a09859e4cc24fcc1f5261127de1f4936c83ff1c4c0ff437b8d6a0dea4fac1f315b10a5e175829681ab07cc06a49f383d24f0228cc1f30a310e8e229931e83db07b41d149f184b24c620f5c1eb13f126ae0f993928f4307c49a1454f83e21e821d3c1ed074d08960f48224844707a4111429b83d60a6a14cc1eb05310a7e0f5829e8a7f14fc2a7461b8c0a186a0fec1e703f9175e35e85d68c33181430c46158c0a185230ec6050c39235635f88d4837b1b040de48d78d7e235a469c6bf11a5236e35f88da8bbb1af42ee45db8d7a176a2eac6bd0ba9176635e85d88403079c10041fb83ce07ea4b2c9ab12c926564d5899492ff26ac4bf49e593ee279247dc9f711f524be4fb892e801f28a400749099452242247bca3711ed26b651b89ac928328dc4a049c3943a270a323ca310c8d27be5188a2e92f728c44bd491d947a24724dfca3d137d1fc652387f09377291c4dd498d948e26324d2c9a5143527b64d28a08922727d4489490b93ea242a0b2ca1902c9262e50c898a9237286448d48f3946a23ca4f5ca351425244651a89108fe3287c3f8469193e61a424f4c9ef0d21279e4f6869093cb27c434849bb93d21a4248ec9eb0d21191e4f2864691f7279c32345ad937616b20b2c91d02c9003e47d800e844f07a411353ff88e60acc37882b100460efa9fec1690391236635f88d8a5c7210c97153fb8cfa4f129fcc89326d111660f88458a6cf07ac9b353a583e64e929ccc1f127314c560f99314a6471c94991536583ea4d929a0c3f526814e061fa9380a60f07cc98352ed83e64bb210dc1ef043508660f782188aa7150c2a945598a8615623fec60d0ff904ce3078132842b07bc10a421783de085a109c1ef042509060f88240848707c412142b183e60ac211fc1f1047d08f60f8823c847707c411d462f8c1218ba314c6090c5118b6304862c8b67151c2d945558a8615522abc5430aad15be2a2856e857307cc15c42b383e60aca15bc1f3056d0ad60f982b49f0300247c043bf83ea0efa1e0c1f507810ef60fa83bc877307d41dc43bb83ea0eea96cc1f525b14fde0b689d2a63b13c498e4dc589ce3712501c85114051cae0f9872aa71b07c49c6534d83e64d329bac2e926e93726440887f26be21246e453f582e613ec0e745678ace196a9f9c1a109ea072a9f8cf8d10e54fbe0218094a7db13fc40844ad90aa12b29f5c82b1036255a9f4c893275d4f9e3ca8ddca7cb1cd43b448cb8f3620b446553e38cb206329f0c7ff11054db61f183eb231124ae405892a93b327649ee936ca7bf1a5436353dd8cf237e29b6c9d90cea4db29edca41138b27dc4e2492b8c0a1ad4254892aa7b3277c520536d826238049dd8e0b1c0e1ad432f86cd0be218047018bab1c0a152c03d80c3102b157c7918583102a26fa992c16d031d24ae45a813d125520664258881110a20642304e0d910e16024ecc9d918dd37e630186cc9a0725e443a44f38cd21ad427949d98cee38249dd8e0b0d6a04c436486b71c0e380c30289d91bf2066444686cd0c02180c5d58e051c021af42d5936d0d2226cc52389e893b327645d581d326ba340a56ec441108621ca4eccc6f1c12383442093bb1c1623a4445813115ba1974338867b1c0e3804401874713b221ba56ed3bb1c16382456e8e0c971b2104474888b0d6a12a4402935511692b764748adc94772104474888b0cc2200c43989d9945a28f44ec8a3b17192b7656e86c90d9a1adc3018e071c0600345d58e011006152c0619081264a42626c3c1491b0d269e4d385309b1707bc6c553d7826a06329eac897112a1bf24dbca31136d4e8e9d1887ea7a31e6c9e853bba7764f541d24931935624c29eac67727a707840ef8b58a7a31e5437e53cf8d72364a9e6c893279714049b44a4590ee28ac52386bf148a23529e4c84f278f) (q (ReplayFast.packedGroup 6 0x456e00a80cca0ab40bc8cf906f05a648ea817d02f209a0b4480b502f85ba0b5c8bb500ba01641548fe82dd205d415616282c720a9402e8ad91830596402aac9d593233a0b1c836559385960b1480a5163a41a40e416e9162ab23100c09783c0aaf75644abd90330592403aabdc2cf2af5564683891a1058e4842ac7d58f05960b748b3558fa07a0b1480c558d849a07f2ac5c2cf253d471e8ec9155058a471aac4c0130046053aac3c011003a053a580cb0116063772ac2d5852b0e486c165907aab0f0b341719034ab0b4a2c90482cf20d1560e3908216ab03415c4349076aaff1c9410a43f1900e0fc2abed19d20da0b4c91c557b85c2457aabcc04d042525fe00b80ca87e34dcc09e89e112fe0fc2abbc33b2aeb1e0c159514d84b24532ab9c27b042554ce69795331a7536166c2864d074955c60118154aadf1c8410a556d80960552ab5c6b3018e06da2a7c73d0a9d55a635b866b0d91559e83a886320dd4db6420936c8d0b1a1432340eb81de03ac0165565809e558e05480ccaac302b4066555f8fd217843f0555d80a201543144d89918e3624462555b83ea07cc23e8af8aab324e44e789370d82036c2af86470d0a175aaaac66b0d6e554c3fb92d92aa9555e38e8834aaa3189caa889faaaab20d43918628aaa727ec313812f2aa3014c0a6554f8d2e1a64241554d845e1d0aaa5c011019916c62d8802caa9317b42f586570d46073a3bdc77b0b65551e15a87830efa1f92aa2c4d30ba94c06025804f0c5117563d3855f0b56175446d4d8991264f9c6c44171aa6a07340e581712601550e6ee88e4a9ff0134a7f554189a2436aa9fc0a901ed1f1647087c511c554f63a5953b93da2522a9cc55f1c1a16044da89bf035e3c8aa9bc1a1039554160269504aa6b06740b781c8aa670e6c6a253eb833a4faaa98c19b0922223462b552f89be072aa96c16f19d122ee439842711750fbe9b9813d091e0e6c1f753c38e9602044858a068c474f0c311898eaa57010c06645d98b561762a94c79f118d549e09e9134aa4b0a8423e552391321202a90c6010f7e179c35088e2aa3f1fec1de541182e25042a8ec1d316c1546e2a58fd58186522262bc39b098e3f5462b55198cc219946665517aa2a1b24326864f1419545634c869709da18ac27688e0aa271afc35e8c2ea9bf537c3664de98d7a37a2a88c7c10fc1543e0ee8be09a07198468186189bf319cc6fc4c5782c2315aa1cd4390379522e355854b2915315e2638c56aa1b2794520497d9086538a1f7c97d07dd542e3c688b69d53210c4208ea8aa13193c3645355900a4d52a52c79f060d47e68fc91fb10c647ca43ac8752a1252948f682dd2059542615e82d305a240caa52c2c5058e411a43ac87522e24024165915890eb21d480382d722bd247e15e82d505a24842481c2c5059248f243ac2c1057e403a33fc6eb1071186e02885998e4a086a2bbc6050b32275c4f0875113c6240c51681870aee21d22ccc6050cfe186c2cc8187123e240c4f18a33294916662ba857d13c628ac43a458d8b32163432d55078e6e1cd432d5505a9fe231c46188950e4a20e2a81c2c505a247eaa80c79f019d53fe39082fb043553f6420884317e553b665194ed1a6153ee2a58616a9f34f641ac52bb8f1a152c95d54f78d5a1ac477b54f5900e2f82a79c80527e3222c9f888d49d4b21044218ea4a9e321044218cb0a9df004c15a54ed83ae2f82a75c54b291153a630086caa9cf137497b54e585521bf2a71c66110061ab4a26497d93be25f2a70c807100a337aa6fc64f03913e367c6898ea6ab4d5497054dd82ba260e1cd84c9108a4f0c4c18414a9b700fc4b554d98aca17fc2d254d7812605b497e54aba9561672a6ac82d1185534e44584cf26621cfc46a54d189b60ea45684157909e265a0a8c157002a0542a67c5b70c2d53362218cfea997200c43946798cf21d842ce54c9876a0ea441d54c78026025aa62c4e30a69530e33a8dcaa83b197ca0e54c1928622d2a5fc0b3005952f699b85ac93eb02cc4fa54bb911624aaa5cc7db0d8952de30087c30fcd50e6a1c85daa96b1e9430085e6a967223c26688d4a96352b446154af815a0ad2a56c7d910fd52ae0248812a9530e5429a54a78f824bc2a52c57310e9528e1c684dd0a69528632585e68ebf1d7c43f549f90163812a4ec54b2521526e42793a709ce221447088e5104e1ccc50554998cb2073a96ec885113a226c39987170df9382e327864d09b625ca704c04d0435381e11582849c0b223496e4e03913e1202700c2ad090531be2738a0b11c12eae12e923493b331bc33b86c9074a1b3435b8e0b0be2381c4ec8e030c0618045d58e011c0a030c32f854b29121ffc40194611c11525e38f8556a92b067c07581c6a92728bc0c454918ade196aa47c13d226d523633b818ca9171854a0d85caa9131aac791941b0c29521e30a897992f221baa42c9bb1379520e44689baa903202c09e84a9226951fe3238a4aa8fb1c8c2a9499588da2654521547b81864262a3cc16b013151de3cd8556a8eb10dc43948e7913e239aa39c6550b4951c62b285e6a8df05b40c8468b8d1617229f3c79b27cd51b62d589ba944f1934513546b809e1552a34c67d27c65192a33c76327792b662af8ad8a8cb19f4a31c763110951863b1887ea8bf073ca2ec0e901da00b22a7c06b0a9d) (ReplayFast.packedGroup 6 0x51d2b53c2752d4b019404c48b392861d443588661100618544598086ad471c9441a48b38b6a22cab50c1ef07f55776148846e90e328bc0c544bb884e21c225ac4bb096a3a4aaedd5dd2bb63522b4fc49d100a22d2a6cc011002603ca345c67329b11a0e45b86830d15497e2778a46a4371d5c3ae8a0aa3ff45e43f891f4a37b488495782c5237911a642188411d41119e233880510063a02233ce85100e3b92232c4652436497c234928a88cb119c908846523fd119e235846724ad5a76903886724415a6e2a2860b0cb55a6619b833508595a561d79694ad2f1b843748768ad2b059c09953e38c9a4f8a039c16b00e55a4e0fa81f1085548d691a85230a56490a91ad2350a4e49d2aedc4b52bb5221e2d2859f0e32204a43cca491fa611b22c0c6030d8d021e30286ab12390216443858080030214000808690e321c431b8878ad2321043588805093a1e3ab47c8d92d1b363c2ec54838336520a7c7c6611f1d2ad620183fb0fee0f02559cab3156a00b2563cac7159200b2b45c4f525cd54260e581cd0d325422b44c85710a20ef2b43c6730bfa1b1ab40c17309f607320edcb5903b630faa7dc6ab29f5576e25884b71a7d1c36170870c9603215c5804c578336315a450c65f1141383632f8e0c846f07c411b55b3897a576aac6c2632b65240e383958c88270f8c20947f1857a240a303c6070fe116b62a085acab4f23b4b4046258e4618923c9c88b0f2555ce03795a68f5302b43d45519808e55caa27c6692a314e9e33a93a685db05cca2741ff83ce07fa14bc1f3052d035617680d48a330d3428c568582d233a2b18c66b2c61186e1fc861aad071ae4a0f5681911e12dcb3d567f9132360ab3ec16d291959ee42088d48b6317b42f5856d0b6159e642a88511416255c47146218c121882999c803266618522f1c6a7016a178a50fc5ab143d59de0d081c6aceb182c2a2867d1096196ab39d26f20ae17049345671904a230a942d2852ce20f741f39190ace349bc95783e123414a1694291bd07b24aba494c80b12521862b37ca49128622cab36ca4912860d62b35c66b0d6e189ab34c1d314e1599e0e98a82accb212c322566389d614eab30c5430dee1b9433886290c4e052441a565f83a629f2452c8a50d4d3e3e4018f8eacbb09ec10b565b8fb61b2ab2cc6a5118d595e35c93792b2707440e98a58a2c7564c8b156559e923d541628f4caca707dcabd82df2b1d11d623a86a6aca317e4a45564f926206dab26d59905fd592e44c88c6ac9304ec8925647872a14f2b22c3930a79590e30585452c6f215cb1b564191321a9aa4ec5f32939283e2a38545141d58fe3cf88c28cf3150c2a28678ac7b09f49cd563b84fa5832b1cc67d0c161514427963782da196ab1ac67d274d58ce594854b165d512610283fc9f1f1ab4a2486189f133e247c79633231e099c7c156339f1e45dab18c6b70c5158be06080c31a0d189631285588f2723ac3c952dd8cea212c9d388e525ba2382ad5d5ab1ba203645d855ab81be036c5d153b381661e0cad54f8d8cd23e349d9562d8022006c067562b809e58a638f8812ac4f1ef43db86fcac4b1424115842aac47173c74c56219b6e36d44018db8ac3f1ce4137871b042e004411f561d9dd61e9c76e561b85620acc00996109ae303746b8561983ea07cc24247fd8ffa1bf29cec7890df927c602f939c83d307a44f856178752142ab0ac0650129584e37482b4ab070134ac156118dc2085ab07c0ad0561583638d960b809a085ab04c7710531581e39c823cac0b1c6c13f9603808e085aaf7c2792bdd58064f589feabff173c60455fd8b36026211bc6ed046e00b2afdc739048157e6032806106c157de6a8854b1a9557d60e98c10abb357646ab55f3899e3a3aaf8c6d3074d28263858a08abdf1ce4af6c065048157ae39e823cabd301ac11d55e789ae3adaaf2ce5901b62f02af1c5cf25d557860228098aa1b019411f4dab80ca08ea67cc739047d33be07f805b00fd1dd63ba8cf909a236aa3bac4d709a633ba3b9c7730eea543445c55dfa7425732aeec4c3097a12dc69a55db89aa13246a055c980ba5722aecc4c71d6d575e39e823eabab103411155d380ba089aae8c7710535573e396874aab9b017c19795c8ab97061403f55c98e620892ae3c0a729b557160e98d56ab8702a407a55c196c607445bf55bf81664bb2adec88511021d4c4d055bb8e9656e64f68954ab6f018407a55b5807207ea322c67d1109104e1ed83df234910462098645082156ce12f82651f3956c60e98d0ca6a700cc96b47918efa0bb49d2470d8e1a56bc9a98790ab5f00e496b55ad8b2a4e22a6dc77106220dfca6d829aab570d4c15a539d862a0dfc9ce8224a22b56ac88a83e5230156ae1e783cd21dd537621a94dcab531e9c46b55a78cb2237c470873d06ae108412155a58fee0ef2ab1c0432ac5568e33786bb1046189a2b5c7bb0ad6179aa07c8e9281d56862cb871900921562a45c65f2915567e09680b1005956760b984e50399566e823917105c248f2accc2b3057202b4183559780921c642cb85568f530bbc3d451d3889a10dc2278c5ca2ab3e3c8c7915504aa3e0a7c7d1d3049209847c751d39f5e092c8e9514d8e3e1c8c4614f899f12097c129826b1eed3e268a68265049a3e228a6d14d1ef556568bf82dd20a541468be82dd20a1))))) (q (q (q (ReplayFast.packedGroup 6 0x56babe7c05f062a0892acdd7cf2b360b441699070ab375f3c82782dd2b355f3e16f82e105aa411abd0d7cf2f424024171959aaf430b64bd057cfa2f2406416b91a0af9b0a54a4857cb912626c2be4c50f2e6e39cabe3c84508315f163c282b2af870e1cb1387e0af830e1429957bf8c12183441d57bd82d2502cbdc5357908611049ab468990964c34a0286970faa237a343c689037903ee347868701f606f2bddc8d91b1e1772bdcc16903995ede44f88deaf6b15f429f57b388e64bb2877d11f224a0f9c87757b1827a12947fd57af83ba2e8abd6c84b28c95eae31b878e8f0f1e1c15a56df82922bbaaedc4250dd6214cb6f54fb82da4da64279692896b12d4aed512389d64da2720c65f29f5106e3c3912281a3106c1a4847301a2390415c45778cce15da3b9c76f0ee555662fb95588bab17cc2ea5545908a55122c4c65f0b1131be42b8c6e902b17cc40a57a990965bf2bd3c3f52f4b1fdc41d54358c9650d2732c0db01b23992bd1c447086a3a7a473c4f711cd5e8616d900e9b7b2e6c03c8dbcaf3f014410d579d845e0a2abcdc88b116d42de7f78115216d36fe5ce80791b7d5e66307860d07795e5e21f8a12af2b1d842d057938042009c2a280f30bd15e463ac887eae475c8c64b8437194d1d563ad8754af1f135ca0747558eaa1bf28fdc2cb23f505d634f8174af1b4abc90a82c3248112362468eb4af171b9437b8838ad4305d404c547583ea5a82971d2e328ea325a039c22d00e55e263b2859caf0f037c6164365846a0d928f2c85709ce23928d7c8c7118a1e6c41c4fcf9f9e46bc12591e4aef35de4524497992f21862bc2c4a52ad521de3a3844d10ed5e0e73f848f1d5d5e064478a44aeff27344db9766a8632464a18802caefb059c0a0818aaef704d430b466d82721862317c9fb0c5e19b49c45679acf22382bbccfd308dd36866d08c5f089a325a6d0c44f08ae3682bbbc12f00a20552312c0530c49514e3269452aeeb26944aa4a4590822912bb9c05104255dc6224845308aa316ab4ac1412d2912d626184b4aedf20bc577574d87525d32bb6c2512b915dae0fa81f308f95da62268b8caecf157c2f98582a9271adc335814929265b82bb2c0bb036d5d8e27b92f0aec301ac120535782c213449ab575f8e3e1c74313575d89963982badc4d71ca95d66421816113c55d5e0b081bc90df292c4f7886e9313503c4c4899e92531ab449457198d5a5c62baac1f923115306a608a48a9971984a6553b98cca4ee214fc329053d5d4e0198200aea330cc60d854b18495a560d19694ae9f02340a281889ccf399c06d8bcc9337200c4cd5625ac4a10a2ba6c4ef2a494b7e96f85b2ae9701ac079570b8a965c2c56c5749a6020332521d4e90f7e24b630086950d2e179c32a88de8d0724b449889c314861a0a56cc5f315b1267e356899ea1b7037c86d5747906e4ad2ba2c6ad13355d0e33b86c685f318a417c89faa86f18e4a1b57418542553ab9bc43d0892115464955f389aa57cab85d70b2e6d5cfe2a59736ae7b2f5421b8be6ae7716ac73f57398b565c9ab9bc6610d5618522b3c8590acd5cd638f85529177210c45d57338d621284a85572f81b25cba416c82d103a1bf2b98c7c30c0217aab97c0db19115cb63009328a90f1984a4353ad85fe0bf43c593acae571e1c2d957298bea3c8aa1bc9ef286d5c9e2fa85d69e5b55a466249a38abe3cb44d154a789ee529a577c66b15dd5c9633985650bfa167a2b4c5450ad13a264028e88ae47113c2218e70ae4308ac92f571f8cd64c04b704799a7aa1e62a55c5fd0aca19cca55868a813b215c27e809c9c0f0e0c703571d90ae237ab8dc91d12695c6609d8928ae2f0af48d357159116223475b4873908610f443957138b56021ab57c6b12d5d5c460f4805d055d5c3e40188b4ac2f1214b0b8482ae1b224ca945415911e5054ad34799918e231440d8798ae17273c4ee57098dce1be441a5707809a5b22b82d27307ca465288ad115231249341e9911e9c0b26547025703852a0902b80c6ed0dee216cb4d48a58dee1bcc2a388a49d13200c744544d8cc25132b7fc06101e55bf6275809cadf710b42128853077d3186630807b16d55be63be82b8adef15542a9938900921c6414656f58f9a237ab79c08714915bc62d5855f0c8e279ab77d14d0aa55bb60288218add70144b655591ab220ff2b74c0a901e55b9e09783beadcb1b7c42d56e3847608f40378294adc319ac57794072c615b7e11f806f0851448e05c82b88d031df415b45cb83de07cc17e45c78b8e1a042e54f759eea448a928c3cf24a1489e91783cf244d4d0e2c99342933f19844cf56dd825e10a2b6dc72104310e3e1c7853cadb3036c2eb56d780c20252b37c88b2cdd08a62738228adab1b8437888329eeb06040c28f74ada7060489856d18e46013c40956a390ae2392b37d66f281d50663fb96a2a247506489154838d82520ab67c7a701ba1762b66c77d05655b2e390821aad931c9410c56c791662922a79c84129e55b1638e8832ad87485c8fd82d122d55b0644988c6ad7f0bfc44b9598ad7b0a841af56bb89c24bc2b5cc8b31492503a29ac3930a695abe44696aea6e319349b856b789c214dab5ad69d243d5ace267936cad63139c29b56af892a542a703c2051c0d5ab6270943aad571e3406285c8ad5308d43a154759086) (q (ReplayFast.packedGroup 6 0x4be4618937b2a2e30cc61a888d099223a443c52f9a39a260c5c2816906b6302c33e8921032201140aa819d2a6a071c274964f132b1804c0b498397da2ff40b091cd17ba0d6c605937b186654c46188995186a260c2199647173547365b5982717da2dac5ee8bfd06b6302ca6e9517186921e61cd8879131d38163008c2898df066424995dc94434f9c3e7930893a30d6c6058441087e30c44ca8b6a92e7223424a95dc9277223424b819908d91dbe0d08a208d0f1e7cb38463fa75e1a94176448b923a273c31d85dc86b70d6c0ea8b8481f71b042af80df01f6175220cc6c1139a2744323893b0d0d0d6e1ad8c3326f61dba1adc48b186225cc5f6843d11de1ad425181df16d619dc0b48c21083230d41ad84bd0f26222c5fe969114922944b45967717ba250c4d48bc92e6622dc2988bb30f160da41b88b9b040a0644ab183068833077c5b58c2102d2128c35a848b186223bc4b98bed108610f49ae9379302e37e45fe86990be2180460b8199096222340e481c71852157c28080d70d7a16ac5e485d7139627344e88fd3123a26144d4846f0c7e10641858530944313d497c49738ede19dc4b983a5186525ce3b7817314ee29d44b98bc909f6203a4b9c6b5091630c4477876f0fd62ff44468199091219dc18484b30bbe30d4ad38a4914a2101c7e98943135211bc9db841d051e0a443c58135176606dc05d830306d214c422983911735203e33b863dafda5ee22efc67702e6215c27f82ed27da5ee418f869f0d8e196c2ef938e8917122c5fe863d0fd62fb2384c84f12e518f64078c350a4230cc445848b17fa19d461081df16d605a4b4586cd1bf22f242f88601182e5514614448b89161484619448b901e30d425b888f0d7e19d424588eb0e12213c0b98c6f1492235c46a87a50c7a22144408a2118421d8c3a987ff14721ac40cc88b513760e642d485ab085210ac61484fb0c024e642f54c6f901e30d44758709109e122c4a18a218cea22043ff8a2080e301c411f4a21901e30d4475867506b21aa4364480f909619d498686930d2e1a64a2b81df16d605a40e3865b1bf24ec2230c4611136515a1adcbed0e1230c421e84b109162234231850f186a51545248a4b149a293c52881d51fa6250c4f789cf13522e1429881df16d619dc0b481990d6a11bc9db878b05860da461a86bf17da308440786c70d3207240e3850506b603c43f18c290e8a16ac522863113c9203e2f886010c0630a460b855f0b564ee456c95c70bad1c26384876f83be2daa384cbed096231bc61a94551492250c7e98407186a19d442e8bed0962122c44684630a1e29dc53a837b03321ad40c981d508de11b49db8b850ede0e843848169101e2484510813526fe06dc16780a305360c2428297ed2f7931be33a884b18de272c0ea8b8503be4c343668b6b0d261a5c34c85f102d2196ca2b81c70aba17943d280d70bb630a2637c94326621ffc9d349958cfa29dc53a96652c6a1c5c4ca8bed1b8a526c63786eb107526569bd84052cca58d438b855b17fa19f453b8a751096286cbd684612f521d4c5ee97bf173600dc3fb91cd179122d6446899511691246446839b09223812c13c1d11709609635c98238d9660863ed853cb03f1adc51796e0b03b209cc0dc71510fd5e062669780a73b0ad426e82b68dbb1b744f94dbd86961ce49cc469b8c16183434d869d273931866308dbd00fa01dc60b4c6198c23332c0cc5bb0af614fac0bc6770d9960562e785fa80df05b433d8566806f00dc120806f0cb5577eaef8200a81704442e78bc6a4b7502c28540cb819602ac0e351858036004c04c43d787ae496cc0983e7079a446a1ebd815230a46941eb9182a30b0f3c1f49184b02b43b487883d121f1604e92d911707aa44d292dc3eb07ca0f4c92d58118b9e307aac7c01b00260252abdd57b2b1e0b8c1669006b01f1c441f5803d04016036053936701c6244c4af580b8e0e080236bc4090dad60264aa8961300f0894003829ab00b5594ab1859eb0071a940e753b791d65e6a67bccf7276e318ac00c9d71c815ffe2768d8499ef33dc9bc57fd826a59f2bfdc7c30fc933de34c8b9d03a633dc0b481c70cee06440c680611bf25782bfcc1c700c257821dfc6eb077d51e60c694790311076e0ed81d983c607645ba5187aff25fec87d83cf230d5fee1f283cd22395fe68d3913707a64972bfbc0270032033a4bfc02512fd4b661fb92d8906b1c5c43d8834ac9f007401180f693c3593c4f056f9adf20c1abfac4dd2f815fce4059526afe3066c44697e10b565c6abf7c1ef03e20a0a15cc0b3057150ee146828500ca090a492c4f9034250ec97886592766073a36bd339124a574c36b83a6afdb567c0e451e3843e478a506c16910962832acfc191031a0184022959eafd7011cbf4c71b04315f9e05982b0afcb183c304815490e31bdc00c83bf02aa4f8c21441478ce2051c43857e38fee0eeabf0c19b02c2131c0de56ed87f25bb2befc05b006203fc04057dd8e0a07a429f89ad12995e8603080972b37004c07b5499ab365e822f1c5e329315f6e03d85f90011575612795d4afb31e1415b524fafb2461492d83d9249d5f66bec91a5078e49cabecc3c5079a46528e6c433043e0e6c8e657d789ca14da199c21f06655e4642688490dfa103cbc857d58bce17ac2b680f2afa719f444057d184be) (ReplayFast.packedGroup 6 0x2c928c0c10702023d3a882c8031a5943be0b58a28a1b75cf46064f2fa5be1a9a792c2cf22b1373698d8dcd01f5375e2338ee91dc6202c7414dd58b1e019c2b74dd38e225d4a6e8c1f103e60d826e7cf6502263fa26e6c80329e925d6278897498cf030c40a4ba397465ebc6334ba397463c946ea85211bae373c358940527ba1804ab48dcd1ba2374c2a580c30cbe5ca440a89c100f61fb40988e41026a51a2792c6770d9219dc1d28dd70d6e374c40186611b9e605c6fc85f10c0237346e8951b17453c869fb816d124201144278677261a51949ee86932d413a9611c97c52aea237a3f8cea5123e1fc48f64ea5a2e24684161915e986b200c99893d9133d30ce2259754986300541e04c2989be13941e04c21984221a443292a898434ad443392aa982f098412a915093ef43bc4fb9704981709ec0c44bed87ce46021e8c3d1249d0f561ea83cb07c2460a1ead18907aa49325eec27d1b152f262fc85898a9616225d9c79b29a92e6e2af85f701b650e25c2c67d109605a49bc86930d2e1a6432d94572762071a5b5c7d108c1264e0b4967692bb1e9c06e942b11a5232e44986b92f96231c465881d27ce264a1adc84f085103ee07d8bdd13a230c41ad8c0b00b2105461a84e11b0a30cc40288372d5a195411c8bed113e448ca909517179230a407c8b8501be550220ac41501f62f744e88c3116d61ae44ae4b6b986620dc40284a9256925764ae8b9b186525761ad8c0b00b2257426d80fb13a24de45b58899142a231c38e88390fee12040d09826973703ec5ee89d118624de4a168b6a92bb0d6c605937913a203ec5f68bdd18622dac2278669082a0164a518bc909a653cc6198899304a231a20ac0fb13a230c402c835b181623a46198899279e4dec35c88c72a5246bc3cd86eb2c8e2ecc60b80fb17ba27446188b9b01363184ab787690e8e07e47c140fb93a230c402c835b18163c945b586691e4212bc26e84db09c2137c5e48bed186a3a945c2815d082a30cc9e786b9182e308407d94e91851105602c835b18163c842708c3513a230c47928b6b09b62fb4221815d09be2e1475284dd179212bc44588e92f1e257452587ff130a5e5c20a8b9b0732512493a84ab17653c961ad8c0b0a6e3c945cd835b18160164b428b8513a230c425784dd09b613845e48bed186a4d5c4c28a4b281e4dec6194f2586b6591c6054f2186b614dc6054f1f87fa3c769ba85329c0b15449fb804502a92ff60b684290cfa372c9fd8717299129de36f87391076220a4e8c6750a4227446194a7584ee33e24e8cc2106b6302c36696450a7a2ecc00687db018e260e25588b98f1a41c202cc35b1816591402c473586b6302c02c838f06b6302c45c86970452260c5cd87352bd608f442a88de8e6b0d6c60588b90d2e08a45f6873518662ff424b89831792087c4e891d093070d6c8918c0a91730d6c6059517170a4de497c473580b21ae4b86405980b230cc1d2835b1816016461986b917fa19cc60b8735170a5ffcbeb86cb186a2fb42f8888f29d230a46109545179221e627492fe8e6b01649dc8c32898f224c0e7d6f5118d01661ad8c0b00b2073c61888e9186a545c5c284c70cee4be2263c35b181601640e78c3111d230d4a8b8b8517fa308436486cd1bf21a5c2f88601182e08a48918c290cca2fb45e4855f0b56131c421816101be10642eb41cf8d6a2ff40cc8675176612544468a7714ea1b2436686950d2e17c4610800d0f1a031c0e78f1f20c23c7443c88b90ffe4e9ca61888110fe30d45f687351092132483d93dd0c021f443ee87630eb2305c614904f17361bf4aa2824f0f122f241a4902890f31ad44c18a38839f2ecc33a8c21018e1e3436685f10d6a18043eb8c2910fe16ac3ff85c927b622e202ccbb300b22ff453b8a75039e30c433a819910f230cc44686b50d9a308400696af018e28e47928f21130726ec2d58e0490f319d435c9671104a6074a1244cb895e59ea0e7cbb3039e30cc1ad8c0b26f62dac5fe849303a22e14beb927508862fb20e7c1cf170a30845fe819b17661254b57878d001a28e452080c712ee24bc0e896b32ad62dac61a81350cee4f8c36686c9212e1a5cb7a41cf97662ff424a835b181629dc53a9517186a06640e78c21001a5abc0638a39148225dc497898f2ad62fb40b99067101e06045b541cf86b6302c25784e9281e2f245248fd312e501661ad8c0b10f24e3c43c84cb109e0d6c6058bdd17fa2f2486d8b8502e613942148f2f16d6054409b898318665ffc29a8c3517661334148910505665f9c02c81ce9307229c4c150db899621e4427852103a22dac0b697d30c8a51943a9875910761fdc215823f00ca4fda797c84f02da5f4c3229465085a10a43a9823f003a4d924c1c84f298619d444287630eb220ec3fb95da899721e45ee8bfd06b6302c6188983170a3cbc9f68c33106e20144748c3509ce5a8c04e87bf179230a407c84cb21b54fb64c18b8527734dec97c538f89c64bfa797c983170a21e45fe8c3117ba3cbc97cc1d116d53cbe1ad8c0b1e5e30d411491cd8d2e4de2797d37b1866201442094d2930721e45fe8bdd06b6302c247819909ca545ca848c351022035c35f888f26f2364c3658b6b02a2305c2f894e9026e308461486b30b56157c2eb89cb1e5e247243ccbdd17fa0d6c6058bed239a260c5c28199091e))) (q (ReplayFast.packedGroup 6 0x157c49b86470c0a0c622eed84518d5139e49694e8883337bc2218c74861b1e9418687bf0f822e8c86c886b10ca21844349517098e55a429d8df9095e138427384191c22386c7128def0a96110c2208c750262605cb7b87d12489106620c8e0f1a0e37b46fe80df02c21774bf04419a1be10646878d0b1a0a384e3588084883316ac35e80df02c2106470b8e131bf61ac4302888d0336439eb8d97e08833157c20c8ad8a1bf37acb858df0a1b3545c4668e2b1a1a389c06f853b1bf212bc27084e71c2a387c6ff8df30abe17cc0cd816128712e6eb318ba2861b1e94a8b88cd1c561efc3d987c101f22e8c1869569302e14ec6fc87d1001a12bc27084e705662e6c43490d92b560c3c5ba962f2075436643490d91fe251f408c90df175a03ec2a58bae973734346f9816117350c36a8b87bf0f4a131c4668e2b1bf20c3429d84e73112533286cc86910ca439a186c30d063355a463b430daa2e2334715830d30722ed2186c7c11746545c3df80f9119a38ac4348443308a215c11484e71d4a1a5c36587d1061a0c3c18c9218861b436418690aeb08b6114a66588983a231ec63c8c7118e631d4401970ab10f131c4668e2b18f631e46388c7318ea22acb8544c7874a193435c84c70d956216aae8598b10307745da587f83a22d62a66cd0d299a30fabe6c601280955ceab98a25944a5f32042c65f0a9617cc2af8084accb07844ec4e2bb0fe1ffcc409569280a59947118e310be2180c3008e191c562ee47eac54b0cbe3f52c41c1d3175d5996a02966526f21a5c3e89456b10319d4a0286c90d2e616442594570fa22212c3fd3a70cea21fc3a2936330fa38c4c2c948d280a064409a85f100ea166c71188a11c3161f69948aef2cd6014c9a1587ba8ca1d8c1c597910f2a1edc3f0587982da10ac26d8524a5b31fdc96c58778d2e1e22c3ac16d03224e3ca86587382d60642c38c84d0ea62212c37c4e32a1961b61ca946528c21d8c426861b287561ae274853a92b325641b1563dac7a0ff2c34c825296150f6022943cb0cf02a496a48238d7619bc4118dc887df201c21b83eea86f00d4a1b58658f661e224edcc171f15118642584610c8918ae3e0850113b618ac4715863871a598ac30c6972619617e8e490b5064247b2c2ec54b1029616e0298554b0b331f40ee8bb8b0af13b489189db0c571a943155471847a57a411d86ed002205c22ffc5ff28e161566358161187d614e0ee80fab0a307745d7584f83a603eac26c7171066612e3758768979301ec5e45849976a077463c584783a62ed2c22c1d7174d2f263558bc8b08755bcabf88c2b0833d6c3eb8f5cb07f074c5ac4e299c5623a471445a78b4e061ac1ec697045160ee5dc88e9176d60e60eb8d0c9c6f38dc47588ed1c6538de71a88ef1c6d1c362df870c97372ed470a8e27032e2e6ac1bc6011c51362635d88931b1160d6a7487bf30671a5ca2b58318c02386a0e1c1c3016260bebea80f8b05b326c3c68ca2b05717a43e455b98e32512a9bbc72f04ae4dda1a0c3412bad4c9e397874b2b724c9a48ac7310b9e038c3d689a5122956ee338862683d30964397857d0e1656ec0f446d782561b5a113c05d0e5e096411358298106243648689ed0e95609e39790e0acbb011cb2e58078caa21f2bffc5bd022e304abf6c0c1018e2d9abdac6f110755ebe0c185c10c26334abd4c0c1018e308a974c6f10f4520062b880968c0f5174974439d908620041ce8606af2f4d64316575583c2309aba9c33f2e955cf633985fd27be51c2b48d6911c81510e17686a5288506f60b0884509aa06f2b99c55f0bee176aa0bc7a7282d5aae2d596aaa7e3200c42093f089b319dc26c570589ea0cc2b76c8952865542e35a84ab2a155ace09c8616ad431334637569193ae272456c53dba7b622dab1ac1a10d4d19b6357866cac671ae49c555dd89ea4c4aaedc043012e550600d80cc91b71e9c46d55218d66030cb94551b83124f8c2cd8644944721fcbe9874514454b9697281b6a9d7199440194eaa9eb02340c749e5911a181440189e514825d12a79c55f01ae272c2eb54dd8b56521479154d58e3221f2a69c4cd0f4e223c46d54c982d2203aa4dc7252dd951260fa81f1084950de38297b4a857068444f84f909054dbe39887710646601a4f9d33926fe4c9c36a89f2a2a74dbc8a982591f9d4dbe0fb82651f9d43869b78224a1bb4374870542591da210446c50dd9ed615f486e53eda566485c19191e0a5b7201ca2646858d5a200c96d45dd9272273c49b86c10abe037c34285dca5fb213c33e93fb11021c5cbd2409381264bf2199c37306654f660b381411241382e43a82fd13b133eeb3a8b3894474f8ca29813500ea22822bac8410d7e30fcab486691a16181435781391c1633f467d8cff02ba110ca2687ff0d72288c6c98d011a0a263c5248a4b0ea2248c32386170aea061a705c807089e513267dcc3f2ad2342c09c88410d720e946c985371c1634142718d0119f652cc52487511c82341a78fc3a909b6291c78f847ca7734d343be8325056d08b6146828b041608b4a1840ab815603329d8c01f004a03da882d2f92209121e0fa81f3090d3f5e693854b1a5906f6aac81bc88db210c2368fd7286e26429abc80b09214c6e97c8d2ea20b441469852f9a5f235e44058d72a5f320144038d74a5bf1bc41e051afac66) (q (ReplayFast.packedGroup 6 0x203e0a4862c876738141d9835a8e331c646f28e2103c615c40de94931c5e0c64006854b176e030c84047198e3238cc0de83c3176e3884ab48e2f106e0034403947a8eff19d4a314719976e1c640e98d0e8e332edc33a81dd03c2078c63d89d90ae24c3434c877e8bb751f42a9871910fd160e4de85c883c737e40f144158c064ca20f1c1e3082a27620f1c5831c2a078c0de937b1c2e383cc0b93790be2180434c8bad1c22074c2d58d052a2e05a40e48e1909d22104445895d1745160e20a89d9261a1a640f186770efe21845d6441583c22eb2186c661100622ea0ebc6010d9906f60eb81bd26f6078e6fc893718e106f60eb830d037a37e470c41bd837a075c4748df91c2d075e0eb841503c61ae42c141e3a6f2078c3654583882a075c0de830d1c5226540de830d18fa23a463d4415882a1ae40de830d03ba60ea20ac1d729d207745d841e38c0231d20ebc55f037a1994186892d101e10542fb80790b0626cc4da89c9137e075c0f189d9139a21e45d180dd0bb6175c3d385ab1c452736a908d0683c710540f1880e882b0c345dc880f125a06f447488ed082a55a45d78e2f0be6273220ac1bd11da203c35c86cb0be224b45d789cd2ad210524e6c6b30b56157c09c84c72d223834a0e807d0f4a1e9c3a29390901f203c5ac81bd139a23a49bd8bb6939b0c345dc480f901e273409a8aa9125a06f433293790d52062403a8c669553203c00685ab125a157c0de8665061a31f447686b3018654844ec8815137a01d403d89c902625c9c1ca810923012736ab485f7101e24b42af81bd0cca0c345548aab139a38c2555c1bd11d24de49bd86a91c5e185ca0d9520955317dc407892d0abe06f43328c77139b383406188632911203e4078c72925b55a449681bd061a19dc407854b1c6223a41d28e2e901f19dc0de830d074a203a496c92d18ee152c639492db0a6152cc28480f9c4623a471044c78d5e199c9e096b2837b06f42638aeb15ce0c3471a89cd26f605a4c0b880f26f238cc71b85f10d32222c4ec88f91c3e13a46f98df90c022e8c4968e14939b06f42639848925b551471344c78cea38ac9ee8521125a501436485f10c021a6426388eb1116276443c88f917461dfc6398c7118ea5514635477f91f221e40b481c712420644030986d2bc1131ea0285f12ad24f747108e17176e38bc2638c7b1446030c3bf492d8a4219d40ef89d90d92501443c8699174623e4c28860127ba24b449bc1dd175924b671581dd176e2e9c5d888a1911621ae42284d30ba9217e04d97a10ec6516c0e3477f8ffe152c32f94888bbb05cc427931e837b1064ab481bd27ba34146838d0b0a96197c2ee8b75280a17e40618601144634243ff94888bbb06f49ee8d051a16197c683854b0bba343c3588c3f2d6650144ee860116ea270ca908d088bbb06f433a93dd1a0a341c5558aa92d061ae46e488230be218043ff8d0b16ea3f5468441bd8bba4f747078e2b032e1dfcab48baf280a3c8470e98311bda197c06d81bc8eff074463945dd83a64f7471586bf2ad217745ac937926f610545d694051e421aa45db8605032e197c3008ba711162ec442281612de11776ab493dd1c561afc33a94050a421b243008bb7082a2eb43548bb11116181409c81970b5626ecc0044e7b0fa21fa263d4050a4260da186c4c7061a5992263c30d13b2131c4668e2b176a23bc5db430d89ce290c18644e78bba37e45d6430d8bba545c5ba85710bba0c34a8b84e726f255a434b80fb175e0c64891854b01f256ac86044e78efe1b042af84e70cca17742639569176e2d6407d8baf02b618143558803010a5cfc42f93928eff2ec42eec4e7061a545c2ee8df9148621ac332892d0f822e8c07c877f11421774521892d0f82545c1868df910d6139c3328ba301f21dfcad587a50bee430c0eb87cd2ad231dcc4390c48eff1e946848c3f0abe17dc06e80790bb6430c7b389cd0f9a1dfc4db8d07218a3fac2e09766925b1774521886b09ce545c26391e5125a343c6848cff187e1af42af884302ba1994ab48d0b1a0e1814401893393c6275cb9f492da3ca5aec27385dd148621ac33295171142036c0eb8c6b18da615442195592fc122860eb8c7490d7545c2ee8df91a0a075c63845dd89ce545c2639569302e37e42f886010bba21860e98d048bbb074c6878d091a16341c2c3c0c329d5139ea8b88cd1c561066c238d0c8633616ca108188861b0c342638395026255a46fc831910d22194220841923ca139c6fa8df11bd637b47098dee88330c341ca813106321104a8b88cd1c561f54c0b86cb307a177218ccdf9071a2e8c1ca81312a2e23347158d0d176a385470f807b01b217e418c87d50f7e605c07c809b1ed50c664668e2b2ad238b430295171a1a1b042638e3329ee387cb5d91e509ce37fc6f997f11c4d0c3618683192a2e23347158d0d2d7637fc0cd84c71c66223436091e51be655a427396631c5a387ca7b8e27174618142d580df21cd0c665cd886510d20c348f296bb2a2e0c649bc95691bf2139c34b86a911be4f8ca298135083237ac6f88ded010a37ba20cc0750612605c2f8886b10ca21a420c861913ae277449989b910c2161c450983090c334146fd95ab2fc1106607d81d31a150c66435886123ca5aeca8b88cd1c5637e4a6686c109ce177420c81610886037c6388c6d2fc2) (ReplayFast.packedGroup 6 0x4de2584c6b10c0a152c32f948315fb26f44eb85c315e722ac30a4a0d83be07045068aaa95c7202c4a54a0d941a148456096390d7a066457181e114e216acab48a6115062744b79879295c707845424ac1911e22345a94aab83c2296254ec1e114b528360b4967492e7152c331969115b205fcbbf46798c0619e231dc6bd123a18ecb6c45b98a86006401596312cd620a40a641c183822cb42dc81df1539249e42789268b73361433b81692d3616e4584884f169655a45a486610c0a25cc5a781c1165a1fac58c95a714921d44203888f0d7e1abc2448199123a107409a8617036e16dc59f45b9941a25cc5a781c1165a12f433b8169080a5c042908b4d11d65a6c41f940d1492250c203888b0d7e1814356818d094604d49db8a731632066448e81b70b722cfa539c169004e0084b4580f72ced25ce33b81c1165a182c2a29637161236140b48d8d074a59d4b4d8b19169a2d2c2d3883f087a23bc5a494cb100628b44a19744901f20a440748a58ce218a20e0cd9903811bee00c802b2cfa3c7c0aa45a78d6e59820e0cd8515822d3437d8b4b038223a453941c195822d3437d8b4b12e62bf458c81c1153a05a456985a7169107065608b4d1632125c37d8b4b15562c24421860b08864d3c5a495170d6e19ac5a788a52e0213240e0926695832b045a795171ba52b0637d8b4b26f62a745558b0902ba110c35c897315fa210c01586f70782006435f8d0f2ad2364c5a4814f167636042bb480f8ce2203a555c97315fa2c6437d8b4b0c161514555937b2cfa19dc6c38b4d026a58dc5a48c3511d22d3a555ca9d03a25f5c5604a73aa2e2d3a4b9c973141b55a45a4497396321bec1e186112f162d2c40380190056055409e848f2269249e33a969a8df7148437d492184fe5faa37dc9211612253c37d86e50dee20eca6149218df62bf44a78b4900321bdc01586e512422a740a9813b086a14845a6883b10164492490c6fb129e006401589272cae248456049278df6253c37b86e51076006401597d302aa4f8a37dca730df6074c56046fb94e637946cc8b19129e29cc6f586fb169a125c584819916921abc506880d169e04d4264964515c603040db8927131a25cc43c8af28df700ac37b83c10df62094b3895910a7a0bdc5554deb94e658e46f2c1dd1539374eb2b8ac09b333664b428d859b0a2b026e2c67d291a19640c494050a7a2214a8d828128f1366654e81d10a6e137c5604d97909e05ccb4d4d8583a629ca687c543026a04e4b188b489a131a64b2c47b1913234223d7c7af0daa1ec2684cad1118d341635d86269913031c0608c26990f4194434908e8e1f1e743874c85867e4e62640c6b90d8924563b6891498f70f846e94001824215fc0004c758cea21f2638c7252f4d15862af85612979160e35e85ab1376160a633c7ff1445169e61a8135291913b6b2384ed1bf2137c2748d970b4e32040b493790cee1a640c897f90319169e26f84e909da2efc6fc8e4b00f655a47278e4d09ca390c0ae843f0272197c2d38e40979f3e7c5e3c10d1ed12f16054954b2a7d2f0e3f996e510652ede0aa80112b35217e030918501ed13b66fc84ed02d24de4a4686770d3206440e380612c8e57822ebc65f0ba3157c2a585ab2ece4eac2eb44edaad237e427284e909da17441d286b929d2197436585f110be07746488c85190e322c64486bf111e066435580c30a961814a6e485f977a2f3c5ad80fb17862f14a898bc702ba223c42281990c0a1abcb7845d1aad237e427284e909da12bc42f8bbd179e2d6c07d8bc3178a2f340ae86bf111e21140cc86050d5e2ec4331813917963904a0289d70c0227244f189bb178e174456c485faad213a427684af10be2eda62cc8e908864fc25dbcc7103ba32446468bb11915217ea02885f0fba14f242fc4e91bf24c3434c8675280a180442f8c59176e61c434b869509be221432c81c7276214f41c987d50fb62e8c00697e72ca61e24abd957f0e4a085c00c89a098b319d4c38930d0d321394274877f0ec60e541458659048601ac0e34bb7a61a13a46fc94050c021aa4ab4946118ce2edc62c80791b31319e0ee8c85190e322c644854b0cbe319a638c1dd191d2ede03b807b19092ec6474940f100650ba569c14915a52eb60a4880c9047208c2a195a2974f4ea49cd492182d205544904b9b9efe09448a84b7596ea447c0c28f7096eb06040bf8faa95572094b38887f303a58f429e4aa98d324c32522c25b2395273633b819083b706cc0d8900083b329344e78ad8839f073c0ed871903b24eec4dac3a50c9e33a22b9c4f91b09076629081d927764decc248441136907660f185212776545c9bd83a503b255a432e98490ae607740de8c6d18fa13244478a450e8e26d6b2381308ae706f45d48bb916b203ec26486bf111e263c0ae86050d5e29145248a4f11f61d442b996b283b321144218e34839f073c38c937b03b1076e38c937b03b630fc0ee8b7483b7074cc3f41d9974e077463541cf8e3207644da8dc5112627649d781db0d72224c42b8677039e1b124dad37b30b126ce33a93c8926f152c840492d903a5bb22bac4fb2991076638c86b926f207645ac81d3187e5f5c9e989d883b315d449681d88aeb1c6449689d90a4205dc0e881bd0aea3432496c1df2fae276245dc84f0efd218642794628e331c6463d81dd176d)))) (q (q (ReplayFast.packedGroup 6 0x2c3c22a93f093cb12bc287860b087a23bc9f886ed83be2a7a348c6bd15462d445868af51d522cf45a9860502ba1e9c2af864714965092186c0fd0b7221740b4830d0dda19dc34846ed81fa4d74186c0fd02d216e442e85870de61bdc37286772d3620fc4f28b130dda0e945808b1f0b4e10f435a84a311de2c6c41994e3061a198440181352666289c9bc8699038e2c5cab185c121311bb62c385b913ca2c4c0b486772d3621740e086f70dda2c8442d83a5163e169c58b8b1b13d21b1c2f8860314c62c5453994ea93d3204425784a30d09279633b885d13ca236634c93788c53189c1fc86288d231facb8046798f4e130446c460b93d22ce2229c45313f91716a1f84538cb2363207ec0fd15921ae42e28abb03be4de454340fd8b8a2aec2dc885d114e03f42d381df150d03f62dc85c51576161c55b80190c1600ac2a2802700422b0c25181df150e19dc07e843d08a611245598aa7156258dcb908acf155a109e260868481fb171455d8ac30b7223bc2c38ab703be2a1c33b84a31006198445386f710ba1b9441980190056009c376802106f62b3cb218ab310e628cc4d494a701fa2ab412190e9097247a418a853086f7200c4778841084e0dea2e2c5c5158619e4564937b029919e62e28ac30d6e161c55b85b910ba070400c80270042229c2d38a871b26528c55f8abd14b603d4066809700f2030c5448f448b8b161c55b85b903822afc2e286792e165a44401813915924dec54345c58f4a5aec2e28ace8cf337e455e45b98b0e07042dc869115822adc571855b159e19e45628abf157a1484564888b129e2b0c0d585c58f4e528c55641ab95b2272c4df86b30b561af42a59691010e06ac2e24ae38d222b0452d81e11575252e251894a95832b042dc8aa50d321a5c550959300321bcc01396392946591415a94050a7a371424287dd25b221fa562c5f128092b0698685b8954b075459d4aa18b0e074c5314a998a8e182c35c964094d71ab424e8ae28d2329ac3484a7381862c5a535c1e10b0e298c53981df14b11a462dc869114d6161c5898a7315811a464a79517003219d433c8d970372161c0e086f700562a6458b8a6316422c0c1e08691151e053c02c4a99804e008439a84df25fe03da54ac26904c63dea49ac84b2f6d1a46b1c89350d212a2606d8b4a8b7329f42dc81dd15411cd60d0952e8b7329f42dc81d3158916e62c38a731639161e2dc85870e6a2a1655081dd14f91cd639a85b90b0e4de433b869913ca597c56249e7895e4ff24b9c87901ed161e39a85b912e619dcab493791bf21a64542858701f6074c56189e5aa2e23e44f245878e6a4de434c98170be255a49bd86770b7207044f3967d1512161ca8b89e4951307042d586f70b721b94419854303a629b4541854b10062c2496349e7838217c439a813513ce161c2d581d314da2a0c5848c348b0f296c55e858715912a1639a8a7126f21a644f381d3157d28364748b4692e7564c39a81c10d7a28344b98a8715322a5452c81990d66545c2d58aa52ad2223c54f86050a962a224b9ca0d0032564c39a8463038200acab4814f165a0166ab4854303ba296c53680592a2e152c4b98139150a450c3d388d109da44e25a5c0dd15592d26213899a967f180cc0b4a0d8a8600642a280210ce628343018b3e884f109ca654aab83c203ea0a6c543003200acb18966b105e05324f4c1df154927960b497008e6b27a42dc81c116922d2c5a68aab2ad21acc2d581990d7a07842318735150623bc4f24aaba6f6077c5554b4b969207840ef8a590cee0e942d38b4a969b07845384b4b950a2a0c07d84b717612d260f08a7c967f02542cf49e994d62b0453585b91662070400c86f7004e1b9433b83a51652033459a85a70bea030c24b8b2f106627a4401860321112cee0e98a6a964b04e461a4ac7ac62186cb354ac183ba2a42544d4852a4128362a185450ce6180cbc449e99652030c2fa8019004e033459a8b3100422c94a758b2f0b4e2a4404b80791ea9274627f93af02e6600a49ac1c10de6009c376802109da13a406e87a70f9203dc12190bd218e10248544931aca655ea1b3d24f06ce2fb41ea4367a49e0f741ea424184820d9a348c027004205a443c80f7039918ee33e884f0aa261d4c3c8dca8b7328340e085b913a229ac35e863b157605a467d85210332223c59a86b5092e2ca42d580c3261a1a6435b81c7165e035c30280870d22272c4989727036e157c09a8b252a36605a31dc63b0a422cd231dd639160e036cbf08939139e24d40cd888d165216ac2fa86b10c7527462dc93790d32279c4e89669157d27460e085b9302e4de434c89e713a218142d585f10d524dec35e80190056009c01080cd15122b1c52d8199092e2234061869113d224c44e181b72a4204d42a5951b15792a26b3386050b56520c4eb867903a6150c536854b161239040d7908093a355a456181d313a1279e013802127fa05a427480f7038d16e650681c12b262a742dc8b3b1512614c59d81c12b26283454e8a8913ce077452d49e783822834ac98a9d16762a2433a83a52a2e2b0435586050b561af40cc813913ce1fb4720867903ba29b2544c5ab0b7219d435e8a9f150e0664a8b83a51b2e2b045528a8d010e211452494d310f22a2259dca99165b07745384a9d952207745354a0d941a075454e4b198d6e) (q (ReplayFast.packedGroup 6 0x372a176d1cd05d91a960e98c0e85db1a9470b91e505da315c70788930d2e4c34ab48151106e371422784351d4d371609b81d125f24492352c2ed18ae064c44981d11aa90bb662b8e0f0326224c44f95171d6a123c449889f1d6a226c35282ed07763a7cbd18dc498af385c70781931126332462b951718a5315e449889f1976123c444869723ca32bc62b930d19c5385e70b819311261a5c70c93791991386634b88931c2e4de4a8b8c5303a62dba70bc1931126227c70b8eb52a2e07446a34e17aad21a5c0bb81511c1e123c09b88dd0326224c98685371c2b20dc6eb91349c1f064c4498e851c1e545c6984e0f912647347074e13802a0262708c1d317c1383e0e88ca28327064c707889303c22f82707d1cd1c1e128c70888ef2e6e49d2708c697261a064c0ef8ca09c1f1a94176819303aa07845bc47018e021db43a496010f55380e02f872f062a43826fdc71711092a261e491368327064cc308a89113e226c35282ed0776127434b8dfb26f2143c739924d03be32e41cd8cac9bf71274477844924e92a260c988890d6a07546fd8a891482277c9b981df239a55a46274dfbb0c207540f08b8688c353ecb1c84609bcb37948ec42f98cd60be26fac6b503324b949984def80a25fa20c9c19303aa224c34b81df26f2314a6f5d1c9065e48fa208c7210e3a0f520c9c1931126227c34b81df26f232ea0c9c89f11361a9417683bb1126126c34b819307364de40ef8cae83271a9417688930d2e077c0c99379195d064e44e8893113e222434b84310962064c929899111ba14044c29259082237ac9bc8c8e9bd70cbc19190bb057247f26f2c26522a1378627787089ba719f46e54dc5873649326e1c4f528bd369e0a8948e9b47229c0e74da1869e5f9a6cec34b2fcd33ae6ce84d519d5088e18b82229b33040c6c6c31d06fd33d66d38dc309aa33d24f8c10313e12d2e18b8d8c961b094c67d43138626575217ec2fd037a2c32381c72d0e0609a45a54d9784e254326c6c24f0812088e39882229b0b093c20482229b0309a41be4d0f8622574267dc72f2f9d33be024962898f715c404d4c75862e5db2561c57d15853166349864929712fb640588051c592d4e6f188031bc12d463ee8884969f06145604b4d8d2619243644b4b90ce1d222fdc40915ed14fe32486a688ff14fc23f85fa935f042c4d74915820a24524d7c5bb135d2d1e39895cd167b5dd43d64b3b8b9e2cbeae689531226038a596c2bf20e10b5616a8b2d205a0b348234b2d85c60b3c8f642d5a09e47d4165923c857b0af416982db0582459a15ec2d520320af481e42d585860b548034627a712526c3134b218e5a00cc132857f2a7a4b5a3c7c4a30f1d2c7e0e98d74963b11446d14b1784220c1258ac291206d2c4e32f8fa8961f1a542f349f793ee420496185bf25892ace2bd97fe93ef27dc96585bd212d27de2dd85c12115275605980f288ef17e47e54413986e23ac61c43dd8a065c7428443d593ee0f7420990f107c244d21e8cecd0a963b921b3c36707aa493a1b3c3d106cd0f764fb841307b20f7487c445d8ee20c8cae4845d053511d623b8474922b017c48a434184ea0d024d7cab30af626bc4ea9814922b0cbc0508914961b14f491a8e0a961706847014b079cce0364bc34b038aa651f4a6a4b01818e420257ac8032e7d2b8e2be8fd0959f0ca4c064ac9863a502a561c0352fb92b060188cee8b731ac42dc40858d56021255fc89d30c901ce0448072957b198cb594abb8cd6607a55bc8571d492ace385981895630b4cbe84aad84c231ea553c84b18e919b6331866c954b23a4a1448358fe620d2551c3512f652a8635c94e8950f151c5434a9f85ea58ea54ec2fb2b052a6605c972a8f0f02e43c34a0f941e0082548c87325c525e6330897890ef199443b4a8f91d259ba544c8ef2d3d2a1ebc9802095071ab4a4f4a73aee23682538c6b92a5129b635b971e94c7130caf94a6191a6296e6c7973294771ce413c986f2bdd08d611a842c9467010ca234a27827232921a0c065068127f68cb918f10c646524b9c1f91efa463c12c914e9267077467146fb8dc25ed2376c1f30026009c05981708d23085410986e100260ada305d7e70562067c0e545b98bea5aaa2c3c67b011e062a2b7c3532b7d07060b996fa829b15c42b740598cfa5142010c021154a1bdc0a686e50b72217402c88330b4e564c0104059829a016401085b903821af42a1966b03a637e4541959314da03ec53886fb0abe199430288032e7e2984bac89d6861b198430286bd0abe24ca0a6d657004103f635c88992a51016655080218b0e0704186802101fa182c58986b91b260064015814d029e2a3c02c8b168c170c342c3802103be2a3a07ec0210b0e16e407e830d0c162c84547885d00321bdc01586e5163e23a4ab48b1b1066053c40181392291182e547951703be2c4a010c0fd0fd6008222ac4431475008607e830d034211540138021153a25cca9744558b720c3407e869103422a64ab484550a1e182c37681df14762a8a4f4c7db0d991a4607e86910cb250fa4f2c8e916711a4607e8d8d0d21115622a843d15191a4607e81a115320c342dc885d2e021974335869119d24b9c5488b35160e2cbc59c84af18b11a462dc885d01fa5c0433586730cba068454c830d03825a2c97384af0d2223bc4f28b0b151a) (ReplayFast.packedGroup 6 0x3ec77a8a5b1da623ac4778efb170a3bda52dd84f1aca05a40e380d716823a8ca8b96851c6e3bec75d87a7108a296ca694b51839219645a8853a94c303ec66992351df2613c6b281e11da6545c77d888b1bf23bbc5a0981719d63a8c30084ed108a3bd43d380dd14c148d69bd923181f6334e0ee8cd28bc7068427c943f0bc64bc25a1c16d2d312d065a08b4314322aac7694a198cee51bc50c80452cf918a63d38a608c4f18a431351b3a36648c48cf82e3202d48c616f82e120dd46ce84691b305ba4a9290cca9908e910862108423144918a69c486288c5f074466a4627aaba189cb64862e9c8719dc72145fb878e17ea3fdce7724310ef61de83b92f321fecb1a4bed809a5fa25a9cbed16a539de25184891ced489e12691d0a43339d424b8e84a3ff3fec89882cf2205372683b92b1059e485a207c40f11850c869008321217d31768ff8b1c888f103c6e44435886a111c2188c5c886b369421a8c5e975706f45d58130a3ff29cc223844518c52c765398ca1163a3a0a863d0c72ad945f634c8484a0a345f482882d105a641d2828d051248145f68d2917d05ae407288ed0eb07d245f267dc6e330952a2667d83c5151133ee92e83db22390c561298315270e33ea8fec05d0e5e4f0a8f7c64b0c9a1d0a8bfd23720920b2c8f74fb390d248027c3c2731f0d3e967d2921705ae410a7d2c2c1057e41da7c3c7392ec10d7e8a1835e948b09245224bab9756465c8bf82671f0d2eae5d58fb304b63e925d5c261175545e6489896e8d9f1b3c36887aca2cf5b0c8b397172485459ea8182bf22fd247e2a285470bce00823f8c7f1123e45e415f82d922cd45e68bc82cd22b1247e3f8891f05be47fa508ca1123fa411416c9060a3fb0b8c16b9232942348bc82b82db24dd0ebe1d78a108e5702b439597d9118d3e6e0568f9aa3eb02b415b51e9a3a6179a8f2c64b300d474e9d987c30f0e17a28e6c7570df92c4e3558b12a32b5b34be288c6a2b71aec44a881b118945168a2959505a20b5c80f5145a0ee469c1699242a2871f0c0109626a273005c014814f28e9442e35e9712a07b44e481e910aa273489c81ed03d07b60f24914503da21a0f148844b2d8d4215ac9ea42d585aa44e481e82c1165940f689c921105ae40f289cc2d905b60b0c81950c78046431a891c3152389446e38d87212abd440609e937325f65e1251dca3b085543e633e9871081e5e44be950e9803a00440aa50e78cfa372c0b685510a4a0d6a4f0c13d0d5e27849b94171a8ba05c20e0c22b038143860b68a3704565bec216812f27c53dbe0ee8be29c7f38fc0bf81811f2938fe7b78185220138ce71f813918fd032e0218a3301950af615e8e32a1b3066486c50df85625f9c05b81c6a1b3223c14884cd2ef252ca804c4c909aa348a792c0472c0a166443f4e6f808e09c41094e3b909e4d8c2164e339c6638ec1708f249c774024164902c9c7339bc71d84c91c7139be26684d31cdd431e00a80d2a187213c21650c1aa0e1da285ec0132ae142a63928e08a0cb011c109504f89ca14ea803c3690246042485b500189922ec27eac18d02ce2ad27e8c5930c492b064858ac09f970a54a864fa9899a2ec27b5c02322b53d9eab481549e3f1ad4b364ea9911659b4b3d4d9588fa547c241421980a25b9c371821887c3499c8cc8d9507c20f7c9468525225136569339199078e494a5c8cb9103a633b245ac199116933ae46c93fc987b33ac7548c3c99d7074c7548b568eeb1dd46758d949d5307440ee8b729d4b3a94130826722ed3a96918825d231d399e06e9416971b10dc5c64e63a762567a727cfd31275393644f96788ff30eecbf187f92fa52edeb278bb69c9719dca284e4382d2062a71bc4ed27f938ce15e917923ea0b1c8274e2f856a1e1c15981a50d4d32b621d932108a210e465645e38ca6178a716c4df0a6d38aeb358a3d15dd38a633e93c6961713e45854e2786a601842f08e1e9c430fd4b644e1f816603da21dc43b18be4c84631443b887636942218db6887710ec9908da89ac71f4c3ea85a49a33358c26084c31a31358e73184bf1ac50a7603f829d2b913876383826525ad0a6e3b88323053537ee12c8323154700c4b8847fd83e62a8c3fe468d80d24efa2e4c68d0d1e4f6c2e449fb8d421a5ca5086c6906320c44fd489d8c9a14723e3c89b113a1f1caa14a8d813631847e088ab1f852a2e7e08fc311563ef24abc66b2aa10bb60c9951705d90fc644d889d12ae550a1f7d447002254fa176d5691c3a47341768dfb02a26184449883707de37946908d2d188634bc2218803027244921f7c497113e226c1dd8893106e2a2c1eb81f707de074470f88052a622a34655813d07e230d48e988692436451270fccad19ba0e6c09e880b22350fbe41b92f91c3e314462783ef1889387e09b911b224a113ca994a8b83de0f5c54581d1155d3876b5881929bcb07440e98b5c897712ec99842f99bca3e2a0c9d8610326473417c8c971c3707745ea42f9a39a0bb46fd84970326226c449869705f23856ab4815085f30be470a8e19827a04dc6624e178026509a707d5c103ba074c6244dfb913e064c6fd8e7505da618475988050952224c34b8e752ad24de4758883702a2549a6fdcdfb03a2227ca8b81dd16f937ee44f91cd2a3a545c6234901920260226e2c44f0276201c8924c579bf6))) (q (ReplayFast.packedGroup 6 0x211432f886b0abe292c5ad864702b25a2a816c1e116cd158e0ef80d31d7d058e25b8e32801f003c99b81630ac6191a40cc61110313d86038842a9e4f04d420e460789f610a421683ab0466181a760c1d516f9389671290ee9bc3077c5b04a6b82da378214acb7b14d62de2038c65b052a01c275fc1e116e13af60f081df16e13ae60d084f525ed3a8e0ea8b8a944f04f45134e91ab5239b68858a489c6723ac25186af10165eaca5d4619a9f218625fec84f02da4bf42144b85909e13bc5fe40d381a62e140f081d526f638cc5c34e6b8abe17cc4e494029cd306649ab4e4f8cee590c0b688572d2613fca644e33a6ba05a45ff8c3703322234521981726f237e46158c230be21a6460c85ab221653cc0e3449f893e128c0e74e0d8a96357a6f5cbef08722e726cdc55f0be638321bccdeb06ea0de46cd4deb97960dc45ce4dd1828a53d268dc8372fe52e160ef80d303c22db2553c3911a352a4e15a8013042d286e09c8ca0903304f471945fb9f4a490a230cdeb2169064ea1f84f90cb24c4a069c50f0c222064bd68b8508c2064ca2b8a1b0dce1be42fd8aa710765a0c3ea80d28bf7005c01281f303de007c0c994570ec217ec5494a1b9032212c50d864496e7010c8c280cc96d707845b94a1bb06a00845b5940488c360d401097ad1096286c9ee8645003e009400b81ef03e617ec07a8a93126a515c23086971ba21f74a0f4a938fa62a4a069c1f303de005c0128e4f0f3e034c43a93ba9c9f07cc54b8e3183e607bc9dd897f05790cce06e833297570bfc5f68302953700740b39490952f0bfcb8383029527033404c82bd06022eaa40cc50f1032064ca2b867528b21f44a02481983be60d4010867527ba4e9ca2c88190ffe1d1454d8a97010a2a4a2fdc7d70f9660cca0f458da16217ec84f45038b1a2892230c84b11ca11842814b858cfa212c0b48b85302e4de4349865b0b1a50d2712c69f038d381e34c81c69adb07846b64df183be35de0f08b6e9aeb12242518c009adb07545aa4d5d8a0233aa6a1d49501de00b268dc79d0eba1fa2670c8a701fa073a66cc7a70bea336266fc22b070e381c51b87570eba0eb437e82a506bd3366b468aa493472aac27098531989257606e9732914305a4aee485390a610a2270c95d26f625744d1968514b637e4c0b860101f6336466f88a113461384b5d87d50a75337e6fc867709b659f429d946f072a01149a2809899b3296c4ae981701f618049bc8df913465a14b5b94d11143528c0e988a099171d8c102943a9637558417f49a394b625744d18c8b16364deca8b8df9302e28646758ebf1d823ae43008e9109da222c75e4c8b92ba4dec4ae89a302d2322c4068059008a37e49868699038e0184b238098991725744d181692a2e322c9bc8699038e605c3008df90cee296c6558e6901f6030ca468191008a558c03096451c3e02640de839505220dbc8164ccdaac6390a645ca5b12ba268ca8b8c8b19563a8c0b480fb018619dcc0b9379032233ac300869909da071cab180612c8a387c82182911be238940f1886b1c6132ae18488d91c6d322e4ae89a309ca313e4089378963f393c52449a392ba4dec4d1984f1a85268e07d8b1f21ce268c6278a5b12ba605c3008df9309e35dc4748d731e4231dc4504c4f92ba605c07d86010be237e452d986301f22c7c3598497111a313c0e98d5d1ada1af42d580dd2846272c793891c9347439c4ae8a5b1bf2605c2f88601134631de1c6853c934703ec07c8b1f0d66223462781d31aba35b435e85ab01ba268a627c1d31a351a8635086a329cd257652d895d30a6313ca8b81a109be26d439a87eb19c207246fc8cdf01ae32ac445864f199a1b2436686970be2180407d8cd90b56508c43589cb191626fca7385b918ed34e62fa90d6914335d46bb8d5d1ada346c4508d389cd339ac73688e91cd133763e68f60996f02a4aa580f498df0044aa04b518bfa1b32546cefb0bcd257607d8cb714b6257462786b929d2364c290951730a633346708cdd19b2223c42088792462322a4aecc6f189e25745468df92a2e296c446985319c233344748cdd0cea501498697cd0d32336447c8cab10d613b45a84cb783ba32da4aec95d18df614c66f495d989e48d44ae930d0d3223e4be6888b1bf2296cc298ccd19b232ac435924492bb2574546d853196d257607d888b1bf2296c359849730a633744ae8cab131e31bc5248c7712864cc445b838f0ffe2a324aec8411bf233342fc84e5102253a466c85ab12ba491643c8c8a9d7b21ac75e448b8d7e16ac3d395a91492122c5265235989e545cc298ce0a46313342ea50e7832e06646a14f01895641c277dc6a10d461202637c88d2d5e28e44c6897718de263c645985719c13be627695089def21fc424883a9deb0ffc18181352ec90fc61f89678989f313c07d4a1989ca512450c4c4f83a607746274eefaf8a515a769d275226e2a241f1936525693aeea9a945d03991cee39d801d047d18ee9fd87630cfa61c431d4ea3911e22347804d6589fe0fc49d74c6f898a31ba31dc63b21cd334e2a896dd1c090a0e04682828e7719f4c3894650e751f2638d872511051cee11f950d002205540c747098f061cec3e443b382da1c241d94b418f4e2a92530c0f10041178e44f85e294b7613c6b292351df229849189379302e1a646fc86011dde) (q (ReplayFast.packedGroup 6 0x2f945f58be903322234223899a8a9f23bc4018661108610f44398b4914562fe45fd8e6b17ed12e60ef80d3090f2d7c70e8b6086e30dd43c981e10472034c0ef84a306e24d744778b7b087a49d21b8c8ef1006198452c8a5716aa2d7c5ad84b90a9e0da41b6837116b2121c5ab437581a623bc0f08793154e0dd475e8e258cee300c258cf2718690dd625180d311de200c33084b117e6210c21e854f16920dd22a7c43d0a9d2a9e3c981e1134e034c40188ef03be1abc5b88bf3108610f4a26813509b22e2a4d3c1e10fd62e2a2a7c9a710e5121e44f943f08a6064c11c84f903423934a1588510f66153c5538e27090d3876421843d1691126e24d937b1c39126e0f0849a9c0f381c9bc449b90e255a471283c3106e034c24d844924e538961e18dcc9c3b034cab489a3027a126c22483c302a2447a4e1c6af027a4b6a2e3c9c30b8d37aea728482957750f455d4dd58cd61adc98080cd1c2e29b26e3c04f01992d263568b4896d72dac98d45b1923e16c21dfc7eb077d31762878c5c9687213c5a14dc3893639da656c50f195926be01a89ae98af213c62b437b86f6034a4cdc6ad13351b5e1e486d684330fcc10c4d77806638726b7c3f528312af63578abc95631c1c5584d6d809e4d0a438c85d01a515863dc87b30f7e008437e422dafde08b2015c02b10e115062a0856094ef1bac53b4cdfaed650c2341c6b10d052d264778b48933723bc4cd46d784aa1b5a633c1f128e11a8e19495e283871a8c0e14bef80ea454a5d6c5f329d52dae42e9104968f198cb8c4b038d6e19ac18382ff144b02b4ba4423382da08ac1198a250132514a2b4c5690b49175e27d8cde86eb300c1ba8e5286cb450c1b285d695a7180c2d04a7d8b9e29e61978b4694d7273c2e84a518d6a0d649988d4894434c645634a0f82d22b4a4d4ccb91942188c672495d8a021f1233cce651a3a03746b7435da8220d720ecc7a703b219e24acc1471d7523ae0b684fb1d7522d63d3895c8ba316ac2e8480f8f4a1f923e3ca210fb6283a243c48705161d748e647c58f8e1f12069c0d30f27078439dd56901f518d69ea8a708c2f1ad445a42958cfa20a40a4880f03124f8c14a45d7a28625622e8c5f328450efe0b486b7028e4ca45d686090cea213c49394fb0aa24fdc98781431aee163c5128dd5077e10aa2d4c169124e53ec2ba4379a0e641dc468906886671e9c199435d834213d42438dc2852b565c44141ab8f4e0764ad441a98bd200820b1c1f103e60d72069c1630356034c0f08c3911d62c0c9bd8c3682c72c0c33b8295035207842eb81ab074a30dc0b18bfe852b06a40f085d703562c0c33b8a6b052a38cc1d28c36835307840d58bdf03520de49bd8b0286f307540f081ab170e06ac2eb83790e762c0c33b81e101a61abc287816914f229f461b8bcb17fe308c44581990b5210740a281411d2230ac3008d431c0e1b1a2d4c67718462f2c28297bd27fa035c34c848b0d8e180461545318cbe17cc2e84379835607540f08b87160607842eb86bf03561abc3028a7914fa30dc5ff8c230aea222c0cc8bef0f26292448e910b0b5230ac0789730835307840ef81ab03524dec5b641a983c206ac5818c37035629ac0ea81e1170e175c44584a303560a54b4a867703c2034c35787eb132605a4b8080d714f22f2c6118bef108a1e4c5248a4d14a21d444a189cf13524edc0d48c2b1a865d3c1bc8deb0a6106a635787a70b56122c2ec97bb035216ec31a8616852b12bc1988294960707840ef81ab16d929ae0ea81e103be06ac5b69705170d286e4bb940c8f1f1e7c53883912d7d1cee26084b71ca11a7e09e8a1a8baf06ac06981e11871111e51c84398d7a51b214ac4c1098634720d5c0d30356175c6b6844703aa19f41d28611052a1a7c21c429583c20a545c4469f91764bf433e987102da213c214842b09de1cea223cd6d0bae06ac069850f0d3e111c0ea8438888f19f4c3888250d0e111c9de44399e42143c28384b50f1e252c4759279087207845bd478f8d5e252c5b5877f28c220fc3ff878e8d3f175c6b681ab01a60754712869f0946252e0f08b888d3f19f4c3893dd1c4a1844287894b109e53ec0b68a6b075258e445d8b032b7a10ac451823f00e2004400d869f019a585c7a18f391e220aa4475962f2ea1252e9ee8e250d5e0784a028b7b17122e045c185f118ce252a223d6830d7218043eb87dd1b8e008471884469adb034c0d58d6c9c4b22644128e29277a4e2c3ac93a311861a643ca87d72c32247c52e4d6d83c23a8a5deca5d2b79213642688490e1d175e0d584b383be35b20d5c1ab26f6175a258c4b11d2612cc72344b1897212c472944bd898212f45de45d78356034c2eb4c2f82d24de434c81c7302e18046fc8bb71c8651a442f45d782d24de434c81c701ae4ff42578693302e18042f88df90cfa2034c38945100ea3754030865b2bc220fca3087ff03c21abc617878f184a306c2eb8c2c985f309c60e85d7185d35de0b494951a8638940164c8b979a2fc461688450cf1158e1c88c8a835719d41d280d30ac6077c75f93dd1aee0784a02930d10225f345b78b6716ca2da42f884fb111606ac3d38b5a9aef40b40f097cd16be2dbc6f08b690f26222c0cc8e6c8ac71fac2b146478cbe52ea2b1c1df0ac64f748168d770d7e181444581e12f9a2d7c5b28b690f26) (ReplayFast.packedGroup 6 0x6ae0438393077e122c75a8ee91cbe3b5c44784cd2cf629243a893731dca4ca430186011d9a06ac76f448b877e0e4c24584c4877f05b433b8087109e0efc9fb85511c0a011485e860f025e10ac7b08a7704ea365c06696f91c15131644580871cba3acc76a84cd0a1a3b8c26293288a1b52ec5418637143628e2262c6030c023b2c0d58edc891717542578c4e872705b433b80871cc23bb475b9715039a3bac42783bf0aa23b9c702892b0c1e04bc32f8f6129ae3b3a0e6c0871dda0b9451c8a411db227244ef93731dce4ca430186011d9e3044770819d81ba17420cac491010e065464b8c4318fe32546528ca311f2133434c819d261a328426289570f25065624888c1032a314c62a8c41188e222c266850d0332314433a94c30ffe294451c898d12ee11bc46b832906220c8c1c988bb30e2472c9cc90b8832b23e40b984e50d3206540e6930d134e122c65d8c8f19c6223c266967b12cb29243a889648917035c98686b51116266c65c8c8d099a122a4abc7ff12ae1382245d30d29d233542458cda93371ad4402899b06b1269e47c8699261a339c65e8ce505ca266e52089df12cb4dcc4a5d56909c123060438cb31992320c6658c49099a1754663884f0cea05cc0438cb31906133445d8cc1251e3d0c5b18c5f018601c41b9907724860a5ca0287d527d9124604384910fd62304b228d24918359143f580871a2e355c4608f211aa5230604387eb1aaa1ad44028359147229044bb89df16824dcc6a7972d1aa11246248853589b614da286c6b5100a0d6451c8a4112ee277c5a09373189a5cb42704491810e1fac624446788ce153c24888c10a1a14d2460c1690cee4de40eb95690d32071c5db948c8923119c248854e9123311462a8c430c46311a439c4cd0bab20143c9449189220e4c6fc956909c221cc2ea8c93195e191c65445d5908a26a4be6889118fe325471c8ca31936326464e888d0ba922463118cbb0c8e32d2439c4e129e2513c29d84af098a52ec2e08cae898b32545d88ca28923339c6488cb1197a329435a8199098a1244402880b1352253c270454f810e12f42a788719a6e35046ab86231a49153e28297b927fa161c33b86990d8e05a4b8086011cc512f60438cb3192e329c3118cca88cf591423344b99b4e1382233c08708ce34dc68b8d551aae349425e8d53108a1ad4269940d1492250c1ac880b129e3542233c4670a9e0cc425780870b0e55a47758e9d1dd2034c6eb84b88a9f119c0438cc9198e325c6418ca719961ad442284d3281a29244a183591016253c66244678a9e0cc42579569010e11a423386850f263b9474285c11d3d1e4e35a8ea88d0b021c2348e871d423b9c2e0c4371385161eab48c2e897b021c69b8d171aaa355c25e8d248ae7030c6d8454f810e332464b8c83194e332c25ec6b5100a134c25cd66d28a912ce91782d3231112c613987e289473e7c07f90b4893f1dc402e87310646126e11297750f551226433923a890f19843a3854b0be654e221ecac1128d0a4e448829308dd0b9635a92e083ab1704958408783aa021a069c6af0d66296a043c2e5010e4dec06941e189f6077ea24842681a7021cab489a30d5e181406988ed0d7e1ae40f081df29d22d9c5b4843d0b562d840cc9414887b021c45380fd039e127c1bad7ed03b10dc6a10985b1c850b96043837106ea4dec0f082e503be021c9e68b5485cb10f424481e12ad2268c35780d30cc2021c0ef8a43279e224c35c88a716b62d945b4970d16ce073c2a585f32fda0db41488f232912271c3ff896511821e2c172443d83c23782213d7b914c253221bacebd26f6021a1b8c08726f6077c0f08087096615cc5b841d9801a41da043c1d503b2252c0f080d32ad20dc40ec808706ea5c1455581690cee30046128199111e569c524910b185a03c40e386990c021b1a1afc22f06bd0dd66f881d986e2128c06981d906ea1e4a0ecd56903b10dee33088030c3107661bd8aaa810f109c2588487084e07644a5867706e21afcab480d30fd6078407d8c251aea300433086af083a066444795a7026a29242038751010e533c0db41d9890e109c4a5867701a60dc442088ed119a126cab488710a1e05a4bde970101ae07845f08a7f17e2309421e81d90c021b1c25c86991a864ff4b4a850489732fc40b481452e9e390c2c395e9173e558ca109751043e40940d790fe83b32fc42608c2d19161e9c2d581d914965eec60d89850c86024c5098b9e896307845e644879be2109e1b884a32ad2034c21381e101f61a1426084b7177d109e24384a32ad2034c3f581e101f6109c5bb4487894655a406981e101f612f434243758a2e1a121b8c1d506ea0dc40f087930d5e034c330956918762e245218169185a4de4c0b8c251bf21a642f885ab18365d440e380d7284614c44e580750ea25dec72143759be20dc60ea879303c20dc41ba8487013a034c6ae8b7b108610f45a494a716f9121e1ba83710f26077c06981e1013a529c243437586e2034c477879303c23af41ba89a71c490dd65c58bf329fa5c1421e8b4918050dc63c981e106ea0dc425c854f0bbe19dc06988ef09622df22a7c79303c20dd41b884b903be034c35786050c7e311c0cc888d133628e45218c4d0872312a25cc4b901a6153c7608e1d16f5153e0b486af0c0a034c52193791bf21a640e380d70a9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29044dd892f13be33040db85b70c3908ae04382e502861a94115808703a630345fa84cf0ba908ae44586b5010e27640cb86c103a608ac6eb83bf1472290449789df01f6181409e93730c3a26ec0db85b71da908ae0438c0d1082175440284af09ae0efc5e08a39147e0e1c4bb89ef154a1e94b5e822b172621dc20a8c0485cb050c172808727ba074c5f38c0f1f422924ab4875101f63014603880b16250d6e0438eeb2ad21a12172c08702860b940e98c0c85cb021c17285d509aa074c5f342e5810e1a920a1c0872be901c603881432ad205dc1ad41c1aad212e20a1c07105ca050c0e0807087370e6c5c9807d18090e6e03c80771b5d06ae0bb81372ad206aa0e0c39b0a42113c0e0439b826e05dcab48151224d06ae0a89136828701c40d58142871f4c0c6f541ab835605dc4a7835b89c2054409c9136835706aca8781ab1ede1ad40ee956909c204e41bd8bde835706ac0ee81772ad213840a888371b8a30da0efcea70c463b0a0d5c1772ad213840a88d1a828701c40ef80871c36021c4a781ab0286222c5a3985283bf01c40ef82e5810e386a0efc1df0383021c0e041df828650b404381aa8383077460641ab83ba303a0a1c08703ba3042038c14300e106563d385f501ba5a3a0a1c521114e073c9bd8143032a0e14c3597f5298a22420cac143010e331c64b8ccb189221043b784bd09f655a466289c314e654d40e04143810e050c6248c4118a23154621884101fa311c4b294b282871ae40a183a5136a1b2c32e866b0ce613840a8838f226e2064513813d0d3e06bc64a8c9918b641dc26687472a0a4a3c9559781234e13943ee96071489050e0438c83198e325c665884101fa32cca598a490ea20e6a038c0710e32021c4ec8143061206540ef956926f21a640f18e3705c9065638c819503c606ac58c82e48357021c4ec9705005606aa0cac08713b231e463e8c3f18d213a40f195350cca5da45c6813118d61fac0ca414380e21c645d1814303be55a40f1858705cb33f468886471a15077e04389d918fa31a44a781e30c8e13820a1c7190286077c38c8b19106e2d4c95a41df98f231b463e887318d1050e04389d902865a140f18d0d19fa344433294bb1295050e63c8c7d187e31a42ea87eb09a631aa038c14300e1065627481c0828f13ec0b48811028e23aa0a1c19506b6050c0ef884f010e08cc6248d411a4a35546ab816d05ca354428684af19a50b960b680871a82213c33a8609261e15749fb8551265201d4877858f0be2352caf090e12c4a12bc1cc8525127659ac44189910a921d144db85848467213c043817309f616a46598cc9192e2d8c4a78cc502a238644058df502320404216910d067e426a0a1c14303bf0e14a624143810e077c6248d411a4a35546ab8d530cee05b417285d5148212bc4ef93731aa2182435b86c7028e180c30096e10466050cb7d41df810e077c59a8b330aea33220efc4fb03be021c6598c97198e0b9452089df07374dcc796435b832a13bc1ad97c109de021c3f58c49129e0eca1adc1952fea13bc04387eb1a4a35546ab8d531116210440283bf1472290451f897713be27bc46993730f4a35441c396bd045633c443b84151a950656184819506b60e141f086770356253c29d80d309c212bc276839b073a34846918d311a520664446898f1492442c0eb8d2a873b0e7469e850d1a690e763118d471116202ca609454873735246be8d3f1cd234ca0d5c39b19560e746908d231a5e34c48048bb103550e761ce8d3d1a7634d41728a4113be4dcc0d5439d908a188c6a285c103550e6e1848cab1a9235f469f8acb159a34cc6bd8199111a0e6c17286b5086e210c4028a39147e4d5425d8981131a0e744bd86330c7218c423883ed082e1dcc383824d0e5e2402233c80b100e3c0a1f0d86b11210d6e0ca84bd06b6119c21383e1129e122c2578aa927f9122e44586b50d7e05a4043848b1ce239d4740945503321814524891d261a1a640e38e7d01e25cea245c08709163a3c2868e9a8917021ca2a862314923ac44a1846d90160efa1f0c0871d6a0f847424427810e3a1c7768b371d423adc1cd894f1dce202c30b84af084d119e04395691bae5d1a1f0c6231d3d0efe35a8358877b19dc0b49701010e3a1c7768b371d423adc775971503320e6c3428437100a11b435b84af12b10d6e0438870832b0654bfa9705010e349469b8d551aae0d6c4a78d512976197c9ee8d4a86b7021cb828d551aae211433b8d53171a17043328d511a961adc2c041958542065435084dd2a9e11f41ad8c4518aa21149868c43188a3144aaa85c109c10d6ea9683bc832b021c6648c97199606544a78cc52976197c9ee8cbe832b021c6648ccb194e211464b8cc7171a17043328cc5082a32fa038c4670922065403883bf2cfa00ac31d81351a4634c41ad8d2e877f021c73a8d251d0a3a1c71e8199099a0efc35a8e831cfa1e4ca0787ff1bae29245778407026a06dc0618bd480e301c4b3e8135005618ec1f0848b1af2347c6a38841111e133446a8a490ea24dcc9779378891718ec2458d1d1a8a133428681aa89171ad4b3e813506f606aa1f0cd7d1a9235ec1adcc3503572c64270402b82da139450c89270b4e00aa038c16d0cee021c0d58d411a2e35546ab8509099a3cdc2ea8d5306b6213c1cc842d07c2185c038827327c1) (ReplayFast.packedGroup 6 0x1e143544819aad220e2159c2bb05651efe3df80210f721ecc6ee87fd07e1201600d82b48a332adc28c47f98f7e00843dc87b30ac23774505860d2ae50c3e07c943f0add0c2e18790ad0616429a187c30f22451e16091811520d91dce6088c0f11d2303220dc56f0f06106cc15473da14242ec1e9909a8c3b18747dc81111ed10a16142873d28751dbe023961489371cc424d468381ea1a0c9a5469d8ca61a7446f473f8062020227ec4fd2d45188e05986228d1b02cc1a7868c8d83477c8eb861321f91aa67aa811d00111a863508f5502063da2352c57b25311a8608481151fd91a7e04c809b0cfa43ba347c67511091a163b68a7c8d0701a407a4671849e3eaa24fd0ad21a2127c853465da6fe4dba323cc75062e4e7a31dc63b1f76099c936463b84d609a47d54639823e2f1a12fc25f1efe09ac8cf425f84be09747dd4247973609741238f8a8c6f049494f46338e5a1cc48ec4631a6760df22abc5710aad153e2bf87070a9e35da311c34b2e95187609181092195185e3988b3d2b911756084837e8b9307fc94a45b780664d4c4a3890b00ba16a609095ca8b4f0cec3c185a681c7016c08580e28b4f0baca57459385021ce419a950c84f309e46de4587849e49d22c2c06504f214ea2c0d3831b064c622a8c5932711153e4a489ed2b9d14ee02195fc8a4b0c2c397874b13da6022286c1091b19135e48697de85ef1c8417b965c898b093425ec9f3127e07fa25dc71f289512e6c0b809a8923180407a448ba66a1d3a238cd4b2eb63b3a236c7511625119e0898fc2889f184c630442da6724e12213c8271025105e280950883ab4a6c0ea9076882b19cc5a843ed82d2381a15cc78505710f865b18cbf00f6317a1e5c3cb2bca036406f8c0887972dfc6a780dd1a2d0efe6b38e0d1ae50ef61639076876b12dc5be43b38182031c612439d8dda1a021c9c0870d661ad476b4385abee35321bdc98f09922c7a1bac08716fe030c6a6435b835e41da0ecd05723120b1c90041aba0ae01c68c482e124dd00ae038802b0576076406080c717b100ae0d5802a85cb031c8384235a0ca084c028818884571b8c97441df8ce24c64c4295ba8197216411a405989a65152015c0cb00e20aec115802b26f6077c64d80c703b100ae01580590cee0b944a781d3073a0d6c5f08bd917a2222c7d0873f2a150d6e4a784e1261a1aa40e9819705760034be68df906320d6c612975116010d6e302888b297611b432f8a39182610e460a42e585ca2c642708e110cee37e40eb81d317ae2f6c5ef8bd9018e2eb2172cb1909c204f415d800d01a620dc0e98dcd2132031cbd4837b184901666f282e5129e0162172cde52ad213840a8883705c900ae015852100564dec1ad8ca1188621044da8c9521b221e463f435b8056077e9bd956900b313840a8813d05765fb4006900280570d6c58c802b0576077c02c8d291bf2031c7eb800d0632420202cd405304201620efc2bb076a0034060907680b34c3434c82bb02d25a14406805919d6071c8638f251b4224c2015cb1909c20aec1ba802b03be35a46fc80c7001a358418c893683bf33ac2748c2e8057138415d883700562dac6b480c7001a4262015d6850056077c40392b486eb2c64270813d0d5e222ca5d846d06f618dc32f8a39148225dc4e288d5095e0dd46758df92f9a2e046ac85b91ab50dd66758df91abd0d6e15d837485cb04f48a4880b29c2338a119d1a1078e495a115c071057600340a39076838339f42a58e7a828f021c06080c7180d050e8d19073058e484a065c0710196050c0a381c103a62f8c9bd94050be2253c27093dd187632246138c1d101607363c6948a83830efc9bd8b19106e074c9bd84e108ce0b920a3cca50382050a065c0710576051c6528d3302d2073402c80cb191241da0e6c0871d0e5a1473c82bb26f63a340b48e8b17c6030458c84e1106e3a2461a9075026a032c721414780e20aec0a381cd0456253c270813d046618ec3fc9275226e49741e583c7256a186c8d342338cea0e141d28ce6845707340a3956909c208ac9bd883726f6119c95a422b99ca32f40cc910119ad07360a3822b039a1ad4119894f09c204f41c29685280a35ac2f8835a870b1ad4a0285f119ae0d6e063878d0d061724ab54233828e08ac0e6956909c204f411996851af61984494868f220235aa119cc5519ca1faca7885c1196108ae9bd89b518a907366be968519cd051e0438d57199608ac0a38521039a08cc1c941cd810e332c6ab8521084e153a0a3c0871aae19dc1d280871dd608ac75b819916722cdc0e68ed91cc244041de81471dcd08aeb8285870fd60d6a038c07103a201c4115838526f637949bd81c0870b4dec04381d316c508ae038822b07660e1433b83e1280a253c1ce85f109c2591438c81e30cbe52ec6ef8dd914463e843ff8f1e87c301c458c81d3076b20dc6e692b4870b08ac1c2894f03a612e45ae43859bca08acc1f81d3070a138441b8151027a5fcc67194e122690e1635b866b16da2dbc2ea84af099e135c26a8b6116b62d7c1c282a108fa0ed4aa98d6f2aae0bfa1dfc1d317c50ece038822b03a659145dc439d82da213ca378bfd25fa28ec9fd42e59bf2307418c8c270a964b1a115c22b010e074c5ea422b85ca08ac7908143032e1b040438cc90d6a222cab48cc51c32181440583bf1472)) (q (ReplayFast.packedGroup 6 0x249466745898d5616221dac3b517d5234e12688d28c8f0944323478f848a24da07ec0fd0f1d1c063968700943f223cb5044518be6287a1d1c45107453076be48c1c97cb23a45f2429785d60a5a3b9c6b70ee50f1e1ec83c68a330d3428c4c4b89c2312a497c34b125d256619f8958902f212440b476f84e21dba1b2c131072a27620b1c16306c91ff63c187fc8c0f5a4c3034cd787863b4a54dc41d1fa9183e3078a9a99ab09648fe433389a60cca551c0dd19b124ee12c8aa29147094c701446f81e20084a2e4399914638021acc88b0332125c49d83592f3611bc1cc87ff0f160a3c77a463d82d218f2423c0871aad13368a187e2896f12dc266475f904e1d7a007d337108e003a46bd57511ad334e30286ad1239333eaba90df0cb223b265ec135029230d42704297815a0a5a65dc66d09c1170642185c0996b077464b4cb183a630122dcc5f50b7119fe36f867e943f152c3558a1e94c7212c9868a63280a1a5c3e888de97e3152c32f80c317e254840838a1d9cd626f24ddd32909c1176644689ba8b7316e450e85d8937706644dd4caf99ba3d7a655c1d31a4932a66228c9583ba32fa649c0871c1d170e2d5855f0be6278c4de85c29923197c5f84c8f8cbe01ec5f844e79052139a0e6c0c703993236308808702722642645d37916c531f62a58139157a4becab54a1f8abe287a584c5ab0be62c22636c439137a5482634c0871dd1318e0438ede98ab021c6aa4a6390961a3a25ac4b514c51e4e474879297d31ab45f440678cd628bc04b806300ce4c3a629c65725cd314674b843f1b612ee65dc8c0e989f310c61a4c4d83a62e4a593c087164d312e0438d50988f021c5fa4c45810e3012621c13509b130be06d8d36983b5c8c73943a382ee0e8c21f8e9c98333c2c00580051ec1305e0cb8d40982b30dc0e98d789827304c8c08dce9827047c08681191e89133626784cd1a2d300e62484d5194d2ff65fe8119023e3d4a600c88f2ef1298e53195d91d412fde6aa84d51d3d2fae5f58b7e94c7298c5fb4bfd9f3a044c8224bfba76654da5fcc1dd196505c6a9a817097ef56cc69b4bf38cee51ba1dac4c307692fc6355985c97d7133c5fa4be98d62296a5f2c66110061866356861897a3044408e8f44979f045c7f44bc7874610ea5dfcba3181d2ee60e98d54974707746644b8d8d5a5c3a2f6cb8d0bd92e7e0e98cf09737303476585f91da92e560ee8cc6971b17ac32593de9717587472e4b81970201dc03d8cce9703306403e8b6c96fb36fc63145a9921616a25bdcb9525ea2e62599c33f01f25d4c05a85e692af255c5994b7790d25ea25aac6df16a92d7e39082fb0f452d5637487a296a31df4178872115252d3e85682c721412c7e58f8f5496933dfc7b883d31f4d28ae0e08e8091c3021c5c948dd8c1a226c46e88e093372d2408d899a91bb23745154b49a0da044c7dc4b33a53a3ee42be9290963f3e5c1638f7e959b2c7c5668b32968f019c2ce4b3d858241b259cc30b1431205e337881710f906a62a2854703512c7e58f8fec966742d40829238956f1df455b96cc963f411c088906c9603006ca634acd823a040c8654acb9e663cd41698f149583031c5cb4ab7913238ba555cfbb04aa49b2554cffb20d6184c83a4aa7858242b2354c6a91f3e411c08b923895074f9c9844a7f8e3a606a53bd19f20de0b1c9074871a33248241639068848f21c412391c890b30b8483b463b8c7648ec917826d1f3d097e12f91711f3e099491d461d8c3a21647cf4a6184e6166c02396a494b3560483748058dbe1b84402823e947328e4937406f808e01943b7806f01312946136926e8d43098c93744a38d42128a522c32f0eda126a51dc317270e31d251cc183226128ae3538475016e4bb231cc639179d28a602e849a90b3216491c46398c72041c85a4645933219643224a27a41a562c8364a2392162d3a50dc121253d28660438bc087df0d1c2f083ee9427018c514430b8616617a4edc253049e49b248ac915217d271e607807b1d9919c63388f9f04aa48ba338c2510ce121c6123887122e11cfe02e873e925724ac7f681071ea92716b2e96051301270e12a926e936f408c82b82551ea926a610a82130dc253ba4d3c26d04b247424cdc1211ea9264670c8c9693031c9443f42e58f1a0b92441cf971f7a0b3c7aa42978b4e5aec14b96bb110525ee124926e8593480493782c923110eeeac883ba92cb25944ed91d092cb25941258c17231125967bf82491f5524be0358e1e91232244497926d0492467a4acc06b2a7d255e4ab92930afe3eda4abc5790af63eea190c32123a10f261e39183079243c21e3c3c707be445a497c92f112124d649a919f1efe09b48c44935926a09841318fba926f29cc62e844b198d24d693682651f5524be12b824d231124ae08081131ed124a69d294d92c2108ee11e823b0dbe004410b48d38e5e1c1c3a4953b2b5d0be646982f8924f433c7f682e1214124361709068920308ec11e801b2c2523b646f97b72f8923ae97897c511c5235e49a8eee91a7234c12682591efd23565838d1e91a7467c7dd824b23b1230634e96a311ca1934b714891a3b2454413191d091075f644714877a53e4674170906c8ee719ac31344138ee6104c47788ed187521ce397874890e3092c7cf44a38946411a42cc10b21691e160f78bbc8d53) (q (ReplayFast.packedGroup 6 0x5c244a7883a843f07cc0f785cb10ea0032067c2ff0fe20032014cafb003f1be40f78029002e1b9c0fa801f019e55a47b3883b07ad03ce37c86e70a422062067d645001a07cc0f786b912fe0294b2d8874803f007c1828a5f15f2556c26f81d3155d007e57f9645001a07bc01281f5003e297c0678aed06de0d6c57c955b09b6137c57b8aaf01e603641b2821f15aa0e542c690b286cb07cc0f781f1214a429c162909c86b7297cb22800d019e2bb41b781f303de07c424a8291238a457c8f6839515aa092490040cfac8a00340f981ef002e00941c680cf10e90c16b22800d03e607bc00b8025060a2bb41c688752a021fc2182d645001a0a4452f9645001a07cc4bf8493018240ca181c01903e652fa149c0871c79078eab78213009a04c20d4c8992f89009e16e9164804356445d38c31042d006600c972d004100660438293004e2cd4b22800d004200642a386f30a8a1b9430091e90f465fdc0988931072a085a013c027004218040f198171346200c542402783520c0c0108601123e1f0c37b81e30dca0a4c41986f3004e2ca4b22800d056a1e8c95a9225059a4b4a181c1a90042290c0f18a0d168906a637b81e30dca0a4c41980210032151c37985450352290c30083032c8a00343d191e90f1a48848de92af057e085c1ca92488607078c4f28b30835306a401086010dee078c37282931066150c37992c7259a16ec96987a32c8a46ba0d4c0210c02247c0d485430dca5c94a5595630f9627da16ac867249106de0db85fa85272a8401042298452149c295926e845348f4291923283c75f3401041cf8d0e00320dec5791f9106de7d291fb20a504c616a80bf8606003205ec3c107fd029618289310019003e0078d151ca6130c724400f801e12fcaf3400f9a9213046a0400d801e253c0f18571001e35ec0de800d017a152c2ed80a4817b003c04389d9001a02fc98686991af6078c32f85710c0a073c35a81bd15be341c5d7951511f2388c6f686bf1116211471685370bb637f425784ed014a06644c7849706f615345248a4f20ee49d41d0840b1fa6247447d80bd0526150205fc00f03c615c42ed8d7b037a0034052854b3105029694d81b32101003e6d180a5001e55a438c81bd106e2d4c95a81d309522e92052cda3001e06f438c80a5005634ec05f849719fa1fac6ed40a5814a003c04389d905da04c41148cfe8263021ca8b89d8814b003c04389d9080a368c05f80a51b46021c4ec800f080a02fc09881bd0b8235f2098d51719f902fe38c808713b206f40158d3b092e376c6f18cfd2d0a04c2007c087001e35f44ec8535017e04c40e781b70a7a0d940de800d03620d6a1b2c1bd12fa11041b2439f89aa34ca0dbc08713b2379cb5b96851bee33fc0cb81cf11161afc6be81bd0a6e37b425796b88263021c4ec813118d6379c0db883f10825ab46fb41b7839e35f404389d9037a4d3c22b8d828263021c6be81cf100619844ec81bd02622b746c141319afa078c0e78a2d0ea22bd42798c72817f021c6be81e3039e200c4ec81bd164a30d49988135148228fc4ef89ef15ea31cc6be81e3039e277c57a84630cee062454d8ded039e35f44018661037a2b74098827b0a79003e29a8df3141e35ec20c8dff001e2ed2052d5171a19003e0e78497111a06640f1865f0c0a2bac5748ae515ce1ad404389d9037a077463c867703a63434a8b863d09b238d425784ed026a1afc4c7837b0c3229245258a4d07420e7c40484071fa61d4466989cf036e0a4c72080a5116a02fc00785ac8833106404389d92d0a6122507cbb5310231e450795b08a6b021c4ec853516b22ea4beb8d0c9753021c4ec97d71afa073c0de8d01164a30d4bfe8c3e96b314d40e981d1176a073c04389d9037a2ea45ac8cbd2cf930062678c0126d914d6043853513b1360e1b2853c86bb0aac1ae4d7daad235ee04384e113b10b0e16c82c3241e485443392009af3095c4394d75810e3aca57dc08715f52b5e0438ad69ae7021c6784bef97de3f3c9ad8f809ad735ac7f182e3214535ae16f82dd1fe535a67fb8613206d359e271961a9ac30b8c9254d5b9c7e3dd41668b7499af5264b0787f08c5b0fd431643c7832e5d5a1e2d115078e0f6c1e290ec950f18045438b2c8f3348bc434923a8d771aec3cc4a8999ae2a246ad4d5faaba4c041834cbb8ffe20bc65d4d5ba4a2449a547cef711090ede4018a8e871f4c0c48c802d09020edc1c74d59811261ca66ec403025e0ff2437c841100621bca074b698dc2082466e44878d5e121a5b2c48f005502165b28b69010a2d9a6a3c8af1fb935160978f669a8719cc4434d3f908223a49a74d3d89a6478a69dc4a900552e362018b8d07fd18b61f993890c592e361f99796813f0c1c1818211013d007600e8e12835b06b45c64d33900634ca69ac1450312011c02284029a6726240d8879297f705145fd496785760032199c33312ce236a698c1f527512c6e58d83069a473d8c833826d212134860fa86e703de1be441983fc9a3f56443908ba69a3b123c75a4d1b8af63b1246dc84509a6236a688c0871966125c6644d0b810e3aac24b8ecc99cf021c76b84971d592fae27c8bea99cb021c25584931d69214e1d6885299bb1e74b264cdbabd6581c3f04cd9a0ce219c84c4ccf984249d25fdc20b08052fae2298bfb2855176635a85d8926f) (ReplayFast.packedGroup 6 0x2c6e58d800c971b0aec5c64cb98576347a11ac2bb046931e6b22800c96ab0aec5aa48d78576235a1acc359001924de15d89368baf175c00649a9857626a2402c2bb100924a615d8928938b0aec4e248eb857623aa55bc2bb156d23b615d88ec98e70aec7cd4c6b8576580a62ec2bb2c150fbe15d83ee84770aec11d49018576240228cc2bb0a31160615d858098ab0aecbb94c3f85765e7a0efc2bb03bd0e7615d839c94430aec51046358c6a0032581cb030019158e2b1800c81fb03f4006484d909a003261aceb90019261e15d898695270aec5494bab9756003254bca97001930c615d906492ff0aec4bf4c01857658b25eec2bb23a51cae15d872a977b0aec8ca4bb5857647a2563c2bb158d2ebe15d90a897530aec86f4ba7857639ba519c2bb1465182e15d860a974b0aec9dc4b7d857636825bac2bb1b392c5e58b800c8d030aec340469185761a42387c70f00192d6615d8d8a96a70aecc214b458576597259ac2bb26312cc615d963c965b4eb40064b2985762f7257fc2bb2afd2bee15d8e0895f30aec9ce49258576249257bc2bb2fb12bb615d97c48f3f1e7c0064aeb85765f9a3c3c2bb0f0d166615d859895d35d040064ae7ae9a0032538ca7100192b96b86800c95bf0aecb654add85765baa56dc2bb2d992b5615d93b4955f58fc0064aab8576587a54dc2bb2c092a1615d960c95070aecb0d4a73857655da52fc2bb2ae9297615d93b2947f0aeca234a3985765462516c2bb2add283e15d95468c370aec30d4a0da94a0032505c2bb27fd27d615d89f493ef0aec9d241b5857606d24f2c2bb26b1270615d934c93570aec4d547a185761e824dec2bb2681268615d93808fdb0aec98342fb85f60032103c2070019083e107800c84370aec10d42ef85de003217ac2f500190bce179800c85e30bc400642e985d20032175c2eb00190a96152800c85530aa400642a385460032102c2050019085615d8214842f0aec10b42138576084a1cbc2bb072d0ac615d82b08f2f1e5c0064391872200321c3c38700191e8e15d87a2856f0aec15b42b585760ad2183c30700190c06180800c84130824006479d8f3a0032108c21100190e0e1c1800c85430a8400642a7854e0032355d14d105659aa04fc09f001905e62f9854b0d5618146488f23137a27046f487ed02f239024c9c4db13391906021804b14723ef21adc7790a0a18f20cac5f5032a1904733417582d201844c981c724b60d6c0ba477982d237440c68d59028211bc56d802c8d830b648464649a12a423443190968a6732e424a8ce2879f0f3c8b644e389c60b5c15f8f4c89d3413416591f289c73d3c1658f9289132e045be433da4de219c95242d585aa47e4166978d091248ba0edcaab0d81069e30d87252c060622042c1ef2c8a1ae41d2883d308614dc29e86490c9619343ee808509d213741a2833d0e86069c46188c7112e20620d3d84303de1c8410b86f90026005446281a70ef22062042c83d0d720e9432687dd0c965914c21808503de08ec5d987db0faa231c3a186f8810b609429b89a12c8a230cabf87252c1614cc30d9603031220bc2708217104a1ffc00684e309ca586c35c883d1b2630f4a6c94e90fba076c5ba892b2fda2db4ac0808483b70624b22800d13b25fb40d881db1ff209b47a349d99eea0b3471f4533ac8a04c46b38532884b10949b883f3083926864d084db133a3c7452349a1ac8a610a32ed3390cb90e8607f83a08337066c600435d8f06186200cc01906b91aee00c86ba871f00641c7409f8032027a075c01901d518f600c863c82e300640b845d78032175a4bec01915051e1600c878492bb00645de4931803225720b1c01902c518d600c8634909b006442646078032181a2bac0190ae9247e00c95bc881f0064207491980322cb247cc01921f1232e00c8d6490ef006452e47fd80321ff21f8c01907e11f1600c87c48e1f0064387485980324f4241fc0191b1120ee00c987a905b0064a64422d803208b240cc0191059202600c88ca8fe3006466f479f80325f0a3aac0190ea91e4e00c921a8e33006496e46fd8032246237cc01927a91bde00c89a08de700646ee46e58032282a356c01926051a1e00c93048c33006437e402d803200b22fdc18524dd0ede35683b68bb712ac3c945cb857e5ad216ad24705aa48ca2e0c2e32322455c12a8f848b770b7c2dd8fb104923e422ddc261049647522d6c5ad05be3d7c13090608b5b3d2480282552019163612b90048a9b098c12690208a8f151c13192268a8f454412b91888817102c43b4545a53a0b8c841440b88160b7c17190148a87491c91d82e3209915061a4823e8a6b44748b8444dac8a335c00644338866113474e444b85be0b8c8064435886a10cc222844b194d14ae62a878d0a4f021c6a644b7896e5d746ab4523894e12646dc44d58e3a5e92260ca7f151d12fe5398c5d1b6d11c668c8470888345a416e903e877b110416283bc8883469c165901e883310648d3901f05c646fa20cc41910b24ac220cc2df05ba425a205d1b105ba42121e4c17f1ff10f160c081851e8d0e862be893a86f747cc81d82d7241d0d969f5846e86b7212c427850485ff1e7c00640f390ae07c40fa84ff02e610ba014c7db0149007e00f8afb005207d40f782ff06cd00a60f781f5005203cc1b34305878a0f2217fc6f90dce)))) (q (q (ReplayFast.packedGroup 6 0xa4c0e083b7263a016473845e5810e290c74386011d0601e414985b30b6207041db80591ce21794278864d2a9e1b1202cce831d0a23a402c8a4b13de4ca47418e8511d23a046eb8661195a2a420e0c0870c024f3cb9681c08bcb021c0638cab010e290c3008e830cce179498787eb076e4f3c0e0d37b2dde0702333c7eb010e18045218e830cce0edc9e789b12e5a4deca3e81c0876f3a1c74288e9076d199e30089fa8b67031c0438caa876f1fec0154079810e031c03c87c3195501e66fc80790d32021c0639379196901e60438e7f1cfa031c73d807926f21adc5f88e808733074c0634079810e39ec73f80c71cfa030c359801f192e01e433381d3192220546928e810a92182435b8dd526522aecb188f631eaa385c1cc87fb0f1e456c35582ff070e2c0c35d879f0eae1dca1cccf55010e529c27a8e8707323d5c2d988d10d4e32bc44c88af1d09037e6528ca3194260b41db8c9e818f021c5ea8c7901be2de4ab48bd912ce03ec6fc80c717ae152c4da8be10f1a12ac838973520d526d607d8bd917ae152c63c80c7136a5bbc5e9849320d5037e06f8be126f607445ae4bbb98f2592c39583068dd31ba45dd4bdba2861f8206fc08717aa31dc5ec808717aa31e44b384ab018e41dc06f8a4317c623a4be68bde81bf0a4c0dc8bdb01f2037c7f64d138166261a63fc8c51bb2230a1afc35f0d5921ce126887297771bc4615429397760a4c0ee8c7f26f21a6471b81d31a252da660093ee80cf1adc03341798cce05e200cc1f3003121be474886e91970e445b447f98ff20ba2377d599019d0d7e377835e8ecf00d43b340f381e6232a57cc1f11ac90d760f9835c860344e400f42bd857a0c0243acaf918f10bf643a82fc9a6334c400f4c6da8ea007a494c1f50fee18622e1c6bd0b851e163718784845b0ebc116452584a614923dfc1f30f7d23763598c6c8ff30ce4494423190a22372037c23100dd0c3e1a9830e89df07c43fc416389de058a598cd311661181e0b9860697975cd49c1946b060d28762fa854b179604540848a1d1e451f0e30080f10f85073e33a8c81104a073c6ed88c312ce1f6c10f4ddd8e421c6c3ef47c38f8617b26edc6751362230c9af8dd9912a2162615c8590df31be44634bcb8a62040c6484307a9320c1a33cc67918562e1c06f8bca9b9f1c3c1c3809e9b8b1a5c8be4cad8cee05a419884af19fd279e4f38cfe978f3b1c03c8cc28877021c76343a3978e32b41d1843a9a7f3a846538e9d1a7e3a7a6dfc08707350e8e1d18cc69b4f415c93581171f550d7e37586df07160d7a6d1c087095612947424da1810e3b2a69dc3c31a7531060438ecc91ab310446a4d7182622b7443a46299996320c6618cbf11d2222c420862898832c1c6b847818f025cbc6204d2187aa58c441b44bf906e054404389a31bae12fa1f0cd21003d0e6e1cd83e085930b246d0915d05be481a6d0c2c5059a46426a3c09b24d23eac939844f223d2a2e277899c91632a2c4588d471fc122c645688b11fbd367676c85f91d9d16c655097cd0b61365e2548ed6991b12a4766499f9dae17e476641c182a22f547408e7d1cf6070464685f9227516c6680972d010e1804521981702a2268c41b8dd70b62267c70c9149226a365c2548c689b2f23a46e28cc8933f3a147418c8d11d2452225fc4bf133d363616f901c933f323489241ad835a267a6c5c88b11d21afc5e08c0716fe5e3c0cb96c69b071804c0b8c931a032a343008d009a1b259cbd48aa9095633dc61b8ef32fb63bf2680cd8318f116c67768ee729023a1a23bcecd1dae0f446078db9138e11da00ed2f3003a16c25e7cbcf001234046864d838f0e360c5da4d898bd2360e32586cc9a1b34347b24d7b8c0217b267fd3d713111cce5e780051a1a1ccc7b24a8d8c021f0c54685ec979f33fc5e74b1da2aa151c58e85bb04b209b48a74b1d8b7645547be82571eed12fe25f8b1c9acf36bc2fc8db0951b0ce45468d671afa1df43e18d7b0e2a52da6bec967293135ee30087e515421e8a6b3c0f118f21804c0b8c92903f207cb6f4b8da5364a8c83b8ab31f852a3619c80b30f86180454687e50d031a041784a8d8c021f0c19c8b8d069e0a841568d670f463204b4188990d725cb4462864b26462a326b3c6010f860ce43f24b8d8e422e3214fc771014e0a7a6b2c0a900d600b26afc05d055e31d237ec6fd09093406399900700112f4678286a68e67401c5e8435d8e660d723c7c4a50926340225fc3c30f1e12fa064c11b0191355e8b1833720f135263928a8e88ff15e401d87050b7a11fa699c0fb180a152c6034d1f8de65eda68cc57d0af23eb268ac25b1f45343608881051e9d33fe0858cfe979f42dc0918bce9a0f0bb49d749979d4a265c132916e932f09ac75247c98fae2a3a10dc0470f92086a236c77d0f45114656c8451139622ac236469f932e010c34f4d01810e39d267fd007216e03fc8254cfd8e362ca457d813099c71e0c15a4cdf834213d4a914b8d8e361f8a3a1c7430c31283e1fc8c7127d51d9e382857d19a919bebfd8a0e806f00dc1b0462d8cde20a45c683ff08061d9c31642bb89f605c20d3c2bb034d335e15d91f483530aec0d44021857600825f5c2bb17d508ae15d822a83c70aec0f14cd3857655e2006cd5f00191aee35d800c871f0e3c0064b6996d2003265ed5250019) (q (ReplayFast.packedGroup 6 0x50140d98df92f5233dc5c0809b2ca9009e63c8b550bca110417e8395071a1f643ed802718f214dc26f84db047a151cc0b8c3c888331e439084412c8e085a220c441150e0fd46e29822950f31e402880470882082c02a853d0fb21f6ca5685a1036634344dd444198f2591c51641438286110416582c5203510061268cf687af10041eb807882ff43c40bf8f7e914b05244524a7784da2a52528c40307aa01e249ac027126a294413182c50d75294652882cb042609b47a44a518d7609b47bc4a2b821e046c23a42138426415a4fdd01b05be41ca4f7d1a920f60b7494548d591aa2c1c5c449d9835646cc131826d1e9224d41718f84936b49bc1679056934f15fc68c927a8b1b4234433909483b7076c4d3858c935f0b244d7833b05be49c24d7c2c90676464a2c6cfbb1f56095c7c5439d867254dc1ce45478a8e163416e82cb0d76095c8a5458d842615342c6494b85ee1e3c0c44927a11a418412b9028920349bc12b91da913b0adc37086f1004121d6935927f05be463218fc31f261520562558b8890234a945288fbc8f874214165921c8f332d3c23a478f8e42014410b46c58d8a40ec171921e8d8b0b34165908c8897481493682cb058a417c54e918e877b239444e88e283570ef40d5402794ee009c165844a8d77457481882dd2401199e255907101822b02304d019049240a22ddd093255a0b748dd40d58c121adc06a44759fce3f8c1628fec88970b1480b42558d7207020dfc78708ea03520d9c53d071a0e546fc956918f215544b381bf0cce09540d987dd0fb2605c2dd41b392ce06ca12ac1bf0a7a31e44b3838d072a09543c589e90fb20bdc3908b5101be19dc192821705965fb40288e3e84ab14f40df8c7912ce55a46fc8395071a1554270853710ba06cc3e987dd19f65a5c5558b2915361c6c3b486cb302e2cc454982170e6e1a541f98011002600542f38d5b185203d4bf68c3d090e26dc12a82cd1ad2410212acf5f04aa40a20d9c0d903660c921dbc10102263db2192c325211e417c4329090864b33644318c86837f14f463c8967071a0e546fc956910ba06fc30d8725010a069c1db8b45309a14e419241bf8a7a31e44b383951bf255a442e81bf309a14e4038c44b00e10c966ad97ed064a2962355c0d9064a0b8c16596b48aab31e44f285532e6a155437085ad00260ad2333c83d0fb6230a034c8791a0201a2305c7471f4517964b38c788b5b31e429fc967014914e611596c4837f31e441e8967037e00a601482fc837f0e9455086b9037e2a645dd85390b5a22f405b853e89d31df439087a285271ae429f8c80836f06dc2f2829305ae0b2c274886923d517960db879914b20b047d9920e85270a4c82282bf20610a4e14988690b830afc82645bb90ba5a5c05282b52b124c5c6908078890f41848318feb20b63d4c4d7905c889710648d98869077b112c83082dd232101c620c91b32b0221a403843b78e4a1dccb6a8a92864b0c9481882cd20c10c9614982cd211a21a484b4293a07621a48214213a0620b1480641c5877a410a0dfc6b9071a31e40c0cbbd2c96316455b40df81b21f64958926f10ca4aba06ccccf184249b4431927281ab1e1c57683250561031e0e28964804f009c81d4079818e016463c83b7095e55a403c9647145a2d646188213042a2bfc62a808519a6004c3708875046a21fc06a86011486266c4ec80de81ab016463c80792c8e2d6457f83b719a6084c00982150dc221d40df887f046a0e34516956918aa13840088c311bf2031c07b892b13b2316c64c8c9b1942121c64e407980b231e44b380591bf20edc03c8c79018e14f41c683950526035404d91851b5619dcc0b81d713d21f7405291b30562137c5c880d901f235ac2a340d5876e0164063853d2ad212bc63c80d5014a27a43ed87cf0c9a19d433b86cb107a458c0a88697023604847a388df1ea6060406f40d580b20edc29e838d18f21e1c06a8a5d01662df426f85b3b05e180407c40d580b231e406383b70a7a03541c68079072a2404505892b1ad6071408081071b3e3d2c7a884091ea5035602c83b718f2031c4f480d50fb619dc26f883d133612aca7645ad8efa21d22c4cd6b124d036606c80dd1a550ede29b805880d331e4a84860b19d201a470f43998cfa61c218fc043009606220f1c2dd213e03fc7bd41c58b5a16ec2e041c18352231a0dfc1e305f901e602c807902e6139463c88790fd6259c82794a92b3a2044305831f29d21b2c07b87db0022084c0524079873201e20b7c7dd0fae0c1a03cc059018e01e46768d2902de055c42786752986349c44287ff0bf201ec3a28589129505be6fc8d272ad201e467680c700f634bc3a38d290bf2016463c80c5003e34b42c48c910ffe2dac69589b111864e3c3cd8a8680f3591c02cc059010e01e4be68e7e80f301649ee80790526031c06e80871cfa39ec2e889cb137e06fca904059810e01641cc8d2480b3031c043805926f632d202cc087018e01e414980591cfe037473e8e831d0a2a8c7438d0702de064c1f687fb183a42fa0b7c08700b239fc0638e7d00f20a4c7418e8515463a1c06185f52c9e05bc73a87fb033222345e2906d1e26180c46e81bfaad228aa0b7cb0b2d1250fa02cc0871d06290c02c85b30bca07040b9816f037e07142d88d95076d01662d9808714863a1c3008e8300f2) (ReplayFast.packedGroup 6 0x1440c483a303764c34a0286750a2f1a5434b87d50f1225720ddc38b070e31ac10b805103120e3419b83392a12324a0b8c54703ea0e1c1c6838b086602940f9833706720cd42c487830376145c29593f3039605c43769535156a227415b869902964c34b6a452b96fe35cc29581010c111e0e4f7878305c60b7c8084783921a46623c0c7dd10fd151e2a387db28091cfe6b38b928a8f1f6c1c6838b302e0e8a219c967070d07d61c3838d071610cc0fa81f1004a005c0f781f30e7e25fc56b8087201602942a38b0508121f648e3473f859254040ec421383b20cdc933905905ba462a0ecc21303b110ce04384328e33499c93b82df231510ce9bd8433070e0e341c593cf01360e6c4b381471ea511161fe8078886f004c10b443387160e34219807930d24dec1d14433886e10c62198445089210c46d44437886a52c447c88210d721ba2219c4331b6e10dc6d245ef881a3692275c7c1014a0cdc1de444d889a13ac16782e3240113ae81882cd136911369039061059649ba062c57d1402281c4d6890b286e031439f4297804e0a5a1e4c6790b110a5eb5b986309d60f2432a951718f2298c22685ad13822bac14b8a730bde1624358c1b30cf113aeb5b986309d51a262448f4489d70f2432688570ca614f4366839518f2259ca8b8a632dc62a0c0d98a430fba5ea407c867919ee13ac7f282571fd513ae87290cd059a42ba1e4cc7912ce545c52196fd01f2298c0d98679004e31e4bd48c791fe63fb416c82cd1fd213ac7f343c5878a0f247a945d98f0205622e1cfe91fda0afc7f3455b8ab64b4c43392d08ab721a443292ce89d75ab463c8a7311ca13ac47644a7985e3a62246c4a709190c16182911482ff021c0bf4495900a2b2c16b82dd1e61114637787830eee033a1b5ccd100f63192172c087079505fe6238497181d056e0ee8ca682b305640bf8b7102b6295c27581b30e322db20bfc08716c631e41728b6f0956021c0bf8b6282b7056463c82e516de056c5b884ab02ff31e402c82e516de2d9c013878d2561056e0ad8b5b02fe0db41b58b6316ae06cc5b6884b0efd05fe228808716c61a240bf445188a205641728b6f16c212545ad8291036647b446b8b6c88a3021c5b1855b02fd0b960438b630a4205fe0d98b6c82b731e40acc08716c504de030802c81c3021c6064059aad20164a0280fb0c0a021c09d80e1181e301c02c86bf0be218043018c09180a34cc2d584510cbe233c3d38bc102b6056409b8b7f02be27242ec85d117ea035caee415f8d622bf209bc0fb181e2c2409b8bf482b7197c30286b11bd2170c4eb8af2826f05840ad8be7170a2d8a070c0870276301c5328a6700b2217453488a72d064f3c6ed882311e217c43008c050ffe03ec6998a5314aa302432f8b132912181448889d713ba27244dc85d115b25d9c02d80a1119e1e9c01888f701c2057c6f440598276233420986b9010e322c0bb88cd0276104c0438c0d10824f3c622817914e23384623819902fe016424781372ad234ccb778151225505fe4448c070d66299c5d9881501f6181409c8e4113ae10e46048601123105e69e78c45180e1ae40a3817f05ca124c2528bf500b259fc07d817929d23022172c79b028e259c9e78c4505ca016440a97351a6641aa40ad3cf0ccf20bc71542e592ce05dc1e181371ff6054451e8add287a4ca4835816f1eaa1f6c2be905482ff301c9e78c450d72231c44c8c470926066463e873a827731e44c6817f0276260a0bfc98d0cce31e45b784ab004e259cbf688b916cd04ee333813b02fe4c3434b8695004e55a4a02867518f201e443c8e2d30e214f418087dd0faa21fc44286f70cb22ea43c4417f931a31e401381d105c904ee63c8967004e07441e1898d0cce0b94ab480fb02a204ec50f84a722623fec8ff887927ba591c17089a9013605fa172c967102a2e241728b82943f259c1d997b0931b009c3338c7914de59c44618d090d72592c0d98b6d17fe32ec0e889d7170e26341d28a1f0c9e13b40e44a6f836614843338c792c8e02145ef8b6d173a12946194667aad2199c63c937b1307009c4b381b30cfb5ea46118983186d199e9bd867d0cce14f4c0b8c790766259c0eb93dd2c8e0e343ea8c2d0aaa5d445e687a720fd199e1cc8c79095614f4c0b8f212c8e009c4b3838d0fba08f443f81a71122199c3c68b9694d329bc0438a6894df29bc29081b314f529be5408c790956009c4b382e514dd0226044802c952713847584a918e362cc2543c4e1010e331235dc0512fc9084e10982cb0d7520164028aca86f7011401642c186f60b2c160923a945345fc16082d7241527f677e854b1de526ee8bf82bf206d170681d85c120dd252e18b8a2890e321c481a82c52021201678782d11e1914ce06c832505ba27f429991c310d246da299c86710ca46e2259c53309660b7416b916e8a67411482b82d12019136e91c82dd22e910065288cdd025e0d9c03c4027804e1df463c98250f461c5439085e5036614f43e78395071a1e443ed878715b62014a0285eb0e6a5ea433c8fe31fe210047f2444185a2404a013d825004e14f20edd20d167a48e2013c4410e42009c63c8b550bca0e541c687d90fb60bdc4f2894b0f1e085c2d08011047e50140d9956913765ea467b8b810a72076c7a983c50a6511062f282fd0fb6605c17e839518f2))) (q (ReplayFast.packedGroup 6 0x41dc8079069204641b483987db0fba23448d9824d1b7507660ec81f520d908ae1c3822b08321e0c46889fb0b7508ae1c387d90fb6112c84388d11aad07161c3838d028e0ce41c380a50fb6458c1a381430686071443888d10a3e1f6c9948387071a0e2c275809d2ec6298c9fc8431045614e425f83bb197113ae6088ed91b3a17d4b9e8ee0896b355c126939483eb0e1c1c681f489430164608444ba122407c126902a83eb13f4bb181f519c910d6427868e8863605c06d8387071a07d4a538ce512ce290c53187c100ee0e2c18487db0fba180c0ec872513ca2b1c9bc869711c60cdc6e4840d8482073604381cc83b31f6c27541cd92ce58840a395670a25036e06d81d911b207320ecc38712ce01dc1c6838b03b2279439087250e360d1443f840d07460ce4226440d861221fc1d181e9066a11321cec71b130107a61d181e8868b011c04d80950c0619cc5a341d98716076418fcdf90135076603b81d90e3e1f6c3ec838712ce168418f9163126a0e341c580870e7d0c7e0ec80db070e0cdc1ce41d9870e036c4b380a5066e0ce4a8441cd82d2071c1a193fc833f067c07481c683572fdc776417180f2569418240db870e259c0e6838701b602942a381d881b7073406d817103ea01dc37f8387071a0e2c19d8339066a2a340d587d914fe1c742a38533063e10342188345231a0b7482e44319dfe128476e440d981a128461b43458bea17dc6fc8ef0863f0cd49358891086906ae0d5840b0f06162418f8345081a408c80782490d09103608282e10b7e60448d143458b76476c8d085cf049233d218fc511063e0b8c08295ff0b750c7e288831f05be16ec30485cf19e90c7e802901b081a588a162d26b20ae49c4937891523a10906957929920ea282490a41cd870e01dc39080db02e20e346ee833b12ce1b2caa784b481b718043ee87db02e207d403b86e70dc21b7c1c3838d07160734392852306720cd406d86f700f2259c3ed85ef0355036e06d896700e1036e06d8cf71122128463440db9b6e3b746a98c0d163a036c6398588839b180430187dd0faa1f6c2f8817103ea01dc37186df070e0e341c5878110b6090421883a300f25b7c0438967039a051c192851284831b7c184824106720cd416281ab13ca2d340f480470132026c33b8a12858b112c3d487288483113460095c3048105c60fa8077070e0e341c584af066e0d140b8831f0be21f7430186010a461e041628431074601e4b6f8967010e073435585138a26303218fc077070e0c7c3ef45238e4a14fa18fc71b0a7d0b2636282c90dda0c7c17182cb2d390c7e2c682cd20810b2643386ec858b259c2264213a3b648448679377254905c603b83870e42151c4b3821280ef07d41648387071608540f7839b00ee0fc419b817080ef0b241c3838b042e0144635831f0fba10cc1cd8077058a0e344f285f10c0618045638e43094e073404381471ec641dc25589c6839b021c6da8daf1b7236c4b1081cc894f104c29180870826144c253807b0e8e3d747dd82e31fb1129e62088e91d9d0b2618f87dd08660e6c03b82c5070e0e341c580a5083213ac19b8339066a1e0c2c483ed03ea104c30080870592129a291c1d31ae5144ebd48ecb1daa3b746478ee2859346cc0d58071081a5ea46db854d200905c60b882c88a0f193432a859f27c912d628384b488db1b9455f86f311bd112e027930a87371f6c18fd81700ef0e1c1c5838d058a0e8c0fa89670a261f6c18f8387071a0e2c291846d03b2112c4f28c6b0b4214ac4d3839b094237046688077183514ae7a982cb1f29148e99487a30a721df40ec89e518d61e3c2d08d468a270c7c1c3838b06120b2419c8335086606ac4f28c6b03d3144c0f491d124da59cc7d58ac324d1144e83091d5218a4a047d8927d01fe1d9a0f4c2e31ea6408482f81e920b5121e94382e320cd0c7e1c3838d07161f643e987dd059207cc19b8339066a0fc418f8c5d10ea1c642438523250e4a0c862851311a2173c5468ee08a4726bc16f8523232d121e93791d124e242fc3b68b6912ca29f218fc1ab13ca31ac243831f05c649d46d38412863f4a1c93f8fb1022e104a164c2c918ba1132162c2c5063e0e1c1c6838b0cea021c34f93dd0f1207bc62e8c6b042e0144295839b12ba3d4c17182cb1f621df47ca452b93ca2b1cc3486750c8a4e5c3ec87dd0a551e261c39869086606ac23681d88e0331746358f548d3f259c0a390568c27180cbca4523915e144c997449995523182246cab30b7a3f047b8861314b5113e0049291225a113c95042c5863e07d456282c4886b0c2419d8339066a49c485f91d100be29f4c13876d24da1f6493742c5870e0e2c10a807910ba0e3418482c506760cdc19a84350fb61f7438c848d24ea49bc938926d11222344380448d87160e341c38079042a10d43c097bf0fb606ac3ee82c5066a007c24c848d0a460ab44b988770d3d10d6935918d03f2148a162c2c90fb649ac8c682c524050c7e1c3838b0a8e05c418f8337042a14fa18fc17107160e1c10a85470a7e05c41c5838d00f210d41c382150a8e0cd418f85ef8bde1e0a342d02320e61a1483845ef894a021c0a39023201e09242f744b5896a5612376c4ab18d114ae4f2859f08ee051c255907120d63d54836878d1a3506ee34a987682e3151c1c3838d071605c40f78c6b042e) (q (ReplayFast.packedGroup 6 0x4a3494592892f5e41a219ac33505b60b5c9584335a12e0b6483b42df8ae62e4a163c0871da900660d084f5075e006424140c58afa1cbc062874c857b02cc05482bc84832ebc09841e980ee2f6a0ecc077072d07464cc8a9b08050736a0d8abc832f48541639074830f1f443c9971c82ff07bc0f980ce82fb047c3b3417984e257b20bac4db2095052e5f380d916fe052c0b0c0df14c6303442181610d6e03ec0f481d91809052e0e8937902b1037e06c80de826b036464940df992619dc1d2873b181e304406c8b7f026a30341cf80df17cd04d609a8f2117cd04d66088c0f1116128406c8b7f032e3e845248c0722165f3460440d994ce04d460884a102962fd40e680d90cee05d44c78a49128605e41d28c0f05be4cc460683ed0ffe4f6469a846e82f3299c09a814b18222fd40e680d902ea10140bc8b9309422f042828c671a7905e633b835a82eb036433b83a501b2052c5f3830d1e42303206cc14b17ea04d406c414b829604d4250956919c24f3c0a389671a665bbc840414b826a1284608956901f61abc5338c0f1a762f540a58c0d0cea25d45f3817902d20fb4c0b83312e0a5a544069379032217c42578175028a1a5ca2a80eb06061bf46038a4918124b641f985ab137e1e048b38b2c82f355a407d81351822303c2508d3b17aa052c606897517ce211430281590cc604e40ae97cd27ba301c6048c051c8237a44eb414b995a056409c84f308aa26244eb8be7095e25dc98e83a9133a291c9888aa51df652d449741358296171409a414b94c630349bd814a826b2fd4ab480fb14c630343308c0f1006090206fcc07061a19dc2508c0f1a762f54608888b02da361c3f5841d075203ec09a8cff1b163e3c257878d197903662508c1101b21ae46c986cb2ad214842f88c0d039a037c32180fb180a05640be8d33098d03660cc81591822223c35f84a108c6303c0bf86b51e8203645f3898f14921d444a1891d116e55a460380fb0b6a2af206cc1590942118c0bf8c0f02f2530c6068b2501b261f407d41798942303c3ff93311482277c336873a82c701dc0b1414b82b207445bf93e90d722f9cb60884302f20bfa06fc1590cd20cd460880df01f604e41c38be70886263c2648f8d1492292c3a88923130a2af40c387672f8d037e335882f2ede34140a580de870f0cd4608838b02b204e43578335182221041c38b9308ae51343ff8aae871705644208178870f05640e88b7f14ce08142eb80fc866b299c404430daad205fc6078bf501f61984401824118222ec45f28c4307690b7e5fa8c0f2ad203ec330880320023044120c0fb0c0a223435a81991486301c604843913ae18546fc8d3283d3074459f815883b3298c60686b9181e200c603830d148630220e6c059119a2d945ea40dfa79e51dc46140db945226ea03bc38b070e050c03b87db0fb21c841cd81ef145a1f3c06d892d10b20b7c64040db81b601dc0a1872107360e1c3d1877d0895036e1c58387028601dc3ed87d905ee1c841cd878f153a036c3ff81cd10fe037a0e6c6772649037e3ff89e50b422e34563844f01be12349498fb710c6122206fc9e509321c0206dc38b070e050c4f280770fb61f64390839b153a28b43e7878b03de2b1c21a80db0a721e5464082df1031036e83a80df2f5101de0a180770f52073203bc077039a0cd419b838b070e050c06d8691084a10c403b40db80ee10c40e6833900ee228419a8b4324be08e41c38143071630c45948aff042a01e40e6833506720cec1c68309151a230c25289e5158e377430184a72536478486a8fc325560e8483b407783b2050c0e687a907160e1c2498335067227941c6830900ee036c392871b274e07a20fac9a3028e2aa20ecc38d039a0ce4b408c92839b07640e687c101b61f4c3de87d507160e1c0a189e503de0e3424985a108ea112c35c8b53125a2ecc61541d9839a1f54c0b41cd870e259c0ec81f507160e1c0a189e5071a0c246e48ac7086210345a28a9b14721c946ee93fb176609043018601039910366e4867713ca2b1c21987df27f6180c300842f0e4a230c20644338e3610be10b8051264907660fa838b070e050c4f281ef071a324c23a89670926364c30186730c261a640dd87df1bba167c21981d916b21d54283865709f60cfc1d6842e8927279454d834488eb026c6df89671105112e1c3838d092507d61c3838d03ea036c22587dd08ea124e2528ce5151601e223ac14303de0e1c1c586b911862d4c496872518560b7c364444b83ea036c1c5838702860e343ef8b59151620f46724433874611321fdc04d147d0c1618283fb00f10eee463837991322bda0a1c43302850b7e326864b2d5108ae76285f51d8d076620b93f501b507167708c110bea3b620a1c087038a0e1c1c6814703b2029423a87cf0fb6050c8b185ed0b9e28ac60441d986760cdc1de81d9066e0cec1c68387028e13ac1bc838d067607642758337070e051c11584190f0623442dd82df203508ae1c5838d03b20e1c255822b094a01e419d84eb01b617c419a8337028e1f642258059107a33944cf83a915a2364a115cb931ace4f3c6dc41d9866a0cdc19d838d070e051c1c581d9077612ac24984a500f208ac3ec87db2106422c8439015096a409a115c0db066a0cdc19d838d071613f41158dad097e36e227eceed1d6e12fe1d487b08777) (ReplayFast.packedGroup 6 0x5ac11680a482d71adc0ef8149032d052e0ec896702ea19dc531820d010e052c0528b4d04fa11340b582c90556375c90a92af059e41d2155c1d912ce052c052820d14c605d433b8b4d02d607bc44f8bfb032e10346ac86fc832f302c0ec416b83de227cb6a88370e4a35bc30d820b0de605ac37e414b94c6083429c81d912ce05d433b8a63041a021c1558da31bae065c83a91a5018209ec56e932502950aae0ec817517f658a40ec817512ce298c5f58087113e529c52187db0fb20aac0a3832501f20f2c2d18b9b1fdd0aae3e788de841b05d433b86b919025b044b387cd0fb6087c4be417597d6324a0aac1552af9058e30d896705fa1df438e812d0f4505560ba82d105ae4052096c61b12ce0bf438e8027117e125455b88bd174a0aac0968011151a1dec90c86a703421b2c07a816f02aa4de470a4155808a087c30d881d028a073c1068163074612ca096c61b12ce0bf43be871d117e125455b821f117a2e940aa87bd05562a343bd86a7025a08dc365816f23de0e920aac8190c3210cc3f9815502a24f3c54686770c1d050e1e5814311a90ab638d846c842b1fec6e183ac83eb01d4122863b0bca07620e5c0872f0505ae0b58a13031d053e4b38068828723bc33c40d58f0e360c6298bb480d3230c183807700d2039c06a814303961f5430087dd25e2021c0a3814f0dda2e2c83941cb8286035420c88c300d20c1c0ec8077014a039c205932903ea1f7c0e58ce319d6562452841f58fa61d949788413010e267c5cd88e909d507463c380b314ba16ca0a1c0d5028602920e5c30700ee02940348d8301f20b942c4414fa3661064ab388631b1a192206ac30700ee02940348a5f05622bac57680d50026008c0e583dd07da053c52841cb860e01dc05282b30dc20ac400980d510262bac01188c303e601a43c183f10396003e0078087096d072e1f68ce5029e07d20a1c473028506ae15882b300464b7a034ca510bca0c1c03b80a501ce01a41588aeb036603540a983ed2b1101a62f280e7014a06cc0a984df00d1054e1838077014a360c07c83c882870d9c22240e790fe259ca0280e70eb21d8c3ee816f0262085c5ac805107fe11cc01040e7828614dc07341438eb21d8c42781ab060e0294528814308024d8c71d8dd3065610a44d58a7502a60ea400d82b08357085c5ac805107fe0ea401040e78eb21d8c0d5821716b2039c9a441ab8ec6076418340e78eb234c41f887610ea61d8c54d821716b22794008801300a218b416681ab004211e41d8861906ba0ab49b1821503a2021c70f81cb01cd06ae3b181d881cf230c0738775035611c2073c4b506b6113c0738a87197e332495d8cc081cf10fc0738ea11d3239143d392be896b416493382e324ed06ae46181ab116201f46018cca859b0b3405242cb8596488c1719042859b1c6c098802119fa0ffc1d881ef0ea61e043e986190376507a010c71b0ec62d6433a802085970b2c16690968043372c44088490041129e4e4815e89431e9c2dc42af932e0aba24cc3910519123603b9510818b3f7c96292d1212e479c2ad80c4890709b49684137808602a409b441180ca29d21fed14310ee553430c43d594c600aa1d6c4a91a390e7637b83ad07f90ad63269472846b013c56a421b80b230ea10ac6010cdd05c64a7821b02e201e4208821482e3086c0b88675217a06d44f48d708437086c0b8853e843705c429086751442086c67e8d4910fd086e5108721042b148433a87c9280905c60b88a210a42298c0fc87a9042a05c433a82350436186ca30421b83124f8c10d4215810e054406f80c11b4607744c88ffa82e305c42908967060e1df453f87a282e301dc0fc81d90a4219d4986940528c21f7443086b70df62a3c15a8725004642f40b841f998f20e74ab481f90cea1484a028967042a05bc54741f980f231e425281f8842b31e41ce821483f30e7463c81f9042b591c10a41f983f2009c24141f9804e0f5429e8c79014a07e41c48367141614da0fccc7907aa06cc67b81f92f52403a1eac027090631e41ce8afb06ce0f540258d44890755a41ce801f106e20e4375845688eb030478043bb8d720eea22bc6b90df10e761ce845718f228840d9807918f2591c62a8cd309c25ea4bd8439d873a115e01384570eb206cc63c89672f5237e40b780790eba605c244809b19ee07e47a4445798f2115c39489672ad20c1c6fc8077072a155222bd5690dc231e42f28307014a27dc2c481b30b6201dc15982b50e6a008c85e867902e219d462b422d8fb64ca2106c28b045e0a3410686ad0459115651387c305c60b3481c444f895636e20dec1bd1f8e4adc2be92bc837b06f47e2857f257106f62bd81bc81cf314421f878d1d3d0396072800701cd0c568118fed021a0c52225d24105b641d2219c81b1056186216ccefb13810b0e067813118ba2a1439282c285ab12ac63c42c385aa0b6416185cb06790b66bc682d9057e4882218c5c321560b2c85a442fa3e20b2c82542c185821702212c4df08f9107603596e8881b0fccbbb40fb97fa03ea1dac18502b10ebe0238ade87433e641678f58818b1c140624115822a3dcc08e8f46822b048c08a8ffe873f010c143439b8ca218343a140fb906e05646e6964901f50abe7d7958d1ef9089e02e82af044d0e5e0cc8c16871700c403f4387810e3b8a1add1291f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x46840fd9131007a31b40f380011f7a49bc119929f014a010c09b812900fe4a94383872d301601e44a289490806246c4f6874b0ae215e4a20929502ee1c8c2ac8611027d01fe067805905560a0449f81d900fd07ee93781e700023ef403091a1008a07ec952820d127e07f40678059050202640ec85970b9107f60008fbd008a079c119806104f20c0c8ed8129025e495c204833d247a088c4a681fd26d657c219ec061008a0c0c1408095028201e2106c1fb254a00047de804503ce49bc119806126720aac13c830323b601e4022926f03ce08341fb925702822d2cb6b828124790aae9bf933903ce48440678059271a0a048ed81d926dd08360308d3119ba08320fdc1e700023ef49378233253e46843a287070e5a07f44a489ed0e921d2c19e81fb255d07f68d081fd040200e45199070846701848d083c304660f7c00f9131008a04bc106c303026e02920fdc5710af2189494a407fa4de46840ff940103f64a54952928507be165c1554001a53e079c8d080750066083491e800100fe4e348ed926f12ca16dc3898711252a4abc1d681fb078608cc1ef88ff22610eb602e91a1006616a44a3407fa53e4a943838b208003083491e929f03ce1e94000807f01660ce43c3982f075a41c408b926f00ea392c1da43ada53e083491e800100fe079c19c938d23b601748d0824b0066559494a87130af649bc0c28083120a241c99c894108b6080494583c3141608ca03fd1a103ce4e348ed824b006648442fd83232b92254c485877100ba020c03f85f70c2d00068d0929f254a1c1c39682650afe1d2c503890b0001083610681e706d2033c1d691db0c462dd43f589f4875b08340f38369060e468412e929f024600cc6af857b252a09d60278a3e841b0da406791a104ba4a7c09181e704ea4a941068c79253e048c1b4834b046a0c6c130928a84eb09742a742618696188c22c822909fe037a11acc791431079e8d090cf03ce098491e80cf063a09d47de803304ba08d494f85cf01ca14344b6896926a227ac367935281cb48f486780ad0bf64a7c2e7810900b60c743d2829d00fe476c482890b122227ac4b780e50f5e0e040dc84c325160d2456487872fa908d68678261247a09d47de810923420974019805b03ce033c05683ad02ee01fc483894104ee08d40dad29524de1c4c10083df036a44c21d6d0cf04c248f413a8fbd021217ec0ac42779aee07fc9528d6d252909d60f38261019e02b4a95426183ce433c8d082611f7a010c13a82eb24224d9c4ad935126560eb494f827723b61614b5392a50b2a49bc383929504c6010496b43ad84ea433c0f382eb24224d9c4b089a506521dc41308fbd0b9e1a8c95280770f5a104439891da84ef25ecae6427592ce079a130c1e7219e46844b382eb2422029c194936712b6257c9a889131aee4a9413081ff252a35b494f85cf01c5079e86791a1060e029413b87dd23424a9435081e7252a4a9439691a10e0e41c413a8fbd0afa135a13ad2a50e5a46848388039060e0eb413a805924de1c1c0ec9401256225244349408875b468495290710072476cae6894d12aa25044f6940124de4684952870700e235e20f3d1a1254a1c1c838803901420c1c9378263075a3ef407f805b14d20f7489881e7010215c41e48625255d079e8d0926f04c641c401c81e7120a241c47989410252602c1e188f525090f76131803907be060c21e980a87934a949378263155a288c4a343ada4de468402485952d4e476caef83df250a0aae312913084ef07cc867907101421e9494f81050b9e09dc7de82ab254a11fc94a804924de098c1b391db04ea007600e8b98855709dc7de90cf20e24a7c08280a10b260eb48ed4277a19e4a7c2e79071020a02843d283c9254a0f7413b857105550f768679071253e041494a8ab30b7a4bcc60f4277a53e098486785cf0f4a0d9c8ed827716f50f26383872d04ca15fc26b426184c249ba1d6c97b06cd0cbe02f832f165d0d9e02f832f16750ad615a929486bb2404952435b9386476a19dca8505dd0a76128805d062e0a72195c47324ad0ad69c49383056a1882192c26724dd0c56134926e859b4ca49c142c9849e49ba155d329146909ae28d928a800317ec000420da3b60c5c2168c7482f3094413591db1b7a4a920bac059029505ae023817904e21b7c10b4059852e31e495881f90366259c83897a9039e0ecc63c847500b232220a5c14b0a3a259c043814700e605ac672836902ea04c418381df11c61f943f08b7d0c06154454d8ac720d6128c69941df8f82297a0bac96700e605ac6728087028e052c366907714c623343e687d711c641bc0ba8adb16fa0d2418a41758f9a41cc3eb906f0e5a180c01490330e424e243b883110f462b1c83587ab2daa34cc50b907506ee4cd4110416b82960e92096c6b92d82224c4d8812d028e259c10f97b1101201e20a5c0870cee19ac4d186af0ce604d452181dd1986330450e8cbe826b021c09a4073810e2fac4b38073029605d4a53816a832f112c9574175a94e290c07c83cb0b862a9c218414b97d6083404381de80e7259c0ba867717d6083404381d90296065c039816b03bf12ac5dc4073ad2a227c27b833b0672239c32c86551ba201cc3f8416b810e290c0b541978296259c5f5820d010e368c52194a702d707440a383cb1fd9052e4b381750296) (q (ReplayFast.packedGroup 6 0x40238d7f0a7615c42ca92a5252a1c141fd852480ff00040f7803b00ca04c401f813700c2011c91e80331e7a09c43b796a50cf6059c2c7926f2e063f2c32d8355083e4a2c23e84650a2a36b201fc03b00ca48440008047247a00cc86780a7007e476c138876f2d4a29840bb85710b2a4a9493792950e0a573c4ff8a0526fe262c687816b174e0b0c20283c308bd00fe867923d24220c443b8803300021e9479d8f3f043a1cc4be7805f06c21b744a6895112aa2a6c9b5803f13da2694952829f25d649bc3d584630ba61c0c46692af0c3609044de91310786495c2328409025611ac28483a703721b4c3f78101264e084c332886928fe4db2032c0d100ca041c8ed406580020bbc8388047007648f40198f3d04e201943b796a514c219ec2b88595254a4a5438295cf13da25c46cc90cf0606059c03f4107800203441779071007648f40198731020e27c486741078076000406882ef20e204a499c8969247a0c5c9378033020e1b6c9454107820e48f2094d23d062e1cc493780330626573494590cf020f0d3c1148119178103461478001008e00ec91e8a9b254a1cb4068827124de476c08390cf02524abc38189ff26720c4c5a5928b24ae11cc5be41298002011c1478a9b254a49bc13891db020e433c059806106060c5c396861b0b3244c41e183f524ae4fac6c2840913aa56dc4a68955069e17349b589a5251628dc3d781ed0a2a133c69b4107862e1cb4019800103ee3cec79f8b0d00be25344a8895526724dac4f689a512d21c0c957861b0b3244c41e183f524ae102409581ed074e1b4c36c87ef1146573c53c87ab10d221b42af819b0202278c47d8963149e0b9cad38103070104060bd816481a300ec91e80d1023204348388a33219d034601988e0814709ec064403b80b2000401d82e90f5204ba01dc03b2421027e019800105ea11740519070807700ec7de80330002027c13e826f24de18cc8ed818500ba0c8c1128953121603440838113219e41c40548ae081a301641c58a1920e2259c1c1409f80b200cc00081d905ea41c408988e0807700cc000804704f6016401d9071013e433c08088e0813f180c6bf4033848a027c02c8033219e000401d9071020207641749211065201dc50c40c980b2076204fd26f0002027c026923d006609143d28f3d04d2099c12792a51f7a476c19d876f2bde1ce4b52950d06c619ec0b685910846196a04fd23d048a00040f7813101923ef49378269049e4a948ed8921153601943b795ef0e721504a86816d10a6027a064c325247900ce122800100663ef406480d1247a05e409840d180663ef4068938d06b50346019881081930c9491e8a9f03ea0bd2019c245000201840238099006600ec91e8315254a166c0008245006600ec91e8315254a010600080472dae018404c867b0b22601201dc05903b20bd2019c24500023cf4068804120e2000401980d1048a01640ec82e92422028c94f804700c202648ed829b12be243c48092a50b2e4a5401d85bd0191034612280472dae018404c867b1e7a48f4098830302ce01fc16491da80ff0d2c7e54033848a000402380610132166c9528033062a48f2019c24500023cf40198041867e321403795e8806700041228061008e02642cd835c800346840f38001006601047de806100fe0c1c09980a480ff091429d86a125490106132825d049604a2019c033060e033c91e817f03ce01fc02091db083a034409b8af91f7a012c320811f1c860562068c41d2a6a0344c3393ea808301040c681891f7906360198307247a00048d08c75274209da0c4c03303ce0c1c15e952a80ff010401980cf247a079c184834b069e476c945851b273e48f4398831324dd01060f38033060e033c91e804106960d3c8ed928b0a3628cc7de811f147501068d081e7060e09d494a8041019e48f45758c012dd21fac4fa8a3f18e6476c3208fbd023e0a72019c1e7035e01fc0198059025f051c838407f8e621cb403f4033835e41c400081e7234206d4952938d23b649bc019894d128256d40ff928507be4a547e89130806749bc0f381af014a02cc8388033031a3ef48d095d308b61014204928b24ae27e40978113030a06240ac41b5831a3ef48d08d77129227b438381e7035e0294059803300021804301874b256203dc2be822100224a54a0392ae835f00cc0c68fbd0002079c8d081af04ee0bac49f92110cba476c9c68959083a4a940da926f18f23ef42fe8e4b030a021c65f41b58afa559494a41af80b207643ee82890c022562019d1a1031a3ef4019800103ce0c2419f833923b60294ae480a9129a250413b82750369063603b818d014a079c03080010c0254fa0c6c1e700c20004099c3390c02387a000c1e7234249bc000825b04c60924094d23d00ff4a949c691da8003079c0008fbd24de08cc03091a103f644c4636803d00fe04a4099980f04024abc38992950b2e568402494450c3e0c0c09fc167031904ce0008fbd03ce09e48ed80b3234244c494f87a5127e251499c893d08b64a2c1a781c32da65bfc0998137035e41c2099c1b90d1a44c40998473010e06bc5be81e520e20494175923c825301fc8d081fb226200f40f380011f7a49bc1198061253e4a94383872d301601e44a289490806246c4f6874b0ae215e494a80490e461564a2283030c2205dc094813e80ff) (ReplayFast.packedGroup 6 0x1a5434b807f214e094412c824b216a433485081d90fa612b40f782e9055901fe03586970082290c07c829714c600fc01d814300ca3da4037807f219a581c67c82392e3a006c63792ed0fa604c2035c041148603e414b8a63007e00ec0a180651ed201bc03590cd00ff09b485f406f9ae601b60438c4c80d70a5c0208a4301f2298c01f803b028601947b48d931b7e19dc3658f290fa21f7486890b50296021c32390a719b61084460406394c61f04246869d02de011c38d809900c64302032c041148637e48c295b7052e0c7c01f90bf2ad20c6429790c9070a074c699405f8f8201dc3f2404194c60a5c315804107da064c4e883a3217e017c7d5958f013636aca95860320ae0b1493592ed020a0c8450c405f9bf236fa020c62b1486298c14b8001178a017c0ec806f00fe0204008806d00d6027c02087d5014203cc6838065162d02861d1905723a23eac936926b04b2045c2df8b968083017c315806f148601fc040801100da027c531829728861f7c1d186030081027e53182970fa61f74a21932907463eac6a18dbe8103290c315805f00de01fc14b81d9178a593c9d880f71c3e02d405880a5169a027c34b8081095a1f4c156409f814a50ac53196c11b261a9c3b982ed1136562458b80f3106602f2040ca63052e1a5c35b93af27060e8c7d58ad31b7d01fe030958f01ed01be5218df910be392a02fca430c562f145318297026224bc70f806100ca392c02f4065847215bca21405f8746415c8e8922f1f56094404382de808336fc7d5403f9486298c14b803f008201642468077013a4f2c6ae817f0f26017a02ccbc520ee0164032806f1c3e0184233406f826237241c84065978a41dc0898fc300c203dc6fc9184808300fc531829721aa0fb44e8805f0082016604380d88083010402c924280bf0e8c93a40598722259c83b841901fe09ec7e140418212040c0888fc320ee4a8c30195da807f290c14b803f01f20b9486a403f9486123403b817f007e001c1f8871b196e0c1a01fc0770f820004959876d013a123486a8039007e47841a483bc807f01dc92187c125660c24466805f0b0e126a01cc0cf02620d8463782732bf5001e1a78cb7026100060038001255a016404380df14861f0401c403b8d725b0201cc00701b203e41e590ce8067021c06f403181b20db450c401d80725002003c007247a00c400e80332ac6433a019c007021a48f200ec01d000e48f400092ad20e204c40818e27219d00c608f8fbc803b001c31b923c800f000495687d5000e41c408d929e800f00049568007219e043c00e4007800e000495683ef253e04845198fbc800f001c8ed8001255a00c47de8033253e043c86787d3254a1cbc17a91a1007649bc1198903129227b401f9295253e043cab290ce807f1c1c2bc874a80770004956824d0fa64a92019c2f52342000495685a7242200cc867803b007e46146e3929512f612f201fc59b0b2a4a9426292948077468412289f311fa49bc49f928507be07fc89892950b2a1892019c061068e1784a9f403180024ab4090801d8faa4a7a003c001255a1f5400092ad0682286c7de4001803a001c000803104de0322018c03b101d007601991db003a48f4018803f1f7a28ec135804123b6007491e8031006600fc7de8a3b0a1e0c5c003800100ca0fec0984065869e2862020c03f1f7a476c00e803100764a7c0038033219e29f41b387710006028490880e520e100fe8ed801d0076001c00087a515361f8a018d23d007618da00ec007019200fc00e8fbd00764a7c019800104fa4a942bf8031219e29f41b386d100063352018c03b253e00747de800104fa4a942bf926f007e001c019804120e200c449d8dfb044e0c24196921108122bac195928a8083001c000803f003a3ef413e92a50ece4a5402a8a3e807f00747de803b1435007600380a30001001e01d929f000e41c408d801d00023cf40208fbd008e01948ed803f04e21dbcb52923d190a19ec19f806f2dc5019600080411f7a31e4019806504f62382032c00720e231e4019923d02620c5c1bf896d265604a2020c00720e200ec94f8033000201d4018804123b6019491e8d5f0ae215ec9c4929480cb0004174809f2421010600e800720e200ec01980010f4a00fc91e82e904de4e3419f8c8524222e3caf48741064e2ccc9458173008213fc3d38ba0808300ec94f92a5000211fc15a403f803a001c63c803b006600043d2836902620d2c01f831b251609843f1403f89622e3a00ec00720e200ec94f803300021e9486780a10b9e041419791db003a3ef402d8acf24220ba491e831d0baa45e4071401d83de011c138801c800f00ec94f803300020bd4177923d2422001c86781112b8d001e00082f500761e940038fbd0fc6000401d827f0081001e00082f5247a0bbc90883110ee200ec94f804d0066048c11a94db06fe000c003896d12d224249bf865d01020a648ed857f06aa2be4952846504e62fb41d58f86807700fc7de803b247a047c0328033000249bc11481851726037c0ac8a6317e6436c0ba820480cb00ec29e403f80b2000401d923d006601949088131062200fc054807f23b61cc4053827f254a49bc6e392950e0a034432e820512d227fc03c8d8108921d22068c00100760194098803f008e28fa053c07f23b600fc030803b247a019490887710262))) (q (ReplayFast.packedGroup 6 0x18c02d89e5158e138401a85e5010a31e402081310a6e2a44276892700ca3b0c4fe8b1480cb0b54455907480c7016c2f28c792c8e021410c89bd0042018c26c84931bf200cc0d98933091222c2031cc792c8e279456384e1010a06ccbd48c1505aa2aa202dc0350bca31e402081312c8e279456384e103f202144c9806313420fcc71681b300b65ea460a8aa9115a22bc84a406398f211f42128dc509ba4de498686cb1b26180404d81b301f21ac4bd48688806b591c03185e5010a31e429b853d066e2a0c0d98e2d0ff2360c01a97a90cf230547f98ff5115e3fb201acc792c8e1794031853d0a6e0cdc9ba8a831c5a1fe46c180331bf227940429405138a016c3ee892b0c36069c01a8c3d00ca249c1e288af0bb20dac7a2406585c60eda031c08509d231e202ec33520a5016e43f87d901cd012e16b82db00010086010887e80830b2c6e4403f963e042c3cc403992ce451201acc79090e00d469182e309063f7a01acc79007200fc1718fdf258a4b448f380c5006a15f402e8aff2936020c1fa9147120a1b5c932403fa102425c8488f6320561c2c2be803500ba1cbcc14403998f200e417181851ec500e67ef80c50306186c8a34033807200cc020803b010e00fc3e6883c807306cc01c80418082012c63c8967004e07e414b805b1bf2039c41488270aa6018c255975104360ecc8404063804e0a5c0318c2504360752031c027052e000463c878d0276309a02dc9670cf9012e0198a6301c101060d98033010e06cc020830d0269010606c8b7f1486302460394a7047228641e58be702c213441e38d93127229ac622403f807e06cc06f8a6712fa00ea01fc03901be298c6064039852e07e40e7813b187100be7df8fb91eaa1db43864023ad2a0222003c29714c6290c01f803b0082001c017802300720c1c052806b072100e6011802f0072001c020803b007e290c531829712ce2f141c88b1b08a2010c0c981431ed1008e01787b90f66001c020803b007e290c531829703de012c1c88209040a081c2b083f10de61b9403c860d004604c45e28f6b01563cbc35b88372ada280c02d814309f213fc1dc402380f2290c5318297153208c418786b7106e1efc5018023054e42f41dc89d10286016e869909b07c642fa025c02f0072001c020803b007e290c53182970002259c025813114ba077c49281431fda0b6c85a404b92ce1f4c13d8fbb1f562ddc7aa402f8072001c020803b007e0a5c017804b12ce016c13d80651105016e14b803f007601040038039005e012c4b387e1026209fc032404b872208143f082ed124209cc46f8fbf1f3e3eac7c58835062e14b44588e5e805f00e40038041048a00ec01f8a4314c6000402d839116362c0c0bf87e50fc20c1c067801100260054017804f00961e4c3ab875d030e2f1402182431f6e238c46f86f31ed23efc7bf8f8b0e1627e4b6a98132bbd016e4b38063060d00e600380410076298c01c932900b61f7c3f2875d072209f44b3806907c20294b6a8d1f0565016e01c932900ea001c020803b007e290c53182970f6601cc03f80a512ce016a03fd38300fe0e443e9896708aa255c2d08c4518823684477822a80ff1fa40988273178a0c2c30e8a1880e700e49948075008200ec531829700fe1ea49c18073072208143f486a9106e37343b28c450d4a4a8203fc7b3000e00ec01f8a4314c60a5c02d896700d729740ef8589124a050a02dc03900ea001c020803b007e290c531829707222c6c3f483070dde013c3b28bc5032618740a18c45219215ec865403980ea001c020805b0faa05fc03580390a3201fc465820904720c1c637937c80ff290c54c86030ac213bc3618230807301d402d806b0faa05fc01c8603000e010401d8297050e4e243d4807f00e701cc0ef407f80ea0a1c5218a990f66298c10482050ac21bcc118830f0d6e304c41b8dcd23be4a64920817d255101ae3ea817f0f72180c003804114860a5c09880cf12ce2f147b58c6f009a082401680ab0ac21b94057860d0d4e1b0c31c84ef1671016e01c860300ea001c0208245007e290c14b88cd00021f841c8896700c609bc9c48ac700ca1134035805b093e03e4725852f030a03644d18cbf19822fc45e3406ba0460b3c8e2405b80b6291494b92a724261c2c2be932680cb0a5c476864d0cb224dc0c88c9280c71a7401d8a4314c60a5c052806911d606fc35b96d5126e27dc0a185888073010401d8a630eba1f443ee817f0f26061c46f88510de600e418380cf12ce3dac05682a916060f0496a883307ad00e6020875d02fe1e4c46f86f30ed601d40038245007600fc5218a63052e2334139803908a6392c0318bc52ad204c470f8aeb2b0e081403c8c1d01f5018e03191dd2392429c18e81091431018e02e8063247e118424d406380ba018c8689271021214b406c4063862e126a01cc0f90286434485a894b214d001e020803b007e290c531829700021f042468077013a017c3ab875d02fe1f1449886e5000e237c01c88510de60a944b3816f0aa228445638833032e22ac4328c688083298c14b804100de01942468077013a017c30180630ce201fc7c591c91b7e097433b91510e3601ac3b4407f8e7257ec3b48c6f0e3605ba035c51d0959018e02f8603063e2dcc33b806280cb0a5c5318a43007e00ec020806f01f2050c0328f6900d6) (q (ReplayFast.packedGroup 6 0xf40438a6300f2018c77284a900ce386406f8c6f16e601ec1238b4925fa57ea033d0f1221a096c88f4063827a152c89590f307b24482028d0bd25a900f601080870ec256e43a280791b5e36c433a8171004e36d409e8d9b2f9a36ca013d3290d6e59ac3eb8a25152d00760b8801f003a2134347401d8006005403b8079060e033c3f087e9004e0a8c1a8860316064b54a95825f010a01ba001c0150ec605c400e801500ee018c01e800322e205c433a876300f2007c17f884d10fa014499488170c061c3c1178067050d01460a884d5221a0f4c914403d82e219d43b18015003e253c41d84c10039000e028806302e219d43b18245002a01e400f885d00fe000c1e9803d003a0bfc426887d010255a426a4081861249543839401129225044f6896b10e64cb410191cf24b20d5c929400380fe1d8c03188bb02e219d400a801f10ba00cc032801d109a21f470a8003225d007603b8307019e1f8458d834d073d000e1228079003e1e7401a97e3000644cc3e6912d023a048c0888ffb1692558c39e40038e0e000c996910314020bcc4a0801d1ff501fe031801500fe403c08c803280ff008403c8e1521e2021c70c93290c0629b2032c0211925018e03c84a500421d8c0138051048a005403b830900f2007c42e82ff109a1e5c3ce821528ca118c15082fd00c61f9c044807f12b64dfc9a88969268e01941e683e503fe027a03fc2fd00fe0f341f28081013e4d1c4b6933501464cf489f913d0006441a051d26124c61c1c996409fa21e4cf491540818e2607fc4a4894113da25ac9a380810e921b54396829923ed0206888933d245901fe032807f0a5218c404040898ec612ecb15858b102e0ff2040c081236a45a438282990daa1d22040d60922ca1c14996407fa2c258248d5406585fa45dc8ac917b0ee21cb414c895b266a1d3c3a485710e0a12ec8b940638042005403b8763004e0bfc10a82a105fa007c42694650f3a0144122830900f221743e69143102e0544b15806300ca14d487584d5079d019601085291c320df487990f721ea25b42bc848a80c70f341f283e700c614a41be896d26a207fc88c97a52281018e88984d52211009e010801500ee007c013405180421d8c00a8077003e01440318027819e1f843de87b7081e009c150821480c700840288763048a005403b8309003e217401c82ff109a1e5c3ce821528ca118c15082fd00c601948dc916b23821dc4396829912b64cd43a787490ae21c1425d91ac80cb01e41f283e72ad205448c397a52291018e00a8079003e1ef48a1881702a2461c494806500c501463b18245002a01dc03c801f10ba469c92192ab00a200e442687970f3a519403f921700064acc3de9143102e05448c3913712520fac95a40038e0e4cb44ff8a0126fe25046878003280101fe38382f320ee2ac4469894923c227b41a6932d2565014695591a70e0e01dc92180cf0fc20d341a991e11146435200ac01502e2007c33a80510d6e364c31387630412205c3cf40518cea005403b801f00a224843f087bd0f6e103c4c0808080a34e0c33a801502e201dc00f861300fe1aec0a890bd21d20144066802d0262059c15282a1151a022432d809f0e6e183a03fc01502e2007c03f876304121e7c424877e80ff00540b8807700fe022454b8bab10fd028603d88b080df00840374089802a05c400f82a505420bbc43b8759013d01fe01093830c2619d400a817100ee01e400f807f054a0a8415182ef013e1d643a984570c3208543068033094602241a7808599d6021204fc02100ee007c3f087bd06a600cc2078215094501fe54b8bab10f900560b8801f109a1e5c3ce82f12ad20bfc33a808100fe19d403c877f30e2221444096db12521f5c6f7801515123714a0f408192422a3a03fc07f02e20bec03b80812db600440098051013e390c01986a90922128a04fc07f01025b6c02893830c26021403c40838042020a044c6a9094618043414085804236fc041cf71010e3862040c171003e21343bf407f804219d40b882f1003e213417f821500fe1d8c43e95690d9231c46e2407f804205c417f8079010e365c10a846305e20bec03b830910ba4cfcb6d861300a21dcc25488f11dca0f44529813d26fe3ff488781eb220d01ce01080870952365c1e88ee5018604f47fe406b8042323424e8c4080cb0f9c1f2914880c7470c8d383e921f500d627a82a106be30d2013cda30043009c0108c79006a4dec35c88c72c96225c03181a907762eec39587a106120e2419c958f018e3be461e4063804e00842d64035804e00842d68027004231e44b38307006a14dc1c6806309be05a45d44063804231e44b38027060e00d41c698170cee06cc019839503ae05bc0a981d1086a0e642c4823d11aa11d425581d30f1a22446794035804e31e44b381b3006a55a429b802700420c1c63c83951bf2026c03184df09ca0ac40d595890609018e0108307072a31e461e815313b2016e0b79404806b008463c8967071a0c1a010c02703f200d42f281ef18f204c402d8063261a501433a80210e4a145a031c0350bca31e4020964713ca2b1c04280631bf206ccbd48c1505aa000483580650f1a0efc0d3862e80c706ccb238cf72fae17940428c79006621e4bd4823b00c61c940d38c6b12660b544db406398f2591c0fc97d710f208ecbd48df919ee) (ReplayFast.packedGroup 6 0x32401c86010fce53a434a800f018a11ec14695d6801f0084a7486b90d321a5c34980390192035c00786010fce1eec3bb868b007a4ca4b9a895714861c840638b5f0c321e8c03985090a0a0854a19820f141e00cc0758bce80e71804994868707621034039803281af07c40f780c4801f008401c868b0c024ca4b9a803d037a032452194e901ae003c6c1954e81af1a6430094de81a3193c36640c980ee52da062cf89050e009a04bc4e30afa036a01cc039018a259c3ce40398c0200e43ce93292956025c4ca8b0101360e4410f94b70fce0bf43dd92ed0d5a0bf430087e7296e16c46c1806f0509025e01c879d0c024ca4a558cef05fe0bdcc0b8047265200cc1a2809728820814ac38acd00e701cc03c40398c025f3455093290a721b34365864b0d2a16bc2f387a30e421f3c17e803920aa41445ee886323ca0202063c2f10f460bfc35c8ab6818b1804c0b8601265252acaed40bf8c024ca43f480bf0e5252ac300814f072212e205fc60126521054a1040bd836e020205ac02922c502c637b8a30815f388421540ad8042076417440ab8b4200f2053c021010e3aba051c205107102060438080813f18441e184a9101620dc95040818042019c606406f834213c41d4848080cf00840ee8cc70cee1b3403380212ad20e1c6fc8601007a2fc401080871db9019e01082c680b3206463f4031aad200845218a63006200f401d8ab91aa635341ba8d4f1aa202045d68d548077074c01940318042021c531803b00de00f452183930062019c24b80592ad2021601089a3010a330c5928edc80b30084521981707da35745e2805901b241dc3ed8119248502160108497111a06644d180851daa2c94660408580423d0421c854b13ae237457a8c0c80cf008401d80871dae00f40338ee51486021463140318042290c043803b007a00c476b8c6300ce3b94042cbf101b1019e01086b726f22e8c06c4031804201bc0cc803b0726290c0438a63007a22340188edd1daa019c1c386b726f22e5406c40678be616ac302865f0a9610e40af4031804201bc24b80870062019c33586b726f20364003975f01e6056a033c021006201bc24b888d0332021c01d803d00ce18fc74b406780420e4c52180671346181457a89d7087218fc74c4031804201bc24b888d033200ec1c98a43010e00f4ab4803100ce268c3028af513ae10e466181dd01b1019e0108a4314c6605c9bc83ed1aba1a5c5e280d9000e5bd406187d710a25b14ab340318042125c5218463164e296c76888030d7a019c660981726f20fb46ae86971cae001cb7a87db262a214442a870f00420a448f6836f006101fe1089590807700f49bd802100761e2cbe587ff112629c40199413028e268cb288b27010101be043802101b201bc03f84f9066200842f186b9174501fe0108eb50d724de45fc406f804217146238a631aea021c010803d14863ab4757956901862eb4758406b80f6009a033c13902ba210c2218576807b021c01e405b873a186201ec021188a00840378ecf00b600f46d088e9010a3b3201ec0211d8a030cab48ec903a6352c0338309007a39ec09e81dd197e4dec1f6806b2f9a2edc5e28ffa807b00840378ec51d9e074c6a58067039e3b3464a830902d220344e983ed1e425f341cc81451afe035c01e84a10ac5016e010806f1d9e074c6a58067164601fc04f8ecd111634ec73d81dd197e4f64406882d07da05142578ec501d6016a04fc52100ff00846d0806f1d9e55a476481d31a9601fc76681dd197e32b46278eaa81131d444a181ad116501fe9bd807e810b4dec64a406f8042074c6a58b2314863b1401e822b0d66030c0378ec90c0a020476681dd197e4d747558d0b03322234003878b0b05020601086b92d822b943e3812c80df008435b806e80cf019c9bd808080db073c0014067804239540368021195200840338d4b1d9a1ad4b828d5d07da605c6758eab2ad23b3cb8a80f106860d3c2f881991d923b144748c05007a181476580c30b0620343c5878d30ce02fa036c0211caa019c6a5862b0042019c6a580812e0a342c755807700da3b3435a8b231d9e00ac2ba8e950992263c52484071fa6250c1ac4081804232a203fc021192901be9bc8c9480db008476684ab180a03044b3907680cf008465840638ec6081424c405b832a00f6010843a804f00840438b9303ba00840438c5f0cee009c1d28db8804f00840438b93173e0084043805b0e7e36bc6d88c5f004e018c01e956907da18046da80d71b66197c2a585d10b56129a031c021010e317c02d8daf05be36c40138ad72ad236d41b8854b00c636dc40683ed30ce4202031c1690cee33fc257882c80b700840438c5f0cee009c9e786031b724f746db974326521a646da805b19e205a44f3405b804201b201ec02111d250146db40278042021c6fc8daf1b6236ec5318db715ae290c6d9803d101236e416f8026807b00840438dbb05da2b5c01e803b107e29c43e3812d1b6900f6010808705be36ec5218db31bf236bc6d88a631b6e36e4013cbad2ad236d200ec043008e0c1a00ac30719ae033a001c01d002a016c00e8003002a01dc010803d010e1d84adc87530eb201e400f867502e218d4013805100de018c6cb806714b501be010808700d63b24033c13d00cd018e01087612b7219d40b8802700a2007c3ac87530c6a)))) (q (q (ReplayFast.packedGroup 6 0x1fb4158947d1fda1adc35381a1035505d619c892a8227044c019414f8d72364201fc14f021601dc3ed87d9007e08b4b9a9629002219cc9b08243278a02040a38a58829f58ac116810b92ce042a08fc3352485042e0198175023e044c823403f807e02fc16682f8807f00fc0134105a712525ca03814e807f02fc1c88033007e09d44cd403f817e0e4401980772652259c9c1803f0306102c2c4810b020a3d520c1d6290026261a01fc03f016905e61169734805f00cc017802707220a244b38179022641bcac0808127ba00f49c4857d20d505e64b38177806605d60608f54805f01dc3ec87dd0fa6000400581171f163efc7dc876d14fa3da40138bc504fa00bc7bf41178fb200cc3ee9329004e0e4413e8765029e00f4a3e89670816045c2bd906a82e3304c019412b810e039a077c9db23b10356134825723910346936922f04a6474205fc5a112ae00f2056c08726f205e204dc57d0079024e17e8495156d020e049803c80e3148404040679b2200f2027c08702410136043810e801f021c095400b80661804c0b804f007a002c026800f2e5a019cac7952b060e01c43e9973c80e3003c026800b2e5a013c01e86730aca18042ce94ab0e4602fa033c04f007a19cc2b2800b009a003c300876501221674a558723029e01c2027c601010e013ca028080809f15c402781770016026c026800f00ce576c1c88306809f002c026800f0c02605c027407187222c6a033c00b009a003c4b3830702860a04038404f8ae2576c04d810f060e17e4068400b809e00f403387bb2e5a020c5468087148618040eb864b0cea19dc5ee841b19c2002c3a280330153268c04080eb015205d2005c60103ae192c005800f0fd102a65f48803108223a4054400b8016019c300808317ba2a3452187bb0836338402787b52e5a021c0f9800f072216c4035818d11621bdc056400b80ce18040418bdd151a290c3dd841b19c2013cb968087009a003c5e5947d30b60e441eb8033302e069c00588b10335013e033972d009a003c30085650ce65c944438d63009e0c1a033c06701aa5a1c01e40d58106019c0b8972d0c02507c0438d832e86268c0408033151a003c52180eb108205d45f480ef100623a425780a92a921d143a387e3004e0e4406a8aea82e32a3400788c71af6226415c40678106360c2d880332e5a021c0f9800f1486180434a86990d72179c2f585ff0c96195c2b680b3007a5f3403381c9095e0594077817482cb390cbbe8145005903be33289a3100603ac43785db0e8a1d1c3f18391004d03ae0ee810681a3102c1c840a9a90e25e42a58139021d020e3009329009a003c0528601010651ac02785651a8501ae019806b0079020e0548aa1010502a6026800f014a259c0549725007a013400780cf00ee02943008391006631bc013807b015a507c34a856b047e03443e987171af606ec49498670609034645389570fbe2fbc3da85f902e21bdc03c849d032d02b601388a7007a0204c26874712ae3f644578fda81535c9401e804d001e033c4618083116202a41c8806b006502a6026800f029d020eb92804d001e02940678601010e259c1c8818c809b003c30094e90d721adc9c1804d082a00f40da8033015202b40688391004e01ec04188b1010e0632041d4e90d6e105401e8601006606d4054800f2706013405680d10722009cbed86b90d321a5c63884850106060c4ab40838152180400794e90d6e4e0c0268415007a06d405680d10722526c34c86970d7231c424287250066009c03d86950ad607bc3e987690bce06ec33a86f70cae01e40b2818f010503460a1827d036502b60548033036a105401e94e90d6e4e0c35c8601010e0ba40568d831c9609f44ab84ab02e902a601981b5082a013430094e90d2a15ac35b86b90d2e1a4c0f7800f179e04c43f487e5223602cc2d88d830ade1ed452e820f01de0344075838f0152283c32687fc836b53a434a8601036e17a42b681b4836f01840dac047082a003c300809904fe09ec3f4404d8c0253a434a804d2ac63622054c1ef0e3606dc30c404da9d2013434a8601019a02a42f48657139a06d20dbc785040a43020dac60129d21a542f486570d32071c03241b392ae115436285790afe0e847e640218042072a0d7c021072d06b601081c4828f00840a341ab80420b920d3c0211b7d066e010899e832f00846cb4195804234fa0c9c021074506460108628831b008423b4189804257120c3c0210a4d06160108d1083070084673417d8042211a0bdc02118c505e60108bbe82eb00845d1417180422c9a0b6c0210725059e01083ca82cb008410a4161804238620afc0211bad057601097bc82b70084234415980422caa0a9c02115e1052e0108ab8828700840ec413b80423a8209bc0211db104d60108ed0826700846a6412f80423a5a096c0211db504ae0108ee08253008472c41238042330a090c0211a9d04760108ee68237008474d411980423b92088c0211dad043e0108cc08213008465341078042332a081c0211d5904060108cb281f7008458840f380422cda078c0211c91039e0108e5681cb008472d40e38042320a070c0211a6d037e0108d5081b700846a040d98042345a064c0211891031e010850a80e70084730403980423ada007c00f0f96180401c400f8c02003c3e780398d9a1b2c3258b0e801f) (q (ReplayFast.packedGroup 6 0x24032830900ad019602780410066037406188bb004e0dcc0ab805d806617d4035803d024e245c2e8404f8066013c056937b03ba0132027c087009e04dc020805d007a22d44e78a4d168202040ee8f210099017602a8087009e04dc02086030fd64f74994810301023ea452d404f808218fc02a4041810e03bc034804f006619dc04383a5015a05b4020812f02762a8c02e80811396253c03e811a808301a40208169009e00cc0438071026e019446d8333149a009c4e788b5010501c6034867700820e940b68309009e17340ae8bc502d200cc04380c300e255a408e809300fa272a049c5f5074a02b406e819d2e7200f42ae860327ba3c64040865b10062f0c844407d818626fcb94854b02e901c6032805d1b1e236a020c309009e173401980f9007602940be818700820194301886b0079010618480c701ba02940c380411a71013e0ba804f00e2002c00740718ae2021c018404f8066021c466800b026a01a418480c30bf2074c027815d178a55a433b83a5015a021c00581350ae204b41b8854b20d606c4720908113ba22bc2e3406d91d20202034c019031a002c0438109020e0134091806510d605d2032c88911160054056405d8bea5b3a02cc0190245015e17f8a7119c203f44618895119655a4051405583a6061a025c1d3009d010626984d102f9008e1d280ac803712ac003401983ba00ca00ac00914e1004e17f800992ce00640098009003a230c35c88c7112e226400a85992ce22a6c0258a11010221a402e83351ac2047a00cc6b90026006400d877d056e1b2433986771601006e4b3800905fa1c840098047042e0ebc020946701790066020800912ce087c00986b91132015402380570032006c01186fd031e2852011c1a50e42011c10b8271043e1df405c86a70ca61f341cd4019802601541d78047113200244b3821f0e42085c0118019002601541d780410012259cb1980bc80af00244b380590232015a02cc89900b202dc05c829280b301543908013008e085c1d788990012259c10f80230033261c00c806480af076c21782d7057e40e202ac96700121ae4049804120aa4514036808110d212ca020c7d712ce00240098a9b02320552009c9670082002435c8131038201040048131060e05fc35c88c7118622541bc87251856004c10b875703d101064b393cf0f3601a43339735007a0164003803300121ae417e80930082015c462837901661ccc3eb902f0afa01540f18f4e80af002410f86b900d2023442c800b00b20bf454c8093092a4f3c3cd86672e6a00f40b188bd00ae1a9c5d2814f016e068c0aa82370fae0312034c069000d0166003805900d3129403c405992ce0164003800900e2082c9e7803d020a01a404b82c080d301c4105805903de1ae40468859279e041401e800b00122a6404d80b7016a08bc55b81a900d2051c03e40b580120a2a04dc0092f3a261a038d3cf0f36085c00980590066002401e809b104a009c040837700f6182a02cc1ef0f2a1e6c01980090d721f5c0388059153a085c5e780110026023442c8755007a026c1fa80b51a260d3c08b8cdf05b215ac07a40b5800e01ac271409b800e00cc00486b9118a0de4013807b09c50236375881d18fd01c63eb81ef0f2a1e6c003803300121ae4a7f8a2d00f22cd461f87650eae00f430c8c7f0fee40f408a82d707b6417482d857b1ea501663ca875700b1015600382d105ae3d22020c041030611048244041a0d6466c16992368013259c0a180b504f609f408c8009008211540a393cf02f2026a020c009028602d413d800704fa1f6c22686c5008221a4038400980ee1ae40d480090fb6231a004c077035202d408c86b900122324392808d166a01544178812811b050c13e819704f6001c088809b007a0b8c04640098232050c05a827b001201dc0d4827d0f22160407f40b580ee046435c818112ce02d207fc0330222026c01e80ff21b9065e2a292c8831f0fd42cc4119823200f40a7c0330bee17e40058087026904662f8814e8097150c02586c120dd04460a1827b04fa168204dd07d1eb6420c2d0809a815b021c01980ad0d6e0464088817482f7030c0e697288223021c088800b17e205ea0c6c08701df37e401840d5854a042a068c0d101aa03bc91d418385ae0b748b9417780ee0bfc102875701c220620b7c67b007904a6378879703d1033e108879d019d045e340843705e1044e378877d03d1042e06782fd12ce1e5a070c0cf1afa0a9202dc73903e20bf4183877d0e2a016a05fc28d004e0abc53b8ea51a2a3e0a052c08701c1023657192c080470234011407d9e3615f478b4069800e3c1c16b8bd0800f259c003403f810e04a2017c6030079001e0178177000e00fc000806902de46cc301803d0afa41ac170919a80d300bc01f80a50002042c03b8177000e02fc005811726520954c0b807c807f001c08587db00d100be003803f017e044c0bb810b0c0600cc01e807b005d00fe01f810a80fb01f40bacdf9007901f603e804d150e1e34a4e817a8227042c137814280d31f6405f403f84fa050a003c10b007e00040a1824512ce001c7aa82e100d23dfa003c9670216050c122803f000e0294034c26f005d001e08989670216050c1228033007e05d4003800b022e01a433986030b4a1c243ef406980161e1c78a81052712004400980691c3e) (ReplayFast.packedGroup 6 0x3c0738677074a02b45d6802f302d00160029569001e021c02789a30102021c03b80170022007405688030036022406081dd12ce043c83a878d012e000200ec6b91766024c018804b0eae31ea00dc9a30c0a034c040800b010e229c00d8039033222340ee806b021e016447485f50186160c5d681070f1600bc02f401b80ee13d41508ae9019e0074025401180ee005c0088031015a006c010820f017d008603b8017002200c4056801b004a00d4409801d004100d636f86e31b9d007603b801712620072018c6b9002602345d981e8804b01dc00b801112ce033407482a3082e033c4098021003a1ae4009808d03d1008601780aa803b02b403b80171346020404380a901d61d1c474802700d600d401c4017804a005c066821e80231d144d18011010e007404780ad0036008405494a7279614043e2889b00fd0086040808f015a200c025807d0d2e064c61a8019030a49ca00ec74501a6268c0408011010e1ffc38b893102b6007405686b9014a012c013819317920084681401d8e2e1d144d18081010e229c00d80a9106601f43fa8193186a00c400c803920020132002c00b0022021c33a81cf00ce02b400e801b00c6009c0208829104e00f403b80430bee01ec00280450ea621ec3eb87d10602247c07082a5041e0fd41fc869b06ca00da022c077104e073c056801b0cea035c04d895c808701dc03880d700c10106043800f009e002c0438067008201c42fb807b000a1f5c458404180ee006c33a887d01ae21340508060807b002c0438067001e038c07380e50146152c2a4802f00e202aa00ec67530e2007432a884900821d8ca30875f10520c0430c803d0086014c04d809f2286259c17e95f904162002021c00f010e01dc027403d805e01bc409803c8083007432a867518f6139c017807110fe00f40248426803b19d43bf888518f601c2008c033002200744d980ad12ea00e424b817326d2213c33a804100a613ec2ee86072d02430c0658027008a011c0218c8500b602c402e80d480a7003c043804e802300744d980ad12ea00e424b884f0cea05cc043877f0016530c0138067086a00cc038884f00f617dc7848c190cb6140c3ee80b3048e0044057401d80d213ec0b9801d013202b200ec06900ee027427d8033010201040b9805302fe007401c806b134619ac35b8073001a0aea039c07702fe006c6be8ac70e4e56b454d885309990076020931d15ce5c84076801b003a0252029c09d00660204020808500a6268c039806b9006181435a800b010e06640ee888d26620164223810e80a719ac35b975f15de59ac029855700d5021603484fb02e6029c35b8084814f229c42996c4810b1ad4005809d00d20104043804b2ad2021404b80a6813b01040438069006613ec04e808102e6026405688e901d5026603b86b9011e2ecc009809902fe032c40c40738fd600e2035c6b70cd600bc36340698066021c0078041009f0774071404182e6003c04386771c9e361c0f080e5008201cc31e84af009d017602e8a9b18d6034437080b102d501762018d7d0dee1df4085402d82d2067c0b7802d2efa062c0a280cd08de05c2016c169033e05bc034806b00ba00b2053cae70071022600484ab0159019e019806703ba0162033c03f000600fc0ac808900ce0fb2044c1d30241019e33a80ed01d2392c406805d06f5018600180770cea00bc03887e90fce1ddc3de86f710fa47940308876807f003c01f4065801e04aa030c71f007901760a0813e809700bc033403980660774030804b007200cc00781d3016a357402e404b809655a405b404b80c202e405680a7010223a4032888b0d7e012c01981d30112017452484cb1059029e00580a700ca00cc4a79405016e2fc401740b9a6f6018205bc087152502d604380f0816701c43a9814c814b00240bb40a38d6605ea04fc1f30225026e37a812881331bd43744097801214e2049c0090c6902460048a0c811f004c461408b80123382041c571013100f62ce803c80fb1d9401e40718ec200f2037c091007901ae045803c80d3023c01e4065810e040a030c0870201017604380da80b3021c0914057aeaa04da026c087020d00e604380388097021c07d4041810e054a018c0870329008609c804c801f002c019800f0062012a007c0310016021c02c8031010e002c0ac8021008205cc18485df105a003c6c384af025a013e33b8f21074a020467f80ac8043002c043803100b200c40208309010e19dc3f5800b00423c841d28df92ad20fb409a8bc5006604b441b8371176e030c554403180ae02b4032808100c223a401885cd010e00cc0d6804f007a180c02e932900f2027c08e404f80ca0204018806100ae02b402780c301ba23a42e68309010e15c400c8bad03222c6408e4061809e019402b8031015a02042e680410612021c69d80791bf200f401980dd018607745518bad0322361c08e405d809e019402b80310c0619cc05680810b9a0104043803301ba030c2fa8aa300ba432c24b8039263a062202ec08701e6010418480f92c9e2f140b9906d1e32159c24b84ab007213c4037899d0d5a387c153875b002201842b44031808218fc0438031009e00cc2fa80c30612173407c808702ce015c05686b3008208e40d7860321963cac87188af1152160a02bc057004e013c9e7803301ba030c1b9805c80af))) (q (ReplayFast.packedGroup 4 0x21c53182ed002a057c41b9075002200cc06180651aba005a008c00114c60bb400a8837015a01e40a8948113450036000808707aa00ac176801502be5d1a002c0bb000201e4043800502a205844d18009010227844038199226a00e40458836801300cc000800300a5001e00180e4800b00cc0038009000a33341f64009b02e00bc00386770046000403c813d001e021c4539481106e5b44001912b0a96039a003c00100a100160e98c4a80030044006800700ea0024056803301820224002808712ce002c010906d00361e3400087db208e074c0869569024214c406f4021829e00460068033018202244b3802f002241b403b8125208d00360068174803b1ae4025401b8066001402a401980ee019200bc1d3026500460198005001e021c0e980d8801b00cc0e98005001e021c06c80770022001400c808701920a54040866b001e03640a586b7114a207c0a48831002e009c3a3803300f604cc2ab80c30bf24c040068a2f3081005e102838301aa186411782830aad00460198005010e00ec06f800b02422fc409940078112001a002c033000a004403b8017005a19dc3bc8169033e0fb4c0b8ceb01da0d3c0b295630106011c0144011800a55a40b4800b001e021c073803f01ca030c008808113a6501403a8c91005d0046005803f010e) (q (ReplayFast.packedGroup 2 0x115c3928091006601dc00c803f17e20392001c00700220034002800b000201e40078087114e005441b800300120394019813d0186074c7fd80d9217a43a407b83ec800f00440068005011e02b400a800720ea030c0194007815a000403c800f010e057c4058006802b00040328057000601b2008c0050002) (ReplayFast.packedGroup 1 0xab4800100f2000c24784a90072022c05640038016000400f800f010e00140038003015a148400e80130cfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39483 : (runProg 6 (evenMask 217) (s39483,get4 s39483 0) p39483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 29] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h72 h78 h92 h94 h102 h112 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s39483 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2950,Z6912,(R u1 Z3 1)⟩,⟨Z907,Z3794,(R (R Z7588 u92 92) u94 94),Z907⟩,⟨(R Z1358 u94 94),(R Z4857 u72 72),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u120 (R u112 Z2083 112) 120),Z5464,(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩⟩,⟨⟨Z164,(R (R Z3101 u92 92) u128 128),(R Z7021 u128 128),Z164⟩,⟨Z1034,(R Z4043 u72 72),(R Z7759 u92 92),Z1034⟩,⟨(R Z1515 u94 94),Z4968,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2299 45),Z5611,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u16 Z355 16),Z3328,(R Z7217 u92 92),(R u16 Z355 16)⟩,⟨Z1144,Z4470,Z1144,Z1144⟩,⟨Z1618,Z5211,Z1618,Z1618⟩,⟨(R u49 Z2523 49),Z5862,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 Z577 16),Z3572,(R Z7434 u92 92),(R u16 Z577 16)⟩,⟨(R Z1226 u56 56),(R Z4775 u72 72),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1858,Z5314,Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z6787,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2983,(R Z6949 u92 92),(R u65 Z27 65)⟩,⟨Z957,Z3842,Z7628,Z957⟩,⟨Z1403,(R (R Z4877 u72 72) u102 102),Z1403,Z1403⟩,⟨Z2197,(R Z5486 u102 102),Z2197,Z2197⟩⟩,⟨⟨(R u1 Z195 1),(R u109 Z3150 109),(R Z7073 u94 94),(R u1 Z195 1)⟩,⟨Z1070,Z4112,(R Z7785 u94 94),Z1070⟩,⟨Z1534,Z4988,Z1534,Z1534⟩,⟨(R u109 Z2325 109),Z5671,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u16 Z371 16),Z3433,(R Z7250 u92 92),(R u16 Z371 16)⟩,⟨Z1160,Z4552,Z1160,Z1160⟩,⟨Z1636,Z5235,Z1636,Z1636⟩,⟨(R u113 Z2555 113),(R Z6097 u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u109 Z660 109),Z3608,(R Z7457 u94 94),(R u109 Z660 109)⟩,⟨Z1267,(R Z4798 u72 72),Z1267,Z1267⟩,⟨Z1886,Z5342,Z1886,Z1886⟩,⟨Z2778,Z6823,Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u43 Z3005 43),Z6969,(R u1 Z45 1)⟩,⟨Z986,Z3878,(R Z7658 u94 94),Z986⟩,⟨Z1422,Z4923,Z1422,Z1422⟩,⟨(R u43 Z2222 43),Z5519,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨(R u14 Z261 14),(R Z3205 u128 128),(R Z7130 u92 92),(R u14 Z261 14)⟩,⟨Z1098,Z4228,Z7819,Z1098⟩,⟨Z1581,(R Z5013 u102 102),Z1581,Z1581⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5742,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z488,Z3489,Z7276,Z488⟩,⟨Z1181,(R Z4626 u102 102),Z1181,Z1181⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5258,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z6597 u94 94) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z762,Z3674,(R Z7487 u128 128),Z762⟩,⟨Z1306,(R Z4816 u72 72),Z1306,Z1306⟩,⟨Z1962,Z5388,Z1962,Z1962⟩,⟨(R u120 Z2822 120),(R Z6854 u94 94),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3059,(R Z6997 u92 92),(R u65 Z115 65)⟩,⟨Z1003,(R Z4004 u72 72),Z7713,Z1003⟩,⟨Z1439,Z4946,Z1439,Z1439⟩,⟨(R u43 Z2245 43),Z5550,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z321,(R (R Z3260 u111 111) u128 128),Z7158,Z321⟩,⟨Z1114,(R Z4338 u102 102),Z1114,Z1114⟩,⟨Z1602,Z5046,Z1602,Z1602⟩,⟨(R u113 Z2507 113),Z5773,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3525,Z7416,(R u43 Z531 43)⟩,⟨Z1197,(R Z4740 u72 72),Z1197,Z1197⟩,⟨(R u43 Z1792 43),Z5283,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u120 Z2671 120),Z6728,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z3715,(R (R Z7538 u94 94) u128 128),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1322,(R Z4836 u72 72),Z1322,Z1322⟩,⟨Z2032,Z5437,Z2032,Z2032⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6883 u128 128),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2963,Z6934,(R u1 Z9 1)⟩,⟨Z922,Z3800,(R Z7597 u94 94),Z922⟩,⟨Z1362,(R Z4861 u72 72),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5470,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z175,Z3105,Z7025,Z175⟩,⟨(R Z1039 u92 92),Z4068,(R Z7769 u94 94),(R Z1039 u92 92)⟩,⟨(R u14 Z1522 14),Z4972,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u45 Z2308 45),Z5642,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z359,Z3353,Z7227,Z359⟩,⟨Z1148,Z4488,Z1148,Z1148⟩,⟨Z1622,Z5215,Z1622,Z1622⟩,⟨(R u49 Z2527 49),(R Z5994 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3582,(R (R Z7444 u92 92) u94 94),(R (R Z612 u80 80) u92 92)⟩,⟨Z1232,(R Z4782 u72 72),Z1232,Z1232⟩,⟨Z1863,Z5318,Z1863,Z1863⟩,⟨Z2731,Z6794,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2988,Z6955,(R u65 Z31 65)⟩,⟨Z962,Z3854,(R Z7634 u94 94),Z962⟩,⟨(R Z1409 u92 92),(R Z4883 u72 72),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2203,Z5492,Z2203,Z2203⟩⟩,⟨⟨(R u65 Z221 65),Z3162,Z7092,(R u65 Z221 65)⟩,⟨Z1077,Z4194,(R Z7789 u94 94),Z1077⟩,⟨(R u14 Z1538 14),Z4993,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨Z2329,Z5707,Z2329,Z2329⟩⟩,⟨⟨Z406,Z3452,(R Z7257 u94 94),Z406⟩,⟨Z1164,(R Z4560 u102 102),Z1164,Z1164⟩,⟨Z1640,(R Z5239 u102 102),Z1640,Z1640⟩,⟨Z2574,(R Z6134 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u16 (R u14 Z672 14) 16),Z3619,Z7464,(R u16 (R u14 Z672 14) 16)⟩,⟨Z1281,(R Z4802 u72 72),Z1281,Z1281⟩,⟨Z1890,Z5360,Z1890,Z1890⟩,⟨(R Z2808 u56 56),Z6833,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u107 Z3028 107),Z6975,(R u65 Z65 65)⟩,⟨Z991,Z3882,Z7683,Z991⟩,⟨Z1426,Z4927,Z1426,Z1426⟩,⟨(R u107 Z2226 107),Z5532,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z270,(R Z3209 u94 94),(R Z7138 u94 94),Z270⟩,⟨Z1102,Z4248,Z7833,Z1102⟩,⟨Z1585,Z5019,Z1585,Z1585⟩,⟨(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z5755,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨Z501,Z3496,(R Z7292 u128 128),Z501⟩,⟨Z1185,Z4652,Z1185,Z1185⟩,⟨Z1731,Z5267,Z1731,Z1731⟩,⟨(R Z2650 u56 56),Z6716,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z3680,(R Z7503 u94 94),(R (R Z773 u80 80) u111 111)⟩,⟨Z1310,(R Z4820 u72 72),Z1310,Z1310⟩,⟨Z1967,Z5420,Z1967,Z1967⟩,⟨Z2839,Z6858,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3070,(R Z7001 u94 94),(R u65 Z125 65)⟩,⟨Z1007,(R Z4011 u72 72),(R (R Z7734 u92 92) u94 94),Z1007⟩,⟨Z1471,Z4953,Z1471,Z1471⟩,⟨(R u43 Z2252 43),Z5574,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z340,Z3265,(R Z7172 u128 128),Z340⟩,⟨Z1122,Z4359,Z1122,Z1122⟩,⟨Z1606,Z5193,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z5786,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3545,Z7420,(R u107 Z545 107)⟩,⟨Z1201,(R Z4744 u72 72),Z1201,Z1201⟩,⟨(R u107 Z1819 107),(R Z5290 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2678,(R Z6739 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3733,(R Z7566 u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1326,(R (R Z4841 u72 72) u102 102),Z1326,Z1326⟩,⟨(R Z2044 u111 111),Z5444,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R (R u120 Z2892 120) u128 128),Z6889,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2971,Z6938,(R u65 Z19 65)⟩,⟨Z927,Z3814,(R Z7601 u94 94),Z927⟩,⟨Z1381,(R Z4867 u72 72),Z1381,Z1381⟩,⟨Z2155,Z5474,Z2155,Z2155⟩⟩,⟨⟨Z183,(R u45 Z3125 45),(R Z7030 u128 128),Z183⟩,⟨Z1044,Z4084,(R Z7776 u94 94),Z1044⟩,⟨Z1526,Z4978,Z1526,Z1526⟩,⟨(R u45 Z2312 45),Z5657,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z363,Z3382,Z7233,Z363⟩,⟨Z1152,Z4514,Z1152,Z1152⟩,⟨Z1626,Z5221,Z1626,Z1626⟩,⟨(R u49 Z2531 49),(R Z6062 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3593,(R Z7449 u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u120 Z1240 120),(R Z4786 u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1873,Z5325,Z1873,Z1873⟩,⟨(R Z2757 u56 56),Z6802,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2992,(R Z6961 u92 92),(R u1 Z36 1)⟩,⟨Z971,Z3861,(R Z7647 u92 92),Z971⟩,⟨Z1414,(R Z4891 u72 72),Z1414,Z1414⟩,⟨(R u43 Z2210 43),Z5498,(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨(R u65 Z231 65),Z3176,Z7107,(R u65 Z231 65)⟩,⟨Z1089,Z4204,(R (R Z7793 u94 94) u128 128),Z1089⟩,⟨Z1573,Z5001,Z1573,Z1573⟩,⟨(R u45 Z2337 45),Z5711,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z449 65),Z3458,(R Z7261 u94 94),(R u65 Z449 65)⟩,⟨Z1168,Z4580,Z1168,Z1168⟩,⟨Z1647,Z5245,Z1647,Z1647⟩,⟨(R u49 Z2588 49),Z6302,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z3639,Z7475,(R u16 (R u14 Z683 14) 16)⟩,⟨Z1287,(R Z4806 u72 72),Z1287,Z1287⟩,⟨(R u109 Z1931 109),(R Z5374 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2812 u56 56),(R Z6844 u92 92),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u107 Z3037 107),Z6980,(R u65 Z69 65)⟩,⟨Z995,Z3886,(R (R Z7696 u92 92) u128 128),Z995⟩,⟨Z1430,Z4934,Z1430,Z1430⟩,⟨(R u107 Z2232 107),Z5539,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3220,(R Z7142 u94 94),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1106,Z4254,(R Z7845 u128 128),Z1106⟩,⟨Z1589,Z5027,Z1589,Z1589⟩,⟨(R u49 Z2491 49),(R Z5761 u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3503,(R Z7402 u94 94),(R Z508 u78 78)⟩,⟨Z1189,Z4688,Z1189,Z1189⟩,⟨Z1756,Z5271,Z1756,Z1756⟩,⟨(R Z2654 u56 56),Z6720,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z3688,(R (R Z7522 u92 92) u94 94),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1314,(R Z4826 u72 72),Z1314,Z1314⟩,⟨Z2008,Z5424,Z2008,Z2008⟩,⟨(R u120 Z2872 120),Z6870,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3074,(R Z7005 u94 94),(R u65 Z130 65)⟩,⟨Z1018,(R (R Z4020 u72 72) u102 102),(R (R Z7738 u92 92) u94 94),Z1018⟩,⟨Z1491,Z4957,Z1491,Z1491⟩,⟨(R u107 Z2272 107),Z5588,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z346,(R (R Z3290 u48 48) u56 56),(R Z7193 u94 94),Z346⟩,⟨Z1128,Z4382,Z1128,Z1128⟩,⟨Z1610,Z5198,Z1610,Z1610⟩,⟨(R u113 Z2515 113),(R Z5793 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3551,(R Z7425 u94 94),(R u107 Z556 107)⟩,⟨Z1206,(R Z4750 u72 72),Z1206,Z1206⟩,⟨Z1837,Z5296,Z1837,Z1837⟩,⟨(R u49 Z2694 49),(R Z6755 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3739,Z7572,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1333,(R Z4847 u72 72),Z1333,Z1333⟩,⟨Z2049,Z5448,Z2049,Z2049⟩,⟨Z2916,Z6896,Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2976,Z6942,(R u65 Z23 65)⟩,⟨Z933,Z3823,Z7607,Z933⟩,⟨Z1385,(R Z4873 u72 72),Z1385,Z1385⟩,⟨Z2178,Z5480,Z2178,Z2178⟩⟩,⟨⟨(R Z190 u72 72),(R u109 Z3141 109),(R Z7036 u128 128),(R Z190 u72 72)⟩,⟨Z1064,(R Z4092 u102 102),(R Z7780 u94 94),Z1064⟩,⟨Z1530,Z4982,Z1530,Z1530⟩,⟨(R u109 Z2317 109),Z5665,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u16 Z367 16),Z3415,Z7241,(R u16 Z367 16)⟩,⟨Z1156,Z4528,Z1156,Z1156⟩,⟨Z1632,Z5226,Z1632,Z1632⟩,⟨(R u113 Z2551 113),Z6078,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z3599,(R Z7453 u94 94),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1254,(R Z4792 u72 72),Z1254,Z1254⟩,⟨Z1880,Z5331,Z1880,Z1880⟩,⟨Z2769,Z6811,Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2996,Z6965,(R u1 Z41 1)⟩,⟨Z982,Z3873,(R Z7654 u94 94),Z982⟩,⟨Z1418,(R Z4902 u72 72),Z1418,Z1418⟩,⟨(R u43 Z2214 43),Z5509,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u65 Z239 65),Z3183,(R Z7117 u128 128),(R u65 Z239 65)⟩,⟨Z1094,Z4214,Z7798,Z1094⟩,⟨Z1577,Z5009,Z1577,Z1577⟩,⟨(R u112 (R u109 Z2358 109) 112),Z5719,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩⟩,⟨⟨(R u14 Z472 14),Z3464,Z7265,(R u14 Z472 14)⟩,⟨Z1177,Z4588,Z1177,Z1177⟩,⟨(R (R (R Z1675 u80 80) u94 94) u128 128),Z5252,(R (R (R Z1675 u80 80) u94 94) u128 128),(R (R (R Z1675 u80 80) u94 94) u128 128)⟩,⟨(R u113 Z2605 113),(R Z6574 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z724,Z3656,(R Z7482 u128 128),Z724⟩,⟨Z1301,(R Z4812 u72 72),Z1301,Z1301⟩,⟨Z1953,Z5380,Z1953,Z1953⟩,⟨(R u120 Z2818 120),(R Z6850 u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩⟩,⟨⟨⟨Z88,(R u107 Z3045 107),(R Z6993 u92 92),Z88⟩,⟨Z999,(R Z3976 u72 72),(R Z7702 u94 94),Z999⟩,⟨Z1434,Z4938,Z1434,Z1434⟩,⟨(R u107 Z2240 107),Z5544,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z308,Z3236,Z7147,Z308⟩,⟨Z1110,Z4324,Z1110,Z1110⟩,⟨Z1593,Z5036,Z1593,Z1593⟩,⟨(R u49 Z2499 49),(R Z5767 u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z512,Z3519,Z7411,Z512⟩,⟨Z1193,(R Z4736 u72 72),Z1193,Z1193⟩,⟨Z1781,(R Z5277 u102 102),Z1781,Z1781⟩,⟨(R u120 Z2665 120),Z6724,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u16 Z783 16),Z3708,(R Z7534 u94 94),(R u16 Z783 16)⟩,⟨Z1318,(R (R Z4830 u72 72) u102 102),Z1318,Z1318⟩,⟨Z2020,Z5431,Z2020,Z2020⟩,⟨(R u120 Z2879 120),Z6874,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨Z159,Z3078,Z7010,Z159⟩,⟨Z1025,(R Z4038 u72 72),(R (R Z7747 u92 92) u128 128),Z1025⟩,⟨Z1509,Z4963,Z1509,Z1509⟩,⟨(R u107 Z2276 107),Z5607,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R Z350 u72 72),Z3320,Z7200,(R Z350 u72 72)⟩,⟨Z1137,Z4426,Z1137,Z1137⟩,⟨Z1614,Z5207,Z1614,Z1614⟩,⟨(R u113 Z2519 113),(R Z5826 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z567,Z3559,Z7430,Z567⟩,⟨Z1218,(R Z4771 u72 72),Z1218,Z1218⟩,⟨Z1849,Z5310,Z1849,Z1849⟩,⟨(R u113 Z2712 113),Z6780,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z894,Z3765,Z7576,Z894⟩,⟨Z1353,(R (R Z4851 u72 72) u102 102),Z1353,Z1353⟩,⟨Z2062,Z5454,Z2062,Z2062⟩,⟨(R u113 Z2934 113),(R Z6907 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2958,(R Z6916 u128 128),(R u1 Z4 1)⟩,⟨Z908,Z3795,(R Z7591 u92 92),Z908⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z4858 u72 72),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u120 (R u112 Z2092 112) 120),(R Z5465 u102 102),(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩⟩,⟨⟨Z165,(R Z3102 u92 92),Z7022,Z165⟩,⟨(R Z1036 u92 92),(R Z4044 u72 72),(R Z7763 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1516 u94 94),Z4969,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2300 45),Z5614,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z356,Z3339,(R Z7218 u94 94),Z356⟩,⟨(R Z1145 u94 94),Z4472,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1619,Z5212,Z1619,Z1619⟩,⟨(R u49 Z2524 49),Z5872,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z579,Z3574,(R Z7435 u94 94),Z579⟩,⟨Z1228,(R (R Z4776 u72 72) u102 102),Z1228,Z1228⟩,⟨Z1859,Z5315,Z1859,Z1859⟩,⟨(R u113 Z2720 113),Z6788,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2984,(R Z6950 u94 94),(R u65 Z28 65)⟩,⟨Z958,Z3843,(R Z7629 u128 128),Z958⟩,⟨Z1404,(R (R Z4880 u72 72) u102 102),Z1404,Z1404⟩,⟨Z2200,(R Z5487 u102 102),Z2200,Z2200⟩⟩,⟨⟨(R u1 Z200 1),(R u109 Z3151 109),Z7078,(R u1 Z200 1)⟩,⟨Z1071,Z4116,(R (R Z7786 u94 94) u128 128),Z1071⟩,⟨(R u14 Z1535 14),Z4989,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u109 Z2326 109),(R Z5681 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z372,Z3434,(R Z7253 u92 92),Z372⟩,⟨Z1161,Z4554,Z1161,Z1161⟩,⟨(R u16 Z1637 16),Z5236,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2556 113),(R Z6098 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3610,(R Z7458 u94 94),(R u109 Z663 109)⟩,⟨Z1275,(R Z4799 u72 72),Z1275,Z1275⟩,⟨Z1887,Z5349,Z1887,Z1887⟩,⟨(R Z2785 u102 102),Z6824,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u43 Z3009 43),(R Z6970 u128 128),(R u65 Z62 65)⟩,⟨Z988,Z3879,(R (R Z7659 u94 94) u128 128),Z988⟩,⟨Z1423,Z4924,Z1423,Z1423⟩,⟨(R u43 Z2223 43),Z5521,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z3206 u94 94) u128 128),(R Z7131 u92 92),(R u14 Z262 14)⟩,⟨Z1099,Z4232,(R Z7822 u128 128),Z1099⟩,⟨Z1582,Z5014,Z1582,Z1582⟩,⟨(R u112 Z2472 112),Z5750,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z489,Z3491,(R Z7277 u128 128),Z489⟩,⟨Z1182,(R Z4628 u102 102),Z1182,Z1182⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5262,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,(R (R Z6598 u94 94) u128 128),Z2626,Z2626⟩⟩,⟨⟨Z764,Z3675,(R Z7488 u128 128),Z764⟩,⟨Z1307,(R Z4817 u72 72),Z1307,Z1307⟩,⟨Z1964,Z5402,Z1964,Z1964⟩,⟨(R u120 Z2823 120),(R (R Z6855 u94 94) u128 128),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3063,(R Z6998 u92 92),(R u65 Z116 65)⟩,⟨Z1004,(R Z4008 u72 72),Z7715,Z1004⟩,⟨Z1466,Z4949,Z1466,Z1466⟩,⟨(R u43 Z2246 43),Z5558,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z323,(R (R Z3261 u111 111) u128 128),(R Z7162 u128 128),Z323⟩,⟨Z1115,Z4344,Z1115,Z1115⟩,⟨Z1603,Z5054,Z1603,Z1603⟩,⟨(R u113 Z2508 113),Z5776,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3527,Z7417,(R u43 Z532 43)⟩,⟨Z1198,(R Z4741 u72 72),Z1198,Z1198⟩,⟨(R u43 Z1804 43),Z5284,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u120 Z2672 120),(R Z6730 u128 128),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u16 Z794 16),Z3716,(R Z7545 u128 128),(R u16 Z794 16)⟩,⟨Z1323,(R Z4837 u72 72),Z1323,Z1323⟩,⟨Z2038,Z5440,Z2038,Z2038⟩,⟨(R u120 Z2889 120),Z6886,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2965,Z6935,(R u1 Z11 1)⟩,⟨Z923,Z3810,(R Z7598 u94 94),Z923⟩,⟨Z1363,(R Z4862 u72 72),Z1363,Z1363⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5471,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z176,(R u45 Z3108 45),(R Z7026 u128 128),Z176⟩,⟨(R Z1040 u92 92),Z4070,(R Z7772 u94 94),(R Z1040 u92 92)⟩,⟨Z1523,Z4973,Z1523,Z1523⟩,⟨(R u45 Z2309 45),Z5651,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z360,Z3357,(R Z7228 u92 92),Z360⟩,⟨Z1149,Z4492,Z1149,Z1149⟩,⟨Z1623,Z5216,Z1623,Z1623⟩,⟨(R u49 Z2528 49),Z6006,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3585,(R Z7445 u92 92),(R Z613 u80 80)⟩,⟨(R u120 Z1234 120),(R Z4783 u72 72),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1864,(R Z5319 u102 102),Z1864,Z1864⟩,⟨Z2734,(R Z6797 u94 94),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2989,(R Z6958 u128 128),(R u65 Z32 65)⟩,⟨Z967,Z3858,Z7636,Z967⟩,⟨(R Z1410 u92 92),(R Z4886 u72 72),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2204,Z5493,Z2204,Z2204⟩⟩,⟨⟨(R u65 Z225 65),Z3169,Z7095,(R u65 Z225 65)⟩,⟨Z1082,Z4196,(R (R Z7790 u94 94) u128 128),Z1082⟩,⟨(R u14 Z1539 14),Z4996,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u45 Z2334 45),Z5708,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3454,(R Z7258 u94 94),(R u1 Z414 1)⟩,⟨Z1165,Z4562,Z1165,Z1165⟩,⟨(R u16 Z1642 16),Z5240,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2575,Z6145,Z2575,Z2575⟩⟩,⟨⟨(R u14 Z676 14),Z3620,Z7471,(R u14 Z676 14)⟩,⟨Z1283,(R Z4803 u72 72),Z1283,Z1283⟩,⟨(R u45 Z1892 45),Z5362,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2809 u56 56),(R (R Z6839 u92 92) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u107 Z3031 107),Z6976,(R u65 Z66 65)⟩,⟨Z992,Z3883,(R Z7684 u128 128),Z992⟩,⟨Z1427,(R Z4929 u102 102),Z1427,Z1427⟩,⟨(R u107 Z2228 107),Z5533,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z3210 u94 94) u128 128),(R Z7139 u94 94),(R (R Z294 u72 72) u78 78)⟩,⟨Z1103,Z4249,(R Z7839 u128 128),Z1103⟩,⟨Z1586,Z5020,Z1586,Z1586⟩,⟨(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z5758,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨Z505,Z3498,Z7398,Z505⟩,⟨Z1186,Z4664,Z1186,Z1186⟩,⟨Z1742,Z5268,Z1742,Z1742⟩,⟨(R Z2651 u56 56),Z6717,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z3682,(R Z7511 u128 128),(R (R Z774 u80 80) u111 111)⟩,⟨Z1311,(R Z4823 u72 72),Z1311,Z1311⟩,⟨Z1969,Z5421,Z1969,Z1969⟩,⟨(R u120 Z2867 120),Z6863,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3071,(R Z7002 u94 94),(R u65 Z126 65)⟩,⟨Z1008,(R Z4012 u72 72),(R (R Z7735 u92 92) u94 94),Z1008⟩,⟨Z1477,Z4954,Z1477,Z1477⟩,⟨(R u112 (R u107 Z2269 107) 112),Z5575,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨Z341,Z3268,Z7190,Z341⟩,⟨Z1124,Z4360,Z1124,Z1124⟩,⟨Z1607,Z5194,Z1607,Z1607⟩,⟨(R u113 Z2512 113),Z5787,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3546,(R Z7422 u128 128),(R u107 Z547 107)⟩,⟨Z1202,(R Z4745 u72 72),Z1202,Z1202⟩,⟨(R u107 Z1827 107),(R Z5291 u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,Z6742,Z2681,Z2681⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3735,(R Z7568 u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1327,(R Z4842 u72 72),Z1327,Z1327⟩,⟨(R Z2046 u111 111),Z5445,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2893,(R Z6891 u92 92),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2972,Z6939,(R u65 Z20 65)⟩,⟨Z930,Z3818,(R Z7602 u94 94),Z930⟩,⟨Z1382,(R (R Z4868 u72 72) u102 102),Z1382,Z1382⟩,⟨Z2175,Z5475,Z2175,Z2175⟩⟩,⟨⟨Z187,(R u109 Z3134 109),Z7031,Z187⟩,⟨Z1057,Z4086,(R Z7777 u94 94),Z1057⟩,⟨(R u14 Z1527 14),Z4979,(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u109 Z2314 109),Z5662,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u16 Z364 16),Z3388,Z7236,(R u16 Z364 16)⟩,⟨Z1153,Z4516,Z1153,Z1153⟩,⟨Z1629,Z5222,Z1629,Z1629⟩,⟨(R u49 Z2532 49),(R Z6065 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3595,(R Z7450 u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u120 Z1242 120),(R Z4789 u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1875,Z5326,Z1875,Z1875⟩,⟨Z2759,Z6806,Z2759,Z2759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2993,(R Z6962 u94 94),(R u1 Z38 1)⟩,⟨Z979,Z3864,(R Z7648 u92 92),Z979⟩,⟨Z1415,(R Z4892 u72 72),Z1415,Z1415⟩,⟨(R u43 Z2211 43),Z5506,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3179,(R Z7108 u92 92),(R u65 Z232 65)⟩,⟨Z1090,Z4206,(R (R Z7795 u94 94) u128 128),Z1090⟩,⟨Z1574,Z5002,Z1574,Z1574⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5714,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z455,Z3460,(R Z7262 u94 94),Z455⟩,⟨Z1173,Z4582,Z1173,Z1173⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5246,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2602 113),(R Z6314 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z3652,Z7479,(R u16 (R u14 Z685 14) 16)⟩,⟨Z1292,(R Z4807 u72 72),Z1292,Z1292⟩,⟨(R Z1939 u102 102),Z5375,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2815 120),(R (R Z6847 u92 92) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u107 Z3041 107),(R Z6981 u128 128),(R u65 Z70 65)⟩,⟨Z996,Z3887,(R Z7697 u94 94),Z996⟩,⟨Z1431,Z4935,Z1431,Z1431⟩,⟨(R u107 Z2233 107),Z5541,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3232,(R Z7143 u94 94),(R (R Z298 u78 78) u102 102)⟩,⟨Z1107,Z4256,(R Z7851 u128 128),Z1107⟩,⟨Z1590,(R Z5030 u102 102),Z1590,Z1590⟩,⟨(R u49 Z2492 49),(R Z5762 u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z509,Z3505,Z7405,Z509⟩,⟨Z1190,Z4732,Z1190,Z1190⟩,⟨(R Z1778 u102 102),Z5274,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 Z2659 120),(R Z6721 u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z3690,(R Z7526 u92 92),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1315,(R Z4827 u72 72),Z1315,Z1315⟩,⟨Z2015,Z5425,Z2015,Z2015⟩,⟨(R u120 Z2873 120),Z6871,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨Z139,Z3075,(R Z7006 u94 94),Z139⟩,⟨Z1019,(R Z4024 u72 72),(R (R Z7739 u92 92) u94 94),Z1019⟩,⟨Z1503,(R Z4958 u102 102),Z1503,Z1503⟩,⟨(R u112 (R u107 Z2273 107) 112),Z5595,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨(R Z347 u72 72),Z3317,Z7195,(R Z347 u72 72)⟩,⟨Z1131,Z4396,Z1131,Z1131⟩,⟨Z1611,(R Z5200 u102 102),Z1611,Z1611⟩,⟨(R u113 Z2516 113),Z5814,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3553,Z7427,(R u107 Z557 107)⟩,⟨Z1207,(R Z4768 u72 72),Z1207,Z1207⟩,⟨Z1840,Z5300,Z1840,Z1840⟩,⟨(R u49 Z2699 49),Z6758,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3741,Z7573,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1341,(R Z4848 u72 72),Z1341,Z1341⟩,⟨Z2050,Z5451,Z2050,Z2050⟩,⟨(R u113 Z2921 113),Z6897,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2978,Z6943,(R u65 Z24 65)⟩,⟨Z934,Z3825,Z7608,Z934⟩,⟨Z1397,(R Z4874 u72 72),Z1397,Z1397⟩,⟨Z2179,(R Z5481 u102 102),Z2179,Z2179⟩⟩,⟨⟨(R Z192 u72 72),(R u109 Z3143 109),(R Z7044 u94 94),(R Z192 u72 72)⟩,⟨Z1065,Z4094,(R (R Z7781 u94 94) u128 128),Z1065⟩,⟨(R u14 Z1531 14),(R Z4983 u102 102),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u109 Z2322 109),Z5666,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u16 Z368 16),Z3417,Z7246,(R u16 Z368 16)⟩,⟨Z1157,Z4532,Z1157,Z1157⟩,⟨(R u16 Z1633 16),Z5229,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2552 113),Z6082,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3601,(R Z7454 u94 94),(R u45 Z634 45)⟩,⟨Z1255,(R Z4793 u72 72),Z1255,Z1255⟩,⟨Z1882,Z5337,Z1882,Z1882⟩,⟨(R u120 Z2771 120),Z6812,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2997,Z6966,(R u1 Z42 1)⟩,⟨Z983,Z3874,(R Z7655 u94 94),Z983⟩,⟨Z1419,(R Z4903 u72 72),Z1419,Z1419⟩,⟨(R u43 Z2216 43),Z5510,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z247,Z3184,(R Z7119 u94 94),Z247⟩,⟨Z1095,Z4216,Z7799,Z1095⟩,⟨Z1578,Z5010,Z1578,Z1578⟩,⟨(R u109 Z2361 109),(R Z5726 u102 102),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z475,Z3467,Z7272,Z475⟩,⟨Z1178,Z4596,Z1178,Z1178⟩,⟨(R (R (R Z1676 u80 80) u92 92) u128 128),Z5255,(R (R (R Z1676 u80 80) u92 92) u128 128),(R (R (R Z1676 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2613 113),(R Z6585 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u16 Z732 16),Z3665,Z7483,(R u16 Z732 16)⟩,⟨Z1302,(R Z4813 u72 72),Z1302,Z1302⟩,⟨Z1955,Z5381,Z1955,Z1955⟩,⟨(R u120 Z2819 120),(R Z6851 u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3047,(R Z6994 u92 92),(R u1 Z89 1)⟩,⟨Z1000,(R Z3984 u72 72),(R Z7703 u94 94),Z1000⟩,⟨Z1435,Z4939,Z1435,Z1435⟩,⟨(R (R u107 Z2241 107) u111 111),Z5545,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z309,Z3237,Z7150,Z309⟩,⟨Z1111,Z4328,Z1111,Z1111⟩,⟨Z1599,Z5039,Z1599,Z1599⟩,⟨(R u49 Z2502 49),Z5768,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3521,Z7412,(R u43 Z519 43)⟩,⟨Z1194,(R Z4737 u72 72),Z1194,Z1194⟩,⟨(R Z1782 u102 102),Z5278,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2666 120),Z6725,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u16 Z785 16),Z3710,(R Z7535 u94 94),(R u16 Z785 16)⟩,⟨Z1319,(R Z4831 u72 72),Z1319,Z1319⟩,⟨Z2021,Z5432,Z2021,Z2021⟩,⟨(R u120 Z2882 120),(R Z6877 u128 128),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨Z160,Z3080,Z7012,Z160⟩,⟨Z1027,(R Z4039 u72 72),(R Z7748 u92 92),Z1027⟩,⟨Z1510,Z4964,Z1510,Z1510⟩,⟨(R u107 Z2277 107),Z5608,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R Z351 u72 72),Z3321,(R Z7201 u128 128),(R Z351 u72 72)⟩,⟨Z1140,Z4430,Z1140,Z1140⟩,⟨Z1615,Z5208,Z1615,Z1615⟩,⟨(R u113 Z2520 113),(R Z5827 u102 102),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z568,Z3566,Z7431,Z568⟩,⟨Z1222,(R Z4772 u72 72),Z1222,Z1222⟩,⟨Z1850,Z5311,Z1850,Z1850⟩,⟨(R u113 Z2713 113),Z6781,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z904,Z3769,(R Z7577 u128 128),Z904⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4852 u72 72),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R Z2072 u56 56),Z5455,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u113 Z2937 113),(R Z6908 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2959,Z6932,(R u1 Z5 1)⟩,⟨Z920,Z3797,(R Z7592 u92 92),Z920⟩,⟨Z1360,(R Z4859 u72 72),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5466,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z166,(R (R Z3103 u92 92) u128 128),Z7023,Z166⟩,⟨(R Z1037 u92 92),(R Z4048 u72 72),(R Z7764 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1517 u94 94),Z4970,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2306 45),Z5615,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z357,Z3351,Z7219,Z357⟩,⟨(R Z1146 u94 94),Z4474,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1620,Z5213,Z1620,Z1620⟩,⟨(R u49 Z2525 49),Z5954,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3575,Z7442,(R u16 Z582 16)⟩,⟨Z1229,(R Z4778 u72 72),Z1229,Z1229⟩,⟨Z1860,Z5316,Z1860,Z1860⟩,⟨(R u113 Z2725 113),Z6789,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2985,Z6952,(R u65 Z29 65)⟩,⟨Z959,Z3845,(R Z7632 u128 128),Z959⟩,⟨(R Z1407 u92 92),(R (R Z4881 u72 72) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2201,Z5488,Z2201,Z2201⟩⟩,⟨⟨(R u1 Z201 1),Z3153,Z7082,(R u1 Z201 1)⟩,⟨Z1072,Z4120,(R Z7787 u94 94),Z1072⟩,⟨(R u14 Z1536 14),Z4990,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u109 Z2327 109),Z5697,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u16 Z373 16),Z3439,(R Z7255 u92 92),(R u16 Z373 16)⟩,⟨Z1162,Z4556,Z1162,Z1162⟩,⟨Z1638,Z5237,Z1638,Z1638⟩,⟨(R u113 Z2557 113),(R Z6099 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u109 Z664 109),Z3613,(R Z7459 u94 94),(R u109 Z664 109)⟩,⟨Z1276,(R Z4800 u72 72),Z1276,Z1276⟩,⟨Z1888,Z5353,Z1888,Z1888⟩,⟨Z2787,(R Z6828 u128 128),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u43 Z3018 43),(R Z6972 u92 92),(R u65 Z63 65)⟩,⟨Z989,Z3880,Z7668,Z989⟩,⟨Z1424,Z4925,Z1424,Z1424⟩,⟨(R u43 Z2224 43),Z5522,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z263,(R (R Z3207 u94 94) u128 128),(R Z7133 u92 92),Z263⟩,⟨Z1100,Z4244,(R Z7829 u128 128),Z1100⟩,⟨Z1583,Z5015,Z1583,Z1583⟩,⟨(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z5753 u102 102),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩⟩,⟨⟨Z499,Z3493,Z7285,Z499⟩,⟨Z1183,(R Z4640 u102 102),Z1183,Z1183⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5265,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,Z6713,Z2628,Z2628⟩⟩,⟨⟨Z767,Z3677,(R Z7492 u94 94),Z767⟩,⟨Z1308,(R (R Z4818 u72 72) u102 102),Z1308,Z1308⟩,⟨Z1965,Z5418,Z1965,Z1965⟩,⟨Z2828,Z6856,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3065,(R Z6999 u92 92),(R u65 Z117 65)⟩,⟨Z1005,(R Z4009 u72 72),(R Z7729 u128 128),Z1005⟩,⟨Z1467,Z4950,Z1467,Z1467⟩,⟨(R u43 Z2250 43),Z5569,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z324,(R (R Z3262 u111 111) u128 128),Z7163,Z324⟩,⟨Z1119,Z4357,Z1119,Z1119⟩,⟨Z1604,Z5055,Z1604,Z1604⟩,⟨(R u113 Z2509 113),Z5777,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z533,Z3534,Z7418,Z533⟩,⟨Z1199,(R Z4742 u72 72),Z1199,Z1199⟩,⟨(R u107 Z1815 107),(R Z5286 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2673 120),Z6736,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R u16 Z802 16) u48 48),Z3719,Z7552,(R (R u16 Z802 16) u48 48)⟩,⟨Z1324,(R Z4838 u72 72),Z1324,Z1324⟩,⟨Z2041,Z5441,Z2041,Z2041⟩,⟨(R (R u120 Z2890 120) u128 128),Z6887,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2968,(R Z6936 u92 92),(R u1 Z12 1)⟩,⟨Z924,Z3811,(R Z7599 u94 94),Z924⟩,⟨Z1365,(R Z4865 u72 72),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5472,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z181,(R u45 Z3115 45),Z7027,Z181⟩,⟨(R Z1041 u92 92),Z4076,(R Z7774 u94 94),(R Z1041 u92 92)⟩,⟨Z1524,Z4976,Z1524,Z1524⟩,⟨(R u45 Z2310 45),Z5652,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u16 Z361 16),Z3359,(R Z7229 u94 94),(R u16 Z361 16)⟩,⟨Z1150,Z4508,Z1150,Z1150⟩,⟨Z1624,Z5219,Z1624,Z1624⟩,⟨(R u49 Z2529 49),Z6042,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3589,(R Z7447 u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u120 Z1236 120),(R Z4784 u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1869,Z5321,Z1869,Z1869⟩,⟨Z2754,Z6800,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2990,Z6959,(R u65 Z34 65)⟩,⟨Z968,Z3859,Z7638,Z968⟩,⟨(R Z1411 u92 92),(R Z4887 u72 72),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2205,Z5496,Z2205,Z2205⟩⟩,⟨⟨(R u65 Z226 65),Z3171,(R Z7098 u94 94),(R u65 Z226 65)⟩,⟨Z1083,Z4200,(R Z7791 u94 94),Z1083⟩,⟨Z1541,Z4999,Z1541,Z1541⟩,⟨(R u45 Z2335 45),(R Z5709 u102 102),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z437 65),Z3455,(R Z7259 u94 94),(R u65 Z437 65)⟩,⟨Z1166,Z4564,Z1166,Z1166⟩,⟨Z1643,Z5241,Z1643,Z1643⟩,⟨(R u49 Z2576 49),(R Z6165 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z677 14),Z3633,(R Z7473 u128 128),(R u14 Z677 14)⟩,⟨Z1284,(R Z4804 u72 72),Z1284,Z1284⟩,⟨Z1913,Z5363,Z1913,Z1913⟩,⟨(R Z2810 u56 56),(R Z6842 u92 92),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u107 Z3033 107),Z6977,(R u65 Z67 65)⟩,⟨Z993,Z3884,(R (R Z7688 u92 92) u94 94),Z993⟩,⟨Z1428,Z4930,Z1428,Z1428⟩,⟨(R u107 Z2229 107),(R Z5534 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3211,(R Z7140 u94 94),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1104,Z4251,(R Z7842 u128 128),Z1104⟩,⟨Z1587,Z5023,Z1587,Z1587⟩,⟨(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z5759,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z506 u78 78),Z3500,Z7399,(R Z506 u78 78)⟩,⟨Z1187,Z4668,Z1187,Z1187⟩,⟨Z1745,(R Z5269 u102 102),Z1745,Z1745⟩,⟨Z2652,Z6718,Z2652,Z2652⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z3683,(R Z7512 u92 92),(R (R Z775 u80 80) u111 111)⟩,⟨Z1312,(R Z4824 u72 72),Z1312,Z1312⟩,⟨Z1996,Z5422,Z1996,Z1996⟩,⟨(R u120 Z2869 120),Z6865,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3072,(R Z7003 u94 94),(R u65 Z127 65)⟩,⟨Z1009,(R Z4016 u72 72),(R (R Z7736 u92 92) u94 94),Z1009⟩,⟨Z1489,Z4955,Z1489,Z1489⟩,⟨(R u107 Z2270 107),Z5576,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z343,Z3271,Z7191,Z343⟩,⟨Z1125,Z4370,Z1125,Z1125⟩,⟨Z1608,Z5195,Z1608,Z1608⟩,⟨(R u113 Z2513 113),Z5788,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3547,Z7423,(R u107 Z548 107)⟩,⟨Z1203,(R Z4748 u72 72),Z1203,Z1203⟩,⟨(R u107 Z1828 107),Z5292,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2682 49),Z6744,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3737,(R Z7569 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1329,(R Z4843 u72 72),Z1329,Z1329⟩,⟨(R Z2047 u111 111),(R Z5446 u102 102),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u49 Z2902 49),(R Z6892 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2973,Z6940,(R u65 Z21 65)⟩,⟨Z931,Z3820,(R Z7603 u94 94),Z931⟩,⟨Z1383,(R Z4869 u72 72),Z1383,Z1383⟩,⟨Z2176,Z5478,Z2176,Z2176⟩⟩,⟨⟨(R Z188 u72 72),(R u109 Z3137 109),Z7032,(R Z188 u72 72)⟩,⟨Z1062,Z4088,(R Z7778 u94 94),Z1062⟩,⟨Z1528,Z4980,Z1528,Z1528⟩,⟨(R u109 Z2315 109),Z5663,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z365,Z3390,(R Z7238 u92 92),Z365⟩,⟨Z1154,Z4520,Z1154,Z1154⟩,⟨Z1630,Z5224,Z1630,Z1630⟩,⟨(R u113 Z2549 113),(R Z6066 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z618,Z3596,(R Z7451 u92 92),Z618⟩,⟨(R u120 Z1245 120),(R Z4790 u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1876,Z5328,Z1876,Z1876⟩,⟨(R u120 Z2762 120),(R Z6808 u92 92),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2994,Z6963,(R u1 Z39 1)⟩,⟨Z980,Z3866,(R (R Z7651 u92 92) u128 128),Z980⟩,⟨Z1416,(R Z4893 u72 72),Z1416,Z1416⟩,⟨(R u43 Z2212 43),Z5507,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u65 Z233 65),Z3181,(R Z7109 u94 94),(R u65 Z233 65)⟩,⟨Z1091,Z4208,(R (R Z7796 u94 94) u128 128),Z1091⟩,⟨Z1575,Z5003,Z1575,Z1575⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5715,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨Z459,Z3462,(R Z7263 u94 94),Z459⟩,⟨Z1175,Z4584,Z1175,Z1175⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5247,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2603 113),(R Z6458 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z688 14),Z3653,Z7480,(R u14 Z688 14)⟩,⟨Z1293,(R Z4810 u72 72),Z1293,Z1293⟩,⟨Z1949,Z5376,Z1949,Z1949⟩,⟨(R u120 Z2816 120),(R Z6848 u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u107 Z3042 107),(R Z6983 u94 94),(R u65 Z71 65)⟩,⟨Z997,Z3888,(R Z7700 u94 94),Z997⟩,⟨Z1432,Z4936,Z1432,Z1432⟩,⟨(R u107 Z2238 107),Z5542,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3234,(R (R Z7144 u94 94) u128 128),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1108,Z4262,Z1108,Z1108⟩,⟨Z1591,(R Z5033 u102 102),Z1591,Z1591⟩,⟨(R u49 Z2495 49),(R Z5765 u102 102),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3506,Z7406,(R Z510 u78 78)⟩,⟨Z1191,(R Z4734 u72 72),Z1191,Z1191⟩,⟨(R Z1779 u102 102),Z5275,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u120 Z2660 120),(R Z6722 u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z3691,(R Z7527 u92 92),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1316,(R Z4828 u72 72),Z1316,Z1316⟩,⟨Z2017,Z5428,Z2017,Z2017⟩,⟨(R u120 Z2876 120),Z6872,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨Z141,Z3076,(R Z7007 u94 94),Z141⟩,⟨Z1021,(R Z4026 u72 72),(R (R (R Z7740 u92 92) u94 94) u128 128),Z1021⟩,⟨Z1506,Z4959,Z1506,Z1506⟩,⟨(R u112 (R u107 Z2274 107) 112),Z5598,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨(R Z348 u72 72),Z3318,Z7196,(R Z348 u72 72)⟩,⟨Z1133,Z4416,Z1133,Z1133⟩,⟨Z1612,Z5201,Z1612,Z1612⟩,⟨(R u113 Z2517 113),(R Z5817 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3555,Z7428,(R u107 Z558 107)⟩,⟨Z1209,(R Z4769 u72 72),Z1209,Z1209⟩,⟨Z1841,Z5301,Z1841,Z1841⟩,⟨(R u49 Z2700 49),Z6760,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3756,Z7574,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1342,(R Z4849 u72 72),Z1342,Z1342⟩,⟨Z2053,Z5452,Z2053,Z2053⟩,⟨(R u113 Z2924 113),(R Z6900 u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2979,Z6944,(R u65 Z25 65)⟩,⟨Z936,Z3830,Z7619,Z936⟩,⟨Z1400,(R Z4875 u72 72),Z1400,Z1400⟩,⟨Z2180,(R Z5482 u102 102),Z2180,Z2180⟩⟩,⟨⟨(R Z193 u72 72),(R u109 Z3145 109),Z7068,(R Z193 u72 72)⟩,⟨Z1067,Z4096,(R Z7782 u94 94),Z1067⟩,⟨Z1532,Z4984,Z1532,Z1532⟩,⟨(R u109 Z2323 109),Z5669,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z369,Z3427,(R Z7247 u128 128),Z369⟩,⟨Z1158,Z4544,Z1158,Z1158⟩,⟨Z1634,Z5232,Z1634,Z1634⟩,⟨(R u113 Z2553 113),Z6085,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3602,(R Z7455 u94 94),(R u109 Z657 109)⟩,⟨Z1258,(R Z4796 u72 72),Z1258,Z1258⟩,⟨Z1884,Z5339,Z1884,Z1884⟩,⟨(R u120 Z2773 120),(R Z6819 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2998,Z6967,(R u1 Z43 1)⟩,⟨Z984,Z3875,(R Z7656 u94 94),Z984⟩,⟨Z1420,Z4921,Z1420,Z1420⟩,⟨(R u43 Z2217 43),Z5511,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨(R u14 Z249 14),Z3189,Z7125,(R u14 Z249 14)⟩,⟨Z1096,Z4220,Z7803,Z1096⟩,⟨Z1579,Z5011,Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5732,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u14 Z478 14),Z3472,Z7273,(R u14 Z478 14)⟩,⟨Z1179,Z4616,Z1179,Z1179⟩,⟨(R (R (R (R Z1677 u80 80) u92 92) u94 94) u128 128),Z5256,(R (R (R (R Z1677 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2614 113),(R Z6586 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z750,Z3671,Z7484,Z750⟩,⟨Z1304,(R Z4814 u72 72),Z1304,Z1304⟩,⟨Z1956,Z5384,Z1956,Z1956⟩,⟨(R u120 Z2820 120),(R Z6852 u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3052,(R Z6995 u92 92),(R u1 Z91 1)⟩,⟨Z1001,(R Z3997 u72 72),(R (R Z7704 u94 94) u128 128),Z1001⟩,⟨Z1436,Z4940,Z1436,Z1436⟩,⟨Z2242,Z5548,Z2242,Z2242⟩⟩,⟨⟨Z310,Z3252,Z7152,Z310⟩,⟨Z1112,Z4332,Z1112,Z1112⟩,⟨Z1600,Z5044,Z1600,Z1600⟩,⟨(R u49 Z2505 49),Z5771,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3522,(R Z7413 u92 92),(R u43 Z522 43)⟩,⟨Z1195,(R Z4738 u72 72),Z1195,Z1195⟩,⟨Z1784,Z5279,Z1784,Z1784⟩,⟨(R u120 Z2667 120),Z6726,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z3712,(R Z7536 u94 94),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1320,(R Z4832 u72 72),Z1320,Z1320⟩,⟨Z2022,Z5433,Z2022,Z2022⟩,⟨(R u120 Z2885 120),Z6879,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨Z161,(R Z3099 u128 128),Z7016,Z161⟩,⟨Z1028,(R Z4040 u72 72),(R Z7750 u92 92),Z1028⟩,⟨(R Z1513 u94 94),Z4965,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2278 107),(R Z5609 u102 102),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z352,Z3322,(R Z7206 u94 94),Z352⟩,⟨(R Z1142 u94 94),Z4444,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1616,Z5209,Z1616,Z1616⟩,⟨(R u113 Z2521 113),(R Z5835 u102 102),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3569,Z7432,(R u16 Z570 16)⟩,⟨(R Z1223 u56 56),(R Z4773 u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1853,Z5312,Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R Z6783 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z905,Z3774,(R Z7579 u94 94),Z905⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4853 u72 72),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u112 Z2080 112),(R Z5456 u102 102),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z2942,Z6910,Z2942,Z2942⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2962,Z6933,(R u1 Z8 1)⟩,⟨Z921,Z3799,(R Z7593 u92 92),Z921⟩,⟨Z1361,(R (R Z4860 u72 72) u102 102),Z1361,Z1361⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5467,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z167,(R (R Z3104 u92 92) u128 128),Z7024,Z167⟩,⟨Z1038,Z4056,(R (R Z7765 u92 92) u128 128),Z1038⟩,⟨Z1518,(R Z4971 u102 102),Z1518,Z1518⟩,⟨(R u45 Z2307 45),Z5616,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u16 Z358 16),Z3352,Z7220,(R u16 Z358 16)⟩,⟨(R Z1147 u94 94),Z4476,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1621,(R Z5214 u102 102),Z1621,Z1621⟩,⟨(R u49 Z2526 49),Z5982,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z589,Z3581,(R Z7443 u128 128),Z589⟩,⟨(R u120 Z1231 120),(R Z4781 u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1862,Z5317,Z1862,Z1862⟩,⟨(R u113 Z2726 113),(R Z6792 u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2987,Z6953,(R u65 Z30 65)⟩,⟨Z960,Z3847,(R Z7633 u92 92),Z960⟩,⟨(R Z1408 u92 92),(R (R Z4882 u72 72) u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2202,Z5491,Z2202,Z2202⟩⟩,⟨⟨(R u1 Z206 1),Z3158,(R Z7086 u94 94),(R u1 Z206 1)⟩,⟨Z1076,Z4192,(R Z7788 u94 94),Z1076⟩,⟨Z1537,Z4992,Z1537,Z1537⟩,⟨(R (R u109 Z2328 109) u111 111),Z5705,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z376,Z3451,(R (R Z7256 u92 92) u128 128),Z376⟩,⟨Z1163,(R Z4558 u102 102),Z1163,Z1163⟩,⟨(R u16 Z1639 16),Z5238,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2558 113),(R Z6133 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z665 u78 78),Z3616,(R (R Z7460 u94 94) u128 128),(R Z665 u78 78)⟩,⟨Z1278,(R Z4801 u72 72),Z1278,Z1278⟩,⟨Z1889,Z5356,Z1889,Z1889⟩,⟨Z2807,(R Z6830 u94 94),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u43 Z3019 43),(R Z6973 u94 94),(R u65 Z64 65)⟩,⟨Z990,Z3881,Z7678,Z990⟩,⟨Z1425,Z4926,Z1425,Z1425⟩,⟨(R u43 Z2225 43),Z5531,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z3208 u94 94) u128 128),(R Z7134 u92 92),(R u14 Z267 14)⟩,⟨Z1101,Z4246,(R Z7832 u128 128),Z1101⟩,⟨Z1584,Z5018,Z1584,Z1584⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z5754,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z500,Z3495,(R Z7289 u128 128),Z500⟩,⟨Z1184,(R Z4648 u102 102),Z1184,Z1184⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5266,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2648,Z6714,Z2648,Z2648⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z3679,Z7496,(R (R Z772 u80 80) u111 111)⟩,⟨Z1309,(R Z4819 u72 72),Z1309,Z1309⟩,⟨Z1966,Z5419,Z1966,Z1966⟩,⟨Z2831,Z6857,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3067,(R (R Z7000 u92 92) u128 128),(R u65 Z118 65)⟩,⟨Z1006,(R Z4010 u72 72),(R (R Z7733 u92 92) u94 94),Z1006⟩,⟨Z1468,Z4952,Z1468,Z1468⟩,⟨(R u43 Z2251 43),Z5570,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z325,(R Z3263 u111 111),Z7165,Z325⟩,⟨Z1120,Z4358,Z1120,Z1120⟩,⟨Z1605,Z5056,Z1605,Z1605⟩,⟨(R u113 Z2510 113),Z5778,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3540,Z7419,(R u107 Z542 107)⟩,⟨Z1200,(R (R Z4743 u72 72) u102 102),Z1200,Z1200⟩,⟨(R u107 Z1818 107),(R Z5289 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2674,(R Z6738 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3722,(R Z7563 u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1325,(R Z4839 u72 72),Z1325,Z1325⟩,⟨(R Z2043 u111 111),Z5443,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R u120 Z2891 120) u128 128),Z6888,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2970,(R Z6937 u94 94),(R u1 Z18 1)⟩,⟨Z926,Z3813,(R Z7600 u94 94),Z926⟩,⟨Z1371,(R Z4866 u72 72),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5473 u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z182,(R u45 Z3121 45),Z7029,Z182⟩,⟨Z1042,Z4080,(R (R Z7775 u94 94) u128 128),Z1042⟩,⟨(R u14 Z1525 14),Z4977,(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u45 Z2311 45),Z5653,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u16 Z362 16),Z3378,Z7231,(R u16 Z362 16)⟩,⟨Z1151,Z4512,Z1151,Z1151⟩,⟨Z1625,Z5220,Z1625,Z1625⟩,⟨(R u49 Z2530 49),Z6054,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z615 u92 92),Z3591,(R Z7448 u92 92),(R Z615 u92 92)⟩,⟨Z1238,(R Z4785 u72 72),Z1238,Z1238⟩,⟨Z1870,Z5324,Z1870,Z1870⟩,⟨(R Z2756 u56 56),Z6801,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨Z35,Z2991,Z6960,Z35⟩,⟨Z969,Z3860,(R (R Z7643 u92 92) u94 94),Z969⟩,⟨Z1412,(R Z4888 u72 72),Z1412,Z1412⟩,⟨Z2206,Z5497,Z2206,Z2206⟩⟩,⟨⟨(R u65 Z227 65),Z3173,Z7102,(R u65 Z227 65)⟩,⟨Z1088,Z4202,(R Z7792 u94 94),Z1088⟩,⟨Z1572,Z5000,Z1572,Z1572⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5710,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3456,(R Z7260 u94 94),(R u65 Z440 65)⟩,⟨Z1167,Z4568,Z1167,Z1167⟩,⟨(R u16 Z1644 16),Z5244,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2579 49),(R Z6197 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z3635,Z7474,(R u16 (R u14 Z682 14) 16)⟩,⟨Z1286,(R (R Z4805 u72 72) u102 102),Z1286,Z1286⟩,⟨(R u109 Z1930 109),Z5373,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2811 u56 56),(R Z6843 u92 92),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u107 Z3035 107),Z6978,(R u65 Z68 65)⟩,⟨Z994,Z3885,(R Z7695 u92 92),Z994⟩,⟨Z1429,Z4931,Z1429,Z1429⟩,⟨(R u107 Z2230 107),Z5536,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3216,(R Z7141 u94 94),(R (R Z296 u72 72) u102 102)⟩,⟨Z1105,Z4252,Z7844,Z1105⟩,⟨Z1588,Z5026,Z1588,Z1588⟩,⟨(R u49 Z2490 49),Z5760,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3501,(R Z7401 u92 92),(R Z507 u78 78)⟩,⟨Z1188,Z4672,Z1188,Z1188⟩,⟨Z1754,Z5270,Z1754,Z1754⟩,⟨(R Z2653 u56 56),Z6719,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z776 u111 111),Z3684,(R Z7513 u94 94),(R Z776 u111 111)⟩,⟨Z1313,(R Z4825 u72 72),Z1313,Z1313⟩,⟨Z2006,(R Z5423 u102 102),Z2006,Z2006⟩,⟨(R u120 Z2870 120),Z6869,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3073,(R Z7004 u94 94),(R u65 Z128 65)⟩,⟨Z1016,(R (R Z4019 u72 72) u102 102),(R (R Z7737 u92 92) u94 94),Z1016⟩,⟨Z1490,Z4956,Z1490,Z1490⟩,⟨(R u107 Z2271 107),Z5587,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z344,Z3277,(R Z7192 u92 92),Z344⟩,⟨Z1127,Z4372,Z1127,Z1127⟩,⟨Z1609,Z5196,Z1609,Z1609⟩,⟨(R u113 Z2514 113),(R Z5790 u102 102),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3550,(R Z7424 u92 92),(R u107 Z551 107)⟩,⟨Z1204,(R Z4749 u72 72),Z1204,Z1204⟩,⟨Z1833,Z5295,Z1833,Z1833⟩,⟨(R u49 Z2688 49),Z6751,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3738,Z7571,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1330,(R Z4846 u72 72),Z1330,Z1330⟩,⟨(R Z2048 u111 111),Z5447,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u49 Z2908 49),Z6895,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2975,Z6941,(R u65 Z22 65)⟩,⟨Z932,Z3821,(R (R Z7604 u94 94) u128 128),Z932⟩,⟨Z1384,(R Z4870 u72 72),Z1384,Z1384⟩,⟨Z2177,Z5479,Z2177,Z2177⟩⟩,⟨⟨(R Z189 u72 72),(R u109 Z3139 109),(R Z7033 u128 128),(R Z189 u72 72)⟩,⟨Z1063,(R Z4090 u102 102),(R Z7779 u94 94),Z1063⟩,⟨(R u14 Z1529 14),Z4981,(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u109 Z2316 109),(R Z5664 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z366,Z3392,(R Z7239 u94 94),Z366⟩,⟨Z1155,(R Z4524 u102 102),Z1155,Z1155⟩,⟨(R u16 Z1631 16),Z5225,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2550 113),Z6074,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z3598,(R (R Z7452 u92 92) u128 128),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1248 u72 72),(R (R Z4791 u72 72) u102 102),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1879,Z5329,Z1879,Z1879⟩,⟨(R u120 Z2764 120),(R Z6809 u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2995,Z6964,(R u1 Z40 1)⟩,⟨Z981,Z3868,(R Z7653 u94 94),Z981⟩,⟨Z1417,(R Z4901 u72 72),Z1417,Z1417⟩,⟨(R u43 Z2213 43),Z5508,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u65 Z237 65),Z3182,Z7112,(R u65 Z237 65)⟩,⟨Z1093,Z4212,Z7797,Z1093⟩,⟨Z1576,Z5006,Z1576,Z1576⟩,⟨(R u112 (R u109 Z2356 109) 112),Z5716,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨(R u14 Z471 14),Z3463,(R (R Z7264 u94 94) u128 128),(R u14 Z471 14)⟩,⟨Z1176,Z4586,Z1176,Z1176⟩,⟨(R (R (R (R Z1674 u80 80) u92 92) u94 94) u128 128),Z5248,(R (R (R (R Z1674 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1674 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2604 113),(R Z6570 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 Z696 14),Z3654,Z7481,(R u14 Z696 14)⟩,⟨Z1299,(R Z4811 u72 72),Z1299,Z1299⟩,⟨Z1950,Z5379,Z1950,Z1950⟩,⟨(R u120 Z2817 120),(R Z6849 u94 94),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨Z87,(R u107 Z3044 107),(R (R Z6992 u92 92) u94 94),Z87⟩,⟨Z998,(R Z3974 u72 72),(R Z7701 u94 94),Z998⟩,⟨Z1433,Z4937,Z1433,Z1433⟩,⟨(R u107 Z2239 107),(R Z5543 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z300,Z3235,Z7146,Z300⟩,⟨Z1109,Z4274,Z1109,Z1109⟩,⟨Z1592,(R Z5035 u102 102),Z1592,Z1592⟩,⟨(R u49 Z2496 49),(R Z5766 u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3517,Z7407,(R Z511 u78 78)⟩,⟨Z1192,(R Z4735 u72 72),Z1192,Z1192⟩,⟨(R Z1780 u102 102),Z5276,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 Z2661 120),Z6723,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u16 Z782 16),Z3707,(R Z7532 u94 94),(R u16 Z782 16)⟩,⟨Z1317,(R Z4829 u72 72),Z1317,Z1317⟩,⟨Z2018,Z5429,Z2018,Z2018⟩,⟨(R u120 Z2878 120),(R Z6873 u128 128),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨Z158,Z3077,(R (R Z7008 u94 94) u128 128),Z158⟩,⟨Z1022,(R Z4028 u72 72),(R Z7744 u92 92),Z1022⟩,⟨Z1507,Z4960,Z1507,Z1507⟩,⟨(R u112 (R u107 Z2275 107) 112),Z5606,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨(R Z349 u72 72),Z3319,Z7197,(R Z349 u72 72)⟩,⟨Z1134,Z4422,Z1134,Z1134⟩,⟨Z1613,Z5205,Z1613,Z1613⟩,⟨(R u113 Z2518 113),(R Z5825 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z565,Z3557,Z7429,Z565⟩,⟨Z1213,(R Z4770 u72 72),Z1213,Z1213⟩,⟨Z1847,Z5302,Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6779,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z883,Z3763,Z7575,Z883⟩,⟨Z1343,(R Z4850 u72 72),Z1343,Z1343⟩,⟨Z2056,Z5453,Z2056,Z2056⟩,⟨(R u113 Z2928 113),Z6904,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2982,(R Z6945 u128 128),(R u65 Z26 65)⟩,⟨Z941,Z3833,Z7623,Z941⟩,⟨Z1401,(R (R Z4876 u72 72) u102 102),Z1401,Z1401⟩,⟨Z2195,(R Z5485 u102 102),Z2195,Z2195⟩⟩,⟨⟨Z194,(R u109 Z3147 109),Z7070,Z194⟩,⟨Z1068,Z4100,(R Z7783 u94 94),Z1068⟩,⟨(R u14 Z1533 14),Z4985,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 Z2324 109),Z5670,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u16 Z370 16),Z3432,(R (R Z7248 u92 92) u94 94),(R u16 Z370 16)⟩,⟨Z1159,Z4548,Z1159,Z1159⟩,⟨(R u16 Z1635 16),Z5233,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2554 113),Z6087,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3606,(R Z7456 u94 94),(R u109 Z659 109)⟩,⟨Z1266,(R Z4797 u72 72),Z1266,Z1266⟩,⟨Z1885,Z5340,Z1885,Z1885⟩,⟨(R u120 Z2775 120),(R Z6820 u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2999,Z6968,(R u1 Z44 1)⟩,⟨Z985,Z3876,(R Z7657 u94 94),Z985⟩,⟨Z1421,Z4922,Z1421,Z1421⟩,⟨(R u43 Z2218 43),Z5515,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨(R u14 Z258 14),Z3201,(R (R Z7128 u92 92) u94 94),(R u14 Z258 14)⟩,⟨Z1097,(R Z4224 u102 102),Z7812,Z1097⟩,⟨Z1580,Z5012,Z1580,Z1580⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5741,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z483,Z3488,Z7275,Z483⟩,⟨Z1180,(R Z4624 u102 102),Z1180,Z1180⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5257,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6587 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z761,Z3672,(R Z7485 u128 128),Z761⟩,⟨Z1305,(R Z4815 u72 72),Z1305,Z1305⟩,⟨Z1959,Z5387,Z1959,Z1959⟩,⟨(R u120 Z2821 120),(R Z6853 u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3057,(R Z6996 u92 92),(R u1 Z100 1)⟩,⟨Z1002,(R Z3998 u72 72),Z7708,Z1002⟩,⟨Z1437,Z4942,Z1437,Z1437⟩,⟨(R u43 Z2244 43),Z5549,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z320,(R (R Z3258 u111 111) u128 128),Z7153,Z320⟩,⟨Z1113,(R Z4337 u102 102),Z1113,Z1113⟩,⟨Z1601,Z5045,Z1601,Z1601⟩,⟨(R u113 Z2506 113),Z5772,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3524,(R Z7414 u94 94),(R u43 Z525 43)⟩,⟨Z1196,(R Z4739 u72 72),Z1196,Z1196⟩,⟨(R u43 Z1789 43),Z5282,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2669,Z6727,Z2669,Z2669⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z3713,(R Z7537 u94 94),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1321,(R Z4835 u72 72),Z1321,Z1321⟩,⟨Z2029,(R Z5435 u102 102),Z2029,Z2029⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6880 u128 128),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z3100 u92 92) u128 128),Z7019,Z162⟩,⟨Z1031,(R Z4042 u72 72),(R Z7755 u92 92),Z1031⟩,⟨(R Z1514 u94 94),Z4966,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2297 45),Z5610,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z354,Z3324,Z7208,Z354⟩,⟨(R Z1143 u94 94),Z4462,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1617,Z5210,Z1617,Z1617⟩,⟨Z2522,Z5850,Z2522,Z2522⟩⟩,⟨⟨(R u16 Z576 16),Z3570,(R Z7433 u128 128),(R u16 Z576 16)⟩,⟨(R Z1224 u56 56),(R Z4774 u72 72),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1856,Z5313,Z1856,Z1856⟩,⟨(R u113 Z2718 113),(R Z6784 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z906,Z3793,Z7584,Z906⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z4856 u72 72),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u120 Z2081 120),Z5461,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2946,Z6911,Z2946,Z2946⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39483 ok39483)
