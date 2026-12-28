import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s29706 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 206149) (lf 3589) (lf 3589)) (node (lf 16105367754378) (lf 34141699136) (lf 16105367754378) (lf 16105367754378)) (node (lf 31325523653) (lf 7330466860392490) (lf 31325523653) (lf 31325523653)) (lf 29153899)) (node (node (lf 13766483841670) (lf 211867) (lf 13766483841670) (lf 13766483841670)) (node (lf 15179471401) (lf 16246162642992) (lf 15179471401) (lf 15179471401)) (node (lf 15187877453) (lf 8601228507404338) (lf 15187877453) (lf 15187877453)) (lf 15195757105)) (node (node (lf 48053911) (lf 27430787136) (lf 48053911) (lf 48053911)) (node (lf 48590503) (lf 16373517940744) (lf 48590503) (lf 48590503)) (lf 23374409) (lf 65143)) (node (node (lf 15828877659782) (lf 25813876776) (lf 15828877659782) (lf 15828877659782)) (node (lf 66942623) (lf 7330053738222628) (lf 66942623) (lf 66942623)) (lf 118501) (lf 199555))) (node (node (node (lf 18098693) (lf 221525) (lf 18098693) (lf 18098693)) (node (lf 45438629) (lf 14522662278152) (lf 45438629) (lf 45438629)) (node (lf 7614145052117128) (lf 16240641865770) (lf 7614145052117128) (lf 7614145052117128)) (lf 12814822679300172)) (node (node (lf 105093) (lf 77848) (lf 105093) (lf 105093)) (node (lf 32392960681) (lf 31193878588) (lf 32392960681) (lf 32392960681)) (node (lf 32401365705) (lf 9023441780922424) (lf 32401365705) (lf 32401365705)) (lf 6633810031209914416)) (node (node (lf 12664958429320) (lf 30118821966) (lf 12664958429320) (lf 12664958429320)) (node (lf 14970409) (lf 8315213211259918) (lf 14970409) (lf 14970409)) (lf 63051) (lf 33870393)) (node (node (lf 14105727525) (lf 24472742956) (lf 14105727525) (lf 14105727525)) (node (lf 17068593) (lf 8386134664569892) (lf 17068593) (lf 17068593)) (lf 30722597) (lf 212243))) (node (node (node (lf 18616839) (lf 209251) (lf 18616839) (lf 18616839)) (node (lf 14910510631) (lf 15348108648484) (lf 14910510631) (lf 14910510631)) (node (lf 11688645606021706) (lf 12668021796912) (lf 11688645606021706) (lf 11688645606021706)) (lf 122479)) (node (node (lf 11978432910470) (lf 27424495656) (lf 11978432910470) (lf 11978432910470)) (node (lf 16020019) (lf 17623919951980) (lf 16020019) (lf 16020019)) (node (lf 6128983214411523092) (lf 17623358165052) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34557254321)) (node (node (lf 57750676) (lf 22588444696) (lf 57750676) (lf 57750676)) (node (lf 25818386584) (lf 8601223675566094) (lf 25818386584) (lf 25818386584)) (lf 8811378329097370) (lf 130687)) (node (node (lf 31321313959) (lf 34136980526) (lf 31321313959) (lf 31321313959)) (node (lf 30789702341) (lf 8317827504185380) (lf 30789702341) (lf 30789702341)) (lf 27577927) (lf 197931))) (node (node (node (lf 9808654857) (lf 211313) (lf 9808654857) (lf 9808654857)) (node (lf 32123999911) (lf 15972892725286) (lf 32123999911) (lf 32123999911)) (node (lf 6020121941324106766) (lf 8390122004863024) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32409243311)) (node (node (lf 55913107) (lf 27694505006) (lf 55913107) (lf 55913107)) (node (lf 16009749) (lf 6485625043702792) (lf 16009749) (lf 16009749)) (node (lf 114393) (lf 9023998516062316) (lf 114393) (lf 114393)) (lf 64349875)) (node (node (lf 30645766788) (lf 8455815409192990) (lf 30645766788) (lf 30645766788)) (node (lf 21723960603692) (lf 13488899520532) (lf 21723960603692) (lf 21723960603692)) (lf 114383) (lf 17347437153)) (node (node (lf 8175442375036040) (lf 34139077686) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 54365831) (lf 9019316196368422) (lf 54365831) (lf 54365831)) (lf 27562537) (lf 219447)))) (node (node (node (node (lf 69253) (lf 213321) (lf 69253) (lf 69253)) (node (lf 14642600491) (lf 32264740936) (lf 14642600491) (lf 14642600491)) (node (lf 31325523593) (lf 8597104265027626) (lf 31325523593) (lf 31325523593)) (lf 62773995)) (node (node (lf 73355) (lf 219519) (lf 73355) (lf 73355)) (node (lf 5480322201191733288) (lf 17622162800688) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 13040392777) (lf 15967641958456) (lf 13040392777) (lf 13040392777)) (lf 17343766097)) (node (node (lf 6564361) (lf 98368) (lf 6564361) (lf 6564361)) (node (lf 48064167) (lf 8600947992350728) (lf 48064167) (lf 48064167)) (lf 49753) (lf 33353271)) (node (node (lf 6587436581) (lf 8458290652551208) (lf 6587436581) (lf 6587436581)) (node (lf 66936479) (lf 8596691142857764) (lf 66936479) (lf 66936479)) (lf 124647) (lf 220075))) (node (node (node (lf 43324037) (lf 217431) (lf 43324037) (lf 43324037)) (node (lf 31856089765) (lf 14519711049742) (lf 31856089765) (lf 31856089765)) (node (lf 8177645701662856) (lf 8317003675764778) (lf 8177645701662856) (lf 8177645701662856)) (lf 12814822677714988)) (node (node (lf 6316367371) (lf 25811255326) (lf 6316367371) (lf 6316367371)) (node (lf 16516476655784) (lf 31703744060) (lf 16516476655784) (lf 16516476655784)) (node (lf 16520780028104) (lf 16244131530812) (lf 16520780028104) (lf 16520780028104)) (lf 32409246417)) (node (node (lf 14868143221896) (lf 108628) (lf 14868143221896) (lf 14868143221896)) (node (lf 29209) (lf 12251141530638) (lf 29209) (lf 29209)) (lf 113355) (lf 13237448400220216)) (node (node (lf 7663276553) (lf 28499290156) (lf 7663276553) (lf 7663276553)) (node (lf 11267803901358128) (lf 8175440747327524) (lf 11267803901358128) (lf 11267803901358128)) (lf 61196997) (lf 210207))) (node (node (node (lf 18632199) (lf 207209) (lf 18632199) (lf 18632199)) (node (lf 23802500775) (lf 29973575716) (lf 23802500775) (lf 23802500775)) (node (lf 62233291) (lf 9019867294363696) (lf 62233291) (lf 62233291)) (lf 14926257711)) (node (node (lf 14179607584390) (lf 86056) (lf 14179607584390) (lf 14179607584390)) (node (lf 16016933) (lf 5992631513925640) (lf 16016933) (lf 16016933)) (node (lf 32939281045) (lf 16799526607932) (lf 32939281045) (lf 32939281045)) (lf 32407659185)) (node (node (lf 41758351) (lf 25004373016) (lf 41758351) (lf 41758351)) (node (lf 11056284544029722) (lf 8596276678510612) (lf 11056284544029722) (lf 11056284544029722)) (lf 24422989) (lf 13449173917031518)) (node (node (lf 31319216805) (lf 8949636793922614) (lf 31319216805) (lf 31319216805)) (node (lf 28642216581) (lf 8600951750447140) (lf 28642216581) (lf 28642216581)) (lf 27037223) (lf 208171))) (node (node (node (lf 9293627408781830) (lf 203659) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 45960847) (lf 14524550246442) (lf 45960847) (lf 45960847)) (node (lf 28105873039) (lf 12668290232370) (lf 28105873039) (lf 28105873039)) (lf 34288291535)) (node (node (lf 14588969297028) (lf 26891292726) (lf 14588969297028) (lf 14588969297028)) (node (lf 10844766130430996) (lf 8174887233413128) (lf 10844766130430996) (lf 10844766130430996)) (lf 108231) (lf 8813030826419378)) (node (node (lf 10347922430381574) (lf 26885001246) (lf 10347922430381574) (lf 10347922430381574)) (node (lf 66945723) (lf 16787446986772) (lf 66945723) (lf 66945723)) (lf 33866321) (lf 33874497)) (node (node (lf 10488934797694474) (lf 30113579066) (lf 10488934797694474) (lf 10488934797694474)) (node (lf 14114132551) (lf 13491315439654) (lf 14114132551) (lf 14114132551)) (lf 31333388969) (lf 198973)))) (node (node (node (node (lf 75399) (lf 210255) (lf 75399) (lf 75399)) (node (lf 8200149541) (lf 28508203086) (lf 8200149541) (lf 8200149541)) (node (lf 31329718981) (lf 12667216490538) (lf 31329718981) (lf 31329718981)) (lf 65920747)) (node (node (lf 40705675) (lf 23393754136) (lf 40705675) (lf 40705675)) (node (lf 10703754299201576) (lf 28368205880) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 11829656495364168) (lf 17616915691576) (lf 11829656495364168) (lf 11829656495364168)) (lf 15195230801)) (node (node (lf 5047131659050690568) (lf 32264740936) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8668024526163094) (lf 5992632319232014) (lf 8668024526163094) (lf 8668024526163094)) (lf 56994505) (lf 66973367)) (node (node (lf 7663276583) (lf 30108860456) (lf 7663276583) (lf 7663276583)) (node (lf 17480565742750) (lf 7330466055086116) (lf 17480565742750) (lf 17480565742750)) (lf 28627557) (lf 201993))) (node (node (node (lf 100997) (lf 211297) (lf 100997) (lf 100997)) (node (lf 89647) (lf 28357195790) (lf 89647) (lf 89647)) (node (lf 61709003) (lf 8600952555753514) (lf 61709003) (lf 61709003)) (lf 32408717997)) (node (node (lf 9505146761122822) (lf 30106239006) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 15494707) (lf 32807643196) (lf 15494707) (lf 15494707)) (node (lf 43603) (lf 15970863194172) (lf 43603) (lf 43603)) (lf 32409244337)) (node (node (lf 79507) (lf 122992) (lf 79507) (lf 79507)) (node (lf 25952612009) (lf 13488094214158) (lf 25952612009) (lf 25952612009)) (lf 128735) (lf 33355379)) (node (node (lf 23800925861) (lf 25815449646) (lf 23800925861) (lf 23800925861)) (node (lf 34544644785) (lf 9019865683750948) (lf 34544644785) (lf 34544644785)) (lf 62245541) (lf 202021))) (node (node (node (lf 52236935) (lf 203117) (lf 52236935) (lf 52236935)) (node (lf 46489255) (lf 16795915315236) (lf 46489255) (lf 46489255)) (node (lf 62235341) (lf 16241447172144) (lf 62235341) (lf 62235341)) (lf 6597218146260130862)) (node (node (lf 39660179) (lf 26888671276) (lf 39660179) (lf 39660179)) (node (lf 30696997) (lf 8314800089090056) (lf 30696997) (lf 30696997)) (node (lf 8600133718083732) (lf 9023445002147920) (lf 8600133718083732) (lf 8600133718083732)) (lf 8495820645179568)) (node (node (lf 25461279) (lf 27420301336) (lf 25461279) (lf 25461279)) (node (lf 65894059) (lf 12114507882516) (lf 65894059) (lf 65894059)) (lf 58043085) (lf 66975479)) (node (node (lf 24876765833) (lf 7895342573983798) (lf 24876765833) (lf 24876765833)) (node (lf 15696548432516) (lf 9023439096567844) (lf 15696548432516) (lf 15696548432516)) (lf 61197991) (lf 201009))) (node (node (node (lf 27022135943) (lf 215971) (lf 27022135943) (lf 27022135943)) (node (lf 8385998717799566) (lf 15971283161130) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8389164252632262) (lf 9019867562799154) (lf 8389164252632262) (lf 8389164252632262)) (lf 8460704723606702)) (node (node (lf 14433815) (lf 93238) (lf 14433815) (lf 14433815)) (node (lf 7664848407) (lf 12662653087752) (lf 7664848407) (lf 7664848407)) (lf 126687) (lf 30722645)) (node (node (lf 10351222040579590) (lf 32253730846) (lf 10351222040579590) (lf 10351222040579590)) (node (lf 50683551) (lf 6203878945082404) (lf 50683551) (lf 50683551)) (lf 15491736383696) (lf 34560926401)) (node (node (lf 25144679083) (lf 27430787136) (lf 25144679083) (lf 25144679083)) (node (lf 14116229701) (lf 16377544472614) (lf 14116229701) (lf 14116229701)) (lf 32407655081) (lf 211265)))) (node (node (node (node (lf 5509637) (lf 203089) (lf 5509637) (lf 5509637)) (node (lf 10562741395806762) (lf 32271032416) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 29180138121) (lf 9019866489057322) (lf 29180138121) (lf 29180138121)) (lf 61707947)) (node (node (lf 53302923) (lf 27420301336) (lf 53302923) (lf 53302923)) (node (lf 25950510761) (lf 16795920558136) (lf 25950510761) (lf 25950510761)) (node (lf 30253883081) (lf 8600954434801720) (lf 30253883081) (lf 30253883081)) (lf 15195218481)) (node (node (lf 24870464137) (lf 30118297676) (lf 24870464137) (lf 24870464137)) (node (lf 29239) (lf 11426507803662) (lf 29239) (lf 29239)) (lf 56988313) (lf 31248953)) (node (node (lf 14107824679) (lf 34135407656) (lf 14107824679) (lf 14107824679)) (node (lf 8740172337) (lf 8597103459721252) (lf 8740172337) (lf 8740172337)) (lf 30726757) (lf 200975))) (node (node (node (lf 69127) (lf 220075) (lf 69127) (lf 69127)) (node (lf 6589009423) (lf 15346766466084) (lf 6589009423) (lf 6589009423)) (node (lf 16108059989642) (lf 9023439901874218) (lf 16108059989642) (lf 16108059989642)) (lf 8460567284127916)) (node (node (lf 27829018251) (lf 23129511976) (lf 27829018251) (lf 27829018251)) (node (lf 32529542323) (lf 34418262076) (lf 32529542323) (lf 32529542323)) (node (lf 109141) (lf 17620136927292) (lf 109141) (lf 109141)) (lf 34557254377)) (node (node (lf 41760395) (lf 8947708622027800) (lf 41760395) (lf 41760395)) (node (lf 25818393768) (lf 16374323247118) (lf 25818393768) (lf 25818393768)) (lf 108187) (lf 66975419)) (node (node (lf 24876765863) (lf 28499814446) (lf 24876765863) (lf 24876765863)) (node (lf 11406618723912196) (lf 16239836559396) (lf 11406618723912196) (lf 11406618723912196)) (lf 8601235784829092) (lf 200999))) (node (node (node (lf 43855495) (lf 201071) (lf 43855495) (lf 43855495)) (node (lf 62743215) (lf 14522670142502) (lf 62743215) (lf 62743215)) (node (lf 8318658068976836) (lf 8598479459878960) (lf 8318658068976836) (lf 8318658068976836)) (lf 34288819947)) (node (node (lf 22293011) (lf 88108) (lf 22293011) (lf 22293011)) (node (lf 30702137) (lf 6485350165793800) (lf 30702137) (lf 30702137)) (node (lf 60999) (lf 8601373194116200) (lf 60999) (lf 60999)) (lf 124531)) (node (node (lf 30781297317) (lf 30104666136) (lf 30781297317) (lf 30781297317)) (node (lf 17070651) (lf 8597238751192084) (lf 17070651) (lf 17070651)) (lf 48719) (lf 131713)) (node (node (lf 6486041818646664) (lf 30112530486) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 54366919) (lf 8596691411293222) (lf 54366919) (lf 54366919)) (lf 8671741968485542) (lf 212277))) (node (node (node (lf 27022144137) (lf 199555) (lf 27022144137) (lf 27022144137)) (node (lf 8737021481) (lf 17622161227818) (lf 8737021481) (lf 8737021481)) (node (lf 8389164117101710) (lf 17616110385202) (lf 8389164117101710) (lf 8389164117101710)) (lf 123505)) (node (node (lf 48050839) (lf 32261070906) (lf 48050839) (lf 48050839)) (node (lf 10915271776429078) (lf 13487288907784) (lf 10915271776429078) (lf 10915271776429078)) (lf 126615) (lf 64349396)) (node (node (lf 31048683143) (lf 23397948456) (lf 31048683143) (lf 31048683143)) (node (lf 49114783) (lf 9018628733160484) (lf 49114783) (lf 49114783)) (lf 52837) (lf 34560655552)) (node (node (lf 12805221734026) (lf 30115151936) (lf 12805221734026) (lf 12805221734026)) (node (lf 5911824443228325896) (lf 8390120662685734) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 16042568028328) (lf 222127))))) (node (node (node (node (node (lf 5637) (lf 209221) (lf 5637) (lf 5637)) (node (lf 88621) (lf 8458294947518536) (lf 88621) (lf 88621)) (node (lf 27030030985) (lf 8174891796815914) (lf 27030030985) (lf 27030030985)) (lf 28628523)) (node (node (lf 13766483841668) (lf 213375) (lf 13766483841668) (lf 13766483841668)) (node (lf 15183667757) (lf 16247773255728) (lf 15183667757) (lf 15183667757)) (node (lf 13040393801) (lf 9023990731434034) (lf 13040393801) (lf 13040393801)) (lf 17343766121)) (node (node (lf 48049799) (lf 27699223616) (lf 48049799) (lf 48049799)) (node (lf 64844471) (lf 16785836374024) (lf 64844471) (lf 64844471)) (lf 45653) (lf 60983)) (node (node (lf 15829951401606) (lf 7191378370007080) (lf 15829951401606) (lf 15829951401606)) (node (lf 48062111) (lf 8174478674646052) (lf 48062111) (lf 48062111)) (lf 120549) (lf 201987))) (node (node (node (lf 18106885) (lf 210263) (lf 18106885) (lf 18106885)) (node (lf 31855040165) (lf 28355622920) (lf 31855040165) (lf 31855040165)) (node (lf 8177095005538440) (lf 16378081343530) (lf 8177095005538440) (lf 8177095005538440)) (lf 12814822679300140)) (node (node (lf 105133) (lf 22590017566) (lf 105133) (lf 105133)) (node (lf 32397157037) (lf 31197024316) (lf 32397157037) (lf 32397157037)) (node (lf 32405562061) (lf 9023991536740408) (lf 32405562061) (lf 32405562061)) (lf 6633810031208865840)) (node (node (lf 14863981684872) (lf 32266313806) (lf 14863981684872) (lf 14863981684872)) (node (lf 14970393) (lf 8596688190067726) (lf 14970393) (lf 14970393)) (lf 63003) (lf 13238135866576984)) (node (node (lf 7661177353) (lf 25009615916) (lf 7661177353) (lf 7661177353)) (node (lf 17331155505) (lf 8597240898675748) (lf 17331155505) (lf 17331155505)) (lf 26511909) (lf 211225))) (node (node (node (lf 10231303) (lf 199017) (lf 10231303) (lf 10231303)) (node (lf 14910510607) (lf 15348377084964) (lf 14910510607) (lf 14910510607)) (node (lf 28105348805) (lf 8175442357940272) (lf 28105348805) (lf 28105348805)) (lf 17075330639)) (node (node (lf 14177456166022) (lf 27692932136) (lf 14177456166022) (lf 14177456166022)) (node (lf 14968357) (lf 6483700898339848) (lf 14968357) (lf 14968357)) (node (lf 6128982939130169364) (lf 16386939738172) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 32408707761)) (node (node (lf 81439) (lf 23393754136) (lf 81439) (lf 81439)) (node (lf 95803) (lf 6274108103346196) (lf 95803) (lf 95803)) (lf 113245) (lf 13449243308649566)) (node (node (lf 31317118601) (lf 7471893155181622) (lf 31317118601) (lf 31317118601)) (node (lf 30791799493) (lf 9021514951204900) (lf 30791799493) (lf 30791799493)) (lf 27577895) (lf 199979))) (node (node (node (lf 9291426234108932) (lf 216433) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 45962895) (lf 14523476500522) (lf 45962895) (lf 45962895)) (node (lf 6020685853485732878) (lf 8601228238968880) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 34288819919)) (node (node (lf 40184453) (lf 30110433326) (lf 40184453) (lf 40184453)) (node (lf 30702117) (lf 11700580406280) (lf 30702117) (lf 30702117)) (node (lf 111303) (lf 9023998784497774) (lf 111303) (lf 111303)) (lf 65924851)) (node (node (lf 30646815364) (lf 24469072926) (lf 30646815364) (lf 30646815364)) (node (lf 50689719) (lf 14313536387092) (lf 50689719) (lf 50689719)) (lf 130783) (lf 17347437121)) (node (node (lf 8175442375035016) (lf 26892341306) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 102985) (lf 12666679619622) (lf 102985) (lf 102985)) (lf 6489131342348980264) (lf 220471)))) (node (node (node (node (lf 71301) (lf 216393) (lf 71301) (lf 71301)) (node (lf 8199099941) (lf 34143796296) (lf 8199099941) (lf 8199099941)) (node (lf 29180138181) (lf 9019316733239338) (lf 29180138181) (lf 29180138181)) (lf 65919723)) (node (node (lf 79499) (lf 221567) (lf 79499) (lf 79499)) (node (lf 10703752285149224) (lf 29977245746) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 15187876425) (lf 16242520913976) (lf 15187876425) (lf 15187876425)) (lf 17343766065)) (node (node (lf 14955029) (lf 27432884296) (lf 14955029) (lf 14955029)) (node (lf 64843443) (lf 9023160460562440) (lf 64843443) (lf 64843443)) (lf 45641) (lf 66973427)) (node (node (lf 7661178405) (lf 27424495656) (lf 7661178405) (lf 7661178405)) (node (lf 13219151830174) (lf 9018903611069476) (lf 13219151830174) (lf 13219151830174)) (lf 124651) (lf 222127))) (node (node (node (lf 51712645) (lf 218455) (lf 51712645) (lf 51712645)) (node (lf 62218925) (lf 14521858541582) (lf 62218925) (lf 62218925)) (node (lf 20748875) (lf 8317828309491754) (lf 20748875) (lf 20748875)) (lf 32408721101)) (node (node (lf 10611334667) (lf 26885001246) (lf 10611334667) (lf 10611334667)) (node (lf 16518490709164) (lf 31733897276) (lf 16518490709164) (lf 16518490709164)) (node (lf 16522794081484) (lf 16381571008572) (lf 16522794081484) (lf 16522794081484)) (lf 32409246385)) (node (node (lf 14868143220872) (lf 32271032416) (lf 14868143220872) (lf 14868143220872)) (node (lf 17068585) (lf 8597237945885710) (lf 17068585) (lf 17068585)) (lf 128733) (lf 13238135863423032)) (node (node (lf 14107828777) (lf 32257400876) (lf 14107828777) (lf 14107828777)) (node (lf 50688689) (lf 8316178236731428) (lf 50688689) (lf 50688689)) (lf 61196965) (lf 218399))) (node (node (node (lf 37556871) (lf 209257) (lf 37556871) (lf 37556871)) (node (lf 46489259) (lf 15972892200996) (lf 46489259) (lf 46489259)) (node (lf 29717011141) (lf 13492657616944) (lf 29717011141) (lf 29717011141)) (lf 17074789935)) (node (node (lf 7259959083209862) (lf 34135407656) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16016917) (lf 6203737748031496) (lf 16016917) (lf 16016917)) (node (lf 8600134121530564) (lf 17624163474492) (lf 8600134121530564) (lf 8600134121530564)) (lf 34557239985)) (node (node (lf 15277104901262) (lf 7050088977301528) (lf 15277104901262) (lf 15277104901262)) (node (lf 49112747) (lf 9018489146722324) (lf 49112747) (lf 49112747)) (lf 59095765) (lf 67501819)) (node (node (lf 24874666633) (lf 25817546806) (lf 24874666633) (lf 24874666633)) (node (lf 14595962014340) (lf 9023164218658852) (lf 14595962014340) (lf 14595962014340)) (lf 62771943) (lf 212269))) (node (node (node (lf 9293627408781828) (lf 211321) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 62742183) (lf 28364535850) (lf 62742183) (lf 62742183)) (node (lf 32132931215) (lf 8175442626375730) (lf 32132931215) (lf 32132931215)) (lf 34288279215)) (node (node (lf 77335) (lf 28501911606) (lf 77335) (lf 77335)) (node (lf 10844765591980052) (lf 8315624722817032) (lf 10844765591980052) (lf 10844765591980052)) (lf 126675) (lf 125557)) (node (node (lf 10351222040580135) (lf 27421874206) (lf 10351222040580135) (lf 10351222040580135)) (node (lf 50687663) (lf 17612083853332) (lf 50687663) (lf 50687663)) (lf 6345578553394901072) (lf 33866305)) (node (node (lf 10492234943715371) (lf 32261070906) (lf 10492234943715371) (lf 10492234943715371)) (node (lf 14112034313) (lf 14315952306214) (lf 14112034313) (lf 14112034313)) (lf 32407669449) (lf 203069)))) (node (node (node (node (lf 75403) (lf 213327) (lf 75403) (lf 75403)) (node (lf 14642600485) (lf 30120394836) (lf 14642600485) (lf 14642600485)) (node (lf 29178038921) (lf 8175441552633898) (lf 29178038921) (lf 29178038921)) (lf 62772939)) (node (node (lf 44899979) (lf 25004373016) (lf 44899979) (lf 44899979)) (node (lf 23802501801) (lf 15971286831160) (lf 23802501801) (lf 23802501801)) (node (lf 28105874121) (lf 9020693001832504) (lf 28105874121) (lf 28105874121)) (lf 15195230769)) (node (node (lf 20574972553) (lf 102472) (lf 20574972553) (lf 20574972553)) (node (lf 94777) (lf 11289068849166) (lf 94777) (lf 94777)) (lf 56994457) (lf 64868023)) (node (node (lf 6587436553) (lf 8952246255009832) (lf 6587436553) (lf 6587436553)) (node (lf 17480564694174) (lf 8174890991509540) (lf 17480564694174) (lf 17480564694174)) (lf 30724709) (lf 206089))) (node (node (node (lf 43330181) (lf 213345) (lf 43330181) (lf 43330181)) (node (lf 6589011495) (lf 16247764342798) (lf 6589011495) (lf 6589011495)) (node (lf 53843595) (lf 9023165023965226) (lf 53843595) (lf 53843595)) (lf 32408705709)) (node (node (lf 9505146765057546) (lf 32253730846) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 15450533427) (lf 34393335356) (lf 15450533427) (lf 15450533427)) (node (lf 109267) (lf 16245742149692) (lf 109267) (lf 109267)) (lf 34557255377)) (node (node (lf 79499) (lf 34154282096) (lf 79499) (lf 79499)) (node (lf 25952611993) (lf 14312731080718) (lf 25952611993) (lf 25952611993)) (lf 114331) (lf 33355323)) (node (node (lf 24874667685) (lf 26889195566) (lf 24874667685) (lf 24874667685)) (node (lf 34410426544) (lf 13491047004196) (lf 34410426544) (lf 34410426544)) (lf 64342725) (lf 207141))) (node (node (node (lf 39657095) (lf 207213) (lf 39657095) (lf 39657095)) (node (lf 23802498703) (lf 16797525927972) (lf 23802498703) (lf 23802498703)) (node (lf 58038981) (lf 16378886649904) (lf 58038981) (lf 58038981)) (lf 6597710796860988462)) (node (node (lf 47000211) (lf 27425544236) (lf 47000211) (lf 47000211)) (node (lf 30696981) (lf 8385168833792008) (lf 30696981) (lf 30696981)) (node (lf 48729) (lf 9023994757965904) (lf 48729) (lf 48729)) (lf 9023792654426288)) (node (node (lf 25461273) (lf 27688737816) (lf 25461273) (lf 25461273)) (node (lf 25145726619) (lf 8597101312237588) (lf 25145726619) (lf 25145726619)) (lf 113365) (lf 66975471)) (node (node (lf 31321318057) (lf 27428165686) (lf 31321318057) (lf 31321318057)) (node (lf 101959) (lf 9023988852385828) (lf 101959) (lf 101959)) (lf 62770855) (lf 203057))) (node (node (node (lf 22722974341) (lf 217465) (lf 22722974341) (lf 22722974341)) (node (lf 90673) (lf 16246161070122) (lf 90673) (lf 90673)) (node (lf 7825252091006094) (lf 16241715607602) (lf 7825252091006094) (lf 7825252091006094)) (lf 8953355324464302)) (node (node (lf 40185491) (lf 34139077686) (lf 40185491) (lf 40185491)) (node (lf 7395364375) (lf 8175436989231112) (lf 7395364375) (lf 7395364375)) (lf 114327) (lf 59989)) (node (node (lf 24607806119) (lf 34132786206) (lf 24607806119) (lf 24607806119)) (node (lf 66945711) (lf 11429460593700) (lf 66945711) (lf 66945711)) (lf 17622443342040) (lf 34560918209)) (node (node (lf 25144153739) (lf 27699223616) (lf 25144153739) (lf 25144153739)) (node (lf 14112033289) (lf 16789862905894) (lf 14112033289) (lf 14112033289)) (lf 16524007557320) (lf 215361)))) (node (node (node (node (lf 9703941) (lf 211285) (lf 9703941) (lf 9703941)) (node (lf 23801976485) (lf 8953353282838624) (lf 23801976485) (lf 23801976485)) (node (lf 31327621769) (lf 13491852310570) (lf 31327621769) (lf 31327621769)) (lf 8812479994762410)) (node (node (lf 88715) (lf 27688737816) (lf 88715) (lf 88715)) (node (lf 32392961705) (lf 28371355708) (lf 32392961705) (lf 32392961705)) (node (lf 32401366729) (lf 9023166903013432) (lf 32401366729) (lf 32401366729)) (lf 17343762993)) (node (node (lf 29165431433) (lf 32265789516) (lf 29165431433) (lf 29165431433)) (node (lf 8739122713) (lf 8314938333350926) (lf 8739122713) (lf 8739122713)) (lf 48733) (lf 33876585)) (node (node (lf 14103629321) (lf 7048854711065644) (lf 14103629321) (lf 14103629321)) (node (lf 17070649) (lf 9019315927932964) (lf 17070649) (lf 17070649)) (lf 28625477) (lf 203023))) (node (node (node (lf 3936775) (lf 197987) (lf 3936775) (lf 3936775)) (node (lf 14911036967) (lf 14522669618212) (lf 14911036967) (lf 14911036967)) (node (lf 105037) (lf 9023989657692202) (lf 105037) (lf 105037)) (lf 16524545464492)) (node (node (lf 23529856647) (lf 23397948456) (lf 23529856647) (lf 23529856647)) (node (lf 32528492178) (lf 16798746208360) (lf 32528492178) (lf 32528492178)) (node (lf 15725791765) (lf 16248963387452) (lf 15725791765) (lf 15725791765)) (lf 32408720081)) (node (node (lf 49102491) (lf 6415121007530008) (lf 49102491) (lf 49102491)) (node (lf 25818393752) (lf 16786641680398) (lf 25818393752) (lf 25818393752)) (lf 128715) (lf 65922747)) (node (node (lf 23800925833) (lf 30110433326) (lf 23800925833) (lf 23800925833)) (node (lf 11406619797654020) (lf 16377276037156) (lf 11406619797654020) (lf 11406619797654020)) (lf 118375) (lf 202023))) (node (node (node (lf 52252295) (lf 203119) (lf 52252295) (lf 52252295)) (node (lf 32124526223) (lf 15349182918694) (lf 32124526223) (lf 32124526223)) (node (lf 106063) (lf 8319478382252080) (lf 106063) (lf 106063)) (lf 32409245391)) (node (node (lf 22295061) (lf 25010140206) (lf 22295061) (lf 22295061)) (node (lf 14961173) (lf 11425702497288) (lf 14961173) (lf 14961173)) (node (lf 60951) (lf 9023997979191400) (lf 60951) (lf 60951)) (lf 6669628066400871474)) (node (node (lf 23129574020) (lf 32252157976) (lf 23129574020) (lf 23129574020)) (node (lf 8740173357) (lf 9019451219403796) (lf 8740173357) (lf 8740173357)) (lf 65119) (lf 33881713)) (node (node (lf 8175442375036068) (lf 8952248134058038) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 60658375) (lf 12116923801638) (lf 60658375) (lf 60658375)) (lf 119401) (lf 210231))) (node (node (node (lf 11565309168772) (lf 201607) (lf 11565309168772) (lf 11565309168772)) (node (lf 15179472425) (lf 14524551819312) (lf 15179472425) (lf 15179472425)) (node (lf 107089) (lf 8598479728314418) (lf 107089) (lf 107089)) (lf 15195757161)) (node (node (lf 41758355) (lf 95290) (lf 41758355) (lf 41758355)) (node (lf 10915271776422934) (lf 14311925774344) (lf 10915271776422934) (lf 10915271776422934)) (lf 8670640303869078) (lf 32946899156)) (node (node (lf 24607805063) (lf 6767928951204904) (lf 24607805063) (lf 24607805063)) (node (lf 66942647) (lf 6204153822991396) (lf 66942647) (lf 66942647)) (lf 54885) (lf 17695059853504)) (node (node (lf 16105367754923) (lf 8952249476235328) (lf 16105367754923) (lf 16105367754923)) (node (lf 5912387943877872648) (lf 9023989120821286) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 16524007542952) (lf 198981))))) (node (node (node (node (node (lf 5639) (lf 197959) (lf 5639) (lf 5639)) (node (lf 6588487205) (lf 27432884296) (lf 6588487205) (lf 6588487205)) (node (lf 31327621831) (lf 8315629286219818) (lf 31327621831) (lf 31327621831)) (lf 29152811)) (node (node (lf 71179) (lf 215423) (lf 71179) (lf 71179)) (node (lf 15183667753) (lf 16795918460976) (lf 15183667753) (lf 15183667753)) (node (lf 15187877449) (lf 13493731358776) (lf 15187877449) (lf 15187877449)) (lf 15195755089)) (node (node (lf 6414433838244998) (lf 30115151936) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 24878337687) (lf 17610473240584) (lf 24878337687) (lf 24878337687)) (lf 23374361) (lf 33353331)) (node (node (lf 15829952974470) (lf 26887622696) (lf 15829952974470) (lf 15829952974470)) (node (lf 66940591) (lf 8315216164049956) (lf 66940591) (lf 66940591)) (lf 124645) (lf 203659))) (node (node (node (lf 70277) (lf 213335) (lf 70277) (lf 70277)) (node (lf 62216875) (lf 29966235656) (lf 62216875) (lf 62216875)) (node (lf 8177644761352328) (lf 16790399776810) (lf 8177644761352328) (lf 8177644761352328)) (lf 6561189211801688108)) (node (node (lf 27425576068) (lf 23395327006) (lf 27425576068) (lf 27425576068)) (node (lf 32397157033) (lf 31703737916) (lf 32397157033) (lf 32397157033)) (node (lf 32405562057) (lf 14319978842172) (lf 32405562057) (lf 32405562057)) (lf 32409246441)) (node (node (lf 14868143221908) (lf 105550) (lf 14868143221908) (lf 14868143221908)) (node (lf 33337) (lf 12113702576142) (lf 33337) (lf 33337)) (lf 6237280849675981850) (lf 13238135866576952)) (node (node (lf 14107824677) (lf 26888671276) (lf 14107824677) (lf 14107824677)) (node (lf 33849913) (lf 9019453366887460) (lf 33849913) (lf 33849913)) (lf 62247653) (lf 218393))) (node (node (node (lf 18619911) (lf 201065) (lf 18619911) (lf 18619911)) (node (lf 14910508559) (lf 15349182394404) (lf 14910508559) (lf 14910508559)) (node (lf 54893259) (lf 8316179847344176) (lf 54893259) (lf 54893259)) (lf 17075330607)) (node (node (lf 14179603649670) (lf 30108860456) (lf 14179603649670) (lf 14179603649670)) (node (lf 14968341) (lf 9776435043336) (lf 14968341) (lf 14968341)) (node (lf 32940337813) (lf 16799258171452) (lf 32940337813) (lf 32940337813)) (lf 34557252305)) (node (node (lf 10069194215795726) (lf 24467500056) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 11052023936472090) (lf 6485214337452052) (lf 11052023936472090) (lf 11052023936472090)) (lf 25475669) (lf 13449243308645470)) (node (node (lf 24876765861) (lf 7894105623393334) (lf 24876765861) (lf 24876765861)) (node (lf 28641168005) (lf 8319476771639332) (lf 28641168005) (lf 28641168005)) (lf 29150759) (lf 203051))) (node (node (node (lf 9293627404848132) (lf 218023) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 62742187) (lf 15348110221354) (lf 62742187) (lf 62742187)) (node (lf 28105873095) (lf 9023440707180592) (lf 28105873095) (lf 28105873095)) (lf 34288819887)) (node (node (lf 55915157) (lf 32257925166) (lf 55915157) (lf 55915157)) (node (lf 30702101) (lf 8315212405953544) (lf 30702101) (lf 30702101)) (lf 126681) (lf 64874163)) (node (node (lf 85543) (lf 25005945886) (lf 85543) (lf 85543)) (node (lf 50689711) (lf 16237689075732) (lf 50689711) (lf 50689711)) (lf 114335) (lf 17347428929)) (node (node (lf 87595) (lf 27429214266) (lf 87595) (lf 87595)) (node (lf 14112034373) (lf 8175441015762982) (lf 14112034373) (lf 14112034373)) (lf 32407670473) (lf 210235)))) (node (node (node (node (lf 75397) (lf 212301) (lf 75397) (lf 75397)) (node (lf 14641550885) (lf 30118297676) (lf 14641550885) (lf 14641550885)) (node (lf 31327621829) (lf 12254899627050) (lf 31327621829) (lf 31327621829)) (lf 62248651)) (node (node (lf 87691) (lf 21246262296) (lf 87691) (lf 87691)) (node (lf 10703754299202604) (lf 16791473536562) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 15192072781) (lf 16379960391736) (lf 15192072781) (lf 15192072781)) (lf 15195742769)) (node (node (lf 7656974857) (lf 27701320776) (lf 7656974857) (lf 7656974857)) (node (lf 48058007) (lf 9023985094289416) (lf 48058007) (lf 48058007)) (lf 45593) (lf 64874167)) (node (node (lf 5513169417) (lf 27692932136) (lf 5513169417) (lf 5513169417)) (node (lf 17480565746862) (lf 6486041118662692) (lf 17480565746862) (lf 17480565746862)) (lf 32542149860) (lf 198921))) (node (node (node (lf 76421) (lf 218459) (lf 76421) (lf 76421)) (node (lf 62216869) (lf 15346492262414) (lf 62216869) (lf 62216869)) (node (lf 20223499) (lf 9021515756511274) (lf 20223499) (lf 20223499)) (lf 32408721069)) (node (node (lf 10615537167) (lf 27421874206) (lf 10615537167) (lf 10615537167)) (node (lf 16518490709160) (lf 31999188028) (lf 16518490709160) (lf 16518490709160)) (node (lf 16522794081480) (lf 16793889441852) (lf 16522794081480) (lf 16522794081480)) (lf 34557255401)) (node (node (lf 15482395) (lf 114784) (lf 15482395) (lf 15482395)) (node (lf 17068569) (lf 12663458394126) (lf 17068569) (lf 17068569)) (lf 113307) (lf 13238135594987576)) (node (node (lf 14105727497) (lf 34136456236) (lf 14105727497) (lf 14105727497)) (node (lf 67470009) (lf 8386546981433380) (lf 67470009) (lf 67470009)) (lf 64346853) (lf 198949))) (node (node (node (lf 39654023) (lf 199021) (lf 39654023) (lf 39654023)) (node (lf 23802500751) (lf 16246159497252) (lf 23802500751) (lf 23802500751)) (node (lf 54893253) (lf 14317294483504) (lf 54893253) (lf 54893253)) (lf 6597710796861000782)) (node (node (lf 75283) (lf 23398997036) (lf 75283) (lf 75283)) (node (lf 30702131) (lf 11288263542792) (lf 30702131) (lf 30702131)) (node (lf 7755433910044820) (lf 17624968783932) (lf 7755433910044820) (lf 7755433910044820)) (lf 9023792654438608)) (node (node (lf 17055257) (lf 7472851201331224) (lf 17055257) (lf 17055257)) (node (lf 65894067) (lf 6204151675507732) (lf 65894067) (lf 65894067)) (lf 59095757) (lf 67501815)) (node (node (lf 31321313957) (lf 8950049110786102) (lf 31321313957) (lf 31321313957)) (node (lf 15695473642116) (lf 8390120394250276) (lf 15695473642116) (lf 15695473642116)) (lf 64869095) (lf 216367))) (node (node (node (lf 22722974343) (lf 213369) (lf 22722974343) (lf 22722974343)) (node (lf 32123997839) (lf 29975148586) (lf 32123997839) (lf 32123997839)) (node (lf 27836386959) (lf 8386548860481586) (lf 27836386959) (lf 27836386959)) (lf 8953355324476622)) (node (node (lf 8139287) (lf 30112530486) (lf 8139287) (lf 8139287)) (node (lf 93751) (lf 8597099701624840) (lf 93751) (lf 93751)) (lf 108183) (lf 30729813)) (node (node (lf 10351220965264902) (lf 28495620126) (lf 10351220965264902) (lf 10351220965264902)) (node (lf 50687647) (lf 9021512803721236) (lf 50687647) (lf 50687647)) (lf 34553049809) (lf 17343758913)) (node (node (lf 10492233332577802) (lf 34140126266) (lf 10492233332577802) (lf 10492233332577802)) (node (lf 14114132549) (lf 15965226039334) (lf 14114132549) (lf 14114132549)) (lf 32407669417) (lf 205117)))) (node (node (node (node (lf 19632032900) (lf 216399) (lf 19632032900) (lf 19632032900)) (node (lf 14645748269) (lf 32267886676) (lf 14645748269) (lf 14645748269)) (node (lf 31325522569) (lf 8316179042037802) (lf 31325522569) (lf 31325522569)) (lf 62772907)) (node (node (lf 53288587) (lf 25809682456) (lf 53288587) (lf 53288587)) (node (lf 25950510765) (lf 15972897443896) (lf 25950510765) (lf 25950510765)) (node (lf 30253883085) (lf 9021517635559480) (lf 30253883085) (lf 30253883085)) (lf 17343765073)) (node (node (lf 24870465173) (lf 34143796296) (lf 24870465173) (lf 24870465173)) (node (lf 17068599) (lf 8314800894396430) (lf 17068599) (lf 17068599)) (lf 59093705) (lf 17487962426550)) (node (node (lf 14105727527) (lf 32256352296) (lf 14105727527) (lf 14105727527)) (node (lf 17479759387806) (lf 8315628480913444) (lf 17479759387806) (lf 17479759387806)) (lf 27576901) (lf 208137))) (node (node (node (lf 51718789) (lf 217441) (lf 51718789) (lf 51718789)) (node (lf 6589011471) (lf 14522665423892) (lf 6589011471) (lf 6589011471)) (node (lf 61710027) (lf 8390121199556650) (lf 61710027) (lf 61710027)) (lf 16524545476812)) (node (node (lf 9505146765057542) (lf 80926) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 32664022707) (lf 34415116348) (lf 32664022707) (lf 32664022707)) (node (lf 124627) (lf 16383181627452) (lf 124627) (lf 124627)) (lf 34557255345)) (node (node (lf 95899) (lf 130174) (lf 95899) (lf 95899)) (node (lf 24878338713) (lf 15962004813838) (lf 24878338713) (lf 24878338713)) (lf 108235) (lf 66975475)) (node (node (lf 22726658697) (lf 7895341500241966) (lf 22726658697) (lf 22726658697)) (node (lf 100933) (lf 14315683870756) (lf 100933) (lf 100933)) (lf 64342693) (lf 208165))) (node (node (node (lf 43851399) (lf 209261) (lf 43851399) (lf 43851399)) (node (lf 32124526247) (lf 17620549042212) (lf 32124526247) (lf 32124526247)) (node (lf 62233285) (lf 16791205083184) (lf 62233285) (lf 62233285)) (lf 6597710796859939886)) (node (node (lf 7400970914441363) (lf 27693980716) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16020005) (lf 9018487536109576) (lf 16020005) (lf 16020005)) (node (lf 45639) (lf 8601235755161704) (lf 45639) (lf 45639)) (lf 9023792653377712)) (node (node (lf 11817509) (lf 7895888303269912) (lf 11817509) (lf 11817509)) (node (lf 33737762475) (lf 6486176410133524) (lf 33737762475) (lf 33737762475)) (lf 113357) (lf 66973423)) (node (node (lf 31319216777) (lf 27696602166) (lf 31319216777) (lf 31319216777)) (node (lf 20746823) (lf 6204154091426854) (lf 20746823) (lf 20746823)) (lf 64868007) (lf 204081))) (node (node (node (lf 27017941637) (lf 219513) (lf 27017941637) (lf 27017941637)) (node (lf 8737021485) (lf 16247771682858) (lf 8737021485) (lf 8737021485)) (node (lf 8389164252632206) (lf 16379155085362) (lf 8389164252632206) (lf 8389164252632206)) (lf 8953355323415726)) (node (node (lf 41759383) (lf 26892341306) (lf 41759383) (lf 41759383)) (node (lf 10911011033336854) (lf 8386543223336968) (lf 10911011033336854) (lf 10911011033336854)) (lf 126663) (lf 32946899156)) (node (node (lf 23532490375) (lf 7259960408300584) (lf 23532490375) (lf 23532490375)) (node (lf 66945695) (lf 8174203796737060) (lf 66945695) (lf 66945695)) (lf 17622443342032) (lf 34557248193)) (node (node (lf 31590275755) (lf 28504533056) (lf 31590275755) (lf 31590275755)) (node (lf 14114132489) (lf 17614499772454) (lf 14114132489) (lf 14114132489)) (lf 16524007557288) (lf 219457)))) (node (node (node (node (lf 18092549) (lf 212309) (lf 18092549) (lf 18092549)) (node (lf 46488235) (lf 34150087776) (lf 46488235) (lf 46488235)) (node (lf 31329718921) (lf 14316489177130) (lf 31329718921) (lf 31329718921)) (lf 121453)) (node (node (lf 105099) (lf 30104666136) (lf 105099) (lf 105099)) (node (lf 32397157039) (lf 29981968444) (lf 32397157039) (lf 32397157039)) (node (lf 32405562063) (lf 8390123078604856) (lf 32405562063) (lf 32405562063)) (lf 15194169905)) (node (node (lf 29173822101) (lf 104524) (lf 29173822101) (lf 29173822101)) (node (lf 17068599) (lf 8596413312158734) (lf 17068599) (lf 17068599)) (lf 63069) (lf 33876537)) (node (node (lf 7663276581) (lf 7189592200469548) (lf 7663276581) (lf 7663276581)) (node (lf 17070641) (lf 6486178557617188) (lf 17070641) (lf 17070641)) (lf 28625445) (lf 206095))) (node (node (node (lf 6033927) (lf 200035) (lf 6033927) (lf 6033927)) (node (lf 14911036943) (lf 15347303339044) (lf 14911036943) (lf 14911036943)) (node (lf 14651005509) (lf 12255704933424) (lf 14651005509) (lf 14651005509)) (lf 16317982808236)) (node (node (lf 27824823943) (lf 25813876776) (lf 27824823943) (lf 27824823943)) (node (lf 32529540754) (lf 16799283079276) (lf 32529540754) (lf 32529540754)) (node (lf 6128983214411523140) (lf 16386402865212) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 32408720049)) (node (node (lf 79509) (lf 6766964731039768) (lf 79509) (lf 79509)) (node (lf 24878076056) (lf 17611278546958) (lf 24878076056) (lf 24878076056)) (lf 104091) (lf 65918651)) (node (node (lf 31319216807) (lf 8952247060316206) (lf 31319216807) (lf 31319216807)) (node (lf 11406619798702596) (lf 16789594470436) (lf 11406619798702596) (lf 11406619798702596)) (lf 29151847) (lf 207143))) (node (node (node (lf 6977933276680327) (lf 205711) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 45962919) (lf 28363487270) (lf 45962919) (lf 45962919)) (node (lf 14919441935) (lf 8389847126954032) (lf 14919441935) (lf 14919441935)) (lf 34288819943)) (node (node (lf 22292997) (lf 25815449646) (lf 22292997) (lf 22292997)) (node (lf 30700069) (lf 8174200038640648) (lf 30700069) (lf 30700069)) (node (lf 6165082517612825622) (lf 8601373730987116) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 64875251)) (node (node (lf 30646816933) (lf 34131213336) (lf 30646816933) (lf 30646816933)) (node (lf 16021037) (lf 12664263700500) (lf 16021037) (lf 16021037)) (lf 48671) (lf 33881697)) (node (node (lf 8174891678910600) (lf 32260022326) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 52792967) (lf 8174891259944998) (lf 52792967) (lf 52792967)) (lf 29676105) (lf 213303))) (node (node (node (lf 13764332424324) (lf 213919) (lf 13764332424324) (lf 13764332424324)) (node (lf 15183667759) (lf 28366108720) (lf 15183667759) (lf 15183667759)) (node (lf 10892384841) (lf 8600953629495346) (lf 10892384841) (lf 10892384841)) (lf 17343766125)) (node (node (lf 48049811) (lf 34140126266) (lf 48049811) (lf 48049811)) (node (lf 48590515) (lf 15961199507464) (lf 48590515) (lf 48590515)) (lf 111193) (lf 32946899156)) (node (node (lf 12530342776454) (lf 6768203829113896) (lf 12530342776454) (lf 12530342776454)) (node (lf 49110687) (lf 6485628801799204) (lf 49110687) (lf 49110687)) (lf 54887) (lf 34556985536)) (node (node (lf 16103756617354) (lf 32262643776) (lf 16103756617354) (lf 16103756617354)) (node (lf 5912387943877871624) (lf 6486041923969066) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 16524007018664) (lf 200005))))) (node (node (node (node (node (lf 17732043541508) (lf 211273) (lf 17732043541508) (lf 17732043541508)) (node (lf 8200149547) (lf 28506630216) (lf 8200149547) (lf 8200149547)) (node (lf 28104298121) (lf 8385998030921770) (lf 28104298121) (lf 28104298121)) (lf 28087851)) (node (node (lf 11279883) (lf 217471) (lf 11279883) (lf 11279883)) (node (lf 10700453750265896) (lf 17620552187952) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 15192072783) (lf 14318368225336) (lf 15192072783) (lf 15192072783)) (lf 15195755057)) (node (node (lf 78361) (lf 32262643776) (lf 78361) (lf 78361)) (node (lf 33200369319) (lf 8389841758244872) (lf 33200369319) (lf 33200369319)) (lf 25473609) (lf 31254071)) (node (node (lf 86569) (lf 7895340694935592) (lf 86569) (lf 86569)) (node (lf 66940575) (lf 8385584908751908) (lf 66940575) (lf 66940575)) (lf 120551) (lf 209815))) (node (node (node (lf 39129733) (lf 214359) (lf 39129733) (lf 39129733)) (node (lf 46488229) (lf 13487292844040) (lf 46488229) (lf 46488229)) (node (lf 8177645701663880) (lf 17615036643370) (lf 8177645701663880) (lf 8177645701663880)) (lf 12814616116631596)) (node (node (lf 73231) (lf 25005945886) (lf 73231) (lf 73231)) (node (lf 13217941772456) (lf 31730751548) (lf 13217941772456) (lf 13217941772456)) (node (lf 15421268400328) (lf 15969252575292) (lf 15421268400328) (lf 15421268400328)) (lf 34557255405)) (node (node (lf 7612489329617032) (lf 32267886676) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 29225) (lf 8597100506931214) (lf 29225) (lf 29225)) (lf 113363) (lf 13238135866568760)) (node (node (lf 14103628297) (lf 27693980716) (lf 14103628297) (lf 14103628297)) (node (lf 33849905) (lf 12666411184164) (lf 33849905) (lf 33849905)) (lf 64344805) (lf 220441))) (node (node (node (lf 10235399) (lf 202089) (lf 10235399) (lf 10235399)) (node (lf 10633245968061454) (lf 28362962980) (lf 10633245968061454) (lf 10633245968061454)) (node (lf 53843653) (lf 8597654826151984) (lf 53843653) (lf 53843653)) (lf 15195741743)) (node (node (lf 14179607584394) (lf 32256352296) (lf 14179607584394) (lf 14179607584394)) (node (lf 30700083) (lf 5851894024521736) (lf 30700083) (lf 30700083)) (node (lf 32941386437) (lf 17623895038012) (lf 32941386437) (lf 32941386437)) (lf 34557252273)) (node (node (lf 41760399) (lf 8949357889481752) (lf 41760399) (lf 41760399)) (node (lf 11056284680610858) (lf 11289874155540) (lf 11056284680610858) (lf 11056284680610858)) (lf 25475661) (lf 13449243307596894)) (node (node (lf 23800924809) (lf 25012237366) (lf 23800924809) (lf 23800924809)) (node (lf 30791801541) (lf 8389845516341284) (lf 30791801541) (lf 30791801541)) (lf 31247911) (lf 207147))) (node (node (node (lf 4758337233296296964) (lf 212339) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 32123999887) (lf 14523744937002) (lf 32123999887) (lf 32123999887)) (node (lf 32132931275) (lf 9023990462998576) (lf 32132931275) (lf 32132931275)) (lf 32409231023)) (node (node (lf 55913093) (lf 89134) (lf 55913093) (lf 55913093)) (node (lf 30689813) (lf 12112897269768) (lf 30689813) (lf 30689813)) (lf 111255) (lf 65922739)) (node (node (lf 7394316839) (lf 8458014432464926) (lf 7394316839) (lf 7394316839)) (node (lf 50689695) (lf 16375128553492) (lf 50689695) (lf 50689695)) (lf 115297) (lf 33874529)) (node (node (lf 7931189803) (lf 28502960186) (lf 7931189803) (lf 7931189803)) (node (lf 9816541705) (lf 9019865952186406) (lf 9816541705) (lf 9816541705)) (lf 32407670441) (lf 212283)))) (node (node (node (node (lf 71303) (lf 216397) (lf 71303) (lf 71303)) (node (lf 14645746219) (lf 34144844876) (lf 14645746219) (lf 14645746219)) (node (lf 28104297097) (lf 8597241703982122) (lf 28104297097) (lf 28104297097)) (lf 62248619)) (node (node (lf 104075) (lf 22588444696) (lf 104075) (lf 104075)) (node (lf 10703754299202600) (lf 16797529598002) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 15192072777) (lf 16792278825016) (lf 15192072777) (lf 15192072777)) (lf 17343765097)) (node (node (lf 14955017) (lf 30117249096) (lf 14955017) (lf 14955017)) (node (lf 64843431) (lf 10189557213198) (lf 64843431) (lf 64843431)) (lf 59093717) (lf 66973415)) (node (node (lf 14103629349) (lf 28498241576) (lf 14103629349) (lf 14103629349)) (node (lf 17480565746846) (lf 12116655366180) (lf 17480565746846) (lf 17480565746846)) (lf 117349) (lf 200969))) (node (node (node (lf 84613) (lf 207763) (lf 84613) (lf 84613)) (node (lf 16241464267940) (lf 14522663851022) (lf 16241464267940) (lf 16241464267940)) (node (lf 54368971) (lf 8319477576945706) (lf 54368971) (lf 54368971)) (lf 32408718029)) (node (node (lf 9502945590383622) (lf 27690310686) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 16518490708136) (lf 32804497468) (lf 16518490708136) (lf 16518490708136)) (node (lf 16522794080456) (lf 17618526308412) (lf 16522794080456) (lf 16522794080456)) (lf 32409244369)) (node (node (lf 81563) (lf 34150087776) (lf 81563) (lf 81563)) (node (lf 14963225) (lf 9019862730960910) (lf 14963225) (lf 14963225)) (lf 114379) (lf 128635)) (node (node (lf 14107824649) (lf 24473267246) (lf 14107824649) (lf 14107824649)) (node (lf 67470001) (lf 8597653215539236) (lf 67470001) (lf 67470001)) (lf 62245573) (lf 199973))) (node (node (node (lf 43848327) (lf 200045) (lf 43848327) (lf 43848327)) (node (lf 32124526251) (lf 16247770109988) (lf 32124526251) (lf 32124526251)) (node (lf 58041037) (lf 15966568216624) (lf 58041037) (lf 58041037)) (lf 6597710796861000750)) (node (node (lf 4938833749578622995) (lf 25814925356) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 13388309) (lf 8174062599686152) (lf 13388309) (lf 13388309)) (node (lf 8600134121530516) (lf 9023993147353156) (lf 8600134121530516) (lf 8600134121530516)) (lf 9023792654438576)) (node (node (lf 25443865) (lf 26883428376) (lf 25443865) (lf 25443865)) (node (lf 49108635) (lf 11702191019028) (lf 49108635) (lf 49108635)) (lf 115421) (lf 67501807)) (node (node (lf 31317117577) (lf 26891292726) (lf 31317117577) (lf 31317117577)) (node (lf 15696547383940) (lf 8601226628356132) (lf 15696547383940) (lf 15696547383940)) (lf 61198023) (lf 198961))) (node (node (node (lf 27017941639) (lf 214393) (lf 27017941639) (lf 27017941639)) (node (lf 62742159) (lf 14526160865322) (lf 62742159) (lf 62742159)) (node (lf 32132404879) (lf 8597655094587442) (lf 32132404879) (lf 32132404879)) (lf 8953355324476590)) (node (node (lf 14430743) (lf 32260022326) (lf 14430743) (lf 14430743)) (node (lf 7664854567) (lf 9019312169836552) (lf 7664854567) (lf 7664854567)) (lf 114375) (lf 30729813)) (node (node (lf 10351222039006726) (lf 30106239006) (lf 10351222039006726) (lf 10351222039006726)) (node (lf 66945719) (lf 5992772710976548) (lf 66945719) (lf 66945719)) (lf 9022690991124688) (lf 34560926433)) (node (node (lf 10492234943714826) (lf 26893914176) (lf 10492234943714826) (lf 10492234943714826)) (node (lf 10890807817) (lf 16240104994854) (lf 10890807817) (lf 10890807817)) (lf 31332864681) (lf 209815)))) (node (node (node (node (lf 68101) (lf 218447) (lf 68101) (lf 68101)) (node (lf 14645746213) (lf 34146942036) (lf 14645746213) (lf 14645746213)) (node (lf 31329723081) (lf 8597654020845610) (lf 31329723081) (lf 31329723081)) (lf 65918635)) (node (node (lf 44906123) (lf 26883428376) (lf 44906123) (lf 44906123)) (node (lf 32392961709) (lf 16246164740152) (lf 32392961709) (lf 32392961709)) (node (lf 32401366733) (lf 8319479455993912) (lf 32401366733) (lf 32401366733)) (lf 17343765041)) (node (node (lf 24870465161) (lf 27702369356) (lf 24870465161) (lf 24870465161)) (node (lf 14970393) (lf 8596275873204238) (lf 14970393) (lf 14970393)) (lf 59093657) (lf 33877621)) (node (node (lf 7661178377) (lf 8953345766645800) (lf 7661178377) (lf 7661178377)) (node (lf 98881) (lf 8385997225615396) (lf 98881) (lf 98881)) (lf 27576869) (lf 197903))) (node (node (node (lf 51726981) (lf 218465) (lf 51726981) (lf 51726981)) (node (lf 14911036971) (lf 14523470733332) (lf 14911036971) (lf 14911036971)) (node (lf 54367883) (lf 8601227433662506) (lf 54367883) (lf 54367883)) (lf 16524545476780)) (node (node (lf 27824823947) (lf 34132786206) (lf 27824823947) (lf 27824823947)) (node (lf 25012299410) (lf 34393341500) (lf 25012299410) (lf 25012299410)) (node (lf 108179) (lf 16795500060732) (lf 108179) (lf 108179)) (lf 32409232049)) (node (node (lf 41760403) (lf 21246262296) (lf 41760403) (lf 41760403)) (node (lf 25952604825) (lf 16236883769358) (lf 25952604825) (lf 25952604825)) (lf 128723) (lf 66975467)) (node (node (lf 31317118629) (lf 27426068526) (lf 31317118629) (lf 31317118629)) (node (lf 11428729413) (lf 15964957603876) (lf 11428729413) (lf 11428729413)) (lf 60132005) (lf 197927))) (node (node (node (lf 52240007) (lf 197999) (lf 52240007) (lf 52240007)) (node (lf 46489231) (lf 17622159654948) (lf 46489231) (lf 46489231)) (node (lf 62241485) (lf 17615841949744) (lf 62241485) (lf 62241485)) (lf 6597710727469374510)) (node (node (lf 76309) (lf 32257400876) (lf 76309) (lf 76309)) (node (lf 16019989) (lf 6203875186985992) (lf 16019989) (lf 16019989)) (node (lf 61017) (lf 9023448223373416) (lf 61017) (lf 61017)) (lf 9023792384942256)) (node (node (lf 10280714513697284) (lf 28494047256) (lf 10280714513697284) (lf 10280714513697284)) (node (lf 17205014647962) (lf 12251946837012) (lf 17205014647962) (lf 17205014647962)) (lf 49759) (lf 9024756340350174)) (node (node (lf 31321313929) (lf 28501911606) (lf 31321313929) (lf 31321313929)) (node (lf 11477125175479814) (lf 11704606938150) (lf 11477125175479814) (lf 11477125175479814)) (lf 60657319) (lf 208177))) (node (node (node (lf 27022135941) (lf 221561) (lf 27022135941) (lf 27022135941)) (node (lf 15179472429) (lf 16795916888106) (lf 15179472429) (lf 15179472429)) (node (lf 8389164252630158) (lf 16791473518642) (lf 8389164252630158) (lf 8389164252630158)) (lf 8953285932850350)) (node (node (lf 40185479) (lf 30113579066) (lf 40185479) (lf 40185479)) (node (lf 10915271776429094) (lf 9019861925654536) (lf 10915271776429094) (lf 10915271776429094)) (lf 102039) (lf 64349412)) (node (node (lf 24606232199) (lf 8456229068233768) (lf 24606232199) (lf 24606232199)) (node (lf 49114799) (lf 8385310030842916) (lf 49114799) (lf 49114799)) (lf 17622443339984) (lf 34560663744)) (node (node (lf 25144678027) (lf 8459668263321664) (lf 25144678027) (lf 25144678027)) (node (lf 5912387943877872708) (lf 8389845784776742) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 8460291869348008) (lf 220481)))) (node (node (node (node (lf 9710085) (lf 217429) (lf 9710085) (lf 9710085)) (node (lf 31856089771) (lf 34154282096) (lf 31856089771) (lf 31856089771)) (node (lf 8177645701663940) (lf 15965762910250) (lf 8177645701663940) (lf 8177645701663940)) (lf 15195216429)) (node (node (lf 88709) (lf 32252157976) (lf 88709) (lf 88709)) (node (lf 25950509737) (lf 28374507580) (lf 25950509737) (lf 25950509737)) (node (lf 30253882057) (lf 8601229312710712) (lf 30253882057) (lf 30253882057)) (lf 17343750705)) (node (node (lf 29173822089) (lf 34144844876) (lf 29173822089) (lf 29173822089)) (node (lf 7664849433) (lf 11701385712654) (lf 7664849433) (lf 7664849433)) (lf 47643) (lf 30724665)) (node (node (lf 6587435529) (lf 7471067179277356) (lf 6587435529) (lf 6587435529)) (node (lf 33849917) (lf 12254094320676) (lf 33849917) (lf 33849917)) (lf 30722629) (lf 208143))) (node (node (node (lf 10228231) (lf 202083) (lf 10228231) (lf 10228231)) (node (lf 6319525391) (lf 14523474927652) (lf 6319525391) (lf 6319525391)) (node (lf 11687544482993220) (lf 8597242509288496) (lf 11687544482993220) (lf 11687544482993220)) (lf 16524543891628)) (node (node (lf 27829018247) (lf 26887622696) (lf 27829018247) (lf 27829018247)) (node (lf 16655125669522) (lf 17623916806252) (lf 16655125669522) (lf 16655125669522)) (node (lf 6128138514200037396) (lf 16798721298492) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34557254353)) (node (node (lf 113301) (lf 7470652178059288) (lf 113301) (lf 113301)) (node (lf 13219017609368) (lf 8390117441460238) (lf 13219017609368) (lf 13219017609368)) (lf 128667) (lf 17488499299514)) (node (node (lf 24874667657) (lf 32257925166) (lf 24874667657) (lf 24874667657)) (node (lf 28642218693) (lf 17614231336996) (lf 28642218693) (lf 28642218693)) (lf 31248999) (lf 208167))) (node (node (node (lf 70153) (lf 209263) (lf 70153) (lf 70153)) (node (lf 23533014671) (lf 29974100006) (lf 23533014671) (lf 23533014671)) (node (lf 6020685853485732934) (lf 8600953361059888) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 32409243343)) (node (node (lf 40184467) (lf 26889195566) (lf 40184467) (lf 40184467)) (node (lf 30700053) (lf 8385306272746504) (lf 30700053) (lf 30700053)) (node (lf 111315) (lf 9023586199198828) (lf 111315) (lf 111315)) (lf 65923827)) (node (node (lf 15691170269828) (lf 7048440515153950) (lf 15691170269828) (lf 15691170269828)) (node (lf 17070637) (lf 8597651068055572) (lf 17070637) (lf 17070637)) (lf 115423) (lf 33881665)) (node (node (lf 8175441434724488) (lf 8953347645694006) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 60661447) (lf 8597103728156710) (lf 60661447) (lf 60661447)) (lf 29676073) (lf 214327))) (node (node (node (lf 13766479907972) (lf 210303) (lf 13766479907972) (lf 13766479907972)) (node (lf 8737020457) (lf 29976721456) (lf 8737020457) (lf 8737020457)) (node (lf 13040393805) (lf 9023166097707058) (lf 13040393805) (lf 13040393805)) (lf 15195757137)) (node (node (lf 41758343) (lf 26893914176) (lf 41758343) (lf 41758343)) (node (lf 24878343847) (lf 16236078462984) (lf 24878343847) (lf 24878343847)) (lf 25473621) (lf 64342228)) (node (node (lf 15829952975015) (lf 8457466018824232) (lf 15829952975015) (lf 15829952975015)) (node (lf 66942639) (lf 11704338502692) (lf 66942639) (lf 66942639)) (lf 24342023425124) (lf 197891)) (node (node (lf 16105367230090) (lf 8953348987871296) (lf 16105367230090) (lf 16105367230090)) (node (lf 28104298181) (lf 12117460672554) (lf 28104298181) (lf 28104298181)) (lf 120427) (lf 202053))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2af8ae5723c35e56a5c8b090824607c867170fc7b270f5c8727b8245720dc8243955bf2af8a2e2b955a758395a60c795bd408d10240850c314291ad351cab63808c8a3518e8e70790c11dfc9661df5bef2599bed720cd46431d0ca43145f70b385f571fc93667f4f9b44390ca3e65c6f71b8e4d71ec85e2a05c7707281f2289824971cc8d60635c6f68390d971ac64a3798e4d69fc96669f4fcf43e8fcd719c04a0524fb74408fb5709ca9e0978aca07a8a2e68d8ae61d69c260a05c1b2a99c196cace4e6ca8fb5718dc1e4355047440904626e5c5f3858e1e2c65a7b2599a793fccabe2528a2a2b74fef3fc8fed716d10e40ad0ca40a59df38186326775c572858bba3954e8b2ad8e89714c96a2a05c4f2e88bed712d9d200a499f259899d711c5c65d25c4317c8fbf4388fbd3f8cfe243f5c3f33188e170ece6e39a8b1970dc96a39a8dd1265c486629477f1df899570ccb4a31b5c2f259899541bd07241b41071ee89f5040c102004810570accb232e8b193a2cc8a3a25c2709481120259c11701ca9e0a04fc73fc8fc540edc0640e5c2330783f9707d10243f5c1b0728281705cab63848e85704c1c606f8029703c7b221345d315885d1702c7fa404d03a43e9011701d0fa4415c032e58ead6ffc1f20924f5741c8f556fed06e41c90e93f8d1023f84c7f2af8c7d6fdc0460ab5bf32888aa62665bef2a8877e2665beb0469a5b1309a596f9c0ca3dbcf6e43c8f196f8cbae2ea89f56f7cc2a3375bdb3708b196cecbae6ce5bd72c39bd302783013d2d0723d25bcf2d28be96f2cb4e2fa5bc71018c6d6f0cb1237b5bbf2c58ded6d1cc1e0469b456bcdaf23d75ba72e89ba56eec12e2a05bb71259bb330783f569bc11a69b5baf2c28be96eacb1631b5ba702a83096e8cd7a2d28ba20de8be96e7cc0a121810e0f650bb1298ba20de9af53f6d0ba3f65b9b069856d6e5c10e11f83d9267ca962675b8b0499b896e4c11a0525b8f3708575400d05e4005b8b12683f96e1dae63d65b832c28b1631e5b7f22488ae2a05b7b2d68ded6ddcb4e37b5b732238a816dbcc063135b6b1d584ae1565b6710e83fd6d8ccf66d25b5f1ee80296d6c9761dd5b5700885756d4cb0e2c5830a008857d6d3c01e009830a2c4857d6d2cc023115b4711283fd6afcb4e6af5b4328889f56cfcb4e2fb5b3b02d8305688c06a6885b3704481816cccfa6423d0d24235b2f2d59aa16cad1024355b273e28f0a66e5b232c58cdd3bfcefe0035b1f12f80aa0fe8b0e0c25aff2e58d5a6bf5ad330a81261339ad10a4c2920605b1b30b8a816c5d0d24285b131019aa16c3c8aa1e85b0b2cf89761de4f4f17e86713c5cf163d35b072d582c16c0c0b627d5aff3a78cdd6bedaf24275af702a83016bcd0f63e85aef0be82fe0078b0e1005aeb2da82b942ac1a669c4f0f3c390a96b9d0f23db5ae31109aad6b7c4066ab5adb01b8b6e0b05ad72da805e0b04f772e58be93c2cf0a3dd50832bf8f0e4205ad311083f90f5cc060f55acf31a9acb3058c1a2a04f833db90f23e74f033e08f026b1cf9e1455ac32da8dc20b1801a15d5abf3708ded3e1d0f63e15ab30d89ab16a1c3621249aba0af8b022c19a856aec01200583026adcb0e0fe5ab31139aaf01782b56aacb6a6a85aa72da844e6a8c05e0b15a9f12b85556a6c06e2db87996a5c06e2db879d6a4cb560ae5a8f43c8f816a2ca260945a870c0801e0fe5a8328c884d69fca2269ecaa62675a774348ffd69ccdc215e5a6f12583f169ac06e2db82bd699d0a23d8d0d23d85a6330c81320ff5a5f3078c7941fcf0a41f8afd696cc2a0fe5a573129a533e090f24265a4f15b85720068b0a0b14c7f2a58a1e2b84c7731d8b0631f59bb021847e0b64f534408f51064cb962f9418f063801e064490b66e890a24588fa49159bb24292222409219195c65618e865a49d59b366e99b1692c26209a857966ed9ba66a8cfa66d59b366e99b1242d22e48d890a48559c701f8b860b659bb66e8d1e33d99c566ed9ba34199c1691c9c226f82664b3c1322a052c337092bf2d38de93f9d0de4388fe52fecbfa4af8bbe4b3501743290152fecbc22ee92c12fdcbfa2c08bf5690cd961565a3f2af896628789f568ec32a0c4959d68dc25e0a559ff2b099fd68ccc2a3385a2f1a5857e2c5840168acc2e0fe4dc7045811e27d8a823718b1a39b8e29689c6ae214ce7a39d8b19211c8522718845688c9922d987a1687cb6e0b14c233098c222a05a1b098826600a5a1728c8251684d066683d0fa40e5a0b215887d681c86e23c502f2b189f63a88a813c4cf1240b5a032b087b2217892623959ff1ec88ed67ecabe24f8a9a2b759f739c8dce15e4ceb30a8401339ccea2c38ce567cce221c842570fc83fa09a8c2e30c8a81090c256273824167bcc0631159eb2de8c0a32859e71368309678cb4e2f959df15885f1676c1de06d8221675ca1a1918e4d28dcd0a33f9975269c9622698a3626059d3045811e2a059cf2c180660b159cb0698575) (ReplayFast.packedGroup 6 0x1b08fda3ea83d20f59de661f43d737c872e5479de6595846a60743d33f49a8e101830e16685920f4836611682b22c68b763f59682591964e58e84660f54fd73f68faa3f58f0a558981266e97bd558d51e11c846a5ec551f4e08eb614443d35c4973258b810e11a83d1521c26a01681d2069896e00986861cb86ae7268df2529840605183ea11094862a0887254786c23f68faa640859a1649732558979d640cdf21cb9de6640987e558cd2e148551f37c9de63ac998a62a8d2e49a92623ae925a545c93a2ba54a70fe82566739487521956252485a25455487529951e1719485529c59a16494a5726c44a70858f71649905445c3ea2c64fc73f1911543ac96228190824f092ba4f68e0607799d61589d4a43590ea54698f62a28a924118f4a50e941e7519b161f39415420ca063809c9a3934fcf01681d128fceb24ab92ba4a4928a3ae8eb615892b24ad98f62ba8ff22518a0b4a7876e4a8469307789622868eb21898eba3ad8a0a260898628f8a921a493d24f593ca3a4c9462ba46932ad8e0618985626778fba3f08fb63ef8fb23f38db63d090d644298ee17586923948e921ae8b463028b8242590823da4a0b2ad8e06077896228690364109a0e3ed90463c590da2828e521f599de4f493d63fc93c5779cde64945cc729f9cc5777d28a4ae92923818a063799ddd710d2ae4eb942e4f381de3819c961589c424425de33e18fa1777dcba7255ddb03c866a07c9a151e2c78a0739bf1775cf0e31250ff43f9061774cba20c2456b15a8df9773c01603e5b1f0499b1d772c11a0fe5dc724b88e9770c09e72d5dbf1f28e510bdc3ee0bd802976edc3a3ab5db72f48bde2c65db312a8ce176bc33e6245dab4018f69769ca2e6825da32d78799767ce0618c8e5109cc27205b8295682ca9e724501f2a49a0a4078979402d00a4425d9b2d39bc26785d9736f8ded764c1ee03f5d8f18c8e4d762c7b22385d8703681ee0915d832ef864e3965d7f03c824175ec9ca27c824575dc0621e55d730188b661e759e702a99e575bcaaa686828175acb6e1e85d6707a9a35758ca4e0a05d5f27c825141ad02a41a5d5b07a8251755c1ee7345d5302783b5753c6523935d0f2c09d0d702c76e2a49c0a25f5d4b71b8981751c1de18b8221750c0621e65d3f05e9a3574ec1120525d374419d33683898173ec93673e5d2f01580f974ac09603e5ceb09a8e7273a41070298105749c8b2018879d748d9d20525d1f26e90161fd50cb28790c9746c86a32d88e1745cc022c88bc63129d134169089705dc1671899d5743cb1237a50134048979742cefe3d65d077178ead740c04a052801e03e5cff3998e023ae8e85237cc22237887173ec7b223948c31ea88c173dd04a4225cf32d68c6d73bc8622a041fb08181f9684da1225e501f407903d69bca8a3799a6d73aceae2338a81729ca921db9ca625f4a4b2929111739c1f600a5ce30a582761c65cdf2d9879937fc85e2384df337f8b0a37c5cab2a78ae170fc2ae6bc85216d8cb2e0ab5a6f2b59a122605a3b07d81a9687cba60c259db683897d671ce663a151032d48799391ce4626c87ed43ec85622f50f701a879943ccc8a3a350e31ef9c39437c04e0158999434c206433c0a227d50cb2a58add07ec1fa00a4d473ad8d45430c05e6874a0b28299d942fc5ca72a50af24d9c3d427c4fe43050972d19bf541ecb226d8507710e9a6d41cc32668e505f0cd99c5261c96226148c32ac88c1260c962260497b25889792b5caae2b54e872ad8e850a2caba0a24e932ad8e9122fcab222f48c72ac88c5292d0722924f4341c8f41003d0d20034f234348f21412d0f64124ffb43d8ff93d7d0f63d7505b43d909d407d0ca407500b4389009415d0e24374db743e8db5067d0fa067501b43e90193ecd0fa3ec4f9743e8f953f2d1023f24fdf3f790bd414cfde42550073f790053ced05e3ce4f274178f252bfd0f22bf47af43c87ad3bfd0f23bf504f43c90ad3cbd0f23cb4db74338db52bfd0762bf504b41e8afd292d05a29249bb41489b9402d04e26e4f4341589b93c1d04a26e47af40287ad067cf42067400f3c1800d736cb860b75cd71a583f62c583f200985791dfca222a8877d3a3cab63a359d738199d5700cac67005bf32599bf16c2c0426c25a372b29a35681cac26814dd325a8dd106ac96e06a4aeb2af8ae92b8cabe2b84adf2af8add268c966268499b2598999239cac22394aef2af8aed23acac223a48e32b088e123bcac223b48f32b088f13abcac63ab42972b282956c5ca2a6c55c373859c356a1c4366a159fb28a99f9734c02a70481e60915ccf2a78ae72af8a2a2b95ccb2a78abe28a894a2b85cc72958281730c7b627d5cbf00881d172edc623935cb701280f5700ce1e7005cb327c824972bcac21ec89f572ac5be173974d728c81227d5b172af9ca13ffdb163ff5ca740487ed728ca9a24f8ae13f9cfe61d45c9f3f88751395ce56726d0d643fd1022ad90fe3a15c973999c1525fc96225f5c93)) (q (ReplayFast.packedGroup 6 0x63f58d771198fa38e98d5711ce4238d98dd710cb620ae59e72e999e56feca962879c916fbcb9a38a5a3b44f891a44c59c738099c5675ca8e2468ad5606ca8e2448ad5595c17a05b802958bc94e546cdae2358d9d521dcf62f1542f019806e26653db2a99c2d4e3caa60884cc32f38cc236a52af37b8b6626652a72f8884d4a1dbe20c252732568fba255508321b80293eeca226fb4fab288884d3d4cb0e2f94f4701680622664f433bf8b4a0ee4eff017962d2e0c1120624ab324d8cc636a4aaf2c285711f3cbc61ebd0523da41bb0978aaa0a0415327389ee212408b42092a6379866e05487ce189808a1b386d206e81b60a792ae4b941bb02286d24a98de619b81521f3908219886263ea81ba397928a1898e4e4358fb61b486ce1d687ae49c81e237c85f216599991ebc62639390d67078f521b286ce1d5875a3a38e862918df249b928663381e211e8289022d0824a9866e05487ce19886264e3808a77781bb3ae92b9022c6261988152420866e1f392a64e386ea0229289055cb1637d408b2a28de649b808a26090363ed8ab1022c6260c3912607881b206e8e062a28de62588aae1f58f463ee8fc23ed9a0e3d090d625e808a7678e4e2ca87ca2e08ece2f190861eb81563bf538f4e386ea0a792c63798a8a06d898240d8fb607799de4b2538f37981b64ab8a8a2609a0e43690363ed93c207799d66779bf94abce0259552a719b908219892a61ba94854a9d42e1898eba71086ce521529f0788fc77258fc667750eb76a8771420c1524964fdb27288493ecc26e68e4f4b606840a61e4f4707887d60968fc23d582893c5cbc60328e933c990912adc8d625548c721588c507fc1fe7394ab32ad92912a1ca06285929928fd26a3ad926128eccca36749bb2a68e91261cab21ea9d1d174d01626e419f28a894a2bb4153198866e054819e49489862a78222379856228e81b637c85d128ecde62618a060f58a9e088862628e8a3e2a48a861db897a40d8fb62adc7d649b4a3f2a78aea28189620f58a3e381926e4a88aba078892a67792a63f087aa3d04a872a7822228e8a3f2b9929d28eceb23b99ddd261ca9e08891f51a4c262175c8722a045d35ac856e09882810f5ca9e0f4c25e0a0422309a8281067c6624784153088869219881524b1866219b8152476829e4a2415319b87ce1a483d60f481ae45a8152509829e4ab415319b86260c389620788aba3818a3a4ac93d2379856209699de3ee8fc21b98fb2683819e3d28f563d0937617485d62619d460a28152425803a0209d0928eca8a0788de626090363ed829e6779291088c3d63b9866e2a79c9227e8ae61a4866206b862645a9142478925238181da2ae8de608892251a4c6ea0f5ca8619b8a9e28e8eb27248a2a27e86620f481ae7798df26e686264798ab60f5942e4ae93c250581de158951a08843d72a18a9e28e8eb22ba88f67248a2a27e86627798eb61a493ae4ee939e3a495164e983d64ea4693198866e0f48df22a18a3a2a781ae7798eb628f86263ac9c9227e8a2a2ad8e666e6830e1a4925128fca9e3ac9c9228a9b9a28f92b601a8e921e54ab7479938e4f692924f193ce0778ab60884a3b37c86620f49b9a19b81ae1899c424798de62819d4a3938a3a4369a0e261876a43a4a8737c86620f49b9a19b81ae189830e2a18fda1f38f163819c424f68f464f44fdb0c3866219b81ae0f49b9a37c8a8618987ce7108fda50e8de639990813f6ca8a3f64a876fe87ce70593b24ac943a50981de39999de3798fba1a49a0e2a18981705ceba49a5bfb4f68eba4f45903604981638d98054e4c40a1098422610420b105841a62841a306882094e2c01272f538701992ab2da82c5410cbba3514f174e48e024e147d707899dd1f3ca124aa422325887ce40d904268390463c590da08887d639453874e293864e48f473799655269c06a1e847cf25889a626187ce0888f463c5904643b9dbd1f3c7ce1f990464358e514aaca0628692a963dca92260581f20b880a27d57bf2e78b9a27d57b35ec88e5174c6ba17457b313788e15a0cb6a37d56573ae8e5d593c40a42556471058422605563b58e964671198f1591c59a168977d58ed7a663d999943fd0fe2b5562f2d8845a0b1528f2b28ac61ca51e738091e5397ca8a75243d319b86ca37c86d20f48662189805a0748026069827e25b81ae39781464a38e02494923a547ca06529cde62a49d49397c26a52986ae397951d4a3d42e50793c22818a924a355631db897d547d25249a91e24508de670551e738191e53f4ca063f454874ab829e4b64fdb3f6928f3818fd13f6ca064f08de63809d493f5ce4e6fe8ad53f4cde67524fab3808e064a346c337099c90f4c27e19b805a07480261b483d23ac814a49a8eba3ad925a3a492610f5c76e40743d319b86ce1b286d21d5830e5219de637c86a239e8e7601681d200980221a181820f483d659d984a11a91cd0f5cdf277998a90f4c66e01681d20088026060840637c81a61cb830e) (ReplayFast.packedGroup 6 0x605f43142850645c5f3f07081ce00a580b2f38bda70e4fcf3f382815e7d72a0829809590d86e66284165e7539b3818e024e653eb37993e958ad66e58a84165905f3b60a8e3e61b5f370ff8b060b14693009896e1a45f335698a2673790e5755c9ce7555cf773d9f32109840a61b5f33631841a6045f2f2c18b0e2fc41ab07981a97cac9be276824972cc9ca72c5f2707b80b95bbce025bb5f23275896a15e8621721c9c67215f1f7c787361d098ad7c7d8921ce99217c6c84e2108b521e85f172a98a267155f130259f0f01280fd7c2ca32091824a03c86717c1d25a404c2a245a4e5b28c95a6072881e09147ef246890249040d740487ed034c0d200080d5392ce4a26b8e59702c9162ee9c097c0d0d670799c5716ce023218e8e71688c57bed4127be93b9720cde6281850a2ef9c827605eff3819b2a1f55efb38196ed7bdc1ee0378245715d5a64398b663d187990fbc3ee0f881495bbca162a4876e37996ed439c1ca69e497f245897d055cb06055497f2a4876e1feca1a7158bba43690e6683901625f82121fe5ef328a89322b854a728681b65295e1b2718ae1558ca925585dff44682a244e49ab19089a9770c32a77f48df29488dd69bca1269b5c0b2809c09729ca0272945ef38490f107dc1f60a545bf16f85ed082c40a08259c73af99c5567ca8a5675d470dd9dc1747cb967515c6f2e99d1d6edc09a78657cb30a97c963fc05263f4a872868a8542bcac642b5b4310f9bb51a3ca1e1a3506f19981f241b57ef3808e85420c8ee23a87c2420578f2599b415bbdc6e25e48df04a88dd5bac2760a555e757996ea16c85c65d556eb645998a16e9771579d93e5e785aa66255a72a995e52a5ca1e2a59c2d563d58e56983360d396ed583c5ee165991d574d8fa5af85865a455bb0e382bd563d60e5fb831a5e34fd72a38fd541cd58e57490725ba833e56e5eef0549a157bac69e2a05ee71b58679780ddf21175b6715187655d6ce225d658eb625966211a9835579ca2657957bb0978a81574d58e57497260c697b9636c3926a4575b07c89f55d0d742636975a1649919636c58616097755d0d74263685aa63a58870b1853e0b055af0469b65567c9fe2b554db5c9988616a989d291d58e56b8a465d483525674a4756b97251a3ca96266468b1a38a461a254cb46a815a46654970498c2a78054831e788b151ed48252594da1089479525c40e525548353f948210594c9726c11a72686ca6d15edf7b793597b8cb4e2fc5507004949f0078149522d48a527842210b9505527d48210a949d6c3c0622d79b0d544d4ae55c84225445edf4d38c864d554f353c841655c5dfb2e883622d582be0048301560d58255c842e52b552b0469c99374cdd22c654eb53a94da106955553ac41610b94e9530c08677e54b702780f5525c40a524473f525873a1cf9511525d4fe1d39571522d55653f842652454735229472525831653054730cc834a51c548b52d952a0c794897b6c3823685ed704683f17b4c6027b3cba20bf5ecb2d5839e01482bd7a9c3867a95ec741390857b0cf663c980c57afc0ca7aecf263d95eb70ea8d921575eb322e92457abcba20c15eab02780961385ea72e8809e0c15ea330183d9799de662b18abe5009e9f3ae93f1694da526e75e9b2e982fd7a5c0aa0be5e933008c497a3c8ba67a5e8b52494fe0c494bd7a1c04e03f5e8302782f979fcba20c05e7b3ae93214bacc8a32192e9279cd0e14449e32788ac62798aca1888725065c4be0655e7701f9e4579ccba60c05e6f3e8851579ac07e0b75e672b18abe3af9e633b59439788cac22b281127885e5f30283d9796cd0e795cb7a2f15e531a5871d793c0861229e4536dcdb63c15e4b08780c5791cb8a0b65e430439de178fceba50c5e3b0498ce978dc0ca78ccf223e95e2f0b69e2b2f19e274148f7d788c096061511f451918a0a7911d787cba66bd41972b08aca04980aa06549b72ef84f6190988517bc5ae16d977917ac5ee26d85e9786c2260685e1704984be0fe5e1300d82ad783c0b602a88e5782da663125e072079a99778cc0a11b851677883d977fc08677f5e0313383f977fcb8677ec4721458f820b65df72bc8afa31256ab03290063ca511344496aa1709739444c596164968941bca2e0924e8b3048c69394ce663a249ab3818bc239448bf443911240a906e22f89aa2b55df30468401711c0562d4882a1e65277193863219492755f2c49e0fe55e7072899956bd5ae0c5834656e55af579831a5f2558f56b83420ca835a56355af711834e0c795ad711dc465655def77b983e5db840a6275def77b840e108970577bd726105980577acc2a7725ddf331894e36b4fd7284891a3f55dbf61984165e55d9f0c7832a5c75d473529bcd3f5cece3f55d1f13082fd449d1ee449829e4535d0b022867973dd7125e784125cc5ce71279cbf30a83f5711c3365b858ff0e382b563ed8fa63f974616f968563fc5ba16d96b163ed8de5aa85ce5ce58d763598e26418e3e))) (q (q (ReplayFast.packedGroup 6 0x3ba9dda21d8a2e1999c7641b9d7607c825203681c61b593564f5c136704535721d814a6e49356044942a4f594124df86ba7e74e535038a0637998f640d9c1e4d993c6394941575acb022695cf7110938568fca067524d670048149239c8f235988e54a2c11231a4d4711398fd31ac0960604a4b07295a619b824203c80567cc47fb0229fed01ac06a49691423518cf22a787fa2b98a4a0408bf64a24a4b0228c691fecee63518a9e1fe8a2a7bc8ae223d92522588a9249a8a4a1b2924a68f91cd292caba47d8a4a4925a7b207881a0f18a4701b9d691fed22624592522a4876e0858a461fe5a3f0569c59085c2160879c094a2d1924a29225351cd4645054a73548ead292c25a399885629297ed351cd461899a3e49a8e02529925168fcd461b79d094a2cbc20309615351d2623ba8c6b1948df2779994526dcb062c38be91f5c0660b042f320d8bf5068c0667e4406b068925a6fe875a6fe875e21d8dd62a58d4676d9bfa3ba8aa62af896609a8c6a3b986c61b28aa621d8c7e3758a962879a7a01a91020a1928a04d87d66a69ada7bc82f11f5c1363758a1e69e8a9601a9f3e47891ce1f589b6464528b37590c280895e5351dbfa1d68dd621d9cf62a58a1e69e9db66fe875e31f806a4408ee60a1928a04d9a3e351914168fc06a4409e066b69fbe7cf4d4707681366fe875e3758a1e69e8a9601a8c7e23d8ee67cf9a3e1f586d64648d4613d91cd4a2d28a4504d4749a919235191cd76ddbfa754ceea4985cf73758a1e8009a7968fd26a47d8fc647852eb2c18b0a39f4e770698579372caa62689a7e7e99d411f5dd5203883c5068d25a6fe875a1f59bfa21d875e0684a473809269175d3866a68a95068caa608881c2073826a6fe8eea3b98a1e31f8abe25982861b186ca068813639d9ef20bc91924cc85d63728a466b69f8e2a54dcb2af89664408a966ef8b4e21c9d962a045d72878abe2599bb6207880e27d8a9636e8dee2c08e290bcc1ce09a8a1e2af8aa625985d64ba84420ac9f3e03887ba0f080b20bc89f66898dca38a45d72af89664408bde2a59d966ef85d54bac3c60ed9bb6038928539dca1e2af896639d92ea75481024648a464ccc2fa0bf80b26f852eb6a68a966e39ff539dd1027668a95068d2620738aa631f8abe2598286748814a39d8e7a1a6801e06893327bc8ce668f82b603d82fa4ba8a466fb981d68fc1ce2599ff276d8a96430881e0f15333073814a0079d024cc8bf60ad82fa29191914ccc1ce2599ff22a591026a69d514bad3324ba97411f5dbfa1d687d564cca1e2679cde1a347d76fe875e1f5528b19491b230f9916415c6ba47d47d76fe8ee641587d64a292834ae929e4a447d74798a1a1948e4e4358fb647d87d6478505721d9bfa3b98eea4158c7e2a9a026073a00273d813668f8a964409932194864e7cf92820bba0120f05a3f09e9a3d64cd93e6238d2664c5a3f6fe8ee631f8abe2599fca6ef8a827f788722da88ca07e8dee36e9a3d73dc1ce2af8aa625988767489b927f28a964309cf646c60036fe8eea2af8aa6259a001809ca1e31f8abe2a9896621d899e1a38b660a08f4675082661ff8dee36e81fa27d602330f91b1753cb66750505750f92b64f58e023998a1a5fb910a4159d4d807c132100601b1ee978d805c4225e85ffb30783fd351cbbe3514c6b7fe8b5e2a08e7a31a5fd32c28e7e7f460134409e062079d51440c81a440600f67d8a81802c6ae1b199c9801c8d22a060037f38a962d79ffa31a8c167ffc27a2a05ffb2d78c1a31a5ff72da844276586ad7fcd3860529fd20079d962c08b4e0c283b57fbc53e1d95feb2c38c697f9c47245d5fe33ba9b657f7c45e1b584017f6cdbe39f5fd71ee80e22125fd32a78abe7485bbf2c19bbd7f3dfa26de5fcb36f8e7e2c19d957f1c09603d5fc364785c25d7526738192657efc3c20bb82ea1ca593b622992e34399397eec43a6e45fb71158c757ecc9c22a05faf2b19a620468a8239b83fd7eacdc27d95fa72d68b5e2685fa32c28b1631a5f9f1db98e922fc85623f8c9622f8e8d7e6c7ba2135f970a791417e4cb620b142f70bd92f17e3cb6a0b0524f2a99a7e4935d073319d057e2d84e60584225c55f871f088f17e0caa62a05f7f63f977d7dec65252952af2a992ae69e4a4305f802921fd066290901a21f5d0742b8ab229d886a2f59d057ddca5229e82817cec3c60129d5375483c5459ca122a39165754dd5203e5ddf7778d9d668df3a617585b65c985a10799a17dcc1ae7d853bf0778fc5499ce024ef5167379916547cd2663f191f17dbc1ca7db5d8f3819d8d7dbd5a62899c1a0189f327bd9a197dac376684c09e03f5167244876e6848ad544fd13e4595f672da8ded74dc4426a8524f6a689a13a1d1f2499924e3808e663799d363a15eff18c9efd7d8d1de49391e618c951d7d7c91248850e728990e57d6cde6260513f495829e44f5f570729f3243782457d4c4fa1bf91cd7d3cbba2ef917d7d2cc8e2315f470048016) (ReplayFast.packedGroup 6 0x4949417489876e48e540f47384fa49853e713a91cd268c89a75d478f1e389a14e6ca9a2518ae1427d09e7d0918d4e5c0aa06051d74758cc624e8a5229588e227a8ead4d6c26a70650db2a690d943bc29a45050db56f8ae22518eed40fc70a69050272748a81392cfe6392501737c99993fbc2a248c4feb07282453e6cf9a5018bc24c44f9b2ef8bba4c14f132a6892a7868dfd393cdf229d8a56765878e2d688b1391cfde3da499f0e98bf5260cede26e497b3c48fe91e1c91639145f340981ae74c406b4968a9e4d68a2e21d806a71585f101ac06a4d6925a28b8a9e2b88abe03c85f2259878a56981ca2678e5a1e19d867659a1a3e6406b25e935a01a887619c898217c8c8f5699f320728056090498301a897a19c935a4968a2e2a78ae217c95a6072881e090497b21d925a2a7935a28b81f225e9f5617c497b4d6925a28b8a9e2b881f239685f349485f24d6925a769806a3bb806a3fb85f2260939a4d6925a28b8a9e2b8939625e49834d6925a17c9da601a8eee4d6925a07c8a2e323862609480be09281ae3fb8a9228189722a78ae223d806a252893a4fa898240f90164f7876e1fc87aa4f9497b281897225293ea39390da683897a1db93dd3fbc64a323c5f24d6925a769806a3bb85f24d6925a28b8a9e2b8894a49a96ee48945f301a9212379864a5038c8e2a48a064788e060789d4a39390d643b8fb63fb85f2677859647d9f521d4540f496935a4f5dda63b79261323cde6496935a2a79da63b78a2e2b888f64988e464898a2e2b888f67769ef2464924a7208c8e1c291cd391ca921db8bba391539718c939525eca062a48979389ce26730539f1109b913e6ca820479d55391ca16391448f3e6848d4d6c06a49991414d5ca2a24c8add4d4ccce23a53436a693421e64e4725e903e68390164368e454d3cc3221c534b620843a6085347287899d4d0cb5e11752cf0e98681499c29a48451d73b79515444ce223ab5073102977d394d2ce0954bd3381863a39349a72d28be5099ccea80782662a041d72c09bc1054d1125d398d216796b9039cf46686406b01a925a769875a769875e0548a9e039822207181be09a88767db8e527698eea3b98a2e2b88abe1b281d60898bd204d9f722698bdf0379c11269cdf221d8bf625480fe7d387c22f789a627d90720b08b022c28e2941cc9a611795e653686961a88d022a088ce5d04bdf7e8952a41c857627d8a6e1ab4bd337c81ae23d8876052801e7a19f627bc934d075c0e621d9f6e05486ca2a7822207181ae3948a2e7698eea3b98abe09489da07b93324f586ca37c8abe21d82b66e49d221a69f620759ef262141d72fd9f4e075415321d80e67db8df22a7822207181ae3948a2e2b89da63ba8ee61d781521b280be03c80da2549c1221b81360448c760648bd20e79f622f795e52f4c87631d81ae0ed82c66738b023379f622f48bdf30f9db52f4d93a18c91d6702939d1e9cde650a41930c287be2e988f1054ca2e09481ee7db8a9e08881c62b89da63ba8ee62af82861b2819269e81522f78bd20c283b20b1813675541931b2825207b89ee276822209a895221b8a8239e81926cd88f1064ccde6bf8ba60f040e73949da63ba8ee6039819206b81ca50387a547cdbe20c150737e88e2a371cb027fa49a7550957616c95251e9d2664d541d741c9dee45c419328b824a09081ee06480ea3a141930398a2e09281ee7c38241039ce522a78a2e2b888f67698eea3b98abe21d80e606480f203689524f5875e21d8a4a06b80f25328c7608980da6e681c637c886e68681d650587a62a041d70a1872a53281d6532887631d8df21e9c7a630f93424d1929e4d647a7553957a16c952d075c8760528c7637c9d224ba82c60ed9be21358dc61e995e65d08c3e33d93527299349064ce520399b9a07188762928a9e28b9da63ba8ee62af825207581ee0649ef22698bde63d8df247c82c66818532621cce66215a0737c82860ec872a135988721d8c76579974230f9edd269c1ee27681c60549c1226981364ba9d21064ca2e09481ee0719da63ba8ee62a78ae22af9886704895204d89ee2769d2205292ea0448192681588728b825207b81c662198f704d9cd1621ca2e09489da0719da63b998860f182c66739fd1621ca2e09481ee27b81c67698eea3b98a9e2b88abe14c8952686886e63d814a62181120ef9a1e23c486f21b9c11505ca6e50551f347c93b963dc1ee27692ea704886e2a054cb4ee942a18c9ef941bc3b26e983c5039ca2e0909d860398e876869c05394c6c63949da63b98eea41b866606b9c763a1940f4948a0637998f668390da76091914d3c87631d82b65798c3e4d3926a5329c593a1c1ae50a8a062a48e854d5d42a547864e4ca4e5328b9da62a78ee63ba906e07181be06b81f2199825271d8abe77680da1d786d64d593d621d814a6e4940e0da838602f8e5277b9db74d29c0a4d4540f7c8940e67494175ef92ea2f94e532ee8e51503df220ed99d24ba82c54d5dda6)) (q (ReplayFast.packedGroup 6 0x3b99c8a07281be72a8ede37c90d22fd8eb22a78ace2b1827a1c39de662f98aa5cc8bfa01a85923e6987e222a00d434d50a53e85c651f4e2728b9da63b9822672281ca37c81c63b78a9e72a9b1651b8e2207c8ac653d8e2660787fe1ee9cd204d99d231d8b7270e422708981ae70190d203a80de68654f72b19759437c1ee43350d301280fe08981ae28b9d927698ee6437867237c90d251bdde654242277698ee628ba0c24378df2089804a4fa80fe07b80a251b823253d42278309da628b8ac654296a607182263a689f602880fd830dcaa20795a68308df209e9de65a960c328b9caa20795a62039da63b99c0637c822608ca0c24fa94f72b18e9a27d94f61cd94f9830cac6542a0c1048c122097818551bd46e2b19d9203f822e028a0c33a689f555dcb0255d60bf0559cf182eca9e69f50df2a79caa28b95a6437881e2269f3182dcf2603460b3379937182be0ae68d871582bc1f207a871569fc1e669f60ab30888ce21c60a706f81c603c80da00a886e2198951828cd9615560070a3a005827c26a1a88e5172fc6f67d29cbe3ab609b8268a366588cf6659609b65a997a3489985082e09a4e4820a5ff609b5c7977210496fd825d9225df83165fa5fc37f08e4238e997d7f0d99a38f99815aec3460cb96e542fd6ba42f9fc15cec5c65ce609316698dd634d8d216385ba5cf58d35d385a2634608f16f90be647608b06999ca1b18579821ccb6762607b08ca079820c03679aa07f6e182ad81ec04e0e89fc581dc47632860730de9e7d067ceea067606f3ba89b973bdcee2c6504313e904181ac0b60c060670e180fd72aca2e72a6063663977e106984d817cc5e2c6605b1448fa63c29e4d815c3fa1b283fd6c9db266e5605312f8ba26bd604b2d4879d809c87a1f7877150dca2e2bb492333f88ba2484307273860a0c153f750d93fe3b38eb64fd5ce320e9ca10c1db3a0c180b227d5baf35e9bcd2e6c4ae12c8b9963bc82a80957474dd8ed64d851c322e91c11c9dce21c956b32e283125304017007801603f4b9b18183ae19ca0426eb83ae2e69bce35e9c9a138459716598ee81285c616496b1165e052165977a169973d165c5961729745814d6865a3859a5a4604b63b96ae16896d163bc5ce170859e63b5c1770592596fbc01e00580f56ebc6060eba04a19c86062e683ae1b99bae6fb88362c28bf16ebc6062e6875a1b98da66eb9bed813cd027a4604b18183ae1d58671811ccfe7a456c3811803e01196c1811d68e0109765810c60e7a9603f08c828180ec23e20e810180dc82e2fd5ebb00e9eba03260330439b9e0588f3a3e34f7f3df8f9280bc2da00283d980accc67179db9809cb522fc484328c9b5e00a80de210601f3ba9515804c0962e05d930929d9209050d32b18e224345b6f1069b6d77fc5fa15b4fef4808fee45656b777f91295a5e0125ad969616597495adc5c216496b5804d77e5b5859e63c600358287e66575ff70118f5e3fe909630f87717fcc86a23c450b472850a46e5fef0088026062522334e87ea48859bf3438d2666f53ff50d93fe3ae93ed50dcebe3b48ed650d5feb62a859661f5fdf3b3932978cde320345ebb7ae90956b6dada0b08b562125fd304984017f2c3c60ed809e0c25fbf0149b050a2c1260fc425b3708571078c25a07882897e9cb222e187ea3488bc57e8cb2a4179f9f1dc9f873fe8f717bdcb463fe9ef509bc11203d802a31a826e06a5f7330b83fd637df725d198ee16a98dd7dcdf725de85866475f7316085925d75f633b99bf971dc66671d5f5b0979d3a0a55f5723888ea1f081817d4c08611c82d95a2d68a169975d7d2cc2e0fd5f433848eca43f5f23259896a37e45f7381864217d5eff1bd8e221008c2e3ab5efb39c8ead781c6027815ef706d87757b7c7e61dc5e1b1a58ce9111c4467e45e0713483660be56bf08e86755aed6ba5af85c65a25dc730c83f905fc17e7605d0b742867576dc9027d249ab28589a9237ca7a23755632809561761ca327bd41f709b81f56d4cc328075b4f18484ba1a59b4e6d4840173acac273a4e5f2818e5d1e3d2aa1e382c5760c85e7e150272b0885e24b902637f5c832849c81752cbd67525d5f017939d752cbca2c65d333319c79730d98a612841262a54a735f94a572ec85e23a5ca73799d8d720ca8a7d653af37993ad0bac2ea7c95c7b2179dc5716cac271e594364899421079831715c15a4924a432288892238417305c8a41714d6aa1dc5c4b2f18772702cffa422492721789267625aff2c688527144787379878569fc9da07b9c4922fca8e22f4fd73798fd569ec1ca0905a1f70d9c2925fc9ca7574217085897d194c6521939279681ce5204b83f91e4ca26761899a1e48029677cfde3df4e573808e55019c0660ad59c741690b164eca063799efd63dce0272e99c5621c32679d57437cf9a7d5bbc0667e347f31ea88fa1fc45f707885f555ecb5e2d69c2d55dcb0e31b552f3638ef9549c09600a50db28b90d9536c4860f754cb) (ReplayFast.packedGroup 6 0x821c4d68335feb3049fe980ec86a8215b5b0eba0392cfcb3e6d65ed30e09ed16ddcdba6dd5e1b1329e19237ca6a237611b014a119771c44e636445b1169c414d3c1324d35af704c9dc52a8c4be6bd8b0e78547932a88791099cc2a099478f2a8878d729ca067294653192865179ec0461de5b034a3830a02c9b01033c21a0335e3b2aa8aa61e850eb2d190ea4255e1f0279e69768c71a84487293eac0626c388aa3ea9da1136c4da7875a3b2ce82ad5d7c46a0439ea15d4d7625d48e365d75a1723f924544eda3a44e40ef0ec83b603b8be55fccf6259fcb3a78456372cd9a161de40eb28c80ea09150fb43e97f211e963543ec47611c967d41ade7a4654f831339e393a3cfa21444ad71448f820b549b33258e8d26bc8fe2a389ae26c8ad641a90f943fce022848e663ae90fd603d84660384225c3580360e980210897014f6ca224f654f728c94f57efd84e62b841266358fb1a393862a5568b1368189574d5d263e858e16896895ced8de7ef973a6345fbf63785b263456132aa88b11c7c26a1c7499b2898999583c0c258455d363e960e5745e630e79fbd699cc022ce8c466999e1132acc1e7854ca73298afa32a5403798940184ac4a66bd61273f78f913cfcc023cf61231fa80d12c9cb261f99b59847c43656e611b0e59f8d845c89a51b61131b891cd843c4526364d672a7a01d1fcc9ce68247ab0448d662e045d31ea85d21fc53833ae9381842c75a7694aaf2ab82c1841d59a0c996e5840c33a5f05dd30ec9dd20f151d72a0888a7484e5f3b791d5381cde6381863239760ff28b8eea68260fb12d8555521dcca4d74de36e19e11376cde2376948583dca9a56f542f50b92a9035ca021db88fa1ea80d583cc49a0a260ef469891246860eb20d895d839c1ee0945f271f09f25838da6642555eb25c8df14abc03a4ab55c332c8c35561d5ea570848656160df5ae95b5836d7b6592847e5ff60d725b896629c8fcd834c4d67a660cf1809e99832c04e07460c724d9d89830cb4e37aa0bb2c48bf1829dda619e5f5b0979f5a016828180bc8f6803ca9e2ba60076fe80897facb4a3528c6d7c2df56063510322691017b7cb527505e6b12a9e7178bc21a00c80cd78ac9f618391f176dcb8676d5ddb2de8bc64219ae6120905d76dcbc678999b93cfccfe2e288ba0588ca23f78f3d6dcc0626dc9d2176ad04e3285d933658ef974fc33674f5d576b98f2a79a86460335d3f2e187e600e8b367e8905e30f9e296d6c0426d65c8b01f8b860cd82dd08bc09a08b80f5713c31e2e1808678b5c0312a83016ffc81e69fd46e03e5a3f0de9c4d685cffe31059f74018f2a033575b769895d5ccd08a4249ef63c980cd56ec05256e56a70159da1547dbbe31e546f7cc879550ac4a64e554232d187764f5ddaa42553cf01280f94eec1fe27d53ab7008bf14dccaa607283d109bc096012826d22fceca22f4c2730988714d7dda60898eed4b6dd5609452d32358ce54abcb2a7b752032e28c0a120a02d467dae66a399ba2be9b95277c9de27189ee27497be0ea88122fb503f60f97da11f96693f4d99661384825fa4f471928e023af8fd1396c0f26854e4b02a84be0be497b3b393f924fc1ee74f48cb6988c1e6ee83fd1e1cdd64399de517ccc066c9422717c923a3d182261399da63b78ac6051864a72a893e7698eb2498922646c88ca2ee86be7798e4917ccac62329caa17c89327698eb22b3806a3b78a2e2a78eb239692d24b687864b845f37698eb22b3806a21d8f4608984e63b98ede72a895246785f2176863a381903e7c292024b694221c0871268d93ce4dc814e1ac897a76d520306b8eb2547503f381863a17688762548eb21e99f0a06b942a2a49a3d17cdda63ac8ace01a8ede17c93ba1c392e117cd2527698ede3b98226467887672a89523ac8ace01a8a062a48de640f871268d870e4d7814e4ea9f0a17c9db540fd03e4b1519f7698eb22b3806a07a916940fddda40f42270898f477698ee64844e5b2b1825e07a829605b8e96801817a25b9c1200a804a09142270899da63b78f463969da63ac8ace46c90d345a909f01a814648e4f471c4940d396c22614193d52fed09e467917a140920d089cac62329de608948cb2a79caa28b95a607290e63d192ae2269d4e36fa0ba396422728b8df2232822609e9bfe434422728b8df22329da62a798aa54282263b79caa2b19c0607181be2fe8a8269fa0a60944bfb62399f62fe48cb28b9da63b9822637c8a9e19a90d25429caa70181c606f822a2b18e9e3a68e9627d99d22a0888a23288724d38b062c38b1600a857602d80ae68984e282b50d309a826209e856e7fa96a525ec97a1d44f9b454806a4804e2704a8189164cde64b642270899da63b98a2e2a78ac672281c616486720948e9669f4bfb160987d164ca2e7698ee60899c8a06f81c616482b62fe9ada04d9b5d2fedda63b98a2e0899c8a07185920ad81ca37c81be3b79caa04d802a05189521f0946e53d45937698e2628b8226)))) (q (q (q (ReplayFast.packedGroup 6 0x213db5e21348c322e848a7a7486b43098f90faccb60fa8869215c8562304623646982212196590bbdbfa494420708182ee18848c323e88c14c9c4c233b49af2149ced22fcc9626b88bd4c3ddf277e4fe34da93a20b3930d26cd3b64c982ce4de47531d48fe226c59470078309537ca9a5374fcb27d9be281a4bef2d48bed1a2cfb63f28689641ccc671f58e32c08bda7f2499759289965ff54e75399649624c88a2278a81600d70a11749030d1971d1a2c5ea119868909cc27205e8029231c902231579f0c4976921ac86a30d57877cb83fd3b0d916109974d17bcec217b574b315a05d5b6d52a41c45b316c997264a85aa16b97865bb96d9389d34e78748db02b89d22a088da38953d74f59e795c8c576165570b0179b05591d60a5df834e660539360096461059391591d6465da458f16398e25d285ba64156f72c2a0b9163c58e5d885a2651569f00d8f1701f8b863c54f4b5a7859e3d2569f5a8840a5a7569b105842217096995bcc9c62728bb1577d84611e963d56ad5aa5779ea65bc98920c497cd5bcc31684055ab5d897360d4832256a9ea65bc55df5bd95ee0ce95dd5bdc34676b4af32bc8af63285647600840e5c8539360e840a62650737e2939241c98ad4e4d6461039735082c20a4e496f6103842a5c256f75ca841e5bd5393082939210b979d867c39a6a4619b04683fd5b8c11a81556df5b796e210396e55ead7aa5eb840a5ed57ab10884165ea619711c97ad864c0527e455d3016805e5745c2f014836a0ad542f50b9c2d863d7be2fc618b7dc8a81861c3525d561830db9a9185fc0520ad617b85b917185ddbe26f4530b4ca8bba4c2616773389514cbe1664cb61736fe9da6074616f14f91916c8cb126c8616b463891a46061673ad93297f7dfde4c8616329d8ea623c615f3bb8ae9609ca563ab458f161858e5e9534760b983238d982543dca9643d93455add6b685782a60a69161857d20a0a79151821c4ce02588d649e5e9333d9e91745ccf6745527b0498189195e0861959279821c65619192f53dbc0c63db9e75374cb2e0d382ad0a4de1a37440a702982917b1ced24d85e5f0db84d93c0c41211a8f025d75dfb117820a46c5d272e19b2539dc5be39d9739538d4e256d557b55e8d9e2d48b4e70b5b0300680fd6badec63275ac36f89b01538d4e25f6568367997e953bc47e12197e1539d7b612298a5538c34e5b954df24a885e74954d713182893bdcda23bd54d312f8289533c96a25b869617e857d0b5c4760b554c711e851552cd48e0d0954151dc32a856546b0d9a085517cc1273c544318084d27a5529b0da9bd10b5cb8a0b549e70d589e549fc46e79745c740090a64249df62f1421b7028bc5033d4d629c8a6e25a896e08686ae15d85da18485fa52c80ce53194d21cc832217194763bf94e610a927e798a13e538945e3498b8611c8ad549fc5c651d805e534896625b825207485ae51a425327689be094421b25a896e15e94ce53585c651d8966086424f0e69b05086c59a5a094ed033c5c651d844e17194760869aea85794421719476086938651a80320c383620e2839252c94d2538807e2e1824e53787e60338f1a6b982de17685de6b094cd093c5c64309475086c5c651d94ee086824e0e2839249f94d1093c5c60199475086c5c651d821a534838a0939a92538424f51a85c651d821a534838a69a94de25da15e27689be09189d226fa15e2ed884a51094de1f989660849299086e15e51a85c651d89da26f8626093821a0e4927f38f94e1086e15e510821a17194762599a6a537897649f832e0d794b253884a277e615f171947663f85c61139475856cb867d461572cb831e2e18bc5758ca72758615314882a6034614f3578ab5621c47662145c785385c653560cb08ca0c97e8c7e67e8614f53b896637c4ce33558c12338614b20d9f0d851c7023bc614301d80c97c8cb4e7c8613f012896e549c1125496093824949a1079475824c42e10594e57ecc9be7ec5f830c69e9d248c87a2485e9f2e29e4e669d9de32858df7938f7a3ce8161634cb7a00d834e1fa87cf1f382ad5fdcb022c18cdd5b4c9667e054035fd99b60cd961942fd40242f9e9d5a4d216246921d2b0c9ea3aa88e1236cac227488da2a050bf3af940116cd92a65c85b266947171c591121c84f4f1658f4e16fd0be5a485be5a385ba5b4573b5ce98d263747a71e98ed24fa573b82497395a4d0be16f85aa16c969184ecb8a82059f367c87157bad09668e9951787c6a27ba50330dd9e1d248e0261f79a7640c8921630c7da43a58bb84e98ba34798c184eccfa34198b5715dc5647361371f9877584ccd7a7ed568b04488d602a9689744cb222de907a7448bc584bcd6e2ad430727c830580cc48680c51c311e91c17e8c03a7e85ff72d19ff57bdc03e7bd50eb01190e9035ca9203555c339b95c10bac0da0ba5423011942172fce2272f60272cda0256dbcb3a6db50f33b190f166fcd3666f5e7b2d19e795d7c4125d760cf1d6a005) (ReplayFast.packedGroup 6 0x8538cf222d999630080825fa836e0b0408362199de809407b582998e869977e00d8b3a01e98ae0cf842659f8f663da8f2641480821f1a14259e88026608d26796a15666597ea13699e618083c5200c036109833e59f8f663c987c62ce880265c8d3203482a670f480300d84260cf967e3d98f261f1a14259e8ace85399963409a65020d60a663977e869807a62b84260cf967e3d78fa23da90523d98f262ce80362b3808220099823498b52800a142796a15659e99965a297e92d4d98e5df98ae109833e59f8f5a6a380622d4984e117975e74e96792d4c0621e58aa6046956a55c895e2538d9e2338cce7878ce9208c21e0344803869977e62b833e663842659f8f663c98f5e3e880822b38802613895e33c8d5e665846e145480362b84260cf967e3d78fa23d69ae62ce80368698ace2578cf2357999662197ea531967a81483820c1df1e70f408362b998e65c8d32882a15101ed77e582998e0c1841a613807a591831a0d197ea64884927b4407b663977e0c1841a613811a10197ca6658b3a5828ace01e87c602099727ee805a01896d66578802660949e5cc807659e96961269cd5200dfba018995e1f1811a5f29996364880a25588b62009af67b5855623c86ce7d148033008462126849259e97ea7e09e4e7fd8f71020c7c6106984e04684065f299962ce803623d808259e99fe01d88ba0328f1a3ca9ae64149e4e52797ea660837a4c6408304697ca6e2849a30c9d8a1ea407b663811a5f299963008b3a00d8ace559956e20099727ee895e253805a0188cf236488b65b5995e66088221f98b7a421908a5cc8afe4138ffa01e808232685ce1dd8e0a398859e27f8db5200c11a5f2880265780627ee480388299966638cfe23d887a7a3930650190063668f2a7ee8b7e01696d50c1d77e2ce960a00d8ace20099720c1967e2d48f663da91020188f263c390526609fba6139c021f1949e665a12e8509679700d9722b3895e33c99ed0c1d77e582956a55c830e591831a0d18d925fa9922255895e2e8a0360c187b227d860e1289331527ccf67954b7f0de83a65fa992201f9e2d2d4d95e65c8ace5828b3a4258f6a414882225787c6508959e41889fe559956e2d499827ae807a01d808259e904684b8b7e6658cf62f14b537ae807601fa201208ccf23648d6e66099961f99e55200d77e582956a55c88f688b995e0189c020c396460c683467b78b5220888025fa99227c68ba20c1978e1838bea4cc91f214b949d700c8f62ce960a00d967e3d98f6a3c9905288c8b022d48b66660999a1fa8d225178bc638f80ca5fa8b7a6488072665a1be7006233018960a75087a21f18a22032807201d807e59e97ea42e84a67038b8188bd77e2ce960a1f7887a7a390ea400830e591831a0d190a65fa99228118ba26658d6212a9ece17f9bca58e4af7778999688a85163e98f9e4239a8e0f68af62be8bc588ac46a119967a5fa836a136622710190c1888cb6211495b9887c40663f621b3548ab5885e12e40c967a5fa831e4678f5a4255f931019f917d7c7da1dc551b0148096546839e03f491f247891a7d762131018c75247d2362479215881d9726638dae21ea205883cb5e750620b1fa87de660a2077b7995d31ccc723079071880d67a42e97e968fd60a5df96460c68b4a68f97e987fc31e66061fb1f183aa0dd881e66097ea65c8d2285561f755a957287a9fbd87cd982800917d142d1921cb84f214261ef044967987ac11a09561e75fa8c027a761e38018765871c38e0e4a1c52e4c7c625340932e480920b661df51d97e9245c91649561db6b99ac5875c40605261d30129fc5873ccc68588ead872c40615761c78009981870cc2e7f4491748c89165a461bf0c383a60e8838a0dc9982582977e5fa8b2e78487ae855525f25d995d47bd25e47b93be47651bb46f80c245d515345491ba056920586ec53619c61af86b92dd86dd562494513301a91315a0c46611a846e5a061b304d840186bc06a48c61ab43b9169336cb0633661a74969bfa7339d76532995d868c45e7809b1b6d49b19808d9225dfa0960d19032582543350ca0225065bab2c29ba984dcc2e39f6117218a055840d2b630f92a14f8d77216198e5321d3fa30f93e1231cc8623160d745e80c247f60bb3ba9bf982ac3125df60830ac98e15a0d9965a0967981dc36e368606b302807e2e28482817c2da6778c9d816ce3e6275c9f3b494311a2c68a43545eb0b385e9607d81e2f94fe75fd94dd2f4c63a3f98bd113ec4fa72790f1123c4fa43c8c8a1235d1333d9d1180ec0628454f3f1228f3d809cb8a81d5fa70c6a081547ca6a5475e932c89e91248c03a2485f8b2caa1354decd0a4de5f2f293a0d50c1c9da0c1545f0cd9fa5374c0363744d4f353945d7a3c03a8095e0702a9e05440c0624405ddb24da039237ca5e2375daf12d9c71745c13631d4f3f0218f3d5ccc03e5cc5cef0cd9dd9713c472816551f294a0a94edcb2e71353a32d6951d4dec4867a3536b2de9d15)) (q (ReplayFast.packedGroup 6 0xc1cefe0c144cf00e8b2a8508e927964307582956a55c8306133862e21180626c38b5e3ea8aa61ed87b21ee9a1a6b28b1a31e81366d7974236f869118bd98262b960a65c977e00d8d3a0cf8b2e1fa8f165fa891e45f921636a83c623f921a333952a46f984e1809681133d8ae5df8b4a133862e2d288023a299722008b4a55a95726658d1a5019d8a2948a7a6b348031f1833e00d8cf23528be26659172112984e11b9de2145800a78d44cf2d298ae65c977e2479ede8828d4a6579996133862f1019a5e41c44cf2d1833e7849eba4688f5a002844a6a3927e613430758298ae5df8ace0c1998213387c618b8dd210190726e4811a54a9ffa006805a5b59696173999a1bb9b8d18bcb2e0cf80363d98f6a3c990528509e5a59ea21a66544cf5df8b2e58298ae0cf80362578d52665a20e657a002796908642290926b98f5e3c99096850840641c967a32a98865fa43075df98ae2d28d760c1840631c4307440995e2d18ace35d895e1f188f60cf803630e9e1250890ea3d68f662a2959e6b99a8e3c99066850901a59e8882886885a665927e621984e5fa84be54a407b869807a0c18d46012998e55a95725df862e0c384ce660834a0c799225fa822e751809e08c823e47c85fe5a544cf2b3977e13399720c3804a7ee984e1068b3a301956a711995e011887a20087c620e877240090a68118c4a665890e808922e08b9cae6dd999a4f69de5200dc46657887a0129fba6138c062479f1233c8d6259e8c4a6949995133c30e012956a55c84ce660834a0c799225fa822e751809e08f80fe47c880e183c60e27d462f663804a7ee984e1068b3a2b38b5265c88026608d222df87c618ba16a36690325faa156422905a67b462f2d499720129fba613841a1f18afa6578c060e8837687e80f264897ea421908a2e19ae63d78af668e913a000862e0b74b7f6609972663804a7ee984e301a0ee24785423669f1240c8b7e59e48030eaa16a33c88012d4c04a7ee984e1068b3a30184ce6608b521f1881e657a2164259996314cf6a414949d2d4c4ce660804a7ee984e2578d6e6658b7a2bd9f1203f967a0279b265fa4af70129fba613837615097ea0529b2687b44cf364a0e90c1c07a012a1a662b8306133830e79899820ca83565fa9922027a11a66680f6439823229196d64979251010c77201096d5233c22e03f880e20c9e29133d98e62b8ace133997234c804a4e7984e7ef8c0623387c62bd998236b8b22382a16a0da97e92bdd9726639c460e7995e21e9181233cace13399722478dae881839e46044cf62b804a663939e6139fbe13387c620d9306660967a349810e2bd44cf012939e61398ae663895e25388b6546967a133975e6608d9e3e28cbe3338f0a4a6a1dd133ccf20e79eca8528d5e110809e6658fd2879430762b807a55a95725df83060c3833a0d0831264899825fa809e7a9a0421829ce27c3430766398ae5df842601ea1a60c187c6233997234c8afa6579c4636b91ae663977e62b84260c187c665c8afa6579c4636b8ace85a80f244e80e26608d3211784ce59e9dc250197ea67f8ba6130830a30a9bde1bd9e01133d8ae10999722be995e711998234c8b5266584ce3e0928a1b382a64834b531099d112bec87a43a48cf1f184262ce881e20d995e66090963498f6a3c390522f18afa311430766398ae5df84260c1997234c880236b891d200cb3a711995e425887a1dbcf6a3c38c510c1d98e62b977e109804a2b3895e25388b62008b52367967a33383066e49d02613946e569846a657933e4cd876e4ce43072b3895e253998e01298ae5df88b62008d9e32d88ce32f8cce2d48cf255c845e780826a0c1995e1e59cde5b486aa58e430759e998266398ae5df84262ce80464258f5a6b994765fa9bd20df8305200ccf21099c46357995e66590963008f5a413a0265fa809e819407b01e805e200844e58b97cb0c382b558bd60a6639dc6660844e0179fba052984e0448c0659e962e6ac97ea11f9d3e5ccd0c2657562f45c83622dfdd265fa480301e805e582a1a662b88020c3835a6c19981200c05e20084066e49fbd202c4066cb480362b960a6638ace20099823498b7e65c8dae20288462918a22703940768592352dfd98e6608b2262b8d262df87c64c1967a7708f025fa984e04684426969996796931b6cc94c54c1d98e6608b2262b8d26017811205284426138c0638297ea5a299963679e5a2de846e255908622d9da9382c4662e18bc64148f7d2dfd8ae6638b7e2d4d62e257480362b960a6638b56200997234c880a2d4967a3c09d366134b53044998e62b997234c805e0528442613926265c98ae3698be279791825fa88fe11991863339175202da9a882995e21e9215200d8ae017960a2b39102657803a20087c6202967a8508f1a6a3975e2d4480b2b3960a200882e20287c6440995e00e805e853999636d97ea0db9ad936dc07e6f99885200c8022dfd67a017895e33c8f022d4d39e61348032d5805e257894e) (ReplayFast.packedGroup 6 0x30288aa116995e0c3836a1f68b2a38297e9111c2d601083da01484450b5c2d265c804262b807a21d977e0b599820d0830722a98c265742d75df82d265c98ae6658d1a0b5967a0c196b25fa43070b4997262b977e0b5967a6658d1a0f68ba27a983866f483061ee833a130c602648430701086ee6d142d762b999601083da01e88760b597ea0c488aa0c1995e61390ea1f187b50c1c4c654a42d701083da01e956a55c83867a98ba22d2804a0449f1207e881220e8bea27d8c563869d490b4caf601040930e1a051010c04265c998e28099822c898ae34980920f6807a21d82d20b597ea0ca8b8613788820c1967a6b4984d0b5d98e62b836a1368ba659e9bd2130984e7ef876d0b4ca02010997262b998e6608d2602483da01e999630082d21019fbe70b97ea0ca84761a4967a2aa84c687d42d366380422808dae62b998234982d1010ca0202483da01e998e6608876227889a22280420b584df10184de7ef42d72c898ae34988760b597ea0ca8b860c1984e135c44213742d70da8ba6023c4d66f44043657998e66098ae3498052559956e6658d9e30080425fa808e1019fbe87d82d60e582b50b5c11a66598ae5fa8476660832a55a957264884c659e9e9e7879fc222d83fe73d815663e9271023c4760ca8b7a3008b22349936a7a487e21f2909a6b9904e2bf82d60b68c9e3838e62023900a5fb4043014998e62b809e0da80fe03d87c60108b5310182b5010cb224da9e920d590a26489a7608c8041280c0921fdde620f645e702580fd0c1cc061199dd63df40935df83060248dae66398ae65c8d3210982d10c1d98e62b809265c8d3201e977e1098b3a21d85e65fa83121fd9996220967a0c1984e3018466312909a4289a8e3d89ea20019a390c1c306525488334c847253085166be9df51fdc3121098b3a811847642690a26b98f62791800268e45e766398ae024997234c977e1098b3a0f6807a21d8ba20e19bd217984da130967a613876f3019a565d745e766398ae024997234c977e1098da60b4c07a05191ad024d98e62b977e1098b3a0f6807a21d889a6578046024998234983421db9a39024d77e011998e62b84262ce8bb617197ea0c49a3a43a93d63d68f6a2809ae63c3a04e6658092220984d024c8f602f956655b811a821967a11c80867d480920b48b8e1fd900e41185e678698f1171c09e0e1a1490f6c5c63bf83d92bdc8a201e45c766383da58298ae17184067ef8b5265c8af677a9bea11897ea6cb99824179e265174af766590c22bd4b53582807a21d889a6578af66659dea6fa84625fa9fa26cb99812bdd95e2cd960a01e88766cb99820d68ab7800891b4ab9c0a52745c766398ae171997234c830646b8dae6cb83d9171d98e0f6960a62b807a21d889a6578b360c19b2e6608d260d6a00217192ad220cc062cd8f6a3c38c4d18bc36e5c243db582807a0f698ae5df833e00d887622888aa65c995e2d187de43a877210190724018f2a85080ca59e807e32a97e90f6c07a21d98ae663977e2ce842658280360cf9a3a3da8f0e81399963d78fa20f6997234c8c4a1458c06118984e0519de90f6c07a21d98ae663977e2ce842658280360cf9a3a3da8f0e81399963d69a8e0c183da59e975e61384df1329de90f6d77e62b8426525968a61397ea11984de4664307051807b869807a0c183da18ba2225df462f0f684560c1804a052888266081127ee984e18b891a3559fb5246cb2e65c967a6658d0a22e8c0a12199ea42d90b24238f866e782aa2de9e9e2f197ea1f18376005488335e9d1518bc3da0c1804a18b43db3bf83d9216c8b62e447bb62b984e41c9e410f6c3060f6997201287ba6e4814a41c8112047a0ee46988fe24691aa73e91ad1eec3060f699725df98ae0128406112813661387ba6608d3a0d08b2e22087c6216995e6c38b5e78e8af62ad97e92bdc34211982ad2adc09e6869f3e0a042af2cb8b8685590864229ae63d782da00082ad216d8ae011885a119968270f97ea1809f1d220c3425a9995e1f6941650847bb112984e1019c4665787ba6658d4a220830e747488324787c6711995e43aa16a246838621684665fa47bb012956a55c8d1a11b87ba204883a216830e0ce831264897ea810822e27d485b59388033d79e6d1eec04a1ed830e0c480fe02797e91edd64e3d69ae66a392026e797ea59e83867c443db5df98ae0128ace0f69b9261387ba6658d5231d43db2b387b6660834223d8c3a101844a61387ba6658d522ad895e59e87c6207846a043995e593942243a8f5a2a2959e6a390660f6901a30388811eec7b66608b2e0d087ba1f1881e796995e4228f5e59347bb11b87b66608d0e0d0894e5a988b665799ea391964d1edcd7683a43073bf83051a4c8ba7a7462f1158d8674581490c1d77e1a499822cb964618b99725828306115956a55c87b621180622d79e3a7488c1631e47b71fa8ace247969235599962de8bc64248f26034917e15282a647f469384c830518bc3063619fb5))) (q (q (ReplayFast.packedGroup 6 0x12a8ba63388cde21782d278383020c283721bd992216e85b6161999a5b590aa63c42d32bd81b3023804201e998e06c99820b4977e017844e5f282d25df844e1db98fe582476f0b4977e11388761db97ea1ed87ba65c47b70c1984e21d889a6579fa211f87b659e47bb517908a3fe92ae5cc47b712d8d6e76b92d21ba85551dbc0be12a8ba60d8830269a8072657a0024ab803a5aa42d30c1984e301887610682d258290325fa831e40c97ea2e18306613841a3018b226c9967a12d80962e088d665c8d22312909a4289ae63d89a3a000803e73696d618ca07a64842d32c888763748f663da90023c392ae312995e348889a65c41b3023804201e82d25fa8b96358998e21d9dc65df83066138c06106876e0c3a0220c6960a1ee967a021810e6e58f8a06c87b665741b301181b11eecd626da476f771977e0c1984e1068b3a2e58d621db967a4678f5a59f9096582995e0ea87b720a8bed1dbddc65df8d6212d87b6648869258283aa1db469300d9e123d98f261a447b70e9876f85e85591a4c07e79243071278c2a0b542d30238042358807a12a837a0518551023c04201e999602382d2888960a0c199821a497ea0cd8b7a582887622888aa65c995e8008d0a2ca821b08692ad1a4c04202382d2157c3621164307010808e84382d3023999601e977e0b499820c197ea22888aa0f69972657900234287da424a1550f6cb2e21d88a222a997265780467d7430766582d26608b7a5df8b2e023804201e88760c1984e22888aa65c995e34280461f687723fd900241390924de8bc659e83da5914307157808d0b4d77e0b4808e665804201e887635e8b4a6e897ea0c18fd222888aa65c995e1a4960a27783aa37f84d6154a09612b967a22e91851a4cb46011831a01f87de7e79e45157c0421249529135c7561574307010808e35e82d23079c3106cda7679e800e25c819a06ca0ca5b542d30238456010408f010807a663808e10182d20c1984e1069f7d0c1caaa101811a55a957212582550b4c08e1019996663804201e887658282d20c1984e0179dc66608b2233d86925f284d51a4ddc66609a6a226836265c97ea130c7ea73b4307582998e300804201e88766a197ea13099822c88cf60cd84d655a95720c144c363680410b4d60a0238406665998e300804201e887655a95725df8b3a106984e13097ea0c682d26608cf61358307226830665c88c259e42d36658b8a0c6998e023841a6138406300807a0b4967a1229e4e3dc876e657889a65c8cfe1a4476f3fe998e2ce8c0221d9e7a41289723778db24af99990b4c04201e957255a83061269af60b496110c1c49a04683050b4c49a0b444c3663808e5df841a613811a2ce960a1019996010807a21d956a55c849213099825918306135d60a2ad995d130c08e101998e106984e046804212483fa2c38b06665807a55a957242e837a59e8bea3649972248995e0c1c8a6095408f665998e300804201e887602399822de8cf67a4909a4289a8e4139a760c184c258284d61db984e3f49b9e328967a22d809612b8b811dbc38e84784362da8b6e666995e6c280665b544d7014838e55a95726a1809e6139b9e59ea12a1299fc603f9e8207c8a326f844c30c1999601e88767a490a269d908e4269ae6010956a55c92ae65784c25fa8336517905e79399721188fd259e888622584367878289130c0420d8844e69a4307665807a21d9e924288f624269a8e6b980425df8dd258283066139b9e59e83da5fa831e48043db12983760258b822499f110c1c07a21d9e924288f625df8dd2582908e4269ae633d83065fa831e8559a3a79390961f1803e59e995e04696d60259c1274b43075df8dd258280420dd84926f582d710e9dc9023c08e7718041023d98e665804201e808e58283aa5df8b3a30088760b5984e0c1967a6e78f923c3a046312997233c82f10c1cb3a0259f1285287c620a9972657a0460118ffe1dc42d75df8b3a300887655a957210e811a2aa8256118849a124967a5fa8b8a0b5997233fa04622e9daa42642d70ea8d920bc408f5df8b3a665804201e808e61382d65fa8fd201f831a2e28de20b642d721d90ba59e9b9e3e48f0e6db408f2ce804201e887655a957210e808e5fa831a7848f5a3da9ae63c39e76793a046118967a65c82d36bd828a2279e1d023c04210e837a12491727b3834613040430b499720c1998202382d601083da01e98ae34e887622a845a657830e0da8b2a1f697ea1358b866138bc688a84df421908a6b98ffa0b680021dc43071fd808f0b582d265c804262b807a5df808e6608d3a0c1840641c9bea52588aa54a97ea59e995e11884471f693b50c1d77e62b808e66083420b49972010807a21d8305023d77e01082d602384067fa408f01e83da01082d662b808e5fa83123528b9621d88aa65790ea1f189a5023cb960e1808d0b5c0420f6807a0b58406864956a55c907222b88927879b450b5c2d265c98ae6658d1a01083da01e82d61fd9982111984e) (ReplayFast.packedGroup 6 0x1edc04201e812212a91b201f8aa230e98863de8f2624884263008af65da88c222d87b65894923659977200d80ca20bc7c61f79ede65447b720b9df912ac07e10184aa626971e628803659f8f664008f267a398967b787c603244ab01f8aa20bd998665a977600d967e3d990023c99e8e03299561f19edd0bdd88611da1d9048c07a77e8122626971e62898a65ed84aa10184b659282f6248989512ad8a66268cfe6994123010807a77e812246c87ba12d8aa23699dfa0bd8bea1ed42f70189b91048c0422a8807a369840604889a612a99865dd8bea0bd44ab101804201e8aa236984aa2fac38246344ab0108aa201e8da677e8ab612a82f67b7996659b99fe7ac4ab7589845b11e83db12e91c90bdcaa200d84aa2ce967e7b78f661f18f2685083d9048c4060108aa277e812266197765f88b3a00da05270f83821164123010807a3699dfa1018aa202096e669997dd020c11a12f80aa6e981827bf86da80393f501ec04277e811a01e80825c794fe62894fa6298c0233e8ab6048964a1229f8222d934e30385ce16798aa6af9879048d4fa53f9dfa04684c66e49ed60959f461c08a9e1b390bd020c12201e910201082f62a880822fa4c3b66184265dd40832a891020bd918e77e811a33c808222d882f13187a9048c07a01f804277e811a2ad91b2522882e5c798a253e98a600d8cfa30081225929e4e1229f823de88b63c9934e0318212303d6a209e827e787a189048c82e62898a63008cfa53e91b25229dfa0469b9204884c67b582567d186ce1c08a9e4fd41236e4805a00498a62f8812222d893a30384627b59f461b3870242f4c0f2e299a679d48532149f7120bcaa220b8beb0b28bea59b90fa6618b8e7934bef639859e5b24beb46c84265dd988611d8b8f6b98f9e1d3851d20bddfa0469b92004805a02088b60488be220b9a0a255408346c9dfa2bd99860208bfe13183f92bdc4265dd8c02020412325381227014ab744084060bd971e62898a600d9eea2ce8cfa280cf6a3c387e10bdc4062808d2e10182f6280d9865dc988600d9b867ba42f710182f65d997762cd8c0262187cb3dc905a31142f7101852101ec04201e82f61f298a26298cfa4ca47cb0108aa20bd807a4ca42f701082f646c87ba4409dfa0e084b61ed8af65c747b72a887ca5d99776589974e00e87b51f2d1b228087f512dc11a02a84b51eec7ca5b944b753484be6c786f206042f701e82f6101804212d971e62898a633e9a6512dcaa246342f710182f612d97b65f797e234089a512dd1020e084b65c797725dd8d021ee44b7440804200d9eea3da8f0e2ad84ab2a8803612d8b4612a83db0f696590bdc07a0109dfa04682f65c797725dd96e6340838212f80aa6e9974e06087461b6920d0bdc40601e804200d82f65ed97de5f88d022ce8b4b1d39c3d0bdd10210180367ba8f6a3c3804277e811a0e084be02a9ba606086da0bd8ab762598a26298b4633e87e10bdc0420bd8aa334b8d1666142f710180420bd81b264542f7699991a06cc7464fe407b0109dfa06c8ab65c797765b9807a2a8962611e84ba2e89ece0c09ed66ae80220bd407b440976600e97765c78cf277e807a0e096265d387b701d87b52adc1b246c8cf277e87ca2d28b8e12e8ab62e4ded26204b8f01091b277e8aa21fd8a022dfc4ba7b44b4b01091b233c9dfa0e0807a1fd8a022bdd8822adc5866d39879280c07600d91b2109991666187b71d1847a1ed851d1fdd64a109966d1f2d7b610997dd01edb9204684be6c787aa01e9f4506cccf2010840606c87ca1fd89a5277d662592967259b8b4681349a75ed96e65f797e258c889759f88876bc94c51fdddfa12e87f65c79776589882b11e91751fdc40633c80427b4910212d8b464258f6a3c3876e12a87e36289b4a62947cb1019dfa81487c906cc40633c804206c87cb5ed96e65f7852359f8f5e3e884531d3852106cc40633c9102010838206c84521eed71e5d997765d3962600e94c601d87b73e98f2279244531018cf211484b51dbd672699966d12dc036654990a6258b3a0f6445310190963d98f262d1803633c845201d80c612a821e62044ab4258f5e3e88b4600d94c670f845b1d19919114c036101965a59283db1d19c3d0b4c94e80a90bd06cc04277e808f04684be02a9ba62e0818201edefe24e86da42f4043010808e06c82d288884522d8960a636998201e830e0cd82be5fa801279a407b01081b20b4807a888960a21d88aa771845a65799820d8838a871803a4ab97ea6488ff6401807e2e19d550b4c08e01081b201e977e0b4830e0f6960a40c97ea0c79d1e660449f012822d0f6d77e3048d5602f831a5919a3e5fa8b9642e9a0276c42d306c808e010807a0b4960a127984e40c97ea5df845612a967a7fa99822e183da7e199b912ac4563048d5612d928a83e86ea5fd8c6d0b4d77e06c807a12a97ea0b4997201f803621d88aa6578b461f79c51127c1b20238042127952912ad77e02381b23048042355807a)) (q (ReplayFast.packedGroup 6 0x55a08d023c08e04844b700b9dfa12d89a746c9b92012959a10995fd12dc0422a8802e10184b65dc959a30089de5898b8e367976e390974e31b96e679389a63dc4b8f11e85c620d96e67a79c4e22d8746253974e76983ae04049df12d948e0108aa277e89de0488b8e5b949df00b84b656680965dc8c02010813e1018aa277e8d9e023883685296e674a83ae2e28476769974e253874622d85123288fde3eb44b710180422a8802e77e84b62778d9e3108c7232a966e53097dd32acc722ce845231d4c8711d847a58c4c774258c76321881e75d9bfa2574c8759894c25f44c7756d95fa770958931ccb7a2e297d9310ddfa10189de31095fe65d8e426458c6f0df918d310c11a12e8b3a10184524259a3a00f91ca11e958a598961e027881e7cf9d75303c8b632649df44089de3038c4259b9952313de4e6e19095310cb8a4408b3a11490965309661303d7d258c909611e8f5e3e8874e14449df44085c657c958a425847a3d78fa214487461e6c4ba7b495e112dc0422a8802e77e8ab612d95fe1e689de5f78b8f11d8b27131937d277c096555840677e811a12f87b6171818a65d88d22cb8b262a7827e25796ca1f1881e00f9e5a1eb9ee91e6c02e57f809610180422a89dfa367808e440a14a5f799520eb847642599163d787463a344b70109dfa00b89de1319dfa2a88ab60488b3a04f840612d8a9e09f895e1f1879a2e384764df4b8f5f68b8e7968beb1eb90951e6cb3a44096c21149ee912dddfa2a88ab6048813e04684b61e68b8e11d92ee0ee8c6a788809606288d22c94b8f5f495b620787f751b9d2912dcb3a300813e101910212d87f52d2c096065d75a03e4123046819612f87b602a818a2348b262958aa62a781221fe93f67bf8eae2ea83092c9c25e787a1a12ade13e51149df0108aa200b9dfa3678ab613189dd114cc021144ab74408b3a300840609f96c21149ee9277d10204f9dfa046879a1fdd5f231a88360259d2a70483d11e6cb3a300840612dd096114cf6a3c38c45023c08e367402f00b845236984b621d971e62898a66268cfe300852210194fa53f9dfa046879a1fd891b2aa82551fdc4c677e479b62898a66268cfe12a44b700b84b61decc3a1ddc14646c44b711487765da9772300948e0109dfa00b8aa205191b2522811a2aa825612d96e623084c658944b72a88da677e84b62ad4777114804200b8da62a8814646c8426659954e77e948a0468aaa095876f13184ab1fd9cba7ac445300b887622684525c798a262998962ce84aa62787e624644ab114804200b889e62988765c798a23008cfa14884aa592889a6258b3a00d876e5ed8b8a7938f723fe904a1de8db237789724af98a91dbc04200b889e11488765c798a26298c0233e852210194fa53f876d12ac40653e94fe77e811a12a45232ce9e0a59f44530108aa200b889e226887611491b230e85221e697725d98c022cd87765b99886248cf724168c411ddc89e523877646c479b01091b210987f611e879a5f78b8e621479b22791b2109954e1ddd48a1dbddfa04684ba095452346c948a77e811a148948e12a452346c948a77e811a109954e12ac4c60954453010802e21d889a222889e11484062a88921114c4062a89dfa04684aa524948e5dc97663008b36312909a3c39ae63eb988653196e6114962512ac4062a89dfa04680367ba8f5a3da8f5e6b98f0e3e8988653189de01e954e55597de114c7b612f9e1e0a3a1a101ecb3a813402f010807a1149dfa00b971e62998a22ce80366279b9201680625a898961f9949e4228ffa173877657a98a900bd1b23679dfa0468aa230e84aa5dc976e2c8802e589847a1339766018874e321851e3e9a0564238b0652787c61e6402f5dc976e2c89b9200b805a018968e5d987e679690864229ae63fe98862c987761ee977a25c815678544ab46c9dfa10984aa65d44cf1f984cd12acb2e1099b9201680625b299521f99e5a42290927bda0b5114c07a01084061db8aa212a8452661996a65e97762ce967e1fa80363d98f6a3d79c3e3c58f264148fa21d197e20328bc6145991a01c8b7611886020c244530108aa210185225dc976e5da8b221fa9e5a4148fae11445230108aa2101852265999762bdc7ea2cb8dd21eb9e59148c40614880411edc4be4e544ab010807a101876e2a88d9e02f84aa0b283ba463476f5c798a262998ba69944ab101807a0108aa212a876e661997a5dd8b221ed476f2a8876e5dc966e65d94c66bc8dd11dbcaa21db976e58994c63e889a741690791dbcaa259f8f5e3e894c61db44ab0108aa210184aa248d98614897751edc0362d244ab0108aa2101807a1ed84aa65d8b2e3748f6a4149e5a38d87c61f9998a75399511edc04201e8d9e77e811a5b984be02a927a06088d25248aa277e825e1d3920e1b3a1c2463850b5b487f912ac406699412314282fa1b692fd01ec04277e811a01e8da604884aa46c948a1ed989a62894fa6298cfe30088c259284c60958a9e2b49431) (ReplayFast.packedGroup 5 0x72e9eb2589445b06c8c3a0109dfa0238da60208aa2109954e65984aa114d48a10183db046851106cc776020c02e77e808210189a5020c08e36980422a8802e77e80825dc959a0129776300976a06c962622e88c248d92465b9887a67f809e69f976506ccb26463837e06c974d020c0420238da62a8802e02087ca0f6998665a9672463923621e9956711997a77097e20df8e4264643db010802e02380821f28aa20f684525f7966e2e294c1114cc863008b3a11685a27118c721149a3a00085163e98f9e3c2904e7918ca222e9631168cc022be97d22309661116cb3a114909668e994a00f9c462d243db1f28da62a89dfa0f6845a59b43db2489c460f6847a59a9b4e5948b7668e803e168961e68896752ddcf6a3c390792addc1203d49232ad89220f6847a59a877a59849232ce89226524ab70e1918d1f2cda62a89dfa0468ab602587ca661996a2dd97e22e39956711997a1fd87c60ab846231a818a7629b521b38c431d393f91fdc04a1fd4b8f21e92352ddd18e0df991a06cc76606c47cb77e8da62a887ca2c9cb2611d97d68038ad24954b4b65896c66888e3665b4afb2ce892311490951f2cda62a88c6e77e811a1eda00e01284be025802a6869e2246c87666d38fb209fa1a21c093fd11cc37e1d9408302380422a8802e57d95fe5808082562847a22e85163e98f9e3d88f2e68e80020018161020c02e0108aa202395f657f960211c95b646c8da677e808257e877a57c811a1ed80aa04f802a46383c612f80aa6d386023ec830a7cf9d691dec7da2be4083369808111ccb3a30084761149a3a00087ca791408f023877a010808e22688762a8802e77e811a11c84065228b4a52397725d98b362468b7612e962630096e62489e4d2ddddfa046948a101948e1444b4b227888a77e842655395fe01289df52284060469e1e7dc83fe4758b062c5827a6928dee1654513131891912dcb460118772702a15511cc776023412311d9e4501ee0e201e408f0108aa200b9dfa12d99865dd8c3a5808b3a012808e59c8122367997a11c97e251d8b863dc8f5e31d44730279bfe65590963da8f5e4148fa211c846206587c62f18b76390830a180991911cc5121d184ba646837e4bb412344085c665597e24258472200408f010802e12d960277e804a30e91b255697762a8808e5f881222d287c620d881e65e99562faa155048c02e12d9602025804277e811a0128d9e20da14a74a8bce2f683ae7cc9da61d982d270496ce))))) (q (q (ReplayFast.packedGroup 3 0xb95ce46c808e369989a05198a26298cfa300971e065964a23097b606c989e7118386625887a4c441b362898a62ce877a62581b24228e3652798aa1f19d4d06cd8a26298cfa2ce905a1f8419733e8b8e6259c461fd989e1f19d11023c04200b8082573804a62898a633e8c025c781b2023964a1148d9e627819602797b61229e9e0ab88b61f18951065cb3a6ff819662587c63149095114d102171989631397b506ccb3a21d889a312a0e2625408f00b80825738096010804a62898a633e971e2ce9bfe6258a0242540830109dfa2a8808e369808206c8c3a116948e5da8452) (ReplayFast.packedGroup 2 0x77e83420cf833a1e695f906ccb7e5d3408f1bc8401020e1060cf831256d402f0109dfa046802e02094fe62894fa62995ce3008cfa023840606581b262683da59288c21ee84ba24643db101819653e94fe0f69df906cc406065804a53e9dfa222889e27741970129b9277e408f0208042)) (ReplayFast.packedGroup 0 0x3db00b8082)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(3,27284050807812),(5,26887657097),(11,4620076140446382120),(16,67174460),(25,23129574037),(26,17205074463),(30,1025760544288924520485),(32,5851894030295593),(34,28504847017),(35,8245742131822218),(36,16034633162377),(41,23393541770),(51,55399466),(52,18151616032777),(53,4088545417140809),(57,15147331827334),(58,13833189533829),(59,1135493445226093430261893),(64,26887663753),(65,4439367835581750919),(72,10351839843208710),(84,12668317542456),(85,64345812),(92,14248458133124),(95,16383072362119),(99,27694546063),(100,3736100264967216262),(101,4258587777900286524),(103,32405557953),(104,31854774933),(106,12252776573075),(108,4203382878516572196),(110,53821076),(117,125671),(120,19661703626254),(125,41756302),(126,24601498756),(127,21380273284),(129,8668024526164615),(130,16241463478317),(133,2310002541849776665),(134,529875341137587553456137),(136,57767572),(137,66962073),(139,12735691428484),(144,24736245896),(147,31321311876),(148,28368253576),(149,4006951485453719178),(150,32932195507),(153,2310156276534583319723),(155,6274798008213129),(156,7294111590194820),(162,12805221734031),(164,1182864974176890108597898),(165,21381065870),(171,1034911716413032910373),(180,317496459461359340159275991169),(181,31453437099),(186,6978554304994439),(187,67224148),(188,16524002021513),(189,2021521471534288393),(193,62743211),(244,57753236),(245,59063956),(246,1211125239761186600280613),(250,4512095310435940013),(251,14043917932164),(273,1034912034653197847055),(284,9020485780459145),(291,2291988140648059918),(295,24874397321),(301,2021312224493325861),(304,1035020967604187319817),(307,2003297341852884489),(309,16517551184040),(310,32122162831),(311,1705716888382521411653671),(318,1182883608858062778415),(322,2365694665900080583322),(328,1034984972337306159625),(343,31856086693),(346,8635867705732787),(355,9023991549872256),(356,28495637022),(357,32795871380),(364,9021517646069840),(367,32797444244),(369,31327604361),(372,285751209015147019488996360),(373,4060747981550340757),(377,13766481482372),(378,10911011033341481),(379,13449172703538735),(380,1967161272925441551),(381,21310432104991),(387,2051487104609281724054),(392,4293912471106777135),(395,61165221),(404,25813921849),(405,6767928974275112),(418,3478294201538458444335),(419,30254925972),(420,1803448389193189897),(432,32931145365),(453,4620498492503710878),(455,17480564685979),(457,8950049123413134),(463,34418286657),(468,605636406539059491528751),(475,39954225130077029190234576633621142053),(477,105004),(479,32805067465),(481,78453),(482,55939717),(483,7508381876430980),(484,3844291312963626122),(489,16521178972789),(490,14183638325391),(491,185125),(493,11773486374538),(494,4257601927185979942),(499,529875341137308909849092),(501,30645766805),(507,15420841304653),(508,67224215),(510,17620690885289),(512,10316724192172072),(514,61164077),(520,18151620497417),(522,6133640526581775),(523,2180920340594936805385),(528,3754080438353204356),(529,15970888681608),(531,2143720754809997430916),(532,8847113520764554),(533,22962928652814),(534,15421267811913),(538,30254913701),(539,14252218067590),(543,12428548212038212),(544,1006809395681887800847),(545,5282167047402311695),(549,529930805673991945330185),(559,2310318100881637935),(560,2021525393510518287),(561,11760322838567438),(562,2310120247737564354731),(563,1050306038854765380963460),(566,4511425703014118543),(567,32131618447),(568,16383207118022),(569,9058972856847502),(570,16383207117966),(571,16383207115918),(572,16383071587470),(576,3176308505523016201),(578,16520376848465),(581,8459669897003089),(582,4006599298135447178),(583,16520107311697),(585,31998188233),(591,27824829063),(606,16518478086720),(607,33200091784),(608,34288812749),(609,558200063828146558086152),(613,4293630996130062383),(614,15146924716692),(615,16523999670961),(616,28509049029),(617,2180396801478718677512),(618,25854111673897),(619,1144938179531868030203546),(620,2346778138162727796775),(621,32273978024),(622,34423030477),(632,7859333858155686),(633,2805908396203183463468),(642,7191376224881176),(653,8319469927309884),(654,4620674626440224943),(655,66707585),(656,16387099433670),(657,28507736741),(658,14664679641753),(673,28506665049),(677,32808217284),(680,8390115697391665),(683,6556824222386820),(684,4620674625896813232),(685,5921232270986372),(688,17556672978634),(693,529846984853993590640679),(695,17622442815696),(696,30256771280),(697,34418833609),(698,34418833616),(699,34418831568),(700,12885191690591278),(701,1025688661241685363209),(703,26747205110884),(719,22280832846357),(724,22591899693),(735,31321314983),(736,27694538374),(739,8458283135574597),(740,4203559281816006704),(742,8706576420789897),(756,2309930452429860400),(759,13833189266569),(762,24817003679781),(763,8315763772389413),(765,32273436840),(766,16518489395249),(771,6600561693208400998),(776,8425243860378778),(777,16451657373322),(784,16518478094385),(788,5282131733122158632),(794,11978432910473),(796,15965227896380),(799,59091664),(803,14664681484441),(809,12886153900104750),(816,4620181354263436969),(822,8953355323427534),(825,17487022103726),(826,16448965138058),(851,17693851638444),(857,32405561025),(877,2002134881976193540),(881,32274501324),(882,16799417866388),(884,20080191621641),(886,1081155877717769752616),(892,125652),(895,16383207119558),(897,8809134452244),(898,271300924698901486188122151),(905,4006951489757083307),(914,12529940123279),(915,33752981709),(916,2309849960699147671194),(917,4512343402786872),(918,13837355266710),(919,34288812751),(925,16800081866916),(929,30237854852),(939,17626477227246),(944,4257883250764046893),(957,1215995218341190040649904),(959,121509),(960,3948146684874767),(961,7498148007314492438),(962,203559),(964,32002907853),(965,1034912703361620644356),(968,203529),(969,207625),(971,199439),(974,207631),(975,3912966606691850),(976,8354456611933320),(977,8739743891988),(978,3212767086366448165),(979,16793366251668),(980,16524276779208),(981,219935),(983,201509),(984,203557),(987,1024624368480483019780),(989,16524813650088),(993,201515),(997,213805),(998,7190827285659712),(1002,8354667072948872),(1004,23932512403),(1005,211767),(1006,28642218644),(1007,215863),(1009,8813154168342),(1010,2272956331814239162006),(1011,15146779488402),(1013,4159534248794680),(1014,8706509854312584),(1015,208751),(1016,2069716689086887008295),(1017,615269892965366272217157806),(1018,14872035536008),(1019,15420593617996),(1020,17624591612105),(1022,201541),(1028,41468481),(1029,17620673816636),(1031,2092772303757417028),(1032,211791),(1033,4512095445861636762),(1034,217935),(1035,2355930651352679134358),(1036,32124522121),(1038,196437),(1039,4185333223974271023),(1040,4476191312740911),(1042,27022083017828),(1043,199535),(1044,208745),(1045,48790061),(1046,201581),(1047,20217631100425),(1050,17484855968296),(1051,1700385279739406917256),(1052,9019316742717485),(1053,48849579),(1054,25028816327212),(1055,27296960924772),(1056,8388202029718660),(1059,203625),(1061,20075359784997),(1063,23253270559),(1066,32932193941),(1067,17555867407561),(1070,31319215759),(1071,34150121601),(1072,51730597),(1073,217969),(1074,34418830032),(1075,4439367835568378503),(1076,23261151328),(1078,17484999917721),(1079,4439367835569164935),(1080,17557215092423),(1081,64072345),(1083,39879199),(1084,13449173378826799),(1085,8600685085300936),(1087,8740416823355),(1088,61186757),(1092,17626477223095),(1093,8530454175898283),(1095,15415752863784),(1097,15418168782906),(1100,7188074471636504),(1102,8459669884412440),(1103,16522780684400),(1108,7261198185168911),(1113,8809134463561),(1134,7048854167368201),(1136,7259952758678031),(1141,2309849960703845282948),(1145,66677879),(1147,4583551327040225305),(1148,2051487103507484191878),(1152,5378642594998538279),(1160,8458007310787081),(1171,16796194261652),(1177,50347545),(1181,24471744569),(1182,14179610992262),(1183,10492577332614666),(1184,4582211977171713560),(1185,2051487103508289498246),(1186,23395376777),(1187,29979405486),(1190,15828877396617),(1191,8813154168351),(1193,4349084185837261448),(1194,32928516740),(1195,22279223282185),(1200,32944531635),(1203,16037456470680),(1204,8953355317894287),(1206,7612489326465156),(1210,34157218490),(1218,16519562056232),(1219,4259643996797225020),(1222,6507146146047086607),(1225,4584082397619377831),(1227,8953345767432232),(1228,4006810749039628455),(1232,3681987731756766340),(1233,4620286972876320810),(1234,6485821001588778),(1235,27702433451),(1236,8493755160682126),(1237,17622442811081),(1238,55932569),(1239,32271335577),(1244,55918233),(1246,12885122160547343),(1248,17478134841902),(1249,32928516757),(1250,28494080647),(1251,55932564),(1252,7330466882428973),(1254,32405565645),(1255,27425327748),(1256,32945576108),(1258,4620675244511826088),(1259,28501928502),(1261,2021311946117892623),(1262,2272956331817458013316),(1263,8813154168345),(1267,26883461766),(1269,2960719208271909),(1270,32805065412),(1272,8315765919873081),(1273,23370949165),(1274,28504549952),(1277,17487018164353),(1280,2365586928871181183017),(1281,8458432923353681),(1283,32257901105),(1290,12185803234954),(1291,7755433906362533),(1292,8459669889669728),(1293,34418827417),(1296,24874405519),(1303,12673878489058825),(1306,32126619301),(1308,8178123507583017),(1310,15348110280749),(1312,1116585389422719347036292),(1313,30251778201),(1314,16247773284397),(1319,6489096433257451560),(1321,8989227832695505),(1324,8177296161661481),(1325,11567326368388),(1328,2021204812185488911),(1329,5480325431006613519),(1330,28507738181),(1331,28368529067),(1332,12804953034383),(1333,25009673871),(1334,5372203513187933706),(1335,4259435575464794824),(1336,4185192348230111782),(1337,4293630721252155439),(1338,16247771650597),(1339,8385296055686671),(1340,9022546548644389),(1341,8986473002528409),(1345,53565575),(1348,9022547363430445),(1349,17624591612111),(1351,4313266564174263434),(1353,19633345156),(1354,62217387),(1355,17692237070513),(1368,23376050819604),(1373,32274501292),(1374,2365533101122509712048),(1376,9023447024861229),(1377,2198483185216870440456),(1379,4295601049061874729),(1383,24206461151824),(1385,55937177),(1386,2365387082742606397481),(1387,31455797931),(1390,15691842407049),(1391,34418833561),(1392,8988608013636778),(1396,32797451397),(1399,4293417954743442986),(1401,16799276025964),(1411,2254686910506806301209),(1418,4257390680574286350),(1421,2021455025178446340),(1422,17624981915776),(1424,4403828452479785005),(1425,4619860081033377833),(1429,14246310649476),(1439,10281332988987913),(1442,32132910735),(1445,17616119867520),(1446,6204151678917157),(1447,1034912703361620658697),(1452,2021521471534025231),(1453,30115183768),(1454,5851883828957705),(1455,14937944845461),(1456,13491067975685),(1460,17209721459866),(1462,4620036832637288493),(1463,3176526910380592164),(1464,31457630379),(1466,25140472974),(1467,32927468181),(1468,16386434642598),(1469,32676090024),(1474,61165733),(1480,8601641373739154),(1486,32797451428),(1489,15418978271790),(1490,16662522088653),(1492,4620286972874747940),(1505,4204404532080103562),(1507,8670639898856598),(1511,3752770632618889767),(1514,6204154090638373),(1516,14321487285423),(1518,8811378329097375),(1519,8213862748890262),(1532,13975692058315273),(1533,17487022115502),(1536,8319547118802088),(1538,17557218513577),(1539,4293630999095958058),(1542,12393708110518857),(1543,1163919969537734050685590),(1545,17626476174557),(1558,4620003846742122541),(1569,20218437193225),(1572,8811376986659482),(1588,1035020967604187580937),(1589,9023997993903154),(1591,1025201040409753293830),(1592,2226964444595749474980),(1594,3537026258733922351),(1595,16042559885449),(1597,2310319407756506680),(1598,15490522110117),(1600,4620286971802574890),(1601,17555867406990),(1612,7931148401453188),(1614,8807517023775),(1616,4620002197474668589),(1617,15829952974475),(1640,4403832715785852970),(1644,4620287392188786801),(1647,9023586195264049),(1649,188269),(1650,32528492181),(1651,31586339477),(1652,17209723298955),(1653,12393710260367437),(1654,14678217186379796),(1656,16868545252552),(1657,32125832847),(1659,12814822677698603),(1660,16999529405598),(1661,5857215542374697988),(1662,34418825929),(1663,16383207117454),(1665,2310066204542032763051),(1666,67224280),(1667,213845),(1668,13766487773828),(1670,40701060),(1671,8988814844217522),(1672,32936921749),(1673,8108098766591130),(1674,17271987721866),(1675,6415879905289354),(1676,8460704180427947),(1677,41757838),(1678,10281332988987908),(1680,9056771813760168),(1681,17209454057099),(1682,63530651),(1683,12806297311397),(1688,27295045803),(1689,2021525594702891529),(1691,8809134465044),(1692,32932193938),(1693,203589),(1694,28636689032),(1696,8177095005516424),(1698,14661984791688),(1699,199467),(1700,31317905573),(1701,28506688165),(1702,27432946341),(1703,16518490708111),(1704,59857061),(1705,64316069),(1706,64313509),(1707,45174949),(1709,15897598187146),(1710,6133923488812677),(1711,64344755),(1712,1163753641889716965559958),(1713,13659239540611112),(1714,8354875116201114),(1715,2217886738614036568218),(1717,64311461),(1718,3898195765886259332),(1719,44124717),(1720,44912805),(1721,199463),(1722,6507638804313590830),(1723,6556823552086183),(1725,27291900075),(1727,2162420405603339433626),(1728,13766482530950),(1729,31316855428),(1730,22280833894933),(1731,62236869),(1732,59853357),(1733,59087561),(1734,2171499380147937171098),(1735,12530075127439),(1736,17487425035950),(1737,1913118077396995599),(1738,10951151680794680),(1741,23395376774),(1742,26757124263),(1743,8636695169306792),(1744,31858451115),(1745,62223531),(1747,47011495),(1748,27295046827),(1749,32528492167),(1750,31329710729),(1752,10281058111080964),(1753,17624583205037),(1756,4511425704496552090),(1758,64349421),(1759,8812409389685402),(1760,32677140652),(1761,151333),(1762,16104159270543),(1764,27425592964),(1766,25012299413),(1767,20493313791503),(1768,31870771879),(1769,16036111404687),(1770,32677943980),(1771,16317849100968),(1772,16311526185131),(1773,12528190827145),(1774,4511425704497862283),(1775,125675),(1776,64343780),(1777,16524545476653),(1778,16868545252520),(1779,16524545215656),(1780,15828877659785),(1781,16172475043465),(1782,16867739158707),(1783,8953355323399339),(1785,10384342939601924),(1787,22588495497),(1788,28641167508),(1789,10280717870190629),(1790,67224277),(1791,7367579016694916),(1796,20574442630),(1797,66699393),(1798,55915673),(1799,211839),(1800,16309915047562),(1801,30249664153),(1802,17556010557156),(1803,23129311881),(1804,16524545479340),(1805,34289608370),(1806,34291436772),(1807,1034821363151667218948),(1808,31854776485),(1809,31326309001),(1810,529875341137587553456132),(1811,1035019521535271521807),(1812,923708835994003573764),(1813,27694480911),(1814,8811239547181722),(1815,34290390244),(1816,196473),(1817,27425576073),(1818,13238135859227201),(1819,16448427479207),(1820,16452052139151),(1821,28639063705),(1822,16593392081550),(1823,16593392079502),(1824,45659499028),(1825,26749511816),(1826,20217633197577),(1827,2364142396675182580260),(1828,34418833624),(1829,26268053304887),(1830,62227115),(1831,16522773053505),(1832,2273154701721233337481),(1833,50499463735),(1834,59089049),(1835,8670227180917398),(1836,33200091796),(1837,22588494470),(1838,16383207119502),(1839,9024747328854187),(1840,4403828865601927213),(1841,128660),(1842,63292105),(1843,67224265),(1844,7610357008895108),(1845,24070674603),(1849,16448965925035),(1850,2365785583556799864507),(1852,16868546303148),(1855,51304514107),(1856,14045661966473),(1857,9024755122148016),(1858,28502748312),(1859,64343764),(1860,3912969836582952),(1862,16592989691590),(1864,4511425704498387076),(1866,13764333998724),(1868,17555867409038),(1870,27425578628),(1872,30655221957),(1873,23800393865),(1875,32936923333),(1876,34553037424),(1878,14868144796296),(1879,53565093),(1880,108180),(1881,41759374),(1883,27553500292),(1884,32939020485),(1885,28507738309),(1886,33191962760),(1887,13837355266708),(1888,16383072345223),(1889,27017947271),(1890,16383207118025),(1891,25855733575735),(1892,17691025178801),(1893,65923812),(1894,32946377416),(1895,6203733590430247),(1896,17479759387694),(1897,67224217),(1899,16452052925583),(1901,1034912703362023575055),(1902,9024755801378020),(1903,2365368574519478876717),(1904,3947871807229455),(1905,61170341),(1907,13764332950150),(1908,1700385279739406913670),(1910,32408182473),(1911,1211282129273552777613488),(1912,2021521471535075338),(1913,108661),(1914,32123738283),(1915,8174891812573229),(1916,31455796395),(1918,16241463478332),(1919,25013085842),(1920,4259643996797229732),(1921,24874142351),(1923,14321487269511),(1924,10280714513697289),(1927,7826077127374507),(1932,20969114578953),(1935,16522773069424),(1936,2021521471535075343),(1939,20218434833935),(1940,8950049124734622),(1942,6489096157701104168),(1944,61164169),(1945,58556545),(1948,16447352950406),(1949,10351839440555529),(1950,22276404709925),(1951,16035036089990),(1952,12530342776457),(1953,13766483055238),(1954,7858231926880297),(1957,12530342776463),(1958,16448428265639),(1961,31320526473),(1962,8385998717784711),(1963,16036109831814),(1965,8212346883627145),(1967,10313974195424260),(1968,10311773024685060),(1969,13217527292462),(1970,31317904009),(1971,16036111405223),(1973,25010198699),(1974,2227128405557598311079),(1975,31326310597),(1976,16867604926632),(1977,13287735251096),(1979,8176613294420616),(1980,30256766665),(1982,17626476174523),(1983,4620674413153048202),(1984,50633409083),(1985,58801217),(1986,4294759099380866698),(1987,26887656070),(1988,26887659145),(1989,28641955993),(1992,64344787),(1993,7294593028132999),(1994,28368253588),(1995,108184),(1997,6556135953077380),(1998,4186389996668012696),(1999,28627506310),(2000,1173569424516829970999),(2001,23395376773),(2002,17273598859435),(2003,26887643753),(2004,10351221367918095),(2005,4294759446740548746),(2006,15145710468758),(2008,34284612289),(2009,64349349),(2010,13767695733380),(2011,55941273),(2012,17273598334602),(2013,104084),(2014,8811953035801),(2016,529930752651280512196105),(2018,11406963394220548),(2019,32927468164),(2020,31852922925),(2021,39895583),(2022,8177645701632135),(2025,1840990801943611913),(2026,64317093),(2027,4601426637877237402),(2028,17209454072986),(2029,32274487473),(2030,27426903684),(2031,4620001647718856749),(2032,17624996018233),(2033,11565310743172),(2034,2143972110662565974692),(2035,32946379468),(2036,16105367754383),(2037,8177644760814215),(2038,17488500085946),(2039,16522783293992),(2040,16591643570349),(2041,6133632202722831),(2043,27694540431),(2044,16386830994574),(2046,16311525660298),(2047,8811378329097365),(2049,17622435721897),(2050,4512127533418362005),(2051,67224272),(2052,27694538377),(2053,2365440418530687476269),(2054,8670639898832007),(2055,16591650660033),(2058,4620674626171291855),(2059,67224145),(2060,3910831337905670),(2061,16524004139688),(2062,28104034969),(2063,15143155610249),(2065,6561154026619312172),(2066,16040144767620),(2068,16034633436815),(2069,16106306754186),(2070,8174884671746608),(2071,596053197844496596880902),(2072,4620001234596689965),(2074,2273762495512464905),(2075,32405560001),(2076,16035440316038),(2077,2227128405556388515493),(2078,12736898866825),(2079,10386267629963780),(2080,2226964444595749477033),(2082,32531375765),(2084,8318034482592301),(2085,4618171372370163753),(2086,8390129546748476),(2087,4006951487199074475),(2088,9056771813760172),(2089,17622433623208),(2090,4617465059608908327),(2091,6768205737046670),(2092,28499831342),(2094,32405564097),(2095,16868546291884),(2096,16867600208040),(2097,16593392080073),(2098,14593398482057),(2099,30249677481),(2100,32125833383),(2101,7050091122668041),(2102,3176526907431739439),(2103,2996169743513440806),(2105,14868143214727),(2108,12805624387215),(2109,34418825881),(2111,32405553817),(2112,8458288504265240),(2114,30249677465),(2116,50675246),(2117,7226772281185930),(2120,9295900658642953),(2121,188203),(2122,15829280312975),(2125,17488499274923),(2126,1025597638926957038089),(2127,55385737),(2128,9293627406422532),(2129,17691020719775),(2130,16039733695110),(2134,10351427526348303),(2135,8953353441747136),(2136,17557209582734),(2137,9023722183040204),(2138,8458290648621608),(2139,25950509608),(2140,17622424167556),(2141,2051487102957728377993),(2143,23129574025),(2144,31317905061),(2145,2180036227688785266697),(2147,2153160793249573589142),(2149,3068292482136298511),(2150,31455795371),(2151,31321315493),(2154,41496641),(2155,15420584689760),(2156,16105367755435),(2157,23393096471060),(2158,8492652691022511),(2160,17273598858895),(2162,16518490705965),(2163,4620674970702154894),(2164,22588497545),(2165,27416660013),(2168,17622435717289),(2170,7826077120026795),(2172,1211069251714581467789352),(2175,4619857596908850725),(2180,32274487341),(2183,23799861805),(2184,31856085641),(2185,51726893)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29706,get4 s29706 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29706 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x468c260b7830e7698a9e2af8cf219d85da1da8a8209a9bfa33a84621d393ea65f97e62e18ad51e6d54238d955d1daca9e7698a7e1d2dbfa3f344f330a8ba64c944532a78ff27699f3a0b7cd5e803429377e811a30a90be2b18cca3319dea78097463098e7209a96d211482de0a48749114d21213c84511d2cdae23d90be7779dfa30a8cca77a9e021bd8cba331874a03c8a320ee830a7f5876a4929252779923a281901d1d2d0be1bd86750a4ce722b1826a5b48cba0468c2a2f682910b7ce722b1826a5b486f632e8cca0468c2a63882937178df20a4408f01494b500bc2de023804200b874a627879a24b4aff38d98aa27cda0a2878df124bce366b598a91e6d89e628892e87898a633e879a269492f62898a633e87ba1e6ce3662a8b6a1e69f6506ccb2606c474b0b7874a24b9cce2fd492f023802e0db97b60e795ce1d2a1e20c38a9e0b798a26298c020108cfa24b8e82269492f01f94fa53f85de81a84625ff844287a474b02382de00b8042629970a0e6876662098a233e874a06c42df0b7802e367970a0cbc39a1d942df3678da602398a26298c020108cfa00b82de251892e0cb87cb0519a910cbcaaa2d598a653e830e0e7836e57397b642f807e3a0980a177a06a3ab846212297fe27289f227a9c5e5928c32063825e40b42df00b8d9e02380420b7839a0cb9da61a0432f2d5839a1f5804242f832e2d5839a2f29c3a44486710cbdcc62bf42df3678b5636998a262082de2529da62cd8bf20408ba257397b60cb87c92cdcda60b7894a6208d9e2d598a20c3839e0db95ce1f2d8a65ed8b8a01f9a9a6258b363008cfa017939e5ff84820b68f72416904a36c99ee10198fa37a8e3a62a42df62082de3678b5636990be1f28bf22e897b679895ce0cb881b11493011f2cb562f2881a70e8eae3858e3a62a96ee6fc8de90b7cd9e36998a22f898a63008cfa42f8e826028eae4448e160b7894d177cb8a81742df629836e5ed839e573830e81a97fe2e2807e62088b632690b63c282de177987a1a58571023c04202387c92d2c05e05182b52c9ced672749d72758a6e3ab4aff4ea90bd023c08e00b8d9e2d581466a84afb3ae92e52a8c3661d94a0327189ca277cbb276e49a74fe8ebe50f47b704987b5248c22e1d948cf04984c602947e34fa915259d408f02387e201045a37699cce040408f0239e6200b44ab64699165f1965a6438c0223041b325e93ed023c08e00b804206c84aa16895fa0ca95b5168c35a0c997d912ac04200b808e16881b3017939e2a884aa138819606c92ee6c18d9d06cc05e4e784aa06584e22a881b236791c906cc05e4e78aa212a839a06c874606584e2233a1e24d848cf1d997451fdd3824dd44ab12a87e336787cb2a892611eede3e50f479b7658e163ab44ab12a805e09344ab044876612a477b6a3920112ac05e05284064848aa21d195e264682f65f1408f0108aa20238d9e498408f00b805e12a808d1dbced649645a758796761699651168c05e12a451b14695fa0d49911146c35a0d595e112ac30e6c1408f00b80422a8808e12a8d9e46344ab0239709114ced64c8408f0db836602341b359699163c09821065d5de11b846a59c408f3678aa21d98c4100bc04277e802e0c3808e5c781b206584aa5ed9d9e62784526268da662898a633e94fa53f811a051891a1db91b1114d4fa53f8146168419702384526268da601081b2065840601298a26298cfa300971e2ce94fa53f802e0c384aa5ed9d9e0c58b8a62798827119b5a08b98965ef804621e8c4a42690a22bf9a7679e877237787c66cf98a912ac1b20129dfa046808e53e94fe5c7802e0c3809e12a80f603f802a686989e28c9c1206a81e60d291f217f9881114c1b2023971e00b830e11497b67678316627988285280961de445302381b253e94fe5c7802e0c384aa144989e0d2988106cc08e573808e77e971e00b831a5ed834e62783462df9881023c02e0c380422a8808e101948a06c845214687ba76783125db948e77e85a23699261168c11a2aa888a20d9e1e5e1451b00b808e06c84520c39dfa027804a04680f6116dc1275b445302f84062699df90cec42665d408f46c81460108aa200b830e06c833a5dc808e5b99d9e0c8976e5d39c465d9845a1de8451116dc465d99772025a14a114cda62e39769023c04206c833a5dd9772300948e5248aa200b830e77e84aa5db8b7a0d5974e144976a023962611e88ba328904e3e7874e146408f04684be39287b66f5808d0cec0422a8802e0c39dfa0d0833a0c4845216897da5f197de71197d2116877b8528836028810276982322539f7623c45a30109dfa00b8aa2114833a0d0804a0c3809e12a8d9e65e966a52c9546644851265888ba03f99fe4914513027804a23344ab00b830e77e8ba212e9bd1114c3120ce83420c39f1211497da5f79c4620d97d2116cda62e397d5114c092392860264443db0f6959a0d6976d0f6c3420cf95f906cc02e0209dfa0f6959a0d6835206c976d) (ReplayFast.packedGroup 6 0x80c418312a977236499666618cf2046843a7ee950601295fe1db854a14e9aba0b59ed65f78bfe060831a230966d12acd9214284aa1db854a151853a46c95061e99c1644486ea7b39b36237890b2b491c512ac43a12a853a1f8c3c27b541831b3818112ac50a125843a3648cf20b59ed61539af609a830e0de83a642f8ac63ab87025b48ac2063815612a864a1f8450b364892e2f88bd62f28509237c8de5f897ae1219631142c9a670e90be151853a46c950614287f60c0890a0b749a729f8a762988a5630b843a269492f7b78a763649c166028e7239b95ae1db854614e86de46c850a7b387a61f588ea0b7887a5028fe2241922d237c8de53b848259c490b23784821069775237d846122963d1f5d76610698351e9d83a1069769142d50629d8a562e0811206088e227b9f590b7d6e610697ad0a4c53a42f402f0b782660a4804200b850a2378b961e99dfa30a811a2d28cd61f581461bf83fd1f5ca9e859989a2b78a2a242450b09982de0a4802e010850a1f588df2bf989d1f5cb961e9cb561f5450b77e850a1e9989d142ce3662a9bfa74385091e9cb96142c4ca6f742df09982de0a4989e2bf80410b7c02e0b782650cbd2120accebe49a42670a4804200b82660ac876e1b9850a1db98a21ee8d1e2c9989d0acc50a0ac8b361e942b3628850a0ac876e0cb989e3478e3662a9faa61e86d21ba86de477876619b856244942b31fd97f60ac87ba3478d2a627989a3dd92d20dba0d9142ddfa13285091dac31a573450b77e876e62889ba0acdbde1ee8b96347989d099c04200b82b2010802e0a482661f2850a1da87a724b989d1dac02e01082661f2970a142c7a60f0c6d2705426700b804209982b33329c15099c29200b80421f29c162378dae099850a33c94fa62894fe21d82b25ff8c061d9889a02283966258972573803a58d42b32aa8cb21da83f639c9a05099c8de36b850a628989e2c89c160c38cf277787c609997fe0ac964a76d8aa25ed42b333183c1099ccb209982b21b483f5237dc161b4832e1e9450b53f9dfa1e9811a77a826a051951e1a885091f2c76e01043c380483c11e9ddfa30a930d0f9c3e607f450714183120ca976d141d6e60d097d90a4c02e01082921e98ad61f286e605191b214192611f2c7ca051814277a9dfa237a1e20ad48df46c88de49847cb2b587ca1b9876d1f2c76e0519dea77e92621f28b272d587660e68f752b5c14605091b27058ad62cfa1e22c9a00e0af892a2c08cd92b5d9fa33997f624a90ca537446760e84665f547a71e9829200b8ad60104b7710183f52b5cad62dd8b362e34b772f9926277e8b761f24be72b5926234b8d3e1f2977265982f257f833e7f7497b3b689792b5cad62e3c7ca4984ad72e58ad62d5839a2f99cce1d981b234b99161d1897a4fc4ad777e8ad61db8b771328b4b2a79dfa30a8b9668c930e3aaa00e72489be73a4ad71b989bb77e8c2a1b4930d269c11a6bf83fd1e9c29200b80421e989ba2c98b361f289a62b587b92cdcb563dd49bb1e989ba46c8b262cda1e22cfc9a6141c5064844b371ee93f61f2a19e1d94b271329df926ec7a6132845e0ac9c1687889a61f28b961f5dcce2f947a733997f66c887d601787a60b048df13b9ec51e9dc167d98a9e4d5a1e243d89a634b87a666247d777e9bde2e59c161f289a687885a20f6932d1f2cd2e34d99751d2caca4ee465707f9a350a4c02e01082921d286551daccb233286d286c474b3318cca05191b277a820a237874a36b87ca0db86ea1f5474b237814646c8cca77a820a1d287660508ac62aa8ea6475827a1da8b49237c9ba1db46570a48042195a06e705476b1e38089195c9ba42f42930a4802e1da86567578cc633287661ba946a1f5c18e1f5426733286de09986d22a98cea0098df215b9a1d099ccc632e8cca2b182651dbc76e484426770a9c3a25a8e2609947d71e691cd0f0ccc632e8cca2b188de71c9fee1ea968a09787020ac83c270e96d277f8df2687476b1da86560a4802e01087d62818ad77699ee61d94a077058041235da762cf47d75c28dae2359d5e1f585a21fd879a2e992991f5c05e7058abe2a79a0a24e89be27189ce1d9946a02e9a1a0a08c2228187d5235c8d671c86da1d9805e2e0809602ba0a61b6894e6b68a3219e479b1e6963e1199631281cb0233b476b010876a195479b11aa1951dae1e2705474f562846a571474b55384120334657010874e484429300b804277e8c2a04682921959c163329dea1b49e01195cc2a2af8a9e68289be8078c26132a0567879e01114d6d237c42930a49da611486820a48a9e3fc9da611481022af9dfa0468c2a1d28cca3319dea7808c261bd8e7209a9c6e2a0808219595211d2c2926fe9dfa30a82de36b893a13c9d0e1328ced13cdda62a785be5ce827a0698749114c2922a79dfa0468c2a1148cca3319dea7808c2639c826a7ec9c91114c29227c82921148a9e3fc9da677e82de36b893a13c83ba01280fa7408022101879a24e84f2)) (q (ReplayFast.packedGroup 6 0x10814646c813a1e9815a26981820b8830208682dd0c0c10600b8266010814646c87ca14e894224287a50b8cc6a0b881b9086c7fe0c78a75060c02e05191b20b7815a2698b8626e810625087a61f182661f2853a04e8cf22118b260a4888e2f190866b9905e11f818242b86ea063418301082661f2854a41a415b00b81060998d622498942010814646c87a61f2853a705890a1ba818e237410709987ca152802e05081460ad802e09987ca152821a14e81462d281067b586c60604107051813a46c81421529a1214e8b26269810635b8ba67a684da1e983021b687a21fa8b8e46f921a05691552e3c85e7834107269854a366889a04187e645f87561694b4b01082661f2854a086853a281dece12dc6de705421b09987ca152802e05081460ad82661f2853a152804200b814646c813a0868d6235b830626987a60b784b67c48ad229d831e1ff91c512dc2922c987ea45f421b28182661f2853a152804200b814646c813a33c86d21b79ed612d8d92226821a7c488de4bc8b3f1d5833112dc14646c87a60b78ad246291c60b391d9086c8762c9821a2cf891a52f949254e84b65514b3f52e948e54d954212dc7e612d421b21d82920868b252b0caca5ad421b26982de04189ba2e187e608643332b0833264483165db4b371c496b52c9d44a511891a2054aff5dd841a6114ad746e91211f5c0aa2e041071f5995100bc02e04187ca2adc54a1519aad2a8caa265387ea57c4aa31f687de57e4107010802e04187ca14e8546152950679c854646c8d6e0c187a61528d6229d91b20c189a61d5833129dcad246249bb2c88b2e5dc49a7269997511fc2de1e8903e1ff847e2cb95c61fa969d205d59a57f841a571458b161973e162968d161c58616d96ad1ffd6fe5b9847e58943330cc8ac11e9c7a665945a7169976e566835e5d345a716983460d295f9169d9120d395e1159d97a60f848659a44ab5698df50ccc3320c7974d0afc2fe0be8b0200482bd041c10600b844e01784aa15282b512ac106017802e113814a0449fba00b844e01084aa1538362237974512ac02e0f7c44e01785360ad42e3025804e2ad42931ff94e107ed6d237e41830be82fe0079ab5042ceae7be9f49041c04200b818233c84aa041846214b853614e91b254182923a0870a1bf84ae1e884a20b781fa021804a05280fe009810a1f188162698b222e193b65dd96fe3008c9e42d90b23c2907e3e182e236c83de159857e5cf41fb20681fa16982df0b797dd269d76e106983d205d9765dc93b65f747ff07e85a70c78336566410712a804200b81061f2854a0608d9a54185a670589d61b782fa23787fe1ba881601280f620c880e0529a1a0478756236827e6ed902d236c28272c9825205d5061b782fa1d591762b081fa0cc833657847ff15286de0be88de06087567c38d9a25386ea1ff897e0908c8e37c8eae873805a1e58b7243847ff44781fa2f093651e8c50a59b45a754181126cd814a1b6825e006805a0a08aa61d586ce37c856e574450b589841a58f410712a804200b81823668546150810666199765dc984220697460d3848657f82d259b41fb5db95fa0c697d9041c13604f802e150854612a80420608d9a42f974604188de142894e07e89d62b1802e13982fe0be93322c08b12387802202ca01a28c8dea7be867e15f938a19485a64d2848664641fb2758ac61c38e2207e8fca28c96b5142c9d62b1850a4448e2207ea1622718fc9142db3a0bf8e1e873410700b854601090be2759746150881a04d813e12a818236684e602989ba0b4958e041850a24d87fe205818e097870e2368a5221c82822c19a221e890e619f86522b084824d248db2b189f65709c5e2d9902e09f8f4d142c94e1e5a03a2a996b609c825e0708281041c04200b818236685420b4854642f8ac60418a5229d8a7a23488da3ab8fda25342d37c48936804410700b854601090be12a95c20608d9a150813626e850a0419b3606399f25ad80ae24d95a62ec82d237c8b71041c02e0108182366854204d854642f89ba206958e31c84aa5d189d62b1840633c825e1c38aa209f8a823a889a624d8b820418a32280867e2c78ac212082ce5bf9fa65714ac35f696e60d297c5269cc7230090be3a0894e22d8c9a42c905a2694aa309782822a98df23d349bb7a5870e50a49a73008c4641e8b3a5db450b275826a1c09efa0298c6a06389ca27a88d240b96b609f9d7912ac02e10e804212a853a7b583c201044ab12581827ee804a016843a54182d61539ed62c390be72f9efa0c29d7a19d83bd060cd9233c84aa66199665dc81826108c0a142854a151853a46c950679f97de12089a659b82aa23049a7151950614ea1126cd450b6108c0a3649966555954e33c850a118852e14d950626997de12b966e22e88c27e0831657f991601280fe204883a1278b9a27d49a714d9eae24bc70a42f450b142854e0de892d142cd926598406150850a24bd7de1209745142d0ba2e89bd259b95fe01d88ba) (ReplayFast.packedGroup 6 0x1c390bd04ac4a6063942a04a88e1052c11e00580a612990ba052819606c9e96056881906cc02e02981b2065801604784a602a854242f9b361c3830a2c08bae3618d5612987d62909d1a31e41b306c8197005802e029811e12981963558d86152854684a9e962c08b0e2eb8c7a37f86da0634197047801602984a60659e961b7847d065c11e00580a612980aa00b853e11f95761b78309052c11e029855e00b40a7047801602a80a613681c20659e7e05281b20b48da9070c11e00580a602a819679f9e9607086020d78819070c11e00580a6052d4421d940a7047801602a819602983860df87660cc804a044a01242f8ab2331802a74a826270488d9029c196047801602a802e052837a07081126cd8b822b290be1c08cc6275870e6e9830a7748daa2ea94a6029828e6b08a565af8281070c37a0528196047801602a802e0449b360af8382198808a679830a36a8b1222881d60fd802a0708dc90fdc01a01697210dec1b2047801602a81962e09b36052802e0af86620c28bae6798a4237142bf1b6906d086caa21e6419700584d20474017047802e241821a02780160dd90328889e8279f8196153843e206974620c85660d286021884197086811e24180160dd9e826f5802e88884b611f87f641a85460fd809e0dd9e7e40c88321598b4a0d28621005c21a241811e0af9bd27a08ba62eb837a5d190be06589d67bf9bee53d80150dec11e08689060af9bd22e99e8200b86de11a42bf0af876d0ccc37e11942bf0868472047421b00b890608683320479ba20de9c16464876e15186de1d582be169433300b89060cc846a086811e1db8456473446b14187f5115c51a0654333086890604783327a6437b11585510ccdc161b7876d086c46a0cc860e047846a0dc837a241821a11f81b214f86de1b487a21598e42188460f11a802e355818511ac90600b952a11a8196473446b241802e54a811e2e981863528d521db91ce1d3846a1d986620c280b63ea884663a87e6489446b11a989d182c60a18349071db86e670548df501925520cd77658984865bf480f3e7904e329472700e9f8911ad66a11a983d141d52a06544671d981b1047dc1604781863318cca203a01200b8d523528b8202b8faa2118726355814a141952a4bc8906119480f705811e0618cca00b8d5654a8bc91c9cd4a355880d119c46662643e71c983e61c6480f3bf83b91e6d96257d871f1f99949112c2965ad4267097871d047c02e112802e04782660469c221bf9ff91dacc1e7179efa6d0456f2aa8221007c01e773444b112811d135c01a15b43f71b186d60fd43b30469c65099d0be00b9c9a04741870999261052cefe00b411f00b8efe0479c16135802e05286e60618892228821a1e681122cf41871359c1605286e604789d62b1818600b821a1e687661ba808a4a29fce3d08dca2a9827a6b3414b06c811f1359c1600b81860478c5631788a21da8da9047c4d6705876e1b9802e06183b223783b6022866e3018daa01289d62b1811e3168c62052880e71789dd052c94e03e80a2717a1cd047c04a05295067409a1a0479bfe2a988324f68a8255e9d95237c3b2135876e28181850ecc4d6705876e1b9802e06183ba3d08bca04483b2316876b71789b90ecc14a016804a0ec8f420228c7a6ef8dc9135c76a135802e115855624888de0449fb622488a22cfc6ea7c248df1da84d62378219248c4d611f476b061853206c84d70618333152876d061d1920cc808201285062cf876e00b892206185060209e8a6f382f21358b9e1daa13e51894fa55688ee47041877aaa14a06144d76f38bf620e97bd0cccb3e00b84560cc9c322c39bad0ccc4d60cc445b04e84592cfc76e2cf8082141802e35d81867058be6301c6ea4a24be700b876e2cf80821418d760618bcb1e691cd061c04a13886e27aa81127c49fc606188125ec8a5229ea03e1d94b3f00b876e35e8b3d1dad89a5e797d5141c5065ed9d9e62740831da80825ed499736e9f651e8c7a2042451b1b486de6bb419706589950d7c51a62798820d795cd2d2c09e2d29cb50f6c3da5c795ce0d3989d1d3c74e5734bb30db88360149a112e3c47a5624b4b1999e812c9c48a30085dd29dd67e01f9ebd281c3ae1d949bb6028ead25ed67e1eb945d249c0367b0967d026c09a433490b6d6822e5ef479b1e6a0d9241d18a45f906a2418cc6461476b020876a5c747ff69d9b09086c21a4df47bb0c6960911fc47e1ee47e325d96cd1f2c95a760895d1e8cbaa65183f112dc6de7a0447f3ad8ece50e43033709a4a0a042e33418d1e66142b76089916106974d00bc02e01082673b39259086cece4dd402f00b926106cc1b225e8ed24fc4183060a0de5f14183060831a5ae974d060d59a0c595e1056c602169410702a927900bc15a00b810625082661f2853a15280420608d9a12d9e99060c04205682661f2853a1528a05056c02e09987ca152814605082b600b82661f2853a01081461f8802e041894209987ca14e854a))) (q (q (ReplayFast.packedGroup 6 0x82814621c91b1238c6be4c048df11383620ae48db00d831a29d47ef1ae912507ecb062c581f9162d2e230f92d5117c8de1fb845e2439231117c7ee48b41870618589082c45e08291b121cc75e17a413704d91b1219ddbe660483338f98c51cdc7361ce87426454737628873662248272839819206c42e5cd46431909fbe605841e63248071ce988d1a2c8626b288b1158c62a15886b23799ca61a28bd11fece7209a8ac61ab86fe82747d776184591e3c05e6aa878e493478b3809c69116c142116478731f889a1a3466310a841260f984a38f9821190dfbe103842a61c463f201882627d460f45a9c56331926117ae06217a97a2107971517ac41610b987116bc10e3cf455f03f9c85151c41e588453f7b5820914ac1266bd9a2a2a044d73b0988110fc20a1c29ed50b0d0c250b41df2478915061c15215785ae1609685051c18607781467f886de28f81de1b6916a0518ace427427328b843e70441e37dd88e5051c1460b084d5051c1de1b6814686b86de1b188da71d8272078923a49a922614a91f509cc18605181de1b186de1b6a1ae07c9c7628c824a06b860e40e827114ac91243f42c31b781dd09cd25a7209251077d1e206181de7f882721ba8a3e07782720b086ea49a86ce4ef91f50b0dc26450427306181de7f8853e3ac9da6733876609c852a4508a3e48991ce1b482c114fc9ba07742c30c3863e03082ce04095b26bba0d27a5958509cc18685b8765077c2720b086ce1ba81dd135c1863ac9b6611f42c349688324508273061854609c853e1d98eb213582c217a93b250993d250e9c967189ca517ac4d6061853e1d98eb22849de649a91e217a9c6276344d70518a490b0c6ea061827214f87663ac8546190427306181461e282721518df211385d109cc54606182721b881461e2866109cc186151813e4a381461e28df21e1872a0979d6607a811217482c21358b064ba87d6090825209f81be09c8a811f5c096704826d1e2cc8e13dc4f670647871ba86631d98eb2190c86647d454706181464d685461fe8eb24969252478923a381916606b9d7e48945471b286ce4d6866215186d211f8641198c1861b286ce4d687661b48eb2190d192496916a47891ce1908a121f545f76c68401174d73a6e685bd115c0e27e6443f036a0e50bfd79664d8346585427309c8871078ca8a494418706181e21ba86da0bf843e19b85f6077d14247d91e2077926a7058fc510fc18607886da0bf867a1b6a0fe84486ea49691f646491e215884563ef910a18341e307881860bf85d2464866219b85f61e192ca49b92de4b18afa10f47877e5925917dceea80145d3174916a0618ee2801925a19b9f95174d192078d16a2ae81e20c3818649a8e0217d8eb27058a9e807819e83fa06e72485a26fe924a489914248e89fa5329d7603081da51385d117dc2fe47d929e4788666051914248e829e01a41e345a818615186e61b782fe3b885f647891f63f08fb63d590d60789c563979d0649692260a789aa1e1914113dc1ca1e2881910fd3be4b94187238818610f86ea11f443f498818613d81461b682fe24886ea1b889c228689de47b99d64189c1e10f49df4e993ca4ef941d270d2b24a492a244e92ba2a390fd248c6da189866e4dc86ea4c893164c791e63f544f7061830e1b6867a4dca11275986ea1d687561b88df27a5847e24884f6498492363397c20b393ad238c18684286da8338679061c18619888e22a789222708eb26fe9c922ba9cce168a0364648df277992624899f4e58349c323889bb2b390d1238c8e206189231999141241d142238c832496418747888e224181860779bfa3ac9f620bf91f63f19269061c18649b88e26fe8eb27d881860bf9281241d25a20c818645048e30619d09236c832450418706190e65699c1a0728b66051813e750881b7619a19061e10a2068186219d1e245a993a494481b0bf91f5135c4d62ab47a30fd998117dd1ce17d91e10bfc6c60bf87a284286790bfc81a49642fb0bf82fa2c49b55206c6ca1b386c620648330a79169206d1e20f086d245a87a2464862619e935a28491ce1f5dde64799b2a17d47a383383c21b3916a19b9f9601a8146506479b15d97391d3d52a22c46230089b01183c5ea49a45ef3ae93c117adcfe47d45a77f099210afc9c20af44c334284c1161c86684545130df85110abc31e0ab45670159bfd13ecec613e455f16a8585133c35a133451b2c8949d0face7a0fa410712f8105141c4a61f5408f0da808d127c3a212744b75a68f4911cc3363c5446b5ea96dd119c31a84e445719085e910fd1e249a85ee473401700598ad0fdceb2005437b2aa90250d7cba636a433345082a648442bf26f82567d29a45070cec64ef41b34ae8eb64ad401f07c866a09240134f3801e0048096195419728b9d59056cb063d4414b08082720a5412b0a6916d047c29a45a40a744c9119010cb2e3148dd100bc042005c02e047801602984a6052837640c9bd27a08bae065855a361812a) (ReplayFast.packedGroup 6 0x8781da0919951076e10205140d7051871e3ba80d61d9853a2a79a0a8038d9236181da0af82b621c8e421a7c7f626942bf2a4869e0af41db3ba819f0358ab61d940d71c78eea067a0ba02287f2359a0fe2a1a00e23d925246492262b3923a2f08962450924a45a80c203581da01a8e2e2614c6321a8145169c5a67f0991238d991d2f4cc8e32a9bba0fc4027009801a8754bb7012805a0904ab30518c6214f48bf3b288bd2a5c0964f344131028efe1044a930a0805a3164a0b3428ddd1e2cebe1e249c31508da926ec30e7d3499726e9309260ddf2082494700e8dc9161c586051491f3738eb90facab20fa490b32f8145215c32a38248070eb89090bbcebe02942472829251029c2460bb8246029829a091871e02988564568e027de40a72159da61c78ace02942472b38eb2091806a05d9169175c80664742471c79239080ca7209981f20078246092804a03f8606437417705d88563b787f248483d606b871e494923a49a8a923d141772158ede1fc83d60168a9e732871e2af8a1e31f893a35f8d96175a1d67cf865607381760808c6e08289962a542032598e2608045d704d811a1758209215dbfa4949cca489871e48e8a9e72489ce68d814e0f5951606b956240d902221592491fcca9e1c781463ba87f2335471f81b92123c3811e3c58f0e26087762a689460f59cca31f939a1af805a08380120978a1a196872e0cb871e1bc86fa47893e67798bd11c7d22647d891e3998e562ed89c22a8871d3c5c98249a4f0f81b89824369141247c88e247879d104c0ce104840e1079501104d4fa104954d3c0c0de01280293b6cdc62cf8b065204ecf360a00d0d7cba20d74ec77fb8e6d3b0e0d644a42b70ad8ec25be842e60a4ec3105841e5d54ebb1aaa1353add2123aac6b647d4ea33a8947e526842a5234ea33a8842210b95013a8d54e10994f9106e092033954e106948d37fcc8e37f9f55188d9fe18890813a4df3e64c4e8f3a48ea23a395953a8c42610a95993a4d5d6568842257f4e8f10b95cd37dc2c67e48df53a2cc0a04394d939bc11202a8029398c03a3774e536ef83f9392dbbe2924e473d89a39386cb4e8634e0f3738e7d0bec6120be498b7179ef91d2c98a37c41c70719c1243792d90f9caca5ee404f01380f50ccc332496429718084e1073c1ce2599f3e19580ae1d242030978aca6d496d2870829608083e5375cdd643985910cdcb222e183362f14e0730a83fd37fcc2a0fe41a305181a21d94df72d58da1379e22622c4de30fd9569377cb2a1f68b7a7124dcb2ca87e611c4a8f228a00d101c4062a34dc7101a199283c4062834dbb1019b811fec4061fe452b101852910fc40610f4daf44591b136ae08246c414705191b135dc40674e42bf10182bd354c4066a74d4f1019575352c406541410b10181090ecc4060ec43e70f991b1161c4061614d47101943134fc4066ea491b1018919214c40621443eb0fa91b121ac40621a4d3760091b134cc40685f4d2f10198f934ac4066aa4d271019a05348c4068604d1f1019c2d232c4062324d071019ed5340c40683c4cff10194d533ec4065344cf71018d4d2fec4062fe406710180651eac4061ea4cef10191d533ac4064e84ce310195b9336c4066dc4cd71019f59333c40682f4cbf101a05532ec4068284cb71019f7132ac4067d2428b1018289323c4066bd4c8710192a931ec40673c4c774d291b131bd34246c4c671018e51175c4061754c631019bb1316c4066e44c531019fad313c4067cd4c471019ec9310c4067ad4c3b1019a91309c40677a4c071019ce52f9c4067104bcb10193852efc4067404bab1019cd52e7c4066c74b4b1019b892cfc4066984afb1019a4d2b5c40668a4abb10199cd0b1c4060b1444311091b1113c44e46c413f04f91b110dc43646c443b10e91b10aec4060ae454f101854d154c40615443f310183f1155c4061554ab331691b1150c54246c452f14b91b12abcc6646c4a4b1018c790ffc4060ff43fb10183f9095c406095452714991b10f8c3e246c4a430fd9921084c04a01695fe08496c9288c3f6613478f3a79679102c0ce1e3840e102948d1e3d4fa105947d0b0c8462508ef9068c38a0e68396022875a101886a00b82c21e384064e181a2673a19a29086426408e3610798c50b0c40621a802e1ae90c2103842a2a982c228893c61e381a2673a19a29298521f995c92a3c05a09e9b7e7484a771218ad5295d91638f9975290ca4a29098b5292c40e10a985d20cc832292841e730a05a6204a4b60497fa38f9805290c41e601477b6b98779283c11a2469505281cb0617b49fb0fd998d277c27e7ff49c32a895f526ecbbe2f0941126ac40e668483362d883262247f71fd978a105985d1fdc42e10797050bfc2fe1fd834a0d395ed1fddc8e5d8433b1fd976e0ce989d1fdc7f6108842e62d47f75e2842a5c945ef05196e10b3c7f60b385ee4ec49230519aad247d2ea7ec453f051853e46c491780390bd243cb162c2814631e4873)) (q (ReplayFast.packedGroup 6 0x188884d21bc52e14d82ba72a82be352853a22c935223b886e72148b31e9884f86b8fee23f924905fc8de2458d9672a892a1bf89162378d9672a892a111817e2188496570484359a963258996720c785dd05fc8de2458d9672a892a111817e008845905fc52e14d82ba371841a717813a0508ac63658d8e35a802a07b817e21088b228c884d22cc1421e78a263fa484300a8f020268a261e7417f00a817e14b87a61068aaa2b188b22108a7a12884ae1428a0202682360a04a0314b853a14d8a023aa863248188ba5634a030a48e2524ac91614e8ef1245c9162379da614e876d245c52e11185360ae849617a444714e853619c88de14f8d7a360852e14e85360ae84462458a42124876a42f49173618d8250d48df14e8536194867e2378d8236189168038a41245c52e14d853a194867e0ae892a23784463618d8212489161dac6fe3ad449360c84165d8444714b85360ae8d863558d8214e846233c849a124876a3078a4a1c788aa42f992664a965e5f399361119761237c536237852d24ac52e14d8d7a237c4960ae82b51b7d18a0a89145193c3f65da8d965df463314e853645e45772bf89a514fc53a14d830b192864e18c92f50afc4ae759418731b814502ec1861d580b9061c1860af810a1b486e614f42bf0178575061c0ba1d580ba0518186318805e0228b51061cb0604285ee08240bb2b880ba2c1818604286e60c281460ad8b0a1b482be2d38e750c2c0ba1b7810a2c181861b48b562da81462be8309166c5a6074841e4d1986238e98650c2c14616981d2635841e166858260b41871b481461b98b75042ca8e08a40bb03587660618a9a04280ba2379dc62809c9102ecea602e41d3074994264f8e3664b41d307499c238f99ad074ce4238e99a902ec186042814633881d22a686ea2b186e67248aea1549dae0d880ba0179a1a33b410b0618a9a04286ea05186e62ba892a228818e3358509061da0a26f89ce28a8a2e287818630181461b986de8038ac62548d4a2ef8552334830a60783bd301c6d23ab86de39a8dea17441870619a09042c6d20518c061b98109061c9be0518ac62379dc60178a028758a9e3a999d1054c1860544c132608bdf30a8c120824ae32729a09243c09a686478b7c087890cbc2523a0832d094ce8270580d628f41d3113a21e2438252017896625b81d27584a4f2b896b5243c44e0e28a4e29c80660a0484b11580291fbc7ee88987ee259877629147ef758805e259896e27489da26f81d21fb80f2396839a21247ef259896e01781d227489be6b79ada04d8bdd1b6d4aa52b8a81199d75219997a63909791199ce3e38e9795162c5be069973915dc2c6051422b162875608a42cf00b9056051422b15d814608a823a3baa21108ec05a051802685c422b162875a1628efe15d805a0518c5a199840a51e8d4a41c802e1ae86da19b822a08e91f211a82ce47d46db1b686ce24146db15d814609f827a2438efe0168c5a00b840a875947a6749aca1fb86ea39f466705186da19981d600b86c61fb4ccf52a842254342cf1b482ce41a4577051858a3bf802636e8cea16585fa15d42cf1b286c60b3458b3bf814636e8d0a13bcdca16f44eb13a84ee48344b77e48de5075ce0a16281d612d458b37c8e0912dc75e051858a382840a51e84b62d69b7a7659b7e36e44b71d781461628cce35f939235c8eea3828b5a33d840a51e8a5a29f8406342887622a8c562669bda12d9dee09a8dde1fb97765d996c22824d0b2d68e4a0514ccf1d781461628e0a88488a24e488aa31e8c163538d4633d840a51e840634e8cce1a38fba6789dee342913d34ec14688488aa351899a3334d0b34e8d0a60398a6105972d389caa245f4e0b1d78146102947a162875a373c14616f973a09f8406373a089377c30e77b87ee0f69d9e72d809e11a4dcb8229739351c8ae884458b1d782090a7c58a840829e3514dab29f9c1a37c49632558961359c92a3c48c7e3f94cd7715916932fc7e64ab803a67d4cab3428e6131bcd4a3a14ab72c19b11117c8f611799fe0774a8785a9189261cc1e6f1454732d8a8102ec9c627380b9142d62a142842e151496311787a71e98962107842e5c0496361584165e04763564841e56845471519629189cdf25ce40ef035814603b81da189876288482b63168a9e018805a1a382222a1462703b80d605189862a79a0a733a00e25889c625486260ad49871d581d9189c14626185ee13284c67fc41db0358146884820a316811a2a780620168a921a382220ff8b160559a4a16540ef035814618981da2a7a21208285ee31689862c18b0e2ed86d612e80ee49d41db1d781d92a1cdc62c5815639d49a761a99861059799261cd0609a8a910afcd060af41db076896305180d688447f712b9b35076c0d605181da14c9cce2fd84960afc69e39085e9076c2be07647f33239e1e2f442bf0518a9e0af9a09076c0d605185ea3908e3a7339da66fe869e0769d9a091d642107842e5c441db0518bbe75d8816) (ReplayFast.packedGroup 6 0x15589e2319871e112416b012811a09e83b22aa81c605a830a1048ea2076840e1318b3e195869612496b5104cc46071816a012827a0ec84d66c584124e280f9124c71e2aa811a1038492222a15d135c3b207184d6112c9da84f8449135caaa046891a132840e2cf888a1bf8ef5103de1e151416b09e83b22aa88922289b4654a86a21be8169076d48a3a8891905adfb229341332c1890a04b813205187f27878a821b992e9059c1660028169071c75a07141d70148c85071c40e07181d6014814628182c5075c40e1d781d617b8c3230b81463a8948a16489de05441c710381d61d786620518ea252281c60168c5a09f827a1618a8230b85ed071c1c6198859207681524e38089076c662164840e165858205141c71d781c610386621b886ce2ac41c71d6840e075875e198814617b81c63ba926226d833a0769b167d341c71d781d6198840e04685ee30b8c3207181463a3911e135868a10b842a5c6821e45041c70518ea2522824225f827e09e9fb2071468b1a2833e861468b62283465ca46670518cfe1b18b9d198c1461038ab617b46333628959185c2aa0258459103c75e1d681d6051820a0178c86202840d12dd8a265d8d0e661440f20c840e19889aa295441331f889a34b440f730842a103986d075dc9a08a88a222488ae22a875e05181420758aca09784121b384b61a29b7e1d686ea7f68dcd075dc9a3bf81d5175c0aa6cd45cb6d186aa6df4593164822a2aa8592726822a22888aa172875e051947a075840a1a286ce1ba8e0e6df45cb05185b209781d516cca7e2998a7229686a623245af69282820698fcd16ace7232d45a717285ce5dc45931d7820a1a58591135c4d60d48901164c75e08281462ac8dc62c586d615c45836ef8dc5153c1060ee453b0e8820114dc03a1f9807e6f99c8902ecee602e40b727d80b61bf928514bcd8e26744a317e9e510c0caaa0c04423108842610a9775108d9861089799124c7fa314430b2af8ac109cc6fe6d1420315380c2872406b7699caa089935e521871e22c8d7e24e9f1608082720c28df201a9d5e5ce849254c955e16a94a10c2ca2e2a78abe0a09f2a72c82422ed890d09cc20228b8a9e2af8bb609c82827ca9cb2243824109cc06a4d7871e5219f1637c88b2080827264798aa1d0921109cc06a4d7871e5219f1637c88b208082724848732175427301a935e1c794867c58df222c9da672a8d7e0808a2e2af98c65429812623841e160813661f827207186160c242034d7871e5219f1622c8df201a852e08081be83295da1289605080d48628b82262a78abe080828114bd35e1c794867c59d7672a9da636288b237c806a14d852e14e87e612898bd14ec4a262c452f4d79486089852d14dc06a4d7871e5219f1637c9d7672a9da63628226656997e1f9852f48482ee48a44a31ce921101ad35e1c794867c581767698eb20898ace4fa85920bb806a48f44932a78abe082827a4d3891e2a043df228a2110bfd35a5ad40e7039828103ddeaa03d40c30f780c10afd66e21e966105cc17242042ab0178d7505fc9a615d841e10b970d030c17e360849614b853a14d80c219c830a0ad40c3128817e360852e1258d961e98d6a20580c214e82be12b86ee14286de0aa8eb615d96e65bf85ae5dc417f05f870a1da84923618d5635e8496030852e14e85360bf887622a90be21188661699646582977e665995e65c803628245a71af88e22f093dd0bfc5a605f870a1da881607c84923618d7a030852e14e85361999a8a6c3884642f82fe16c917e18c86be2a8466742f8a4a6ef85fa58e45a705f870a1da84923618d7a030852e14e85362d68b5e42f963a17e88460bf88e287c417f1da853a14d817d124c76a14e8536124817f05f8b0a2d685d1124c8fe205853614b876a1248d7a14e86ee24585a619986ba1af82aa4be49170728df123fc76a205849214b85be0548dc223f80261bb9a7123fcb5a22b88aa2668de9124c816030853a08c84921c285fa42f9695124c76a14b817e1248b0a3178b5a1bf88fd1dac0c2125852e17a853a24b80c2125852e17a83f614e876a12448ff009886d1b7c5361b78631237c7a61a787ea44b82a6487481714e80c220584921c196b5205c53a2cd80c314e88b223780c23ac80a705d914248480a6499916d030c8de14d852e1c788b23529cb62a7853a3fca00e36184961d88ec20bb80c248a4763205876210b841657240c346580c245048df14b88b214e85361c2867e19484960ad8d863b348b372a8d96769486f15f8595213d402586999e32f99b51e6c41e61d8e3e61945d319c858a1e6453f37894aa10b957d124c52e14e853612585d2124853e21b8d962139da6194486f14e853621b9caa194486f14b8536213dade0ad453f12585d2124852e14d853a3bc90be0c29941124c17e14b853a3608d862d8853e80390be1248a41174c53a86e44476ef8672174417f11188de2458eb235a8d9605f849612b852e14d82ba1e982be72a853a21b804a)))) (q (q (q (ReplayFast.packedGroup 6 0x22ea16665944f327e8a9e01a84f2080855a10e8ff229d984113cc9fa01a914232084df66389fa8039cce6fe821e268991665483a60dc99765f782e225144d71d785a227e44cb08084a31d7847301989f9115c71e27e444b3ac8aee0fd443f021848a637441779397dd102cc3a110440747787ea18e864678c851d0f7cb4e6f643270c9807e11d8f6d0f3c6fe0ff43bf661830e659997682687ea2de8b2e11c8bc65f790920dc8f2620899150cec35a0cf997630e97710bdc37e5f742c365d894688999510aec2f65f742b73558d823ab427312e87f1091c1c61d9417f51e840a101408b2f2808a51e840a09c817e09142733058c1a27742472f2808a102947a2d68a4a22489de36f8b1905fcb126de408b54a8c1e2d6808a292889222b817e09c871e056417f6f08dc61b2827a6bf873e484414b52a841655a414316681d2390841e4d140ef30985e902bdc1208c9f25029cb861378bc5006c01a02980ee07d80c20808d8e365824604e81422aa80ae0b58d063238ad62c1826a1d39fb23bc8ac610396d225b884a1e740af03b81f63658d8e10682462aa814204e8d6a03080a600682ba14283de097a14602b885e716a0c63a59212097871a0a0817e06f814905fca96237876102bc01a02980ee07d820235a8d8e36582462aa841a04e80c20ae850a0f78aca097a0122e085061e9869e1d887ea48480ae0ad817e0ce91b647a8c9611582c247e96f2336878270e433b00680a603b81f63638d9609182ba14280c28048b8202b87a61a787621fa82020ad8d6a05f8b7a0c38cf21ad833a48791c61df8c920f3925237698490cec2ba14281f6030a01203b8d8e006820214183be36587a61a787621fa8b8202b8eb20a99142439866a6a08a1249491d215891bd0add242481921a6a082b50aec0ee07d8d961e98d6a05f824605388ba71e9249091c0ee07d8d9635a80a600680260919fba35d817e1e9850a42088ba49092060a8915e75982b70a99135091c026016859616f9dfe00681f601685be165804a01880ee3658d8e0298ef22b182b653382450adc8461a787a61d887ea48941f703b80a6006820a5228ea23bc81f6091c26a04685aa1a586fe319827e16541f7082811a00680ee0298ef216a8ea25228b3e10f89de165833a0ad40ef029801a1db824603b820a029801a07d86fe1c28dc61c48b1658e857e5ad8022116802507dc24603b820a0468ea2522801a13184ca36981f609a86a21a59892165805a87541f70468cb62cf963a27785be12881f60ae424703b820a0468ea25228d063238ad609140ef03080ee341844a1a59639112c0c203b811a2b58c8e3418306029801a42f9e662758247277869616540ef00680a61db85e9029c0a680b80a603b8a9e2af80c209187a62b7811a26f8255091c1761c78d4a0309b362a78abe24e8cd6142811a3168256016945251885c251540ef1c78026082811a1128c59029c01a01a8eb23b780a5006c0ee04682465228ea20068c5a2aa891a135827a1b28411135c0ee0068c5a0918aaa3a8948a04685961358dc61048b1669244d703b801a15b8c59006c0ee046801a112c05a16f82ba165424711280ef082875e17a80ee0918d921e98ad249644930f7850a7608cd50f7df0a217818d091c3de082869e1d785ea03b83f638d824503bc71e03b43df07183de112c0c20b58b161d584ed0f7c11a3678c261b28e050cec0220069d6e009430b2968a7209a8bd10aec5fa1a582b715f8b160ff423b30c89dd081c0c228e41ff07f96e906ec04a54941b3027a071068c4866e788ba8498ca5067c89a0188c59061c32e49a41331c78025039c1367cf80e5022cb5a26140670719da6019814604c86ba022867a1b191f5022c19e068406701981c66fe808a18981c66fe808a2a785ae37081a1019c1460199b1104cc1c66fe80660519b12042813206781a202280ee1c78185068c1460199b1207184f1067c1c627c418705199fa2fd89961a74133046890a0719bfa0518df20199b122c584ee1d581c66fe8066051876602282ba042820a046890a2c38bde04c8d9e369816b2528bf104ccbde051926226d833a66f82e262b410b0718109019c1c6051813221a8186019808a02e816a4988b6a2d88b562c18b021d985323379de666c418704c819e0178185067c0ba04c814621a8b0a2a6a0f672489ca01785ae0f582226b79d6e068808a08185321ca416b067813304c822a2c08b0a05a81c62a681460f78ae904cc1c606c9bfa2a78b0a56f85ae7cb8df22dc81321c7823a16541b36fe8a9e2b989a22ba41330719bfa2b995be02e81462af8bf6022876604c83aa21c82b61d8821e06c416b5d28229056c1c63bc409b01281c60ec8aaa05a9d6e0a081ba29c8a6609a9b463718b0e2c5815a5ad9b161e18eda2b6809a3a6860638a415b012811a0ec8aaa05a828209a81c641d8dc606e96b61c79b16040815a3139f3905ac1c609e830a05a44132cf85450c2c2020e883760ec8aaa41d84961a586a2) (ReplayFast.packedGroup 6 0x32084e6346833e082809a0489976368918e48883ba12f81063239d89048c09a00384e608281225f787b633e86f22e74123026800e139811208297720cf996600d954e5558db61f7882e65488a61318255026c4e608297720cf9966346812265d82ba05184e602641230cf8af5026c132484400f5dc966e00398a2082847a02695fe00d833e048996622e8d1a05794c63e98f9e3d8904e2bc9e11057d8a26598d1a59b811a5539556057821e64581625f78db623087ea1f78bfe65d99520ff882e229888e78741636289966346966e22e8c8205888ea72e8a5229e8a91058d2467b69185057d96622e807611e8c820c980c65f78f1a3cb81660a184ba4708c8e7d5412359b800e628809a57f97720cf803601d820a046954e5558122083832603197de3c78f5e037819e058995264584ce16e997666293e216d8ba22d396ca0f7885208e412359b800e628809a57f97720cf803601d820a046954e5559142057819e65484ce65d821e64581625f7812236d8f721f18ffa05a805a875827e09e888a103416b65496ca06d925279e868e21d89fa362895d058c00e628966e02695fe082819e65484ce65d8ba25dc833e0e08162463801a3628b4e05a89f9058ccf23458bfa071998d057d8a20cf807611e8c820378f5a3d79ae63e88122531850e5f784b604ccb7e1cd40df374909665d9102654409b00398a259b97720578cf204c809e5f783122e280de530804a082811a875871e02689f9037d77200398a204c809e5f7831201c81223dc8f5e058815e012820a046954e55580de80e995242581f687595a6227888a78781563714133058815e012800e082811a59b98a25dc802a04c99762de82ea0b880f90bac3422cb87c6250881e79683b22fa99510b8c04a68698a25dc8342082811a00a9c125b281aa00f82e26d881f60c0a1d50b8d54e5558f5a6b99f525f785b606cc512645413333ca14a36285c60c383ae27e998e5f7991604c87467134163057800e08298a259b97723208da206c82e211681610b8d66e00398a26598c825dc820a0578da206c9cba22e91c23698cf202780a25f783122e2918653082ea02641b333c811a0ec9c4606c809e5ac97dd06cd952012802a68681625699c1249496ca06a89764b09989058c04a03e8be272d415f012800e628966e320815e65988ba346924667f88ee72e81de1f09caa03e415f012800e59b98a211e977232081620c3815e0e1809e12d81b21dd8566654880242541b3082811a87584ba076415f058830e012800e082811a628966e5dc8c8255395565f780860488b8a3dc8f5e06ca1d62aa888a1039e1e057827a0989dfe2fb41b36289096654910212d94c1058c04a00398a259b977205897de02183120488f723d781b24259952207a03a04041b35dc800e62897de0c4966e02181223dc8ffa082811a320954e555a1d62fe819e21d8aaa22299520118b46103877268687c601987c9058c00e628977232085c665d84b60d0918d003d66e5dc8c82553955600395fe012819a058843a6109b9e3e28f623c281b265982e20ea83165f785c67da851265d881e6458b2e654834a6fd43ab0c383761054317793831e0bc99750b8cd9615089fa252806a04041b3058966e10e98426e78f923f78486302800e57f88ba4de99760b88cf20308ca206c8b8a5f742e300395fe058843a610966e6e78f923f7937a65d83aa3e28f0a320819a0129772553955615682e2344998e0c58ba27a99f6a204883a1829bca579431759b954e55597de7938316645849e6d6852e2e69ca10b8d66e22e843a6109b9e3e48fde1218c0a320819a3288b8a5f78776751806a1174163320800e57f819a139966e5dc954a554820214e81620c383760ea9916659a09a5f79976230848a2ff8c0a4ed984210c8a1638c87d20b58dc63e58f0603085e21bb91dd066c75e135998e0ea854a65d82e2498416300395fe59b9772310820214e99760c383766458b2e2de97de7938f723e1815e0ec80266108c0a3a286864128db215e93e1057d9165dc954e555888a57985b64f896ca0698dc215e869a277400f02f84a257f977200d966e01d8c82137815e13c820200384961558cba36383bd003c30e5dc803659b8076610851e21d800e22d88ba6598d96226895a65487c62d19c51003c486043830e5dc803601d843e05897de3cd8f320dc800e3e199160668525147d66e6108486043830e01d8026147843e05897de3cc83723e19916149ce8a4f895e61a19a71147c8b622e8962365996513cc43a1dd984280c88b622e99663658955057ceb201d8ace01a914213c820210e8776610810e1219b9e3e38f3a05782860a68f9913cc06a45084f20c38036320821e64583a60dc99760ef97de2cb8cba81f9e4d13cc30e00d80763208462030852608799160e9837265d83be5f7905e3de8f2603287c61f99952067889a610895204388b610f44df59b8c8227e806a45084f2030851e1378201147c9fa01d843a1dd984280c88b6)) (q (ReplayFast.packedGroup 6 0x29805257f805662888f6011800e02f83f6031806e45e918a0a882a64519142759937278192525f789fe2a2959e0c9906600c803a676406f01188f6015805202980be03195fe01b98a1031c3f657f99161cd821e48291420909a7a06b9a6e49440bf01495fe02980be645821e01a914102fc05602980460038c8202f917a017806a450829a451817609384b646340bf01495fe01598a2011806f0038c820e6836665d84b65f7847662189466b999523e7806e2db82c614540a7015804607189fa663876602e832e8339195024c1c676989f9014c00e01598a20118092610846e03197de037839e0e5997664580521de8f9e19289e5014c00e02f8052029861674a40a70158c8200380de0e784b665d80c65f780be6288092610846e30280461f1881e02940df03197de02f809601598a2024984211b8c0a00380520118c82179a14a1f1881e65d84b6029d9522ca80a621588760aa40c700380be06e805255395560da808e6848a3207984d285d40bf0158092610800e01498a2011966e04380be5f7836a6848bb21f1881e65d99522ca9e5a4219a8e347927d02fd66e628984211b8c0a011800e32082ca2e284e26c99176311839665d991638f8d2a662409300384420038c4665d80920e5991602f8e3e66240bf075800d024cd320034057128800e015849610d9d5e1558cba1154057610800e0158091026c0461d789fa663825202e9195015c00e00f95fe011838a0e483626458c725f7821e01f84820b68f7a3c9914203180d269e803a1f19a96654403f003838e00f4047011830e024800d011c30e00398a201195fe0d6833a65d844234d4047003805e628804659b830e320805602381025f7832a65d840a20d80f665986224704057003830e6b88056645823e0c3800e017822e6288046320954e555984202699760ca97de027a1760a591f1026c05664582325b2823e0c3800e017822e7e3998a011966e55395562d58c3a2019b9e63ba18e3e299521f188d5015c00e01798a20c3954e55583560d4832265d95fe5f7808e7a99a1228c81f2204861e27d4047003804657f830e01598a2024c4ca11340570c3835a5c29975011c00e0c3803e62880560119975015c3560ca991678197dd011d70a003403f1358202113400f5dc800e015803e01195fe025830e553955685299760c7834a06c97dd011c34e0cf831a04c403f00f820a015800e5539556011809a02f97de024813e39b409304188d21759b4e024827e3ec40bf026804600380de57f80be4a240df00f98a201597726219b8603740bf00f8046026800e62880be1cd84762e2820a0159772553955602581ba80488b62348092227856609f99523ec90961a585fa3d69fd2768904e2ff8e8232b40bf62884760519361026c03e08284c60034047003803e08284c65dc800e015809a6548046044820a628954e555828a2b58a0e6cd82761bc98922e78d760ec97de084832657f4093049828e78785f500fc0be00f95fe015800e5dc812205180de10e8f5a610877a5f780aa42e8506175997602483721509916390998e0579d92645814657f8932065821e1929295057c1121f187e6654889a01887963a4895d024c55a6908091048c4a21558cba27e871e24e87a902fc4ae003409b226806235d403f003803e02f409324e89f900fcc820668056003977281e83a214e96ca00f809233c855a129849a5f798421de82f23d69b6265d40935dc800e81e96ca00f8c82066853a01580921f1883665d8b2e2de87cd024c3a27c440570039772320996602695fe02581220588092066a07a0e8815e14e96ca65da09a00f8b2e2de9b623da90522f187c61f680fe0159951024cc82003809a57f81220589966628820a3468092368918e0bd800e659809a57f812232081626288d1a0828092368918e5dc99760128112025954e55584760599d2a1f182ae87584c62464167012977208c866a5b285a616791ca66298e611683ee09640930eb80925f784761319175058d77205898a208283420c4997602497dd058c30e5dca07a05799760c797de1299e9617f826d057e07a5b2954e5559b5a0128806112998e3639bca169998904cd8a265d90ba5f74123003809a57f80bf64597724f885b65b281a606e409b003977202f809a628812205790ba04c97de64581821a48b1e2d18b42654998a4f885b637096ca42a99ca2648569057d96632099768268b2e6344133048809a628800e5dc90ba5f7813210e984104cc31a051803604c820e4b3412302698a2048815e555800e126954e32081263238a0e0629d8a05899162ea93e1058c3a614b8472080415f5dc800e42e97de0c68036610813208799160e984c904cc48279d8f7a3c9807e031412302698a25dc99660038c8265da09a2cb8b7a0d387ea2f1908a4248ffa3c984a2080812261084c25f78372645821e848412312899765539556049849a2d28d021558c8e2c18b160069f0a09d852a37e89722638726654409b02f99660039772) (ReplayFast.packedGroup 6 0x362996a220887621e9d4265540530c38cf23008052592962658c84262e285de000cc9e0008e4642d4053300830e33c80265ed96e610980525f58d8a31c8c9e4139ac5014c8ba203851500cd99659e97ea009c0862c9401f002801e009820a008803230487764d38e720fd8ac63a7869637889de5a540471c0818d00cc01e009820a011807a36880320028022046830e3a08cf2001813e1dd894e1f18052015881e01b808e5db96264c68519023c08e59a889657e408f2ce8c022de851a421908a4138f5e3279e122e3406f5c7989e01095cd015c7c600193da015971e625989e42587ae14640573008e8201b847a015976e2de9aea146407b804854d01bdd1259a405711e8886425a0b265640531f1830e65e98a65dd805280480e2207967200a995616290960df8f5a5f89ae685640535dd830e0ee96023b1967e00d96723d98f26850404700c800a0098022082801e0c38ac60018be260280461dd934e7b78052556996a5dd999265589de21e87e24f540532f8802600887767b7801e082934e602811a0c38ac633c80060148056625953665289de47085960af818e7fb870e68b40572f887767b7805621e996e54f89de17396c5015d76a21e9765014cc02014977a523976a5d98b32277a0465a387fe42840532ce8c4a4288f6268e90965b0953627740470fd8632440894e005977e665995e21d807900fc7021004033007802608280221dd934e0468ac66ef840239c826a1144023082811a2b1801a32380220fe4027150801a00f8542006854a007830e00283f62b18e8233c800617a841a35a9d9236385761e9869e3008b222de802621d80321d887ea32a851a421904e32688ba142818e141825e2aa82de13098363a58cd900cc006300830e0dda01214288c20b740272de8006300830e1ea850a22e88c232690b6423851a1f187ea1f69d4e1d883765f4401f00283f633180326419d32007854a150801a0099d4e00f85ea7648d8e420804a086922500fcac604682d632380232b5830a07e401f0028032007820a74c9906331802227a8e1e3858e9a7fc8b1a2f69ddd008c11a00886d21bd8cc61c08ac67be803e23b88e63628a5229a83ba0f1804602c89f65af8221011d6b6704822100fccc604680227be86961bd87022b189c627b89d21ef87c202d83ba2f68d8a37f88ea36b8a5270d80e637c402333184026d48c2e7fc88ea27a87c23ab8d8a0ee83c61808191007c20a0469d326418cc62b1804a0ec814600884026d48c2e7fc89c627487c227780fa007a0ad008c146082803e09a86f66418696008802a0368675008c02203e9c1206a403f0fa86f63319906270898a1a5973a0548dee2c49fca36288ee42087c206f80f900cc11200c8542082803e011870231a4047014854201183b9014c7021ed40470fa81123318ac62f38bda80a9c5e2c68d8a1c0896a6cd9f0a1a588ce1f08a5270d89f61d2822100fc032150820a0518112331a1c26d4803e4a285d67c283ba362871500fc032150820a7f49b52870870e2c58ac604f825e59596d225b8156277857216540330448cc622d830e00283f63a08cf200180320a2857608285ea3008d9636387a61a78b7a32690b6423851a1f187ea1d8804a02580fa116a1d500cc1123318e721c09f46875826a0de400f11d85dd002c0ba484822605da1a9001c006661800e002817600c8e5e332818e00f4033002800e01182ee1cb8031011c00a00380d6484400b0038006661800a12c98a201180526639da61cb874628f99161c28675002c00a014c00e0019986484804602e818666340473a780130718eed002c00e1cb806a450865a0119262002829a45b914a38084f9002c0066618ce65fd800e498872e01a91421968a9e002954e555825e3088cde7bc8b962e98d66750801265d97de65495fe2ee853648a91be38484f9011c0066618e9e4988ed2663400b003800a051806a450830e1978682645403f335966d00ed2120bb803301a817604a9141002c30e003803200298a20358201002c03233c800e001998613f92120249d52803800a357997500cd2620c3800e14098a2080875e7338bf626e9975003c9fa071800666189fa3a78ef1002c3420d6832a57f97de0239771001c03a001800e002836200f400b00e80066288056002847a11b84ea59b8666610400b015803265998a2346803a011800e3208052002405700e800600c800e3208d22368405300c9966346803a011800e463836a0d9836e0b995fe645840665d403b00c99665f7803a6288d1a001800e32092620178df500ec00600e803f026820100ec006003803e57f8032659839228d82c1002d17681d91c9001c0326598046003844e11098a26108d1a0019e4259b4007003844e6288442610846e00c9966346805e0118c8200195fe0028da200e836a5f7877a6b1403b7f1877672a8a85002de620034007003844e6288442610846e00c996634680467788516001800a3e98f9e3c8877a03297de1fa862e65d4033))) (q (q (ReplayFast.packedGroup 6 0x45d88ee02087c279f404301d80260cf83462e4808100fd71e589977611e91cd00cccf254b8d6a764820201f820201e8032580958a57d81a202f4033080834e3748f6a414803259c96661fa851900cc076080834e009c9260249179003c00a00b4003014801e00c800e0008036014801e00283f63a097ea5b996323b880265ed83425f68d5a36280425f891c25f540270fd97ea33c8d6a764820200f400f0008036014801e00283f63a08cf2003802635a8ee2764809600c963200fd7e25f581a210e97ad00ccac67a09bd23888b022c48bae027861a1808612054973a7a1978e37a40270fd8ac637897ea7a0809e6f48e222eb861a180861227d815208d804d003c0520008036007804600396325ed917611e97e2003de826f586f6260400300d80520078e8233c800600f8032008804601280020099fe6629400359c964a3008b8a00384760004047002805200d83f633c8c121c0860e1e340330b28036014800a0fd8e8233c8006011808659e803266080ee2e1830617c8a21021c04600d8052007800a0fd8e8233c800635a8ee2764809601e8b86021967210e85f26114087009843a58f848245d404b58980265dd403f00283f600f80460128d6a00283f6011804a00d80520078e8233c80960519d9201e831e01fc64e589977606880c501ed66a65e9962068843a60f404b87f977d011c036014801e00283f63a08cf23638d92358999659e997202581a202b403f002803e0118d5a00f800a0118d8a01480220b280363a08cf20018042012971e53998a66268b3a021887621e9c46625404b0c496265dd91c25da40470fda0aa005404300280520088146082811a012803600783f62b1862271f810203f81ee0289ff223c840229a86f636295aa6d68e1a01e403f767989e0c4976d00dc052007803601182ca010820a044803e0204043002805200d804600783f6025814601f80420b2977e825831e81e99825b585ce6669abe5a5407f0b2829236387ba5df404700d80520078046082811200f808281483d9011c036014801e00283f602580a605180436908d8e023809a0a44037014801e00283f600180360118096051807e0299a42363808e02696e65f897d65f695b61fa8041029d7ea026de9602a870e1fd40970808ee217a86d2341407f011803600283f63a08cf2001807e02688f63658d92193999658287a2300967e1488f5a3da88764139052025885a0cd409b01f804600d800a0fd8e8233c800602c8d8e02680a63008072177848202d80c710e96fd02dcc02177848202d80bf10e95c502dcc02177848259f85223d6904e02580b610e983902dc8fa23640b3665960a81a80af10e984d029c07e01180360148e8233c80062e0843a22d809a02590b642c8f0a3e1920260e96fe60f897a571409b5dd996a65e897a5804097300809501fc05200782d20118036014801e002807e363808f2b1a0124a29f128748a3242b87b220f81ea29a8e9a18f407f3788d9a804928a7c4a1d228c9dda2f581ea7179cad011c036014801e00283f60018cc635a8d6235b84da5df80ee1e899725fa897a804960900dc0520118052082808e00d820e044800a008801e0fd8e8233c800600f807e026818e6cd88b601c80a62499601029cc022e2800e32695ce5fc90b5026c702044820a01484021c3801e008814611140972e28c99023c03608381120028052008820a007800600f8096023403f8048c6a7c49dda00f408f0fd808e5f88c025b997ea3a08cf256d967e1488f5a3d9904e3c9892646280d201c891206297d622d8d8a31c8c99023ccc6136a0122e096e656d807224940370028052008820a0078006874808e00d80977a5870e1ed403733c97b65b995b62ce8035023c01e874800a0148022051820a0f283f6001807e2ce808e02598a65738466176867e1948c75025c096580847645d40972ce8cf200dc0364509c3e024c2a6462408f01480473318046304407f3a08cf25df971e566807e0038e9e5dd400f300800d014c056002801e0148e6a05187121c296b636a85d1021cc022e28c4a6718c9d015ccca1c280c208280520f88146046801e0028ac61dd813e0158da202387125ad9f6e024934e277808600a9d8683096f621b40871c296b67db826206a92c20214093332817209881be0a08a521319351023c96a7c885d1015c052030813e082811a33284620028e8233c8006015896e37894fa556802a3628c0213184ba01c94b22108b2652e40571c4805203087761c2820a051801e0028ac65ad9f6e37c805624d934e277808719c85bd015c70a0028052051801e5ad80c204f877608283e2046894e01e820613184ba01580ae6e69739015c056078407b5bd85d1015c7c21574053030820a046801e002801a1b986fe1c483fe5ad8b062c5805206784a9014cb0e0308cca3689ee213d8155007c01e030820a131801e030820a33284620c3800a0fd8e8233c800612e803201498a659c97e210880567709979015c30e2f88bda) (ReplayFast.packedGroup 6 0x503805a23d90f232284fa441910e683902a4318d42007877604e841e07f814e123401f0f581ae016800a4988a9e004800249a923a30f813607f814e231924a7bc817a4898e9286d40130049142001925a0059f064dc925227f91f6000878a49a401300582a60078012478401f005820e00b800a498800249a81c247d40030008015004d25a2af800a2a78006450829a00e80120ac801a4989cce7249bfa23d922626f89ce494926a45a8e0241086f21c19a3600982164db400300e804600e804201383f6496801e00c802a2a981ca26680027db402b00a8a1200f9251011c70e7c1401f00e8042013801d010c04245082a600e9259010c0061c09f0500ac0463b58ace0a982a2012802a450864a1c18dd6010402b2b380460568ed60a99142012804e00a9c1a7799015013c6b247d404b2b386fa7c140471c49011010d14e458916e28498f500ec0064508016047800a498801600191421c387021c4803a4948ed2286803f47d91ce15891e100ec3d62a78abe2598a1e6fe8e963a699d2073403700190ed00cc2a64504007001806900ac006099401b001a15d005c00648440031dd88aa0018002889820a00a8116226806229f8a7a29c8a5a1c783e6006826209a827a0058e062c396b636887d681287927b84003030800200a800629f8a7a29c8a5a0f9826a1c8400300c802a29f80022d78c5671782b5000c03600e8cc6001802a00c80c229f8a7a29c8a5a0f9818e09aa226000850a3aa915100ec03600a8116226806200c80c229f8a7a29c8a5a0f99a1a889849100dc032030802a299830900cc02a29f8a7a2998a7229680323158cb230d80362f4a2260018a7e3ad805500dc26a00a403300a803222aa226082403329f8a6629c8a5a349812e0f3402b88988aa00688a600a89920a0402b22a801a00a8b6636f8df900ac00622a888e22680622299fb200c89d225b896600d8ea2106811a006820200a9d7203892a500dc9661fb9a9500cc8aa22388a61c79c5a2a08006889948a0308aca06380321af9152519842e5164033001a226522801a0308aca52494ea04683fa0fc82fe055402f0018331009c006044825e1dd88a21048d521904023759893e0f4816e704401f0018efa00b40173718209003c672001c1c60038006019803e1b4847d003c06600f800e00e81461b2952a006811a3948145001c03a051801e01980061d58015007dc9a003c01e042801e08a8aaa051800e34f803e09a82228028e7211f801e08a8aaa051803e09a800e34f8222008a009003c01e08a871e00f80161b3804a005801e08a871e00f8aaa088814600e875605f869a003826a22893922b486c601186ca3179a260d7846a09489b1007c03a0094017005803a0078027019803e05183c217a401f00e806600f8696007827e054401f00e8016019803e09184960b58b162c38b0604686a2011826a0518a9237b801e010801a26d4017042803e08a803a72688a209a80161ab8a6e2988e4e373401708a88ae00f82220918146822869a2c48d3e007854a6eb40070058026001977d009c03680540170058036632402300f8e7a00e81461a8869a21c907231e8756163401f00f8aaa09a803a05181c61b480261b186ca008822200c804e29780521ab801e0be947241a405300e814672685ee6ef801900cc03a051896625a803217b815613b40337058031013caaa09a8c666df86ae1b08019008c47e15480225448c6641c402704e8aaa00f81461b4804e2c3805215286ca0ed83fa009835d014cb0e0518d4e11f85ea01485320fe404f00f8aaa1b4813a09a8146010804e11f805214c82d617a8892007405305183b6008951209c9071013c54a09140432aa803e09a8146010847e15286ca31581da08240432188b162c1801e307958214f89ad007c0320078a8100ec922071803a010803e1b38766012c66e2414043010803b019814600e804a2ae85ed012c03e1b3890607183920e3854a0e2803e1b381466a9804611f804a21d8362083935a116a22601c9de6213404b00f814608a804a4d68a467bb895e0779859012c29e074403b071814600f9aa609a802e0e2839201782822aa822a3168039011c0ba1b4803d010e0ce0914007109800500fc1c60b3403b05081d21e6994100dc42a206403305280cd009c8a2082401f29994f21b6400f2ab96da41c9b46224951222b800e3178c56228801d003caae41c95121c7802200385b2172401f330801d008ccce378401f09a9afd003cbe658e808a5a5400b035800a00e40030028e82001801e00d80020038ee200c804600280063a0801e00d80020038ee200c80520088cf200f802659c964a562833e6994027002801e0148036000800e3b880063a0803200f8022010960262980760cf8025010c006002801e0148036000800e3b88e8200c803e2ce802233c8c020108da20f6804a78485223d68f5e21d904e3e894c601b989e1f18b7a303894d012c82a57340433b88e8200c803e362804257395f611e91c2)) (q (ReplayFast.packedGroup 2 0x78a3203a824a73480f2003401f0028012000926a0058006496801a48e826a706925227f8a8a0cb92265328912209887e7d0401b00280121be91ce000926a38480160cb8aaa1dd80224f9924a18a86be1d4400b00486fa473800249a8e120cb8016450802e18d800a2a783d60069262) (ReplayFast.packedGroup 1 0x480061bc80024784007005916a00d9f05000c5da004800249a80161be91ce002800675981ea496801a48e88be492893e05b9c12))))) (ReplayFast.packedGroup 0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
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
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  intro h8 h16 h26 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u17 := (R (R (R (R (zp true [7,61] [16] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126)
  have u81 := (R (R (R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u62 62) u72 72) u126 126)
  have u33 := (R (R (R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126)
  have u97 := (R (R (R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u62 62) u72 72) u126 126)
  have u60 := (R (R (R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u124 124) u126 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29706 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 33 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z1094 u81 81),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1866,(zp false [20,23,39] [] 0 0 (by decide)),Z1866,Z1866⟩,bk49.2.2.1.1.2.2⟩,⟨⟨(R Z192 u72 72),(m.conC 6 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1214,(zp false [23,53] [40] 1 0 (by decide)),Z1214,Z1214⟩,⟨Z2052,(zp false [24,53,57] [] 0 0 (by decide)),Z2052,Z2052⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u95 Z1391 95),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R u95 Z1391 95),(R u95 Z1391 95)⟩,bk43.2.1.2.1.2.1,(R u60 bk43.2.2.2.2.1.2 60)⟩,⟨⟨(R Z985 u81 81),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u95 Z1614 95),(zp false [17,20,39] [] 0 0 (by decide)),(R u95 Z1614 95),(R u95 Z1614 95)⟩,bk113.1.1.1.2.1,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u70 Z1127 70),(zp false [3,20] [40] 1 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1885,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z1885,Z1885⟩,(R (zl 53 0 [52,55,49,61,37] (by decide)) u62 62)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1240,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1240,Z1240⟩,⟨Z2087,(zp false [27,53,63] [] 0 0 (by decide)),Z2087,Z2087⟩,(zl 55 0 [54,53,63,39,23] (by decide))⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1422 60),(zp false [6,20,53] [] 0 0 (by decide)),(R u60 Z1422 60),(R u60 Z1422 60)⟩,bk45.1.2.1.2.2.1,(R u60 (zu 59 0 [63,51,27] (by decide)) 60)⟩,⟨⟨Z1002,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1002,Z1002⟩,⟨(R u16 Z1642 16),(zp false [17,24,54] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,bk49.1.2.2.2.2.1,(zb 8 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 48 5 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1161,(zp false [17,23] [46] 0 1 (by decide)),Z1161,Z1161⟩,⟨(R Z1967 u6 6),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u26 Z1308 26),(zp false [53,63] [46] 0 1 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2178,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z2178,Z2178⟩,(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R (R Z1465 u90 90) u124 124),(zp false [6,53,57] [] 0 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u109 (zl 44 1 [45,46,40,36,60,12] (by decide)) 109),(m.sepC 62 (by decide))⟩,⟨⟨Z1024,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1024,Z1024⟩,⟨Z1769,(zp false [17,39,53] [] 0 0 (by decide)),Z1769,Z1769⟩,bk49.2.1.2.1.1,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 55 0 (by decide)),Z161,Z161⟩,⟨Z1187,(zp false [18,51] [46] 0 1 (by decide)),Z1187,Z1187⟩,⟨Z2018,(zp false [23,53,54] [] 0 0 (by decide)),Z2018,Z2018⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1324 26),(zp false [3,20,27] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk107.1.2.2.2.2.2,(zp false [53,57,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R (R Z933 u81 81) u90 90),(zp true [14,19,55] [] 0 0 (by decide)),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R Z1543 u14 14) u62 62),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,(R u109 bk107.2.2.1.1.2.2 109),(zu 63 0 [62,55,47] (by decide))⟩,⟨⟨Z1040,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1040,Z1040⟩,⟨bk107.1.1.2.2.2.1,(zp false [18,23,63] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(R u60 (zu 51 0 [59,35,19] (by decide)) 60),(zb 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 35 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1099,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1099,Z1099⟩,⟨Z1873,(zp false [20,23,57] [] 0 0 (by decide)),Z1873,Z1873⟩,bk113.2.2.1.2.1⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 62 4 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1223,(zp false [23,63] [46] 0 1 (by decide)),Z1223,Z1223⟩,⟨Z2060,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z2060,Z2060⟩,(zu 55 0 [54,63,39] (by decide))⟩,⟨⟨(R u16 Z576 16),(R (R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u95 Z1397 95),(zp false [3,51,57] [] 0 0 (by decide)),(R u95 Z1397 95),(R u95 Z1397 95)⟩,(R u60 bk43.2.1.2.2.2.2 60),bk43.2.2.2.2.2.1⟩,⟨⟨Z990,(zp true [19,37,55] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u95 Z1618 95),(zp false [17,20,57] [] 0 0 (by decide)),(R u95 Z1618 95),(R u95 Z1618 95)⟩,bk113.1.1.2.2.1,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 42 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1134,(zp false [6,9] [40] 1 0 (by decide)),Z1134,Z1134⟩,⟨Z1889,(zp false [20,33,53] [] 0 0 (by decide)),Z1889,Z1889⟩,(R (zl 53 0 [55,49,61,37,21] (by decide)) u62 62)⟩,⟨⟨Z314,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),Z314,Z314⟩,⟨(R Z1250 u72 72),(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2098 u72 72),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨(R Z616 u80 80),(R (R (R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 (R u26 Z1429 26) 60),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,bk109.1.2.2.2.1,(R u60 (zl 59 0 [58,57,51,43,27] (by decide)) 60)⟩,⟨⟨Z1006,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1006,Z1006⟩,⟨(R Z1647 u31 31),(zp false [17,27,51] [] 0 0 (by decide)),(R Z1647 u31 31),(R Z1647 u31 31)⟩,bk113.1.2.1.2.2.2,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 51 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1175,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1175,Z1175⟩,⟨(R u70 Z1979 70),(zp false [23,27,63] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(zu 54 0 [52,38,22] (by decide))⟩,⟨⟨(R Z351 u72 72),(R (R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u26 Z1312 26),(zp false [3,17,20] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2201,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z2201,Z2201⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨(R u95 Z767 95),(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R Z1492 u31 31),(zp false [9,17,57] [] 0 0 (by decide)),(R Z1492 u31 31),(R Z1492 u31 31)⟩,bk45.2.1.2.2.1,(R (zl 62 0 [60,58,54,46,30] (by decide)) u31 31)⟩,⟨⟨Z1028,(zp true [26,28,62] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1775,(zp false [17,51,57] [] 0 0 (by decide)),Z1775,Z1775⟩,bk49.2.1.1.1.1,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(m.conC 2 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u95 Z1191 95),(zp false [20,27] [40] 1 0 (by decide)),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2026,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),Z2026,Z2026⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1330 26),(zp false [3,23,51] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,bk107.1.2.2.1.2.1,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z957 u17 17),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u95 Z1602 95),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),(R u95 Z1602 95),(R u95 Z1602 95)⟩,(R u16 (zu 47 0 [39,63,15] (by decide)) 16),(R u60 (zu 63 0 [59,55,31] (by decide)) 60)⟩,⟨⟨(R Z1063 u17 17),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1843,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z1843,Z1843⟩,(zu 51 1 [50,35,19] (by decide)),(zb 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 38 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1106,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1106,Z1106⟩,⟨Z1877,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z1877,Z1877⟩,bk113.2.2.2.1.1⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1227 u8 8),(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2072 u8 8),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨Z589,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),Z589,Z589⟩,⟨Z1410,(zp false [6,17,20] [] 0 0 (by decide)),Z1410,Z1410⟩,bk107.2.1.2.1.2.1,bk107.2.2.2.2.2.1⟩,⟨⟨Z994,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z994,Z994⟩,⟨(R u95 Z1622 95),(zp false [17,23,39] [] 0 0 (by decide)),(R u95 Z1622 95),(R u95 Z1622 95)⟩,bk49.1.2.1.2.2.2,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 47 0 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1148,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1148,Z1148⟩,⟨bk109.1.1.2.2.1,(zp false [20,51,57] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(zu 53 1 [55,49,21] (by decide))⟩,⟨⟨(R Z323 u8 8),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u26 Z1255 26),(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 1 [54,51,23] (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1444,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z1444,Z1444⟩,bk109.2.1.1.2.2.2,bk45.2.2.2.2.2.2⟩,⟨⟨Z1016,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1016,Z1016⟩,⟨Z1669,(zp false [17,27,63] [] 0 0 (by decide)),Z1669,Z1669⟩,bk113.1.2.2.1.2.2,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 53 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u95 Z1179 95),(zp false [17,57] [40] 1 0 (by decide)),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨(R u70 Z1985 70),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1316 26),(zp false [3,17,53] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2206,(zp false [39,53,63] [] 0 0 (by decide)),Z2206,Z2206⟩,(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u95 Z1507 95),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u95 Z1507 95),(R u95 Z1507 95)⟩,bk109.2.1.2.2.1,(R u95 (zu 62 1 [60,58,30] (by decide)) 95)⟩,⟨⟨Z1032,(zp true [26,37,47] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨(R Z1782 u97 97),(zp false [17,53,63] [] 0 0 (by decide)),(R Z1782 u97 97),(R Z1782 u97 97)⟩,bk113.2.1.2.1.1,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z177,(m.conC 8 (by decide)),Z177,Z177⟩,⟨Z1197,(zp false [20,51] [40] 1 0 (by decide)),Z1197,Z1197⟩,⟨Z2043,(zp false [24,27,63] [] 0 0 (by decide)),Z2043,Z2043⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1368,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z1368,Z1368⟩,bk107.2.1.1.2.1.1,(R u60 (zu 57 0 [59,49,41] (by decide)) 60)⟩,⟨⟨(R Z962 u17 17),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u95 Z1606 95),(zp false [17,18,23] [] 0 0 (by decide)),(R u95 Z1606 95),(R u95 Z1606 95)⟩,(R (zl 47 1 [46,45,43,39,15] (by decide)) u80 80),(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z1070,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1070,Z1070⟩,⟨Z1851,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z1851,Z1851⟩,(zu 51 1 [55,35,19] (by decide)),(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(zb 39 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z1119 u6 6),(R (R (zp true [47,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1881,(zp false [20,27,63] [] 0 0 (by decide)),Z1881,Z1881⟩,bk113.2.1.2.2.2.1⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1232,(zp false [27,57] [40] 1 0 (by decide)),Z1232,Z1232⟩,⟨Z2080,(zp false [27,51,57] [] 0 0 (by decide)),Z2080,Z2080⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨Z605,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z605,Z605⟩,⟨(R u60 (R u26 Z1417 26) 60),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u60 (R u26 Z1417 26) 60),(R u60 (R u26 Z1417 26) 60)⟩,bk107.2.1.1.2.2.1,(R u60 (zu 59 0 [58,51,27] (by decide)) 60)⟩,⟨⟨Z998,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z998,Z998⟩,⟨Z1636,(zp false [17,23,57] [] 0 0 (by decide)),Z1636,Z1636⟩,bk49.1.2.2.2.1,(zb 6 1 (by decide))⟩⟩,⟨⟨⟨Z88,(m.conC 10 (by decide)),Z88,Z88⟩,⟨Z1154,(zp false [17,18] [46] 0 1 (by decide)),Z1154,Z1154⟩,⟨(R Z1939 u97 97),(zp false [20,53,63] [] 0 0 (by decide)),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(zl 53 1 [52,55,49,37,21] (by decide))⟩,⟨⟨Z342,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72),Z342,Z342⟩,⟨(R (R Z1302 u81 81) u90 90),(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2155,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,14,62] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,bk109.1.2.1.2.2.1,bk109.2.2.2.2.1⟩,⟨⟨Z1020,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1020,Z1020⟩,⟨(R Z1754 u33 33),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(zl 49 1 [51,53,57,33,17] (by decide)),(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 54 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u95 Z1183 95),(zp false [18,20] [40] 1 0 (by decide)),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z1990,(zp false [23,33,57] [] 0 0 (by decide)),Z1990,Z1990⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨(R u26 Z469 26),(R (R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1320 26),(zp false [3,18,27] [] 0 0 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk43.1.2.1.2.2.2,(zp false [51,54,57] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(m.sepC 56 (by decide))⟩,⟨⟨Z922,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z922,Z922⟩,⟨(R u26 Z1520 26),(zp false [9,24,57] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u45 bk43.2.2.1.1.2.2 45),(m.sepC 63 (by decide))⟩,⟨⟨Z1036,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1036,Z1036⟩,⟨bk107.1.1.2.1.2.2,(zp false [18,20,57] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 25 1 (by decide))⟩⟩,⟨⟨⟨Z187,(m.conC 0 (by decide)),Z187,Z187⟩,⟨Z1206,(zp false [20,63] [46] 0 1 (by decide)),Z1206,Z1206⟩,⟨Z2048,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z2048,Z2048⟩,(m.sepC 55 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R Z1383 u31 31),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R Z1383 u31 31),(R Z1383 u31 31)⟩,bk107.2.1.1.2.1.2,(R (R (R (zl 57 1 [56,59,61,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨Z972,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z972,Z972⟩,⟨(R u95 Z1610 95),(zp false [17,18,63] [] 0 0 (by decide)),(R u95 Z1610 95),(R u95 Z1610 95)⟩,bk49.1.1.1.1.2.2,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u124 124) u126 126)⟩,⟨⟨(R Z1089 u81 81),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1859,(zp false [18,53,54] [] 0 0 (by decide)),Z1859,Z1859⟩,(R (zl 51 1 [50,49,59,35,19] (by decide)) u124 124),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 33 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1095,(zp true [35,37,55] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1867,(zp false [20,23,51] [] 0 0 (by decide)),Z1867,Z1867⟩,bk49.2.1.2.2.2.2⟩,⟨⟨(R Z193 u72 72),(zb 62 1 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1216,(zp false [23,53] [46] 0 1 (by decide)),Z1216,Z1216⟩,⟨Z2054,(zp false [24,57,63] [] 0 0 (by decide)),Z2054,Z2054⟩,(zu 55 0 [54,51,63] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u95 Z1393 95),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u95 Z1393 95),(R u95 Z1393 95)⟩,(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.2.2.1.2.1 60)⟩,⟨⟨(R Z986 u81 81),(zp true [19,35,37] [] 0 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u95 Z1615 95),(zp false [17,20,51] [] 0 0 (by decide)),(R u95 Z1615 95),(R u95 Z1615 95)⟩,bk113.1.1.1.2.2.1,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 42 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1128,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1128,Z1128⟩,⟨Z1886,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z1886,Z1886⟩,(R (zl 53 0 [52,55,49,61,21] (by decide)) u62 62)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1242,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z1242,Z1242⟩,⟨Z2089,(zp false [27,57,63] [] 0 0 (by decide)),Z2089,Z2089⟩,(zl 55 0 [54,51,63,39,23] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1423 60),(zp false [6,20,57] [] 0 0 (by decide)),(R u60 Z1423 60),(R u60 Z1423 60)⟩,bk45.2.1.1.2.2.2,(R u60 (zl 59 0 [58,57,63,51,43] (by decide)) 60)⟩,⟨⟨Z1003,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1003,Z1003⟩,⟨Z1643,(zp false [17,24,57] [] 0 0 (by decide)),Z1643,Z1643⟩,bk49.1.2.1.1.2.2,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1164,(zp false [17,24] [46] 0 1 (by decide)),Z1164,Z1164⟩,⟨Z1970,(zp false [23,27,51] [] 0 0 (by decide)),Z1970,Z1970⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1309 26),(zp false [3,6,27] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2179,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z2179,Z2179⟩,(zu 55 1 [53,39,23] (by decide))⟩,⟨⟨Z724,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨Z1466,(zp false [9,17,24] [] 0 0 (by decide)),Z1466,Z1466⟩,(m.sepC 45 (by decide)),(R (zl 62 0 [63,60,58,46,30] (by decide)) u31 31)⟩,⟨⟨Z1025,(zp true [26,28,41] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1771,(zp false [17,39,63] [] 0 0 (by decide)),Z1771,Z1771⟩,bk49.2.1.1.2.2.2,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 55 3 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u95 Z1188 95),(zp false [20,23] [40] 1 0 (by decide)),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2020,(zp false [23,53,57] [] 0 0 (by decide)),Z2020,Z2020⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1325 26),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk107.1.2.2.2.1.2,(zp false [54,57,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk113.2.2.2.2.2.1⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u95 Z1599 95),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),(R u95 Z1599 95),(R u95 Z1599 95)⟩,(R u109 bk107.2.2.1.2.1.1 109),(zu 63 0 [62,55,31] (by decide))⟩,⟨⟨Z1041,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1041,Z1041⟩,⟨Z1837,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z1837,Z1837⟩,(zl 51 0 [50,49,55,35,19] (by decide)),(zb 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 35 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1100,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1100,Z1100⟩,⟨Z1874,(zp false [20,23,63] [] 0 0 (by decide)),Z1874,Z1874⟩,bk113.2.2.1.1.2.2⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 62 5 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1224 u8 8),(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2061,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z2061,Z2061⟩,(zu 55 0 [54,63,23] (by decide))⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u95 Z1399 95),(zp false [3,51,63] [] 0 0 (by decide)),(R u95 Z1399 95),(R u95 Z1399 95)⟩,(R u60 bk43.2.1.1.2.2.2 60),bk107.2.2.2.1.1⟩,⟨⟨Z991,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z991,Z991⟩,⟨(R u95 Z1619 95),(zp false [17,20,63] [] 0 0 (by decide)),(R u95 Z1619 95),(R u95 Z1619 95)⟩,bk113.1.2.1.1.1,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u70 Z1137 70),(zp false [6,17] [40] 1 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨bk45.1.1.2.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zu 53 1 [52,55,37] (by decide))⟩,⟨⟨Z315,(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),Z315,Z315⟩,⟨(R Z1251 u72 72),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2099 u72 72),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(zu 55 1 [54,53,23] (by decide))⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1431 60),(zp false [6,24,57] [] 0 0 (by decide)),(R u60 Z1431 60),(R u60 Z1431 60)⟩,bk109.2.1.1.1.1,(R u60 (zl 59 0 [58,63,51,43,27] (by decide)) 60)⟩,⟨⟨Z1007,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1007,Z1007⟩,⟨(R u95 Z1656 95),(zp false [17,27,53] [] 0 0 (by decide)),(R u95 Z1656 95),(R u95 Z1656 95)⟩,bk113.1.2.1.2.2.1,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 51 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u95 Z1176 95),(zp false [17,51] [46] 0 1 (by decide)),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1980,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z1980,Z1980⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z352,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),Z352,Z352⟩,⟨(R u26 Z1313 26),(zp false [3,17,23] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2202,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z2202,Z2202⟩,(zu 55 1 [63,39,23] (by decide))⟩,⟨⟨(R Z772 u80 80),(zp true [11,31,35] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1503 95),(zp false [9,17,63] [] 0 0 (by decide)),(R u95 Z1503 95),(R u95 Z1503 95)⟩,bk109.2.2.1.1.1,(R u95 (zu 62 1 [63,60,30] (by decide)) 95)⟩,⟨⟨Z1029,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1029,Z1029⟩,⟨(R Z1779 u97 97),(zp false [17,51,63] [] 0 0 (by decide)),(R Z1779 u97 97),(R Z1779 u97 97)⟩,bk113.2.1.2.1.2.2,(zb 21 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 59 0 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u95 Z1192 95),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2032,(zp false [24,27,51] [] 0 0 (by decide)),Z2032,Z2032⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z512,(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),Z512,Z512⟩,⟨(R u26 Z1331 26),(zp false [3,23,53] [] 0 0 (by decide)),(R u26 Z1331 26),(R u26 Z1331 26)⟩,bk107.1.2.2.1.2.2,(m.sepC 57 (by decide))⟩,⟨⟨(R Z958 u17 17),(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u95 Z1603 95),(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),(R u95 Z1603 95),(R u95 Z1603 95)⟩,(zl 47 0 [46,45,43,39,63] (by decide)),(R u60 (zu 63 0 [59,47,31] (by decide)) 60)⟩,⟨⟨(R Z1064 u17 17),(R (R (zp true [28,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1847,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z1847,Z1847⟩,(zu 51 1 [49,55,35] (by decide)),(zb 29 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1108,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1108,Z1108⟩,⟨Z1878,(zp false [20,27,51] [] 0 0 (by decide)),Z1878,Z1878⟩,bk113.2.2.1.2.2.2⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1228,(zp false [27,51] [40] 1 0 (by decide)),Z1228,Z1228⟩,⟨Z2076,(zp false [27,33,63] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨Z593,(R (R (R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),Z593,Z593⟩,⟨Z1413,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z1413,Z1413⟩,bk107.2.1.2.1.1,bk107.2.2.1.2.2.1⟩,⟨⟨Z995,(zp true [19,47,62] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R u95 Z1623 95),(zp false [17,23,51] [] 0 0 (by decide)),(R u95 Z1623 95),(R u95 Z1623 95)⟩,bk49.1.2.2.1.1,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 47 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1149,(zp false [6,53] [46] 0 1 (by decide)),Z1149,Z1149⟩,⟨bk109.1.1.2.1.2,(zp false [20,51,63] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(zu 53 1 [55,37,21] (by decide))⟩,⟨⟨(R Z324 u8 8),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1267,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z1267,Z1267⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1445,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z1445,Z1445⟩,bk109.2.1.1.1.2,bk45.2.2.2.2.1.2⟩,⟨⟨Z1017,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1017,Z1017⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,bk113.2.1.1.1.1,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 53 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1180,(zp false [17,57] [46] 0 1 (by decide)),Z1180,Z1180⟩,⟨(R u70 Z1987 70),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u70 Z1987 70),(R u70 Z1987 70)⟩,(zl 54 0 [55,52,62,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1317 26),(zp false [3,17,54] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨bk43.1.2.2.2.2.2,(zp false [39,57,63] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1509,(zp false [9,23,57] [] 0 0 (by decide)),Z1509,Z1509⟩,(R u109 (R u78 (zu 45 1 [44,41,13] (by decide)) 78) 109),(R u95 (zu 62 1 [60,54,30] (by decide)) 95)⟩,⟨⟨Z1033,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1033,Z1033⟩,⟨Z1784,(zp false [17,57,63] [] 0 0 (by decide)),Z1784,Z1784⟩,bk113.2.1.1.1.2.2,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Z181,(zb 59 3 (by decide)),Z181,Z181⟩,⟨Z1201,(zp false [20,53] [40] 1 0 (by decide)),Z1201,Z1201⟩,⟨Z2044,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z2044,Z2044⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1374,(zp false [3,27,51] [] 0 0 (by decide)),Z1374,Z1374⟩,bk107.2.1.1.1.2.1,(R u60 (R u26 (zu 57 0 [59,41,25] (by decide)) 26) 60)⟩,⟨⟨Z967,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z967,Z967⟩,⟨(R u95 Z1607 95),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u95 Z1607 95),(R u95 Z1607 95)⟩,(R (zl 47 1 [46,45,43,63,15] (by decide)) u80 80),(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨Z1076,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1076,Z1076⟩,⟨Z1853,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z1853,Z1853⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u124 124),(zb 31 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(zb 41 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1122,(zp true [47,55,62] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1882,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z1882,Z1882⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1234,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1234,Z1234⟩,⟨Z2081,(zp false [27,51,63] [] 0 0 (by decide)),Z2081,Z2081⟩,(zu 55 0 [51,63,23] (by decide))⟩,⟨⟨Z606,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),Z606,Z606⟩,⟨Z1419,(zp false [6,18,53] [] 0 0 (by decide)),Z1419,Z1419⟩,bk45.1.2.2.2.2.2,(R u60 (zu 59 0 [57,63,51] (by decide)) 60)⟩,⟨⟨Z999,(zp true [21,22,35] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u16 Z1637 16),(zp false [17,23,63] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,bk49.1.2.2.1.2.2,(zb 6 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 48 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1155,(zp false [17,20] [40] 1 0 (by decide)),Z1155,Z1155⟩,⟨Z1943,(zp false [20,57,63] [] 0 0 (by decide)),Z1943,Z1943⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z343,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),Z343,Z343⟩,⟨(R (R Z1304 u81 81) u90 90),(zp false [51,57] [40] 1 0 (by decide)),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2175,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,19,26] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1462 u90 90) u124 124),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,bk109.1.2.1.2.1,bk109.2.2.1.2.2.1⟩,⟨⟨Z1021,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1021,Z1021⟩,⟨(R Z1755 u33 33),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(m.sepC 50 (by decide)),(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 54 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1184,(zp false [18,27] [46] 0 1 (by decide)),Z1184,Z1184⟩,⟨Z1996,(zp false [23,51,53] [] 0 0 (by decide)),Z1996,Z1996⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨(R u26 Z475 26),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1321 26),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨bk43.2.1.1.2.1.2,(zp false [51,57,63] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 56 0 [57,58,60,40,24] (by decide))⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1521,(zp false [9,24,63] [] 0 0 (by decide)),Z1521,Z1521⟩,(R u45 bk43.2.2.1.2.1.1 45),(R u60 (zu 63 0 [62,59,55] (by decide)) 60)⟩,⟨⟨Z1037,(zp true [26,47,62] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(m.sepC 51 (by decide)),(zb 26 0 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(m.conC 1 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1208,(zp false [23,27] [40] 1 0 (by decide)),Z1208,Z1208⟩,⟨Z2049,(zp false [24,33,57] [] 0 0 (by decide)),Z2049,Z2049⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1385 u31 31),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R Z1385 u31 31),(R Z1385 u31 31)⟩,(R u107 (zl 42 1 [43,40,46,34,58,10] (by decide)) 107),(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90) u124 124)⟩,⟨⟨Z979,(zp true [19,26,31] [] 0 0 (by decide)),Z979,Z979⟩,⟨(R u95 Z1611 95),(zp false [17,20,23] [] 0 0 (by decide)),(R u95 Z1611 95),(R u95 Z1611 95)⟩,bk49.1.1.1.2.1,(R (zl 63 1 [62,61,55,47,31] (by decide)) u126 126)⟩,⟨⟨(R Z1090 u81 81),(zp true [31,47,62] [] 0 0 (by decide)),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1862,(zp false [18,57,63] [] 0 0 (by decide)),Z1862,Z1862⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u124 124),(zb 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 34 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1096,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1096,Z1096⟩,⟨Z1869,(zp false [20,23,53] [] 0 0 (by decide)),Z1869,Z1869⟩,bk49.2.2.1.2.1⟩,⟨⟨Z194,(zb 62 2 (by decide)),Z194,Z194⟩,⟨Z1219,(zp false [23,57] [40] 1 0 (by decide)),Z1219,Z1219⟩,⟨Z2055,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z2055,Z2055⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨Z559,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Z559,Z559⟩,⟨Z1394,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z1394,Z1394⟩,bk43.2.1.2.1.1,bk43.2.2.2.1.1⟩,⟨⟨(R Z988 u81 81),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u95 Z1616 95),(zp false [17,20,53] [] 0 0 (by decide)),(R u95 Z1616 95),(R u95 Z1616 95)⟩,bk113.1.1.1.2.2.2,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 42 1 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u70 Z1131 70),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1887,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z1887,Z1887⟩,(zl 53 0 [52,55,49,37,21] (by decide))⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1245,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),Z1245,Z1245⟩,⟨Z2092,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z2092,Z2092⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R Z614 u80 80),(R (R (R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 (R u26 Z1426 26) 60),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,(R u45 (zl 44 0 [45,46,40,36,60,12] (by decide)) 45),(R u60 (zl 59 0 [58,57,63,51,27] (by decide)) 60)⟩,⟨⟨Z1004,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1004,Z1004⟩,⟨(R u16 Z1644 16),(zp false [17,24,63] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,bk113.1.2.2.1.1,(zb 11 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 51 1 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1167,(zp false [17,27] [46] 0 1 (by decide)),Z1167,Z1167⟩,⟨(R u70 Z1973 70),(zp false [23,27,53] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨(R Z349 u72 72),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1310 26),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2197,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z2197,Z2197⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨(R Z750 u31 31),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R Z1487 u31 31),(zp false [9,17,27] [] 0 0 (by decide)),(R Z1487 u31 31),(R Z1487 u31 31)⟩,bk45.2.2.1.1.2.1,(R (zl 62 0 [63,60,54,46,30] (by decide)) u31 31)⟩,⟨⟨Z1026,(zp true [26,28,47] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z1772,(zp false [17,51,53] [] 0 0 (by decide)),Z1772,Z1772⟩,bk49.2.1.1.1.2.1,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(m.conC 9 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u95 Z1189 95),(zp false [20,23] [46] 0 1 (by decide)),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2023,(zp false [23,53,63] [] 0 0 (by decide)),Z2023,Z2023⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1326 26),(zp false [3,20,53] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,bk107.2.1.1.1.1,bk113.2.2.2.2.1.2⟩,⟨⟨Z936,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨(R u95 Z1600 95),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u95 Z1600 95),(R u95 Z1600 95)⟩,(R u109 bk107.2.2.1.1.2.1 109),(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨Z1042,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1042,Z1042⟩,⟨Z1840,(zp false [18,27,51] [] 0 0 (by decide)),Z1840,Z1840⟩,(zu 51 1 [50,55,35] (by decide)),(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 37 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1102,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1102,Z1102⟩,⟨Z1875,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z1875,Z1875⟩,bk113.2.2.1.1.2.1⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1225 u8 8),(zp false [24,57] [46] 0 0 (by decide)),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2063,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z2063,Z2063⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨Z579,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z579,Z579⟩,⟨(R u95 Z1403 95),(zp false [3,57,63] [] 0 0 (by decide)),(R u95 Z1403 95),(R u95 Z1403 95)⟩,(R u60 bk43.2.2.1.1.1 60),bk107.2.2.1.2.2.2⟩,⟨⟨Z992,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z992,Z992⟩,⟨(R u95 Z1620 95),(zp false [17,23,27] [] 0 0 (by decide)),(R u95 Z1620 95),(R u95 Z1620 95)⟩,(R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113),(zb 3 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 44 4 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u70 Z1140 70),(zp false [6,17] [46] 0 1 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨bk45.1.1.2.2.2.1,(zp false [20,39,63] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(zu 53 1 [52,55,21] (by decide))⟩,⟨⟨Z320,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),Z320,Z320⟩,⟨(R Z1252 u72 72),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2100 u72 72),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u60 Z1432 60),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R u60 Z1432 60),(R u60 Z1432 60)⟩,bk109.1.2.2.1.2,(R u60 (zl 59 0 [57,63,51,43,27] (by decide)) 60)⟩,⟨⟨Z1008,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1008,Z1008⟩,⟨(R u95 Z1658 95),(zp false [17,27,54] [] 0 0 (by decide)),(R u95 Z1658 95),(R u95 Z1658 95)⟩,bk113.1.2.2.2.2.1,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 53 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1177,(zp false [17,53] [40] 1 0 (by decide)),Z1177,Z1177⟩,⟨(R u70 Z1982 70),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(zl 54 0 [55,52,50,62,38] (by decide))⟩,⟨⟨Z406,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72),Z406,Z406⟩,⟨(R u26 Z1314 26),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2203,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z2203,Z2203⟩,(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨(R u16 Z783 16),(zp true [11,35,41] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u95 Z1505 95),(zp false [9,20,23] [] 0 0 (by decide)),(R u95 Z1505 95),(R u95 Z1505 95)⟩,bk109.2.1.2.2.2.2,(R u95 (zu 62 1 [63,58,30] (by decide)) 95)⟩,⟨⟨Z1030,(zp true [26,31,62] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨(R Z1780 u97 97),(zp false [17,53,54] [] 0 0 (by decide)),(R Z1780 u97 97),(R Z1780 u97 97)⟩,bk113.2.1.2.2.1,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z175,(zb 59 1 (by decide)),Z175,Z175⟩,⟨Z1193,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1193,Z1193⟩,⟨Z2035,(zp false [24,27,54] [] 0 0 (by decide)),Z2035,Z2035⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1360,(zp false [3,23,57] [] 0 0 (by decide)),Z1360,Z1360⟩,bk107.1.2.2.1.1,(R u60 (zu 57 0 [56,59,41] (by decide)) 60)⟩,⟨⟨(R Z959 u17 17),(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u95 Z1604 95),(zp false [9,39,63] [] 0 0 (by decide)),(R u95 Z1604 95),(R u95 Z1604 95)⟩,(zu 47 1 [43,39,63] (by decide)),(zu 63 0 [55,47,31] (by decide))⟩,⟨⟨(R Z1065 u17 17),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1849,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z1849,Z1849⟩,(zu 51 1 [49,55,19] (by decide)),(zb 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(zb 38 3 (by decide)),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1110,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1110,Z1110⟩,⟨Z1879,(zp false [20,27,53] [] 0 0 (by decide)),Z1879,Z1879⟩,bk113.2.2.1.2.2.1⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1229,(zp false [27,51] [46] 0 1 (by decide)),Z1229,Z1229⟩,⟨Z2077,(zp false [27,39,63] [] 0 0 (by decide)),Z2077,Z2077⟩,(zu 55 0 [53,63,39] (by decide))⟩,⟨⟨Z594,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),Z594,Z594⟩,⟨(R u26 Z1414 26),(zp false [6,17,53] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,bk107.2.1.2.2.2.1,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨Z996,(R (R (zp true [19,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z996,Z996⟩,⟨(R u95 Z1624 95),(zp false [17,23,53] [] 0 0 (by decide)),(R u95 Z1624 95),(R u95 Z1624 95)⟩,bk49.1.2.1.2.2.1,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 47 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1151,(zp false [9,20] [40] 1 0 (by decide)),Z1151,Z1151⟩,⟨bk109.1.1.2.2.2.2,(zp false [20,53,54] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u126 126)⟩,⟨⟨(R Z325 u8 8),(R (R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1293,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z1293,Z1293⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 1 [54,63,23] (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1447,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z1447,Z1447⟩,bk109.1.2.1.2.2.2,bk109.2.2.2.2.2.2⟩,⟨⟨Z1018,(zp true [22,37,47] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1731,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z1731,Z1731⟩,bk113.1.2.2.2.2.2,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 53 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1181,(zp false [17,63] [40] 1 0 (by decide)),Z1181,Z1181⟩,⟨(R u70 Z1988 70),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(zl 54 0 [55,50,62,38,22] (by decide))⟩,⟨⟨Z455,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72),Z455,Z455⟩,⟨(R u26 Z1318 26),(zp false [3,17,63] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨bk43.1.2.2.2.1.2,(zp false [51,53,57] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨(R u26 Z894 26),(zp true [11,41,47] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1510,(zp false [9,24,27] [] 0 0 (by decide)),Z1510,Z1510⟩,(R u109 (R u78 (zu 45 1 [44,37,13] (by decide)) 78) 109),(R u95 (zu 62 1 [58,54,30] (by decide)) 95)⟩,⟨⟨Z1034,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1034,Z1034⟩,⟨bk43.1.1.2.1.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.2.1.1.2.2.2,(zb 23 3 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 59 4 (by decide)),Z182,Z182⟩,⟨Z1203,(zp false [20,53] [46] 0 1 (by decide)),Z1203,Z1203⟩,⟨Z2046,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z2046,Z2046⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1381 u31 31),(zp false [3,27,54] [] 0 0 (by decide)),(R Z1381 u31 31),(R Z1381 u31 31)⟩,bk107.1.2.1.2.2.2,(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126)⟩,⟨⟨Z968,(zp true [19,22,38] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R u95 Z1608 95),(zp false [17,18,51] [] 0 0 (by decide)),(R u95 Z1608 95),(R u95 Z1608 95)⟩,(R (zl 47 1 [46,45,39,63,15] (by decide)) u80 80),(zu 63 1 [55,47,31] (by decide))⟩,⟨⟨Z1077,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1077,Z1077⟩,⟨Z1856,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z1856,Z1856⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u124 124),(zb 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u70 Z1124 70),(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1883,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z1883,Z1883⟩,(m.sepC 53 (by decide))⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1236,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z1236,Z1236⟩,⟨Z2083,(zp false [27,53,54] [] 0 0 (by decide)),Z2083,Z2083⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨Z607,(R (R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),Z607,Z607⟩,⟨(R u60 Z1420 60),(zp false [6,18,57] [] 0 0 (by decide)),(R u60 Z1420 60),(R u60 Z1420 60)⟩,bk45.2.1.1.1.1,(R u60 (zu 59 0 [57,63,27] (by decide)) 60)⟩,⟨⟨Z1000,(zp true [21,22,37] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u16 Z1639 16),(zp false [17,24,27] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,bk49.1.2.2.1.2.1,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(zb 48 1 (by decide)),bk1.2.1.1.2.2.2,bk1.2.1.1.2.2.2⟩,⟨Z1158,(zp false [17,20] [46] 0 1 (by decide)),Z1158,Z1158⟩,⟨Z1955,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z1955,Z1955⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z344,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),Z344,Z344⟩,⟨(R (R Z1305 u81 81) u90 90),(zp false [53,57] [40] 1 0 (by decide)),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2176,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z2176,Z2176⟩,(zu 55 1 [53,51,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [11,19,31] [] 0 0 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,bk109.1.2.1.1.2,bk109.2.2.1.2.1⟩,⟨⟨Z1022,(zp true [22,47,62] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨(R Z1756 u33 33),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R Z1756 u33 33),(R Z1756 u33 33)⟩,bk49.2.1.2.1.2.1,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨Z139,(m.conC 3 (by decide)),Z139,Z139⟩,⟨(R u95 Z1185 95),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2006,(zp false [23,51,54] [] 0 0 (by decide)),Z2006,Z2006⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨(R u26 Z479 26),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1322 26),(zp false [3,18,51] [] 0 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2225 43),(zp false [53,54,57] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u26 Z1524 26),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u45 bk43.2.2.1.1.2.1 45),(R u60 (zu 63 0 [62,59,47] (by decide)) 60)⟩,⟨⟨Z1038,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1038,Z1038⟩,⟨bk107.1.1.2.2.1.1,(zp false [18,23,51] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(R u60 (zu 51 0 [55,59,35] (by decide)) 60),(zb 26 1 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(m.conC 7 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1210,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1210,Z1210⟩,⟨Z2050,(zp false [24,51,57] [] 0 0 (by decide)),Z2050,Z2050⟩,(zu 55 0 [54,53,63] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u95 Z1387 95),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u95 Z1387 95),(R u95 Z1387 95)⟩,(m.sepC 43 (by decide)),(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨(R Z983 u81 81),(zp true [19,28,31] [] 0 0 (by decide)),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u95 Z1612 95),(zp false [17,20,27] [] 0 0 (by decide)),(R u95 Z1612 95),(R u95 Z1612 95)⟩,bk49.1.1.2.1.2.1,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u124 124) u126 126)⟩,⟨⟨(R Z1091 u81 81),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1863,(zp false [20,23,27] [] 0 0 (by decide)),Z1863,Z1863⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u124 124),(zb 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(zb 35 0 (by decide)),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1097,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1097,Z1097⟩,⟨Z1870,(zp false [20,23,54] [] 0 0 (by decide)),Z1870,Z1870⟩,bk49.2.1.2.2.1⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1222 u8 8),(zp false [23,63] [40] 1 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2057,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z2057,Z2057⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨Z565,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),Z565,Z565⟩,⟨Z1395,(zp false [3,51,54] [] 0 0 (by decide)),Z1395,Z1395⟩,bk43.2.1.2.2.2.1,bk43.2.2.1.2.2.2⟩,⟨⟨Z989,(zp true [19,37,47] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u95 Z1617 95),(zp false [17,20,54] [] 0 0 (by decide)),(R u95 Z1617 95),(R u95 Z1617 95)⟩,bk113.1.1.2.1.2.2,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 42 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u70 Z1133 70),(zp false [3,33] [40] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1888,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z1888,Z1888⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u62 62)⟩,⟨⟨Z300,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),Z300,Z300⟩,⟨(R Z1248 u72 72),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2097 u72 72),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨Z615,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),Z615,Z615⟩,⟨(R u60 (R u26 Z1428 26) 60),(zp false [6,23,57] [] 0 0 (by decide)),(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,bk109.1.2.2.2.2.1,(R u60 (zl 59 0 [58,57,63,43,27] (by decide)) 60)⟩,⟨⟨Z1005,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1005,Z1005⟩,⟨(R u16 Z1645 16),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u16 Z1645 16),(R u16 Z1645 16)⟩,bk113.1.2.2.1.2.1,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 51 2 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R Z1172 u31 31),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u70 Z1976 70),(zp false [23,27,57] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨(R Z350 u72 72),(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u26 Z1311 26),(zp false [3,17,18] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2198,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z2198,Z2198⟩,(zu 55 1 [51,63,23] (by decide))⟩,⟨⟨(R u95 Z764 95),(zp true [11,26,62] [] 0 0 (by decide)),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R Z1488 u31 31),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R Z1488 u31 31),(R Z1488 u31 31)⟩,bk45.2.2.1.1.1,(R (zl 62 0 [63,58,54,46,30] (by decide)) u31 31)⟩,⟨⟨Z1027,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1027,Z1027⟩,⟨Z1774,(zp false [17,51,54] [] 0 0 (by decide)),Z1774,Z1774⟩,bk49.2.1.1.2.2.1,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 56 1 (by decide)),Z165,Z165⟩,⟨Z1190,(zp false [20,24] [40] 1 0 (by decide)),Z1190,Z1190⟩,⟨Z2025,(zp false [23,57,63] [] 0 0 (by decide)),Z2025,Z2025⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨(R u78 Z503 78),(R (R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u62 62) u72 72) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1327 26),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u26 Z1327 26),(R u26 Z1327 26)⟩,bk107.1.2.2.2.1.1,bk113.2.2.2.2.2.2⟩,⟨⟨Z941,(zp true [14,35,55] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u95 Z1601 95),(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),(R u95 Z1601 95),(R u95 Z1601 95)⟩,(m.sepC 47 (by decide)),(R u60 (zu 63 0 [59,55,47] (by decide)) 60)⟩,⟨⟨Z1044,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1044,Z1044⟩,⟨Z1841,(zp false [18,27,63] [] 0 0 (by decide)),Z1841,Z1841⟩,(zu 51 1 [50,55,19] (by decide)),(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 37 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1104,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1104,Z1104⟩,⟨Z1876,(zp false [20,24,57] [] 0 0 (by decide)),Z1876,Z1876⟩,bk113.2.2.1.1.1⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R Z1226 u8 8),(zp false [24,57] [46] 0 1 (by decide)),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2066,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),Z2066,Z2066⟩,(zu 55 0 [53,51,63] (by decide))⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u95 Z1404 95),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),(R u95 Z1404 95),(R u95 Z1404 95)⟩,bk107.2.1.2.1.2.2,bk107.2.2.2.2.2.2⟩,⟨⟨Z993,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z993,Z993⟩,⟨(R u95 Z1621 95),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u95 Z1621 95),(R u95 Z1621 95)⟩,(m.sepC 49 (by decide)),(zb 3 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(m.conC 4 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R Z1143 u94 94),(zp false [6,20] [40] 1 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨bk109.1.1.2.1.1,(zp false [20,51,53] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(zu 53 1 [55,49,37] (by decide))⟩,⟨⟨(R Z321 u8 8),(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1253 u72 72),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2101 u72 72),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u60 Z1433 60),(zp false [6,27,63] [] 0 0 (by decide)),(R u60 Z1433 60),(R u60 Z1433 60)⟩,bk109.2.1.1.2.1,(m.sepC 60 (by decide))⟩,⟨⟨Z1009,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1009,Z1009⟩,⟨(R u95 Z1660 95),(zp false [17,27,57] [] 0 0 (by decide)),(R u95 Z1660 95),(R u95 Z1660 95)⟩,bk113.1.2.2.2.1,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1178,(zp false [17,53] [46] 0 1 (by decide)),Z1178,Z1178⟩,⟨(R u70 Z1984 70),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨Z429,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72),Z429,Z429⟩,⟨(R u26 Z1315 26),(zp false [3,17,51] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2204,(zp false [33,57,63] [] 0 0 (by decide)),Z2204,Z2204⟩,(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u95 Z1506 95),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u95 Z1506 95),(R u95 Z1506 95)⟩,(R u109 (R u78 (zu 45 1 [44,47,13] (by decide)) 78) 109),(R u95 (zu 62 1 [63,54,30] (by decide)) 95)⟩,⟨⟨Z1031,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1031,Z1031⟩,⟨(R Z1781 u97 97),(zp false [17,53,57] [] 0 0 (by decide)),(R Z1781 u97 97),(R Z1781 u97 97)⟩,bk113.2.1.2.1.2.1,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 59 2 (by decide)),Z176,Z176⟩,⟨(R u95 Z1194 95),(zp false [20,33] [40] 1 0 (by decide)),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2038,(zp false [24,27,57] [] 0 0 (by decide)),Z2038,Z2038⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1362,(zp false [3,23,63] [] 0 0 (by decide)),Z1362,Z1362⟩,bk107.2.1.1.1.2.2,(R u26 (zu 57 0 [56,41,25] (by decide)) 26)⟩,⟨⟨(R Z960 u17 17),(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u95 Z1605 95),(zp false [17,18,20] [] 0 0 (by decide)),(R u95 Z1605 95),(R u95 Z1605 95)⟩,(zl 47 1 [46,45,43,39,63] (by decide)),(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨(R Z1068 u17 17),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨Z1850,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z1850,Z1850⟩,(zu 51 1 [49,35,19] (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 38 4 (by decide)),Z35,Z35⟩,⟨Z1113,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1113,Z1113⟩,⟨Z1880,(zp false [20,27,57] [] 0 0 (by decide)),Z1880,Z1880⟩,bk113.2.1.2.2.2.2⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1231,(zp false [27,53] [40] 1 0 (by decide)),Z1231,Z1231⟩,⟨Z2078,(zp false [27,51,53] [] 0 0 (by decide)),Z2078,Z2078⟩,(zu 55 0 [53,63,23] (by decide))⟩,⟨⟨Z599,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z599,Z599⟩,⟨(R u26 Z1416 26),(zp false [6,17,57] [] 0 0 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,bk107.2.1.2.2.1.2,(R u60 (zu 59 0 [58,57,63] (by decide)) 60)⟩,⟨⟨Z997,(zp true [19,55,62] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1625,(zp false [17,23,54] [] 0 0 (by decide)),Z1625,Z1625⟩,bk49.1.2.1.2.1,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 47 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1152,(zp false [9,23] [40] 1 0 (by decide)),Z1152,Z1152⟩,⟨bk109.1.1.2.2.2.1,(zp false [20,53,57] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u126 126)⟩,⟨⟨Z341,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),Z341,Z341⟩,⟨(R (R Z1301 u81 81) u90 90),(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1456,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z1456,Z1456⟩,bk109.1.2.2.1.1,bk109.2.2.2.2.2.1⟩,⟨⟨Z1019,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1019,Z1019⟩,⟨Z1742,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z1742,Z1742⟩,bk113.1.2.1.2.1,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 54 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u95 Z1182 95),(zp false [17,63] [46] 0 1 (by decide)),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨(R u70 Z1989 70),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),(R u70 Z1989 70),(R u70 Z1989 70)⟩,(zl 54 0 [52,50,62,38,22] (by decide))⟩,⟨⟨Z459,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u72 72),Z459,Z459⟩,⟨(R u26 Z1319 26),(zp false [3,18,23] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨bk43.2.1.1.1.1,(zp false [51,53,63] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨(R Z906 u17 17),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1517 u94 94),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u45 bk43.2.2.1.2.1.2 45),(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z1035,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1035,Z1035⟩,⟨(R Z1807 u33 33),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R Z1807 u33 33),(R Z1807 u33 33)⟩,bk113.2.1.1.1.2.1,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨Z183,(zb 59 5 (by decide)),Z183,Z183⟩,⟨Z1205,(zp false [20,57] [40] 1 0 (by decide)),Z1205,Z1205⟩,⟨Z2047,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z2047,Z2047⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1382 u31 31),(zp false [3,27,63] [] 0 0 (by decide)),(R Z1382 u31 31),(R Z1382 u31 31)⟩,bk107.1.2.1.2.2.1,(R (R (R (zl 57 1 [56,59,61,49,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨Z970,(zp true [19,22,55] [] 0 0 (by decide)),Z970,Z970⟩,⟨(R u95 Z1609 95),(zp false [17,18,54] [] 0 0 (by decide)),(R u95 Z1609 95),(R u95 Z1609 95)⟩,(R (zl 47 1 [46,43,39,63,15] (by decide)) u80 80),(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124) u126 126)⟩,⟨⟨Z1082,(zp true [31,47,55] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1858,(zp false [18,51,54] [] 0 0 (by decide)),Z1858,Z1858⟩,(zl 51 1 [50,49,55,35,19] (by decide)),(zb 31 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.1.2.2,(zb 41 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1125,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1125,Z1125⟩,⟨Z1884,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z1884,Z1884⟩,(zu 53 0 [55,37,21] (by decide))⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1238,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1238,Z1238⟩,⟨Z2086,(zp false [27,53,57] [] 0 0 (by decide)),Z2086,Z2086⟩,(zu 55 0 [63,39,23] (by decide))⟩,⟨⟨Z611,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),Z611,Z611⟩,⟨Z1421,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z1421,Z1421⟩,bk45.1.2.2.1.2.2,(R u60 (zu 59 0 [57,51,27] (by decide)) 60)⟩,⟨⟨Z1001,(zp true [21,22,41] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨(R u16 Z1641 16),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u16 Z1641 16),(R u16 Z1641 16)⟩,bk49.1.2.2.2.2.2,(zb 6 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 48 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1160,(zp false [17,23] [40] 1 0 (by decide)),Z1160,Z1160⟩,⟨(R Z1965 u6 6),(zp false [23,24,57] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u126 126)⟩,⟨⟨Z345,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),Z345,Z345⟩,⟨(R Z1306 u81 81),(zp false [53,63] [40] 1 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2177,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z2177,Z2177⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [11,19,41] [] 0 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1464 u124 124),(zp false [6,53,54] [] 0 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,bk109.2.1.2.1.1,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨Z1023,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1023,Z1023⟩,⟨Z1768,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z1768,Z1768⟩,bk49.2.1.2.1.2.2,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 54 5 (by decide)),Z141,Z141⟩,⟨Z1186,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1186,Z1186⟩,⟨Z2017,(zp false [23,51,57] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1323 26),(zp false [3,18,54] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨bk107.1.2.2.2.2.1,(zp false [53,54,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R Z932 u81 81),(zp true [14,19,35] [] 0 0 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u26 Z1530 26),(zp false [9,27,57] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,(R u109 bk107.2.2.1.2.1.2 109),(R u60 (zu 63 0 [62,59,31] (by decide)) 60)⟩,⟨⟨Z1039,(zp true [26,55,62] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨bk107.1.1.2.2.2.2,(zp false [18,23,57] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(R u60 (zu 51 0 [55,59,19] (by decide)) 60),(zb 26 2 (by decide))⟩⟩,⟨⟨⟨(R Z190 u72 72),(zb 62 0 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1212,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1212,Z1212⟩,⟨Z2051,(zp false [24,51,63] [] 0 0 (by decide)),Z2051,Z2051⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1388,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z1388,Z1388⟩,bk43.2.1.2.1.2.2,(R (R (R (zl 57 1 [59,61,49,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R Z984 u81 81),(zp true [19,31,55] [] 0 0 (by decide)),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u95 Z1613 95),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u95 Z1613 95),(R u95 Z1613 95)⟩,(R u49 (R (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u17 17) u33 33) 49),(zb 0 0 (by decide))⟩,⟨⟨(R Z1093 u81 81),(zp true [31,55,62] [] 0 0 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1864,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z1864,Z1864⟩,(m.sepC 52 (by decide)),(zb 33 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
