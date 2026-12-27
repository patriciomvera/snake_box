import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s9656 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 1711436586065756268) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 12550627475) (lf 86864371630096) (lf 12550627475) (lf 12550627475)) (node (lf 130306155323533) (lf 116555749425180) (lf 130306155323533) (lf 130306155323533)) (node (lf 1585320401323098192) (lf 900822188377571386) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 40133852274697) (lf 3244331) (lf 40133852274697) (lf 40133852274697)) (node (lf 2751766537) (lf 102263037575184) (lf 2751766537) (lf 2751766537)) (node (lf 53331750395921) (lf 7527109338470707314718) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906676901) (lf 954875279644983372) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080514055) (lf 3539297) (lf 2080514055) (lf 2080514055)) (node (lf 8523309087) (lf 83570400231448) (lf 8523309087) (lf 8523309087)) (node (lf 2023575) (lf 86869741010974) (lf 2023575) (lf 2023575)) (node (lf 62129722466349) (lf 1998964) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 13893181639) (lf 918817894384107544) (lf 13893181639) (lf 13893181639)) (node (lf 1810635) (lf 98962489376812) (lf 1810635) (lf 1810635)) (lf 68727329300533))) (node (node (node (lf 873778601320824964) (lf 3195139) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1279072873654468628) (lf 86869740339216) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8117504253868195217548) (lf 86869740421150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 942183) (lf 927843786141843514) (lf 942183) (lf 942183))) (node (node (lf 109961364447366) (lf 3293509) (lf 109961364447366) (lf 109961364447366)) (node (lf 3020201997) (lf 113258154016784) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192721) (lf 900806794409476126) (lf 62128917192721) (lf 62128917192721)) (node (lf 1908967) (lf 116556554829908) (lf 1908967) (lf 1908967))) (node (node (lf 1140957193) (lf 3309929) (lf 1140957193) (lf 1140957193)) (node (lf 1613893) (lf 954846689523761176) (lf 1613893) (lf 1613893)) (node (lf 5973286937) (lf 8456077352) (lf 5973286937) (lf 5973286937)) (lf 130307833233612)) (node (node (lf 1261056275853246472) (lf 86865915248670) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 99135754527527676485877828) (lf 954846692208443416) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1663131) (lf 109959619084332) (lf 1663131) (lf 1663131)) (lf 16443547861))) (node (node (node (lf 13221568645) (lf 3293443) (lf 13221568645) (lf 13221568645)) (node (lf 10671571094) (lf 8456044560) (lf 10671571094) (lf 10671571094)) (node (lf 114363102478534) (lf 918821190502809630) (lf 114363102478534) (lf 114363102478534)) (node (lf 1925351) (lf 954865384040333370) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 7852171301) (lf 83565836730392) (lf 7852171301) (lf 7852171301)) (node (lf 1098999269854716100) (lf 918821193724297246) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 13282160193960349040712) (lf 1114120) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46731190509587) (lf 3277173) (lf 46731190509587) (lf 46731190509587)) (node (lf 117111747322053) (lf 83571339788312) (lf 117111747322053) (lf 117111747322053)) (node (lf 14564270233) (lf 102262903357480) (lf 14564270233) (lf 14564270233)) (lf 8523751503)) (node (node (lf 118757524668552) (lf 83565836697616) (lf 118757524668552) (lf 118757524668552)) (node (lf 13893214411) (lf 83571340443672) (lf 13893214411) (lf 13893214411)) (node (lf 8389402717) (lf 116556688949292) (lf 8389402717) (lf 8389402717)) (lf 2007273))) (node (node (node (lf 13221798021) (lf 3391773) (lf 13221798021) (lf 13221798021)) (node (lf 12080947332) (lf 918833285130780688) (lf 12080947332) (lf 12080947332)) (node (lf 1712209) (lf 86868935147550) (lf 1712209) (lf 1712209)) (node (lf 7852564549) (lf 109959619510344) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 3440993) (lf 42334217707533) (lf 42334217707533)) (node (lf 335897) (lf 7379409281792660979736) (lf 335897) (lf 335897)) (node (lf 22951952454) (lf 954849988864278558) (lf 22951952454) (lf 22951952454)) (node (lf 1941613) (lf 1605700) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3391869) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412634141899923931268) (lf 837753102030815256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761883) (lf 116556554731560) (lf 761883) (lf 761883)) (lf 2007157)) (node (node (lf 3959660571) (lf 927825091356721168) (lf 3959660571) (lf 3959660571)) (node (lf 100344237589254090412032012) (lf 8456077340) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6241755165) (lf 837768495059386420) (lf 6241755165) (lf 6241755165)) (lf 8389615731)))) (node (node (node (node (lf 1106053) (lf 1711436586065756252) (lf 1106053) (lf 1106053)) (node (lf 12550627467) (lf 837756396002066448) (lf 12550627467) (lf 12550627467)) (node (lf 130305886822541) (lf 116556688949276) (lf 130305886822541) (lf 130305886822541)) (node (lf 193520556802136) (lf 900822188511789114) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 40134926016521) (lf 3547567) (lf 40134926016521) (lf 40134926016521)) (node (lf 7046766629) (lf 109959619084304) (lf 7046766629) (lf 7046766629)) (node (lf 62127843418129) (lf 7822257243650597011486) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443547813) (lf 112158642765900) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301854225) (lf 3228003) (lf 5301854225) (lf 5301854225)) (node (lf 1040415) (lf 810731499300421656) (lf 1040415) (lf 1040415)) (node (lf 6510288981) (lf 86869875228702) (lf 6510288981) (lf 6510288981)) (lf 68726792429613)) (node (node (lf 10268893319) (lf 8456265744) (lf 10268893319) (lf 10268893319)) (node (lf 1646665) (lf 918817895189413912) (lf 1646665) (lf 1646665)) (node (lf 2056413) (lf 102261024309292) (lf 2056413) (lf 2056413)) (lf 68727329169461))) (node (node (node (lf 1409359877) (lf 3227907) (lf 1409359877) (lf 1409359877)) (node (lf 1279072873654468620) (lf 86869874556944) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8707800064226900869260) (lf 810734797835304990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1594336947097862210) (lf 927843786276061242) (lf 1594336947097862210) (lf 1594336947097862210))) (node (node (lf 109961364447364) (lf 3424585) (lf 109961364447364) (lf 109961364447364)) (node (lf 7315234853) (lf 116556688949264) (lf 7315234853) (lf 7315234853)) (node (lf 114912858317001) (lf 900806795214782494) (lf 114912858317001) (lf 114912858317001)) (node (lf 1908841) (lf 116556689047636) (lf 1908841) (lf 1908841))) (node (node (lf 1225023080250834952) (lf 3285391) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 46734412161093) (lf 83569326522392) (lf 46734412161093) (lf 46734412161093)) (node (lf 14564368585) (lf 837768490630152232) (lf 14564368585) (lf 14564368585)) (lf 15906717900)) (node (node (lf 84122707067016) (lf 86868935335966) (lf 84122707067016) (lf 84122707067016)) (node (lf 99135754527527676485877768) (lf 954846692342661144) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 137453719077018) (lf 954875276826345516) (lf 137453719077018) (lf 137453719077018)) (lf 16443416757))) (node (node (node (lf 10000375941) (lf 3211535) (lf 10000375941) (lf 10000375941)) (node (lf 1302682) (lf 102258474057744) (lf 1302682) (lf 1302682)) (node (lf 13960339658) (lf 927828389891768350) (lf 13960339658) (lf 13960339658)) (node (lf 1089999768121016514) (lf 102262903799866) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 15944059559941) (lf 3424599) (lf 15944059559941) (lf 15944059559941)) (node (lf 12148056213) (lf 954846689523630104) (lf 12148056213) (lf 12148056213)) (node (lf 990910679573102740) (lf 918821193858514974) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 108807456308923179341512744) (lf 1146892) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46731190542357) (lf 3252619) (lf 46731190542357) (lf 46731190542357)) (node (lf 117111478853765) (lf 810731503327019032) (lf 117111478853765) (lf 117111478853765)) (node (lf 1777817) (lf 109958679560232) (lf 1777817) (lf 1777817)) (lf 8523669583)) (node (node (lf 1269787) (lf 810731499300257808) (lf 1269787) (lf 1269787)) (node (lf 15772262603) (lf 86864371630108) (lf 15772262603) (lf 15772262603)) (node (lf 6510321693) (lf 8456503340) (lf 6510321693) (lf 6510321693)) (lf 135256306680024))) (node (node (node (lf 73735) (lf 3473693) (lf 73735) (lf 73735)) (node (lf 15302295717) (lf 98963563118608) (lf 15302295717) (lf 15302295717)) (node (lf 53331750412305) (lf 86869740453918) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906709733) (lf 954875277631717452) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3473761) (lf 42334217805837) (lf 42334217805837)) (node (lf 16778748058) (lf 711652311524687896) (lf 16778748058) (lf 16778748058)) (node (lf 2023641) (lf 954849989938020382) (lf 2023641) (lf 2023641)) (node (lf 68727060930661) (lf 1704016) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (node (lf 1630279) (lf 900803495874592792) (lf 1630279) (lf 1630279)) (node (lf 1007691) (lf 116556688949288) (lf 1007691) (lf 1007691)) (lf 68727329415253)) (node (node (lf 10671579283) (lf 83570400100368) (lf 10671579283) (lf 10671579283)) (node (lf 100344827885064449117683724) (lf 954865381221548060) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389369885) (lf 837768495193604148) (lf 8389369885) (lf 8389369885)) (lf 8389615675)))) (node (node (node (node (lf 1138821) (lf 1711436586065690716) (lf 1138821) (lf 1138821)) (node (lf 1279038238836817932) (lf 954849988058529808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 130306960629901) (lf 86864371712030) (lf 130306960629901) (lf 130306960629901)) (node (lf 193520556802128) (lf 7822338323837052616762) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 110511187370119) (lf 3195205) (lf 110511187370119) (lf 110511187370119)) (node (lf 7046766601) (lf 112158508154896) (lf 7046766601) (lf 7046766601)) (node (lf 62128917192777) (lf 837756399626174494) (lf 62128917192777) (lf 62128917192777)) (node (lf 15369543845) (lf 113258154393678) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301854215) (lf 3309923) (lf 5301854215) (lf 5301854215)) (node (lf 565315) (lf 837753097467297816) (lf 565315) (lf 565315)) (node (lf 6510288969) (lf 86869875327006) (lf 6510288969) (lf 6510288969)) (lf 68726792233005)) (node (node (lf 10671546515) (lf 83570400452632) (lf 10671546515) (lf 10671546515)) (node (lf 57729796874309) (lf 927825093638864920) (lf 57729796874309) (lf 57729796874309)) (node (lf 1810587) (lf 102262903357484) (lf 1810587) (lf 1810587)) (lf 13724904574675183108148))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 1279072873654419468) (lf 112155286634512) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8707854109071898083468) (lf 837756396002181150) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1892581) (lf 954865382027067450) (lf 1892581) (lf 1892581))) (node (node (lf 10403029131) (lf 3391821) (lf 10403029131) (lf 10403029131)) (node (lf 7315234829) (lf 8456634384) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 7822338308443889827870) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454243913) (lf 116556689178708) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (node (lf 97926681079912863791333380) (lf 83570400264216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1777877) (lf 927840484519739432) (lf 1777877) (lf 1777877)) (lf 15906668748)) (node (node (lf 118757524684948) (lf 13087014956) (lf 118757524684948) (lf 118757524684948)) (node (lf 99135754527527676485861384) (lf 83571206127640) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6510321749) (lf 112158642372652) (lf 6510321749) (lf 6510321749)) (lf 2023667))) (node (node (node (lf 11074117765) (lf 3522833) (lf 11074117765) (lf 11074117765)) (node (lf 1302678) (lf 8456077328) (lf 1302678) (lf 1302678)) (node (lf 13960339654) (lf 954849988058644510) (lf 13960339654) (lf 13960339654)) (node (lf 7047258181) (lf 102263038017594) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 134152566636692) (lf 711652306961285144) (lf 134152566636692) (lf 134152566636692)) (node (lf 1098999269854716052) (lf 927828392173748254) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16846266603) (lf 1212436) (lf 16846266603) (lf 16846266603))) (node (node (lf 29139004465157) (lf 3449251) (lf 29139004465157) (lf 29139004465157)) (node (lf 125908377247941) (lf 810731504132325400) (lf 125908377247941) (lf 125908377247941)) (node (lf 761931) (lf 112157702848552) (lf 761931) (lf 761931)) (lf 7584161873)) (node (node (lf 2080612379) (lf 837753097467133968) (lf 2080612379) (lf 2080612379)) (node (lf 1679437) (lf 954849988058529820) (lf 1679437) (lf 1679437)) (node (lf 6241820701) (lf 8456634412) (lf 6241820701) (lf 6241820701)) (lf 2056315))) (node (node (node (lf 1122439) (lf 3490077) (lf 1122439) (lf 1122439)) (node (lf 15302172804) (lf 954865381221548048) (lf 15302172804) (lf 15302172804)) (node (lf 62127843418185) (lf 86869874671646) (lf 62127843418185) (lf 62127843418185)) (node (lf 15638241477) (lf 954875278705459276) (lf 15638241477) (lf 15638241477))) (node (node (lf 9463480452) (lf 3490145) (lf 9463480452) (lf 9463480452)) (node (lf 483359) (lf 711652312329994264) (lf 483359) (lf 483359)) (node (lf 1777815) (lf 954849990743326750) (lf 1777815) (lf 1777815)) (node (lf 68727060930637) (lf 1900648) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136283269) (lf 3473789) (lf 117110136283269) (lf 117110136283269)) (node (lf 5302181895) (lf 900803496814116888) (lf 5302181895) (lf 5302181895)) (node (lf 614427) (lf 8322416680) (lf 614427) (lf 614427)) (lf 68727329415221)) (node (node (lf 10671579275) (lf 83571205406736) (lf 10671579275) (lf 10671579275)) (node (lf 100344827939109294114947084) (lf 954875276826345500) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 14832804045) (lf 918833288486420532) (lf 14832804045) (lf 14832804045)) (lf 16846250171)))) (node (node (node (node (lf 1138823) (lf 1711436585663037532) (lf 1138823) (lf 1138823)) (node (lf 10478164980977407000588) (lf 86868935032848) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8707854109071898132676) (lf 86868935114782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 193520556769360) (lf 918836587021303866) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 109960357789828) (lf 3260741) (lf 109960357789828) (lf 109960357789828)) (node (lf 2441274) (lf 112158642372624) (lf 2441274) (lf 2441274)) (node (lf 53331750363153) (lf 837756400431480862) (lf 53331750363153) (lf 53331750363153)) (node (lf 860263) (lf 116555749523540) (lf 860263) (lf 860263))) (node (node (lf 148439304486918) (lf 3211625) (lf 148439304486918) (lf 148439304486918)) (node (lf 1614019) (lf 918817891967926296) (lf 1614019) (lf 1614019)) (node (lf 6510288921) (lf 102258474057768) (lf 6510288921) (lf 6510288921)) (lf 15906717924)) (node (node (lf 10671546503) (lf 83571205759000) (lf 10671546503) (lf 10671546503)) (node (lf 57729259970569) (lf 954846691403137048) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056395) (lf 102263037575212) (lf 2056395) (lf 2056395)) (lf 13724936101521842143284))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 1302559) (lf 7516520464) (lf 1302559) (lf 1302559)) (node (lf 663631) (lf 900806791724892190) (lf 663631) (lf 663631)) (node (lf 1925349) (lf 954865383100809274) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 8456732688) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230484) (lf 918821192918990878) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 62129453998121) (lf 116556689277012) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 29139004465171) (lf 3482023) (lf 29139004465171) (lf 29139004465171)) (node (lf 97926681115941660810297348) (lf 83571205570584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14564368537) (lf 954865381221548072) (lf 14564368537) (lf 14564368537)) (lf 7584145487)) (node (node (lf 972861642219094152) (lf 102263037648954) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128106595131529) (lf 83571340345368) (lf 128106595131529) (lf 128106595131529)) (node (lf 6510321741) (lf 113258154016812) (lf 6510321741) (lf 6510321741)) (lf 2023655))) (node (node (node (lf 13221666949) (lf 3424537) (lf 13221666949) (lf 13221666949)) (node (lf 10671571094) (lf 837768490630152208) (lf 10671571094) (lf 10671571094)) (node (lf 13893189830) (lf 86867861405726) (lf 13893189830) (lf 13893189830)) (node (lf 7315693637) (lf 102263038115898) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 3408225) (lf 42333143965709) (lf 42333143965709)) (node (lf 434201) (lf 6862900447727854010392) (lf 434201) (lf 434201)) (node (lf 1098997070629994644) (lf 927828392979054622) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 137454793089226) (lf 1343524) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 46731190509573) (lf 3219847) (lf 46731190509573) (lf 46731190509573)) (node (lf 117111747289221) (lf 837753101896597528) (lf 117111747289221) (lf 117111747289221)) (node (lf 1007709) (lf 116555749425192) (lf 1007709) (lf 1007709)) (lf 1657386792527921232)) (node (node (lf 1946378259) (lf 918817891967762448) (lf 1946378259) (lf 1946378259)) (node (lf 100344827939109294114947140) (lf 116553870016540) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389369933) (lf 8456732716) (lf 8389369933) (lf 8389369933)) (lf 8523849851))) (node (node (node (lf 1122313) (lf 3522845) (lf 1122313) (lf 1122313)) (node (lf 1884294) (lf 102262903357456) (lf 1884294) (lf 1884294)) (node (lf 62128917192781) (lf 7379535385880762466334) (lf 62128917192781) (lf 62128917192781)) (node (lf 15638241445) (lf 954875279510765644) (lf 15638241445) (lf 15638241445))) (node (node (lf 112159649513604) (lf 3514795) (lf 112159649513604) (lf 112159649513604)) (node (lf 1040443) (lf 900803493189976088) (lf 1040443) (lf 1040443)) (node (lf 1630359) (lf 954849990877544478) (lf 1630359) (lf 1630359)) (node (lf 68727060930605) (lf 1933420) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 810731505810817156) (lf 3506557) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6912794631) (lf 7822338305145354944536) (lf 6912794631) (lf 6912794631)) (node (lf 1007643) (lf 8456732712) (lf 1007643) (lf 1007643)) (lf 68727329300565)) (node (node (lf 12550660251) (lf 83571339624464) (lf 12550660251) (lf 12550660251)) (node (lf 100344827939109294114897932) (lf 954876376337989660) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1585320401323098192) (lf 98964503232564) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 14020088513050675347548)))))
set_option maxRecDepth 524288 in
private def p9656 : Prog := (q (q (ReplayFast.packedGroup 6 0xdac1cf81f701860cb40e682df042e08dc121810d0739032e08e80cb01f502961d880a50779048612f821d0109018e031828f023e0a32031c12902420d52010c021058100960318024826305f40a6813082f300d41e94047808e0694109416f846e07a20b5c12d03fd05a60bd821082cf05f40b5415b82e605dc042415980f206da097c129025d01ee08f807b033d04be0bd8185025e08da0abc17b07b206f401b8156829305cc1e3412f82f607d40b18209048602241158202822307ec0c340ef82420442059c143016503560be80d481cf05bc07740e382f2038c0ae815b04020f62071c179006e03f40ac822d02be097410240e180ea075a06bc17d01ad02ce029812e815f05f40ce40ad82e60f3a055c04d03b205ec015821f04c20942040c1eb029e020204cc12901b1009e01382cf010702e41824007800e07a201ec03703d203840424027804e00f418d408180b604da01ec377017e07341b2402781860dda00ac05b031900360a483ca800f03841ec400581560edc00281cb077100160dc80ab076e02b400a809902d2059c1de8081076a0f040578005001a065c01e8027000e020c0df8189049206c2040c01501660262002c0e301ce00141d8403d801a0202002c005007902ae0dc80aa815b02b41d940ab81560efa054c0a9076d02b605683be83cf072c09b40d982e601e401a80d8833305ec12d415583c6057c0aa4191809a06360f5821a82eb05d4029808682c307ac1194069809201a2099c18d032104360bd8132819f043415580c307920a1203dc07b019d043614e80bf0555009e0cc812d010205840f34007825a04340404005800e00140134177841208dc0c2409581c200aa030c061012904460bb80370222095a119c14f068d08be13081e483d305bc0908184839305c40c241b3846e090c0b881b281ab07a40a680d481d705c40e481a2811b06bc04680ea83f705c40fd4125835e04920f7c1ef00d108960fb8204835b06b40c5421b829a0f12037c17103c90096012806e822703c408941fb80f608120d9c1fb026706fc10240d781ae04ca062c0db047d02ee0d980c5044a091a004c009017504d61a481348433015c0c54207840e078c1178140840f05ec0e281e304030f3410241c783b204da0c8c191038d078e0bc803b0115075e01a808a836f06f40bd80370246022c0abc21b043e08b4130815681e703cc0db41a382e2060a07bc17701ed056601b823307b105560bb825a8073048c01c81c101f903fe0c6815881f703ec0aa80fe82cf068c0b341c980f60942010c28f00420d4a0abc2050283055c0a0413b863a0dbc021829480db04ec036419f82ee0f5a092c17f024a08ec12681d681df048407f80ef045a08ea0cec14d026505b601a8037062100fe1008157040d000e0018007007d00b600a802c82d3067c0b3c015013905660c881c8822b02fc181401d803a027a077c143049d036610c8184811b036c08b40118022067407780d8805b068404e4013805a004a042c08502b2023207cc0f9024204a417040f984f6047c13b40cf82de060202fc237041608240b980f8802f04c409a801700bd024e08a8113027e05a404b407d8296033a033c065012a024c033807c820f059c08340cd83c60332097c16d025d0f5e0de83d687b300dc0bc808a87af07ec102425b838a081212bc07902f6022a12ac1290309094e0b983d68257048401b812a841b014c0ba820d042d093e0b68180848b000c04f42118412090c108414182b603f2036c14100d908fe0788116846703f4117c22d0435004e009803c84570764115421187a2080a0c5c211031506ae0bd825081d307cc06481ab01d103de07b815b040908a602683c481ab035409840cd82da08a2062c0c50199087611f821c8003094c00041a584ae0692112c257044908b6127822e8273095409c420b84b608b20c5c245031504e611981388003082c0004259829605f412c40d9818e0362015c17b00550f5e03a808887ab07dc0bd82028457013409a422384aa08aa10fc223043d0f4e011804a846b05d41e74211800208d41084219846e096c10c808a842b088c10a43d182be055c044424d849e09321e7c053011105ae078816a879b087411f825e8693013404440f981f20574045434780b604d20bfc145024a05fa182c347060a030c1a443cb804201a21a3c349017e0d1c1e4c07f0125026e0cf809a878f05140938180842f05cc12540b1878202c41db41ef847207b612a8216832707bc0f68192878b05f409a425981a204c20cdc19b038d08f611f823c805701e404440298052000c015425183f6080a125c1470305090e12d8258846301ec1e1422782a6089a114c143025f04bc11883c2844f0184036420f8406060c03dc07b04b1083607080888413096c10c41e583ee080a0e6c0610121033e0be80d10265020e11a82288103031409680ce8013020c0408008834b08240004161844e092c128410d844e083c12881e48033031c00c81a501b1042e08681610215072e00c81a50139063e1068243031505460e5818f039901f603e800880df05440374231846e096c118412b82e6021c088c18101c3086403dc25b046d01c607080f102560442035c071027a01aa032c06500f6025a048c07f01210f0e0a1816d030503e60b7812101f100be0948147030d00b6016802f02d5) (q (ReplayFast.packedGroup 6 0x8dc000807f010a09ac18c815500ae0cbc038833480af050c0b98183046e090c104823900f605e40f2807700ae077c0ed8016810b07dc048801b0002055c0e8831300e2055c094814302e6060c11b824304160004188816d037a039c07e81ff02ba04b4095407f8036000403f8085063200040058306810b006c048814302e6060c11b807f024e08e4111820b0002055c06581d106260c4418280f1004501fe000832902ae0c3a011c023011901a6060839880b3030c1bd405381860e5a022c05901220f0c0a1801b00a60114048801b078608dc10480df0122050c00d83c300a6019606182d080a708e40f68237041201d4029806902e901660008059057a02e418440598122050c0b9801b030608dc104805900a605e4041405980020aec0ab82b4808b030c178403b868205fc195401b8122016401d801b01860aba01dc0c30559006e0b9809100b20f0c11b8243041201d40328263052a0a440aa81bf021a00ec0928253054e07e40ef82a300e20aa402281cf00350196061805980020a24000828b050e050c0b98183046e090c079828080a302fc1a2401783a6005a023c023019900f60b9803c8037014410c401980b607ac0408015003202d2005c173024e04741e3400180c20f240058001003602dc1bc80bf06fd006e00580b7008e002c000801b0016000405f80b90695011e0058001016e085c11b8243028e0a5c14d80950356067c0ec81230531006e10b82370486051c1bd837f01de02540d5817106f9005e0c580dd0271002e00b82ed04fa099c178808f030e08dc1208209042a009c09480350016012a00bc04700fe0164048814d002e05cc177801b039208dc121822507aa07641668035027e08a40ad4017829a00040c38157046e090c16880e307aa0764163817d00ca005a03fc09304f5011e00082d505a6000413981570585000603f8001008e02e40598217046e08241ae8305006a05940c7835480ff000402380b9051d01ee0bd81d6808f0f24023807f00f6009c04c839680f7055c03d836680ff000403f80bf01720d4203fc001042e08dc12180f30105011e0008047055e0a5410b8237048608240a98155021a06fc03f82a702be0f4401f820d009a076404883c5027a025a023c0010792011c05f8292808f085c11b820902e6054c14f8079022a02b404481910549006e13d804701f1000600d82ef04f60bb40b982cd006a05941708047030a03640ad82370472082412181d703ca089403b81c3009a09940c680910286076c02b80010442029a023c12702360b6c03882e480370f240cb400b803605cc042808b0016011a049c27d04fe09c4079825f047a074413c8093023207220cbc1a30252067406c8196834709fc05f8274833b0b5c0ab82c48333013402980b503d602420cbc2d1017e0b12059c1d903d602cc0484153842e08dc121815302ae03cc150418f824602120c4c0c3062d01ee17c807b05a105de03a824b046e082411a8253009a06340bb417183b2048a04ac095034501ee03c8171028e054c10b807b01d608dc1b681d90412048c0444181864a0a0c0ab8326807706fc01d803f046205da0b7c171041d00ee0df803b023e081a056c17700f202b2074c14d01d204c20b2c15502dd05660e2803b02f6060411b820b048605040cc415782f6055a069c05d0296034a0abc187046e0824121819c82a706cc10b40cb806e06f4065410b81860da207bc0c90416090c07b40a981520eca083c1070026042a006c1ed0019001600283be827f04fc17681c505c104fe0df81c105c504d6061837281f70dcc06180fb06c1048e02680530436024207dc0b706e60b2c18b81cd017e0d8a079c1f7021903860fe80f281bf05ec07040d780ba035a036c1d9045100460a981eb00b60054040806b00da004202fc145057100f60f4803d000e017c11b804d02be032412181c70405017e01b805f03d1004600881f281a7034c09b407382ca01cc09a40ab80fa02ac12c40cf809a076410d40018002063c06f8138808f01dc0e88046819b06bc076405980b20332048c1890122033c03082f4819f0694048c123031204fc048806103110246067809101860c8a067c0bf012302441d780cf01f6065c0ac838d071e047c0ab4159806e095c104823702b207a41d3419780ea01e4191418983120acc05c82f68313065c091c3a9012203ec1d380cf01c706f409180e282ab090c1048154822b01e40f14091822a03d4048838d079203d404883ab01860ce208ac0f5012202fc1d54091812205dc08a418782e609520bbc091030e033c0b980bd0312089c02680bf075a0ebc09481770055062605f833e830f02440c480cf017e05cc10b82370412061c1b84189817e0baa0c3c07903ad0246048818705f606940e682f4830f02440c38391018601841914187812204fe09f83af075a073419f8173019e04a40e48237041203841b8413f839a030c19e833b03ee033c09481c9046e090c0c4409181f6061c04880b9069d02460cb81a505ea0c0c18081d105fe03c408b813f012106960618302832f061c0cb8217017208dc121835903ee0d5c0868304833b075c0af810c832f02e41ad4189821a0c520c3c2e905660b9c0c381c9046e090c17581f7021a0b220c3c129019d05e601a808481f703ec1c280bf07410476120821502f103ee17e83a10736) (ReplayFast.packedGroup 5 0x5417980c305f100560308083056100361b6803d05290026003800d0016016c0f58161010200640698163018e0094004400d8036007c014800b029605cc0f58259002a003402681e70331006e0058173029a07ac00d8015031a035406b8259009a02741d88253076e082411b80a1004205fc15f4015802a019200dc173003603d40bb401b817205cc12582370412051c031830502b2037c06182a6802b054409f83be801b051c0f7824a800f0004003800d00a60c9a006c00700160534006800b00020054190803d050500560618387072a047c0de81c9046e08241218253007e076402680f7026d001e05e8079001a000400a8007017e0cca00ac001017e0a2a006c023002a014c0068023002a006c005802b00fa096402681d904a605a410f823704c2061c03783948057053403a8173018609bc1ca83830252061c0978145046e08e402182090486088c020838b04a6022c0b3804d00aa013c0248073015e0764064816f007e03b40fc81bb035900360118015001a0162011c0bd002b000400a818106190056000805100360054005814f000202ac01b8145004608dc0c3832880470824121802b019e06aa00ac00b015600040a6803500be00da006c00b002a00bc00d8001001a0b5c1938393028e085c11c822300860e2407880710702008c1a8400d805e006c005800102e607ac0c68259009a00e403480c1078e00341784039857a0cac006803a805f002c00a8001003603d4005817303d6063412c804d007200bc0bb80c305b100be15b8325063e00bc006c00d047100e6005814d000200dc01a81450572030416e403781d601b404a4035828e02540b880ea8037006c150801b017a0004145401b8186000405f8282801700d403a80370036030c02183a506be006c01b800b073201c400383a2806b00dc0008345000200dc1848001006e024400d834103a20cdc0a18173030608dc105800b065600d40ae8071066200e4013400b8016009a01ac091028605cc00d81830482085411b8209006e01140138001068204a40b980350096021c00f804d00d5008e0948022806f015c00d8091028605cc0c182370412037c03f837500ae01fc0b980010122050c00d8183046e01d410480df00f600dc09d807106d900de094814302e6060c11b820b006d01ee02b807f02e602440a1801b030608dc10480df041601ec08580cb06d901ee02b807f003602440a18173030608dc10480df00f608e4078811701b604e203dc001027500de01b81bd028201ea03fc0c300ad01ee0a18173030608dc1218037037a039c0b5812a80af006c00080570686055c18e40578122050c0b9801b0306))) (q (q (ReplayFast.packedGroup 3 0x134044815b01c201dc0198193002e03a40628312801b030c1ba80150016009c061814d0022032414a800d030e04a406882390216088c0a280470609002600a800b004e00040044007800e0052008c011002a002c1b98189017e006e1e4801a80230534008837301f607ac09b805d031209b40334011804e0054000801f0013004400480830569007e013814d002a03ec000801f001a030c188803d0501007e00a80fb0002009c0be80af02620764026801502d208dc0e48119003e03c40838109037200c4090803e803f05a411b81c9003e0a0408d8312803f05ec129821f045e04ea00dc00706c5006609a8316802b) (ReplayFast.packedGroup 2 0x1e00780a3000d000e07f8003013d002605283b1013602841db400783aa065407281a7017500060008019002a006c00080bf06e5000600a8001001a0c740058007004e07dc004830b04d205340b98011018e0a0401e831101aa034418781450292049c0b78237047204440ec81dd03c2082411181b90436)) (q (ReplayFast.packedGroup 1 0xe0998003000202a40d082450139000e01683b7000603d4082810102060eec08983b9021e001c1de81a903e2066c05881b50026007405a80090699) (ReplayFast.packedGroup 0 0x180050001))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9656 : (runProg 5 (evenMask 217) (s9656,get4 s9656 0) p9656).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h64 h78 h87 h88 h91 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u96 (R u88 (R u87 Z1229 87) 88) 96)
  have u84 := (R u96 (R u88 (R u87 Z1232 87) 88) 96)
  have u72 := (R u96 (R u88 (R u87 Z1235 87) 88) 96)
  have u120 := (R u96 (R u88 (R u87 Z1236 87) 88) 96)
  have u95 := (R u128 (R u96 (R u88 Z1660 88) 96) 128)
  have u94 := (R u128 (R u96 (R u88 Z1666 88) 96) 128)
  have u92 := (R u128 (R u96 (R u88 Z1669 88) 96) 128)
  have u80 := (R u128 (R u96 (R u88 Z1671 88) 96) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u28 := (R (R (R (R (R Z7353 u16 16) u30 30) u80 80) u92 92) u94 94)
  have u31 := (R (R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94) u95 95)
  have u25 := (R u31 (R u28 (R u27 Z1361 27) 28) 31)
  have u19 := (R u31 (R u28 (R u27 Z1365 27) 28) 31)
  have u11 := (R u31 (R u28 (R u27 Z1366 27) 28) 31)
  have u59 := (R u31 (R u28 (R u27 Z1367 27) 28) 31)
  have u83 := (R (R (R (R (R Z7311 u16 16) u19 19) u30 30) u80 80) u94 94)
  have u89 := (R (R (R (R (R Z7344 u16 16) u25 25) u30 30) u80 80) u94 94)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u85 := (R u88 (R u87 (R u83 Z1175 83) 87) 88)
  have u71 := (R u88 (R u87 (R u83 Z1180 83) 87) 88)
  have u119 := (R u88 (R u87 (R u83 Z1181 83) 87) 88)
  have u7 := (R (R (R (R (R Z7059 u16 16) u30 30) u71 71) u80 80) u94 94)
  have u21 := (R (R (R (R (R Z7323 u16 16) u30 30) u80 80) u85 85) u94 94)
  have u55 := (R (R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94) u119 119)
  have u5 := (R u21 (R u7 (R u1 Z206 1) 7) 21)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have good : Claims4 f s9656 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z3180 u30 30) u64 64),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u109 Z663 109),(R (R Z4769 u72 72) u86 86),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1985,(R (R Z5179 u78 78) u120 120),Z1985,Z1985⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z5723 u126 126),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨Z159,Z3521,Z159,Z159⟩,⟨(R u28 Z1003 28),(R (R Z4858 u72 72) u127 127),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2064,Z5260,Z2064,Z2064⟩,⟨(R u113 Z2555 113),(R Z5827 u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u7 Z305 7),Z3764,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u31 Z1588 31),(R (R Z4948 u84 84) u120 120),(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨(R u107 Z2240 107),(R (R Z5308 u120 120) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2750,(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u107 Z545 107),Z3879,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u107 Z1815 107),(R Z5032 u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u109 Z2315 109),(R (R Z5438 u86 86) u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2964⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3319,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4782 u72 72) u126 126),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1991,(R (R Z5206 u84 84) u126 126),Z1991,Z1991⟩,⟨(R u49 Z2496 49),(R Z5736 u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3639,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u21 Z1101 21),(R (R Z4888 u72 72) u127 127),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2069,(R Z5281 u120 120),Z2069,Z2069⟩,⟨(R u113 (R u83 Z2605 83) 113),(R (R Z5855 u112 112) u126 126),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨(R u7 Z354 7),Z3799,(R u7 Z354 7),(R u7 Z354 7)⟩,⟨Z1731,(R Z4960 u86 86),Z1731,Z1731⟩,⟨(R u43 Z2251 43),(R (R (R Z5326 u84 84) u86 86) u127 127),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z2783 u86 86) u120 120)⟩,⟨⟨(R (R Z587 u11 11) u16 16),(R Z4195 u86 86),(R (R Z587 u11 11) u16 16),(R (R Z587 u11 11) u16 16)⟩,⟨Z1858,(R Z5045 u126 126),Z1858,Z1858⟩,⟨(R u109 Z2326 109),(R (R Z5480 u86 86) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z2986 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z4798 u72 72) u84 84) u127 127),(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R (R Z2044 u71 71) u111 111),(R Z5214 u86 86),(R (R Z2044 u71 71) u111 111),(R (R Z2044 u71 71) u111 111)⟩,⟨(R u113 Z2511 113),(R Z5742 u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3708,Z247,Z247⟩,⟨(R u28 Z1322 28),(R (R Z4906 u78 78) u86 86),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R Z2202 u105 105),(R Z5290 u126 126),(R Z2202 u105 105),(R Z2202 u105 105)⟩,⟨(R Z2649 u60 60),(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z466,Z3847,Z466,Z466⟩,⟨Z1768,(R (R Z4965 u86 86) u127 127),Z1768,Z1768⟩,⟨(R u107 Z2277 107),(R (R Z5371 u84 84) u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u55 Z2795 55)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4736 u72 72) u86 86),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u109 Z1918 109),(R (R Z5056 u126 126) u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u45 Z2332 45),(R (R Z5498 u86 86) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3452,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z930 u81 81) u84 84) u86 86),(R Z4830 u72 72),(R (R (R Z930 u81 81) u84 84) u86 86),(R (R (R Z930 u81 81) u84 84) u86 86)⟩,⟨Z2049,(R (R Z5218 u86 86) u120 120),Z2049,Z2049⟩,⟨(R u49 Z2530 49),(R (R Z5816 u126 126) u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z3760,Z263,Z263⟩,⟨(R u28 (R u27 Z1421 27) 28),Z4928,(R u28 (R u27 Z1421 27) 28),(R u28 (R u27 Z1421 27) 28)⟩,⟨(R (R (R u43 (R (R Z2225 u11 11) u41 41) 43) u47 47) u59 59),(R Z5298 u112 112),(R (R (R u43 (R (R Z2225 u11 11) u41 41) 43) u47 47) u59 59),(R (R (R u43 (R (R Z2225 u11 11) u41 41) 43) u47 47) u59 59)⟩,⟨Z2734,(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,⟨Z1780,(R Z5011 u127 127),Z1780,Z1780⟩,⟨(R u45 Z2301 45),(R (R Z5406 u84 84) u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2946⟩,⟨⟨(R u45 Z628 45),(R Z4744 u72 72),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1965,(R (R (R Z5101 u78 78) u86 86) u127 127),Z1965,Z1965⟩,⟨(R u45 Z2338 45),(R Z5606 u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3181 u30 30) u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 Z664 109),(R Z4773 u72 72),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1988,(R (R Z5182 u78 78) u127 127),Z1988,Z1988⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z5724 u127 127),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z160,Z3620,Z160,Z160⟩,⟨(R u28 Z1004 28),(R (R Z4875 u72 72) u127 127),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2065,Z5262,Z2065,Z2065⟩,⟨(R u113 Z2557 113),(R (R Z5837 u126 126) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u7 Z309 7),Z3769,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u31 (R u27 Z1591 27) 31),(R Z4953 u86 86),(R u31 (R u27 Z1591 27) 31),(R u31 (R u27 Z1591 27) 31)⟩,⟨(R u43 Z2243 43),(R (R Z5309 u120 120) u127 127),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2752⟩,⟨⟨(R u107 Z547 107),(R (R Z4047 u72 72) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1837,(R Z5034 u126 126),Z1837,Z1837⟩,⟨(R u109 Z2316 109),(R (R Z5459 u86 86) u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2965⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4783 u72 72) u127 127),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1992,(R Z5209 u86 86),Z1992,Z1992⟩,⟨(R (R u49 (R Z2505 u17 17) 49) u53 53),(R Z5737 u127 127),(R (R u49 (R Z2505 u17 17) 49) u53 53),(R (R u49 (R Z2505 u17 17) 49) u53 53)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3654,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u21 Z1102 21),(R (R Z4893 u72 72) u127 127),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2076,(R Z5283 u126 126),Z2076,Z2076⟩,⟨Z2628,(R (R Z5856 u112 112) u127 127),Z2628,Z2628⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3823,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1742,(R (R Z4961 u86 86) u112 112),Z1742,Z1742⟩,⟨(R u107 Z2270 107),(R Z5341 u84 84),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R (R Z2784 u86 86) u120 120) u126 126)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4239 u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1862,(R Z5046 u127 127),Z1862,Z1862⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R Z5482 u86 86),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,(R u124 Z2988 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R (R Z4802 u72 72) u86 86),(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111)⟩,⟨(R (R (R Z2046 u71 71) u111 111) u119 119),(R Z5215 u86 86),(R (R (R Z2046 u71 71) u111 111) u119 119),(R (R (R Z2046 u71 71) u111 111) u119 119)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z5748 u120 120) u126 126),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z258,Z3719,Z258,Z258⟩,⟨(R u89 Z1341 89),(R Z4915 u78 78),(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R Z2203 u105 105),(R Z5291 u127 127),(R Z2203 u105 105),(R Z2203 u105 105)⟩,⟨Z2651,(R (R (R (R Z6923 u16 16) u30 30) u80 80) u94 94),Z2651,Z2651⟩⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,⟨Z1772,(R Z4987 u120 120),Z1772,Z1772⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z5386 u84 84) u120 120),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u55 Z2804 55)⟩,⟨⟨Z618,(R Z4738 u72 72),Z618,Z618⟩,⟨(R u109 Z1924 109),(R (R Z5058 u78 78) u86 86),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u45 Z2333 45),(R (R (R Z5502 u86 86) u112 112) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3455,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z931 u81 81) u84 84) u86 86),(R (R Z4834 u72 72) u120 120),(R (R (R Z931 u81 81) u84 84) u86 86),(R (R (R Z931 u81 81) u84 84) u86 86)⟩,⟨Z2058,(R (R Z5220 u86 86) u126 126),Z2058,Z2058⟩,⟨(R u113 Z2549 113),(R Z5823 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3761,Z267,Z267⟩,⟨(R (R (R Z1516 u85 85) u94 94) u95 95),(R Z4933 u120 120),(R (R (R Z1516 u85 85) u94 94) u95 95),(R (R (R Z1516 u85 85) u94 94) u95 95)⟩,⟨(R u107 Z2229 107),(R Z5299 u120 120),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2745,(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),Z2745,Z2745⟩⟩,⟨⟨Z501,Z3875,Z501,Z501⟩,⟨Z1784,(R Z5025 u120 120),Z1784,Z1784⟩,⟨(R u45 Z2309 45),(R (R Z5407 u84 84) u127 127),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2952⟩,⟨⟨(R u109 Z657 109),(R (R Z4747 u72 72) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1966,(R Z5142 u78 78),Z1966,Z1966⟩,⟨(R u45 Z2339 45),(R Z5607 u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3182 u30 30) u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4778 u72 72),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1989,(R (R Z5193 u84 84) u86 86),Z1989,Z1989⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z5726,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z176,Z3633,Z176,Z176⟩,⟨(R u28 Z1009 28),(R (R Z4881 u72 72) u126 126),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2066,(R Z5264 u120 120),Z2066,Z2066⟩,⟨(R u113 Z2558 113),(R (R Z5852 u126 126) u127 127),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u7 Z318 7),Z3773,(R u7 Z318 7),(R u7 Z318 7)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4955 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u43 Z2247 43),(R (R Z5312 u126 126) u127 127),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2754⟩,⟨⟨(R u107 Z551 107),(R Z4107 u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1849,(R Z5038 u120 120),Z1849,Z1849⟩,⟨(R u109 Z2317 109),(R (R Z5462 u86 86) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z2970 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4791 u72 72) u84 84),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1995,(R Z5211 u86 86),Z1995,Z1995⟩,⟨(R u113 Z2506 113),(R Z5738 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3672,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u21 Z1105 21),(R (R (R Z4900 u72 72) u120 120) u127 127),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2175,Z5286,Z2175,Z2175⟩,⟨Z2634,(R (R Z5859 u120 120) u127 127),Z2634,Z2634⟩⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,⟨Z1754,(R (R Z4962 u86 86) u120 120),Z1754,Z1754⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5345 u84 84),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R (R (R Z2786 u86 86) u120 120) u126 126)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4352 u86 86) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1863,(R (R Z5052 u120 120) u126 126),Z1863,Z1863⟩,⟨(R u45 Z2330 45),(R (R Z5487 u86 86) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3399,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),(R (R (R Z4812 u72 72) u86 86) u127 127),(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111),(R (R (R (R Z775 u71 71) u80 80) u95 95) u111 111)⟩,⟨(R (R (R Z2047 u71 71) u111 111) u119 119),(R Z5216 u86 86),(R (R (R Z2047 u71 71) u111 111) u119 119),(R (R (R Z2047 u71 71) u111 111) u119 119)⟩,⟨(R u49 Z2525 49),(R (R Z5749 u120 120) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z4922 u86 86),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2204 u105 105),(R Z5294 u120 120),(R Z2204 u105 105),(R Z2204 u105 105)⟩,⟨(R u113 Z2712 113),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z476,Z3861,Z476,Z476⟩,⟨Z1774,(R Z4989 u126 126),Z1774,Z1774⟩,⟨(R u45 Z2299 45),(R (R Z5393 u84 84) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u55 Z2846 55)⟩,⟨⟨(R u45 Z622 45),(R Z4740 u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1943,(R Z5067 u78 78),Z1943,Z1943⟩,⟨(R u45 Z2336 45),(R (R (R Z5505 u86 86) u120 120) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3105⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3456,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R (R (R Z932 u81 81) u84 84) u86 86),(R Z4853 u72 72),(R (R (R Z932 u81 81) u84 84) u86 86),(R (R (R Z932 u81 81) u84 84) u86 86)⟩,⟨Z2061,(R (R Z5221 u86 86) u127 127),Z2061,Z2061⟩,⟨(R u113 Z2551 113),(R Z5824 u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3762,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R u31 (R u27 Z1584 27) 31),(R Z4935 u126 126),(R u31 (R u27 Z1584 27) 31),(R u31 (R u27 Z1584 27) 31)⟩,⟨(R u107 Z2230 107),(R Z5301 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2748,(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),Z2748,Z2748⟩⟩,⟨⟨Z505,Z3877,Z505,Z505⟩,⟨(R u43 Z1802 43),(R Z5028 u127 127),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u45 Z2310 45),(R (R (R Z5413 u84 84) u120 120) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z2953⟩,⟨⟨(R u109 Z659 109),(R (R Z4749 u72 72) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1967,(R Z5166 u78 78),Z1967,Z1967⟩,⟨(R u109 Z2360 109),(R Z5631 u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3184 u30 30) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),(R (R Z4780 u72 72) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1990,(R (R Z5204 u84 84) u120 120),Z1990,Z1990⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z5731 u127 127),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3637,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u23 23) u53 53),(R (R Z4882 u72 72) u127 127),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u23 23) u53 53),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u23 23) u53 53)⟩,⟨Z2067,(R Z5266 u126 126),Z2067,Z2067⟩,⟨(R u55 (R u49 Z2576 49) 55),(R (R Z5853 u112 112) u120 120),(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩⟩,⟨⟨(R (R u7 (R Z326 u5 5) 7) u23 23),Z3794,(R (R u7 (R Z326 u5 5) 7) u23 23),(R (R u7 (R Z326 u5 5) 7) u23 23)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4958 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u43 Z2249 43),(R (R Z5316 u84 84) u86 86),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R (R Z2782 u86 86) u120 120) u126 126)⟩,⟨⟨(R u107 Z556 107),(R Z4115 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1853,(R Z5043 u120 120),Z1853,Z1853⟩,⟨(R u109 Z2325 109),(R (R Z5463 u86 86) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z2972 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3324,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z724,(R (R (R Z4795 u72 72) u84 84) u120 120),Z724,Z724⟩,⟨(R u55 (R u7 Z2006 7) 55),(R Z5213 u86 86),(R u55 (R u7 Z2006 7) 55),(R u55 (R u7 Z2006 7) 55)⟩,⟨(R u113 Z2507 113),(R Z5739 u120 120),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,(R (R (R Z4903 u72 72) u126 126) u127 127),Z1307,Z1307⟩,⟨(R Z2178 u41 41),(R Z5288 u120 120),(R Z2178 u41 41),(R Z2178 u41 41)⟩,⟨Z2647,(R (R Z5862 u126 126) u127 127),Z2647,Z2647⟩⟩,⟨⟨Z465,Z3830,Z465,Z465⟩,⟨Z1755,(R (R Z4964 u86 86) u126 126),Z1755,Z1755⟩,⟨(R u107 Z2272 107),(R Z5367 u84 84),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u55 Z2793 55)⟩,⟨⟨(R Z615 u92 92),(R Z4551 u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1879,(R (R Z5053 u120 120) u127 127),Z1879,Z1879⟩,⟨(R u45 Z2331 45),(R (R Z5493 u86 86) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R Z4827 u72 72),(R (R (R Z776 u71 71) u95 95) u111 111),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R (R (R Z2048 u71 71) u111 111) u119 119),(R (R Z5217 u86 86) u112 112),(R (R (R Z2048 u71 71) u111 111) u119 119),(R (R (R Z2048 u71 71) u111 111) u119 119)⟩,⟨(R u49 Z2528 49),(R (R Z5752 u126 126) u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z262,Z3759,Z262,Z262⟩,⟨(R u28 (R u27 Z1416 27) 28),Z4926,(R u28 (R u27 Z1416 27) 28),(R u28 (R u27 Z1416 27) 28)⟩,⟨(R Z2205 u105 105),(R Z5296 u126 126),(R Z2205 u105 105),(R Z2205 u105 105)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z477,Z3868,Z477,Z477⟩,⟨Z1775,(R Z5010 u126 126),Z1775,Z1775⟩,⟨(R u45 Z2300 45),(R (R Z5404 u84 84) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u45 Z625 45),(R Z4743 u72 72),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1964,(R (R Z5082 u78 78) u84 84),Z1964,Z1964⟩,⟨(R u45 Z2337 45),(R (R (R Z5508 u86 86) u126 126) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z141,Z3458,Z141,Z141⟩,⟨(R (R (R u83 (R Z986 u81 81) 83) u84 84) u91 91),(R (R Z4857 u72 72) u126 126),(R (R (R u83 (R Z986 u81 81) 83) u84 84) u91 91),(R (R (R u83 (R Z986 u81 81) 83) u84 84) u91 91)⟩,⟨Z2063,Z5259,Z2063,Z2063⟩,⟨(R u113 Z2552 113),(R Z5826 u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3763,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u31 (R u27 Z1585 27) 31),(R Z4943 u84 84),(R u31 (R u27 Z1585 27) 31),(R u31 (R u27 Z1585 27) 31)⟩,⟨(R u107 Z2239 107),(R Z5302 u127 127),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2749,(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),Z2749,Z2749⟩⟩,⟨⟨(R Z506 u78 78),Z3878,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u43 Z1804 43),Z5030,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u45 Z2311 45),(R (R (R Z5417 u84 84) u126 126) u127 127),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2963⟩,⟨⟨(R u109 Z660 109),(R (R Z4750 u72 72) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1969,(R Z5172 u78 78),Z1969,Z1969⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z5652 u126 126) u127 127),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,(R Z3179 u64 64)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9656 ok9656)
