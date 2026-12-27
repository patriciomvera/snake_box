import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s23479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228676692) (lf 57349) (lf 57349)) (node (lf 16308953267) (lf 8855301946572114755638) (lf 16308953267) (lf 16308953267)) (lf 16711950553) (lf 2072701)) (node (node (lf 14027202697) (lf 138551552344140) (lf 14027202697) (lf 14027202697)) (node (lf 1126004372998013082) (lf 950373879711924232) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1925351) (lf 3211535)) (node (node (lf 855771900802187406) (lf 9298167903037351002136) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1630279) (lf 140748898172970) (lf 1630279) (lf 1630279)) (lf 9150666052579047833768) (lf 3391821)) (node (node (lf 101716168319113) (lf 8855392010868080934952) (lf 101716168319113) (lf 101716168319113)) (node (lf 62128917192777) (lf 1153049059365027882) (lf 62128917192777) (lf 62128917192777)) (lf 68727597867123) (lf 3506557))) (node (node (node (lf 4630814725) (lf 837769590745808950) (lf 4630814725) (lf 4630814725)) (node (lf 134152767963284) (lf 900822185156345914) (lf 134152767963284) (lf 134152767963284)) (lf 104576584825608356753915930) (lf 17249001663)) (node (node (lf 1745045) (lf 1135043458626453624) (lf 1745045) (lf 1745045)) (node (lf 106115691372703) (lf 792721504474628104) (lf 106115691372703) (lf 106115691372703)) (lf 7315693637) (lf 3522847)) (node (node (lf 15101075617) (lf 138549069316126) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874249) (lf 129754721419372) (lf 57729796874249) (lf 57729796874249)) (lf 68727060930637) (lf 3539287)) (node (node (lf 11879669927) (lf 113262180548666) (lf 11879669927) (lf 11879669927)) (node (lf 1728659) (lf 17181376572) (lf 1728659) (lf 1728659)) (lf 16712114405) (lf 1008913529116033048))) (node (node (node (lf 11342520455) (lf 900822184887869498) (lf 11342520455) (lf 11342520455)) (node (lf 12416639145) (lf 8855446063959214129210) (lf 12416639145) (lf 12416639145)) (lf 16980386013) (lf 17248952545)) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (node (lf 1441187619047702576) (lf 140746615652360) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7047274567) (lf 3211569)) (node (node (lf 15369314469) (lf 9150593953745941037086) (lf 15369314469) (lf 15369314469)) (node (lf 1663051) (lf 1062957274937262148) (lf 1663051) (lf 1663051)) (lf 16175194319) (lf 3228009)) (node (node (lf 12819161231) (lf 123158724870216) (lf 12819161231) (lf 12819161231)) (node (lf 679959) (lf 140753864425588) (lf 679959) (lf 679959)) (lf 2023655) (lf 1008913529518686238))) (node (node (node (lf 13892706439) (lf 1080971125838446656) (lf 13892706439) (lf 13892706439)) (node (lf 9150449853405433495704) (lf 954873077803089992) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1013430876934635680) (lf 3227907)) (node (node (lf 1302683) (lf 8855274908481676066840) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 1062937482922655764) (lf 565315) (lf 565315)) (lf 136905372803303) (lf 3277117)) (node (node (lf 22542605918217) (lf 7822239234749645635624) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 1153049058962374692) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13577312605488242360368) (lf 3228021)) (node (node (lf 1450153) (lf 136353669906516) (lf 1450153) (lf 1450153)) (node (lf 1777753) (lf 8781695128555888640080) (lf 1777753) (lf 1777753)) (lf 141303956185273) (lf 12215148598)))) (node (node (node (node (lf 90119) (lf 16107044931) (lf 90119) (lf 90119)) (node (lf 12416606373) (lf 9298059833138968330294) (lf 12416606373) (lf 12416606373)) (lf 16711884953) (lf 14020088513050138345532)) (node (node (lf 1220629) (lf 1080980471888609364) (lf 1220629) (lf 1220629)) (node (lf 173727132655674) (lf 17181179987) (lf 173727132655674) (lf 173727132655674)) (lf 1990891) (lf 3293461)) (node (node (lf 1319071) (lf 8855193846986918133790) (lf 1319071) (lf 1319071)) (node (lf 98531217785703672605851654) (lf 1044931881311469616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315742763) (lf 3408207)) (node (node (lf 128105521160329) (lf 102266795671606) (lf 128105521160329) (lf 128105521160329)) (node (lf 15101206735) (lf 140749300006960) (lf 15101206735) (lf 15101206735)) (lf 66528306045013) (lf 10939990040))) (node (node (node (lf 2617368583) (lf 954870335600754742) (lf 2617368583) (lf 2617368583)) (node (lf 11437512784544503578662) (lf 8855337977568157040698) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 2056395) (lf 140754267586798)) (node (node (lf 2080563219) (lf 92369177608216) (lf 2080563219) (lf 2080563219)) (node (lf 12953575583) (lf 140748226887688) (lf 12953575583) (lf 12953575583)) (lf 6778560549) (lf 3260709)) (node (node (lf 303139) (lf 8264979101420431556638) (lf 303139) (lf 303139)) (node (lf 99135754527527676485877768) (lf 104464342564924) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 139104396091621) (lf 3375457)) (node (node (lf 12819243175) (lf 136351925076026) (lf 12819243175) (lf 12819243175)) (node (lf 102762089264516544363790356) (lf 1062957276547874884) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980549845) (lf 1135014318682636312))) (node (node (node (lf 13490135177) (lf 954870335869190202) (lf 13490135177) (lf 13490135177)) (node (lf 106115288719513) (lf 8265042170506912530496) (lf 106115288719513) (lf 106115288719513)) (lf 2072797) (lf 141304224751841)) (node (node (lf 10330573011789929414664) (lf 138548666662936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223011888) (lf 8707800026287440527368) (lf 175926223011888) (lf 175926223011888)) (lf 16040927463) (lf 3195187)) (node (node (lf 10847144912192706764834) (lf 100066832859176) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 128656686538946) (lf 1062977066146562152) (lf 128656686538946) (lf 128656686538946)) (lf 1958095) (lf 3178861)) (node (node (lf 855780697633505422) (lf 13825065036) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 103367511432038938879508502) (lf 140750642249788) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 66528440393833) (lf 1135014319085289502))) (node (node (node (lf 1171593) (lf 954873085252239432) (lf 1171593) (lf 1171593)) (node (lf 67624193466427) (lf 8855392028460266979400) (lf 67624193466427) (lf 67624193466427)) (lf 843877) (lf 3318163)) (node (node (lf 12550660251) (lf 7822320290746845429784) (lf 12550660251) (lf 12550660251)) (node (lf 1630403) (lf 8707800032884510294036) (lf 1630403) (lf 1630403)) (lf 136905372803301) (lf 3440961)) (node (node (lf 57727112241161) (lf 7600896320263237877800) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071971074416623758) (lf 855785095410728998) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 132507192107185) (lf 3408249)) (node (node (lf 1974449) (lf 138553498501216) (lf 1974449) (lf 1974449)) (node (lf 5973385241) (lf 1153055660595642472) (lf 5973385241) (lf 5973385241)) (lf 9445854497302812360888) (lf 12482797626)))) (node (node (node (node (lf 1597575) (lf 16643981379) (lf 1597575) (lf 1597575)) (node (lf 16443138197) (lf 1135007169977614390) (lf 16443138197) (lf 16443138197)) (lf 1007709) (lf 1153060609606975724)) (node (node (lf 1243039678052057092) (lf 1080987068958376032) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356244535) (lf 17181376595) (lf 35738356244535) (lf 35738356244535)) (lf 1990819) (lf 3473689)) (node (node (lf 12953329823) (lf 105563719991326) (lf 12953329823) (lf 12953329823)) (node (lf 13893165191) (lf 855781796473192498) (lf 13893165191) (lf 13893165191)) (lf 15906726091) (lf 3424597)) (node (node (lf 8560118009301034123400) (lf 116560447045686) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16174948553) (lf 1044932977064640562) (lf 16174948553) (lf 16174948553)) (lf 139104933028083) (lf 837759151089598488))) (node (node (node (lf 11208417415) (lf 1116999922186387510) (lf 11208417415) (lf 11208417415)) (node (lf 101717107957927) (lf 1008908577555447866) (lf 101717107957927) (lf 101717107957927)) (lf 1810525) (lf 137455464202430)) (node (node (lf 10268893319) (lf 756688305382555672) (lf 10268893319) (lf 10268893319)) (node (lf 1564859) (lf 7674638242969750470664) (lf 1564859) (lf 1564859)) (lf 15638241445) (lf 3211559)) (node (node (lf 1351843) (lf 8265006123018195828766) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 882809991307231294) (lf 114912455598217) (lf 114912455598217)) (lf 138554573168874) (lf 3490145)) (node (node (lf 16040583345) (lf 113262583201856) (lf 16040583345) (lf 16040583345)) (node (lf 8117540287063797563540) (lf 1098992670636671056) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8121147447) (lf 13087522846))) (node (node (node (lf 2885804043) (lf 1080966176089964602) (lf 2885804043) (lf 2885804043)) (node (lf 136901614297241) (lf 1116998268757835840) (lf 136901614297241) (lf 136901614297241)) (lf 1843297) (lf 141303956250817)) (node (node (lf 7969714099905612644488) (lf 7822239225953552613400) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 141300197695665) (lf 1153051256106614792) (lf 141300197695665) (lf 141300197695665)) (lf 1908841) (lf 3424567)) (node (node (lf 15503532199) (lf 11274911784) (lf 15503532199) (lf 15503532199)) (node (lf 12249052440094493458500) (lf 140753864228980) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 62129856913457) (lf 3285391)) (node (node (lf 1450033) (lf 16643981388) (lf 1450033) (lf 1450033)) (node (lf 1777815) (lf 140753461166140) (lf 1777815) (lf 1777815)) (lf 13872496543863466164312) (lf 837761894164414504))) (node (node (node (lf 14026924169) (lf 1135017070347386952) (lf 14026924169) (lf 14026924169)) (node (lf 34638576115755) (lf 1080980466318344268) (lf 34638576115755) (lf 34638576115755)) (lf 843843) (lf 3514795)) (node (node (lf 1302559) (lf 1008889885857775640) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 936838893184614436) (lf 55531042086981) (lf 55531042086981)) (lf 136905372803273) (lf 3293509)) (node (node (lf 57727649128457) (lf 8265006128515753967656) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750412365) (lf 7674728331454972461094) (lf 53331750412365) (lf 53331750412365)) (lf 8892402629997261095088) (lf 3506553)) (node (node (lf 16174817457) (lf 7379535399074901999670) (lf 16174817457) (lf 16174817457)) (lf 8120901705) (lf 9445854496202495295672) (lf 12885450816)))) (node (node (node (node (lf 2483101701) (lf 16912449603) (lf 2483101701) (lf 2483101701)) (node (lf 101167016476820) (lf 9298113876334496874550) (lf 101167016476820) (lf 101167016476820)) (lf 679963) (lf 1153060609204256988)) (node (node (lf 14295408787) (lf 1135030259721961539) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405495) (lf 17180647484) (lf 106115691405495) (lf 106115691405495)) (lf 7852597349) (lf 3408159)) (node (node (lf 12953329817) (lf 116558836432926) (lf 12953329817) (lf 12953329817)) (node (lf 57729259986953) (lf 104465953980478) (lf 57729259986953) (lf 57729259986953)) (lf 15772246187) (lf 3359063)) (node (node (lf 1342130965958639626) (lf 138550679928886) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 679955) (lf 8707718984583891894322) (lf 679955) (lf 679955)) (lf 16443662549) (lf 89620398833688))) (node (node (node (lf 40133852209159) (lf 1135014320695902262) (lf 40133852209159) (lf 40133852209159)) (node (lf 9076653869361651925142) (lf 8855364999165921312826) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241820749) (lf 17249050817)) (node (node (lf 10671546503) (lf 105563317338136) (lf 10671546503) (lf 10671546503)) (node (lf 12819292319) (lf 936849886690279432) (lf 12819292319) (lf 12819292319)) (lf 16443547845) (lf 3195179)) (node (node (lf 1315073083908046852) (lf 1008893184392658974) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8560226109437932765320) (lf 1098982773421408318) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856929871) (lf 3228003)) (node (node (lf 16040419495) (lf 136352327729216) (lf 16040419495) (lf 16040419495)) (node (lf 729159) (lf 1071986466035187820) (lf 729159) (lf 729159)) (lf 16712130791) (lf 900827138461597726))) (node (node (node (lf 43432789794823) (lf 1135014320964337722) (lf 43432789794823) (lf 43432789794823)) (node (lf 12416524441) (lf 8855446067257749012544) (lf 12416524441) (lf 12416524441)) (lf 1585320401457348688) (lf 3162371)) (node (node (lf 1269787) (lf 7379535382582227583000) (lf 1269787) (lf 1269787)) (node (lf 1153027620231053472) (lf 792721505279934484) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 66528037642281) (lf 3391803)) (node (node (lf 15503646887) (lf 131952670539816) (lf 15503646887) (lf 15503646887)) (node (lf 12249124504285802504260) (lf 140749837729828) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 62129722499121) (lf 3482023)) (node (node (lf 167133284016168) (lf 131955220676686) (lf 167133284016168) (lf 167133284016168)) (node (lf 2023623) (lf 8560226106682844512324) (lf 2023623) (lf 2023623)) (lf 136905775456441) (lf 1008898686447255592))) (node (node (node (lf 1450145) (lf 123158389325900) (lf 1450145) (lf 1450145)) (node (lf 105015911276715) (lf 8855446078252865290324) (lf 105015911276715) (lf 105015911276715)) (lf 1925349) (lf 3227913)) (node (node (lf 10551960982613777399822) (lf 8265096191712208519192) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 116561655931074) (lf 801734202898137130) (lf 116561655931074) (lf 116561655931074)) (lf 9150666052579048063176) (lf 3408201)) (node (node (lf 128104447402121) (lf 8265042157312772997160) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 1062942977796046890) (lf 62128917192783) (lf 62128917192783)) (lf 16443662515) (lf 3375485)) (node (node (lf 11289920813158002606098) (lf 8264979114614571089974) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 14564368585) (lf 16980598971) (lf 1335372))))) (node (node (node (node (node (lf 90117) (lf 15033720928) (lf 90117) (lf 90117)) (node (lf 12550824083) (lf 900819986133090358) (lf 12550824083) (lf 12550824083)) (lf 15101272217) (lf 68727329366077)) (node (node (lf 936845490254889096) (lf 1008919579315667022) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 1126002723126591642) (lf 14161477792) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1990887) (lf 3244303)) (node (node (lf 855771900802154638) (lf 9298239960631389061144) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5302198343) (lf 801737501433020464) (lf 5302198343) (lf 5302198343)) (lf 9150666052578913616040) (lf 3440973)) (node (node (lf 128105521160357) (lf 9298167911833444024360) (lf 128105521160357) (lf 128105521160357)) (node (lf 123709085573321) (lf 1062950678941237296) (lf 123709085573321) (lf 123709085573321)) (lf 66528306159701) (lf 3539325))) (node (node (node (lf 1006706695) (lf 878304194132918326) (lf 1006706695) (lf 1006706695)) (node (lf 1499191) (lf 7600959380553625829434) (lf 1499191) (lf 1499191)) (lf 2056413) (lf 17248936127)) (node (node (lf 1237015) (lf 86871619387416) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 101165808287752) (lf 12953575607) (lf 12953575607)) (lf 7315693605) (lf 3178789)) (node (node (lf 12953329817) (lf 8264961087021922041886) (lf 12953329817) (lf 12953329817)) (node (lf 99135754527527676485877828) (lf 130854233047150) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13429788193594314408036) (lf 3359067)) (node (node (lf 12819243179) (lf 116560715481146) (lf 12819243179) (lf 12819243179)) (node (lf 1744981) (lf 936853188446388286) (lf 1744981) (lf 1744981)) (lf 16712114389) (lf 1080971123154092056))) (node (node (node (lf 13490004103) (lf 900827140340645946) (lf 13490004103) (lf 13490004103)) (node (lf 12416639129) (lf 9150593969139103825978) (lf 12416639129) (lf 12416639129)) (lf 1843421) (lf 17248952513)) (node (node (lf 13745439023113) (lf 123155503644696) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028284) (lf 7674701293364533772296) (lf 175926223028284) (lf 175926223028284)) (lf 7047274535) (lf 3244337)) (node (node (lf 125355601207458) (lf 9298167906335885885470) (lf 125355601207458) (lf 125355601207458)) (node (lf 5302231115) (lf 140750643003460) (lf 5302231115) (lf 5302231115)) (lf 1974511) (lf 3260777)) (node (node (lf 16040583335) (lf 131954818023496) (lf 16040583335) (lf 16040583335)) (node (lf 974919) (lf 1044939574134423612) (lf 974919) (lf 974919)) (lf 2023607) (lf 1080953531370700830))) (node (node (node (lf 1302671) (lf 109962102145096) (lf 1302671) (lf 1302671)) (node (lf 1531963) (lf 1008916274136842312) (lf 1531963) (lf 1531963)) (lf 1153045214430691488) (lf 3252619)) (node (node (lf 1269907) (lf 9297996766251510611992) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 140748226986004) (lf 581699) (lf 581699)) (lf 136904835915977) (lf 3350935)) (node (node (lf 57727112241189) (lf 8264961092519480180776) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071971074416656582) (lf 765703200144965670) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 13577312604388730732592) (lf 3277173)) (node (node (lf 16174686377) (lf 138552693194836) (lf 16174686377) (lf 16174686377)) (node (lf 6510288981) (lf 1153049061915164752) (lf 6510288981) (lf 6510288981)) (lf 141303956054201) (lf 13087719478)))) (node (node (node (node (lf 155659) (lf 16107724912) (lf 155659) (lf 155659)) (node (lf 12416606357) (lf 954863182198439990) (lf 12416606357) (lf 12416606357)) (lf 9150593986187708924056) (lf 14020088509751603462204)) (node (node (lf 46730922074131) (lf 1117009268907638868) (lf 46730922074131) (lf 46730922074131)) (node (lf 1423205656265465914) (lf 17181597856) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 1925315) (lf 3375385)) (node (node (lf 12953329823) (lf 9150341752166807830558) (lf 12953329823) (lf 12953329823)) (node (lf 13893181639) (lf 1098975076840013872) (lf 13893181639) (lf 13893181639)) (lf 7449960491) (lf 3457359)) (node (node (lf 6789194545579406164104) (lf 105565330604086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948559) (lf 7674728336952530599984) (lf 16174948559) (lf 16174948559)) (lf 68727329300565) (lf 13087473688))) (node (node (node (lf 4764852231) (lf 1008913531129298998) (lf 4764852231) (lf 4764852231)) (node (lf 11437512784544503578646) (lf 9298059835337991585850) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1663131) (lf 140754267586750)) (node (node (lf 3691241495) (lf 6715371531134182948888) (lf 3691241495) (lf 3691241495)) (node (lf 12819325111) (lf 7674584199774221926408) (lf 12819325111) (lf 12819325111)) (lf 15906709733) (lf 3309861)) (node (node (lf 319523) (lf 7379562407478526738462) (lf 319523) (lf 319523)) (node (lf 99135754527527676485861384) (lf 107762877497404) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1135039063399416036) (lf 3408225)) (node (node (lf 11879637135) (lf 138550948364346) (lf 11879637135) (lf 11879637135)) (node (lf 102762974726248130400632852) (lf 140750643200068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443547861) (lf 878294296917508126))) (node (node (node (lf 13490266249) (lf 1008908582051905594) (lf 13490266249) (lf 13490266249)) (node (lf 136902151184567) (lf 8855337980866691924032) (lf 136902151184567) (lf 136902151184567)) (lf 794719) (lf 141304224686305)) (node (node (lf 1261056275853262856) (lf 6863008534118911098904) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115691389105) (lf 8781587002582412951560) (lf 106115691389105) (lf 106115691389105)) (lf 15638257831) (lf 3227955)) (node (node (lf 10847144904496058220550) (lf 102265856147496) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551710789) (lf 140753058922600) (lf 59928551710789) (lf 59928551710789)) (lf 1974385) (lf 3244397)) (node (node (lf 1071961176731369638) (lf 14227767372) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1777875) (lf 140751447654460) (lf 1777875) (lf 1777875)) (lf 13872496543863466164312) (lf 11275624488))) (node (node (node (lf 1319055) (lf 1008916280780783688) (lf 1319055) (lf 1319055)) (node (lf 33539064487979) (lf 9298167929425630068808) (lf 33539064487979) (lf 33539064487979)) (lf 876645) (lf 3326211)) (node (node (lf 12550627475) (lf 8265042148516679974936) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1153049057888632852) (lf 1663171) (lf 1663171)) (lf 136904835899593) (lf 3506497)) (node (node (lf 26940786647049) (lf 7822257249148155150376) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071970524325265550) (lf 140749837746214) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 141303419347177) (lf 3424633)) (node (node (lf 12953460905) (lf 136355548954736) (lf 12953460905) (lf 12953460905)) (lf 6510288969) (lf 9445854497302812229816) (lf 13087752250)))) (node (node (node (node (lf 1597587) (lf 16644595832) (lf 1597587) (lf 1597587)) (node (lf 12416491669) (lf 7822347328837284118582) (lf 12416491669) (lf 12416491669)) (lf 761883) (lf 1153060609606975708)) (node (node (lf 10268876947) (lf 1117015865977405536) (lf 10268876947) (lf 10268876947)) (node (lf 35738356244511) (lf 17181597880) (lf 35738356244511) (lf 35738356244511)) (lf 8929278100447367282850) (lf 3490073)) (node (node (lf 15100813471) (lf 109961766567966) (lf 15100813471) (lf 15100813471)) (node (lf 1646665) (lf 1044932980823097394) (lf 1646665) (lf 1646665)) (lf 15906726059) (lf 3473749)) (node (node (lf 8560118009301034107016) (lf 123157516910646) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16175079633) (lf 1062947375842558002) (lf 16175079633) (lf 16175079633)) (lf 16712114419) (lf 878304192119652376))) (node (node (node (lf 13356032135) (lf 1135007169977434147) (lf 13356032135) (lf 13356032135)) (node (lf 101717107859607) (lf 1080966172667117626) (lf 101717107859607) (lf 101717107859607)) (lf 6510321749) (lf 17249050873)) (node (node (lf 12282175639) (lf 8855193843688383250456) (lf 12282175639) (lf 12282175639)) (node (lf 12819325087) (lf 7674647250169005228040) (lf 12819325087) (lf 12819325087)) (lf 16443613413) (lf 3227943)) (node (node (lf 1368227) (lf 8265042151815214858270) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 1044939577892864062) (lf 128107668906181) (lf 128107668906181)) (lf 138554371817700) (lf 3514795)) (node (node (lf 16040468623) (lf 116561118134336) (lf 16040468623) (lf 16040468623)) (node (lf 9003002018649834406036) (lf 140751448506448) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986896951) (lf 819744752982736926))) (node (node (node (lf 5033287691) (lf 1080966172667043898) (lf 5033287691) (lf 5033287691)) (node (lf 12953526441) (lf 8265096213702441074752) (lf 12953526441) (lf 12953526441)) (lf 12986944728738600517712) (lf 141303956119745)) (node (node (lf 7969822190145161576596) (lf 8264961083723387158552) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 869299194036617376) (lf 140748226936846) (lf 869299194036617376) (lf 869299194036617376)) (lf 66527500755017) (lf 3506487)) (node (node (lf 100616656707719) (lf 113260972589096) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249124497688531386436) (lf 8707655926492527198244) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 62129856716849) (lf 3375473)) (node (node (lf 62126769446953) (lf 16912449612) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728711) (lf 140753863868476) (lf 1728711) (lf 1728711)) (lf 1693419988264484952) (lf 878304193193394216))) (node (node (node (lf 1319049) (lf 113262784528460) (lf 1319049) (lf 1319049)) (node (lf 67624193450027) (lf 1080987063388209228) (lf 67624193450027) (lf 67624193450027)) (lf 942187) (lf 3547567)) (node (node (lf 34636696870927) (lf 1080947480969445400) (lf 34636696870927) (lf 34636696870927)) (node (lf 97926681079912863791333380) (lf 1044925284241702948) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905372803241) (lf 3342661)) (node (node (lf 101716168335525) (lf 900812289551695912) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843434573) (lf 8560090984400371990570) (lf 62127843434573) (lf 62127843434573)) (lf 9445818464106941382832) (lf 3539321)) (node (node (lf 1466419) (lf 837769591349788726) (lf 1466419) (lf 1466419)) (lf 5973286937) (lf 2056315) (lf 13087801408)))) (node (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (node (lf 134152768077988) (lf 8855446061760190873654) (lf 134152768077988) (lf 134152768077988)) (lf 1007691) (lf 17249034479)) (node (node (lf 1253525) (lf 1135030264486920288) (lf 1253525) (lf 1253525)) (node (lf 12953575611) (lf 950373883738456132) (lf 12953575611) (lf 12953575611)) (lf 7047258181) (lf 3440927)) (node (node (lf 15100813465) (lf 123155906297886) (lf 15100813465) (lf 15100813465)) (node (lf 57729796874309) (lf 107764488863812) (lf 57729796874309) (lf 57729796874309)) (lf 1941613) (lf 3408215)) (node (node (lf 10994736881380117200906) (lf 105565599039546) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1745107) (lf 1153025970157371442) (lf 1745107) (lf 1745107)) (lf 139104933028069) (lf 107212584878104))) (node (node (node (lf 40134926082057) (lf 878307492936286266) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076626847213796245654) (lf 8265096210403906191418) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389369941) (lf 17249018097)) (node (node (lf 12282224791) (lf 109961363914776) (lf 12282224791) (lf 12282224791)) (node (lf 1564831) (lf 1044936277747367944) (lf 1564831) (lf 1564831)) (lf 16443547813) (lf 3244331)) (node (node (lf 1315106069458231330) (lf 8265096195010743402526) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8560262138234951729288) (lf 140750240350270) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856897103) (lf 3309923)) (node (node (lf 12819193999) (lf 138551351017536) (lf 12819193999) (lf 12819193999)) (node (lf 974937) (lf 1099008063799459948) (lf 974937) (lf 974937)) (lf 16712130743) (lf 107212987531294))) (node (node (node (lf 1216014781350232070) (lf 1008911880586788928) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 16711622825) (lf 9150593972437638709312) (lf 16711622825) (lf 16711622825)) (lf 1585320401457315920) (lf 3187075)) (node (node (lf 2080595987) (lf 837753098675372056) (lf 2080595987) (lf 2080595987)) (node (lf 9445602264933327044768) (lf 87970862825492) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 62129453998121) (lf 3178813)) (node (node (lf 8486322021408760414342) (lf 136350717116456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465414) (lf 140748494700580) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129454063665) (lf 3506545)) (node (node (lf 167133284139057) (lf 138552290541646) (lf 167133284139057) (lf 167133284139057)) (node (lf 1630359) (lf 8707800059272789360708) (lf 1630359) (lf 1630359)) (lf 141303956283625) (lf 1008913530189774888))) (node (node (node (lf 1712289) (lf 131954482479180) (lf 1712289) (lf 1712289)) (node (lf 855786745484361882) (lf 9298167936022699835476) (lf 855786745484361882) (lf 855786745484361882)) (lf 1990885) (lf 3293449)) (node (node (lf 10551960982613777367054) (lf 8855392002071987912728) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125357748953282) (lf 93469226270762) (lf 125357748953282) (lf 125357748953282)) (lf 9150666052579048063144) (lf 3424585)) (node (node (lf 101716705222821) (lf 8855337967672552390696) (lf 101716705222821) (lf 101716705222821)) (node (lf 53331750395977) (lf 140748897353770) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243) (lf 3391869)) (node (node (lf 11289920815357025861650) (lf 8855274924974350483510) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 16711885013) (lf 2056435) (lf 1597516))))) (node (node (node (node (node (lf 155653) (lf 15033983072) (lf 155653) (lf 155653)) (node (lf 16308986035) (lf 7822320307239519846454) (lf 16308986035) (lf 16308986035)) (lf 16711885001) (lf 14020088513050675347548)) (node (node (lf 3422724115) (lf 1008922875703066708) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 107762877620292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1892547) (lf 3178773)) (node (node (lf 855771350710796430) (lf 92369580261406) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 6912860231) (lf 101166882226224) (lf 6912860231) (lf 6912860231)) (lf 7449976939) (lf 3490125)) (node (node (lf 128104447385737) (lf 9150666016837537234984) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448521) (lf 936845484885508144) (lf 14027448521) (lf 14027448521)) (lf 68727597867109) (lf 3383707))) (node (node (node (lf 2617319431) (lf 100066497495094) (lf 2617319431) (lf 2617319431)) (node (lf 34638307680295) (lf 7822320309438543102010) (lf 34638307680295) (lf 34638307680295)) (lf 1810587) (lf 16846282943)) (node (node (lf 2080579607) (lf 8264852997332330070040) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 855771899257929736) (lf 12953575583) (lf 12953575583)) (lf 7852564549) (lf 3195173)) (node (node (lf 15100813465) (lf 8855256897381701435422) (lf 15100813465) (lf 15100813465)) (node (lf 99135164195684672269221896) (lf 134152767930484) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13429734148749317144652) (lf 3391835)) (node (node (lf 11879669903) (lf 123157785346106) (lf 11879669903) (lf 11879669903)) (node (lf 64327135043605) (lf 936856486981271620) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461525) (lf 1116999920173121560))) (node (node (node (lf 110511187370119) (lf 102265520750650) (lf 110511187370119) (lf 110511187370119)) (node (lf 16711622839) (lf 9298167921729048674362) (lf 16711622839) (lf 16711622839)) (lf 16980353237) (lf 17248821441)) (node (node (lf 1261021641035644936) (lf 131951596797976) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1441187619047702576) (lf 7674728314962298044424) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449927719) (lf 3309873)) (node (node (lf 1368103) (lf 9150666011339979096094) (lf 1368103) (lf 1368103)) (node (lf 7181279307) (lf 1044949473497514064) (lf 7181279307) (lf 7181279307)) (lf 1958123) (lf 3309929)) (node (node (lf 16040386703) (lf 136352864600136) (lf 16040386703) (lf 16040386703)) (node (lf 581655) (lf 1062953972912341052) (lf 581655) (lf 581655)) (lf 16577781943) (lf 1080971123556745246))) (node (node (node (lf 13892837519) (lf 109964249628744) (lf 13892837519) (lf 13892837519)) (node (lf 34638710399027) (lf 1080973869248512072) (lf 34638710399027) (lf 34638710399027)) (lf 1153045214430625952) (lf 3260675)) (node (node (lf 1532059) (lf 8855301930079440338968) (lf 1532059) (lf 1532059)) (node (lf 614467) (lf 936849887495585812) (lf 614467) (lf 614467)) (lf 136904835915945) (lf 3375425)) (node (node (lf 26940786663433) (lf 7379535391378320605224) (lf 26940786663433) (lf 26940786663433)) (node (lf 936862535504150670) (lf 7010528451209908797478) (lf 936862535504150670) (lf 936862535504150670)) (lf 132507192107241) (lf 3252619)) (node (node (lf 1581233) (lf 131956428636256) (lf 1581233) (lf 1581233)) (node (lf 5973385289) (lf 9003074071839315427408) (lf 5973385289) (lf 5973385289)) (lf 136904835801273) (lf 12482723875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981347) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16443187379) (lf 1008906378532192310) (lf 16443187379) (lf 16443187379)) (lf 761939) (lf 141304224719085)) (node (node (lf 46730922074117) (lf 1135023667417153620) (lf 46730922074117) (lf 46730922074117)) (node (lf 173731159187514) (lf 17181179999) (lf 173731159187514) (lf 173731159187514)) (lf 1925283) (lf 3408153)) (node (node (lf 15100813471) (lf 100066161770526) (lf 15100813471) (lf 15100813471)) (node (lf 15503794375) (lf 140749300826160) (lf 15503794375) (lf 15503794375)) (lf 16040960235) (lf 3490127)) (node (node (lf 8560118009301034123428) (lf 109963377180726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132506252353737) (lf 8707908134668730171440) (lf 132506252353737) (lf 132506252353737)) (lf 13724918087124272316500) (lf 819744752580083736))) (node (node (node (lf 11208302727) (lf 1080963977066709046) (lf 11208302727) (lf 11208302727)) (node (lf 11437512780695877238806) (lf 927843783054819386) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 2056347) (lf 140754267521214)) (node (node (lf 10268893331) (lf 6862945483724127797272) (lf 10268893331) (lf 10268893331)) (node (lf 12819325111) (lf 7674593206973476683784) (lf 12819325111) (lf 12819325111)) (lf 16443580645) (lf 3326245)) (node (node (lf 352291) (lf 864777994974527518) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 134151156957244) (lf 128106595147973) (lf 128106595147973)) (lf 1135039063399416036) (lf 3440993)) (node (node (lf 16040468647) (lf 109964048269376) (lf 16040468647) (lf 16040468647)) (node (lf 134704470204565) (lf 1044949475108126800) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618513108) (lf 10603487262))) (node (node (node (lf 110512261243017) (lf 1008913531397734458) (lf 110512261243017) (lf 110512261243017)) (node (lf 101717107875993) (lf 9150485886046581620800) (lf 101717107875993) (lf 101717107875993)) (lf 778319) (lf 141304224555201)) (node (node (lf 1261056275853246472) (lf 7379517368183718068248) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 141300197744825) (lf 9002947931467330224136) (lf 141300197744825) (lf 141300197744825)) (lf 15503777959) (lf 3309875)) (node (node (lf 12282306727) (lf 105564391079976) (lf 12282306727) (lf 12282306727)) (node (lf 59928820162629) (lf 1099008062188847212) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946257) (lf 3309933)) (node (node (lf 1071961176731369614) (lf 15033172044) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1777863) (lf 140753058463804) (lf 1777863) (lf 1777863)) (lf 1693419988264583272) (lf 13087604776))) (node (node (node (lf 1450127) (lf 1080973874818842696) (lf 1450127) (lf 1450127)) (node (lf 33539064487963) (lf 9298239987019668127816) (lf 33539064487963) (lf 33539064487963)) (lf 942181) (lf 3350935)) (node (node (lf 1319061) (lf 8855337958876459368472) (lf 1319061) (lf 1319061)) (node (lf 1613893) (lf 792723705108496420) (lf 1613893) (lf 1613893)) (lf 136904835899561) (lf 3522881)) (node (node (lf 57727649128485) (lf 8264979106917989695528) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712209) (lf 855775192826740774) (lf 1712209) (lf 1712209)) (lf 132507057856721) (lf 3449251)) (node (node (lf 132504104607913) (lf 138554572243056) (lf 132504104607913) (lf 132504104607913)) (lf 8120967257) (lf 9187586568371679461560) (lf 12885426211)))) (node (node (node (node (lf 106663500726406) (lf 16912449571) (lf 106663500726406) (lf 106663500726406)) (node (lf 16443187365) (lf 8265096208204882935862) (lf 16443187365) (lf 16443187365)) (lf 778315) (lf 1153060609606910172)) (node (node (lf 10268876947) (lf 1135030259721961507) (lf 10268876947) (lf 10268876947)) (node (lf 35738356211743) (lf 17180549180) (lf 35738356211743) (lf 35738356211743)) (lf 1876069) (lf 3522841)) (node (node (lf 123708011454623) (lf 10603823134) (lf 123708011454623) (lf 123708011454623)) (node (lf 40136939708425) (lf 140749435043890) (lf 40136939708425) (lf 40136939708425)) (lf 16040943819) (lf 3490133)) (node (node (lf 1342104577679573002) (lf 131953610063926) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 1080987069898670280) (lf 140749434224690) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 139104664576213) (lf 900809545872900120))) (node (node (node (lf 7305658333200028598407) (lf 1135007172595253302) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7010591510958326464662) (lf 1135009369000869946) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321741) (lf 17249050865)) (node (node (lf 10671546515) (lf 100065759117336) (lf 10671546515) (lf 10671546515)) (node (lf 12819292319) (lf 855785093397463048) (lf 12819292319) (lf 12819292319)) (lf 15906676933) (lf 3309863)) (node (node (lf 1400995) (lf 8855337962174994251806) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 1062953976402378814) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 138554573168868) (lf 3539297)) (node (node (lf 12819194023) (lf 123158187999296) (lf 12819194023) (lf 12819194023)) (node (lf 9002984002601856041108) (lf 1062977067757174888) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986798647) (lf 878301993499017246))) (node (node (node (lf 1171471) (lf 1080971125435793466) (lf 1171471) (lf 1171471)) (node (lf 12953526425) (lf 8855392024062220468288) (lf 12953526425) (lf 12953526425)) (lf 12986944728738600517712) (lf 141303419248833)) (node (node (lf 7969822190145161576584) (lf 8855256894083166552088) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1153027620231119024) (lf 936849887092932622) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 66527500738633) (lf 3522871)) (node (node (lf 127005875314855) (lf 116559507521576) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124504285802504266) (lf 855785095276511268) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 62129722695761) (lf 3441009)) (node (node (lf 167130062790696) (lf 116562057658446) (lf 167130062790696) (lf 167130062790696)) (node (lf 2023635) (lf 8560172060188781084734) (lf 2023635) (lf 2023635)) (lf 1693419988130267224) (lf 107213658619944))) (node (node (node (lf 1450121) (lf 116559171977292) (lf 1450121) (lf 1450121)) (node (lf 94905178124558541550665754) (lf 1135030259721961548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 106994141370981130044981282) (lf 3178761)) (node (node (lf 10551960965571011592206) (lf 7822347312344609701912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115941660810297348) (lf 140748495519780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132506789159081) (lf 3293511)) (node (node (lf 101716168335497) (lf 7600959370658021179432) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412361) (lf 8707664936990316838954) (lf 53331750412361) (lf 53331750412361)) (lf 9445818463007429755056) (lf 3187075)) (node (node (lf 11289668611578869858322) (lf 7600896327959819272246) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 8120901657) (lf 8389615675) (lf 13423108168)))) (node (node (node (node (lf 2483200005) (lf 837769590141796387) (lf 2483200005) (lf 2483200005)) (node (lf 134152768077972) (lf 9298167919530025418806) (lf 134152768077972) (lf 134152768077972)) (lf 614427) (lf 17249034431)) (node (node (lf 14295441557) (lf 1117024662070427760) (lf 14295441557) (lf 14295441557)) (node (lf 12953575611) (lf 7674485120582419595272) (lf 12953575611) (lf 12953575611)) (lf 7047258149) (lf 3473695)) (node (node (lf 1581217) (lf 131951999451166) (lf 1581217) (lf 1581217)) (node (lf 44535120437257) (lf 114361558630480) (lf 44535120437257) (lf 44535120437257)) (lf 68726792478797) (lf 3424599)) (node (node (lf 15772115115) (lf 109963645616186) (lf 15772115115) (lf 15772115115)) (node (lf 1728707) (lf 1153049059901898802) (lf 1728707) (lf 1728707)) (lf 139104933028053) (lf 927831143637172248))) (node (node (node (lf 9740205152082650513412) (lf 900822184887795747) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653869361651826838) (lf 8855392020763685584954) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369933) (lf 17249018081)) (node (node (lf 12282159239) (lf 10201169944) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 1062950676256882696) (lf 1581121) (lf 1581121)) (lf 15369543845) (lf 3326251)) (node (node (lf 10773348921001831055364) (lf 8855392005370522796062) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262142083443769480) (lf 936856485370658884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175194347) (lf 3342691)) (node (node (lf 16040583339) (lf 13422395464) (lf 16040583339) (lf 16040583339)) (node (lf 729111) (lf 140753327554668) (lf 729111) (lf 729111)) (lf 2023667) (lf 954870333990141982))) (node (node (node (lf 10671480967) (lf 1008913531800387648) (lf 10671480967) (lf 10671480967)) (node (lf 16711622809) (lf 9298167925027583557696) (lf 16711622809) (lf 16711622809)) (lf 141302345474257) (lf 3195139)) (node (node (lf 2080595979) (lf 7822257240352062128152) (lf 2080595979) (lf 2080595979)) (node (lf 1153027619828400288) (lf 936836693356052500) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 66527500509225) (lf 3195197)) (node (node (lf 1384489) (lf 138549740404776) (lf 1384489) (lf 1384489)) (node (lf 100948774286038799349235726) (lf 8560145024297365651492) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13577312605488510992464) (lf 3178869)) (node (node (lf 1369155863667154984) (lf 123159530176596) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 2023575) (lf 1153049061109858372) (lf 2023575) (lf 2023575)) (lf 141303956283577) (lf 1080971124227833896))) (node (node (node (lf 1712305) (lf 136352529055820) (lf 1712305) (lf 1712305)) (node (lf 1126004372998078634) (lf 9298239993616737894484) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1876163) (lf 3326217)) (node (node (lf 720663361889681550) (lf 8855446045267516456984) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1026937276696404162) (lf 855777398426681386) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8855486620552901755048) (lf 3457353)) (node (node (lf 97318121808009) (lf 954855485617045544) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843418185) (lf 8560145027595900534826) (lf 62127843418185) (lf 62127843418185)) (lf 9224480056519836713138) (lf 3416479)) (node (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (lf 14564368537) (lf 2056427) (lf 13826023502))))) (node (node (node (node (node (lf 548869) (lf 16107462768) (lf 548869) (lf 548869)) (node (lf 8929061901273685835922) (lf 8855337975369133785142) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 14564270233) (lf 14020088513050675216444)) (node (node (lf 7748434236364146507923) (lf 1008922877850550356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 129753110380627) (lf 68723839311931) (lf 68723839311931)) (lf 1892515) (lf 3277077)) (node (node (lf 10805829785) (lf 7379454321087469649950) (lf 10805829785) (lf 10805829785)) (node (lf 5302181895) (lf 936845490254381104) (lf 5302181895) (lf 5302181895)) (lf 7315742795) (lf 3359055)) (node (node (lf 101716705222793) (lf 9298239969427482083368) (lf 101716705222793) (lf 101716705222793)) (node (lf 132506252353743) (lf 1062946276330930224) (lf 132506252353743) (lf 132506252353743)) (lf 68727597867093) (lf 878288798956634136))) (node (node (node (lf 4764803079) (lf 107214598144054) (lf 4764803079) (lf 4764803079)) (node (lf 11437260579116744491030) (lf 8265042167208377647162) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 2056403) (lf 16577847487)) (node (node (lf 3691192343) (lf 8855148807692109463576) (lf 3691192343) (lf 3691192343)) (node (lf 1581247) (lf 936836692550746120) (lf 1581247) (lf 1581247)) (lf 7852564517) (lf 3227941)) (node (node (lf 15101075617) (lf 9150404802561591132190) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527523827993837576) (lf 17181376672) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 139104396091627) (lf 3318163)) (node (node (lf 16040468651) (lf 131953878499386) (lf 16040468651) (lf 16040468651)) (node (lf 102762974726248130400632900) (lf 1044942878038360132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980549861) (lf 1134996726496591896))) (node (node (node (lf 11342651529) (lf 107214866579514) (lf 11342651529) (lf 11342651529)) (node (lf 106115288719529) (lf 9298239979323086733370) (lf 106115288719529) (lf 106115288719529)) (lf 1810645) (lf 141304224751857)) (node (node (lf 1261056275853262868) (lf 136349643374616) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 175926223028272) (lf 8560226073697495678984) (lf 175926223028272) (lf 175926223028272)) (lf 6912794663) (lf 3162419)) (node (node (lf 10846928731713944436742) (lf 9298239963929923944478) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302214667) (lf 140751448309840) (lf 5302214667) (lf 5302214667)) (lf 1958119) (lf 3342697)) (node (node (lf 16040583311) (lf 138551887888456) (lf 16040583311) (lf 16040583311)) (node (lf 974871) (lf 140750239547452) (lf 974871) (lf 974871)) (lf 2039929) (lf 1116999920575774750))) (node (node (node (lf 1695887) (lf 927851487487967304) (lf 1695887) (lf 1695887)) (node (lf 34638710399019) (lf 8265096218100487585864) (lf 34638710399019) (lf 34638710399019)) (lf 1153045214162190496) (lf 3293443)) (node (node (lf 10671579283) (lf 7600959361861928157208) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 140747420958740) (lf 1614019) (lf 1614019)) (lf 128108608430249) (lf 3408193)) (node (node (lf 57727649128487) (lf 837761894768394280) (lf 57727649128487) (lf 57727649128487)) (node (lf 1071971074416656526) (lf 8707655927592038826022) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 132507192107217) (lf 3375481)) (node (node (lf 16174817457) (lf 136354475212896) (lf 16174817457) (lf 16174817457)) (node (lf 8120901717) (lf 1153051262549065832) (lf 8120901717) (lf 8120901717)) (lf 9445854497302812360920) (lf 12483584058)))) (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (node (lf 12013838485) (lf 1080963973643862070) (lf 12013838485) (lf 12013838485)) (lf 761931) (lf 9445872513900345131228)) (node (node (lf 1243006692703223812) (lf 1080987066810892384) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1564735) (lf 936845485086998576) (lf 1564735) (lf 1564735)) (lf 1990851) (lf 3424537)) (node (node (lf 10805829785) (lf 102265185058846) (lf 10805829785) (lf 10805829785)) (node (lf 13490512007) (lf 97867272781874) (lf 13490512007) (lf 13490512007)) (lf 16846266603) (lf 3391829)) (node (node (lf 8560081976655523119240) (lf 12214435894) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15101206729) (lf 1153051258790969392) (lf 15101206729) (lf 15101206729)) (lf 13724936101522781798484) (lf 878301993096364056))) (node (node (node (lf 11208351879) (lf 1080971125167358006) (lf 11208351879) (lf 11208351879)) (node (lf 11437512784544503480342) (lf 954865381221695546) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1126020867216195738) (lf 140753999085758)) (node (node (lf 10671562903) (lf 7379454317788934766616) (lf 10671562903) (lf 10671562903)) (node (lf 12819325087) (lf 7674611221371986198536) (lf 12819325087) (lf 12819325087)) (lf 15638241477) (lf 3162407)) (node (node (lf 417827) (lf 7822284265248361283614) (lf 417827) (lf 417827)) (node (lf 128107132035269) (lf 17181179964) (lf 128107132035269) (lf 128107132035269)) (lf 131957302051044) (lf 3473761)) (node (node (lf 12819243151) (lf 12885524544) (lf 12819243151) (lf 12819243151)) (node (lf 9003002018649834406084) (lf 1062963873617641552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023543) (lf 10940039198))) (node (node (node (lf 900812294652502150) (lf 1080966172666970147) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 136901614297257) (lf 1008911876090331200) (lf 136901614297257) (lf 136901614297257)) (lf 778271) (lf 141303956250849)) (node (node (lf 6789122479188201341064) (lf 819738700165857304) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288670369) (lf 1153035862943596552) (lf 106115288670369) (lf 106115288670369)) (lf 9076870068535266164902) (lf 3359031)) (node (node (lf 11342766215) (lf 109962437656616) (lf 11342766215) (lf 11342766215)) (node (lf 100344827939109294114947140) (lf 140753327358060) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856946225) (lf 3342701)) (node (node (lf 1071961176731336846) (lf 16107044940) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 2023641) (lf 140753326932028) (lf 2023641) (lf 2023641)) (lf 1693419988264583256) (lf 837761893560287267))) (node (node (node (lf 1712271) (lf 1117002671837872200) (lf 1712271) (lf 1712271)) (node (lf 67624059232307) (lf 1008922871206674508) (lf 67624059232307) (lf 67624059232307)) (lf 876647) (lf 3482023)) (node (node (lf 120957017735316) (lf 954846689524023320) (lf 120957017735316) (lf 120957017735316)) (node (lf 46734412161093) (lf 855774099891798052) (lf 46734412161093) (lf 46734412161093)) (lf 128108474212521) (lf 3547567)) (node (node (lf 57727112224777) (lf 8855274917277769089064) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523156041) (lf 140748628918310) (lf 44535523156041) (lf 44535523156041)) (lf 9445818464107210014896) (lf 3473785)) (node (node (lf 16174686377) (lf 138555109113976) (lf 16174686377) (lf 16174686377)) (lf 6510288921) (lf 9445854497302006923448) (lf 12886237248)))) (node (node (node (node (lf 1409359877) (lf 16912769148) (lf 1409359877) (lf 1409359877)) (node (lf 16443187349) (lf 8855392018564662329398) (lf 16443187349) (lf 16443187349)) (lf 680011) (lf 1139548161054703836)) (node (node (lf 1220755) (lf 1135030262339436640) (lf 1220755) (lf 1220755)) (node (lf 34638576148511) (lf 17181597756) (lf 34638576148511) (lf 34638576148511)) (lf 7315726437) (lf 3359007)) (node (node (lf 1319065) (lf 113260301500446) (lf 1319065) (lf 1319065)) (node (lf 57729796874311) (lf 12349341756) (lf 57729796874311) (lf 57729796874311)) (lf 16040943787) (lf 3539285)) (node (node (lf 1342130966965346338) (lf 136351656640566) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 696403) (lf 8560145031993947045938) (lf 696403) (lf 696403)) (lf 16980549875) (lf 900827138058944536))) (node (node (node (lf 1122313) (lf 1135007169977540662) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 7822347331036307374138) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389402717) (lf 17249050849)) (node (node (lf 12282159251) (lf 102264782405656) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 882806691161735176) (lf 1564855) (lf 1564855)) (lf 15906676901) (lf 3162411)) (node (node (lf 1466531) (lf 9150485867354883948574) (lf 1466531) (lf 1466531)) (node (lf 7969930299079227113608) (lf 1071961175657136190) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1957999) (lf 3162467)) (node (node (lf 11476983951) (lf 131954281152576) (lf 11476983951) (lf 11476983951)) (node (lf 9003002017000365523092) (lf 140753059119208) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2040055) (lf 878304192522305566))) (node (node (node (lf 43432789794827) (lf 1135009371618508858) (lf 43432789794827) (lf 43432789794827)) (node (lf 16711688377) (lf 9150539929242110165056) (lf 16711688377) (lf 16711688377)) (lf 1585320401457348696) (lf 9482761497348356702400)) (node (node (lf 7969822190145161560200) (lf 9297978751853001097240) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1153027620231119008) (lf 140747018305550) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 66528037642313) (lf 3359035)) (node (node (lf 12282290311) (lf 123156577386536) (lf 12282290311) (lf 12282290311)) (node (lf 12249124504285601153092) (lf 936849888569327652) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 62129722695729) (lf 3457393)) (node (node (lf 1369155863667154984) (lf 123159127523406) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1728663) (lf 8560226103384309628990) (lf 1728663) (lf 1728663)) (lf 141303956300009) (lf 954870334661230632))) (node (node (node (lf 1712265) (lf 116561319460940) (lf 1712265) (lf 1712265)) (node (lf 94905178124558541550600218) (lf 9298239990318203011150) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1892581) (lf 3211529)) (node (node (lf 10551960982613777399830) (lf 8855364980474223640600) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276696404162) (lf 140748629737510) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 136904835670185) (lf 3375433)) (node (node (lf 128105521160359) (lf 7822320299542938452008) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434569) (lf 1044928579018129450) (lf 62127843434569) (lf 62127843434569)) (lf 7852679219) (lf 3219847)) (node (node (lf 11289920815357227327522) (lf 7822257256844736544822) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 15101272277) (lf 2072827) (lf 13423370312)))) (node (node (node (node (lf 4630683653) (lf 837769597188259894) (lf 4630683653) (lf 4630683653)) (node (lf 134152365310100) (lf 9298239977124063477814) (lf 134152365310100) (lf 134152365310100)) (lf 1007643) (lf 17249001711)) (node (node (lf 14295441557) (lf 1135039060579942512) (lf 14295441557) (lf 14295441557)) (node (lf 12953575607) (lf 7674512142180183867400) (lf 12953575607) (lf 12953575607)) (lf 7852630117) (lf 3490079)) (node (node (lf 1843361) (lf 136350046027806) (lf 1843361) (lf 1843361)) (node (lf 57729259970569) (lf 127555698163816) (lf 57729259970569) (lf 57729259970569)) (lf 68727060930661) (lf 3490135)) (node (node (lf 128655344099490) (lf 12482871354) (lf 128655344099490) (lf 128655344099490)) (node (lf 1990867) (lf 129754720993340) (lf 1990867) (lf 1990867)) (lf 16980582645) (lf 954870333587488792))) (node (node (node (lf 10268778631) (lf 900822190994817082) (lf 10268778631) (lf 10268778631)) (node (lf 12953526455) (lf 9298113878533520130106) (lf 12953526455) (lf 12953526455)) (lf 15101305045) (lf 17249018049)) (node (node (lf 6715326495144419672198) (lf 113259898847256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356260913) (lf 936823494652952584) (lf 35738356260913) (lf 35738356260913)) (lf 7449944167) (lf 3178801)) (node (node (lf 1315106069256880132) (lf 8855446048566051340318) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560262142083443753096) (lf 1044942876427747396) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16175194343) (lf 3211625)) (node (node (lf 16040419471) (lf 116561655005256) (lf 16040419471) (lf 16040419471)) (node (lf 680007) (lf 140753461772398) (lf 680007) (lf 680007)) (lf 16577880247) (lf 1008895937332641822))) (node (node (node (lf 1171591) (lf 1080969474624847936) (lf 1171591) (lf 1171591)) (node (lf 136902151184537) (lf 9298239982621621616704) (lf 136902151184537) (lf 136902151184537)) (lf 141302345441489) (lf 3219847)) (node (node (lf 3959676955) (lf 8264979098121896673304) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 1044923084413141012) (lf 1597507) (lf 1597507)) (lf 108807456308923179341512744) (lf 3244349)) (node (node (lf 26940786663461) (lf 6863008542915004121128) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929465358) (lf 7674728330355460833316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13577312605488510795824) (lf 3195253)) (node (node (lf 12953460905) (lf 131955623329876) (lf 12953460905) (lf 12953460905)) (node (lf 1108004269683425430) (lf 1153051260133146692) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 141303956185305) (lf 1135014319756378152))) (node (node (node (lf 14027071625) (lf 138549404860492) (lf 14027071625) (lf 14027071625)) (node (lf 1126004372998078618) (lf 9298240000213807661152) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1876131) (lf 3162383)) (node (node (lf 855771900802187414) (lf 9150593950447406153752) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125358554259650) (lf 1098971778305130538) (lf 125358554259650) (lf 125358554259650)) (lf 9150634525732254580904) (lf 3375437)) (node (node (lf 128104984289445) (lf 1080956277062467624) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192781) (lf 8707718980185845383210) (lf 62128917192781) (lf 62128917192781)) (lf 2007157) (lf 3441021)) (node (node (lf 12282388627) (lf 9297996782744185028662) (lf 12282388627) (lf 12282388627)) (lf 15101272265) (lf 2056379) (lf 14228414548))))))
set_option maxRecDepth 524288 in
private def p23479 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c55584a7159a12a46088ac48277002c555812902762ab40da81c303822abc5658a9d05ea1aec3b286a704f1000609486a70d6604f40008146827706f4557800b155609e409d86a3153a1dd40e3865e800f001c23a41bd80122acc0de8acb098a1d842eb86ae8013002455c446f8a26067a0d7c1b10e6e002c5558129035e11ba2ebc7750d4609e2237c5d7153911a65658a9d05eb142c2eb427980162aac0948278827700a4094865b029611a4237813b05ea175a32dc1290d5e1ac43ba87770d461ae409d846b0bad09e609d82790272128c56682ff159118463a886e08bcb17dc30945d780a206622bdc6870ea21aa21d6c40509ee17b219fc4490c250bd661286a284631c9c3784033825204fa004cc21001100be35387650dbe0a32007c30f0029002609b800b155604a45408ab1001205740af816d155a2b1c11884cb02b6003c0198031005e081c105820d08f615ec54f8acd07be0074253813f0bca1aac27f872706260cfc3788ac502ef0b841d282f4805f2ac40058aab0012057c556815d046204dc0b68ac70996056c0178a9d002204a413182050416083454f8acd003a129c0bb8aaf027e067435186a709261dd43b284ab0d6e1b7c3088ac882ef04a402881950d761d94353813e801300241d68ab1001208c409b8a81037206d45658ac3157e1afc2a58bf10aa22b1c56784ab02ee175a2f8c0510be10eb65578abf075a1a8c3ba86b70cb6014454e81c503822b2c561850b17d91afe1d682bf03af1a9461e81d68cb7002c5558129033217c42858267187e2b2a004c0090eea1a8c1d6c00b155609e41068acc85ff12cc0058aab004200745628a9f05ce0eb417f42798252129c09d4009955a04dc0058aab0252082c1068a9f157e2b3413c865b155e00241338ac3159e188c32fcacb098a142c624465b80162aac0948abf003a04e435387650e96129c0cf85170a261b24291cac915962fc4282852284f3002c555812915622a7c00e81390d4e1d9436f8aad04c6002413c8aae80131adc3578197032a11bc004814a84f3098c13c8ac3057e0a22308c26300162aac0948c37155e09e45618abf057e180c14545f1825206522f4c3f907bd12f6019815a82f717a41e785f082931b0c3b28740801712f400581731571002e55c820915662ab425e815d0c222abc096817b1572060c56384c300161ae432f86b1029208945618985153a1adc32d86bf1562071c565855103b1002e55684bd1572060c56384c30c222abc0ae800b189709ac55f400b825a065c0ca84730012002c0a58c2303f5312609686af0d6e052c004819898731e143b347378a162b2a364c6031591196632c800c8c232ae436485170c211b2625e8173155a04ac0c18ac702f62ac45658551042a082455f8acd156612642bb86110a262b242b8860310121cda308c61104c604c40cf465d8cba0032308c6110d9212f40b98aad025608541098acd153e15dc04281fa8d9312f40ae8173155a060c56384c30d92197c3588761825605240a5822500522b0c0dd8a9c8ebb0b9c17f8533014216a43ae475f8ec21d943a5473f8ebe1ddc39f475d85ce0bfc2998c29088a0fe41d946c78eea1b1a34ac0cb0ce719cc34a44bd98722b3455c84bd0aee184225ecab9097a18461048ab2897b311461c8acd157e2b24301849f0c222a7c0bd8ab1025e02143ae865b0d8e07ec1358265155e2b0c61d84b1097a2b1c562855705c21cdc0de8aca8ebb30e45668abf188a2b24301849f0c222a7c3ae858f07460e945628c4785ce12f417f4c458262050e25b81428e931b2c3b286ba8e6f141425f852308ea1d243ba87368c23084c55c45df8c22108c30c45d78996056c27d80310066177c2eb83de98870b9c17f4c418bf615f23b1c7510ec530fe0e18ac2987b1ddc3604c3b8262050a61cc21515711cf63ba86ae8cc7198c359466d88ea19b439e4c378a12065a61ac50f186714442174c318d5e1dd435f4c2f817a08f2616c7770d7130ae3018abe98530b9c25e82fa8d130b9c25e82fc82f705ec55c46698cd21a22613c1310962050a612c7750d6d308e35887770d91308603c8aa6983f0f4411e4c1d87f2306e22383b282f705ec60c8ac50262050c1098209042a125425b8a9f15662b3455f8ac9010a0e9409785770c06163c3ae865b0d8e07ec1358265155e068c5614c19826212f40a14c178eca1a9a60ac4a3003a04fa28cc519033d14d621f83f708c114c629884790a6926160968029029525163c28696926f0094261814a920f256c26d89c48ce3261c4c28587130119be0c8818b096213e2280c76b0eda1ba2194c501120e24dc26c893481931dbc3b8866f0ce21bf43498329078a0322485c7590df924261ff838f08c1140e02e8c128a03140448584d71211140626d84dd128911de28184770a01193e200864f08c5304e07080fc867f0ccc19683de86730cfc1e6833898230b9c1d684b905fd303e0718014981b1cac605c77d0e1d30263be872a980f0d0c1a8470d8ce21c32602c5ff0c5909f62fc861681af1a5c3c2868a819f035c1e880ce84f709f4216827a980712b427c4c01890211dc2974bff81d203fa5fec3f50b9d2fee0838bf497f30a545f94bf788960f8c219845697eb038407f4bf3815603da5f8cacb1592153c5584bef87de114a5f6c12d04ce065a5f5c1290279) (q (ReplayFast.packedGroup 6 0x1ca43bc82c508b21564304454f92b2257431885f30bfe17f44a58287159210dc2258b370a9e0b1437386eb0efa1ccc3bd87310c12153422c454f8a9e154459a8b33095614b235bc4fd0c6618ec35b895912ba1ce42988b20959700dc06546b789fa18f44ab844b0c66257421b862304ba22a41f784570e621ccc37586b712960a1c1618ac985260a444828949158f02ec3a746b789fa18cc311861b0c76091435b4ab187360eba35bc0e512b225743e587cd129209fc10189510a6200542908503166a0a5448244fd8b6e0694558862b0c522b1c27e89570d6e0cfc4ae46b792b210dc225828f056215244a58953050e0de416186b708b12a06399873089fb2a0408f84fc958f16dc558860a958711243074ab18bee257454084231566255c21b844b0bfe252c1438427034a2ac44a4829105861bac399873108ae2fdc1f78955157f22a455cc09d07652ace08f8462956306942db8aaf848a17aa556c6b908ad2a7e06b80c69503102445485b707a20fec4aa840112ae2fdc39487850d2e2a0454f8aab8576241254fc0a50ad62a76158894a950318ac2ff894b0e9e26164828761814a15aa3a7c10917e913f62db81a50bce07042318467071e2574211843f0726253c4a885310c5225544ac852105de132427e84af17bd1b0e15d84e98a8618ba0edc4e903b507161de8456834b07144548117034913862a28547092507160e28957023e06920e2c1c5086610dc36141c587de112c22b872b0efa1dec27081c5129a16dc2bf85dd0e96252c15886310afe07144a685dd0e96252c15887cb0f9a039414085170a8e1d062c985a10925182e2a186288bbb17cc2ff8607050e252a0e2c11d034906ce2a48952834b06944ab84010c7a17c20d2c5b70afe112c0e2828f034a24140d9894d05260a544a589490bfe04fc31886330bba18ec2a4895d12b2254c21b837908b21cac3be877b0c160afc58281a703fa09ea305c60b0e7314844a841b3834a24140e2828f0c7e11b416b894b04960a5c4a441a5838a0a3c2db81a5129a18fc315862f05b210b40d98100834b069459785dd162d06960e2828f0b6e0afc2cf895d050e252c2ff80e90c560a0408085dd034a2c120e2c1c5120a1ce44a6857f0b3e168c4ae8955086e2fdc395877d0ef61d04159894b0e9717d414386068e832cec2ee8b188e7318fc154873784ae0b5a378c4490c29071627081c50be6107c22585f5129603942d1895517ee1ca43c2869717e6252433ac2ad0ca707f413f41c58cea16dc2bf87cb0f9a194c37880df129607142ff895d17ee1cac2c985a10efa1dec30289510a42256431d86290e2314f429f84928de30f8c3298397089615fc5fb87290e561e143be86970e1e03dc5f983ab014602944a4808911520914370c40901a507162db87cb0f9a17dc31984490c2a18a4286854703891b563c2872885430a8405d80fe8d9310240e345038172140a361c9550b3a257225ec3e9072e12f235fc6ef0da91af65fb86b985861ade39887330dd51ace20284f10bdd148e20085228d63022407746af813603ba353c09d01dd1a7e0ce84928a47048429146758b46255232fc3ef08ad196e3c286e50585024e04980148ca710ec219895d0382255a2f8c44308c5175e185833c8b231df43bd456b889e0a4c06f80f68a47110c32984628a171c3c3be86f889c3167c4ae44cd8eda1c42262c39707c60eac6068bf6897b0eac063870f0efa1a32253c2b10c5511b62ff85b70c7e0a7431541c188020702234c0af01a50bfe264862884f3181c22b81f798121dea0edc5b709c2124c2fe853d0c51071e05980d2838b16442cd849283871ccc34f41c18882192423141bd8e621ccc3b841b7858606d634b87850dc906c605985c3047106be14a8b18827b008409e41a387f2111c1d8419787ea032a0a3c03d0d5e1dd433a413f8bfe04ee2e1862a801704cc26684bc80131dc4003c7330d25000600080071586308455882bf157d000609f8c211562001c56180091566002c5558129157204ec54e8001155a07140db8acb155e142c0cb86b90eee1b040ea81db02ba05b42a58bf1158e06bc5674001844a057c0ea86c30eca068c000413b98422ac40038ac300122acc0058aab025204ec556822502be00a40ea8c31028d04ee55c8acf03621d9409d41b195722b3c09f8c211562002c55586bb0d8617c40ea81db155e05740b6854b03722b1c5f881af899617840d4c4ab09f504ee09f8c2115620024559800b155604a435386cb04f205b456384cb0276178413c815d095a13ec2b58523159104ee56684a70aee04ea09fc0071586002409f8ab2827704ec0fd41a388da04a436581f6827f099455f413b800a04fa003c13b000e2aba09dc13b00162aac0d181b51562057c55640078276002c5558129000e1d9435d81af1562057c55681c3038211a2003c0091566002c55581290d4e1ce40de81c7035206c45568acb0a16131455c8007159a148c17f8ac8800f04a42bb8007027d148e0058aab0252175a0e3c1bd0d961a9c09d800b155604a4558815f15722ab40e181c115962a7417a86bd0dc61d3c0e38ac90a4630ac56685d7842e305454f41c780122acc0058aab0252175c5668577027e00140e345d780162aac09482ff85fe04fa0dec6cb00122acc0058aab025211b40de8a9f010a071e62581fa837b) (ReplayFast.packedGroup 6 0x256c4a485b107da10dc22b87290e621e1439986970ee2316c634844f129203640728c74991f0a9c1694c7f835e042c63f8957190b110c36a864507a2118a63fc0e1035e042c326895d034a256c4a485b108960fb421b84570e621ccc3b88c5b18d303bc545809b17fa22a262dc1a512b60fb4225864d12ba10dc22b87310e661dc44a485b118fd31462c385ce8db31df436c4c39872e0bbc1d34bf1987208aa367c7850d9d2a363b485ce951719344ae81a512b6161c05089548d4f111c353464d835e047432646ef8a8a317a326c1af034a256c4a485b10dde255c62d864d190a0f841ff8403151a2a24482894f115202ac5938bf112960a5c06f8bf30d2e1a6c3c2876d0ece1a2c38e85d318d2032a377c1af0892252431c85f71516184c30a86ef0966241464680ef18f210bc04488a90a222b342978c51129532360d7894901ca252c14b8c8b854e2cea5f8c44901ca2fc4644c21701dd30e661c86ce990f026c12a8c6d00ea033a642c1af18b60f4436a4c83813631f60728c7698d70c0c38cc7850e320f2262fc5bd0b82124a628c29d18d615a460246ef82161bba60dc6130c2a2ab628684b30a5d1bbe36a82a907ba18aa0d7c1af023e1bba32dc2950cb62b22377c949034a256c2d8895708960fb437788a904c2029c556895d086e115c398872d0e661db43b8868f17fa031c2bf8587011225541cd8447076e2cde60c8220955b25244ab86ef1152029c0d2895b07da112c4a685b1166e2ab4482829517da0b1c2fb863512b2306c3c286970d9e2fcc564822b01b2252c0f98c8498370fb42258c7c966f252437788a9034a256c1f6844b129a16c45568905052a2c8c2bf8bfd0ece1dac3c2876d0d2e1cb459b8bf2964711242f24aad821206ba54ec39b18351bbe08b81ae8bbb1db455641af834a17741308b27035e110c32081a512b62564484894f08ee135c58f41af929206944ad894d0bba09843778905035e22a41fa82950156113c4ab8bed05862c8c54e895c964725244a686ef120a0a540d2895b089e177445483f501562fb41638261164e06bc2d8844918a203645fc86970c6a188c3c2895916461d9c2a885d298a30a5422780ab01de317c0448785018e1a5c3478bf30eda104c556c72d08ad17764a4894d0dde241414a844f190625742ee80d901ca2fe44a5865b8d2e0a1c32d45dd834a320c55689570806110c4a4894d0dde2414230895d18a2256c2d885dd0b9e0fc41c7894e8bbb0a54055844f034a256c2d887670ed21e143be86970d9e1dec5f98ac90456104c4a581f30bba3216158827e99072ab44ab8c8188063172556c949129a1bbc48282950156113c0d2895b0b620fb45f682c3155a257421b828708ae252c398809b01ca1ccc077877118ff111c2e7858712a92ab64a4894d0dde241414a81a512b6113c05583ed17da0b1c2d88449155a18d44ac86af01b22fe434b878518fb1d9c39485d30ab6116a63dc0e50d5d2ab6224844f07da16c404d8c7701b210b45fc86130d2e15fc3c287670b9d1bbe4a481a5129a2ab41308c6512960a4415d8b188ddb1bbc3764c5f8d161ac40634aad955a110c2018c5f08c52ab6556895698f3026c63b4aad834a256c1f6844b015e2fd414780e1129a2cd44a5809b18ee257421b8287155931de22480ee98a306944ad857f0b0e3142385c7590e15317e22180e1034a256c4a485b11212253c1f88c770a6a11844aa83d108060e5c60988a900ca029c4a9844d06060f2438c87850ece2ff42e9858709ae317a63bc1a512b60fc41b68393071225644a9895109ae113418183430ba61d9c3c2870706ba015415d810098eb252c14b8bf298e717dc3154c718b5211143094c6f84aa033a636c25505b931ae14e82d898d30c641e44c6787261192632c2b318c703a4630c0630201317e4ae864b12b1316e3268c5a98bb18dc62dc44108c531661f88c5789ae174a62ac29905a50a8607082a098a70fac1c0845298a325541cd8ab8989f04244824c4d81760ad45fa4c4b853e0b5a624c38b06d1310604d80d2987f0bbc59e4c3d81ce005261bc4450765071637286eb0f0a1ccc34b8731038a03da615c65f014a1cd407b86a18dde1a82368c76d0da130863968c158eda1a3a608c4430d6d302604c801497ff11245f841b7836e03da5fdc77d0ef618225f8c5f90c252fb637286eb0f0a1ccc34b873101ee2cde2098456966b02bc1578bfa96670abc5ff41a5834a2542567c54106c52b36053829703651b561548bf489fb1b5434b41b387de112c06f8a9f01ed06960d9894d0a46255c21a863f0b6e06943e587cd054e13f4315862f129e151c2028abf09d6179a55fc5fd0bf6124a2a7c39f188113f60d9894d0c7e16dc0d282a70c5618bc21184270bee14dc2a1854912ba25644a9852106fa11341a1830306b61c1c3c286ff069e0bb4177895507f60eba0d9c4fd0c7a255c31d895903660dfc4a841b38b6e153c08b88a909fa18f44ab8109120a02940d2863312ba10dc55f87290f0a1a5c2b5894b0bfe18ec4ac82b10c621cac3be870112a206cc555c52106860d5235bc39b0765153e27e86330c7a255c31d85b70d6e2aac2a74abf88962fdc22b895507c20fbc1cd8447157d2aae4ae8aab153b0a1c54e4aab953a0a3c4ac85f5056e252439c87850d2e2aac564c0ab0ad51ce621b844b0dca))) (q (ReplayFast.packedGroup 6 0x26ec21b8a93152226dc26c8bb71a0a34045e085d5095a1dac27d876d09021324396852d177e114c2a68bbc9a0b26e40d289b709b22edc4dd89b30b0e2f04681c4ad0b5a120c27d4a91834a2a44549843707de112c22b872b0e621cb43be87330eda1c3c3b8868f19fe26cc2238d010b9e17541e380c7019602240b783b118322d62680c4470afe02841d94cff8b0e0e9c2e785d505da0f1c26880cb006e0e4419c4cfb937233ec67ec6af13650bfe2e082fe8b2b16942ca871099f7069422483ef19f626dc26c8bf70e621ccc3b885e58baa15fc2f24cfb99ee1fbc3f985f7089233e630c8cf30c2933de3f787f30bee18a42fb84490c32184c2cb8710875f069445c89b9136a26b426e83af1366111c1934cf5888e302407746af888e0e6c05086ae8bbb17742ea43af935a26e445c81a5075e2fda679c52718bd186629485a70c3133c64dc81a5135a137423b8bb699df22a463b4bf381a6033c1ee80370bda13441954985889e2fcc14789848eb318c4657875885ef06944d689b709b626cc4dd87f3135e1484177853116920bdc5a047058e661c12383c7070f011dbe1d283228eb314dc2ae46fd8b6e18ec25346938bd617bc2c981da894f17fc253450b8a160c8a348c9ad0cbf112c32f83af8e621cb4399876d0ee21a3c66a4327873600ec1fa876f078e0f0c06586910d261d6439986fd0ee20c9c2ea82ed0afe0eba66ac3f50076137466a42f7895e0bda676c44b08ad33ae2d885ce8edf0e6c1fa84dd19d2174c1e2876f0ee21d6439986fd0d260c9c06282ed01120ec2674c3f50076137406580090ba5339e121895099cb113c05280f699c7022435b4ce1877a330266fc42d0c2d33763b686fa99b730840624cd987e6032a66bc68f0eda1ba41614cd5997e032a669c0af021e01240684cd180c6020a667c6350bee182a365c7650d9533360de85d299970adc4c54aaf8b76167c5574cc9856e18c2663c5410c520f640338c48998b16c42e9495b87fa256a09dc2b90275330e15d80fe8def0d0c1b883ed08961374177830306460d7406686f687530e5c1d445dd8bba1daa649c44f1925330622782c70dca1ba43c2876d0d2e1dac07b8cbf878e174a65ec50d18bd32ee26c84dd13851d5618589b08287185c0a1821a8ac7158c3b5876d0ea90496092890899731a5c3c287670ba525761fd895c996f074c1634cb58c6632ce2db85ea99630bbc1914caf86fe26ba333c00d0e4e199a0d8c2ad036132a62fc8ca89857113c615495b8b52256a655c0a5018d32a61588c68994b0e442b949558556255238ac3db01a11c1e3998714819b1e1438340c5819a0ef4062495d87362572634c635189f150c31647578eb21d5a61bc3d107ba17aa0d8c1fd03612ae631989858b6e18aa4aec59d186d256e1cd84451571255e057810f01aa255c06949598aca179a4abc0951839254e053822d02d2032a0dbc44f036d06c612181b08ef732943bd41b58526029416181b50ad525362c886e68ceb0fd463441a5834a047c33a494b98b6173a0d2c1a5023a19d2454c0970029194e2ff81af995618c20d2c1a512b6255c4a683ed089619d46548653129606bc4ae8437050e115c39887330dd6254c16141af835e170c4a685f70c6218ac31a88a912b1254e1498c4e915306944ad8caf11520fb422586750a92254c1bc845b0e521e1434b8109130932be08b86748ca706bc2ff8ca901ca194a656c341085d32ae2a1865699530adc0d74ca78c8a08fc16b4ca58efa1da2651c1fd194309ec11bc1a1046b08d41ee82368ceb06bc33a8c9f847e0a8c64ec1e505a5326e32182d6992b170c4a74951813a2542648c0e5191b07f4639c5ff04fd25562fc865292a302cc1fe80d2929f18e463949058846109413f47cb872e161c1d546af8b520eca33ac94d191a241435788a9014a19d44a582930ad61a5c3c286e50f9625743e6c28705851f2e35788a9034a256c1fa8c8d120a02944a68675129615ac34b87850d16032c01b80c701121b941498c950f961f3464d83ff07ee253c4aa8c77058e038c0e8801512a20be41778b4308be017c0414675992a32441fb895507fe253c0728c8d120a1abc45480a50cea03bc0448c9d0872254264ec1a512b60fd4063868d0efa1c3c1cb83a905de2542648cc950cea118464d8c90827f0ab409f4c9b98ba325264cc4031881325664a8956992f03940774c95834a256c4a683ed0896323448286af1152029464b894b0ad61a5c3c287291929325e64689050d5e22a405281a512b60fb4225867501ca03bc04480c70d1e1db43968c9588ae10d44a846af835e1f2c3e6824301361abc06780e318393106059824318811abe33a86ae991b06bc05d8c8d17e9324e07b81b5058d32464ae81a512b624241c9894f08ee25644a8853109ae14845a44c8d857206ba33ac94d035e06944ad8423084a10c422184470892255c4aa895d17ee161c395877d0ef61d2c33a894a98ff07f4121821c98eb19546334c5b98161da260ec03f00292a2e0f882dc8c9b038407e850300e2024c068427988960fb421b8278835f06bc08e864c92930e6c60e464d929231fc48280ab035e19344ab844318b622a454580ef0c8a3232545c949034a256c1fa85b101122a2c634c0c700122ff262dc64d12ae110c0d784030c8a118a326cc7f120a113c326895d034a) (q (ReplayFast.packedGroup 6 0x1c741e446f58e3e0f22335c71b07910c2637a8308801b19ac00646658cca0032330c66100192efe2258c52977702ac07bc44f01ed2e9e1f78455889611525b5c0e1020e02bc07f4b598b622ff25abc44f17f11b562038cd28d9317dc634457d82363262093c12718e90e8608586d484a3094436441a38736068a17ac12d05e90bf617382fc873f0e7c2be40878742021a0adc13302b50ede1cd83b687630e6c1d843b587360ed21a4c2eb06910be617382f885f70b9c17d419f826a067a103c137040d0a8608582a0957317dc55c4b21854632522a7c5bd0a9d11be09a846e8a3304d428c46fb822e1a3e00a8093015a034217bccaf136d050e17b81428b73110c08f8c6685ef0bdc26dc443023e0e4c320846485ef0f4c17b89b9034a26dc26c84430fe6047c559890907ee26b423b89b3135e0bbc17c8bdc864f17542f2863713750bde0d2811f088624244d683d308ee26e44db84d905ee117c5a2837d135d0bde48489ad034a26dc26c88b9064e317417b43d38802110c31e8ab282870f4c0a188b9136a16e44d68a93034a00ec1f78bf70e5a1db434784db164e032c08480a51221136e0d284db0c7626da26dc03b07de112c1c084db08b61cb43b686fb065626bc1778a9393660ece1fd83b28b7306943f78405152613c41c8863b0bde0f642dd85b9067a0cd40218c1902b62d645db816316d52a4e5498b20966f1fbc3f9813f157e266c31580df051e3392590c4050fde1fcc2db85eb0bde12b42718741157e15143144a93880a2a4c4d983b3888e0e6c05083b295272a4c4888633136e04244dd89af15a314c455dc52116412a4e549863313752a4e4db89b5195e029430789b7157600dc3008bf70e561df43808433136e0e144d78531136214841a1834f014a2fdc396876d0d1e1cac3be8433080a0fbc06383a51526176c5dd4abb806e02945fb872d0eda1a3c395877d086610141f780c701122a4c2ed8bb1074a2cdc5d24aab814a029c48884811315261628180690e1f005405a8c128d2326dc4dd89af0a62148456843d3936a050c34883af07a622e234bc7ef0fe6022404c80c7014a244422bc1090a0600521e9c44b07de26ec21b8457048a262c053872d0eda1a3c0638089019600dc0d2803b135a0f4c4db872b0efa1c0439487850d2e1fbc3f985b70e1e24446578a9309c613ac2f08abf0c56261406f82b113352a4e380875913622aac4d74a9181ea10741ae475986160e1419e470f936e26ec21b80e102121c3c4d787558a621cc62908b4e8e1f26dc2f08cc307b60cf419d836d070a0bb44d789b10a420d0c1a743d389e20e4419e833907b20f4c176870f1366111c1d9c5a307651c3e395877d0e1e0e5c1d3857f0c76179a34ac3ef0896032c6108bee8d2322e420289ad07f626cc12281a50076262c053860f87de2fdc2eec6950e6906ce05281b28acf13c42f343af8892167c2fb86330c250abe03180e9055e04240804143936a22e40d289b902860ebc4dd84370d2210dc1f7844b0ace179422b85dd0e6226dc39984d90ee217522f2c58713660e6c68045dd8ace10dc1f7844b0fde1fcc22b8a910e621cb44d987330eda0e6c22380a10ee21a3c68083b30baa173c10684d1078e032c01b8391067a0f6c1878c0f010e00522b3c43707de112c1fc89b30b0e159c4db84d90bb9159e1fc8a9113650ebe4dc89b5117206941d789ad0cbe114e21a89ae875f0ebc35789b3117226d42248261034a26e41f78bf70e621ccc3b8856708a6170c67b4567917226d41d786af13662fdc396876d0d1e1cc439987710e561df43808433089206944dc83ef0c6a26dc26c85f70ba617541e3857f018e185c1d2851b135e32bc1ac448185722b1a1d7c8b9136a26e40d283cf07f226cc1d7848088a726dc26c85e4875f26d41fc89b308660f3c1e588b9089206944dc83ef0fde1fcc5fb87290e561cc439687850efa1ccc3b686970e021dc43ad868f0c6a26dc26c85f70ba617541e3857f018e185c1d2851b08a624441d780d919ca0a3c3ac43af885e0d041ab89ae8287069445c89b9136a0ebc1e78143135a102c2b389bb086e197a2b3c447034a26b44dc84dd0eaa33c43f787f30bee18a42a085951362183c1ba85650ace2eb23aac8b9034a26b401d89b909ba18d44db847707022c7c55d807f1759050e45c89b9136a0fe44d981430eaa26ec5488d048eab0fe44d983cf034a22e4240c3ef17ee1cc439985f719ee1dc431589b709b23314665414387f226cc4dc89b51172050c4dd8a910cad050e22483cf034a22e44dc83ef0fde1fcc5fb87290e621cb43c287330eda1a5c3b8868f0bee18d44db84d90baa174c662857f078e262c063814301120e9430b81fd044212dc4cd8c1908a62e9c48884fb01be1324672828f0c61114e07081090a0622a407743af917226e44da83af08a612044dd8657086e2a444d9839b088e34041cd81a507de112c22b87310e5a1ccc3b687710d1e173c2ea83c709a2031c0658089006e05bc1d889af18320e445ab833d06e21d52548c397086e0fbc5fb872b0e621cb43be87330eda1c3c3b8868f19fd120667e88b9136a0ebc22986350bee26e40d289b709b210cc22483ef0896115c398872d0e661db43b8868f0baa174c2bf83c7018e02241d28617044212dc60c8ba709f612042974453834a26e41f7844b19f6) (ReplayFast.packedGroup 6 0x26bc45c8143048226d400e8775130a1cb438f872b18161ca44a285c707de00040ee815503de2a32547c059152231dc4dd477d814602944888c3d01f91dd64da89b90eea1df21b0c53706c11df600e807715262a3c45c83ef028610cc22a872b18160eac1d4857f05da1df44d68aa385de26ba3bec40509ee1df419d4775936a26e4549801d000222e42198a8f0eea2a8c34a80710146029460989108eeb22e41f7843308aa1ca44a28a8f074602240a187ef0fe6030c3ba80d901c22a44488898b01ee16ec1478153181d1dd601b801d0002050c63b8a8d09e60e440f78b1f135a1dd418f8b1a9523036407280e11336244414b80f6951b26bc4db8ad1137507fe0ff80868fe3111c1d886b70a6b12e417d44d5857203fa064c0c90ba512f662d83a6862b01541818360803b000400e85351366110c48489ad135e0be461f41d787d2161c21d83ab097a302c1e38a8c83ab110c23041878b620fa41cb858708762d643b387690e32302c18a83a6803b00044da801d15ba2e1405089b2803b07543f889b90002050c0ae8b1d154e06240c0818700962d145788b07135a135400e84d703ae2faa229c34306b90756000845303aa26cc0508adc88a700dc3f880010286022422989111522038463b4a91968e195c0f78cd088a722e4061808903aa26cc01b89b50002111c64b899b08a62a425d8c49d17d52a4645c83ef08aa1ca44a280010286037c07a805503c2020a0eac9b50fe226e400081d5122203845488b85886622e41f78143163a11543968c15018e029c120898a966f10cc2c38455181a0eaa548c43311720fbc0a18089163a1154396824118ee1c7c4c58059137507564da843307460e5c3f889b911720fbc22580010286029458e845515221ca439680c7128a09044c585b10e36009c4d781d505de0c4c17c8b3c95cb02d40434a8f84b6050a3f8c1430002096c58e47278e4e0eda137c26f08411fb618c87188ed712bc17d4697829a073a348c14d0479054e0a98c2e8b332fb42e5400180f600022b8c71f151e2e14176857f076d00e61fa80a5086e33b43968c15018e005c4d986970e3e1ca44a284470736113c3f887ed0b622d642e9857f1a020edc1fc82ed135a2a3c01c8319136e1c641c58419073226c407a809100ae0a2632c868483bb26d421989b91376161c1d382ef135a0e4432b869082ab050c12089b5086622e44dc83f51376161c2ea83a70b9e134418f85af0322064c4d6815502820e4432b8b3680b3161c5ac400180021dac01b8289088e0e6c45c810912220294227811f136a01644dc83f502861fbc3f980a1130a1cb438f81dd0afe16ac2cc85a917662d642ea8657131613440f78711032215c40aa815309262afc6078c3283bb1cb466e8ae5088e0e8c35b8bb1076e0fe417689ad03ba0f0c2e483228ed722e40848911014a047c4da805913720fd454880cb0ed6031a548c8b913720fd460a8a9097df06f422d4bed87860c8a5c2c4d70ba92a46396845a951f337438f84d706460f0c2e9476b851202243b589ad074622e40848911014a113c08f89b500b226e41fa81430482262c2d881dd130b0fd422d41dd8e521cb438f81dd0ba51b162fb862883bb005c0ae84d7063226dc38c81ef07322a3c04881dd0cd21b123b5c447023e26d445c805913720fd41fc86b7135e15fc21a84550e5a1c7c3b545958b2a18a249bc34306b51dae0a188b904822d644c542899172042448880a5023e26d402c89b907ea26cc000843308aa1cac3968c0b0e3e305414480c7006e26cc21988b907ea050c3b5857f074e0bb449b89ad063e175249bc33909a217523b5c08913662ec41d28ba50ed60882144c8b900b226e41fa811f136a26cc21984550e5a305438f8729128a0e5c0008109122202942278143018e09044c585b10e32009c0ea83190ba5075645c8017014a050c0ae87f10fda1d9401e80dd0cee19ec07b86dd0d8a0a5c14481d503c22e123c2c1fd04691df61ec85ec8eef053411a405980f601623bac14304b61dac0c984f70edb12bc17e476b8282310a02cc059000301cc0004059823e26d40848911076622e41f78143136610cc5d387290e5625140668c0b00b226b44d782ef07520e9c044857f04b62e94393cc290441016601b88b9014a050c0ae87f10fda0c4c20284f70eb20cf419c89b106020bb439383a900ae01643b2c017011600f432e86768ea315fc04483b48e8f02dc00a473b869e0d6c06686fe8e6710245f946938c761a4a393c44d15211936087864c8e4b04244c2472388962fb20e2c44b038903261f980c88247048c64341db8c76076a262c433098904f6254813c8e4305a449b40f9889e03e222dc44b08b507e609781f883f704bc0fd41f5825e07d20a5c12b029506660968198832b04b40ca419b825a066a179c2e105e50d76226835c87570e5c1d543a7872e0e9a22cc44b08b103d622780f481f7113c07d4361889a0d821adc44d06b50d7e226835e827304a409c46f58e661bd2330c7650cc119e63b286788cbb1ddc32e46dd8eee1b72352c7770d491c6e3b6871a8e3f1db43b5471d8efa1c72380c77d0e0110863c284208daf1e1436b46e38dc61d1a379c6e30de50c2639383088cf71c9c33d46878ea21a1a32cc7750cb119fe3ba867e88eb1cec23a44218e46108238ec72508410f2639083c88e37)))) (q (q (ReplayFast.packedGroup 6 0x328416a47f389b217523f7c5490c6119ae3968c150e521b3c05380c70196022401b821d032207cc0a2822c8c9b077c16a45f1823a00021c1c6f30d590cae279817a824b12d417d400180020e0c04e83830656000421f840307621adc25c82fb087e04921c1caa700020cac20183830be10e361778bde87070e0c553800119020caa1c1c00107062444553832b08061fbc3f984430c9a11821c1c95507050e1e3bc8604870726ec4d989af06560e0c1f3863d13710e0e55380010656100c221846108720e344d88383070e26b44db82ef0cd60f0c63489b90b0e135c37fc3a718b6172a335caa700020cac201844308c20e344d88387136e14842be898b0156113c21c839718d231d44dc841b0b0e16c430285910cd50e361a1844f08720e5c55380010656100c2218c5308c20db463a8303135a0e344db852101de03944cd83550bea108437f4c878bea108263ac32b000215f44c580ab154e100c221846106da113c21c839718d226e432085b1136e1c6429086ff06a931a631e832a8deb1bd43b84c5381b203ba61ec4b905f91dce350877298672a046764c2f84b2033a195cc2f065600043f8c09d07fa1fc2617c32b000202745f9800100920cac000844707fa027435b8aa70fde1fcc06880b1181e3222606c5ff0c610d8e18583629807106c1aa4bf98e3e33742cc4bf3822e01240674bed85de2c6a5d9c52919e52b761a18420951f0f3c1ee80d0936b0f740694959860624da00ec43307c60dec177801c807300e41d5432b951e26b44da89b308660f8c55389af06f60bbc22a872d0e3e0cac4dc8bb305f22c6a323c449177d0cae4d98a8f135a26bc17789b508660f8c1bd84550e56302c1d3857f15ba0cac00084090c8e17dc2db862912b22b0a5dfccdf18ed2ece0008259048606944c584dd19892b761958a8f135a26d44d9843307c626ec4d7837b05de11543958c0b074e00043f787f30b0e26e4551c40904ba1a4a399c63b0b6e17ba349c5b70d250cae4aa89b513662a3c4d689b70e6626e45518433177e1cb466e84d7154e0e041f180010656033a551c433177e1cb438f83e317662b72195c03715460caa5d9c24300012e1602380ce968b140c0494b078c6617dc578c5b70c511cce4da8a8f135a26dc1c08aa7136610cc5df872b18160f8c3968cdd154600041d483a7011215fc12e873295c313b42494add98ae16c44c54ad18e161cba555c371126d2a9e08b800095270a5c548c0df17751a3e058868e951f000420387ef0fe6045c0248955151b034405886fa8c9b02bc32649858a1a14ba4aac09b000117962fb86350bc922e617683508efb252c1d544d5817613523bac355083618123acc57f074d184630886648e6303942fc87308bd7168c12d85ea8e8f17fc31547318c2a184c21784b30a2214ba387c51b06b11c361e385ce8df3090434842b5856a1a421cfc5bf04020e7a2f2c5c3056e18aa2d2c0e512a9157607f8009198907fe2ff842e816f02dc0ff451f81fe00245ac450b8a3e1812241c57f19c5040e1fc86ae81ff029c06540018002136c07f400181fe000408189af136e0df44d6845f888624220a1c0bd0e8d040e08f80ff80020db40a189b5020607bc4d7837b06e226b44d8804b01fe10a6033808281ff00044da89af06f626b41b681430096040c27a8371136203fc4dc88b907de0ce4176875907f226cc17b89bb061601ac22483650852117662184b50972185a1b0c57f0c2d0bde219858717ee077660683a6820726d417b800081ff26d40a1800103ba26dc27980ff020626c20eec38106f226b44d8804b03b9040e08189ad06f626ba0eec40509ee1d62081c04b080a1d6207fc00106e226ba01ccc0b0e5633b200ec3a918161cac22a4001803a00e41c989b7071e26b407f89b909ae0e244d8830311720fcc4d780010206077419389b307ee3172193c43905de142c1d441dd9172000400e803901fe040c1c989b7071e26bc4dd85310a422d3c570845f03b90c8e1ad855d0e1a1d6a0eec9b7135a26e426b8b49137617945a684ad1806120c0aac0a10b59040e1c989b7071e26b44dc84d7071226c44d783430206110404489ad135e05544d983f707621adc2d282fa82ab0c0c1f9843905de0c8c37c8701180d040e04489b7135a0fcc4d789bb0a6214845a7845f08ba26dc4dd852113722d3c4d684d7169210f419385e50ed22d343808c03095a0d3c24185ad05da0ec207fc01d00720e4c4d78001038214c431e89b703821cc44dd4039800222e44da8775130a1ca4066803901460f1405380a51316244415c85c3020603fc02a8065085a26c41b08630807322e43ba89b507de26143968c15018e1dd400e8001028622e43f787f3007200dc02080710efa26d41f785dd130900e645c8aab003a00043f787f300722444281806f0e1d054e05a8014807305544d98447011222e44da8775130a1ca44a2800102861fbc3f98039192e266c06f80f7051e0a5c4c585c3029a054c3a3823c807326d40a1800111721dd44c28729128a26bc21a86950072090463b8a91131500e64dd8775136a00740a188b9048200e44c54155811222e44da8775130a1cb438f8729128a0004547898b02aa120448841559172050c00089b50eea261439489450e5a1c7c0448a8f131609043f787f302aa31dc06c80f7051e303c2e1815282ab) (q (ReplayFast.packedGroup 6 0xdec433487390e60dd4432422587fa08925afc5f705d60e7422480e1085d2d7617382e90092101c19b4acf87160bac1748ace96ab0b9c1748cca82ff05fc6134b3788120e7417485bb15e302cc1ef4ac599a603da2cfc59f0812097465a49058c762bc2287c9050a56143c314415f97162dc40b2815f158a05e45af4b238712047c2324ae1887e0ec2272c4e515c117be22185ee95df0fb459b446f8822107c615429b853611ba2edc4ad0bb613fa546c4b518851f6e09b813505051c8609587208fb31f6c3ec8c1c8963037c672418586ea19320bcc4b1030a30ea016c179005924be33d86aa925724bc177892a85eb1a8c61282f4805b132c016815a8a0b14240cc426f8a0a1492136c26d04dd27f635286c103b126b6028819892f3154425f84de92bf00a40a546638cc6052a4a7c3e3164517be2018462845310242f7422784520f1c113404f880a1024027492780322faa379c02909860764618814a854b00f4379867c82230a94088435d86060dd41ae490790ee21d400a411182223182482c50d0a55220e1fd84450b3a2ac22f3c4ab0966179a378c3eb06ea1152365c3eb1a3519361f5845a8ad302742b2c44707fa0ec435b84b905f6145e0248a8c896f13b42f644738a2611ae25b852e859f136426b8978800718e40018472844b02741d84003800626b4695821b891611f429741ed8bee18e463840038c7217dc31685430436201c55c880f0006253c2e086391a5a069426c81ec843704dc0018639173604d409b827b0fce2c843f08639052e1ebc0ef8d2683db04d409b827b17222e5c5b982670fcd066e25a84b90bbd00160d28cbb120e27aa001c6390bee18b40018927034e00140f985f70c7218b4365850d18e2249c0d3827b0ad2253c2d78ab91352267c4d189a70a5e10e42d384b70c26086c2208253134a33340d24005835a00145b2826516c5000e31c85f703e6253c3168b210006066c30a85df120a169c28b8545044a34bc0d4c81f1046317a0cdc94f0b8218e42fb862d1572066c0d482530c99066e31c85f70c5a14340f9819b04a607b4235852e8337253c31c85f70c5a000c11281f315722c840cd81a704f60b3c5bb8988859f0894697895f103e208c4fe8bb309b227ea001c2cf00061b2a0d4c5650351000e31c85f70c5a180415e8927034e1bc465984b7096a000c5be46f18c7217dc316850d0ad214ba28bc517033d1b2e31c84738bee1bc2167c6390bee1bc40cd81df188a06940b18b55059e2bba235c1410b4e086a145c89309ae21aa0cdc639124d000e0018b5c800b09ac1388b6c80072f0c5ea84a904d60a2c00286df0db6305c61280330006066a002c47308d609ac14586df182e1b2c019800503f50dde1bb888310da0dfc432488387020dec43d4377912221ac1bb888285ab33dc3e341ed8c7207b412982d49a5f09c41328b7a96ef34bc138826516ed34be5e1826b16f9334e1f18cd29a5b32cc27d4d2b8c7217dc62741bd837a174a666c3ed09b233346764d29887e0fdc2314d2782160b62361c3cf0d85349621a84549a470aa420b4d21886a0dfc22a4d1f826604c40c742e3888e2ac2144c01719ca03ec20c80dd01b6008c38d809105c60a222cac6150b2a184a241c71f182a120a5f7c3ed07022fbc62b4cfd825604bc11644d399fa1caa1ccc4d3073134762238c969a3710dc22a4d198d0e024268ac3f5018d120e1fa848316b133d60ce83488907120c06346ef87f20cf22cac5f71766165234acc0f19e919a662f862e88eb17d430344178a06345400a43458c561bbc3164309882e0d0c1a2871908ea009c184451d87de33b21ccc37b086e0fbc2258695018e005c18c831f0e32105c1cc834f0a3a11d433480908e4b019439280829a2f0f441ed833a95cb2a9c5dd4039886600e21c1c38305e5039e0738ae49a2b02d45fa4d1381c203ba493c11d05b11d1626f803d0cf61d121afc34306bd054e0538926817302e40a946f58dea174a635c44d18d5252e2c3894a9a23150c2b7446787fe0e3c2334d0f89ae2d2a686c5210bea18224a5c94b074d342e244852e9a130d242174d07854e18ba682c2a705b12a7e0558a9f177534062d88cf0837f067c0df85fd0c6123e61f688f899ff029454f8ce491f30f9c1fa88f8875710cc1d54cfd8e020d52659c4ad196533ee05380c687530bbc1d44cf78b9e06f60de845499e70fd438f8c150ba60f1c0634927814a249a0cac05103292ace2218ab299e30f9c3bec58708761df2671c3ff08c530b661686c099bf0a54055872305852f7e0728c7289e313c412b8bdf02f60f642d08c430669334e27e8b2299a330543968bf6999710142788334997b164434c469f8de60032273c4e709de1a7a659c4ab0bbd32be2e184e899430a746274c998afe1c7c5ac4c059336112431c85f70c2a12cc072829d180a0a044a7850d026a0f5462f8c9585d610ba63ac4bb0b5931a6321829d18b7150c6024c5380b206f45fb4bdf8ca21aca591c43308a92a9e27e8bf68a3f161c28f49bb854e152431749b9928a2a4a264c62b0c5e25542f785fd0bf613242568492922308fc48849b7957e18a24d9cbf7052e037c3948945177526c626c81a4831b05040c649af89ce13bc24949ad933617dc31c84490c2a12cc4a78cbd0c59266e31c8b2293170a9c31549558c7e32ca488c29903fa) (ReplayFast.packedGroup 6 0x2952416c12301c2135408481228f87111c077410b8142111c0858d128acb042c69143298b0e0ca41fe8a54865315fc2c38d3514a90926396871f19d5048e0918000845b040c54683388247048c21e822d02320ca449f83ed0f861594492824912a224f42c381dd126a101c62047c387da1dc45408d2506f624d4393c0490e3b046404d8c6e8acb0fb43e287c3023215a449e858719d50ca608c809b04aa033c19482a3073301d416943298232113c6ad83291122223c50d8a4101be17d42b48a7907ce161c1a5876919d50d2e2c88c0b087a0f9c2c383a706961c720eec37b05de077422a432987da356c04d811904aa033c21e8ced0e5225141948a9317e601dc3f882f9187d0ca604d882d105e27ec3938565142d08b61cc822d1ab22492116c93f114e048c21e80a707ea171c6768c530e5a24f438f844701422d6464884830afe0fe4116825306510e664f28d5907311c9e21e83ed19da0e5c17b85870b0908b611686b68b0b1cac2c88729089e10f406f85f508420d2e1a586048733048c08e843d07da33b43968c150e3e1cac3808729128a26542d880ab15261c9c1d184471a662384429884f16b2324424185810b0a0fe41cc8a288e4f26544628c5313bd08b61fc87268247048c53f8947045a240c52381190492254453e8a7f01363104067840714da0be41bd82ef00ee2cf2523c435148e287a6aec37b09ba2eb2523c3ed19da1ca44a28a93148e356e14e80e50bfe0a0408c809b04aa26d416981a7181908b653f8d450e521cb44a286cf0e3e30541168a1f1ab308fc6a1422d814a0fb42d88c911526291c14e8bdf03e6254c1168987028a077c1298d48937330a41db4123824626e26abc049080e046402286fa9a2f101c02480451a2e03426aac0e3013600fc60e8d3d1aa704c410c4c3f947a28a41bd8c3e9aa315fc6a7c3fd1a6935361108c450c8d350e14f8c9c937326e4453893f086a350c59089249a9708fc64e4d4387ea33b464c872c93732c846a188fd086a23f41f688d519da301439489b911c1350e5908c051a8535261fa80cb0ba600dc2688190993b047464e4d439a86290450d8a930d36326664c899a9a8735144cd80030afe0a3c6a14d47889202842d487269a8b10d428e4d438e521cb44a2871f09622d644fd4d3799563386610851c806b010401a43618a360d82649c77b0b99321e2c38c8698070a1c0da4be581be0a4c6708784978b110c31b83d495d3158c2e9478581be0a4c649474797ca2ba41d28bda87ab0ac439883d50e8d10462088c0281af0a4c05284b101ae065a155c2ab0f090ec622183f707612e661fa85d297271dec3024b7f8a860adc0e74b79813634da5bacb7516fe2e641358bc496eb2e4c5bc826516e92e4e13882671725347e174839d07bd1a3e23f848709f2347a25ec3e709790c461e8868e806b017c0f0814f010600d418883949a83017c0ab8d4082bf080c6a1402d97b200b40af4d43815a021a4dac3cf1369345e60b840700921bec23f8487188613ec68b423b826e04cc11d4715879a1c526a0c30f0069305e0248c1716c934fe19e8337095e310a329c2b10ca6129a69ec0e3026e081c2478c0e8e3b0e5c21c871c8b9b17341dd85d4990f10e41f38c869a7716c46974c8789ae0bbc25ec4bd0ba91a4606f8c86849b0adc2e180b3049a1a42665c293050e332a5c2c259170934e611082190af2081a665cccb0f061bb416087b583a606923d9c7b30f6a0052022c0b1008a034269bc04d185d34d604e8a9c8e1f1c3c3234d33888e0394698c0a101dd2fe61b983430a42135c5fc4d2f8d6233c267ac0e519ea0a02696c43d05de252a684c043061e0ce419d8385079634225fcc3f1087a161c1778bf90e060d3a695c4431a551c1e21e858705de1d2c38383a686d30e2403383cd08c1019e033854906d134ae1fb80a10d6d349e21c83a8915f136426b88ae8353170c0d44d1b822e15a2379c1670de534362d88ccc999710f46864b4582122d123f9c3f50fe5315e1f58c568abb0fd42ae432787ca0c9a3aec4b50eb917461fa85d0924f05ac49342f787c60bda646c2ad191932461fa8cc481ff0fd407f45eb87f617aa591c443164504f61568c90825304a409e4c858886332a570c3f715c117be08d85ee822b045464245038212140a638c5f918e11c46102854e8c5b17042de8abf0e2218b22f4c39b0bd1334e1ba830306b50f064a2844f0bea15ac06f83c10841332e08f890888d3041c234473b86861cea2e8c5b10ba132ee1738447076302841d8435d86860d7265ac39d05d210242db83de99670a1c6864c7396320afc5824c6182120384630411181c20442618c2a700050dae1b58394984b0fbc1f488868bb7176c091c6390245176e1738225023a123c242847d0136033c5f98b8500ea30ec16e82210bb608a42d64bbf977e206a60bc48508fa13fc5b684fa97ab10f43ba4bc387f60b8a5dfc7fb0a42202a5d9c0e5053a31ca5cdc25505a508962238224972f0b9c174848508fa0ffc1c78335066e012c27d4b918b0e2fa2114c25f0b6e18fc1144b8b85ce08925bec449014216a45df417d82fa30ea5bbc42d01dd2dce216861496e31e9426b879685170a2c4484b6d87222d725b2c2e705d2101c19d4b63873a0ba4578c5c315e121ce22482eb073a03942fc842e90cf0db45aa887306e2))) (q (ReplayFast.packedGroup 6 0x29400285c719520ac413f81f3132616c414a872104561a6c38186d30d9e339400387670826107468a8b59011215fc13e851b12a20d5c0a783a514f1053e2fc80e50fb6053a390c71f182a1b446488b591a2a065c115822f0aee0214647470b87aa169434e84190d7e051e34e89a5014a0fd406f80d70f0a15ac4c989e50d3616c454f81d30e3e1b4400b85d318b208bc3908025028d1afe2fb844907ea18d4667833f0b5e15fc2e78767128a12c4426884b175d1a761498aca8b8311245ba45a588320f542d285f7056e17942e186310a6e15244d280a50f0a15ac4f289d703a21ed434d869d06860dcc120814d0e3e30543858d490b7b0f0c1ad441987aa02941fa8005089e171c6088c1f18aa226c44c8895112e28742d88be701ca17fc158865317be0a041e785bd0b8207cc0ce849304561b4c36786bf000e070c37287671a2a065c5ab80fb058e3244044841901ba008c2d583c914f605c45de4c8f83f6308c3904c5587aa304460f800517ce039405285c71326200c40285b10bfe0ac43298bdf05020f3c2de85c103e60674249822b0da61b3c00387671a2a2d6404485870b56277260fc2951325304609e8be792ea0f525e0c165058d2ef618c87649773161c303497593d211ce60189a487ab0014000414f8bf203941588281033a2f7c1018205089232a41ea85a518fa01e403d8073002a25d413e84730a5e0884255814f04c125d62d3860d041a13844ba4bb5895634225d7c5f716eb18d467c8cce953b169c2cbc59709c116ae2d58a9c835f06bc3154b4d829a07840e44b3d89ae0df42b044218afe25221dfc343019a10841df893695970a544fc4abb88462dda545c52117a929fe23e848509f529f623e848509f129a638e82550bb63552513c09b1709121e23f848709f50016002811904aa1c7403a8c8e86970bbc5134283889e037c2fa834a800b0a0c0024a1b89b22d2a141c1e505050cbe17788dc850719140908d048337066c17e4005800a0a0c61889008507001459e811d065e27a4072844918fa082c141432f98622cf41298005148a08fc197470f8afe1c3a214c385085125b663b821d01c6081a4a8c4470cab0edc4a48c1f05f50cc60508948859b0fdc608853515c10a6e19882fa850717e4141827f05360b3430a4359861e17a21a9c47b1a150cbe4a88a1c859f0d4c207835883bf2d64064c7731525001616780c90caa0cbc4b681df0b0e0014290854b0b8e321423b864517ce135c4df497789b225da197c0c90caa29f210bc32f0ed5032616786550192085c322812116a1085e00285210a9618042e38a01042e19145de47cb87ce1f2a0efc253024219140ef82dc8ceb094c33a40c9859e03b416780050a4203245a682cf12db00142a58c9c88f303942ff828081930a9c16780050a4203242e386010caa152c5008d03042e084423c8bdf12da067c5ba496d92da13645da40c9859e0014290854b0c02032432a8253059e00142a58c9a92eb2e0c5dc8553175d23e6642838912e919d60ef82d28cab028416740c98a622d32002c0890c020af42e387c30242110c050865504a6286c47c80050b0e19c411f88fb142e16c4322846519c60db40648a68800b195415e87c30cea286c12984430242171c3228ce308ee00145f440c989ba00ec0644a1b857a1f0c093c443024d19560508675057a1f0c32a864514362f0214cc2991946315250dc58713bd19d615e87c30242085c1944655857a1f0c09086551515063e0528674829f053c0c7434987120d22167c2cf0242110c077842d0c8a29fa244c131043d0ca6322832888f311e424485ac91f30f9c1fa88fa897712ec61d42cf823a2b2c3008531087a0b3c15e87c30a422aec47c8a7d169923e647c86010b8e15fc500823f041a2d3c1668bdf132616c450d85f513492aee56582bd0f862aec64ec6010a61326e2e3860114022aea5c9c4b9188528065c98a0098df04843228d289373111c10a89b8987f170c3174c219526234a1c3c5f50d220e1a28cc519085e17f40cf4c1f896612d41db4b9388f6122429542cf859e106e69583b1190a16ac17d42cf857a1f0c08e8acb0c0214c459e823f04a6264c46185b10a4210f41fa82cf1292068c2bf82ed16b2286c3b4841b0e020d5a167c5c708ee0b3c5a44b3d854e3272565c2bd0a961f0c090844301de10b415e854b0f86110c090865514ff118c1e7898a8d23113c3484a7d8b0e2772533c3e707e2299a52fc23b18392956187833c94970dc46924a47815635146108d1480c301840414a1b9726173a4dcc9491371280625985ac92a30a5c1fa80ab0b622a4c34d871f182a1b446488b59019608bc2bf81691336260a4a3ca2709ba25b2481c2a3120524f626e8439126b0bbc25e41f183e204746824925888e0eda335c2530cd518b631684e88f871f0c09149038c860b62472c0f500aa2b2c04148a7879e307a05bc0e3016d223e21186431941217e14f82d290a70a8c64d482f8546190c65747c383e204743218d048dab0e942e74329854e0b5a091c1230f8620bc52c809b16d610d436a82b9140216c41f684550e5a1c7c08380e118f2297c19485ce8dab0dec36a8a4a905f02bc1d0482d968a1b523e1c1230222296447280e1105a28042d887c30212140c044886110be02846778a5519e2297a3e1c0e1021231dc52f8c530f86) (q (ReplayFast.packedGroup 6 0x14505429b880610fc04f8ae10d6e12e414d80d1014606da283c6d308a2141c22886d3030e10fc5c58005108a15a23b3c00713e5141e0038a2e833317d43a583c10ad609dc07c82750c12160428380a900a206640fc46d38da6061a015c58708760f9c1cb844f0b620a540558ceb129633c43b382e1003e2514367871916ae03ec67e802a91cf14844ca41c78486071a369c44318f519c6468865b11b9147e2218c9686d3236c14986d2830f19c447b844f11ce02941fa8c0308360da44f98a2f0a3e061c6428a2091cf110c46788e70b6234cc0728d2f11dd23de09e867111ce23a6601899e91cf236c06f8293050e0f540db86e90e3e0ef42bf85871a5623ba1b7c36f12b12216270866490bb05342e182b704791f661f68712859310ec3e5416d82da0b223cac43b0e951dc63b88a6509ba25fa3b8c4d909ae25ca3acc2b117bd1b4e15b8b3a838716c4055822b0da62a040e187588edf33ac3b38771128a2a043accb570e2b104c6764713886e33b2386c3ed19ed1c2e2a18664877b0ef438647078a9219920ccc74903311bd62d88295015608bc2e982c70de603ea338c451000d158e38985ce897b170c15e85c70ca5118614982b71651117e0e982c888a716c414a872087ab0a4c3e64393851e0b1a1c7c37108a501161f68cde800b00140008007800e0114221811b071e24243f8438f800e011408d844318f615f404d82c1080611841b6838f07262e1464083d50b62277c1c487b508be332c4f1445f944a28fc1f8852115d10f5650c8a17199627da1c4c4d712ed0dce0448c7c85830f5400380450236110c20184610bde18dc320870b0582026c2c383e7072e113c22f8373071226642d880ab138e135c37a830313b50dce2c383e707460e5c2e3844f143e29b42d880ab07122e1453b86710606137437a42c1800e011408d844318f6026c201846106da0b0425e83e708be1c1c2908563170a0dca383c45f000e011408d8443080611841b682c1097a17bc31b89c688bf001c22f80448583001c022811b088631ec04d870b0bde190431b843907ce100c230871508be2e14160893d0e0e25ba160ca0712f628a414a82c088bf046c22f42c181560b0238ac38f170a1c521b9c007008a100c221811b08c225941b988f88ac7074c26c85628e2b29b449e8986897b10e417784d709791c2e022857d000d1bfe1f38439074d1bee2fb85c08bab07cc5ef45ab8b56317a2b1c5630ba9191e04d8c7e855b170c1568c0c858316c4143874b0ef21dfc3c186cf0e3e1bb411785cd02ce0b022ccc4b505f912f61f885988477161c49e4045800e171c022823b097a026c2cbc95b0092045c5478ccf1a2d12f6003823b022e2de21c3c22505ce346a11dc0070136001c4ad811718f22e14071823b13ba0d4c2bf89c1127a06921a9cc7d0bee191c19f863506a6081c622821e8477045c63c80e3170a02cc2e182430dfe033c11d8d4d0fb230742bf893d10d501161c380070136171c00384bd022e27745c28c17008a165c4f44045880e045c022804901ca17fc3ed86fa8b2f161c21c83e7000e101c08b804901a202cc38a89930b62252c2e782ed0ed20cdc380859105060db41c88a8b148112f608b84471716200c2b443878e16001c3f8800701360e1c4ee858713d10e1e5338007022e277421c8597170a04f425e8a1d14d6260c2d88386897b270421c8d2d05de16c425e84dd12c5165e0038117170a1d64535859714891d664e0843905de1c1c4a384bc8e2716bc329459788721c1c177859713051c2e0038117000a216c42e8a5d01362e144b88517087a29243f884dd14a6161c49a470986160e1469f46ff822e22144438243016e30740674517880e145a1c3c2ef09ba0e1a2cbc4dd09790f862fb878d0f1e17021c3c3e70dfd0c8e2bf85cc800f00140038713070e0b342218c85023e1c2c2fb863718ba34a423283cf07c20db4314853706461e543cb85f7067e1854259859686471c2426b875906860c0c3b783228eb323d439dc2ef05f22d0a384c8f711f60d0c181843905de0d6c39d87090a36302c3ac8ac28e270e1c31b8b228e0b02241104387870e0b344644599874e1c4c605890b0ed216622d2c28705261d2c4a682c2870f32141c3437386e614841a1843d0e0a1d2a1c3c43d059a110c53c85210762047c2d28a7b11d2239c1cb858706860e1c46c80e51a7604f44664a7b91822fe445f4a7989b60b3446247058f021c141aa49d78bfe03943ed88730b822f12166c2cd06d30ac45ef85ff01ca110c08f836901de33d41058a83085d22660c3851e912f0ac462d400f85d2003a3bac7010b221dd244ac5f90502067429743a997260882193c43909ae0ea41938c0b07861da462c42ab8482053415545a78a4e06a60d48cce859b0b3431b85f7067e169c221861509b62acc1e789850c511dbe28d86148e17192c2dc42cd80021c2c4d580a507ea15ac34d871f19ba305468a8089190a136c4f689c706fa135c62c82cd0b9a0f0c3b789e28e17000420d84db18061c2c2c389a28e1732144d3899d0a420df426b85cd0ed21c0e380859117a919962e18cc88b4b110c08f83688a6b170c15b84e887630ec429a8d2a805700ac06d80dd0cca1a1c047441991a6196c46f4357895613e20a7c1d309b22f92003c8c308320f5438588730bf2039413185a50892) (ReplayFast.packedGroup 6 0x15ac4a287291a8a2fdc4e541a988920fb431a85f7067e2c9c59786190c2a15fc10685270ede2c540cf8b0104d606a21b9c3730d41131e14782930c62152426343738b4a22ec1ea86a30d6e2fdc3968c1506e632aa35bc3d50d4634cc63e808914c204f45238a048d4702943518bf70e5225142b5899c8d47163c4df46a1800a298a338c843107e1bea2eac0a511c916961f683f511d5163e05085a912a22df22c2c4b509662ac22c0c2970831131e263838106ea28e2263ca2306f228a2059c0b7048602cc06789b514bd12f621b83ed0f8614841bf84550eea1caa24ac3d110b9106621b8c2a87cf08fc42f43d9886e34da1eac00700010f26120885c864f0df4193431987ce31420afc3e70876161c675877b0e9503ae3da88c4805703ac0af4007800e1144015800513a506c63da89ec800f06c4015800714e906c60d8831905260fb4015844f079216c40558a9303861dbc3c2869b128a15dc38f86d10e52174c1178bf708b633b424c81670986163c2ad840d0ec61c6c3a1831709bd0f2601589988633171c015831907aa0fb415e84190ca60ac41e485d503850f2641a883907910f5615e8295106a20e44ff86530793026c19ec0e5151e057c60e431987da00ac227831905260cf434d89450d421c7c36886e50e520b1c5fb845b19da10344cc85b10156070c3b785d3045e0f242bb84990ab6059c263831706d3163c39f84de867b0a4c06f8b570962235a18cc31900560cf42ff82b101ca0fb4015827f03e6070c4cc433d87da27fc47185b101561c8434d872d0e2a339218cc02b07da0af42e3844f051e0a5441b8835106620e446b89ff0ca634cc07280a50bfe0f3c1ec85af14320a04307839708662fdc0ce80370e521cac3968c5f0e321c0438f8c15092a2e642e78cab09a2130418c8583074a282419e836d14220c241a841b186d2090c01583d5048606c46738c41080e28ac51f8a3505f22fb21b4c4bd06d1158e0a68b7e86d30da40158563083115a655384b08ac7232414984b1128a12e63948bf713c5106601589aa86d302841b443d58526158a1b4c2bd0b8e111c077842d035d07d621d81878b0e1d2a015c419097207d4060818707aa00ac1b4800514dd0f560028a0c86d3061c0fa84b9083234cc060836907aa10ec2c3802b0b4a27e21eaca150cb628ea1b4c69d06d2037c14383d5036e1ba46a7871f0afe0ef22b1c2b7163112e60fa84190a0e026c25c450783320fb438987350dda1cb438f87290d9e25142d885068973158c25c83ed0e261cb438f8187057a171c32985af151e26d42e785d304b2161c4b084dd009228122b1cd330971141e14a80ab03861dbc5ab822f0ba60b1c07d858101b600a4261816703f6308c0a544b98972066632d81988973026c25c83ed0e261cd4376872d0e3e1ca436780c1131216c414a80ab0056070c3b7822f0ba60b1c0f9857f02ce087412c896a89730fb44c48d510edd10660fa809b030e0af42e38abb035f170c15b81ae83eb061c0fa82c1800a27320fac2c107da1c4c396871f083207d469984b90056230225ccd33030e0af42e388d10b0e158a160c41903ea0fb4389872d1a661c7c1318187057a171c32982c10b5e10fe2e78587132110660fa8187087e10640c38974887f10fc25c8199119512e61f687130e5225140158b570ce20364229c4471a6110fe60183ed0e261cb44c482c1814a114a0fac1f5058212e41fa87130e5a305421f8caa89730a6c601818706d3001c51842c1844607d40c382c105ee0fb421b871303321cac1b48c0b0f9610fe0448abb0e1506661f687130e56164439486d7128a10dc06f8293050e06621b4c8dd088e02845bb870a85ef001447842c183ea0a6e2ff870a8513022467941f58b8e0af40c3865705120e8c1f3858716a228045a781f505360b0425c8c0314621dbc4f942c18b0e0f9c544852105821c4c17b876f0b0a27ea14dc29b11d20da214dc58707ce2a2429082c10e260bdc2c289a683eb171c15e81870cae0a241d1858716a228045a783e7089e098c21f829b0a0e02940eb8b27011a022c1308215041a057457a8b15172604e42518b430d461aac363823103ea226417945078056233a14dc43f0b8e0af40c386570512161c1f382c10ede0a6a21fc5c7057a061c32b813e8513061c21f850705121adc25c83f5180627cc5178a31014216c43b78bef0afe252451044b9919e196c46d42898b8e0af40c386570eaa113c2b4800501420fb43898ae30e521cb44a28c150972029460180cb13f6213c2d882950511141e21f85c7057a061c32b85070d6e0da41fa8c03164e28c412084370e26259c396865f09b21c7c51085cd0afe0cc451746b791e6300c5194507887e171c15e81870cae141c2b48521169e2cbc14385c3164e143c12084ab143625aa2b4ca3d180623ea283c43f0b8e0af40c386570a0e14845a7800501420fb4389837f12a21cac2bf87028a0f10f400280a107da1c4c396871f182a12e40528c03032e2c9c12089b912de2bd432f816f145210842e644b991c20a1c597443f887e34cc4e5443f8b8e0af40c38657027e1d540028d3307da1c4c50b87290e5a1cd44a286cf0e3e1bb437a429b8a622d3c473898e830f061c06084510da60a6c015857d0ece161c21d85a48537061c20181d5030e15f4228850701be0a4c143865b0536))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc244404582ce0fb405582950e460b1c02285070b62074c0e18ced08b6104c2ad8cb916ad070e2d880ab0e521cb44a286cf0e3e2a4c07d822f0ba60a3401484c30cc61b7a0b3c3ed0ede0a540e1857701561c8c16385070b62113c27c8ced17ee116c209840d16ae1a6c38f86d10e36174c1178317093213040b3836889f31ca439689450d9e1c7c37a447789fa00ba1eac3ed17ee116c017836d06f228140338a12874f029468a438991aa285c0528cd11a290dae45a89991806262219ac433074d0c9e22d8321138d0c6e1fc833485ef211c42285c0816f0fb426b802f07021cb41448570812f025c05b42c5837e072a0f7c5c3054618ba0d4c1e91a21066e2d480a112a2177a0c8c1891169063e0588014831313646624181809609040f082b7032219920bac6350bee331a09cc0e50fb5035e004800081930dc45a340b38032128c5f5405785de21e2004c0b3144e0022020cd450009002605981e1001100d60e282c4805f0e0422d4009805e02cc02b83f107aa00d4002804118fa04f44eb808905ee28345398cab0b62002462c4041800a04e4020808900be0a542d8800507e2035c47988db0192316206bc0050bee33fc0c780df0afe28c431b833e80bf00144c7404198ee03644c785b116ae1a6c38f8c59139d00d602b83f100820a540e181f30eb2015c1f88041052a070c0f9876f0afe153c2d88bef04460f542c780b300be01c4044821f12da060401a405f91c226cc47d40358b8e02cc02b83130d1e0f542fb844907e201043b7857f0c2e0cfc14a82230b1e114420580f118ee036421580e3151a00d40c4404187aa163c02b83f1008231f409e85a50112066a020c3d50166015c09c804100be02240ba4041806e01040d4835f0f1e035c41141a98f1a035c40f41758b1e0fc40ba8071033723544688327119d017e2e380b300ae0c4c34783d50272163c228840b089217dc0788c7701b210ac07182f902ea062401a8aa9067e18545a184b318020c7c27c8b4a806b18843118035017e347c1af4035806a017c1ed836b010506261f88aa516620c7418f838882eb0a4c4c4413984822c5c15b8c7280e333fc655841319c100be05981ef0a96015c18983d50c0218d45938b0d0272098c638819b165e2d0c0178b4b06360c7c0388b46805f05740c4818315522bd400d84a9005e2faa09cc3d50c6a2c9c23b80b303de2c34108854b00ae0c4c667813909a206a434e8b3b0c4e15cc2b7852905f62d0c18f8071955205d40388af70de62b4a09cc635164e152c0ae8b4b0312060c5548af5003227f409c44778bca0f521c4c0f70c9902ce05981a4865f0c0c3268729019a2aaa07bc7290e5a251438f8cbf01ed0bfe61986ea8167015c26e83130b8e0f5417f832f01650afe1c082bf0c990d4e14787ee865f137418985c708ee2c7c5a5824312b6030404d8c7915be038c17c8353167e083410a860d003e2c4c5798b49010a128c047857b00650bfe2fb863516960bfc27f8529095a2b0a059c05707aa02cc10886370626171c23b8b4b0626135c26e8771059a22ca059c0b3065e0f5402b83130b8e11dc2c7813d05f2098458d8b1f09ae13743b882ef13010cbe02b80b307aa0cbc00281a511e20254518432f8b1e17dc0d283130b8e11dc26e832f007615741c4432f89ba0c4c17c8b3f065e053c47d82ef11e50cbe19788da8713197c01d843301ae0e22059c3d50b8e18d42fb8b270e16098204ac03b01ad015e05983d51902015a015c09500550dce055829501f502ce1ea80b31906015a059c5c707aa015c1b980b28ac31584394438987da25ac2938a3d13ee0de4332845b0a6e0afe15f872e86e7026c5bc859681670f540598056857f1d5c21440b392b6026c63c8b8501b202cc35083ed0352270c3da82c71982071421983888167026c1498295108602cc4f842118882192c633405780ae0f54220890908a2051e00289bc80af0dcc10882bf06e60bdc05283d5000a015c36986bf028e1adc15b824116311b4e3c28a308d6f1ed44f2405785261a74426884b00ae0d7a15fc2bf04220dca351c379085108461ea88730bf203943ed8cef18fa34cc07284490bf232a41588bdf050208440ce827d112a2a345da45d590ba1ca40518561928a15aa185cc0912910afe1b982bf061506460a68545046a064410089ae885313640e9856086170c2c1ea435f981e33ba185c58f07da06a41af8bf708b623ec1b6837911ea019e185806686bf06a41f687290e5a1cd44a280cd0e3e1bb445b82930ad60b1c1e283c70ba60d7c02580ea86bf074421488c5117e22f42a88aaa80af010c05e8d40804f0de421983ed014a1cb460a80cb19561ca40668aab06be0f0c0138057199a1d9215fc373057e0fb41ea85a59a6631f40448cab0d1630544a2872d0a3a35145fb841316ae04f4505452793ee1c1c51b42bf87aa163c15f80a50a4d0afe1ea858f057e35145fb8a2e857f0f542d280a507da1ca4396872f128a30543ab8cab0196022401b8c7701b233945ab86b7057e0f541f68cab011231dc05280d9019600dc2fb86a306fe175403e8b051312199412086d2857f0afc3da8b17048226222eac3d50bee0fb42ea81d103c21c0a351c847108a1a8c4f947038b8e0dfc58e82610cca1b4e29b89b10ac11ade42a885113f61a8e60781431a8116960d483d48a4f) (q (ReplayFast.packedGroup 6 0x125c26183210aaa137a1b5c0e104310da61f6845a86c3038c0c7410181c204021adc7530eb60334540845908b6103c1dc835a86af113421a8adc86a7170c318435187b603f219fc4430242118a19ac10d17e90c8e2ff8628862f1bb4184c2910f990bde12e8956843b100431e846283a7074c10e40f981be0a4c07c42bf957e221213ec4eb09c62afa107c43708b1082e0728d3c80cf0a9c033420587c60cd20e4c3ed14cd07161f28d26835f1054184419b880a13c20ccc4490e61064e0848416830b10f4659417585622ae20abc549029f0ac460640f78a862412079c4e5032503ae5408712812b0fbc66f404b8d1630544a2872d0095019e3218c4e809714742098ce4808b0fbc1ec402780820fb42f8804b022e0254081802701be0a4c033804501e610d467681c50e52251425880eb058d03ce14980f3029e22c42b4897c808b0a4c08180450bee0fb407b843519da1ca44a2856b0962028c1e488b481ef0a4c02280f301ee2fdc1ea887510ee060207bc2930e52251425888cf0f321e6c0c040f394e215a44794067808a17dc1f68635067e15fc033843519da1ca439689450e3e0ef42b540678bca263a013c0410be2012c08b809502060c4c2fb860107da03dc0ab843519da1ca43968735128a3054376802701e6269c0338cb71159019e65b806681e7112402281030c0217dc0ab817507da10d467687350dda1cb460a8729128a0c4c0ae819900cf0294655819701f60b0c00b8023007a0a3436e8676804f010422485f10096045c0228095020603dc2fb815702ea170c1f6843519da1cbc3ab8313051e18c429b80f3030a0dfc21488ad0fa21f3c4b5802700ce25a20c2c5f7051e18c429b83ed086a33b43968c150e3e1cac60587010e5203344708a3d041e32ac1b88343126e06441e186d481e717c402084490096045c0228095020603dc2fb815702ea0fb421a8ced0e5225140c2837f01e606663c98791030103ce1478241014a03cc07a80550b8618c42a2819f169906164288855030105d61f6843519da1cd4376872d182a1c7c3958c0b0e020c4c2fb89f71196207441089fb19560dfc03389f50686009c0c88537074a173c2e685af0aa20e4c3184067870a019a079c0f300f601ac56a4157833221144238a33145e2fdc39787570cca060429b854912ce1a8c51640f7808a17dc22486350c2a18642d34095808a0fb40e4815701be0a4c0ba8095086a33b439489450ad612c405183c701ee0f240d78bef116503de1f680450392025421a8ced0e5225142b580a3052612c406f88ed030a22bc07b4185808a0f240e440958526037c1f689bd030a1dc407b802f11e602544bf4185937a0fb41208d470baa2fdc0178a7082eb055c14980450392170c2fb83ed0b8e114431a8175033618a42058537030a10d46768729128a03342b584b101460f1468f8aab0f3a17020c2c293040a082c258894513921ca40c2426197560c7c5db420b8bee1e643cd85c0840b17dc43188650b81055e02281c90b860fb40ab8205133e10d467687350dda26741058241058e1ed4470865f12dd082e1bd85f708a20adc3328549072a2e8a102c5f70c6a05d4338819b067e18a42bf8537040a10d41bd832f03ba28da102c5f705ed055e02281c90b8617dc1f6828f0c6218ac29b863502ae081421a8ced0e521cbc066875704160dec1b7820f085215244b4420f86a628e2105c28f0c6214dc4b28a29098e10a2102ca2112ce0afc5194157808a07242e185f7051e18ac31a86310a6e11241f682411a8e055c21a8ced0e520334102836f0a4e077400e857f0c2e14342358704840b14dc46c883d1082289451480270a92288a0abc5f70b8e11445108845108e28cc0ab85490a8e0e0426b8617072a0d5c5d641c987da07241498205086a33b439489450ad612c41e383e1119a2fbc46a42058bee280c4128827119e17042588477141d07262fb844907da232c4f889f3103e208c6a2837b0b821cb44fd8cdd09ae2fbc05b83c3196227da0d7c4dd01ed066602289f283231bfc1b0834e8097045c02540ed86fe1042025c041033a03942fc87db10e617c422483ed008a04f42e080ed01120e241ea872b0e5a302c38f8c15074e2344467801d075623342bf827d027a012c0c888aa81db01042fc80e5023a21cc09e85f1008a067422483ed00f601cc22e81af086a33b4395872d0e021c7c4c880ed131a0ce40cc80e50fb60ac45ef8281040a139a0d7c13d008a263a0cec449014216a44a8827c833313442e38c2704c20c8c11040ed886a03b20abc5f7153a1992076c37b05de0d4454d8cac8097012c07282b103c22f7c44a820b041e13bc0c9404181da07242f880450332045c08e85c708a201043d487a7033a235a020c1c90be201140cc811d0b8e11440528317012e06bc2118427085a0da40208729128a15ac42b885902ad0da62168427084621fc4408156862f029450889ff0ac201020e4c5f1008a066409e8998833b025c0d78423084e10b40ab419988a2047408b85f1033206742e381c9035e108c213842d012e1f9c3f58157856e01ac0ab41c98a0e0daa0cec0e507da1c4c396871f0be2141c08e85c708a217fc32982b1027a1f6c14085af033a072421f415780f214640ab801483930f3c65d85aa82af055c0e44219873a32520e9cc750431070e09b8d5282cf) (ReplayFast.packedGroup 6 0x2ec68f41c1884a2dca0bbc499063e05da0dec2d1013d06c62ce8612833f047c04f8211088218dc2fb8c5d079e306c362409f805a27a407d8999056e0f4c4f783351242027c07ac11f01ad027e0908ca6805b03ec4cc8481005a06f44f7402d81ea000401688c9033e03ec4cc82610362027c49080a50f0a04f44d541bd837a24820cfc0fb1332067c4f78299037b03d422e419f833e26ac07a800101f6266401688c9049e0ad44908761128a0ecc25c419f81f60aac4cc40f581f6266407a81fd135503d601688c901f62664150892107de112c13180df054606f40e0864313da03d41a985370a92276c1bc845b0e522514258854513a610d41df826904e6067c57d40f581f626641508921037a070430d842d084e108c01688c901ea35144e940f581f6266415182a11242037c131802d11920294394894501ea01540f285190399070607d89990546170c06f802d11920fbc544862b0be626ec4ed82f313a506f615e85f081f7027c490802d1192029c40c8815038227a41f781bd13de094402583b313c62fdc572872901be036c06e8945135603ec2368001012a33ec065828d011a09ea128c1bd13de027c4908297052a26ac2368000837b00b446481c113d20fbc04f8921037a26ac06f8a93052e077c566869b128a012c572857f01121c7c39480ff13c625241938c908383070404f8921005a232405383d3022627bc06b85b119d2069412983288383047c04f892113d2070401389ee8383027c490802d119209444d5846d00020a5415881c084a3027c49080df052e2b9426341d5814e16c464887ed01fd027e084881b102e105a04ec2bb18c101d604e8d4f07fa041c0708c8908d100fe04f83b4805b0754000802d028e2662016c1d5000200b44f788171036097a016c22304a2271c0ea8001022e023c4f4881b102e1c74513803f00ee01d40d2869513a60be426e89e306f60bbc016425183aa1c9c00041d583aa0af408b8c651242035c12889ee837b232449089e9004e27a406b83f51a6604f463489e31332274c4f6843317ee16c4686837f0e1a06f40d2857f09a207ac33541fd92220af42f881fc84a3206c40b840283ab206c40b8d1b13c6023c4f48251124202bc416820b03aa105417b89c700aa276c4e981a50dee27ba128c3171332026c12843179356037c149881b102e2b9468d89e284a30af408b847704a227ba130c3d313d209845fb84c684c31cb460a863b0b6e0f4c4f483ef053e266405380cb062e09840d24317814e18ec1e989e91036205c2a183d509a50986279825b065617ac35985a105fa09844e3429f8c7614d214cc481124109ee011861083ab019407e41c18b6e0f840a785430a9215142a3800113d20fbc4f689db06f2116c39a86ed058e06c440d881704b61d045d183ad0729051e15181d48227321408981471389044e6428113138619044de84510886001423186c31225051e64281131386110c3274113990a26f4642827b122607044e3814700023194089899d131a061418b878284f732140e089c70a42152c2988147000200244e2863d169d070664281c1138a114400289130fea1fdc1684147828e0ffc322833e846f08fc14c41fd853e08fc0fe827b046e0b4a0a3c4510a462714088814712250ad605d85bb056913be48e891f09ae244a273c11d05b913960088013017e347a0e1c09b0385097e2db825e89c700ec66c44d387de032c01d81e9194a271a264c761152622d2263c3b313c5122622285f70b2905de00f81768227044c626443f81c210fa020c6010081121e28186948907029c2414477822e002201cc587007111ae1fd85a304ae2552207c603059d0bde20482f685b7079416d425f854e097c204840e88bb009c06b444f82121c9220bc2bb082d10fe0838c78882b045c5134403822e0974049431183ca0b6206ac0df0831024e20480d5007e307404980ad0dc1035618880d4846b04dc0998234878b009c0024399829a158c2a182c48477336c676421f84b60caa0eac1190731046e14389a8811f023c08d807d03a9082e05780fc831f27ac003891c81a3204c00387b0811f100c08d85ef0c82023c04d8c5d078a32145c287f101a206c43da89df13d606944e7823b138503462f786450001023e08d8a27011d02c604d8c2e811f046c20a809b088603bc20180d1016215f42f78641078a082c0c7808f0afe087c098831108fa30ea047c57d0236100c04d80d10162110c077820b019e03045818ad916122c2c5508085042a005c0478aed0d0e05bc3548bb0882b046c03b81d4831f29fc24380ad031d0e6612a83990e390b46084850306bd08de1688236882714844ef41d38136074a075c0eb0f01103e31f84c8881b0a4c35c43e18c7a129a1efc40107b3110c086846287ab076c2fd890485ff10dc1f782ff06110f2615b8ab8878b18f42f743bd85762daa0eac40303a901060208006866b02ec19a43b98c922aba1abc0bb07910bce1b88d2506ae1ca2138c509135908ce1a6831d05e5002e1e88233001509ae0188b2904ca09c457d403184ca09ac57e400b8016056c01883de84df153413743ab9a321aa20fcc57703f10e4e00d83930079043e154800281fb0424609405d8162043c02e80fc874f2b0418f8bc8872724bc09441bd87da06f2030c38500c10e2621e834306e2148426984588703))) (q (ReplayFast.packedGroup 6 0x26000804f0ffa02ec031801f0012007402b889310de0fac10887a5005e1ca44a2876116be1f1a02bc0090422000405d8063003e002402b8063003e2d7c3e080c3800a21e202bc7fd009e00741f6837908b61ff4027801d0e521cb44a2871f00ae1e5c06183c718ad030e2b58b5f0f0d015e2228761016e073200ec86d113a22441f8837504221e8c22d8729128a1d845af87c48013018c05d8377072a03440e4804f14fa1ff422682e7001221b4448888910f60c0c1cb894f0866007417781dd0e521cb45ec85c919ba137438c8ba5064a1f7406182590f45002603180bb06ee0e54000801f01a207240278a7d0bee03f429b8057001107365af87b880af0b9c26b8bd900ae082c69082ef0e5a1c7c33281cd1051082e0098011120e253c332872d104e1c7c0e6c5b118ad03f602780fd06ee0e540e48a7d0ffa0b9c00980110fee135c5ec8be10c46187c5eb82930522015c10587bb120e209c4a781cd0e5e102c3ab824d08521f52105cd2115a20dba02bc057110d03f61bb839514fa2f8c26b87f6801321ac5af80090f7103460278812803f013c409848f08fa018c02780010176195c00f85ad14fa0344145889b1722221a068c48f08fa018c3fe804f000202ec32b801f01a216b453e82e706f203f4438888d09ae253c5ee8be90e5a0e94575809b19e61ea207ec7fd009e000405d80630cae007c0688379039229f4143843708aa1cac2c8874b0b0e21a426b8bcc81a321b444e8891113e22241ba894f0b0e097c395401f809e1ff4173801f10da2274448889f06ea0a1c21b86cb0e5616443a5857f007e1e8c0da82ff0cbe1f144ca83570fb9007e02787fd003e224c43788a106f21b2c39585910067061443e401f888e007c0278a7d17162dc43d482871799007e1d1804f14fa0b9c22380330bea0a1c05083b70afe034400f8bb681a309e41454033913602dc438401f81a20b9c5ee848f08fa0554106821515d62e745b0801f010a0eac01940d185ce2f7425284a917d208545b04063800202ec027806301fa047c06840fd888617dc31b821b0c29018e221836b00c60434609810107a218741ec40bb89b6000402780bb10de21ac00487b9009e21bc5af8871050e17d417382790afe161c13988688013009c00440bb900a09ec3fe83eb14961ca4066835d00aa251421a83430002013c15580bb10620a4407e8a910f8d03f61058b5f0f4a0bfc45040bb856a1f1c05d80fc856b0f042f288a085570fac5258729019a0d7402a872d182a1c7c3958591086a1134247847d055603f410583d101762d7c65d85ad056a17d414386070b0e0a8417f879e856b0fac3d4883903aa0e5c44642ab855600243d842ab878a1ec2150c2e704e620a213dc7fd100a0004027827a83c70adc2e181e3073109ee1ba887d054222042fa8287086e1b2c395859104f6181a150c3690e5225145af86c90bca1eec1478a91104d09ee2bf82e710fa161c43b827381422492128c3f9197504161fb8cba81f70f8c0ee4031965200c4588404f809e031631f811d054e0c42027c04f000103063948a4a815f16dc31f8d06809b013427b8b64809f013c0608401018a02bc08287a907721e3a057c0c1015e023c111840104a103160608401015e031408280fb04a316dc27240fb8526037c13980a301f5041604780c18182013c3d080af018a2cdc41580ab01be0a4c2cf889b01f70a1c0db40c581821f04027808f0f0d03063fe80af018a03ec060859f0f9103063fe80af018a03ec17385b7196a028c2b589450e522fdc128810508b2220c66780c084a30b9c21a822510ed03ee65a80a305d20e742048af1050e171c009801104a21ecc14886b9086e1bc422c80fb0f71094621b82870bea0a4c06f856b0d32251436c85910e521ce413a82770c121d2c5fb84590aee142424f83710b1a1d7c29240c5815e013c3fe8787018a0a1c21b840d0de2094422c40c5809e02bc3c380df05260b9c3d480c511061e7c5628ab901560adc3c740af809e02bc3c542518f2e0db41bc8b550f4504163fe86f110e2116407dc36d16b903163fe837910ce1e8a057c0af196903061bc8888809f041414381b501f6041402783d30f8102fe2008ab2809f16dc05f83ef086e1c4c39585910e9615fc122804f186e18ec3e281850f75013e2db80bf05ce10dc1f787130e5616443a5857f17861ef4122872d182a004468f84050f7221743d5804f00762adc1d280c4817f03040098011017e094460187b305fe1f02082c0fb0b6e03040098011020a02fc272825107f609ec14883af0f92226c446829981be2b9213dc3af107104161e480fb0f9202942b589450e520ecc4468bf707a6226a07dc0fb020a2d7c2408838820b03ec13d8299050e1ff40828bf70e6a1bb4161828f18c10a66240882a81f709ec07d82ff100903ee5af80fa84f7100431e83d8820b0a641ef829904f604145af888c820b221c61285b705fe1c4c41487290176073409d82b9019a10142168c3f10d2041429b837506290a6613d85b70c6618ec31e888d1112221c612828705fe1c4c4148735039a1bb42f182b508be1f5a13dc3fb197508662ff844301ca0862139c5bb04a109a608480ee84c30c642c3876904bf16443ca40e981d2086201cc3ed0071074e173848f04aa08940e9403f87fa00fa128c4011a3d08461738224839b) (q (ReplayFast.packedGroup 6 0x474016403f807e022400188550012171c3fe82e7091e11f4058884d06f230c442c815515de015c42440b187fe0cfa016c8550b8e00b201fc48b023a048c22480ef04360702016c84314fa343a008c009007e000c058879307ea00b4426801101c2110c086836b0bee135442c8105104621242d886b10ef902c610c8805005b0044088802c809f16c40538718805b004400483ed00061ff417382e9005a00fc3c9804f016200dc0608ced0e5a03a42bf80bb10920fe419d83b509a20a2205dc02d000600240748587017503a600483ed00060304676872d0e3e33ac2408822816302c4060c43701772d7c42c40b181c20fb41738ced04761cb4044871f182a068c0cb8849078e0c6442c810918ed013e3c9884302120dd4326872d182a1c7c39483ed089a0b9c0268c4d1045013607f8c9103aa0c7c542403f877a0042016c5ff01d2111c0048b5f0bfe03a421883ed19da11442e3872d0e3e194c2d7802d06322002019c881104e1e6c6298876805f2d643a88cfa802300bc00187b7002232a43e440118ffa013c3e0802f006602c40098011009a1ecc00483ed086e1154396871f0b620b9c67583190afe00fa058c37516da1ee2026c03300061edc004864710e6171c173848f08fa08942d64033809e1ff400480030f6e1f043c388730f9210dc1f6803308aa1cb438f80130022039402687bd00b232343d9404d81ca0bac1ce844703fd00be00187b70ffa013c3e087c506f2002402685c70026004415688730f661f242d8802e809b1ff402787c10f8a0de400480030f6e171c29b88730f761f24026802e807f00fc3de404f800608643db400980120f4c4094009900a0274004404d86e210d41dd83c308aa2b4449b40098ff6204c00480030ffa02c405d8371086a116439a86ed0b6e0e2442c8c31160e2ae441d8537051e0adc0278405196e139402687d28177204c00480b10ffa05d41c4809e81631ff43d8800310aa11b44308371086a116439a86ed0b6e0ac40a784a70a6e0cbc4368405016204f427240b1880a0b9c1ce82e9090a00445788049009a265419d87dd02b60a542f08b6917822ad2004c0031026150c00487ea809f211c42183eb06de033406040098b6e18ec1914003801230c40018009009e02c408887c6816303f4001804f0176224c45080090ffa037c08187a508320a5c058410381be17d4173822511160e5c1f182f310f903f6001804f0176224c45087fd113a0e2443e40bb8176013c0018009020a222c09084431142122c23e887d0a56191444e852105ce338c1c6886e8177049c00440b1905e20c200ec1890fbd000e0048003024e201400e8027000602c41318013091e081c0048643162a02ec1328b2e8177322c00440b1800620bc00440038162007406f80090176000c07e88910f46009c31c889f08320a5c64f899481fb000c00e80090ffa040c07e863906f20da439489451526209c1c4883881fb1ff40818379003a009c00180b10012122c23e83690e52251407e879b0c720d0c21a87a90a561a442908a8681fb0024258828f1a95000e05d80b1003a00243fe80fd02fa061c00187a113362c842bf81df1055061e3d1899b164215fc4ca8a930ee617420bec01d0206009c245812388fa14ac5df8b4e820702ec40240fd817620143fe8009003a02ec07e837906d21ca44a28a930fc6002400e80bb01fa009c1f684d915121ff406f80090546170c31585f305e6002415182db048e1f5207ec2bd024621ea001c0df06f20da439489451526000c1478ce516421e3a05dc009003a013c22880050c8a02ea068c8890b0e227a05dc1210886338c53e8b271696094c3b840b18012013c08c8263091e004c23e8147040e026c38e81d30c7231b40be82551a71018e12a85da80670dc43dd401d803a1ec2017c7c507da10dc22a872d0e3e0b9c16a8c57063215fc3dc80570f7900760888009809e0024017801d172e201200ec033003a0fb4000802f0012013c3fe845d0162018c1b48a4b06f221ea031c31300c6094405d40638e56164416f8013002210cc0c3806301a21ecc5af883881a310cc1cb87350dda1cb460a871f0e521b3c1f6844d0b620a4464880a701fe33ec38c86bd058e33f41158171060e09b41a38764817720a43de879f16be0bfc44640b18092045c0588c168067007422e803302121ec2019c01d08ba31343d8402f8ffa0004004801d005e00cc240845d0f760fb421a8a4b0e5616442f287c9030e09443de4033805e00740048c8510f2120400287c0805f00740048001005e2db4642882b0f4221e41fa8033113600145af87c0806716c417383090dd21c7c67583190afe015c443402f803a002400087fd002600441f6802f00661e3c05d845b0e521cac4a285910ec21ecc5af88390bea0a1c21b81870c0e15fc15040bb86e2209a031c78716be1ea202bc3f905c500ce2d883ed05ce004c1748011072200cc37486eb0e3e2a042e98bf71496134418d890680670e441f6801300220c240198bf71496241c0818880806716c4173872d0e3e30542e984d1067200dc07f878a805f2db4004401d809e000400e88930ffa002401787a504a2222c5fb8729128a1d843e38b5f11420bfc2408830805f09444458407005e2db444e402f91260de44a7872b0b222d8c418801f0f8e2d7c01988a0803f0a4414c401d990a) (ReplayFast.packedGroup 6 0x2b5c379812716de2dec0dc8bd112f205240ec407f97122f3c5e6855718520e9c0378ad70de6049c5b78b7b037215bc4e1402582222e82009cc2901762f241a689bc80172b045e78b5b00162e24009816b01661a943608025179615640ec4025803205ac05986ab0cf60c4c064806f15ad004e560800b16b600645c4816b179e02cc355867b00f62f2c05d80c900d5002e5e7800b00fa2f2a005cb5b15820db40098bc9004a05740b781610ed612bc199832d16de2e8469f84cb001617a42ec81e909f500962518ac1003202cc35586ad0cf61b8c01284af179a0c842aa81bf09be2dbc25f8184804b2b0417d8313007a008c012807e80272d6c2518ac1063a0d340588013046205843a68b6f04de06160d68bd081af1b8c4bc8bd081770c8418e8bcd0ed62f22035cad700d62cba039c073165d01ee03d8b2e80ff2b5c0d58b6e801308e4004889700122a5c0cc8184801300240848b2e8013035c0f885b9165e045c004807f0a6a01642db80bb199e182c2a184e90be60a3c16181af0dce212c5188a450b220f5421e86090a3606a20d7c0df036e06d405588d280ff216c02c8009165e150c0f483d50ae615bc1d98bcd072201fc2cc8232817724e429a85b712521efc3e089311246333c30585430522250c2f983d5058610f40d781a880132cbc08b8009049a02ec11e4009965e045c4528535126224a44a083f50f7e1f0454a8a9912461bec14885b103ba075416180890afe002437286e912921c7c60a818b126507c60f880d781ae092c123823904a211242fb8b0702ea184c286859b0a5d094648d823d165e02ec126ca31000a290a05dc0bb036a296a05dc1b5017508f611e88f0849717bc06b859f12362cbc4f383c51399091e61880d781ae17bc0c240d781ae047459741858a6208ec5e740d781ae2cba081c5871925035e06b811f1286091c12540d7965e035c08f824d0206237c48088fd052606145e38779128a0adc6104103820606d45204103820606d45224103800a14845e78103148616dc28784b3096a179c5e48bc3080a0d2c51d424d946206d44784103830a32f43b040d78206047c06b410394ba040c125c531179d08e608f8b2e81af119c69482f904962f2406b82388497119c6948ab305f210045e48a4d14a20bbc52b4247927e148449c423b8476027a081c103149d08f600288fe8477279429089cc847324ac496423780f22cba119c3a7149100b62e2802c83ab0b0c2808bfc805f0a4c01740d18b420342005c3d7001506fe0b48380837706ec0df40b1803602c20c5c3f503a903ce0c580f28127045c049404f87ea013a10dc2bd08ed08663da89ea842318d4244412382460d12106c2b70cca08d40e6420b8e2207fe0e6814e83fb104c04f41f78e82087a0f7c5bb048a17b20efc3650005072e29081ca83930fcc0e441dd852207220c5c1330262062a0e9cadb16560e9459641c18c5e070431841cd8a92000c270413b827610b426a415182a22afa0e5c37f0abd072666b8cfa8387090c06741c18bee195a0cbc037032d06be373851b17f5068e2df82388337101c024870880cb150403241918be20b5a0c4c11d049618fc625418793be09343da40fd83ce03f20b7cac116b605bc5e6406580ca0e2c1b38c4908560d420c1c02509861d12088c183184d030621c80c0815b034c0568d38806300c4135811104ce2be20bec44308c905d62fb86330c29056e1d2860482b317fc1424155880a16dc31d85668253101419b412784e230b40ec41238bf617f42708668822309ac5874105826604d40e541038a42296202ec05d002903fe01d860e81fb190c68840fb81be160207ac1f70c0903a62c2856f095e12b455840d184b612da014c02902561cf432c847112bd0326011803c81870f2c21740c187ca30e205dc3c5149d00fe38f8c1519a9002e1ee800a8043051c01f40138042004a058c4a104650186021806080e310d407d406384aa070a003c601000d0166567800280af10e40c8404d85ca06ba01fc0e514d100d6328819a80670fbc038402f81be10dc1438034805b056411e401d888e310a009c4a9070604a2008ca8d0dde0492004c93b1286161c4a04003805e000c08e8d33001200441f68063005a000c00987fd0066007421b858710ee0d0c1b88a4b0e561c04634841306a9007608e8033046e0fb444688810f5220e42198371174e1cb438f829d18d219d400e80d080670474019888d11021ea42198371174e1cb438f823716b220e2019c2bd03fa12f4019402f807e00460088009018600b610c8002802721cc001c057005a002400187fd089a191431c8643109a216442a83ed086e0de422a87290e5a1c7c60a811d00261e4c026882300b200bc424404d8006002401680570c72047442c85c7091e11f402688490b5a161c11f8b24809b000c004802d00ae191431c864300261e4c4268855088e32ec1fc80b7108500be173802f009a0fe442140138b8e123c0098147040e074a02bc0110012000c06b811f01ae009c426402d8006015c0168011001203d44264057805a00fe008845d001100b608e802d000600fc42687fd00ae210c1c880c9108d015e0048003007e21343fe80570f260b9c5a1884705de08944244057908e0dd41f6844d05ce292c19787290e5a14dc38f8c15009a07bc411403f824e00b60048003007e)))) (q (q (ReplayFast.packedGroup 6 0xba024c2c70dd2305406380890092273201dc803100a00ec04988c2807700ec4e6405d93ca0ebc04f85b704ba095c12d88c3000206943da805d170e2e3c14385e1134a2e34158814f08f22f7c0dc820916ce058c5a9405d8002027448d8c0300b900ee1d7809f0b6e200c402803b080a1a4c4f2823b0a621ed45cf8b83050e01764d282b1029e069c23c403b834a0ebc1d9802f13820bbc01d80790c76279411d85310f6a0df455e805d01022e0a03cc0791755012609e8993052a0ecc01783e9014a200c402804900fa1c5c3768673058e032c0e88037008d01262db8803080a012203ec25b076600bc4e080c105de15fc03e8221047614c43448ba88087000431f81908057095412e800113ce00ac10d891a8057090c4c9825d13ce16c412a800110062014070810718f21a9c021809f005e00ac13089a4810730c404f406d92b6027a030ccb719f61d94065405d86260e8c17782f917b5011e12d85b7010e053c2a2847b028203ca021c0e100b900fe20d802f805e27740218001022a00fc48c4043805e27740cf8443011e230402389a3050e010c48c810d01c2044c0778c4d07e602240ee8990808700bc02189dc808f00bc4ee80351232010e08f802f13ba110c0cf821d000e278201ac10d18c900be017809d123100be01a89e1005e000402181891321010e01a89e1005e000423689a304ae0ebc04f80fb118210241148119013602b438e402f806a278440087ff005e264414a83af013e010c4d18a9301f60a1c2fa894511821ce455189de808717fc023804313bd01260688086808f00bc4c88295015600d44f088010ffe241431d853d0a7e2a8c0fb8741118206940aa804b09c626fa021c0e50bfe00d44f0802f13220ebc04f8295015616dc158814f02ae09fc29b89d503e60de41078729128a1b3c0668bbb045610742de402f827a268c149803513c20f2404f802f01aa230414f8186806b00d422e403f93ba148c03689e0806b00d44df811d03ca30c4153809f05b22e6c33a80bb0c7e23040d2872d007e278201acc8513ba040c4e5872711820fbc01a804313aa0dc41a18a4b0e561c04023839118620122023cc8513ba0fbc4ea8a4b0e5a1c7c39587010e5203340f28371023a020c02a8c07071e0bb418083c3067204a426889e10b96324402389911642027a021cc8513ba047440087ff0222027c1af81e500c100d664289dd0e4e230408188010ffe00dc0f2803513aa0e1422780eb123100d64e58c8513ba1c9c46083ef03ca04743ff880100860d7c04f8a4b0e5a1c7c0918391006a27840238ceb12062642091cc8513ba272c39388c107de292c395870106860dc408e87ff1002010c1af8103009307f41aa404783ca15fc02388c1023a20043ff81231a462462023c71d008e026c12a8049034a088403b89bf139605e46ae4123823a048c1f38990824710dc28e872d182a1c7c39486cf023a0fb42d880fb1922268c5d9829d03e619d44a981a48223047440087ff070a0794030844f002a22a448c80971aae264446080fb1346080c5d940bb8176272a033c1cd00cd0236046808b0cc103d629080f51a4104163018746820710d421989ca81d70fbc05285dd0a3903a611f8c4a815b05e405640d785e2162410240c98b16142a05dc37b0d9502ce10081a2816314dc0e54067855a019a00cc1e7003101a614d81e2802701dc034801302120042056c1c70159003e31d85b704b601f4279860b0b421ccc3168625001d021e2db81ff0b26082a03fc43700fd021620281ef048a0adc11a84eb04fa09141068593073d01fe075847480fb18ec10f4067856e01f200cc543054e0414321854300ce0a9c27481230846006203ec5c3029a0b1434b407b821a04ea03ccc3d0eda05ea039c1450b5e08ba037c3d9021a03841e88cc2801f0544007406d800a272a035c103003501464878007135100964638007114500761588158803710ec5dc4019879e03a2009c2e905d6077a008c0b91825003e1e683cf099e26da005c16502950026004800b00e608dc54b800f00f600940088339045a1d74298850d0ae5004603d8bcb158200945e683211712156c622815d18522f2400d849b03062dbc0b98ba0801f2e245608a9716b600640b580511796004c5e6855b064212740c18b6f026601ac19c82e7151a12d4008801d07b60c34187800f181e30241858c35010e15e4249406b95822d6c028812500d5004e0288b5b17122b0403684ab1796004c29789850a222f441b18553016501b60288b5b15821dac035cbc9179602ec5c4816b0726008c035405195822e245ad816b003201bc56b8051179a127403684b5024a0c4c1c880c9130a035c33e406d96b62b040118b8902d62f241d3839280a32d6c5c484ab0ada085c29789851792144c5e884a916f60bd4493401382d613d40d2400b80e62b04005801302fe2f34036815d02d212ec60c8b6f17422f4c5e481a10412084c170801b03562dec5ca8ae715ae04b4028808502ee008c34f406d82fe04c45608bcf00da01e403e833905ce311c1fc8a550d2901b603e806d17962b5c011807e8027002c56080091712004c0ae8171184e2f3203fcc2901762f2400d82a50161004e5c48ac1179e00945e6855700fe2f2c2ba80130672311c1fc85d70167273c1b889d880ff2f3c5e684971712155c03f831300de) (q (ReplayFast.packedGroup 6 0x25141b980550d9e029c22886fd0a86194c1588073039d004600280190002007c17f803118a60fbc5fb872d182a33ec0448729019a1b3c05380290022243c37e891e80230164084803300ca108c00881390fcd0046084800508ae02e4008819301ce2ccc02a828f03e6267c4d0838f078608aa014c0050032000400f82ff0052247440589a7100e00d61598192805302740028019000200c45fb801f05fe314c3978757121e1ebc48f80e50bfe0ac42db8087181a0a0429b81b9034e02043da81cb1229007e0028019014e00c430783ef17ee1cb460a8cfb01121c7c3958c0b0e021ca41cb844b013e11242fb8033003e1ebc3d683af123e16c46488bfd009e0e942c187b10df6062c260891d122a035c026837f00ad007e04f800507de00045fb872d182a33ec04580a70c1e005c39a86ed0e521b3c4a28397012a0a5422e801f16ae0dcc14680dd0dbe1b6c33c8029075e27ac65489a8806703841344031814e00141f7802f088e00c4070810901de02240638c150e5a1c4c676809f086a2d7c3fc8486806300c40178447000a0fbc3d787b1122a10d4676872d0e3e305467d80890066027c4ae8211123e324424183f909dd00ce00283ef003200040178031122a10d4676872d0e3e1cac380844707360bfc48780e50bfe10bc1a083b3123e16c45fe84830afe0fe4139891306f622e2018c02f00320004053800507de0a5422e804b0066032c00b8031013e1c4c20c872901ba036c4a2809106e61a1401183b3101a204432c40298d8e19fc01180a707de32dc02d8029007a31ac11385b303f500c6002801900020a54019808908ba25744e88d450e522514564819d1351006e62383a8803300e401a8005003600c44c48019005e2fdc3958c31013e0a0c4c74019806a00c44c4801b0072047404187e3000a0fbc21b871301aa1cb4147871f0142006433a8995034a197c3f98421131900c600d8039006a00141f78031005e111c0f6809f0e2603ec022872d01121c7c2418b5919220fe42bf84d1133a195405b80fd134d00c601d8004803700e408e8035000a0fbc00d8031005e00ee5fb8c530e5a326404f4031807200141f78035023a006c01885b1014e111c01d83f9122633a405b81a5123a07ac321825309cd00ee2238039000a0fbc01a811d0036120c39687d9009100c600283ef0742043c1e8809f0e26314c396802f088e120a00dc005121a26241d082a9021e0f7405a8101013e06ec38985f500621cac103810b0b2215e4017858700362bfc1338b38807300e408e82bd007618fc12b8043007e0b7201dc91f101e204c2b24039806a047401c803b005e00141d989a901f601260f6809e807700145fb8729128a2a4c01d89a8807f0b2c593403b8c7e0a9c39b4039823a00d40028997131218fc597846b005e2fdc394894509620a3c13380af05b2069c5804035823a00e46028035013d00e601c846d053a318c48f4039823a00141f78c05013e1c4c39585910e0210dc01a80390112347464b802f08da223c4e889eb06fe1484167841102b500e6602809f008a001201ac005006a022401c8d33005d00d600283ef0e261cac3808d1d192e00bc6298587131e223c4ca88e701da001a015c0a107fa089412a811900c60b9c069836108a5009608480e1088e01d4077878b0f12026422b4015931e00141f1843319da1cac38083a3131a0be4177807106f6103c595400787c610cc07a4005800a047c0028015000200ac320863d006a067c300818f004a001c48f813d00a2046c23040078226067c01f8007190e2452012c19f004a00fc003890d0b62340413080890a3e243a012c08f0226067c01283f30626110c48f8153180600ec07280ef0112031c3468c0b076200bc0e289d0806b023c221819f006a03840868c4d022603bc04480491352265c08d82910392231a024c19f007e0b2468084cd13121dfc0fa402b800a01bc00a8001000a067c0158049123e00fc02e890d0b6234041308089121e047c28f405d833e00fc2c3813f121e0a1c2fa81f500d62e845e987830482085437681a502da2d6a015c02b002a0004002819f180600540158005009201744d482cd133d017600285ff01ca110c08f8ab302fa0f3c06183230a2a0d22024c0bf000900ee221819f043a0142015c005002a0004015811f011e110c0cf821d004900ae0478443033e00d403d810d116e22d4694821d005e057c4634015800a0484322846718de00bc0898523002a1cec4e84015800a191409080e9022a005402f890c802b00140cf8c6f005e191419f83cf0242110c680808901de10b44c540138a06025c00a4005800a004c000803b013a246a009c0c5000a279c009891b0076012400040138026022400288c31006201416880a1013e075c01740139006201405c8503000a230c40188050e9e0a3c0de8013002a025c073899303e6029c2d88bf116b1004e0848803100a161c243802e800b045c4018805013600ac4e680cf0126004c4f380051235012602482c11235012640188050ac900ee4618049013e00ec2394049875e02aa01dc13d132603c415e809f009202ac37e803b047614c402e404992360124055c2c113cd012648d80011186196c4d282950c0202941d9802f07d201242db80ab0562053c0dc84788157074440180870103096c276818c80fb0ecc01740798662) (ReplayFast.packedGroup 5 0x45c300800508a2090c12a899700020c244d4833d0ca5002e1f682490fb10026004813d0015002600480010016350c0048001047e002a006c5f70c6606c2004c00d001e0014008809f01aa0022008c011001a00240058005014a15ac4a2872917ee00bc12084950d5d0046005800f001a0044004c00b09020adc0044011857a00140528c030f0a06cc2b5809f011225143948bf7005e25742f2845d0431003600782bd001600141f7800d014a1c8c22e89a900220b1c3da829f134d0046006800b057a001422e89a90fce093c15b814d114e005a007c00f05261fac3f380a5051e0af4005800508ba26a40a18010802f170c12080d103c2019c1008776802300444ce807d000a170c07f86f9034900463f587e7048a021401680b30b420afa007c28f00162b1c004c00d001600141f780090bca0a7c034809f123e069421b828700fe197c2bf858700f2244a004c00b0b861ec43d7800d057a00141f78451123a003c48f81c10a6e151c2a4891706f20d6c22d84290e5a069460a814d03c200242fb86f90482060405181970cdd002615e800508a2027c32b82870011003e2e187af000a0fbc55c809f0e260a1c03f87350afe1bb422f81a5029a093c0f08777114e12dc1008066801b243c240800b8032002c0068989001e0274486400f8002001422e8293132e03541d7809e801b002c00c8005055e243422e899700fa002c00c800517ee1cbc3ab800f131e0004002828f0022243422e89970b6e0ebc00686fd029e027c058899480230424631400f800a2fdc39a86ed00161f843f18019000200d4486845d132e0b1c006c5b70bfe03943f081d10dfa021c158814f132a0a043da81b90101002e00c8001000a0fbc22580a700622fdc30787290e5a1cd401b89450d9e30543768cfb003e314c17f8011052a2d5c1b9846f058e036420e80dd003a003c006802300160b7c00b4023825604bc113401783a2202440880470f69002e011808b002e0e5c053808d0cce1a0c35a80230d9e016c0148719045e0c1400540298d9a1ad42d985b503f6002c113400d800a029c307802305fe0fbc5fb872d182a33ec04580170e6a1bb439585910e52033421983970fca1fa44d3800d0cba0324030868100b6334c635853b0a7216cc336400f800a0064000801f05fe00c45fb8729128a00445ab80d9003a314c3008059001d007609b8135003a1f9a007c00500320004053860f17ee1ca44a2837300462d5c06e80d90e6a1bb414a82c707de1cb460a8cfb005226a43f287e90b6e18ec046800f0c161aec0d28423084e17ec0ca817103b614645c04029800a2fdc39a86ed00020a5416381d10e52))) (q (ReplayFast.packedGroup 4 0x2cf445d400780fa000e0048003000a2fdc3958007118e161c008800b116900463c4878b002604f445188b7050622f2003c00900061e243c5800517ee1cac2c887290dae251421b80070446004c0c4813d1146000445b80df0ad60a4c2fa82870e960f0407c827704ea02a430480530a0a1d240fc40078012000c3c4878b000a2fdc3948945116a001c000856508da228c54988b6800f002400188b5000a2fdc3948945000e22dc264800f813a228a003c5b70012000c0028bf70e52251421b85ff055e228c14a8b57083a107c45e80f7118a1484007857f000d003e0028bf70e6a1bb43958701196e0dfc0d2834f04b60eb417788ba80070e8c30081170006003c23f84910022026c0b38bf304ba16b2008c48d08fe0e8c3fa82fd0ff2180400282ef00e214cc59586031681000e08b83a308fa122c173800300b22efc296819b0ff62d0417787f6801f00145fb872d0e3e1cac2c883e3086e003c262808908060044000874b002e005403889d1133e33ac22e8b35027a243200bc1170a2d0056002899d138a2cd422e8912802300145fb800f098a022420181170e5a1c7c3958c0b07c6051c6ab801519d6274406089c4801f026c2c3857f022e00145fb87350dda0e8c20189d1082a003c5f980cf0442006c4e28077188a074c1bd8104801f) (q (ReplayFast.packedGroup 3 0x231c013858e8017000c04f8009116e001c0028bf70e52251454988b5164211741e488c6800f00240078003013e002c003843f0f5d002e5af87b0800f000c04f8449000e2d140194007813600140048007005e2fdc3958c0b0e0210cc08b8003013e005c48a891301820bbc1bd870e800f00943d783868007000c0178447000e089403a82e700161ebc68d400b800600bc003822505ce0014005800100820ecc4078d1a8017000c017802b000f000c0178009000a1e2c3c480251146001c46387d9004e1174394872f0d2a25143ab8d33116e2a4c45a8453047e170c15180bd085a214c169863106b222f446281d10a6e) (ReplayFast.packedGroup 2 0x50012000c04f8449000e00046028ca9055e228c22e88c70c662c1c0ba8aad17fd001e0058001822e001c001809f000a00340178bf70e5225141d7809b18f2008406c80e3000211745ab880f1026265c60e81c2801b000c036400b800e000c04f844900120014005802f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23479 : (runProg 6 (evenMask 217) (s23479,get4 s23479 0) p23479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h28 h64 h70 h72 h78 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4348 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1284 90),Z5668,(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u107 Z2274 107),Z3158⟩,⟨⟨(R u72 Z398 72),(R Z4644 u102 102),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R Z1516 u94 94),Z6006,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2511 113),Z3384⟩,⟨⟨(R Z774 u111 111),Z5049,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1784,(R (R Z7331 u16 16) u64 64),Z1784,Z1784⟩,Z2679,Z3672⟩,⟨⟨Z1029,Z5404,Z1029,Z1029⟩,⟨Z2066,(R Z7626 u64 64),Z2066,Z2066⟩,Z2947,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4471,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5717 u102 102),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u45 Z2312 45),(R u127 Z3244 127)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4724,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1604,(R Z6767 u16 16),Z1604,Z1604⟩,(R u49 Z2528 49),Z3467⟩,⟨⟨(R u78 Z819 78),(R (R Z5220 u22 22) u86 86),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1856,(R (R Z7358 u16 16) u28 28),Z1856,Z1856⟩,Z2748,Z3724⟩,⟨⟨(R u87 Z1175 87),(R (R Z5457 u22 22) u86 86),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u90 Z2987 90),Z4104⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4519,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u90 Z1441 90),Z5743,(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u109 Z2358 109),(R u127 Z3298 127)⟩,⟨⟨Z565,(R (R Z4960 u22 22) u86 86),Z565,Z565⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z6855 u64 64) u94 94),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,(R u49 Z2578 49),Z3546⟩,⟨⟨(R u90 Z924 90),Z5304,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1890,(R Z7379 u16 16),Z1890,Z1890⟩,(R u127 Z2821 127),Z3795⟩,⟨⟨(R u87 Z1191 87),(R (R Z5476 u22 22) u86 86),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2218 43),(R (R Z7768 u28 28) u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u127 (R u107 Z3042 107) 127),Z4236⟩⟩,⟨⟨⟨(R u72 Z333 72),Z4576,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1464,(R Z5790 u102 102),Z1464,Z1464⟩,(R Z2483 u111 111),Z3321⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5008,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7184 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2659,Z3602⟩,⟨⟨Z992,Z5357,Z992,Z992⟩,⟨Z2021,(R Z7482 u64 64),Z2021,Z2021⟩,(R Z2865 u64 64),Z3845⟩,⟨⟨(R u87 (R u72 Z1233 72) 87),(R (R Z5496 u22 22) u86 86),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨Z2242,Z7834,Z2242,Z2242⟩,Z3096,(R (R Z4322 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4355 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z1335 90),Z5678,(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u107 Z2278 107),(R Z3182 u64 64)⟩,⟨⟨Z459,Z4680,Z459,Z459⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R Z6289 u16 16) u64 64),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,(R u113 Z2515 113),Z3418⟩,⟨⟨(R u78 (R u72 Z805 72) 78),Z5204,(R u78 (R u72 Z805 72) 78),(R u78 (R u72 Z805 72) 78)⟩,⟨Z1807,(R Z7338 u16 16),Z1807,Z1807⟩,(R u49 Z2688 49),Z3682⟩,⟨⟨Z1035,(R (R Z5443 u22 22) u86 86),Z1035,Z1035⟩,⟨(R u72 Z2084 72),(R (R Z7659 u64 64) u94 94),(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2960,(R (R Z4062 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4492,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1382 u28 28),Z5721,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2325 109),(R u127 (R Z3258 u111 111) 127)⟩,⟨⟨(R u43 Z525 43),(R (R Z4937 u22 22) u86 86),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u127 Z1608 127),(R (R Z6778 u16 16) u64 64),(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u49 Z2532 49),Z3493⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5263,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1862,(R (R Z7362 u16 16) u94 94),Z1862,Z1862⟩,Z2771,Z3758⟩,⟨⟨(R u87 Z1179 87),(R (R Z5461 u22 22) u86 86),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2177,(R Z7750 u28 28),Z2177,Z2177⟩,(R u90 Z2991 90),Z4116⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4532,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1445,Z5756,Z1445,Z1445⟩,(R u109 (R u78 Z2365 78) 109),Z3302⟩,⟨⟨(R Z589 u28 28),(R (R Z4964 u22 22) u86 86),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z6870,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,(R u113 Z2602 113),Z3555⟩,⟨⟨(R Z958 u23 23),(R (R Z5315 u22 22) u86 86),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1939 u69 69) u102 102),(R Z7388 u16 16),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,(R u127 (R u87 Z2833 87) 127),Z3810⟩,⟨⟨(R u87 Z1195 87),(R (R (R Z5481 u22 22) u86 86) u102 102),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u43 Z2225 43),(R (R Z7781 u64 64) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3054,Z4248⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z4600,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1470,Z5803,Z1470,Z1470⟩,(R u49 Z2490 49),Z3326⟩,⟨⟨(R u109 Z660 109),Z5023,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7279,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2665,Z3616⟩,⟨⟨Z999,Z5366,Z999,Z999⟩,⟨(R Z2047 u111 111),(R Z7523 u28 28),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2870,Z3859⟩,⟨⟨(R u87 (R u72 Z1237 72) 87),(R (R Z5501 u22 22) u86 86),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨(R u43 Z2246 43),(R Z7848 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3100,(R (R Z4327 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4359 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1343 90),(R Z5685 u102 102),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u45 Z2300 45),(R Z3206 u94 94)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4696,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1573,(R (R Z6565 u28 28) u64 64),Z1573,Z1573⟩,(R u113 Z2519 113),Z3436⟩,⟨⟨(R u72 Z811 72),(R (R Z5212 u22 22) u86 86),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u107 Z1828 107),(R Z7345 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2713 113),Z3710⟩,⟨⟨Z1040,(R (R Z5448 u22 22) u86 86),Z1040,Z1040⟩,⟨(R u72 Z2094 72),(R Z7700 u94 94),(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2973,Z4078⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4504,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1388,(R Z5727 u102 102),Z1388,Z1388⟩,Z2329,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u107 Z547 107),(R Z4944 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u127 (R u87 Z1613 87) 127),Z6823,(R u127 (R u87 Z1613 87) 127),(R u127 (R u87 Z1613 87) 127)⟩,(R u113 Z2552 113),Z3500⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5272,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1876,(R Z7370 u16 16),Z1876,Z1876⟩,(R (R Z2784 u86 86) u102 102),Z3762⟩,⟨⟨(R u87 Z1183 87),(R (R Z5466 u22 22) u86 86),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2203,(R Z7757 u28 28),Z2203,Z2203⟩,(R u43 Z3009 43),(R (R Z4196 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4538,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1449,(R Z5765 u102 102),Z1449,Z1449⟩,Z2435,Z3308⟩,⟨⟨Z613,Z4996,Z613,Z613⟩,⟨Z1669,(R Z6880 u64 64),Z1669,Z1669⟩,Z2628,Z3575⟩,⟨⟨(R u87 Z969 87),(R (R (R Z5319 u22 22) u86 86) u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1965 u6 6),(R (R Z7397 u16 16) u64 64),(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2847,Z3823⟩,⟨⟨Z1201,(R (R (R Z5485 u22 22) u86 86) u102 102),Z1201,Z1201⟩,⟨(R u107 Z2230 107),(R (R Z7795 u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3076 u28 28),Z4271⟩⟩,⟨⟨⟨(R u72 Z386 72),Z4616,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1477,(R Z5824 u102 102),Z1477,Z1477⟩,(R u49 Z2497 49),Z3337⟩,⟨⟨Z724,(R Z5031 u102 102),Z724,Z724⟩,⟨Z1748,(R Z7301 u16 16),Z1748,Z1748⟩,Z2671,Z3639⟩,⟨⟨Z1008,Z5377,Z1008,Z1008⟩,⟨Z2051,Z7546,Z2051,Z2051⟩,Z2889,Z3863⟩,⟨⟨(R u72 Z1247 72),Z5654,(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u43 Z2250 43),Z3104,(R (R Z4331 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4363 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5696,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u45 Z2308 45),(R Z3210 u94 94)⟩,⟨⟨(R u78 Z492 78),Z4703,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1599,(R (R Z6599 u64 64) u94 94),Z1599,Z1599⟩,(R u49 Z2524 49),Z3462⟩,⟨⟨(R u78 Z815 78),(R (R Z5216 u22 22) u86 86),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1847,(R (R Z7354 u16 16) u28 28),Z1847,Z1847⟩,(R u113 Z2726 113),Z3716⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5452 u22 22) u86 86),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7708,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u90 Z2982 90),(R Z4090 u102 102)⟩⟩,⟨⟨⟨Z150,Z4508,Z150,Z150⟩,⟨Z1409,Z5734,Z1409,Z1409⟩,(R u45 Z2334 45),(R u127 Z3294 127)⟩,⟨⟨(R u107 Z556 107),(R (R Z4956 u22 22) u86 86),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u127 Z1617 127),(R Z6842 u28 28),(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R u113 Z2556 113),Z3519⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z5287 u102 102),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1886,(R Z7375 u16 16),Z1886,Z1886⟩,Z2790,Z3769⟩,⟨⟨(R u87 Z1187 87),(R (R Z5470 u22 22) u86 86),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2212 43),(R Z7763 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3033 107),Z4220⟩⟩,⟨⟨⟨Z318,Z4548,Z318,Z318⟩,⟨(R u90 Z1453 90),Z5779,(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R (R Z2459 u16 16) u64 64),Z3317⟩,⟨⟨Z618,Z5003,Z618,Z618⟩,⟨(R Z1675 u94 94),(R Z7176 u16 16),(R Z1675 u94 94),(R Z1675 u94 94)⟩,Z2646,Z3591⟩,⟨⟨(R u87 Z980 87),(R (R Z5323 u22 22) u86 86),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1969 u6 6),(R (R Z7452 u28 28) u64 64),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2856,Z3830⟩,⟨⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R Z5490 u22 22) u86 86),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R u107 Z2238 107),Z7818,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3087,Z4294⟩⟩,⟨⟨⟨(R u72 (R u70 Z393 70) 72),(R Z4632 u102 102),(R u72 (R u70 Z393 70) 72),(R u72 (R u70 Z393 70) 72)⟩,⟨Z1503,Z5853,Z1503,Z1503⟩,(R u113 Z2507 113),Z3353⟩,⟨⟨(R Z748 u16 16),Z5042,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1779 u66 66) u102 102),(R Z7321 u16 16),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,Z2675,Z3653⟩,⟨⟨Z1025,Z5385,Z1025,Z1025⟩,⟨Z2057,(R Z7601 u94 94),Z2057,Z2057⟩,(R u113 Z2928 113),Z3873⟩,⟨⟨(R Z1278 u26 26),Z5658,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u107 Z2270 107),(R u109 Z3141 109),(R (R (R Z4338 u22 22) u86 86) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4350 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1286 90),(R Z5672 u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u107 Z2275 107),Z3176⟩,⟨⟨(R u72 Z404 72),Z4656,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R Z1517 u94 94),(R (R Z6254 u16 16) u28 28),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2512 113),Z3385⟩,⟨⟨(R Z775 u111 111),Z5052,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u43 Z1789 43),(R Z7332 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2680,Z3674⟩,⟨⟨Z1030,Z5410,Z1030,Z1030⟩,⟨Z2080,(R Z7648 u28 28),Z2080,Z2080⟩,Z2949,Z3879⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4472,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1360,Z5718,Z1360,Z1360⟩,(R u109 Z2316 109),(R u127 Z3246 127)⟩,⟨⟨Z512,(R (R Z4922 u22 22) u86 86),Z512,Z512⟩,⟨(R u127 Z1605 127),(R (R Z6769 u16 16) u28 28),(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u49 Z2529 49),Z3488⟩,⟨⟨(R u72 Z820 72),Z5253,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1858,(R (R Z7359 u16 16) u28 28),Z1858,Z1858⟩,(R Z2756 u22 22),Z3733⟩,⟨⟨(R u87 Z1176 87),(R (R Z5458 u22 22) u86 86),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2155,(R Z7742 u28 28),Z2155,Z2155⟩,(R u90 Z2988 90),Z4108⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4520,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u90 Z1442 90),Z5744,(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u109 (R u78 Z2359 78) 109),(R u127 Z3299 127)⟩,⟨⟨Z567,(R (R Z4961 u22 22) u86 86),Z567,Z567⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z6857,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,(R u49 Z2579 49),Z3547⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z5305,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R u45 Z1892 45),(R (R Z7382 u16 16) u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u127 (R u87 Z2822 87) 127),Z3797⟩,⟨⟨(R u87 Z1192 87),(R (R Z5477 u22 22) u86 86),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2222 43),(R Z7771 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u127 (R u107 Z3044 107) 127),Z4238⟩⟩,⟨⟨⟨(R u87 (R u72 Z334 72) 87),(R Z4590 u102 102),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1466,(R Z5791 u102 102),Z1466,Z1466⟩,(R Z2484 u111 111),Z3322⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5010,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7187 u16 16) u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2662,Z3613⟩,⟨⟨Z993,Z5358,Z993,Z993⟩,⟨(R Z2043 u111 111),(R Z7492 u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2866 u64 64),Z3847⟩,⟨⟨(R u87 Z1234 87),(R (R Z5497 u22 22) u86 86),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2243 43),(R Z7836 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3097,(R (R Z4324 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4356 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1336 90),(R Z5681 u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,Z2294,(R Z3184 u64 64)⟩,⟨⟨Z463,Z4684,Z463,Z463⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R Z6290 u16 16) u64 64),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,(R u113 Z2516 113),Z3432⟩,⟨⟨(R u78 Z806 78),Z5205,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u107 Z1815 107),(R Z7341 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2694 49),Z3684⟩,⟨⟨Z1036,(R (R Z5444 u22 22) u86 86),Z1036,Z1036⟩,⟨(R u72 Z2085 72),Z7667,(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2963,(R (R Z4064 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4496,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1383 u28 28),Z5723,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2326 109),(R u127 (R Z3260 u111 111) 127)⟩,⟨⟨(R u43 Z531 43),Z4940,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1609 87),Z6787,(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u113 Z2549 113),Z3495⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5268,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1863,(R (R Z7363 u16 16) u94 94),Z1863,Z1863⟩,(R Z2781 u102 102),Z3759⟩,⟨⟨(R u87 Z1180 87),(R (R Z5462 u22 22) u86 86),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2178,(R (R Z7753 u28 28) u64 64),Z2178,Z2178⟩,(R u90 Z2992 90),Z4192⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4534,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1446,Z5757,Z1446,Z1446⟩,(R u45 (R u43 Z2383 43) 45),Z3304⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4991,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1656,Z6871,Z1656,Z1656⟩,(R u113 Z2605 113),Z3557⟩,⟨⟨(R Z959 u23 23),(R (R Z5316 u22 22) u86 86),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1949,(R (R Z7391 u16 16) u64 64),Z1949,Z1949⟩,Z2840,Z3813⟩,⟨⟨(R u87 Z1196 87),(R (R (R Z5482 u22 22) u86 86) u102 102),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2226 107),(R (R Z7786 u64 64) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3073 u64 64),(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u72 (R u70 Z381 70) 72),Z4604,(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨Z1471,Z5809,Z1471,Z1471⟩,(R u49 Z2491 49),Z3327⟩,⟨⟨(R u109 Z663 109),Z5024,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7286 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2668,Z3618⟩,⟨⟨Z1001,Z5367,Z1001,Z1001⟩,⟨(R Z2048 u111 111),(R (R Z7530 u28 28) u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2877,Z3860⟩,⟨⟨(R u72 Z1244 72),(R (R Z5503 u22 22) u86 86),(R u72 Z1244 72),(R u72 Z1244 72)⟩,(R u43 Z2247 43),Z3101,(R (R Z4328 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4360 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1347 90),Z5687,(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u45 Z2301 45),(R Z3207 u94 94)⟩,⟨⟨(R u78 Z486 78),Z4700,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1575,(R (R Z6566 u28 28) u64 64),Z1575,Z1575⟩,(R u113 Z2521 113),Z3437⟩,⟨⟨(R u72 Z812 72),(R (R Z5213 u22 22) u86 86),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1837,(R Z7348 u16 16),Z1837,Z1837⟩,(R u113 Z2714 113),Z3712⟩,⟨⟨Z1041,(R (R Z5449 u22 22) u86 86),Z1041,Z1041⟩,⟨(R u72 Z2095 72),(R Z7701 u94 94),(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R u90 Z2976 90),Z4080⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4505,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1394,(R Z5728 u102 102),Z1394,Z1394⟩,(R u45 Z2330 45),(R u127 Z3291 127)⟩,⟨⟨(R u107 Z548 107),Z4948,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u127 Z1614 127),Z6833,(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u113 Z2553 113),Z3501⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5280,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1877,(R Z7372 u16 16),Z1877,Z1877⟩,(R (R Z2785 u86 86) u102 102),Z3763⟩,⟨⟨(R u87 Z1184 87),(R (R Z5467 u22 22) u86 86),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2204,(R (R Z7758 u28 28) u64 64),Z2204,Z2204⟩,(R u43 Z3015 43),Z4206⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4539,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1450 90),Z5774,(R u90 Z1450 90),(R u90 Z1450 90)⟩,(R Z2456 u64 64),Z3309⟩,⟨⟨Z614,Z4997,Z614,Z614⟩,⟨(R Z1672 u94 94),(R (R Z7067 u16 16) u64 64),(R Z1672 u94 94),(R Z1672 u94 94)⟩,Z2636,Z3578⟩,⟨⟨Z970,(R (R Z5320 u22 22) u86 86),Z970,Z970⟩,⟨(R Z1966 u6 6),Z7430,(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2850,Z3826⟩,⟨⟨Z1219,(R (R (R Z5486 u22 22) u86 86) u102 102),Z1219,Z1219⟩,⟨(R u107 Z2232 107),(R (R Z7796 u64 64) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3077 u28 28) u64 64),Z4272⟩⟩,⟨⟨⟨(R u72 (R u70 Z390 70) 72),(R Z4624 u102 102),(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨Z1481,(R Z5828 u102 102),Z1481,Z1481⟩,(R u49 Z2499 49),Z3339⟩,⟨⟨Z738,(R Z5032 u102 102),Z738,Z738⟩,⟨Z1754,(R Z7302 u16 16),Z1754,Z1754⟩,Z2672,Z3641⟩,⟨⟨Z1017,(R Z5382 u102 102),Z1017,Z1017⟩,⟨Z2052,Z7583,Z2052,Z2052⟩,Z2891,Z3864⟩,⟨⟨Z1254,(R Z5655 u102 102),Z1254,Z1254⟩,(R u43 Z2251 43),Z3105,(R (R Z4332 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4364 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5698,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,(R u45 Z2309 45),(R u127 Z3239 127)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4704,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u87 Z1600 87),Z6630,(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u49 Z2525 49),Z3463⟩,⟨⟨(R u78 Z816 78),(R (R Z5217 u22 22) u86 86),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1849,(R (R Z7355 u16 16) u28 28),Z1849,Z1849⟩,Z2734,Z3718⟩,⟨⟨(R Z1068 u23 23),(R (R Z5454 u22 22) u86 86),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7711 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2983,(R Z4092 u102 102)⟩⟩,⟨⟨⟨Z161,Z4516,Z161,Z161⟩,⟨Z1410,Z5738,Z1410,Z1410⟩,(R u45 Z2335 45),(R u127 Z3295 127)⟩,⟨⟨(R u107 Z557 107),(R (R Z4957 u22 22) u86 86),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u127 (R u87 Z1618 87) 127),(R Z6843 u28 28),(R u127 (R u87 Z1618 87) 127),(R u127 (R u87 Z1618 87) 127)⟩,(R u113 Z2557 113),Z3521⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z5298,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1887,(R (R Z7376 u16 16) u64 64),Z1887,Z1887⟩,Z2793,Z3773⟩,⟨⟨(R u87 Z1188 87),(R (R Z5471 u22 22) u86 86),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2213 43),(R Z7764 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3035 107),(R Z4224 u102 102)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),Z4570,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u90 Z1454 90),Z5780,(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R (R Z2460 u16 16) u64 64),Z3318⟩,⟨⟨(R u45 Z631 45),(R Z5004 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1676,(R (R Z7179 u16 16) u94 94),Z1676,Z1676⟩,Z2647,Z3598⟩,⟨⟨Z986,(R (R Z5324 u22 22) u86 86),Z986,Z986⟩,⟨Z2017,(R (R Z7460 u64 64) u94 94),Z2017,Z2017⟩,Z2859,Z3831⟩,⟨⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R Z5492 u22 22) u86 86),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨(R u107 Z2239 107),Z7819,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3089,Z4296⟩⟩,⟨⟨⟨(R u72 (R u70 Z394 70) 72),(R Z4636 u102 102),(R u72 (R u70 Z394 70) 72),(R u72 (R u70 Z394 70) 72)⟩,⟨(R Z1513 u94 94),Z5855,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2508 113),Z3357⟩,⟨⟨(R Z749 u16 16),Z5043,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1780 u66 66) u102 102),(R (R Z7323 u16 16) u94 94),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,Z2676,Z3654⟩,⟨⟨Z1026,Z5386,Z1026,Z1026⟩,⟨Z2060,(R (R Z7604 u64 64) u94 94),Z2060,Z2060⟩,(R u113 Z2934 113),Z3874⟩,⟨⟨(R Z1279 u26 26),Z5659,(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u107 Z2271 107),(R u127 (R u109 Z3143 109) 127),(R (R (R Z4340 u22 22) u86 86) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4352 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z1287 90),Z5674,(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u107 Z2276 107),(R Z3179 u64 64)⟩,⟨⟨(R u1 Z414 1),Z4674,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1518,(R Z6265 u16 16),Z1518,Z1518⟩,(R u113 Z2513 113),Z3412⟩,⟨⟨(R Z776 u111 111),(R (R Z5193 u22 22) u86 86),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u43 Z1801 43),(R (R Z7333 u16 16) u28 28),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2682 49),Z3677⟩,⟨⟨Z1031,Z5412,Z1031,Z1031⟩,⟨(R u72 Z2082 72),(R Z7654 u94 94),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2957,Z3881⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4482 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1371,Z5719,Z1371,Z1371⟩,(R u109 Z2317 109),(R u127 Z3252 127)⟩,⟨⟨(R u43 Z519 43),Z4932,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1606 87),(R Z6771 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2530 49),Z3489⟩,⟨⟨(R u72 Z821 72),Z5254,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1859,(R (R Z7360 u16 16) u28 28),Z1859,Z1859⟩,(R Z2757 u22 22),Z3735⟩,⟨⟨(R u87 Z1177 87),(R (R Z5459 u22 22) u86 86),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2175,(R Z7748 u28 28),Z2175,Z2175⟩,Z2989,Z4112⟩⟩,⟨⟨⟨Z176,(R Z4522 u102 102),Z176,Z176⟩,⟨(R u90 Z1443 90),Z5745,(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u109 Z2361 109),(R u127 Z3300 127)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4962 u22 22) u86 86),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6863,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2588 49),Z3550⟩,⟨⟨Z936,Z5307,Z936,Z936⟩,⟨(R u45 Z1898 45),(R Z7383 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u127 (R u87 Z2828 87) 127),Z3799⟩,⟨⟨(R u87 Z1193 87),(R (R Z5478 u22 22) u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2223 43),(R Z7772 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3045 107),Z4240⟩⟩,⟨⟨⟨(R u72 Z335 72),(R Z4592 u102 102),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1467,(R Z5792 u102 102),Z1467,Z1467⟩,(R Z2485 u111 111),Z3323⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5017,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7251 u28 28),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2663,Z3614⟩,⟨⟨Z995,Z5364,Z995,Z995⟩,⟨(R Z2044 u111 111),Z7493,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2867,Z3854⟩,⟨⟨(R u87 (R u72 Z1235 72) 87),(R (R Z5499 u22 22) u86 86),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,⟨(R u43 Z2244 43),Z7838,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3098,(R (R Z4325 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4357 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1337 90),(R Z5682 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u45 Z2298 45),Z3195⟩,⟨⟨Z474,Z4688,Z474,Z474⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z6291 u16 16) u64 64),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R u113 Z2517 113),Z3433⟩,⟨⟨(R u78 Z807 78),(R (R Z5210 u22 22) u86 86),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1818 107),(R (R Z7342 u16 16) u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2708 113),Z3686⟩,⟨⟨Z1037,(R (R Z5445 u22 22) u86 86),Z1037,Z1037⟩,⟨Z2092,Z7678,Z2092,Z2092⟩,(R Z2970 u26 26),Z4074⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4498,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1384 u28 28),(R Z5725 u102 102),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u109 Z2327 109),(R u127 (R Z3261 u111 111) 127)⟩,⟨⟨(R u107 Z542 107),Z4941,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u127 Z1611 127),Z6800,(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u113 Z2550 113),Z3496⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5269 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,(R (R Z7368 u16 16) u94 94),Z1866,Z1866⟩,(R Z2782 u86 86),Z3760⟩,⟨⟨(R u87 Z1181 87),(R (R Z5464 u22 22) u86 86),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2201,(R Z7754 u28 28),Z2201,Z2201⟩,Z2993,(R (R Z4193 u22 22) u86 86)⟩⟩,⟨⟨⟨Z187,Z4536,Z187,Z187⟩,⟨Z1447,Z5758,Z1447,Z1447⟩,(R u45 (R u43 Z2393 43) 45),Z3306⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4993,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1658,Z6872,Z1658,Z1658⟩,(R u113 Z2617 113),Z3560⟩,⟨⟨(R u87 Z967 87),(R (R Z5317 u22 22) u86 86),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1955,(R Z7393 u16 16),Z1955,Z1955⟩,Z2843,Z3816⟩,⟨⟨(R u87 Z1198 87),(R (R (R Z5483 u22 22) u86 86) u102 102),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2228 107),(R (R Z7790 u64 64) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3074 u28 28) u64 64),(R (R Z4256 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z4608,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1472,Z5812,Z1472,Z1472⟩,(R u49 Z2492 49),Z3328⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5025,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1731,(R Z7295 u16 16),Z1731,Z1731⟩,Z2669,Z3619⟩,⟨⟨Z1002,Z5368,Z1002,Z1002⟩,⟨Z2049,(R Z7531 u94 94),Z2049,Z2049⟩,Z2878,Z3861⟩,⟨⟨Z1245,(R (R Z5504 u22 22) u86 86),Z1245,Z1245⟩,(R u43 Z2248 43),Z3102,(R (R Z4329 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z4361 u22 22) u86 86),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u90 Z1348 90),Z5693,(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u45 Z2303 45),(R Z3208 u94 94)⟩,⟨⟨(R u90 Z488 90),Z4701,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1578,(R (R Z6597 u64 64) u94 94),Z1578,Z1578⟩,Z2522,Z3439⟩,⟨⟨Z813,(R (R (R Z5214 u22 22) u86 86) u102 102),Z813,Z813⟩,⟨Z1841,(R (R Z7352 u16 16) u64 64),Z1841,Z1841⟩,(R u113 Z2719 113),Z3713⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R (R Z5450 u22 22) u86 86),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R Z2096 u102 102),(R (R Z7704 u64 64) u94 94),(R Z2096 u102 102),(R Z2096 u102 102)⟩,Z2978,Z4086⟩⟩,⟨⟨⟨Z139,Z4506,Z139,Z139⟩,⟨Z1407,(R Z5730 u102 102),Z1407,Z1407⟩,(R u45 Z2331 45),(R u127 Z3292 127)⟩,⟨⟨(R u107 Z551 107),(R (R Z4954 u22 22) u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1615 87),(R Z6840 u28 28),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2554 113),Z3505⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5281,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1884,(R Z7373 u16 16),Z1884,Z1884⟩,(R (R Z2786 u86 86) u102 102),Z3764⟩,⟨⟨(R u87 Z1185 87),(R (R Z5468 u22 22) u86 86),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2205,(R Z7759 u28 28),Z2205,Z2205⟩,(R u43 Z3019 43),Z4208⟩⟩,⟨⟨⟨Z300,Z4540,Z300,Z300⟩,⟨(R u90 Z1451 90),Z5775,(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R Z2457 u16 16),Z3310⟩,⟨⟨Z616,Z4998,Z616,Z616⟩,⟨(R Z1673 u94 94),(R Z7131 u28 28),(R Z1673 u94 94),(R Z1673 u94 94)⟩,Z2642,Z3579⟩,⟨⟨Z971,(R (R Z5321 u22 22) u86 86),Z971,Z971⟩,⟨(R Z1967 u6 6),(R Z7445 u28 28),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2852,Z3828⟩,⟨⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R Z5488 u22 22) u86 86),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R u107 Z2233 107),Z7798,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3078 u28 28) u64 64),(R Z4284 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R Z4626 u102 102),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1489,(R Z5830 u102 102),Z1489,Z1489⟩,(R u49 Z2505 49),Z3351⟩,⟨⟨(R Z746 u16 16),Z5036,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1755,(R (R Z7306 u16 16) u64 64),Z1755,Z1755⟩,Z2673,Z3649⟩,⟨⟨Z1023,Z5383,Z1023,Z1023⟩,⟨Z2054,Z7584,Z2054,Z2054⟩,Z2892,Z3866⟩,⟨⟨(R Z1275 u26 26),Z5656,(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u43 Z2252 43),(R u45 Z3115 45),(R (R Z4334 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4469,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5700,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u45 Z2310 45),(R u127 Z3241 127)⟩,⟨⟨(R u78 Z498 78),Z4712,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u127 Z1602 127),Z6742,(R u127 Z1602 127),(R u127 Z1602 127)⟩,(R u49 Z2526 49),Z3464⟩,⟨⟨(R u78 (R u72 Z817 72) 78),(R (R Z5218 u22 22) u86 86),(R u78 (R u72 Z817 72) 78),(R u78 (R u72 Z817 72) 78)⟩,⟨Z1850,(R (R Z7356 u16 16) u28 28),Z1850,Z1850⟩,Z2742,Z3719⟩,⟨⟨(R u87 Z1083 87),(R (R Z5455 u22 22) u86 86),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7726 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2984,Z4094⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4517,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1411,Z5739,Z1411,Z1411⟩,(R u45 Z2337 45),(R u127 Z3296 127)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4958 u22 22) u86 86) u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1625,(R Z6844 u28 28),Z1625,Z1625⟩,(R u113 Z2558 113),Z3525⟩,⟨⟨(R Z906 u22 22),Z5299,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1888,(R Z7377 u16 16),Z1888,Z1888⟩,(R u127 Z2815 127),Z3774⟩,⟨⟨(R u87 Z1189 87),(R (R (R Z5473 u22 22) u86 86) u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2214 43),(R (R Z7765 u28 28) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u127 (R u107 Z3037 107) 127),Z4232⟩⟩,⟨⟨⟨(R u72 Z331 72),Z4572,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u90 Z1455 90),Z5781,(R u90 Z1455 90),(R u90 Z1455 90)⟩,Z2475,Z3319⟩,⟨⟨(R u45 Z633 45),Z5006,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1677 u94 94),(R Z7182 u16 16),(R Z1677 u94 94),(R Z1677 u94 94)⟩,Z2648,Z3599⟩,⟨⟨Z989,(R (R Z5325 u22 22) u86 86),Z989,Z989⟩,⟨Z2018,Z7463,Z2018,Z2018⟩,(R Z2861 u64 64),Z3842⟩,⟨⟨(R (R Z1227 u8 8) u22 22),(R (R Z5494 u22 22) u86 86),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u107 Z2240 107),(R Z7826 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3091,Z4300⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),(R Z4640 u102 102),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R Z1514 u94 94),Z5858,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2509 113),Z3359⟩,⟨⟨(R Z772 u111 111),Z5047,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1781 u66 66),(R Z7324 u16 16),(R Z1781 u66 66),(R Z1781 u66 66)⟩,Z2677,Z3656⟩,⟨⟨Z1027,(R Z5391 u102 102),Z1027,Z1027⟩,⟨Z2061,Z7607,Z2061,Z2061⟩,Z2942,Z3875⟩,⟨⟨(R u90 Z1281 90),Z5660,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u107 Z2272 107),(R u127 (R u109 Z3145 109) 127),(R (R Z4344 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4354 u22 22) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1306,Z5676,Z1306,Z1306⟩,(R u107 Z2277 107),(R Z3181 u64 64)⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨Z1523,(R Z6277 u16 16),Z1523,Z1523⟩,(R u113 Z2514 113),Z3417⟩,⟨⟨(R u78 Z804 78),Z5199,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u43 Z1802 43),(R Z7337 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u49 Z2687 49),Z3680⟩,⟨⟨Z1032,Z5413,Z1032,Z1032⟩,⟨Z2083,(R Z7656 u94 94),Z2083,Z2083⟩,Z2958,Z4056⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4484 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1381 u28 28),Z5720,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u109 Z2323 109),(R u127 Z3255 127)⟩,⟨⟨(R u43 Z522 43),Z4933,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z6773 u16 16),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,(R u49 Z2531 49),Z3491⟩,⟨⟨(R u72 Z823 72),Z5255,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1861,(R (R (R Z7361 u16 16) u28 28) u64 64),Z1861,Z1861⟩,Z2762,Z3756⟩,⟨⟨(R u87 Z1178 87),(R (R Z5460 u22 22) u86 86),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2176,(R Z7749 u28 28),Z2176,Z2176⟩,(R u90 Z2990 90),Z4114⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z4524 u102 102),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1444,Z5748,Z1444,Z1444⟩,(R u109 (R u78 Z2362 78) 109),Z3301⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4963 u22 22) u86 86),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z6869,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,(R u49 Z2591 49),Z3553⟩,⟨⟨(R Z957 u23 23),Z5308,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u45 Z1905 45),(R (R Z7387 u16 16) u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u127 (R u87 Z2831 87) 127),Z3800⟩,⟨⟨(R u87 Z1194 87),(R (R Z5479 u22 22) u86 86),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2224 43),(R (R Z7775 u64 64) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3052,Z4244⟩⟩,⟨⟨⟨(R u87 (R u72 Z336 72) 87),Z4596,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1468,Z5802,Z1468,Z1468⟩,(R Z2486 u111 111),Z3325⟩,⟨⟨(R u109 Z657 109),Z5022,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7264 u64 64) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2664,Z3615⟩,⟨⟨Z996,(R Z5365 u102 102),Z996,Z996⟩,⟨(R Z2046 u111 111),Z7508,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2869,Z3858⟩,⟨⟨(R u87 Z1236 87),(R (R Z5500 u22 22) u86 86),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2245 43),(R Z7845 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3099,(R (R Z4326 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4358 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1341 90),(R Z5683 u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u45 Z2299 45),Z3205⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4694,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1572,Z6469,Z1572,Z1572⟩,(R u113 Z2518 113),Z3434⟩,⟨⟨(R u72 Z808 72),(R (R Z5211 u22 22) u86 86),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u107 Z1819 107),(R (R Z7344 u16 16) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2712 113),Z3708⟩,⟨⟨Z1038,(R (R (R Z5446 u22 22) u86 86) u102 102),Z1038,Z1038⟩,⟨(R u72 Z2093 72),(R Z7684 u64 64),(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R Z2971 u26 26),Z4076⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4500,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1385 u28 28),(R Z5726 u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R (R u109 Z2328 109) u111 111),(R u127 (R Z3262 u111 111) 127)⟩,⟨⟨(R u107 Z545 107),Z4943,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1612 87),Z6812,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2551 113),Z3498⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5271,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1875,(R (R (R Z7369 u16 16) u64 64) u94 94),Z1875,Z1875⟩,(R (R Z2783 u86 86) u102 102),Z3761⟩,⟨⟨(R u87 Z1182 87),(R (R (R Z5465 u22 22) u86 86) u102 102),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2202,(R Z7755 u28 28),Z2202,Z2202⟩,Z2999,(R (R Z4194 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4537,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1448,(R Z5763 u102 102),Z1448,Z1448⟩,(R u45 (R u43 Z2395 43) 45),Z3307⟩,⟨⟨Z612,(R Z4994 u102 102),Z612,Z612⟩,⟨Z1668,(R Z6873 u64 64),Z1668,Z1668⟩,Z2626,Z3572⟩,⟨⟨(R u87 Z968 87),(R (R Z5318 u22 22) u86 86),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1964,(R (R Z7394 u16 16) u64 64),Z1964,Z1964⟩,Z2844,Z3817⟩,⟨⟨(R u87 Z1199 87),(R (R (R Z5484 u22 22) u86 86) u102 102),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2229 107),(R (R Z7793 u64 64) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3075 u28 28) u64 64),Z4269⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z4612,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1473,(R Z5823 u102 102),Z1473,Z1473⟩,(R u49 Z2495 49),Z3335⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z5030 u102 102),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1742,(R Z7299 u16 16),Z1742,Z1742⟩,Z2670,Z3620⟩,⟨⟨Z1005,Z5369,Z1005,Z1005⟩,⟨Z2050,(R (R Z7538 u64 64) u94 94),Z2050,Z2050⟩,Z2888,Z3862⟩,⟨⟨(R u72 Z1246 72),(R (R Z5506 u22 22) u86 86),(R u72 Z1246 72),(R u72 Z1246 72)⟩,(R u43 Z2249 43),Z3103,(R (R Z4330 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4362 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1349 90),Z5694,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u45 Z2306 45),(R Z3209 u94 94)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4702,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1584,(R (R Z6598 u64 64) u94 94),Z1584,Z1584⟩,(R u49 Z2523 49),Z3460⟩,⟨⟨(R u78 (R u72 Z814 72) 78),(R (R Z5215 u22 22) u86 86),(R u78 (R u72 Z814 72) 78),(R u78 (R u72 Z814 72) 78)⟩,⟨Z1843,(R (R (R Z7353 u16 16) u28 28) u94 94),Z1843,Z1843⟩,(R u113 Z2720 113),Z3715⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R (R Z5451 u22 22) u86 86),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7707,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u90 Z2979 90),Z4088⟩⟩,⟨⟨⟨Z141,Z4507,Z141,Z141⟩,⟨Z1408,Z5732,Z1408,Z1408⟩,(R u45 Z2332 45),(R u127 Z3293 127)⟩,⟨⟨(R u107 Z554 107),(R (R Z4955 u22 22) u86 86),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u127 (R u87 Z1616 87) 127),(R Z6841 u28 28),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,(R u113 Z2555 113),Z3517⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5282,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1885,(R Z7374 u16 16),Z1885,Z1885⟩,Z2787,Z3765⟩,⟨⟨(R u87 Z1186 87),(R (R Z5469 u22 22) u86 86),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2206,(R (R Z7762 u28 28) u64 64),Z2206,Z2206⟩,(R u127 (R u107 Z3031 107) 127),Z4212⟩⟩,⟨⟨⟨Z315,Z4546,Z315,Z315⟩,⟨(R u90 Z1452 90),Z5776,(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R (R Z2458 u16 16) u64 64),Z3316⟩,⟨⟨Z617,Z5000,Z617,Z617⟩,⟨(R Z1674 u94 94),(R (R Z7144 u64 64) u94 94),(R Z1674 u94 94),(R Z1674 u94 94)⟩,Z2645,Z3589⟩,⟨⟨(R u87 Z979 87),(R (R Z5322 u22 22) u86 86),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R Z1968 u6 6),(R Z7447 u28 28),(R Z1968 u6 6),(R Z1968 u6 6)⟩,Z2853,Z3829⟩,⟨⟨(R (R Z1223 u22 22) u23 23),(R (R Z5489 u22 22) u86 86),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u107 Z2234 107),Z7803,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3083,Z4292⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(R Z4628 u102 102),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1490,Z5848,Z1490,Z1490⟩,(R u113 Z2506 113),Z3352⟩,⟨⟨(R Z747 u16 16),Z5038,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1778 u102 102),(R (R Z7319 u16 16) u64 64),(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2674,Z3652⟩,⟨⟨Z1024,Z5384,Z1024,Z1024⟩,⟨Z2055,(R Z7600 u94 94),Z2055,Z2055⟩,(R u49 Z2902 49),Z3868⟩,⟨⟨(R Z1276 u26 26),Z5657,(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u107 Z2269 107),(R u127 (R u109 Z3134 109) 127),(R (R Z4336 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4470,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5703,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u45 Z2311 45),(R u127 Z3242 127)⟩,⟨⟨(R u90 Z501 90),Z4716,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u87 Z1603 87),Z6758,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2527 49),Z3465⟩,⟨⟨(R u78 (R u72 Z818 72) 78),(R (R Z5219 u22 22) u86 86),(R u78 (R u72 Z818 72) 78),(R u78 (R u72 Z818 72) 78)⟩,⟨Z1853,(R (R Z7357 u16 16) u28 28),Z1853,Z1853⟩,Z2745,Z3722⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (R (R Z5456 u22 22) u86 86) u102 102),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7737 u28 28) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u90 Z2985 90),Z4100⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4518,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u90 Z1440 90),Z5741,(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u109 Z2356 109),(R u127 Z3297 127)⟩,⟨⟨Z559,(R (R Z4959 u22 22) u86 86),Z559,Z559⟩,⟨Z1627,(R Z6850 u94 94),Z1627,Z1627⟩,(R u49 Z2576 49),Z3545⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5303,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1889,(R Z7378 u16 16),Z1889,Z1889⟩,(R u127 Z2818 127),Z3794⟩,⟨⟨(R u87 Z1190 87),(R (R Z5475 u22 22) u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2216 43),(R (R Z7767 u28 28) u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u107 Z3041 107),Z4234⟩⟩,⟨⟨⟨(R u87 (R u72 Z332 72) 87),Z4574,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1458,Z5784,Z1458,Z1458⟩,Z2478,Z3320⟩,⟨⟨(R u45 Z634 45),Z5007,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1678,(R Z7183 u16 16),Z1678,Z1678⟩,Z2651,Z3601⟩,⟨⟨Z990,Z5352,Z990,Z990⟩,⟨Z2020,Z7468,Z2020,Z2020⟩,(R Z2864 u64 64),Z3843⟩,⟨⟨(R u87 Z1232 87),(R (R Z5495 u22 22) u86 86),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7829 u64 64),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3095,Z4308⟩⟩,⟨⟨⟨(R u72 Z397 72),(R Z4642 u102 102),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1515 u94 94),Z5864,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2510 113),Z3382⟩,⟨⟨(R Z773 u111 111),Z5048,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R Z1782 u66 66) u102 102),(R Z7330 u16 16),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,Z2678,Z3671⟩,⟨⟨Z1028,(R Z5393 u102 102),Z1028,Z1028⟩,⟨Z2063,Z7608,Z2063,Z2063⟩,Z2946,Z3876⟩,⟨⟨(R u90 Z1283 90),Z5661,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u107 Z2273 107),(R u127 (R u109 Z3147 109) 127),(R (R Z4346 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23479 ok23479)
