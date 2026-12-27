import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s21698 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1687630) (lf 57349) (lf 57349)) (node (lf 61027123585067) (lf 127557509644344) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750412361) (lf 8707746012778725933118) (lf 53331750412361) (lf 53331750412361)) (lf 113643749955258445950812216)) (node (node (lf 11476787339) (lf 116558836432926) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 8707628889501600137224) (lf 1499191) (lf 1499191)) (lf 16711884953) (lf 141304157438144)) (node (node (lf 1677893641) (lf 138553498501216) (lf 1677893641) (lf 1677893641)) (node (lf 106115691405471) (lf 8707628904894762926116) (lf 106115691405471) (lf 106115691405471)) (lf 7852597349) (lf 3293509)) (node (node (lf 15637733513) (lf 1004399485067329574) (lf 15637733513) (lf 15637733513)) (node (lf 99135164195684672269221896) (lf 855777391849996330) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 68726792429645) (lf 3383707))) (node (node (node (lf 4630814725) (lf 6862972505321892069400) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 134155384815676) (lf 131403519221903) (lf 131403519221903)) (lf 1744981) (lf 1007675)) (node (node (lf 113811198697611) (lf 123156845821996) (lf 113811198697611) (lf 113811198697611)) (node (lf 66524279136281) (lf 936823494652952584) (lf 66524279136281) (lf 66524279136281)) (lf 1728667) (lf 3195157)) (node (node (lf 10671579283) (lf 1044957718224109576) (lf 10671579283) (lf 10671579283)) (node (lf 4362592317) (lf 9445669804630327558180) (lf 4362592317) (lf 4362592317)) (lf 16443547845) (lf 3490133)) (node (node (lf 10994736881380318609451) (lf 122606955462698) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1663051) (lf 9445777894319919530026) (lf 1663051) (lf 1663051)) (lf 1957999) (lf 138548666662936))) (node (node (node (lf 2617368583) (lf 7822320290746845429784) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 1071984269629177960) (lf 1450033) (lf 1450033)) (lf 1777863) (lf 141304224719085)) (node (node (lf 1220629) (lf 9298023804341949300790) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 8707908112678497615880) (lf 105015911211163) (lf 105015911211163)) (lf 14832804045) (lf 3227943)) (node (node (lf 8191210140077751713934) (lf 1044957718626762766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 1044926379994873894) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 3342691)) (node (node (lf 59926403964965) (lf 1099000916034355242) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323595) (lf 130849266171960) (lf 130306155323595) (lf 130306155323595)) (lf 68727329415253) (lf 1409068))) (node (node (node (lf 1188989885655097350) (lf 7084333437505344225310) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 12550856883) (lf 7674584199774221926408) (lf 12550856883) (lf 12550856883)) (lf 8120901717) (lf 2105473)) (node (node (lf 14295408773) (lf 9298276008120105762874) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 1044913185855340558) (lf 1564735) (lf 1564735)) (lf 1153045214564909264) (lf 3227955)) (node (node (lf 56628540203047) (lf 1004400584444756004) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503794375) (lf 9003074048749571244070) (lf 15503794375) (lf 15503794375)) (lf 7449976939) (lf 3178869)) (node (node (lf 15906218149) (lf 1071972721602969648) (lf 15906218149) (lf 15906218149)) (node (lf 12322920481182758551566) (lf 936856480001851452) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 9298276040563618513108) (lf 112162668904506)))) (node (node (node (node (lf 1106053) (lf 1835104) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 140752454680632) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085573325) (lf 9002947961154144174142) (lf 123709085573325) (lf 123709085573325)) (lf 141303956283625)) (node (node (lf 1417355) (lf 138549069316126) (lf 1417355) (lf 1417355)) (node (lf 34638307680295) (lf 792708304966385672) (lf 34638307680295) (lf 34638307680295)) (lf 1007643) (lf 3219847)) (node (node (lf 84628054252196339615170568) (lf 950350789967396872) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015911309487) (lf 9445525689442251440164) (lf 105015911309487) (lf 105015911309487)) (lf 7315693637) (lf 3424585)) (node (node (lf 15637815433) (lf 1004407181648838694) (lf 15637815433) (lf 15637815433)) (node (lf 128106595147913) (lf 1062942977796046890) (lf 128106595147913) (lf 128106595147913)) (lf 13429720636300764741676) (lf 86871619387416))) (node (node (node (lf 13221568645) (lf 9297942723055982067736) (lf 13221568645) (lf 13221568645)) (node (lf 105015105904783) (lf 950373883335802942) (lf 105015105904783) (lf 105015105904783)) (lf 102762974726248130400632900) (lf 16846315707)) (node (node (lf 783713206178758790) (lf 7084369475098456277038) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1405189058262908952) (lf 1152996279987961864) (lf 1405189058262908952) (lf 1405189058262908952)) (lf 9224371956932425629850) (lf 3522841)) (node (node (lf 12550627467) (lf 1098994316682887176) (lf 12550627467) (lf 12550627467)) (node (lf 4362575929) (lf 765703199876530214) (lf 4362575929) (lf 4362575929)) (lf 7449944167) (lf 3424599)) (node (node (lf 102816082665643) (lf 1004407181917274154) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772262603) (lf 1062946276330897456) (lf 15772262603) (lf 15772262603)) (lf 131407344877774) (lf 102265185058846))) (node (node (node (lf 11208302727) (lf 116558433779736) (lf 11208302727) (lf 11208302727)) (node (lf 167129056133164) (lf 1099008066416705644) (lf 167129056133164) (lf 167129056133164)) (lf 2023635) (lf 1153060609606975724)) (node (node (lf 10268876947) (lf 7822284280641524072506) (lf 10268876947) (lf 10268876947)) (node (lf 1126004372998078634) (lf 738668408241160206) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1810637) (lf 3162411)) (node (node (lf 6510092313) (lf 950352989795991572) (lf 6510092313) (lf 6510092313)) (node (lf 11953940565910847266820) (lf 8560145025396877279270) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1621353597059760200) (lf 3260777)) (node (node (lf 59927477755949) (lf 116010288349232) (lf 59927477755949) (lf 59927477755949)) (node (lf 121510062301381) (lf 1062953972912341048) (lf 121510062301381) (lf 121510062301381)) (lf 13724936101522781798484) (lf 109962840309806))) (node (node (node (lf 13490004103) (lf 7084369466302363254814) (lf 13490004103) (lf 13490004103)) (node (lf 16308986035) (lf 7010510420318724866056) (lf 16308986035) (lf 16308986035)) (lf 8120901705) (lf 8658034785)) (node (node (lf 10268893331) (lf 136352327729216) (lf 10268893331) (lf 10268893331)) (node (lf 35738356146207) (lf 765693304271880212) (lf 35738356146207) (lf 35738356146207)) (lf 942183) (lf 3211577)) (node (node (lf 1324114369164140550) (lf 1004407181514620964) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15503777927) (lf 792726996932493354) (lf 15503777927) (lf 15503777927)) (lf 16040960235) (lf 3375481)) (node (node (lf 34637904994347) (lf 1153037514895786032) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858267791) (lf 1044949469739221052) (lf 114912858267791) (lf 114912858267791)) (lf 974903) (lf 112163071557696)))) (node (node (node (node (lf 1204359) (lf 2064508) (lf 1204359) (lf 1204359)) (node (lf 105015240155307) (lf 116012436029500) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912791199944) (lf 9445669822222513602628) (lf 114912791199944) (lf 114912791199944)) (lf 1153058410315284696)) (node (node (lf 1679533) (lf 8264925065921484406828) (lf 1679533) (lf 1679533)) (node (lf 135802505322675) (lf 7674647250169005228040) (lf 135802505322675) (lf 135802505322675)) (lf 1810635) (lf 3547567)) (node (node (lf 972861642219094152) (lf 950356287525617672) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864796144299327662) (lf 855774093315112996) (lf 864796144299327662) (lf 864796144299327662)) (lf 6778560549) (lf 3457357)) (node (node (lf 127554490237064) (lf 1062965521677123622) (lf 127554490237064) (lf 127554490237064)) (node (lf 128106595131529) (lf 8707718980185845383210) (lf 128106595131529) (lf 128106595131529)) (lf 139104127590573) (lf 105563317338136))) (node (node (node (lf 11074183301) (lf 7379535382582227583000) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 1044951125180874820) (lf 131404458746023) (lf 131404458746023)) (lf 134704470204565) (lf 70926889558077)) (node (node (lf 927837191354310790) (lf 123156980039726) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 34638710399019) (lf 8707718961494147710984) (lf 34638710399019) (lf 34638710399019)) (lf 8389402717) (lf 3178789)) (node (node (lf 1302559) (lf 1004396184921784334) (lf 1302559) (lf 1302559)) (node (lf 4362543153) (lf 792724797909237798) (lf 4362543153) (lf 4362543153)) (lf 7449927751) (lf 3318163)) (node (node (lf 1053937981860438154) (lf 1004417077522071594) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1053955576194228362) (lf 8707800048277673082928) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1076488969238724782) (lf 123155906297886))) (node (node (node (lf 13355835527) (lf 138548666662936) (lf 13355835527) (lf 13355835527)) (node (lf 106114751783085) (lf 1153052361456877678) (lf 106114751783085) (lf 106114751783085)) (lf 1826967) (lf 1153060609204256988)) (node (node (lf 10268876933) (lf 109963645616186) (lf 10268876933) (lf 10268876933)) (node (lf 35738222026797) (lf 765690005736996878) (lf 35738222026797) (lf 35738222026797)) (lf 1826975) (lf 3375405)) (node (node (lf 160535408902181) (lf 116008409333780) (lf 160535408902181) (lf 160535408902181)) (node (lf 1026937276964864197) (lf 8560172046994641551398) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 136904835915977) (lf 3195245)) (node (node (lf 11879686315) (lf 950363986791481392) (lf 11879686315) (lf 11879686315)) (node (lf 15906513101) (lf 1044949469739221048) (lf 15906513101) (lf 15906513101)) (lf 16980549875) (lf 102266795671606))) (node (node (node (lf 900803497552822404) (lf 102265185058846) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12013838485) (lf 8707610875103090622472) (lf 12013838485) (lf 12013838485)) (lf 14564368585) (lf 70926889590849)) (node (node (lf 10671546515) (lf 123158724870216) (lf 10671546515) (lf 10671546515)) (node (lf 34638576082975) (lf 81367887446036) (lf 34638576082975) (lf 34638576082975)) (lf 1925349) (lf 3178813)) (node (node (lf 15503646887) (lf 1062972118612672548) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 93462515351594) (lf 57729259986953) (lf 57729259986953)) (lf 16846282987) (lf 3539321)) (node (node (lf 26941189316623) (lf 1062965522482430002) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092566125297862) (lf 1071984262045827132) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577880247) (lf 136352327729216)))) (node (node (node (node (lf 2483101701) (lf 7822131139562495524888) (lf 2483101701) (lf 2483101701)) (node (lf 97318524477583) (lf 129757338239036) (lf 97318524477583) (lf 97318524477583)) (node (lf 696403) (lf 9003074085033454960744) (lf 696403) (lf 696403)) (lf 2056315)) (node (node (lf 9961448981879698046982) (lf 102266124582956) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1107986125593821334) (lf 936823494652919816) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 2056415) (lf 3293449)) (node (node (lf 1302683) (lf 116007604027400) (lf 1302683) (lf 1302683)) (node (lf 860289795624386718) (lf 8707718976887310499876) (lf 860289795624386718) (lf 860289795624386718)) (lf 15638241445) (lf 3375445)) (node (node (lf 32438747504683) (lf 950356289807319082) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560226109437932765320) (lf 8560226092389193351210) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1067481769849749676) (lf 116558433779736))) (node (node (node (lf 1006706695) (lf 7527136356769936703512) (lf 1006706695) (lf 1006706695)) (node (lf 8781442908838841073806) (lf 1099000917779185732) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9003002017000365523092) (lf 114852675792889672658288700)) (node (node (lf 10134659219) (lf 138550143057966) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 8707800026287440527368) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15101305045) (lf 3309861)) (node (node (lf 105014031999119) (lf 116008006680590) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441922736) (lf 855775192826708006) (lf 140750441922736) (lf 140750441922736)) (lf 15638257831) (lf 3514795)) (node (node (lf 26941055131685) (lf 1062972119015325738) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052440094493458500) (lf 107756703416376) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16846315699) (lf 95669054717996))) (node (node (node (lf 1122313) (lf 6862963501421172195358) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 6272559592575707807752) (lf 1466419) (lf 1466419)) (lf 9076798002143725928598) (lf 1720445434587955262)) (node (node (lf 14295441557) (lf 123157785346106) (lf 14295441557) (lf 14295441557)) (node (lf 1423172670715281452) (lf 792711603769704462) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 9445746397716005191888) (lf 3244337)) (node (node (lf 1417381) (lf 950352990869733412) (lf 1417381) (lf 1417381)) (node (lf 1026937276964839556) (lf 8707800042780114944038) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15638241481) (lf 3285391)) (node (node (lf 15906218155) (lf 950373882396278832) (lf 15906218155) (lf 15906218155)) (node (lf 8707854109071898132676) (lf 1153051255569743928) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16712114405) (lf 1490998))) (node (node (node (lf 1269899) (lf 105563719991326) (lf 1269899) (lf 1269899)) (node (lf 11946721428) (lf 7010528434717234380808) (lf 11946721428) (lf 11946721428)) (lf 16711950553) (lf 141304224555201)) (node (node (lf 12282159239) (lf 123159530176596) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 765702100364902436) (lf 4228309023) (lf 4228309023)) (lf 1990891) (lf 3350935)) (node (node (lf 11208532105) (lf 1153044111160246308) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 1044928579018096682) (lf 48933166948361) (lf 48933166948361)) (lf 15772246187) (lf 3416479)) (node (node (lf 34637770743847) (lf 14160461880) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092016033906830) (lf 1153052355081388092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 70926621122617) (lf 116561923440716))))) (node (node (node (node (node (lf 90117) (lf 136353267253326) (lf 90117) (lf 90117)) (node (lf 61026049810447) (lf 129756532932664) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395977) (lf 9002893917958615629886) (lf 53331750395977) (lf 53331750395977)) (lf 113643491687329514818043960)) (node (node (lf 13624270987) (lf 9150539910550412492830) (lf 13624270987) (lf 13624270987)) (node (lf 34638441930803) (lf 8781415865796572561416) (lf 34638441930803) (lf 34638441930803)) (lf 9150593986187708924056) (lf 141303889002688)) (node (node (lf 3825410069) (lf 9298276029010826690656) (lf 3825410069) (lf 3825410069)) (node (lf 106115691372719) (lf 9445498667844487168036) (lf 106115691372719) (lf 106115691372719)) (lf 7047258181) (lf 3342661)) (node (node (lf 11879620745) (lf 122606687027238) (lf 11879620745) (lf 11879620745)) (node (lf 99135754527527676485877768) (lf 882798990016872490) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68726792233005) (lf 3408255))) (node (node (node (lf 1122437) (lf 7527055291976643887128) (lf 1122437) (lf 1122437)) (node (lf 105015105904807) (lf 140746078969916) (lf 105015105904807) (lf 105015105904807)) (lf 64327672045637) (lf 16980599027)) (node (node (lf 96217938911367) (lf 136350985551916) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524816023577) (lf 1044909887320457224) (lf 66524816023577) (lf 66524816023577)) (lf 2056395) (lf 3277077)) (node (node (lf 10671579275) (lf 1062965519663857672) (lf 10671579275) (lf 10671579275)) (node (lf 35738356228145) (lf 9445777891021384646692) (lf 35738356228145) (lf 35738356228145)) (lf 16443547813) (lf 3539285)) (node (node (lf 10994736874783114616842) (lf 116009885728810) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5302231115) (lf 9445795908718429044778) (lf 5302231115) (lf 5302231115)) (lf 7449927759) (lf 94568603549726))) (node (node (node (lf 2617434119) (lf 9150485864056349065240) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622125) (lf 1099005866588143720) (lf 35737416622125) (lf 35737416622125)) (lf 2023641) (lf 141304224653533)) (node (node (lf 1243006692703223812) (lf 116560447045686) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 138001528610987) (lf 9003074032256896827400) (lf 138001528610987) (lf 138001528610987)) (lf 16980353237) (lf 3260711)) (node (node (lf 4362330137) (lf 1062972117136277518) (lf 4362330137) (lf 4362330137)) (node (lf 46734412161093) (lf 1062940778772791334) (lf 46734412161093) (lf 46734412161093)) (lf 9076870068535266164902) (lf 3178857)) (node (node (lf 59927477723179) (lf 1153037514493132842) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027432139) (lf 134148203708472) (lf 14027432139) (lf 14027432139)) (lf 68727597867093) (lf 138550008840236))) (node (node (node (lf 1188989885655097348) (lf 95668115193886) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12282388627) (lf 6272640657369000624136) (lf 12282388627) (lf 12282388627)) (lf 5973385241) (lf 8658067577)) (node (node (lf 2080579607) (lf 123158187999296) (lf 2080579607) (lf 2080579607)) (node (lf 4362592315) (lf 1062927584633257998) (lf 4362592315) (lf 4362592315)) (lf 843877) (lf 3277107)) (node (node (lf 1324087980348203014) (lf 122606552809508) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 13490512007) (lf 9003083055948826001446) (lf 13490512007) (lf 13490512007)) (lf 7315742763) (lf 3195253)) (node (node (lf 1062946280693907620) (lf 1071979318672736304) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12322920481182758518798) (lf 1044942872669356092) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 991351) (lf 123157785346106)))) (node (node (node (node (lf 1138821) (lf 136354475212896) (lf 1138821) (lf 1138821)) (node (lf 61027123585039) (lf 122608297689148) (lf 61027123585039) (lf 61027123585039)) (node (lf 123709085573321) (lf 8707908142365311565886) (lf 123709085573321) (lf 123709085573321)) (lf 141303956283609)) (node (node (lf 1679499) (lf 6715398563727063498796) (lf 1679499) (lf 1679499)) (node (lf 93696104730989123407757334) (lf 792708305234821128) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12765696388744587329562) (lf 3252619)) (node (node (lf 84122707067016) (lf 1004393985495842824) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015911309471) (lf 90163980468260) (lf 105015911309471) (lf 105015911309471)) (lf 7315693605) (lf 3375437)) (node (node (lf 96768164659336) (lf 950367284655325222) (lf 96768164659336) (lf 96768164659336)) (node (lf 128107132035269) (lf 1071950177185005610) (lf 128107132035269) (lf 128107132035269)) (lf 139104127639757) (lf 94568200896536))) (node (node (node (lf 1220741) (lf 7379517368183718068248) (lf 1220741) (lf 1220741)) (node (lf 131404458746027) (lf 1062972120357503038) (lf 131404458746027) (lf 131404458746027)) (lf 102762089264516544363790356) (lf 16846250171)) (node (node (lf 927828394254614662) (lf 7084387489496965791790) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1405189058732695576) (lf 7231979435594699227144) (lf 1405189058732695576) (lf 1405189058732695576)) (lf 1810525) (lf 3359007)) (node (node (lf 1269909) (lf 1004392886386851854) (lf 1269909) (lf 1269909)) (node (lf 70922862567481) (lf 765703200144965670) (lf 70922862567481) (lf 70922862567481)) (lf 7986815079) (lf 3359067)) (node (node (lf 129204361732267) (lf 950367284923760682) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758980235) (lf 1153018270220484656) (lf 13758980235) (lf 13758980235)) (lf 131407344877742) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 9298113859841822457880) (lf 13355786375) (lf 13355786375)) (node (lf 167130062790702) (lf 1153051261139943532) (lf 167130062790702) (lf 167130062790702)) (lf 1728663) (lf 1153060609606975708)) (node (node (lf 10268876947) (lf 8265006138411358617658) (lf 10268876947) (lf 10268876947)) (node (lf 1126004372998078618) (lf 8707601871202370748430) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2072797) (lf 3195179)) (node (node (lf 158336117375000) (lf 1004396185324437524) (lf 158336117375000) (lf 158336117375000)) (node (lf 11953940565911115702276) (lf 8707718977986822127654) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 13282196222757368004680) (lf 3309929)) (node (node (lf 59927477723173) (lf 122607358115888) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323589) (lf 1071961172301299768) (lf 130306155323589) (lf 130306155323589)) (lf 13724936103172250566740) (lf 112161863598126))) (node (node (node (lf 10268778629) (lf 7600878300367170224158) (lf 10268778629) (lf 10268778629)) (node (lf 16308920467) (lf 7231871349203642138632) (lf 16308920467) (lf 16308920467)) (lf 5973286937) (lf 8658034753)) (node (node (lf 10671562903) (lf 138551351017536) (lf 10671562903) (lf 10671562903)) (node (lf 4362592303) (lf 7010528441314304147476) (lf 4362592303) (lf 4362592303)) (lf 942187) (lf 3277113)) (node (node (lf 12282355879) (lf 950373881590972452) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 8707655929791062081578) (lf 1646665) (lf 1646665)) (lf 16846266603) (lf 3408249)) (node (node (lf 26941189349391) (lf 116010422599730) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967695) (lf 1062963868517138492) (lf 131405666967695) (lf 131405666967695)) (lf 16712130803) (lf 113262583201856)))) (node (node (node (node (lf 1204363) (lf 6420178589958019465240) (lf 1204363) (lf 1204363)) (node (lf 97318524510351) (lf 122609505796156) (lf 97318524510351) (lf 97318524510351)) (node (lf 123159329751244) (lf 9445795929609149972560) (lf 123159329751244) (lf 123159329751244)) (lf 1121531563521933528)) (node (node (lf 112161729888388) (lf 95669054717996) (lf 112161729888388) (lf 112161729888388)) (node (lf 855784546461073558) (lf 74770817679368) (lf 855784546461073558) (lf 855784546461073558)) (lf 2056413) (lf 3178761)) (node (node (lf 118757524684936) (lf 1004399483054063624) (lf 118757524684936) (lf 118757524684936)) (node (lf 864796144299327646) (lf 936838887815741476) (lf 864796144299327646) (lf 864796144299327646)) (lf 15906709733) (lf 3490125)) (node (node (lf 127555161342088) (lf 1062972118746890278) (lf 127555161342088) (lf 127555161342088)) (node (lf 128107132035209) (lf 9445588743135569625130) (lf 128107132035209) (lf 128107132035209)) (lf 139104127393965) (lf 109961363914776))) (node (node (node (lf 13221666949) (lf 7527109335172172431384) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 1062965523690389572) (lf 131403384938639) (lf 131403384938639)) (lf 9003002018649834406084) (lf 70926889492541)) (node (node (lf 7600842271574514024582) (lf 9150593962542034059310) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638710399003) (lf 7674728314962298044424) (lf 34638710399003) (lf 34638710399003)) (lf 6241820749) (lf 3195173)) (node (node (lf 4228112399) (lf 950356287928270862) (lf 4228112399) (lf 4228112399)) (node (lf 8657575993) (lf 8707655927592038826022) (lf 8657575993) (lf 8657575993)) (lf 7449927719) (lf 3375457)) (node (node (lf 1053944578930204810) (lf 1044951123436044330) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1679437) (lf 1153019369732145202) (lf 1679437) (lf 1679437)) (lf 7852679219) (lf 1294366))) (node (node (node (lf 11208417415) (lf 9298275989428408090648) (lf 11208417415) (lf 11208417415)) (node (lf 12953460911) (lf 6272532570977943535624) (lf 12953460911) (lf 12953460911)) (lf 2023623) (lf 8657952831)) (node (node (lf 1253525) (lf 9150485882748046737466) (lf 1253525) (lf 1253525)) (node (lf 68723839311931) (lf 765690006005432334) (lf 68723839311931) (lf 68723839311931)) (lf 1843297) (lf 3359023)) (node (node (lf 1315106069726666756) (lf 1062965520469164052) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 954875284611965060) (lf 8707745999584586399782) (lf 954875284611965060) (lf 954875284611965060)) (lf 16712016103) (lf 3244397)) (node (node (lf 130304007577771) (lf 1004407182319927344) (lf 130304007577771) (lf 130304007577771)) (node (lf 14832738501) (lf 1062963868517138488) (lf 14832738501) (lf 14832738501)) (lf 139104933028069) (lf 105565330604086))) (node (node (node (lf 1138699) (lf 7379562407478526738462) (lf 1138699) (lf 1138699)) (node (lf 16443138213) (lf 6494019600652427411464) (lf 16443138213) (lf 16443138213)) (lf 16711885013) (lf 70926889394241)) (node (node (lf 12282159251) (lf 138551887888456) (lf 12282159251) (lf 12282159251)) (node (lf 4228341807) (lf 1062930883168108564) (lf 4228341807) (lf 4228341807)) (lf 1990885) (lf 3195197)) (node (node (lf 127005875298439) (lf 1071979317867429924) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729796874309) (lf 855777391849963562) (lf 57729796874309) (lf 57729796874309)) (lf 16040943819) (lf 3187075)) (node (node (lf 61026184060967) (lf 1062972119552196658) (lf 61026184060967) (lf 61026184060967)) (node (lf 8191291231262545068174) (lf 1099005860212703292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577781943) (lf 123158724870216)))) (node (node (node (node (lf 4630585349) (lf 86871619387416) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221927) (lf 130856044576828) (lf 131403519221927) (lf 131403519221927)) (node (lf 1745107) (lf 9445795942803289505896) (lf 1745107) (lf 1745107)) (lf 1024123)) (node (node (lf 81605370723245044522893318) (lf 105564659515436) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1107989974220062870) (lf 1062924286098341896) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1826971) (lf 3326217)) (node (node (lf 1269907) (lf 122604673794056) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 9445588739837034741796) (lf 1581121) (lf 1581121)) (lf 16443613413) (lf 3391829)) (node (node (lf 32438747488267) (lf 1004399485335765034) (lf 32438747488267) (lf 32438747488267)) (node (lf 8560262138234951729288) (lf 8707800044979138199594) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1135037413930401964) (lf 123155503644696))) (node (node (node (lf 1543577607) (lf 105563317338136) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651726) (lf 1153037517043269712) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 12618104419557378146326) (lf 114852675792889672121417788)) (node (node (lf 12013707411) (lf 7084387493895012302902) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 8781587002582412951560) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15101305037) (lf 3326245)) (node (node (lf 999886538786652302) (lf 122605076447246) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17181450430) (lf 936839987327336486) (lf 17181450430) (lf 17181450430)) (lf 16577847527) (lf 3162467)) (node (node (lf 33538393350187) (lf 1071972721200316458) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249124504285802504266) (lf 114354578489400) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 9224480056519836713138) (lf 102266124582956))) (node (node (node (lf 1188963496369373188) (lf 9150359766565317345310) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1378133375436873746) (lf 666607515668217864) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 1777753) (lf 1720445434587889726)) (node (node (lf 1220741) (lf 9298167921729048674362) (lf 1220741) (lf 1220741)) (node (lf 11658900736126696767532) (lf 8707655914397899292686) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 1013431976714764496) (lf 3326257)) (node (node (lf 1351813) (lf 1004396186398179364) (lf 1351813) (lf 1351813)) (node (lf 1630279) (lf 9002947947960004640806) (lf 1630279) (lf 1630279)) (lf 16712016073) (lf 3342703)) (node (node (lf 11879686309) (lf 1004417077924724784) (lf 11879686309) (lf 11879686309)) (node (lf 1695823) (lf 1044939574134423612) (lf 1695823) (lf 1695823)) (lf 16712114389) (lf 136351656640566))) (node (node (node (lf 1400971) (lf 9150485867354883948574) (lf 1400971) (lf 1400971)) (node (lf 16376021156) (lf 7231889363602151653384) (lf 16376021156) (lf 16376021156)) (lf 15101272217) (lf 141303956119745)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (node (lf 4228243487) (lf 765702100633337892) (lf 4228243487) (lf 4228243487)) (lf 133056612319460) (lf 3178821)) (node (node (lf 15637733541) (lf 950352991003951142) (lf 15637733541) (lf 15637733541)) (node (lf 57729259970569) (lf 1062942977796014122) (lf 57729259970569) (lf 57729259970569)) (lf 9224444023324234301610) (lf 3441021)) (node (node (lf 25841409253391) (lf 14965768248) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 1153055653616320572) (lf 1712209) (lf 1712209)) (lf 66528306077753) (lf 123158993305676))))) (node (node (node (node (node (lf 90119) (lf 123159530176596) (lf 90119) (lf 90119)) (node (lf 34637770711055) (lf 130856044576824) (lf 34637770711055) (lf 34637770711055)) (node (lf 1513254010252525640) (lf 8560226103384309628990) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 113643749955258445145505848)) (node (node (lf 11476885643) (lf 123155906297886) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796967) (lf 9002776794681489833992) (lf 31339772796967) (lf 31339772796967)) (lf 761883) (lf 1157563659344150720)) (node (node (lf 31337759285257) (lf 122607358337072) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691372703) (lf 792723698397610020) (lf 106115691372703) (lf 106115691372703)) (lf 7047258149) (lf 3375433)) (node (node (lf 15637815461) (lf 116009617293350) (lf 15637815461) (lf 15637815461)) (node (lf 128106595147973) (lf 936842186350624810) (lf 128106595147973) (lf 128106595147973)) (lf 13429788191944845590604) (lf 3441023))) (node (node (node (lf 10000343173) (lf 8264925054926368129048) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 140751649374268) (lf 96218744414351) (lf 96218744414351)) (lf 51132995510293) (lf 16980599019)) (node (node (lf 113810124955783) (lf 138550008840236) (lf 113810124955783) (lf 113810124955783)) (node (lf 1405158271937331224) (lf 1071931485487333384) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 1663131) (lf 3375385)) (node (node (lf 12550660251) (lf 1062972116733624328) (lf 12550660251) (lf 12550660251)) (node (lf 4362592313) (lf 9445795905419894161444) (lf 4362592313) (lf 4362592313)) (lf 15369543845) (lf 3359063)) (node (node (lf 10994736881380184383498) (lf 122606955495466) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5167996939) (lf 9445831937515448074282) (lf 5167996939) (lf 5167996939)) (lf 7449731119) (lf 95668115193886))) (node (node (node (lf 9597689991) (lf 112160387203096) (lf 9597689991) (lf 9597689991)) (node (lf 1369129474381430828) (lf 1071986468652433516) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1777815) (lf 139104664527069)) (node (node (lf 10182981044251920580612) (lf 123157516910646) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001260109995) (lf 9445795890026731372552) (lf 138001260109995) (lf 138001260109995)) (lf 1810645) (lf 3309863)) (node (node (lf 6509813785) (lf 1071979316391034894) (lf 6509813785) (lf 6509813785)) (node (lf 46734412128261) (lf 1071947978161750054) (lf 46734412128261) (lf 46734412128261)) (lf 1908841) (lf 3211625)) (node (node (lf 33538393350181) (lf 1153044111562899498) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980293) (lf 140746078781496) (lf 13758980293) (lf 13758980293)) (lf 66528306045013) (lf 102266258800686))) (node (node (node (lf 10268778631) (lf 9297942726354516951070) (lf 10268778631) (lf 10268778631)) (node (lf 16308953267) (lf 747672308692598792) (lf 16308953267) (lf 16308953267)) (lf 8120967257) (lf 8658067553)) (node (node (lf 3691192343) (lf 9150593972437638709312) (lf 3691192343) (lf 3691192343)) (node (lf 35738356211743) (lf 1071934784022216718) (lf 35738356211743) (lf 35738356211743)) (lf 876645) (lf 3424567)) (node (node (lf 1324114369164197927) (lf 116009483075620) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 15503843527) (lf 6567833617236861780010) (lf 15503843527) (lf 15503843527)) (lf 7449960491) (lf 3277173)) (node (node (lf 1433647) (lf 1098994319367241776) (lf 1433647) (lf 1433647)) (node (lf 131405666967755) (lf 1071964470836232252) (lf 131405666967755) (lf 131405666967755)) (lf 8121147447) (lf 1523770)))) (node (node (node (node (lf 1204357) (lf 138553498501216) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122169870) (lf 116011630624828) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085556937) (lf 9003074061943710777406) (lf 123709085556937) (lf 123709085556937)) (lf 141303956185305)) (node (node (lf 1417349) (lf 6862972516317008347180) (lf 1417349) (lf 1417349)) (node (lf 105015642841255) (lf 7674638242969750470664) (lf 105015642841255) (lf 105015642841255)) (lf 1827037) (lf 3285391)) (node (node (lf 972861642219094152) (lf 950352988990685192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015911243935) (lf 1062939679261130788) (lf 105015911243935) (lf 105015911243935)) (lf 7852564549) (lf 3391821)) (node (node (lf 127555161342116) (lf 1044951123167608870) (lf 127555161342116) (lf 127555161342116)) (node (lf 114912455598217) (lf 1153014971685634090) (lf 114912455598217) (lf 114912455598217)) (lf 139104127639725) (lf 100065759117336))) (node (node (node (lf 1351813) (lf 100065759117336) (lf 1351813) (lf 1351813)) (node (lf 131403384971407) (lf 1071979319612260414) (lf 131403384971407) (lf 131403384971407)) (lf 102762974726248130400632852) (lf 1135045111048913082)) (node (node (lf 927837190347636870) (lf 7379535394676855488558) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1531963) (lf 7674701293364533772296) (lf 1531963) (lf 1531963)) (lf 6510321749) (lf 3440927)) (node (node (lf 1810581) (lf 1004393985898496014) (lf 1810581) (lf 1810581)) (node (lf 4362575921) (lf 8560054953404329705510) (lf 4362575921) (lf 4362575921)) (lf 7047274567) (lf 3391835)) (node (node (lf 837765199746654346) (lf 1004410480452206634) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15772278987) (lf 1062946276330930224) (lf 15772278987) (lf 15772278987)) (lf 131407344681134) (lf 109961766567966))) (node (node (node (lf 10134610055) (lf 123155503644696) (lf 10134610055) (lf 10134610055)) (node (lf 167130062790700) (lf 1153051261945249900) (lf 167130062790700) (lf 167130062790700)) (lf 1827015) (lf 1153060609606910172)) (node (node (lf 1220755) (lf 9150449853951027707962) (lf 1220755) (lf 1220755)) (node (lf 1126004372998013082) (lf 747675607495917582) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1843423) (lf 3244331)) (node (node (lf 1351717) (lf 950356288330924052) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 9002866883166711824422) (lf 117111747322053) (lf 117111747322053)) (lf 1621361843598311496) (lf 3342697)) (node (node (lf 11068532859376786292772) (lf 116010288382000) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027432133) (lf 936856480001851448) (lf 14027432133) (lf 14027432133)) (lf 139104933028083) (lf 1425454))) (node (node (node (lf 110511187370117) (lf 100066161770526) (lf 110511187370117) (lf 110511187370117)) (node (lf 102816619585683) (lf 7674593206973476683784) (lf 102816619585683) (lf 102816619585683)) (lf 8120901657) (lf 8657838145)) (node (node (lf 10268893319) (lf 9298276011418640646208) (lf 10268893319) (lf 10268893319)) (node (lf 4362592287) (lf 9445498659048394145812) (lf 4362592287) (lf 4362592287)) (lf 1594336947366314084) (lf 3309881)) (node (node (lf 11745419399) (lf 1044957720103157796) (lf 11745419399) (lf 11745419399)) (node (lf 57729259987013) (lf 8781442906086034505770) (lf 57729259987013) (lf 57729259987013)) (lf 15906726091) (lf 3424633)) (node (node (lf 61026184060971) (lf 950367285460631602) (lf 61026184060971) (lf 61026184060971)) (node (lf 113813078204559) (lf 1071971067906097212) (lf 113813078204559) (lf 113813078204559)) (lf 16712130791) (lf 123158187999296)))) (node (node (node (node (lf 80273610948740) (lf 7379409281792660979736) (lf 80273610948740) (lf 80273610948740)) (node (lf 131403519221931) (lf 127557509644348) (lf 131403519221931) (lf 131403519221931)) (node (lf 123159329751240) (lf 9445804936808404729936) (lf 123159329751240) (lf 123159329751240)) (lf 1153058410315186392)) (node (node (lf 1171471) (lf 100067101294636) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161190) (lf 855758700152291336) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1810587) (lf 3211529)) (node (node (lf 118757524668552) (lf 950357387037261832) (lf 118757524668552) (lf 118757524668552)) (node (lf 864796144299262110) (lf 1062939679261163556) (lf 864796144299262110) (lf 864796144299262110)) (lf 16443580645) (lf 3457359)) (node (node (lf 127555161325704) (lf 1071979318001647654) (lf 127555161325704) (lf 127555161325704)) (node (lf 8560262142083443769540) (lf 8560172049193664806954) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1135037413930598604) (lf 112160387203096))) (node (node (node (lf 13221798021) (lf 7822257240352062128152) (lf 13221798021) (lf 13221798021)) (node (lf 131404458745999) (lf 1062972120760156228) (lf 131404458745999) (lf 131404458745999)) (lf 8117540287063797563540) (lf 68727329366077)) (node (node (lf 1543675923) (lf 9298167915131978907694) (lf 1543675923) (lf 1543675923)) (node (lf 67624193466427) (lf 8781532959386884407304) (lf 67624193466427) (lf 67624193466427)) (lf 8389369941) (lf 3227941)) (node (node (lf 10551816850382935736334) (lf 1004399483456716814) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 141300197744817) (lf 8707664934791293583398) (lf 141300197744817) (lf 141300197744817)) (lf 16040927463) (lf 3408225)) (node (node (lf 1053944579064422538) (lf 1044957720505810986) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 59928551710789) (lf 8707718984583891894322) (lf 59928551710789) (lf 59928551710789)) (lf 111830139851395719213236274) (lf 136350046027806))) (node (node (node (lf 13356032135) (lf 6420241643651337650206) (lf 13356032135) (lf 13356032135)) (node (lf 12953460909) (lf 639585917903945736) (lf 12953460909) (lf 12953460909)) (lf 1630359) (lf 7986864191)) (node (node (lf 14295441557) (lf 113262180548666) (lf 14295441557) (lf 14295441557)) (node (lf 68723570860077) (lf 8560054940210190172174) (lf 68723570860077) (lf 68723570860077)) (lf 8657838161) (lf 3178801)) (node (node (lf 160535408844804) (lf 1062972117538930708) (lf 160535408844804) (lf 160535408844804)) (node (lf 1026932878649892996) (lf 9002893904764476096550) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638257865) (lf 3342701)) (node (node (lf 11611234469) (lf 950367285326413872) (lf 11611234469) (lf 11611234469)) (node (lf 15906480325) (lf 1062977062656868408) (lf 15906480325) (lf 15906480325)) (lf 139104933028053) (lf 112162400469046))) (node (node (node (lf 2885804043) (lf 7527136360068471586846) (lf 2885804043) (lf 2885804043)) (node (lf 16443138197) (lf 765686707202113544) (lf 16443138197) (lf 16443138197)) (lf 14564368537) (lf 141304224751841)) (node (node (lf 10671546503) (lf 123158993305676) (lf 10671546503) (lf 10671546503)) (node (lf 4228341791) (lf 1153002877057728532) (lf 4228341791) (lf 4228341791)) (lf 1925351) (lf 3244349)) (node (node (lf 1035927981531652230) (lf 1099000915631702052) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 882798990016839722) (lf 44535120437257) (lf 44535120437257)) (lf 16040943787) (lf 3219847)) (node (node (lf 61027123601455) (lf 1071979318806954034) (lf 61027123601455) (lf 61027123601455)) (node (lf 8781650092566125297806) (lf 1153049056546455612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2039929) (lf 1638472)))) (node (node (node (node (lf 2483200005) (lf 7822194189957278826520) (lf 2483200005) (lf 2483200005)) (node (lf 105015240155279) (lf 130856849883196) (lf 105015240155279) (lf 105015240155279)) (node (lf 1990867) (lf 9445831973799331790956) (lf 1990867) (lf 1990867)) (lf 8389615675)) (node (node (lf 96217938911371) (lf 9150512896649229615148) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953558553) (lf 855758700152324104) (lf 35737953558553) (lf 35737953558553)) (lf 1728715) (lf 3244303)) (node (node (lf 1269899) (lf 950373879711924232) (lf 1269899) (lf 1269899)) (node (lf 35738356260921) (lf 8707800041680603316260) (lf 35738356260921) (lf 35738356260921)) (lf 15906676933) (lf 3424597)) (node (node (lf 58827831894059) (lf 950357389318963242) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560262142083443769480) (lf 9445669807928862441514) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9298226494919463764140) (lf 1245208))) (node (node (node (lf 2617319431) (lf 9150449835259330035736) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 1062977069569114216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1777875) (lf 141304224768237)) (node (node (lf 12013756563) (lf 9150422830154240180278) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 9002947931467330224136) (lf 105015911276715) (lf 105015911276715)) (lf 16980386013) (lf 3162407)) (node (node (lf 999903581552459926) (lf 1004407180038225934) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922736) (lf 1062940778772758566) (lf 140750441922736) (lf 140750441922736)) (lf 16040911015) (lf 3195235)) (node (node (lf 59926672416811) (lf 1071979318270083114) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285802504260) (lf 127550328635448) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 2007157) (lf 105564659515436))) (node (node (node (lf 1188989884648439812) (lf 6715398556030482104350) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1378164162030911539) (lf 7674512142180183867400) (lf 1378164162030911539) (lf 1378164162030911539)) (lf 6510288981) (lf 1720445434319454270)) (node (node (lf 14295408773) (lf 136351925076026) (lf 14295408773) (lf 14295408773)) (node (lf 1423205656265465914) (lf 1062927584633225230) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 1153045214564942040) (lf 3162419)) (node (node (lf 1876133) (lf 950356289404665892) (lf 1876133) (lf 1876133)) (node (lf 5302198343) (lf 9445669805729839185958) (lf 5302198343) (lf 5302198343)) (lf 1117020816129425608) (lf 3482023)) (node (node (lf 130304007577765) (lf 1062965522348212272) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028331806735) (lf 1062953972912341052) (lf 61028331806735) (lf 61028331806735)) (lf 16980549861) (lf 138550679928886))) (node (node (node (lf 1663115) (lf 112160789856286) (lf 1663115) (lf 1663115)) (node (lf 16376021140) (lf 7674611221371986198536) (lf 16376021140) (lf 16376021140)) (lf 16711885001) (lf 141304157634784)) (node (node (lf 13745439023113) (lf 9298276022413756923988) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405495) (lf 7010528450110397169700) (lf 106115691405495) (lf 106115691405495)) (lf 1876069) (lf 3195205)) (node (node (lf 11879637129) (lf 1004396186532397094) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874249) (lf 1098971775351849002) (lf 57729796874249) (lf 57729796874249)) (lf 1941613) (lf 3506557)) (node (node (lf 61026049810471) (lf 122608297689144) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523156041) (lf 7674728344649111994430) (lf 44535523156041) (lf 44535523156041)) (lf 70926621024313) (lf 1671244))))) (node (node (node (node (node (lf 155655) (lf 1736788) (lf 155655) (lf 155655)) (node (lf 61027123585063) (lf 130856849883192) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858317001) (lf 8707800055974254477374) (lf 114912858317001) (lf 114912858317001)) (lf 141303956300009)) (node (node (lf 13624500363) (lf 136350046027806) (lf 13624500363) (lf 13624500363)) (node (lf 34638441930791) (lf 9445498652451324379144) (lf 34638441930791) (lf 34638441930791)) (lf 614427) (lf 3187075)) (node (node (lf 3825410057) (lf 1004380791356112904) (lf 3825410057) (lf 3825410057)) (node (lf 106115691307167) (lf 8707655926492527198244) (lf 106115691307167) (lf 106115691307167)) (lf 7852630117) (lf 3408201)) (node (node (lf 15637717129) (lf 122606687060006) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035271) (lf 1044928579018129450) (lf 128107132035271) (lf 128107132035271)) (lf 13429788191944845590572) (lf 3473791))) (node (node (node (lf 11074084997) (lf 9150368770466037219352) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 140752454680636) (lf 131403384971431) (lf 131403384971431)) (lf 64327135043605) (lf 16980598971)) (node (node (lf 113811198828687) (lf 6863008546213539004462) (lf 113811198828687) (lf 113811198828687)) (node (lf 1405189058732695606) (lf 1098953083654209544) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 2056347) (lf 3424537)) (node (node (lf 12550627475) (lf 1071979315988381704) (lf 12550627475) (lf 12550627475)) (node (lf 35738222010417) (lf 6494019617145101828134) (lf 35738222010417) (lf 35738222010417)) (lf 1892455) (lf 3408215)) (node (node (lf 10994736881380318601226) (lf 950363986388828202) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 13893214411) (lf 96761050234928) (lf 13893214411) (lf 13893214411)) (lf 13503516619794991923246) (lf 100066161770526))) (node (node (node (lf 10134560903) (lf 8265069170114444247064) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381430828) (lf 1099008065611399276) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 1728711) (lf 9445872513900345131228)) (node (node (lf 1243039678052057092) (lf 9298276005921082507318) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 855786745484361882) (lf 6272631653468280750094) (lf 855786745484361882) (lf 855786745484361882)) (lf 16980353229) (lf 3326247)) (node (node (lf 6510092319) (lf 1153044109683851278) (lf 6510092319) (lf 6510092319)) (node (lf 11953940561512800755716) (lf 1153012772662378534) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1621361843598311524) (lf 3228009)) (node (node (lf 59926672416805) (lf 950357389721616432) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480331) (lf 1044939574134423608) (lf 15906480331) (lf 15906480331)) (lf 13724936103172250681444) (lf 105564793733166))) (node (node (node (lf 110511187370119) (lf 6863008537417445982238) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550824083) (lf 747672308961034248) (lf 12550824083) (lf 12550824083)) (lf 6510288921) (lf 8658067521)) (node (node (lf 3691241495) (lf 9298167925027583557696) (lf 3691241495) (lf 3691241495)) (node (lf 4362592311) (lf 1152999578522845198) (lf 4362592311) (lf 4362592311)) (lf 876647) (lf 3178809)) (node (node (lf 1324114368627269638) (lf 122606552842276) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13893165191) (lf 792726996664057898) (lf 13893165191) (lf 13893165191)) (lf 7181262891) (lf 3252619)) (node (node (lf 26941189349415) (lf 1099000916437008432) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300559) (lf 1153029265336860732) (lf 114912858300559) (lf 114912858300559)) (lf 7986896951) (lf 109964048269376)))) (node (node (node (node (lf 1138823) (lf 2031736) (lf 1138823) (lf 1138823)) (node (lf 97318524510375) (lf 122608700391484) (lf 97318524510375) (lf 97318524510375)) (node (lf 1008921229322191048) (lf 9003083069142965534782) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1153058410315284712)) (node (node (lf 1679493) (lf 7084333445201925619756) (lf 1679493) (lf 1679493)) (node (lf 105015642841239) (lf 8707655911099364409352) (lf 105015642841239) (lf 105015642841239)) (lf 1810643) (lf 3350935)) (node (node (lf 118757524684948) (lf 1004396184519131144) (lf 118757524684948) (lf 118757524684948)) (node (lf 105015642808479) (lf 1153011673150717988) (lf 105015642808479) (lf 105015642808479)) (lf 7852564517) (lf 3440973)) (node (node (lf 1044931881714614408) (lf 1044957720237375526) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107668906181) (lf 8560145027595900534826) (lf 128107668906181) (lf 128107668906181)) (lf 139104127590605) (lf 102264782405656))) (node (node (node (lf 1613957) (lf 9297978751853001097240) (lf 1613957) (lf 1613957)) (node (lf 105015105872015) (lf 1099000917376532542) (lf 105015105872015) (lf 105015105872015)) (lf 102762974708232082422267924) (lf 2072701)) (node (node (lf 927837191354310794) (lf 105564793733166) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 34638710399027) (lf 8560145008904202862600) (lf 34638710399027) (lf 34638710399027)) (lf 6510321741) (lf 3293473)) (node (node (lf 14765211796) (lf 950352989393338382) (lf 14765211796) (lf 14765211796)) (node (lf 8657575997) (lf 8707628905994274553894) (lf 8657575997) (lf 8657575997)) (lf 7047274535) (lf 3440987)) (node (node (lf 1053944579064430763) (lf 950373881993625642) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13893197963) (lf 1153018270220517424) (lf 13893197963) (lf 13893197963)) (lf 131407076245678) (lf 112160789856286))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (node (lf 11879702701) (lf 1099009165123027054) (lf 11879702701) (lf 11879702701)) (lf 2023647) (lf 1139548161054703836)) (node (node (lf 14295408787) (lf 9298023806540972556346) (lf 14295408787) (lf 14295408787)) (node (lf 1126002723126591642) (lf 6494019603950962294798) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1827023) (lf 3326251)) (node (node (lf 160531650748420) (lf 1004399483859370004) (lf 160531650748420) (lf 160531650748420)) (node (lf 117111478853765) (lf 7674728331454972461094) (lf 117111478853765) (lf 117111478853765)) (lf 1621361843598295112) (lf 3178861)) (node (node (lf 97318390292645) (lf 122607358148656) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832771277) (lf 1062957271447273528) (lf 14832771277) (lf 14832771277)) (lf 139104664576213) (lf 136351119769646))) (node (node (node (lf 13490135177) (lf 7084387480700872769566) (lf 13490135177) (lf 13490135177)) (node (lf 1089973376620322962) (lf 8560036922513145774088) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 15101272277) (lf 70926889590881)) (node (node (lf 12282175639) (lf 112163608428616) (lf 12282175639) (lf 12282175639)) (node (lf 4228341815) (lf 792714902036152340) (lf 4228341815) (lf 4228341815)) (lf 1892581) (lf 3391803)) (node (node (lf 12282290311) (lf 1062965521542905892) (lf 12282290311) (lf 12282290311)) (node (lf 40136939708425) (lf 9445525692740786323498) (lf 40136939708425) (lf 40136939708425)) (lf 15906726059) (lf 3449251)) (node (node (lf 34637904994343) (lf 1044951123972915250) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532717199) (lf 1153035862406725692) (lf 131405532717199) (lf 131405532717199)) (lf 16712130743) (lf 1572928)))) (node (node (node (node (lf 1409359877) (lf 7526983234382605828120) (lf 1409359877) (lf 1409359877)) (node (lf 105015240155303) (lf 129756532932668) (lf 105015240155303) (lf 105015240155303)) (node (lf 123159329734856) (lf 9445831958406169002064) (lf 123159329734856) (lf 123159329734856)) (lf 1153058410180968664)) (node (node (lf 43433863667727) (lf 9150404810258172526636) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107989974220161174) (lf 882780298319167496) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1827027) (lf 3260681)) (node (node (lf 3959676955) (lf 116007603994632) (lf 3959676955) (lf 3959676955)) (node (lf 864796144030826654) (lf 1153011673150750756) (lf 864796144030826654) (lf 864796144030826654)) (lf 15638241477) (lf 3293521)) (node (node (lf 1400875) (lf 1098994318696153126) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 9445615764733333897258) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1135037413930598572) (lf 113259898847256))) (node (node (node (lf 1105927) (lf 9150422813661565763608) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 1098994320709419076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9003002018649834406036) (lf 114852675792889672658419804)) (node (node (lf 3422724115) (lf 136351119769646) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 8560226073697495678984) (lf 33539064487979) (lf 33539064487979)) (lf 8389369933) (lf 3260709)) (node (node (lf 105014032031887) (lf 122605076414478) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953567408) (lf 91263492096038) (lf 12953567408) (lf 12953567408)) (lf 16577798375) (lf 3440993)) (node (node (lf 1417261) (lf 1062965521945559082) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 104457765879864) (lf 59928820162629) (lf 59928820162629)) (lf 16443662515) (lf 138549069316126))) (node (node (node (lf 7305658333200028598407) (lf 6715389548831227346974) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105564995961004) (lf 7674485120582419595272) (lf 105564995961004) (lf 105564995961004)) (lf 2023575) (lf 1720445434587955310)) (node (node (lf 10268876933) (lf 116560715481146) (lf 10268876933) (lf 10268876933)) (node (lf 68723839311917) (lf 8707628892800135020558) (lf 68723839311917) (lf 68723839311917)) (lf 12987084341976316444752) (lf 3211569)) (node (node (lf 1315106069726666756) (lf 1004393987374891044) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1026937276696404100) (lf 8560226090190170095654) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16712016101) (lf 3162479)) (node (node (lf 130303739125925) (lf 1004410480854859824) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906611405) (lf 1099008059235991608) (lf 15906611405) (lf 15906611405)) (lf 16980582645) (lf 123157516910646))) (node (node (node (lf 1171595) (lf 7822284265248361283614) (lf 1171595) (lf 1171595)) (node (lf 16443023509) (lf 765686707470549000) (lf 16443023509) (lf 16443023509)) (lf 15101272265) (lf 141304224751809)) (node (node (lf 12282224791) (lf 9150593980134220103758) (lf 12282224791) (lf 12282224791)) (node (lf 4228309039) (lf 6494019616045590200356) (lf 4228309039) (lf 4228309039)) (lf 1990887) (lf 3277117)) (node (node (lf 11879637157) (lf 1153037514090479652) (lf 11879637157) (lf 11879637157)) (node (lf 57730333745221) (lf 936842186350592042) (lf 57730333745221) (lf 57730333745221)) (lf 16846250155) (lf 3391869)) (node (node (lf 61026184060943) (lf 5570527288) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125265038) (lf 1153051255569743932) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 70926621122665) (lf 136352864600136)))) (node (node (node (node (lf 4630683653) (lf 94568200896536) (lf 4630683653) (lf 4630683653)) (node (lf 131404458762415) (lf 134154579509308) (lf 131404458762415) (lf 131404458762415)) (lf 1728659) (lf 1007731)) (node (node (lf 113810124955787) (lf 116559775957036) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524816023607) (lf 882780298319200264) (lf 66524816023607) (lf 66524816023607)) (lf 2056403) (lf 3293455)) (node (node (lf 1532059) (lf 1004417075240370184) (lf 1532059) (lf 1532059)) (node (lf 35738356260913) (lf 9002947946860493013028) (lf 35738356260913) (lf 35738356260913)) (lf 15906676901) (lf 3473749)) (node (node (lf 10994520702001000833034) (lf 116009885696042) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8560262142083443753096) (lf 9003056036550084984874) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1135037413527748780) (lf 136349643374616))) (node (node (node (lf 4764803079) (lf 9298023787849274884120) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 1062977070374420584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1827033) (lf 139105067245805)) (node (node (lf 7748434236364146507923) (lf 9297996782744185028662) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001528610995) (lf 9445669789237164769288) (lf 138001528610995) (lf 138001528610995)) (lf 1843421) (lf 3211559)) (node (node (lf 999903581552459918) (lf 1004417075643023374) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17181450416) (lf 936839987327369254) (lf 17181450416) (lf 17181450416)) (lf 16577781927) (lf 3260771)) (node (node (lf 33538124898341) (lf 1098994318964588586) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912724082885) (lf 129749620326456) (lf 114912724082885) (lf 114912724082885)) (lf 66528306159701) (lf 123156845821996))) (node (node (node (lf 9740205143286557491204) (lf 6862972508620426952734) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1378164161762451474) (lf 8707529810309797806088) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 5973385289) (lf 1720442135784570942)) (node (node (lf 1745045) (lf 138550948364346) (lf 1745045) (lf 1745045)) (node (lf 1423205656265465900) (lf 882783596854083598) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 1153045214564942032) (lf 3195187)) (node (node (lf 1368103) (lf 1004399484933111844) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 8707908129171172032550) (lf 13893181639) (lf 13893181639)) (lf 1925227) (lf 3424627)) (node (node (lf 15906250925) (lf 1062972119417978928) (lf 15906250925) (lf 15906250925)) (node (lf 61028197556239) (lf 1153025966801928252) (lf 61028197556239) (lf 61028197556239)) (lf 16980549845) (lf 109963645616186))) (node (node (node (lf 10403045515) (lf 9150503881753393463326) (lf 10403045515) (lf 10403045515)) (node (lf 16375906452) (lf 8560054936911655288840) (lf 16375906452) (lf 16375906452)) (lf 14564270233) (lf 141304157634752)) (node (node (lf 31337759301653) (lf 136354475212896) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115691405487) (lf 7674611236765148987428) (lf 106115691405487) (lf 106115691405487)) (lf 7315726437) (lf 3227973)) (node (node (lf 15637815463) (lf 950356289538883622) (lf 15637815463) (lf 15637815463)) (node (lf 99135754527527676485877828) (lf 1153014971685601322) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 68726792478797) (lf 3359103)) (node (node (lf 34637770743823) (lf 116011630624824) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412365) (lf 8560172060188781084734) (lf 53331750412365) (lf 53331750412365)) (lf 113643749955258445950943320) (lf 136353133035596))))))
set_option maxRecDepth 524288 in
private def p21698 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31454681c9157206ec53e8a9905bb01ec2b781b3055a06c401682dd0d0e1af436e8ab31522099c15e8aad191629b40b6801499170794143816502c614cc0208abb045a295a559c5b31566097216ec0c5151a0c9c03d856f03660ab437882dd191318bc2cb4ab385060a14556822314d9108621084271566321e1ea83588d53147c55c81c915411a463b986dc8ca31a4435446498c92124c328405580aa11623b2c7590ec932162c3824719071d44640c7750dad31fe0f280c5151a07cc0f88abb14ae1d5604085ae8e7b13b435f87750e791a3e347875498fb1dcc35e4c7b8d161b023a0c4ed0d1e1d0263bc563034131a62ca8c598ad615b425446e3836e1b8a55fc5690b552ad653e8a8d187207a41468aac923f1af43b986d4923b13ec00a817309f600542f980f905351b8e0d0856303c22ae20d2c6bf032f1dd436540c582ee0312063c2b1154103165508197155a031455e81a5055e031a0d2c1a5123a29f2346c68d0dc5247653681db1532065c5568287018a2af463b8a5d00f606141398ab7152214bc05b825b0dbe1a2435f816503ca081c0d3c1b10aea2aea0d2ca99032e2ab45368287018a2af463b8a5d03f20ac40c28273156e2a4429780b702ca31ec12d4197818a2af40d38aa11572247453e81c30ac629b463b8a5d153206141398ab7152214bc05b8285056e096c36f86e10d121a2c35f86cd02ca065c0d2491d818a2af45368c7703b62a64108802d030a09cc55b8a91050a01ec52e8a91016e14bc48e891f036206b42bc8575055a0b0455d825b0dbe1a2435f8165073e082401b8a57002a02fc22a813907e202ca0d3caa1018a2af42918a6d18ee29740ed8a99123a247c0d38a7d030a09cc55b8a910a5e02dc14282b704b61b7c34486bf0d562ad452b831b0b952ad60628abd03b609cc54882b714da2a641428c7714ba02dc12d86df0d121afc0c28ab70a5e2ad42fe8abf066a172c6344ab5818a2af45368c7714ba2a641398a91016e0a1415b825b054e1b743b986e6834f15bc1088597035e06c4322863f05823162063c2731521031653680c5018e061455b40c783b62a641438aad154214bc063862f0c6a18c455c8abf0a3e0cd42cb855f0ad215bc55d8a7d03fa172c52b80750d561afc34486cb034e0b540d145cb843a095a063ca990bf6140429780c70a8d0cae01a852506a90aa601a852506ad031e54c85fb0a0231dc52e87450d121d443b185cb0b8e108421384eb156600d4292835907660f542c28ab8818b29b463b8a5d1532061455b85010bf614bc0628421084e2acc01a852506ae0dac2a587490d1a1bac15440c594da061455b852f153217ec28085bd18ee297448e8ab5156600d429280c70a960dac1ab8355098210dc239846f06560a9c37386e90d0e1a2435e86a1073e000400380c486570c6c341832a818f1d0c3a286870d121af4350839f0002001c0634ab598ee297400f8341030a2adc2978a990bf6140463e86870d7a059415486e90d121bf43b18349156a172a154c2a915312ad60ed862f156a2ae431a8aa0956b147c2cb85690ade2ad263ec5010e86151a062cc23018931e63b986c88553308c1544c7783b62a6463c8ab90a3e05dc0c2827104ee29b455b8aa115222af429782850a0216cc63b862f0b2e15a42b78abb14fa07f415b816504ba31ee35f87750dbd31e6138827715422a4455e86350a0e31de2d98a9902ee06145368ab7050a17ec2e387610d0e1af436e839f18eb001c12f4c7388e231be26284368dff1d9c37f481d842206b20cbc1f9155a07940ed800504ae0c6c19a8a99157e17f40cb839f03371af434386e7054d065e0ed819b00e600b404984c907660a046388a91103a065c55c481d923a0f54559827104e6297421c8c2302162af4213881c832f13fc2b181970b121d3c3a887530d0e1a2434586c90e8a1ad40d281a1000601d40f28a5718de29b461c81f9155a14bc2a3815314c2076c12b8335153217f455f4c71850a2a62637c1e5009e05d429e8abb02a607b45308177151931b63b386b498d715e404381b298d31aac52b4c6794ae2aec0408c658aea06c22cfc4b908de136a2cdc59b09e2167a355c04103f6059a058c7810d5502be057800f0161318e3fa87fd07fa2002195caa1157e0cac54c4c61807a317e29781668fcf1e4c3f381430f5931760c9818b0a32157262dc43f087a047462cc0870951315e2db85150bc1315629e85690b6130e65368a8d03ce29f255acc3903fa2aec1b98ab4987329f41b98a7a93af046409d438f899e30e21c2c38f070a11624eac9d713aa1162629c2bd04de13e40da4c518aee06c2627c31712d131362b985a898970b3c624c62b0c5213ea1cfc52f02d10e661cf84410731311e2188c458a420d622b9c5730ae212a2621c47f0221310608d811d002930fe23f8112987b1cd42a7c7790e3515362a784e30a990ee61d183b898770ebc1fc4407899e0d7c1d3840707e530e61af83f6986f189c32745af8aea06d22d6c5af09ea16b2164c481022504560d681b1023e15dc2bc84a882170454222810a858f0b2425382c6986b14a42b285a6986708cc0ba4c318a2a1572617c58b0b1e13ea616c58d0b2213ea615c125027930a623682a10c01309e3f8880b028e1ed2612c1190279308e52e81031531308603c807d0951307e10082b10341) (ReplayFast.packedGroup 6 0x32606880c90029308e2668c2298e30d7c1ce4c678ef21dda632c4bf0cf61372383c7790e0d1c763b7871c86170c2c07b8c2a983f186c3338c1f0cb231763bb8c478ef21e0a611c479184530e6077810e986717342e984fa984712f433a84dc983f199c55ec61b0c71167e266859e957700840a944c188e2131421a434d89820d3421a4ab980f6089c63246bd8d7a1dcc3494ab78aea16aa55ac5130b312ab60158014952315bc03d81d903652a3664086b28e030a1c299870094fb0214254481d80f62072536c00901251b7628d864a8d6b1b7435a4a5d8aea06ba52bc565040601d40d146df8a7a16aa365c04103f61b2c0b384e309ce054436f889a8d971af435f87730eea1ac4365815109ca226a452c0a9009a116237bc7590ded226e03a81fb0345223e25c84368ecf17bc3a3c47d0ab6184a380c20702c91b0604086c08dc7132c32546df98f21ac2364c7310e011b0610981b08d5331f4358468b878e0f5c2544689899604ba30bc427069104a60f580750251172636685078ece1ad40a8426b89ea13e40ba801104dd07a62b28c1e834f003c009817509ee09ba0cec50f02a1055e2b08586825306e40cf40c78a0a055a062c033188d026e0ac80c7034e29f4062809b033a07a455a812881372a8454c86a9018a2a341938247034e29f40628a8d15320c9c04d8aad0562031c2b18ab90a3e157c35486d70d121bcc64482da8137026c0d38a7d018e159455d853d0abe08c42d540c7813605ec55b868b0a522aec55085c9018e2ab4135828d055a07a4283460f8c1e110c30b468b9542026c0bd8ab715321aa40628a8d064e17241398abd0a0217ec0638aad051a07a412385470db21a1e3b3874684d7026c14682310a7a05d4008889504dd07a604d81a714fa03141358a8c818f069c53e80c5151a07a406385068b93069c53e8a91056e04a4283c0c5151a2a6419381a714fa1aa40d084eb991e1b2216ec5690b2d04a60ae815b0136069c53e86a9018a2a340f681eb1576295c29e804f1132312c093c129024e0052135c1ed03d62aec52b81ef8a7a013c619409b834e031461c8a6d14fa1aa454c826b01362a4414281650d7e1a2436586df15420adc64984eb0341026e1358a99034e031461c8a6d14fa026c556828702ca1afc34486cb03de031c37141ef834e29f453680c5187209ac54c809b155a0a1c0b286bf0d121b2c35e86870de22a3419181930a321aa40638aa1034231dc16d855f19122ae204dc0c515322a340f7826b034e031461c8a6d14fa1aa45508273157a026c55c85630c6a141c2e4409b818a064c28c82dd0a6a15a40ac85970d3a1664263809b0d16192a34ec62309f51a2e0c98535192a19dc2d48235080e317204dc159018a064c16e85190ad21aa40d38c390a6a09ac5368a7d111e13ec11a826904ca295c03a80410d561b0418985a90d1604c41ed869d01350b7655d80c5151a069c61c8a9905ba1aa453e8a6d04d61594370cc8f0b931af4364842182ce00140d142dd818a07bc546426b82b2056c550826b018a29b42738a99034e30e453e86a9151a0c9c16e81a3000a32440b142dd818a2a3454c832704d629b40d38c390d921b2c34386890dce1afc1528163000a1b845488271184509ae06281930a3229b42998abb0a4e139c2718a99034e30e43548a8d050a2a441398aa1157a0c9c210826b09f615a416e8ab88a0f1a1c37882de8843069c0628c391532064c28c84e309ce13a453685331576141c52e828515222a841398abd08420ab41438aad050229f4354826f09f2172434386c9034601d452b82351929224e263864a8b93031454c81930a3229b41428a91154209cc55e82810de21722210c0c5151a0c9c0d38a7d0d52068436486870de21d8416d88930ad210822e4c0c5151a0c9c35482d905be0ab431a826f157213e46444421991210842e446e1834e031461c8a6d14fa1aa427384e903461b2c36686890d162a6435f86e1050a31d40b1489589f216aa449c6351571141e1388c711521069e0628a8d1532069c0f7c3271541069e03d81a7155a07bc536822302b21aa40628a8d035a06c42ba8abb1136224c17e81f703ea295a0f7c1a7155a056454c86a9018a2a340f7828515220af41398aa118fe2af403d81b30abe15bc55c850705bb18d464241ef80f6069c5568a990d52031454681ef03ca08a452b8c91191907be0d38aad02b21aa40628a8d035a06c42ba8abb03e6223c17e888a834f056454c80c5151a326434386bd034e29b40f78287191605940b185330082319a0d3c2dd00f6056435480c5151a2254452816b034d2296449816b11290b760bd8ab705c205740ac8a990d5203141418a9104e62a8455e85fb05ba2ae431a889b1146229433b833883eb089402781b109ea05d20d3c1f5034d326603d86d50d5203145468c990aea2aec0fa824699331bc40ac86a903660ab416c8aa0992f0ab416c4c958a6a16aa649c28504b932360f28c8b00822ab4646816699231af4647c7730daa0912559c51f0b2d1b763b386f4827304e405446a9818a2a3435481b7018a2a3455081bb039229f455c807b0ade06cc0d882ad03ca2acc55e827704e6297454c8a91064e02dc6478a6d04462ab4141825b0dba1a1c36a824a991f0794142825b0dbe1a2435f8c8b02ca2ab4646c53304562aea559c1b71542)) (q (ReplayFast.packedGroup 6 0xc626c9c34308551c863908abc9b231c6c6654d8f8c36341432c4d8d8f3e362e3da8145101536261658c51058d361e0ec8c8a9b0b11842e184b51a69360e253812e898330a46628c46832f065c36b40dd869e03742604d818d1e1622445c2f905f6222a3bfc77f0e6535fe2e186009afb14e40ba4d7b801601c20fac08103e935e62898648956715bc5594d778c420bcc32c4d7580f606c26b9c0590731148e29185e09ae30db43014d6f8aa61a722abc5570c1d35b6222844305fa32022acc5550ab213ea6b5c56909f535a612983389acf0a4c0bb827a9acb156c30a4d6382a6358638186ba9abf11ec6ad4d5d8a3a0d52091c123013e04ea6adc4bf19e9196e25983b90cb610a266ac42919aa17fa6acc0e71996355e2f48d5588761e126a9c02f086935461af83f08c8f30bc34e864686a700bc1a94d4f805e345e2908356828312b422e84030686345a051c141013b027405180149a03132c68086889a9b13246a5cc41025d35262ab84fa8a4b14941ac4d4781d6275a6a2c48f025d315e13c8c5704fd350e22b81129a8300bc1ac4d3f86be104a69ec5690b3134ee024818c9a73106c2548435005e0f1468f4d3788de337269acaad085934ce01783549a631c8431b4d2f814a275a696c077012534ae01480709a4b047c3138d249a5301140384d278f0a039421d4d258c9a192c254851b0ada1662691c3d1012533ce2de8cf2877b15f41de4d21873617c622986148b7717c413285ba9a3f30840494d1d8ac213fc2a485890e7e1d12068c0d1198a30a2686c02500e103ce0798d0c9a37008c049800f00e10fbe2b983ef076133e61508cf89a330d7c1f94cbd81160052622c47d08aa115c1ca8c450c2530f628d85968eb70ea4254471f81f21d6a388cc3d0851196e388871e87c70f8c65e865a9a2f10ac2a7873509ad345606f85e09a2703c400a4d118bc6186c32c4d0f827604941884d0d84c602fa627c3a707e12a360a98a8d04992aee256866f0b86135c61e842c903b03c405f478188720cac13f47798c4219623bac51706a91dce0b5829a8edf09c40bd82988edb0984149476382d60a4a3afc55b07311d76012802908691d6e07980148eb3134462747578a222aea0abc4ff02ad1d460e8881c885f1064217442d883210b2214c41908511d363ba87628dfb1dd437e46f38eea1bca350c7750d411ace3ba86b28e7f1dd43a847118eba1c422dac76f0b6910ee3b7843a8e771dbc3b647298ef21ca2386c7790e191cae3c0872a8da71e0436946f98df21d6a398c6f90e991c0e37c87028e2f1cc438b46af8e621aba34fc7310d3d1a6639886988dd71d6437546a38eb21a8a396c7730e591cbe3b987568b6b1d7c2da44ed8e7e13b2396c73b09d9122e397848a8e571cac24547298e5a122a21dc72908751c9e393843a99fb0464075813c985317946144cbb890233f2260c41b098130ee2668cba93af13444eb4a61899e30ea2ddc41d0b7502fe20f80be89bf133426f44db899a136a26cc4cd09b110e620d8438886b106c21a43f3899e0fca270c4cd09c10fd626783f487e3133c1f843f7899e0fda1fcc4cf07f1026e04d8a609a1703bc164413b89a204ea09ec4d102791ce623b87389a1312fc26ec4cd08ee13720a0c4d1028130962688c24886f11cc262841b01be10da683c493025d176e1b08458886f176c21b413f89a204fa682ccc50c011dde258861b0bc61dda145c0e505153376262841b01be33723bec457021d1ce62668d048e271df439c87128e431c843be470786ba0ee41c087070e19341625d840d09b51dde232866f0eee18e234ec6250d39340e24a8d01894e193a384c76f0e111dfe3c0877f0cb133fe2f785d70c21311e31082ef0bd21962377cc470ddd33f62f7861499f7175c3074cef899a33ba67cc5e50c09329623a8ca4885710642154cf789a233be25e8cee99eb133426e438386ba0e0a652c5df194933ce20c80c108591c8639c872099e31334677c47b09b933b631385d70c950d3620d834c99d7111422b861099d317743274c2b89a230aa652c41b098632923bbc601052b0a543bb4aad99aa1802070c0cd1559033e07080ce99cf16f43244ce5874e12a2660c41b098a037c66042958ef21daa149c29308ae0a52671c0d501de338623a810e99bf10642e1842c99bb177c21b430b89a20c2a66dc47b19b303bc6594cd784c209f266ac54f0ed5334e2f18c1e98e7106c6394cd188fe043a667c7790ddd333620c83430851332e30d80d09993008c0494c9d897e046426880eb08f6275c64e812e98eb131463a4cc7823e1a22662cc850ed1330e1ae87258f021c9421d4c6f883631ba660c475086d32fe0698688997b1e1c38ac75d0e2932ee33c84bd09b932e617e83369937046464d4cb781a6042a65acc21002932ce069810e9963188c3254caf89a20c04615488f8836223a372c76f0dc91a9e3b786a6995b17b42f584fa819f033c00a4cab8996189c3254ca9883610da653c5130b2d10ce20d8432994b035421b4ca38c3a0b4c31c4ca184c20b2a64fc481021d32760898077008a032264dc4d1060a03dc09e4c99890230e2647c4bf025d1c6e623871a991b03a4076801498cb133423c8c64991715bc0d84c898e6632163c0877e9903098414b4c7f8bd20b9c32c4c7781a604ba63ac0d5025d03462f482f90cb1) (q (ReplayFast.packedGroup 6 0x133c0ab89cf03c6266c15880c50d6231f463c81e913c616b40f281a1033e139c002807502ce24d41198980818b11342278451087e1d5c0a7819d13aa00744f383d5018a253a0abc1a5036e133c268823b049e194c35886bb18fa31e434787310dc2055c0f48a57015e24ea0abc50b036e13344d286f3136a14a40ab85470c5e18cc2fa867d13891bce0bf89a10e0225f2370c1b70d9a07a40ef89b88ca706dc3ab814f02a2006400e85050a1e142c37081df0b9324944aa8a49146a10c41c842df84a206dc4d281df1372142c2b081510d761a3c2c384cd0c5e18cc34089c4847706940db84cf05be172411d89b50a0a05443588c7d0b5a088449881e504361bcc4be423b836e194c04a86cb03fe25b410d81df0476158c4c94653899e134432981df1286088405746e183be28fa366c1df1431194e0db857d0ac625b40f2821b044208ea2e4c1b7099e13444de8a41143a077c28282b1148a05442b186b118f206840f281ff015e251216fc1a5036e0b7c4de8a1d03be0ac452285630a1605443588c791b9605fc4ca42df899e093c2d6423b8476250c49d892d0a160ac42e48dca847701d436581a313261b342858506834b056416f86530eb206944b9823b046e09040f144eb91d6199447142378a6a133c2b485a8834b1d640f2895b036e15940d2831b04a2259c4af823712d237ec18d856503ca08bc4ab85330dc108de0f284eb03d106963ac81a5046e08ee127895e846f168426784d1048208ec11b8077009e02aa4b0c10700b506963ac81e512b606dc26881a512be32444b38e07055a0adc189828d12c132460db895b0eb206940f289570a66257c0db84d112ce381c1568e0506260a046488164834b085c0d2853312ad381e4ad8565036e068463c86d512ce091c702c32712c51d6670384cf0eb216b44b9475992ce256c26784d1015e24ac3ac82031c0a0c543e282b112d1381e18d825512b606dc26784d112be25b44b9856503da02bc6fdc92b00ea37aa62fc53302cd25b626785ac923f381418a465382b20b7c329891e8eb3126c24c84d10eb20c5c166842f89a210ba48fc96d12b6126c24c844f099a1344246843f025e317c48f82ce98bf259c4b6849b089e1334268848d087e04bc3c782b712c2247e13a896312ea184c436c5fb1b19194e0698dfa834b085c10f821d12ae25cc49586ab034a295a16fc159036e07640e8896712e2257c48f81ab0ca60cb40ec896d03a2257c0d581e5036e0b7a379c04118bd0b7e4b882470db21a1c27f896709321334246886d0a8e17d416f89790c9a18cc334890085bf091c36b86f3099a19f431782de90db133c29385290b5225ca329c1e509a2381c4ab8227044625cc4b4831f0ca6091c4bc86d70de6383416d82f505de05ac4364e0d899a18bc31a89750c1219f2703c4cf1c0e24ac70589730a6a16a2705c5331bc9381e0f2807b099e1344114822d12d225cc18f8533048e1b6463d8167006e02aa48fc1d112be01ec0db84cf09a2381c70489731c16255c0f985331bca24ac0598037123d37960208de49c1738244b981d112be37d4705892a9c0f07447038df5125616c44b9895f1c1707dc3e645b1899e16c2703c1d1036e133c2688e0712ae25b46f3895e8b6315d429e85b09c13133c2ba85350b61381e057892a9c0b126c24c8261059d380e0b38e018a9237fe39886c69bfb01140554dfb893612340974df984e204ba6fbca45132608c41468d949bd737ac1224df5899e1344040804f016537ce240861490b30bcc17d88589be3020411281b09bdf00640a94ded8aca07b41248deb832e068a6f3c0411bcd37a611681b09bcf14bc6f2c1f1123f092448f81669bc7138c27385889bc301746efc7030d3537762b485949a23198c68843918722145c0148356871311541c4810c9bb701ec0da4dd98052145c1c883549baf15bc28f81d70b31375610a81b09ba7035421a4dd18a3a1484324465b8806196a6e7c5751ae9373613f80bb04dd372e0fc81a096472e840df8b229b930f44209478f8fc61e3c0a287a894bb085452e4dc780d6019400a4dc5897211bc67a47798bc61de26e1c4af09ad027e052809f0029370626287709b7f124c24a82cc998b198c30d8601198a195a1a6c415082611c41a64dbd88e20e726a9c02b1aa536c62628c251b62046422280f5027e10d403b802f002918e630e86389b7701dc0564db98a921cc435d4db782321324097470986020cf232dc34306ba12b432d83b90e1e1c34384873506fe17dc26b4db58c421dfa6c1c4cb1b06192a6d9c44508aa0e6a6d8c12101e204f26d7cd61068d2076090881c9b5b132c6d5c119025d36a62a4805d1b4f1a643a543e187d6104a1d1c3a307c136960d482c69b47189c1654d1381ea344a420c46108d221026d0c663102135c630d80d0975b13e42cc4771823e04ba391c5830c751a960dc81c7038a2e22328c1bf03822eb2217c42f0ca20bec17988668ca3217417a88a6885f0bdc17782f910bd0dc620c842f0e321c8c2a787250ca21dac08483710c0500ce01983588cbb19746628604885f10642178da102121a9432887250ee235c26d0c36f06f61c943b486029913197464484d69b3f0fcc11a83f09b3b072c35a4d798a2a35e26cdc1bf0d6936660dc87569b2f06fc0e28b6e8d6b054435a82de8eff1dfc26b4d9589a2) (ReplayFast.packedGroup 6 0x21de22784cd087e21da454c44f099a10fc32088a885cb282c19289fa82af0c6c22784510642282c0ab877305c90c86190832913f922d627e85110a1e142c51c8a49005e321a455c07b0359196e268821102ee16d62da831688d311a432d48a98c261a0a43bc683034a184a439c6990d7121be27a859890d71264246864f10cf133434048658cda240242fc303066d21765178635145507a642e832d03d121764e7833113f51d66024804504711c0604480148de721dc1a1887285cb1344172818f05ca134443486e185ea22ea366c563034518ce26684d1116a21940a288288b6b113c228829b053210c40d441578b6a18cc17981568d531aa410481fd12611aa6496820312f918ce31985b585d616d2319c4d102ae0bec437415789a2055c2d886328cab199445846538ac21622319c5c910c20b9c42e45c985da0be445445b589a20b8c176885e8b63126c24c8ca08b4700e402e41ff83fe24c410589bc83ff08040ff894489171aa40cf443189a20af418a431f8a1e16cc2e342e589a208de17682e705c6219a0d2c4cd0c821a020c7c2f905de21ba0abc4d111560bd443040c589a2087418a40b3844a37d2019c03d18bd000e0db80c5000600cc0d28019029e1ac463e86b30dae056463c80b30492079402c824102ae16c4704818e845f00f40b44157836e03140018033034a00640a786b30dae2874196824c82531264266848d0d021a0c2eb864e8167016412081b703c60b9421880b3025208dc0c7412989a228744ca803d02c6059c14084e703420ab41588a2d06260c6c12240b3899e13440948077009e02cc119822f048a287418f8a2c825313440ab8a1d128a04a412282ad056e0ac418d89f5145a0a341894431899e26944de8237136a31844be8c55046226a418f824485cb133c26881e5015e122a019c003018a09040d28159099e134401981e305ca07942458077086202cc487804f03ce242a245c1e5099e122c62a85a31262079c49645a383d607c44be448b937a07ac4a242e5836e0b944de8a1d124e10c44a28075065a09146f586d909ca141a218c4cf09a210c2172c4cf09a208dc17289b51242122c2188940891708dc3658157131d10c603b8dfc885f133c2668dc885cb14140a8819d8d661b5c12441578ad2133c29e85a88067076400180c5034a06dc03d80330d661b5c1728157033a09341938a06833b07944b6415783ca133c2688a1d123616c44c381f11276011405940338eae053c0a8819d003a1414285815680070694062800300650ba626784d1015d000e00181b705d207940f981f7049a10bc49d8327126d10be6fa832d130d0ba600182e5836e0922019c1a50066031216fc565034500ce00181b700650ad626784cd07a2103a159c5050a5236e40a840338066092211dc5290a9100ce26784d103ca07b40f981f712fa24c402780770165000e0db86d90daa31b463c8757029e05440018019003a13f427285050a1e142c0ab81d9006607b40d14033935a252c4e083d5086200ca0abc5c9147d031606281d102ad067e020820918bd055e0d280c50ca61ac463c8157036e08ec15a82df033e1b2c159893d044228b2159c21f043a25120cfc1e5033e0aca16fc9a9043e26f20cfc1b700ea068c0cf8563055a1b3415b81df13e637dc51542b583ca194c3588c7918fa06dc16f856514ae068c0028c5f05670acc10e821712590ace49e8219131108ee0d280c50ca61ac463c8157036e133c268823b135225b45168a57015e24f211dc1a50ca61aec34786b118f2133c26881a906360cd4057823b0b5a29444de8a1d03be291428586331b3508ee0db82b30aca295c4a3893b03be250c285823a856706dc4d289c503be26e42858561047506a6268891f062d03160ab81a502b206dc26784d113a606a40f1899b018a1ac463e8c7905660ad44f18a57126a01dc059804f006e26040fe8c5e856b133c2688c5513021b2c057893485670acc4f18231046a26043658934856707942b28a57034624d4002822f18be26020d4c15713a606940db81d913be142c0a886b118fa06a40f28229044608ac49a898113c6010462f423b8c66161a0d4c9df0a16054435b86f713a6273c26881a905020c5c18c831b192d06a64e781a903d30ca44e541a993be142c0a886b70dee1bac4e78c971bb613c427c89cb054a0a9c2fa86b50c5e18d44f381030bc2037c4a74157834a05640db849b093213441708157055a0b3416581a904c207444e781d913be142c0a886b70dee07a411d885d05da0cdc454423b939e08ec17282d884770b8426882e7066e21820f4c1e913960a1c4c08df50b6224d410589e283d3133c26881e910d616944f18e090b6206320f4c2e905b1055e0ab81d102ae06940db89cf03b2277c28581510d621adc63e86eb03d208ec4c082b3050e272a159c1e502ca058c299804113c608b449a423b939e06dc0ec89df0a1605443588c7d0d6e1bac0f486bb0d1e133c2688227044a278c49a816b04760acc17a82ef10d50ace1ef8905139e06dc15a82af0566158432a85a30e5a16242c384b70c6a16d4245423b89a204cc43841e980f606d42d784f513c607a44c0823b02de10ba11dc2e1089e11440ba8281052e272c131831d054a0054011802b122604144a741e9899e1344299820702ce00dc02080b31269055e0d28159036e)))) (q (q (ReplayFast.packedGroup 6 0x42c08e880908ca12bc011886b01a60ecc3ec80930fca178c4a782f90c42019c3bf896388061fd24afc5bd1981255e4ab87b292b711c466e42bb83320aea4abc809028a1e724aac4031011253e0468d4a8017002400580a892970c243b6494788da0a8c3024945960e19445b5494381a624da4a0cae3159606fc56b40bf81d202fa3bec4430ef90cc6076805682af0d8c0ab432d865a0ca41988bae865b2eac1968bc4927f0d8c02b4355904a131423a8354927b047408d80d30216008c49e44ed883212cc39440638d1a13b2030c0610002018a3b3c4610ecd24f60498159127709fc13c85b704dd02860508a60926b03b4033810c86ab24d42908d5306a924de037810a926b035463743bd877a3402490c2e305a62482498c30d185524b607086889257178c1768c1e924f170c23085e305da248468883291a09249606f812e9243178c25985c3183d247e23b840b09b523de25b834311ed246e25f846f01be32a23cdc0f7061e309207ac4b31b2502e607a80b900291e263c481470f35244e2f18cc4831f0b9c0c745c985f61722078c0f102750e2622083888ca306e4328490f88da33e2482c66b12091e5e25687968d97186c365490b8aea3752420c46d10811d262378748920f11ec61d49058c420b8c32cc5e30cb11e8e130815d02b61e8a47bc5c3155a10a21f7c4a901060fba471c27f04f216dc2f04125824a134431384c7095122de092813a916b19e46e248b38cee22a62eb8648913b2e6c5d881bb17d522460698c98911b0564049488b8f06319c31b4825898a209225cc303047910ce23784b908651d9e2e1876690d7034c3b84867894e193242ecdb3187d216e33b85d70c92077c19f4859894e1b8a42bc2c109512156313864c908f047c31384a8904b11d46e947e7830a09ea3e8c4c508691efe24682ce8f73056412a81948f470a4c0b78171024e3124165479788ba135a3b3c4b51a6210b23a4c4b908691b2e3338c7e8d53154c6a445718a6a15c427d465b88ca2aea319c0810aea37a2062c451087e32cc0628633000613343df8003028a1e2a319c00309a21e8a062c0b3018a0c5409485b5891a0cda094c5b5025226940e2895a825306ec09445b5939e257c0df899a891b01ec6c382ff15210cbe004800f01250c564828315038a072c4ef431592be07244b842e9805e147464342e5862a05ac14c42b585aa1e3a105c9c5037e289a059c0b3018b03143f741ff8cd2238a0d2c2f505f21f42059c2530166069417484cf0b5a07fc3e641a985621f120d2c1a50166000c10581a905d2251c15a82e5127e13544b689450312251c49b84cf089e133421f89410c2a17f445985a511ed0b96174896d128a251c267844f099a10fc209818302fa06241e8892b0d521854365832f11210ad61748947126e133c24c844d099a1144246843f120e044c08382b509aa24fc4b68945082a104c1e883cd0c9a0e6c172817f0d510ad626784cd104a211c2d2896d1289082e174893c834b0ad404a80b3089e10fc3e681a512da082c10186a9134227140bb895b0b6a05fc30a45b5818a1334268817f136a14a42fe85050a8e1d2437585b19b160aaa105c9bd143a07ec0df820a834b02cc0d481a5135106a60598335035110c6458832f8cd222da172c8b9099a195215ac0b3018a000c3de82b5066a1ee404a84cf089e10fc4b682e504061aa44d089c502fe18544da85fd0b4a2272172c9bd03f626540bf8a0714a2133c22784d1087e290430a85fd113a025c42d42b5816626a400187b9034b133c10185ad145902ce00181a50165082e4b98177132902ce05980c50006126c24c848d025e037c03d81ad059609c413a820b141628ac4b4885d116a3672105c0b3091a126c0978499000601ec0d682cb04e209d432782e91b9e034c26882b5065e0b9449d820b14390cbe2688943148a082e105832182661e92172c1cb125625cc4ba820b0c6a18ca15ac00309a20ad442a888b05ea16c444642b58006134417d82b50b62216215ac4d110aa0bdc42b41a58ade35d2059c4cf089a1144268848d0166060c0bb80af00ae0ad46ca81a50ee10ad6059865b05fa1d42059c4d1016616d405984cf089a113c22884d1087e0cd40578751056a0af430a82790312015c0d240b3889e10fc0bf80b3066a185415ac0030932123403d87511b0e06c415e864d09e213e413c8d1504f502ce0be80b308621d9c0d2827883d3293451381cb12f1069603d80e0818b0c6c19781a505ca1e5c19781e9018a0c6c266845109a210fc435886704fe09ec454802b04c21a0c0c4817f0a26156c089890b056a084410e8cdd190e0c84509891b141e0dd43f343218652260c4b18937121e2682172c32105c9242e24d849909a20c5c166887780f6361a3cbc32f03d20c6c0c2879710ee21aa3cbc32f063606923b3c44d08a2134402b833302de0c5a365c6cb134a070450c46cb837e072c4dc4333889a11440abc16d00ad04a60dc8966818b134418d815706260c5426784cd08a210fc0b5890b03d2031410f832f02521a0434181a511521d9c0c28189082a044c19989fb1276287448d8a1307ba041c3cb4333899a1344194878f126e260c4d0896305a21b2a197c333065e0ca4504433393f60ccc513490f837e1b2a0d2c1a50251242e268831b02ae0c5410881e8920b28644e781c712cd) (ReplayFast.packedGroup 6 0x287c4f281c9148d263e0a187ee931306e458b49878bca0a7c300498384fe146c47148cb83561fb23dfc2f505da232a0d5c3b303561efc25f8cdb01a621ac49e8c8e930305d41b2853d07f125f60118065188125b62308d3491af01dc3b3489983a6166a3b3c045015106ae0d5876711321efa461c7c903321f7a292c0350a49226644c84bf099a204461d8679087a11dc1d9835104aa094c692833b0ea21fd440387e50f9a1f041a18199172d20d61a1883486a337441a848999022222e33c833e877b03042de83bc909301ec0d9482d9b9a09ea40fc07701511ee627884f30c591bc6262843918e61bc4699476783561d9c2378c3b10211e3609584a88f031484699476781be1d9a3bdc4f317591dd62b781b28caf25f432b4767898a06ac1d9880d0bbe1e0238dc443088a0a6230cc67d067d0e2e1c587748b2b094c19b41ab83561ee21dac255067d0b6636486b902a906ae06f80c1113206ac15680df063625b42ca80c1096e186441641ab81be25d416c80df0b2a030406680db096e1d9c2be80890bea09540ac83370e36078c13d84f109ea06ac629828d002a062c0c680690ab90b6606f89750182037c3bd831b0b2a0ed4156861905b2222a3bdc61b103d186617e8cb904c2359a1dac4b7076a170c44f878d11ad16562fa862f01be09dc13a80db12e616f418d80c1096e0ecc4b685950c3202243bd82ad1302222c416c2d9109220b46c88cde85b30a8416c88c293030bf465c81d1058d222e2f18d85109235c4461477b896e095438dc61b12da0cdc3bd82e111161c6c42448998bc63614403477b866e078c18181b48c330ecc1da811f0a620b1c16782fd0c32222c40f43b5896e186c3b385831132045c1da47678c361d9c46b82f50ef5207e424881f0b061d9a1b1c36300d20e6a3dcc7bf0f7209fc0ac827f005a12fc097811d0766024a3bdc61b0ef50ed617a83b5113d25d62e1880692e713c427c85e092db118423688488f731efc25f85f50f7218bc097811d02360ecc2ca877112e618bc09883b30bea0954129809312da002401680230152238c62b8279032213cc137828d12e925f6081810714bd25d63e0858312821f9416a813317b925ce2fa862f066e12fc097811d02360ecc3b884d711c6315c13c818d09e60a34137497183ba166a4b6c07b0a6206cc01684f111c5259e0e88530911f14846a045958b2a25523dcc7bf08de223c3a485210b3e13141d9812f1aa634cc08e838d07161ee4049488b81a21f623dfc31b02811dee4458d108ed7077c2cd46f5887e12a2378c51b0a3a10e22cac4f309f2165232bcaf302022a6a2ffc363073916062b781ae8aff09d43df82ca8a6301ec04942d98c36178c25b80e308da10642e18cdf0ece1c642a7871d0b02160c2bf8c850e4a1dac3bd8d110cae14c42ff8abd05f60b6437a86f10d0e1cbc2a4835d0b4d1c6e688871b19bd255628d85e0921f2e345b781c5160523e61b383f891ef1314254478d85ea1e32478caef02022a22462c8c503290ed61da87831a21231669d8070911b046c079478d9a22186c62e878c8ef30bd43bc478d85aa1c8a302cbef173a070c60944698f4e05143c6414188d205043f780d3076617d46d6867d01d6275c65b833f004601dc12a8092828311a40a087ee89af00b44464141993618140a0884d118a23c423682a109ae030464d88c501be036c47c84b31b261c6464280b90602311c46c44d7993623142f281191b5a240447b88f9098a04ba0a0c4d70282259a26bc14102322554097414189ae03040a087f489af11942578dad0fea135c2e188108c0b243c426860511f218de06f84c51b55181664d88c50bca0394150846d076612cc31b80c101b602e418088d9188e1e0c3c2854f0e761a9c215860502120d042a280591b661ee4489cd2d13ad18de64d88c5096636b448085c318521da43b58c8518ce24042fa867d0c36344431b82e105ee160c19e88b104a22282487c90f12ce243c48985bd18e6201a487c4af12da036c4ad85e5018211943ce82a101ca02e417083010fca1884623877f0f061e141fd854f0e761a9c215890f02120d042a28d728173046405c8c2492db244c2e18dad1021244e489896992aa25a205cc13f00ee02e24b4c119025e259e06f880692ab1314403491388ca12bc4898dad0182255421649139022119425789130182337c4aac54f0ed625544adcc9b0fb1244e2328119025e12444ad8dc307fe0fec2328c9b0f3a1f6440082a11aa21684489495b99361cdc39d87d912ab30a43ce4937873634fc1cc446988d21fba388c95b05d20e62234c46912ae1ecc31783b30bea034c085877d0e2203bc6718cd908b611fc6b68353126e0b8433e841712ce23e44788955068630424b3c4b70fca1fd430e85e312cd24de19b817d05351c46069810b004612dc1d98711118a13b466588f90f0611842e1854f08520d0c49b88f089db034c4b443b598ce153c25b84610b8610a41da84ec8e23034c085802307661c444b488068e23119425b85c309ae250c3fa44d788060d0c38884d692d311d41aa8c75126a31024a7c3f507f20d7c20b47818f0232a21dac3b50c6d1e06238878088d320444ab894f08d220224b3c4030efd11a667183b301a632fc66c810b094a110423f8023082e1fd4620880708d201141f98800929f1ecc26580d3197e)) (q (ReplayFast.packedGroup 6 0x244e6638dad06311c1e08c8913005604ba34fc3430e0d04de25f84de813307ec02086ab01321a7c362407f826e01fc50eca1d015d22c6457866d11610e2e1e6838a99f3145c6994ced8bf60df42a64ce9820a005c02f4ce58a5215243a18c7d03fa318266fc52f0a9237fc355472f8e5e169a66ec2ad04dd185e63e874b0d3608bc2a582a100bd097e297837b0a123804630401f803e185a05bc0b704bd336629780411c05335e381869b00bd1f563ea8744805300a46ae4cd58a96369c02f4cd392361532312c59b0b32132c3128c20938308644e04ccf88fa3482665c47d0bde35921a4c511069235843ab4cc59a2611621f1c5a507c51c4e26280d51b551bc62e185e31b1d177e4e489c7050a25fa2ddc6230b7510e626585df01be10e437883d50c9118ee389863a997312f46764cb58cf2137a659c5d70c921b8c5ec8d6f0c1d32a605c8db081b7046418080da8ce7140c33944e989d205a2210c5330aca07f4210489b98fa31e435584e7113532960b38dff0a8d197617585a50cd6178c32e4ca397f22e340fe8b468663133c2648330962b12d42e18cd2819703a40658c9e960b31ac2b78a7d036525b6259896c81af203c3d980d710211fa60d587e88107020c056440189de100257dc9731879234607488d087cb15cc1f283b08ca32bec352865116d12bee5828b15037a2bea2bfc57f198d3286180830504dd2fce65085fd0bf22fca650cbfb0bf62fd264bc0170a020dec21383491236152a648c1f30b4d227e2c1889e81b712fc06d4c8d85fe35a2493c4bb124d321e05c8dac98ff0c0419d46ef8cee33ea2bfc11f0cee189c49a857f19550aee17982bb0dde35da06dc12f0173036c05c461d860e0cda15dc61d05aa0aea639c6a9031931be3ad84fa98bb19fc6af4c5798a602340448c8c98ab03ac629c0d3193d30a6313811f185130fe08c868a8a6f192c30786110a6e1a72033c0ed00ce30fa1c1c107070530a6345893498232fdc58b81c117190446225843d02212f662ec85130c1d06c60d882ff036508861108bb187d616b25d6c51706ad2eae1db8375068d2ab60db8598880b0f7420241ff83fe2ab2245c48b02a919c6687831681af19c406b450f8a1e00740aa4873803621cc02e4b6f8a0a055212fc28504bd1b3e36386cf08412bce0228dba95df046465f4ae38fd21ebc0a387fa926f02dc0614791957a24dc20b47898f121e42565caa906f62f9a55ec47d08f2105a55dc3ad07f12ab6474866d11fd07fe33581fe90e721cc3ab4a89832a0634024817484bf31f4348822f09d2097a52fc50306f601846ef834694af02040d64a5189fe14bc1be8548949b140c6308a41868e1bf435f47d58a221f5251cc0eb196e034c4eb80231b6e34b2492c4c5124928be25f8daa945b15dc0d9460188da0a8c3004a2b860a0cea270c47909c128761f883f506ce02a250cc4810c21283e02081f102cd282e08c813e93eb15dc0d7493589962152476c5e90cda1dfa339c37b068d16be15e85ae8a47342c0c48cba88d715e40d8428d8a4609f2135c11f011602446c441b593ea19cc476415780d2055a07ac45f01e9048623f893481e3048407841a7851a088c15e81a704d606d21b8c46b06e128262628d38940f132c692470787fa1c1a2f8c4410be127f633687ee8bd7047c31384c90892113c2f685eb095230bc1d48c330c9d23b633688ec93f717b430a45518aa218524fac66511d9278e332885091f30e9c47c4841805e21024e9c02d0fe5148e291827885cb03bc17249cb874e0fd24d0c41f083a09ba198c3a713420fe20b6c16d066126e62678ce4936b2f145ec81c316fd26a600f86fd068d266e1e883c707e124fe6f08346925715241a3891b8dfa1d12446c0cd111923561818d688de3177c06f86f10c91234622580ed1969110e2218d4290830d64674851d06b120d600c850b02a920ce0b780568df31be436347f98b761f8e617864e8fc320d441947d58d6605523ddc26113951e660b7893e89db178c4d4440189ea165a1aac8d1080223521a7c10714ed0966022801481af09640a3831b0bea06ac06b89b919b6274c1a740d7828e06ac12c899b0f0a1cec2f18143063617d43ca80d70e7226d442087990c0212d4194892a857311846bf425993361e0c667861b05da050c0a381310f1206ac3fd886b01221f8c1aa811704b20ae21aac2d305ae1eea1a7c7d50fc20d3c3fc8461096a170c4c3829519450d3e4128355069e13b212cc259017f034c085806b00ca310405f8cbc81af16f42e1891b0f3101ae03580d7021527561e6835290d7132443542e585ca0a5a4e9c4bf10d5273e25f877093970c246d249c5818236124e0c04f015126f608f8c74937312ec33f8cf0936b19fc6e249a1888e12a249ec4b51945249e20484da91971be435d46e1853e0a8c417442985f21b820d5c4291342336c25f886b0356034c6af83b30bea19fc49e8688900b034c66b47f383aa14c2391c1b71a3d10a64d089430e46232c4d08ca5100a06ac3f98343194a20142598461099617d465f886b094e1f8c48287830a9e10a42de86830c951c8e0d587ed0e46203449388048e4726841d989b501ba13b225bc4b705ae1c8a4dac3b306a926b62ee85d109f526a62308cd4934306ac4d0440b88ee102c26c49a5989212a24d0c98f0f39266e1768d10932b) (q (ReplayFast.packedGroup 6 0xa6414288bc80c7001c4ac82db04ee26fc20d89a30c6a26dc17489ab0a1a147c3178271133a16cc4cf817b050225ec4dd8597192614cc2af80628a9726cc4bd899f000e2564224844b087a09dc13889bf0c26267414c85fb050a225a27ec44b087a044a274c41b088e10f41cd839d079a149205bc4e9121a001c4ac84fd04ee252400b8177030a25ec4cf89b3007a14bc05b89ab06f635cc3498c7d02d20a14139899c816f00f4003895904ee252400b841b05520dac1398d73016e267227ec4e9000e256420d8447087a26fc27e8177030a25ec4cf89b30a0217ec2a5852505520f341ce454b936614bc486803d000e25644d5837b0a961d0c63e8169050a09c44ce44fd933e13a44868949002e001c4ac841b020a05dc0c2897b136600f429785010bf6325c4d582a906d63352274c00703062562003c007133d0c7e2978a0e863b1414297854885b712846a2424d849a052403042af83e600ca140c5350501097635f86b316dd096e20d825a836b239c33681b511c9053e21e8cf480b70dec5264007800e25ec4d1814f13320c9c12e8181121a041c02d4281883a144c6b5425d829e26644d181c5136614140a886b30dae0c9c126416b8a7a2afa0a7c00712f6107412e89bb0a7a05f4486801905020c6c0a7856909f613f4289851b02aa26cc4df86b70bf61bac08382aa829f001c4bd817f000e25ec0be890d00320a044d18d7d029e1adc3b286f70dd626dc18d816b083a107c4d982af13560c744df85fb0c6a0c7c16d899c863b106c21e888f005e0f346388d16855f001c4bd825d137605f44868019134635f40a786b90d9226dc1bd8bab135e08cc497803910e505ae12e89bb02d616b212ec00712f605f40bf89b30a52097214bc1df04ad0a064d1800712f6112c21e832902fa2434089810710750976282841b121a00645b786bb0e62151c2a485fb06d60dec4df8d4f1355085e43882f310c505ae12989a3000e25ec10b84a1093e0b3420e841f04ba05ac137425d934e0c74224844b133a0a5c15782831175016e4868019133205340ca8281136e20d40e386b904ba1a6401b805a8503001c4bd85390032106c1748513135614440aa86b70d721bac34c82ab00c217d41b5855c84bb05340a786b70d661bac36b82a5048a0a040f28d0e84b70dac1bd837d135627544d740078836097412d86b90d3213a44d58021000e361c486821f807a2582003c7c304b613a44d58021125e122c4dd80070d6a0a044d186b70dd60ca410f8999038a07c463d421f8942112c09d848f087a087c67a81891386112421e89b30c2a17f42d8421f843e0cd433847c384b613a44d58021125e010435c869912c2243235ac9a304b613a44d580210d6e1bac3588c7d06522eb415382a5129217d4083890d1b1226640e286b50f86352c4d947c38c5e107468a89bf0c6a26dc6c385130f8624ba68ac5151a2936266a581891365352e3588c7d073e01046c3892e975b0ca46a547c3883a010424581691376149c6b546918c6a1f0a274c6bb0e621ae434c841b005e13a44d98391175a24341b58019007a041c02f44e9883600bc29785490a8e0dac2fd8d17137d096e20d825b08360972003c41b000e0976288850b13560ba44db4007800e1afc359841b04b705540a8802113560ba46be89a2800f269c143841b000e1a44358825b073e05a44d984e302aa008400c89ab0722243212dc41b000200f40aa8b6f121a14444d983911355057e020820502c5001e4d189a7050e1124225815f0536128424f841d083e0b34137899d055e096c12e800709d1361e011841f00ee09626bfcd7d12de070c4ac4d7d839606fc4db495192a2041448c4d6f929a041448846f5887a1bd22d3c533033e1be42d340b7816e1a4a66ec3f100fe0fb2666c4ef09e216aa47bc41b11ed239e2fa866d0cd2198c473490388be3332201c40310150fb6267844707da12a2336c66d0cd6199c48141a18aca07f40d048578586215a1f5c37319710b6e15382db05023372119c07707d6013c1194a4d8036293252fc01b14bd32e60108d6e82db01940b6434980420d225d5c50917551b360de86cc9567075c55947f98cea32e22d7c569194d11ae11585ae885303e42144087810e11aa3ccc4c70ff110a6034879880ab0bb421440539b2a05d402980549aef17b429c8df29ae7041402f4d71899213141ac4d6f8a2236bc3ab4d678622338418c4d5d805e0ba41ea8dbd1ab9359628581528d9b07ac03a86cc9aaf07f41038b72827b1344254844b0279354e1ff8800821b142c6f7406d88fe01b40864c7b848a1b646368c7b02a6138c5074755845a1d526a5c1030549352633083b49a8711f41cd4d41971a2ebc0de8bf688671d2413b84329a7f11f46b24233846602b269dc09507c534e60728d57188d34d626483d8886b11d421a4499893e126422c4d318ade37c2433c49510cd136625d84d89a4b31646534d2186fa018200fc50106f6007a670c3070f9929b603b8a6d1b75036606c8ce086ff17dc1bf46f18cc61bc2578c5330e81296e6908af1020e296a690c10302022a4a688c09513ad343e0c58d7d03291a7e259869e9a1712a41e18d1e8b7717442dd473d8b661cf2073c0e7087534161098a569a030e4c20b4b6981da044a449c62311261dea598c661196519ce00d867295b32cc456c81fb16d1) (ReplayFast.packedGroup 6 0xbdc43041a1814a12fc6848cf508f20fb2052cd5f097e047c6ad8137088a11bc23b830b025e0d4c61588b7126201dc0158d29012606dc5f382ad144a289c2088bb1014a0f9c5fc8857171a1e545d781db162e14443ab86b10d7631e439881a1168e05fc0ba8bf50a4e2b2c2a447af836e024a172cacb17e9029e17281191012356c25f844508ee04bc612813b005601dc43c8093014e02941da8311111a00523cac1ed0f96201c1a187c88de71eac3e380970fd5148e3df86f287db37141a98be71abe1e543d7435181a613ba172c2e50a460fb42778c2305ca148c1f684ef06a21efc3cac1430f291efe3f487f086a31f8425e8dc509ba1efc1a88be70ff60a8c5e247fb90fe21ec44147af8f5e201c1a187ac8fc312f46e284dd06a221d23cfc839035620f23cac79f03561e523dfc4bd1b8a13741a8881687db0b944048c2305ca202429187bf0ff623541f68d09076a2f140838d1b15510fb66848d5b08de0d4c5f387e110160ed425e83ed0f81202e41181ab104d1fee6848d5b08de0d4c5f38bc5102a041c55483b51a351efe19d888b04a60c623d8c17d168d148e1728cef0a460b943fd84810f621efc5ef8cff06251fee3d887fb184d148e172880b144a289c29188709017206440582e490e3132c65f8cb7094e008c68f480b920e202c3fdc1ab0ff5202e483880a90330b9448387b085cb221417288711abe206429187fb035623fa291c33f06760944291831885cb0b94442c8711abe2212440c421168d0b964388d5f0f7e2f7c18987fb0356309c2f78c99117e09d417248198b3621445fb481797ce205640b88190686205243ccc6308222fba3d4c2e30f5121d63798be690e321d44048dc5097e33d423c87fd114221e4444888710e2248444048a1835623a40a1884e90eb2024450887517ed22866e28d0906a62f9c1da889f8ffa227c1a188f30b061f0243ac76b067d21464808851114113ce27984f90b2d18b62bb862c8de71bcc43a47638fb21d8c45748c9919223342e188ce91cf0ea463581b111cd231601188c490a3160c47a4523866a148a422c8510b0621124bdc335174d0a6e2f9829a92c30d74400495995e21b1a4a4c53319210f9624e83e490cb13fc32946f188c21bc2275c86509d5031e00c80c68bc3146c2f0494580362eaa1c5c02f0715189604486248fab00743ea48d188a223421f2c49107c9026603a8098925f141466c48939126192203fc4a500fd243e2948d1c903b0f7410485a684cf099c40e416f81f205bc14c490d989231ba3adc5ed195a31243ad472198b2165a216c42d04f5191e2638646885b33cc13c43098e4210b2077c5ef061203bc64048658cce219243dc34310f50c8e5ef83231789240e2258c2086ab0d5446c41238246029400a48fb80460e6a44fc89f11f523b64a7841291cf128c25282ca91cb1244251864a87db06641f648bf8bde28621f6c5cf17190f8e25e8cb485f70bec04b83e28107014422384a907da020a24ac495059d22f601e852f1b5122ee31382ce8d4b243c3528989175d1a966cb81bb1611194632886a5117606ec0e48b0091772c1c0e18af68d4b194435281cb1289225e03d8a91145a193244ac07b036121be25989028fc31f8441845cf8b0227d432644c38986188c2e7864a90c707c4595484380f6005241dc4bd0dea30ea41bc8370202040c53a483794b2041c57448358ad23252410c19905e62baa3f6c255066d1f0e08780e91275004649d812f0022310227bc4f711291e2e6e3810a8f130b9c4764765820e20823b0cb7d16fe17dc5bc430f899630da051c0f7061e028a3a6c1191a2634bc49646f7935a1a7437146cd889215cc656463b8d52183a277c78909de05240a187b089df1fb40a287aa89130204056439d83060f2c1548185073911ce277886e870b145c1c284590aba11cc1ab4139809a04e20cbc1bd03d61b340cb8248890f121c244863b07750a6e0b8829a8083010429781f119491ad60fd820316891a461148a568d1b089452b45e1883a106c2f0425b83e6096a2f0c6410bc119c651e8a470bf6280a2e3c635148516c620e856f0a3e13ea2a5c6eb0d850b7e2b4851b0c82165a118c53d046205d212dc53302c9044e31a8918816f07b416f406392361522003c00712b20564003895905b609dc4df8271133a16cc4cf89a3016e266420d80630b620ba44d5850d02260b5412d8d87030e05e449789b312f60c7c2fd86bf0e9a171a12dc54b000e256416d899f04ee26fc4868671136613a42fd825b01a6041c4214671800e256416d8271133a267c224844b02f61dbc4bd866d850a1f622a5c9a300c6044c16a800712b20b6c13b89bf083616c417489ab0a1a09c44ce85b3083a112421e85f50c261aa42e3817b0502157c3b0897b137614cc3964113933e112c21e854b121a044c083878a8a97001c4ac82db030e05e42a545b1800e256416d8277137e268c05b8999093e123c4db864f03921a42031c063000e256416d8277137e09c44ce85b3133e127c25082cf016e2664224844b091e16c40c3817b0ede24344bd8285192622fc346864f0d860a0415789ba8b63001c4ac82db133e09dc4df8449087a16c2031c00712b20b6c4cf8277137e112421e80630b6326cc30985fb000e256416d899f093e128413882cf133a112422580d3106e041c486817912f6))))) (q (q (q (ReplayFast.packedGroup 6 0x7645c6800917f20f8420b8ae706d60e340f5807500532f9c6cc834919721ac4256879718f21cd40d1870d0ace0eea004cd0117ea1414004836b071a08ec5f387450d663662004c1ed1a022fd4207802907b62f9c61a88cb1b3100165128a27000a0024016851f003d00ce1ee85a6803f077c01c4009803e00245f7800503be28945138353073200bc28e8d5d1ae2347c1b0856b0d3a167200fc00917de2aa400281df144a289c289876b156a18942658c5902562bd4080835301261e74017847f07120e5a004caa9162e006400281df09a62894513841708261dac239836b06be02842658b8d00662fd4282800907c215a457385ab04360cb2004caa900320dac1af8a27144a02843b584cb00662fd40ef80090a3637445fd864b17ce128c4a78077012600ac57a850f1ac2007a004c76b09960d7c0ef8a25144e18942cc809318b22aec004802b005e04640548db300da094c277403383be289451385131a7a2ad45fc8c59025605fc57a8b471946040401e80330d7a017a002c0050a3e00b40f0803f944a289c01cc62501250016554803f032a2ebc58b8513062e02d41b585130aaa001469e8ddd011a00e45f38359098630b201cc4cb144a289c439803700723104573869d07dd00165f7855b06d6144c2a28a25144e2fe412687fd0f82203c6a884af03b2124425184a5075a2e3463485591bda192c26180050b7a201c43984ec807f2aa458b801909a600fc5fa8505082e0dac0aa850500321ae435d86990e6211ba01fcb17175e144c01f80b5836e0bda01fc38b17ce1444269841706d60fec00c857d1bde0d2465c86b10d7212b43cb8c7d18f21a6439a85a30e1a2b9c1dd83e1074a2fe405b82af171a2d1c11288768077029401d803f03062c5c5fb84d3016a0c5c0118967171a070428581f70e8a1acc0a840b58046259c5c681c10a1634045fa841706d60e345f381d30eae2fe435d8731047500fe01d80a5007e2fdc5d780230fe62e346a08563016a0dac0c38bf509fe065c1d740b589a60c5c5d780230fe62e346a0841706d60e4c1198bf515ce01d41f6403f97ee2ebc58b81c70076029401f80b50f822fdc58b8baf038e00fc1b58bef01862f9c6ec806f0f3a2fd40f180ff15ce379c1268b47071e14f41138ab681ff2ebc0e38bef01862f9c6ec8bf501fe2fe4116875511ae1c240a487ee81ff071c15940c3876e32e205ac36b038e142c51183fb071a0e4c5f38bf500421d5c1a486b70d7611743cb86a30d1e1cc439987370a92153439d84e70a5614b42c387250cb60ae407f80b5018500fe01f831786a62fba156c021055904360c08b468077029401d810d1552134c5fb831706d606145fa84ff03b600b44b38093171a01dc5738177065b337c5a3431783b600b4049807715ce00e420b831717dd0436086803a8657132c49a8896862f0cac18b8be7003637844a2424d9aa61ff2119cbf717ea13fc5d7802d00ee024c0ea8b8d0ac6065c5a3823317f208ec29481ed08261d0c1ed872e832f079c29785490e621b3a086cbaf005a2fdc0cb810d15cd065e03b84d6821b065c3f98b8c80c30abc37c894880772aa45fb80a5162e00ec5d7824d0032071c08686b90d320dac285806102922a32126caa9014a00ec0528b17175e2fdc0e3810d0d721a6435986d7049a00fc05242ad865a2a32126cbaf17de0c5c126403b97ee2c5c01d81c1171a01ec0db890b17f2142c55484d3055a0dac2058bef12ce00ac0178af517ce0e1c5fa87d504750e1e4b3807b12162fe41c3841307b611c404388ab04ae0fe463f800a88e315840f28213041e2b9c2d38b4688170dac0e08b8d00f606dc4858bf90a1600641fd840b15ce00e402e86930d3631f4398819f04762d1c0bf8bf4881701ec48586c1042615e46a88a6c855b134c156841717dd0ab61568be7005e259a156c31717ee0edc477403b962e142c554801909a6102c5f7810d00761ae435d838b0d321cc45fa82ad06d611be11d8bf907c2168c57342ad97de00fe269841680772f9c5f784d31552142c3ab86bb0e62105c1b583490f2e1ccc22e8a23055a2fd4439803b007e1c942958548855b21cc01e82ac88172c5c2058be707f62aa400c810d0d721aec34c873108de145c2908bf517f633b45e2446f805e2aa4699835906d611c402e8037007200f45738b4702fe08646388dba88172c5c2858aa90032358c4a243ed87ca092436c86d50d0e31e40d184e509ce15221f2c1e7075f05e45a341d387c205f45738b4711361ac43ab40a183a622645038a5d0b0202843ba439f86e60d1a1a9c9630ff90c5e1be837517ea33e45f342f78b3215bc35242ad82fe2d1a0fbc36b031205f45fa831d168d0686143839e814f28945138d4100f60452052c809014e07dc64681a1014a34241a941f785ee0cfc4048d0905ee2ebc0538809055a068443c80a51abe12fc08f8a25144e0c5c23c84e10bde184430a85150aa607dc57383e7134907de28a811f144a289c4d2811f144e0ebc1f28bf903ee22ba18bc3170f550ab60538809014a0fb41564317931e1e7a17bc0a71012029425f831707da0bdc1f680a710120c5c0528353897e371467a835308f2148c5f343ed814e068440442e5830606141724317944a289c68482551b8a0d4c5038be70b36227c5fb42f7881602bc3798ae6855b0c5c5ef85c910d2) (ReplayFast.packedGroup 6 0x794651820715ce0efc1e481cf17be215c52b403b82ee000200ecbf9000a0ecc432875318da1d3c63c8c7d00022c5c0638aa9003a2e340be8880803b00141d988650ea631b458b80c715521a1c3a78c7d00762d1c18e8d65033e1d5c1b5801d15ce2f9c03d8af5008a0324695403b962e031c554817d000100ce0e88d74803f00040c28bf70002007c014c1891551007e58b8bf90a1600141d98def0d761a3c329400982fe000600283b3175e007c004804117de00a4019803b17ea00fc0db8179168e00041ea8be6800314bc28183730a921d0c3a28c7d0dfa0c7c1a38ae7000218cc050403f80822fbc01d8bf5006600a4004801f000a2ebc1d983d517ce05e42818373168e010c2978b8d0a920f943a1874518fa1bf40b38001068d00ee02e8033805201045f78009000a2c5c0198bf5007606dc3528ab90c660f5443b8b4715ce2f9c0f28373125d00ee58b803317ea01045f78009000a0ecc01f4033962e00240148569000a14d401981b70d4a16bc31983d71522189c2d4864b080e30cc6184033800a007c004802900662e345d78181168e079c1ea8be70eae1ac4359889b0dae2b9c41a823506460912019c009000a289451383c707ae2a440ec8857007500a60208bef0012007c5d7800507662fe401480a5004e061c5fa8179168e07cc0538b8d0aca0f540198be715ce140c1b9804500ee08ec00a80cd0e8a26a457a40a782f22acc2638bc5168e289451383c7152221dc42b894b17be0a1c3ec40a5836e2fe41d98a25144e2c5c35283d517ce008428880a517ea01ce1b98073068d02961eb83c71522215c2b788770046060411e8045024e1a2c3138ca6805301045f78baf17f2002400f8005005201745fa80a5171a15941ea8be702f20dcc2818197168d0296014805d001200145128a2703ae2acc2638cb311462f1401d8bf30c7e2c141e3885680bb061c00f402980822fbc004800507662c5c0148bf5007f0f541f58be680532c5c5d78bf900522b9c01f8e0b168d00a65d78bf90012007c00283d500ba2f9c0148b8c80bb076443b822900750106030800997ee02dc5fa84ff175e029400f8005076600240bc8b470a5e01040db8d410c66373c57381e504560c7c63e86d50646092a020c05d016a2b9c5c681d50c6500260208bef175e2fdc052801f000a2fe42b08009036e350403d8179168e07cc0198ae70992029c5e28027008a08a400a8bdf050e22343ec4041816e029400f800517ee2fd401383b3144a289c1e783cd0786010406181b71a8201ec55c8dcf0aea08ac0d9811f1a160b145ef8b4717660a2414987d8818713fc5d783b302f22d1c29780b5171a010e0ea8dcf045600ea020cbe717ee2fd427f8baf14462fe42b08179168e010c0db8d41014e0cac03d8bf9175e2d1c0f98bf5004e28945138bc501862b9c11e80410b4e215c2fa8bf307b606cc13b897308660d32061cbc500f62ebc5128a27008a08a419f8bdf06460a1c62080150fb21d8c685826d1459010e0f985290ac213fc487886506ee0db43a787530d1e31f439686870db6096c0b385e70c3e151c12382e70086355432c40b7803e061c05240b58ac6079c6c086ce814b2c5c5fb8baf038e002202ec1f11bca09246418de2807f060400fc0051552007c01f806117de0ecc1ea8be706ea01745fa867314be1b243a5854d178a2fcc082827715e9017600d817b178a2d1c01e805d0d261a5463e86fd068e138c286822f17f60a141398bb28143059c0f38b8c80c30f44002403f97ee007c5d78009036e350403d80a1155202945f78005076628945138bf90ac200fc1e983c500c22fd427f837d04761d0c3a58c7d0e2e0abc2028b4715ce07d434688570f4501865128a2702f62d1c15781f300c231f41ee86d515ce092c19188570d21029603d8005079a00fc5fc80a18aea373c55c81b304562d1c5ef8d69178a1db419182870fa500fe5f38509155200141d9803f17ea01d6565867300e7246c11d403f8ac2006c2848005076605ec5e28b47055e14cc35f86c70e821cfc35086fd0b0a0d1c1a585c106f212d45fd830904e6041449b8bb2801300243e0403b975e0c8c19c87bc803f2aa4002801f162e00641d983d107aa2fbc5f3851106ea32e41a381b70d4a1c0c34d85a300ba2b9c01e8d31168d007e00283b3175e2fdc58b850b038e2aa400c8d650d761a3c3298bf90d661b5c2c482490ac607945c680911b9d00260488005814a00ec0028009003e00e60c18b16803f289c512800903be0014011809300fa01dc08e8967171a007c5f780390ed60d4c23984cb1a32313201ccbef15ce2fe41ee85650406169c3d8401f8012077c0028023012601dc5738967171a134c5128a271a02007c3b58bf51ba22f9c0be8021168e14bc12e86aa8013001400481e10a3e008c01f4009800a008c00485310d4a1f02004c00500122fbc58b8baf004606dc0ec8089171a00e45fa850506a60dac0398be705d214746b8807501422d1a03ac1e700e902860248c41019e04ba03ac5050a5e0c743a1874518fa1acc0b3800102a501ce1568bae807307645c681b71bb22f9c0c0803903ce2d1a01cc19d1b3100a66cc86b118fa31e4210810c80132c5c5d780230afa134c1fd80390a62024c5c686a500e601dc0048ae717f207ac69e84170b3637441b580288073134c1fd857d036e)) (q (ReplayFast.packedGroup 6 0x1c40ce848d0675055617e8303035d030e0ce80c303b201c2061c1ff033a144c03885530185031e03d8cc8818713ac2b7822d0b3102ae129887680e301c40558183067e031a055c155032605540c48071033a25c406380ab04a6183c2f8803f04ee266c0618db7015d06260558cfb02ab031c0388185067d031e06384ea8273078403b8d22818f02ac67d819d018e078403840c7827207d4055819d00e208ac2a9802d018d04e627580ab00e2061467d40c783c201dc61780928157010c0ce807103ba00b4055807701260f440ff8253032d02ae06181ff04a610c2038c07101560cfa038c07103fe13ac055819d0b26162c1158c7280e313ac0ce80ab03fe07d403b80c70b2216340c5818d03e6008c2ad8553099601c4240820e818f024c011818a815702ac0aa8255033a074c0fb822704360f440ce815503ee154c12a822707ae0f1c03b822d17b209542cb856b03120cec09c807f19ba0b2405784d119c2349406389f9045f041c3ce422d845630ba113c1270ed507de12a8021032e0f440934197886207dc0cb41d381560554061843104aa089c01f80c308620674115858b045a074c307422d81861aa42184227833a32cc3b54155852e0672055c25303fe0554127819d00ee02ac1e88413082e2af404983e9044b156c01788fa8157055403b825303fe0874127819d044e089411683c7032217c402283f1015508b60498023032108960ff822509d5089e03b824f04a607fc275822b043a06740c48553185e13ac0ff8225012600ac08584ee844b0894612422193fa202210fc8ed043e124425186dc82ab093c110825309d6089c277822d197637cc0aa8449089e17ac503422d831232da113c22104a6089c275422b8b9a224a113c9d7044b175c675422184a607fa10fc5990ada23b210dc1910be2266c57942138cd2213a107cc330a6d07de26a88088033022c00c41f580c608e445841f3808a1d6403188b083db075445541eb8a7214fc6bb8d3f00c1079665d8d7702e9077e3e685a5100106c60d8833c81430dec669867280c7018c56c404b809602820ebc28513d5067e4a889f8833b067c32485d70339074e2e9803883a307fc30785d709d5073e404824d071e0d4a0d9c3531011068e5b88bbf03822c2a0cfc041000106760148000832f2cfc5c281fd17d9059e05088a482ab351c189823e818f29dc0638aa482a7013c6dd415182a22f8c1be8a9e82a30dcc1ba8aa2824f0cbc03b881f012600ac6d640b7816e2faa08ecbf1170e080c570410d97022c440e08bdc81bf037c29240ff9592070456940cf94ee2a941018a54818f07f453340a9810e341404080a9009a01441f88caf015d02a624480a907e2115465740c381862d1459582031599030e06186b503fa2b92061cb8b04122b4a05bcb8503822c4a05ac6231af215c2053c52f0a8d02960de8b708143134466240759a26275a031c06315a6079c566406383d6218a030c8c50329017638f829880870cfc0ff404190221994404401d803a1fba01fc655117100ee22083f8807330cc65686150882150a014c8090cd2203a010c811101219bc407401d8cce204200cc0c91a9900260f98c5e800b132408a40018002002400c800503062aa41d983d5030a2f9c5fa817705ca140c00d8673168e2f1437d86c90e0600f4297861680330024000800500322aa458b83d517ce1444010818917ea0b6401c4019962e00240028029168e00745f7803d00320ecc1ea8be70a220dd449f4029962e00640048001000a05fc5fa80390d921ae45b7401d80c2002600e8001000a2fdc0048bf500522c5c01f8029162e05dc5a3804117de00ec5e24041803e2e341d983cd17ce016c0fd822115cd00ee01e852f14a20df43a1874b18fa1a641178ce9050a2bd41388bb280530ecc00f8b8d0382158c27f85890a0e1d4a004c01d000200245a38bf7030a2c5c00f8b8d0382142c0c28b17178a00a400c8def0d721a6410f401f842a15d4019401d800200145fc801d003e060c01d8bf50a522aa41d983d517ce2b2c28180630ce500ee0008185003d00e628283b307a20f545f78be700420e7a00fcbf9003e2fd42948b170a0a007400283b307a20f545f78be700420dcc495401f962e00745fc8001000a0ecc0bf8b47003e328c1e883d517de2f9c0148511004200f41ba8a4118bd007e00e801f000a2894513856f194e30a4548401f803a077c000401d97f200040028bf7003a00ec00f8b8d038200e200fc183036e2fdc2b08a25144e2c5c285807b09920454109820f15ce2d1c00f8be70042122a01dc01d036e2fe45fb8001000a0ecc554804100862e340c28bf509fe00ec0c28bf5079a05dc5f78b4706fa3392021cbf70ac2000400283b302ee2d1c0218bf509fe00ec00fca25144e007a021c185000101065548b170082010c5a3401f879a007c5f7881d15cd010e5fc8bf7003a07045c680190a1606dc021848b15cd010e0008005144e289400f8213010e010c69a401f842601ec00f40438426021c52b83cf04ae215c19d404197ee007458b81c1171a01ec28581b717f2000400283b3144a289c107800917ea007c01dcaa900ea2f9a00fc3d3022900765fb8001003e2fd400e803b007f060c554403b803a2fe400283b310ca1d4c37f86870e9e31f40008a25144e19cc5f3803b168e2944630819f17de) (q (ReplayFast.packedGroup 6 0x188408b82f501621c2c38c80f5077a21ba058c6790162321439581350cbe0e8404a85a10075040620c80e30bc60fec2668409185220043f2835d1986188408b82f508761c9c3b487050d5a1e1409a865f07be1ca40a0824d0bfa0dc40808425070109361c186028283108c1bf41319876111433c8d0907c622d448384bf18ca000c3ce880f100e1fd43d985e31b5a256c38380c101ca0a841e88ce706e103b613a877081d319dc33d800305ee19840698c9f0efa042c07680e9023e1dc400c84930046166c29882cf00ce09340c38273051503a664f80ed0216008c6208d070216327c076802301d2000c421845119321f643e08481026231044688015141232f425580770b3607940c1894302f20cdc20b81b305c20c6444e823910a2201c2d0814085f304b461042f78f663154119c7b301ba2bbc62e868481bb000c51c4019811e006206accc1104a035406e82330f010bbe069868118ba12fc6478c53196e129c01188d0859b047c6638627059a368c43b8275061d0b9e3548cad0c2506e600382e7037606e44b242e7939a06fc4ae42e5805604ac3458d1e85b3070c539419d98162e3c0e18bda8187030c0ce42c980f6001419742c5825a1e32030c10300c10ace0a88aa0855b09c4163419d833a236214bc0031129062e001818b0f810a5615e8336849b078c001824d0f810a2e240861285131124227868a84db022c047815284bb2e945768427172d086e10d866511bd086e10d88da82fb05f444440998a5e026212dc9e31099030e0cc84308077356c01d80c284ab02443e042518dea136a0f1c1e30ca21f02127cb1d163e1904590424d866a08b2125c0890f810926345830e848f2c8c5fa424580722f7a101c0030f822c3c10181bf16fd08fe11682770c9108f61e884d8813304cc04c423b8a4a223c13f40d981aa11d426280d9196e04bc076875d188108de58a83290de108d62e184c08467167c1e68748845b30441168b2503862c0a116c1bf03962e8a0b8c1710e3508ae0e18ac683ef20dc32b81c314b5062e4558650828317a422e8c888007352400140c3897a0f8c26e8410811b32c44164003811a216c001408d8006023433c83b4811b0c6c048800f8282203a001c00f18ca04840018c9b0f66003c0488c65101e134c0d587fc801f003c0018c9b0f65019e08f82cc801f20240c58145000622443ce40038fb220440018c650242000c0078067011a3194407408d897e046409780c10bca0a846c2896880cf000c0078c9d0f39003e0018c6509a6024409080c280071f6440488110cca062c03387b3086e31543ce822d08ce023411580910bd212c440387e505de311c6da87830a9e0d4c1fd80030fda0ed412a8159001e10b46228a89134207da116c3010fd9037606e8c7480cf05140c5806718ae1e82033c18b0cca024421b880708ba12b42f4861b05f21dfc3ce8353011a032c03387008457094430e418b84aa1862029c55313f5012e03485fe804b01945b4400f8ab6154c30686090c0e09fc13d89a100a6062c0078d0d004a012a113c27f017609ea0fbc47d03ed087e2f6847d0aa104866d0880e81bb035406e81208437199446c414182821ff210cc7a104322032090c1211881084e109884c843305143db420f898e1f8a012c027004a09fa101c97b178907de2f685da83eb2fcc5e24115887e04520f9c3ab11cd04e6150813880c3198c03041ef89fe08ea07cc0f9106507ae224875a80231dc400841e598721f0a0f0ccdd07e90766242848683a7113c36641d181161892041c44d010506be1ce8524833b19a446e40398cc200e20cac62d0951063e5b9810714f106362ec8556822b10f408a89f518b5060622f869e82ff170c25a82b9052a18e202ac23700a9030e06187fc82fb160c43e40938126347c03b844b13ad05ae083892282a7344c612405580aa063c43441398bca0a2a091c2ed0f51047607b81230275033e18580808187203c0d587b2810302ac040881a8157050c3ce408182861eca038c5e91a4e1b2a030c4610b8612d4184400180720002021c54b054900e60d78043010200e410c804f00c228ac40f40618102095401c8043033a086402781ef02ea1504239899b02a501260168138808700e4038817d008600e4038804903a206040f2817903d60184665817480e301c4055802080e317d40b58039031a05fc05581d1033a00fc27582550b3601c406780c3023905ae01c81d102d606720c6c0ab067e13aa055c029044217d40e88039033a02ac0c6860f0be206542ea825505d2074c3af816b07ee07641d981e117c22a840508be883c305443fa41d998c6077c5f641d383a6333c1e5816b043d074e2f88417082a162c1e086df07f107460e981af835e07420e9c253010106c61268808835f063411041978fee100c3ff418d807205fc19f408588360ba2038c56f02fe322c043808500e1030e1d983d50142030c5f2407197b2183c65685970c8a01c430a40c395be080c5c140ab82f633ea01cc03901030cfc1104039815600a40ce8039010233342b482550b2e13dc2eb863a8157067414b808184a60882038c63f0de900e60ce807103b202ac01c819d00e215bc06180810361030e246823d10ed02ae0ce8071015600e6038819d018615bc0ff84eb17b200e2007c00f1af506262658846807300e430740c38186) (ReplayFast.packedGroup 6 0x29a04cc30b000602640cd810715850c2e5e481071561066e001831b0132041c0cd8a8103f229c204ccb3d16f62f540d5809915b9066e0838ac114e217ec143852f03350c260c18cb70f3909ae13589d285f70814190426b84a60cd413541eb8dea07ac309426b83da09ac08f84c91bf1073e1fd81ce85ef190413f42ef81a6260a175c2ad0ee10aee03089568457112c223841f0575062e220844500ad04360c5810c81ff250407f81cb045502de05b82eb0386072c57f42eb973606fc58e42e79416255a115c22b12810186269806085cb043c08f82dc85c701c42b688e505bf146c55641f5843a207a08ac4a5036e04ba009c08710ae004a071c2dd05820452041c1f517e62ef42fb8bc28027021c0718a7d01050036009800d0f5d062e0c581c3037e2c620c5cafd03962e4206ac00301aa062a16ec12f0056033a093c127000505660ac800282ab055400142d58b6e13ea054c0a9000507ae22781ea85a70bb417587a4812f200c3da80970f9d0b462498494840f001c10381bb03862772103c9cd037a285a100c2070402298a0cdc19b02c90b2652a81c314a50aee02b801485472cf45ea805b179d071e54d81c314e9068e0d181c715f2072c5bd41c7837e070c58641c5838a25744b781c912c907160e381c5039627720e3ca17038e27320e0cd7f000e285c0e08964853b26444cb86351309099e24f849d04ce171c50a428b80ee013c00a4073803601ca133ca3f147a12a212bc37b06e62a62126c95f100d092625885e3183e0c943bb42438c4e019a11ac51f00a106b628f81ac846710f420e82e681e7099c079831083e700e451241df93f206ec4e440738a0601ca09bc3d1026d0776180826c83b7134c00e41b7836e0b920ecc1b7109107560db82c8812706dc04941ad836e0b72001c0030f8106ae0db8d2c822b06dc08a4181836e172a0bfc1b70801059e0db832e82ab06dc0aa40c7836e031a093c1b7024d02a60db80a882b306dc0f94143836e21420a0c1b709e500160db8004827306dc3904135836e225a098c1b70b9d04760db8472822f06dc653410f836e22aa084c1b71a0904060db869081fb06dc16f40f7836e29b207ac1b71a79039e0db8afa81cb06dc51640e3836e27d2043c1b7010d036e0db8c3c81af1eec3e040d5836e1602068c1b70ef5033e0db8530818306dc6e740b1836e31aa056c1b718a102ae0ee87c0813b07543e0409183b61f02044c1590f81020e0db81ac810306dc12b4071836e166a028c1b70b2d0076030880900a21fbc00e866b1846203a028c0611012020c0288c230111014602887f9102210dc40387ef139e01c406787d880e303043ce8463096a106436580e5053a01c43c1878506b6153c353842b02120d0402c836f0fea156c6a140518fde1f94611881100a21f6436587830f0a153c63386a701121e74072829d010210dc51780b9100e030401580cd0622106425a8463127a10ac084809d1a7216f44eb836f08ae1d1c3fa408985de357a028c05119b61e72028c7ef0bde308c40882d308f2133444681430f6628bc08c879b01ee00ac08e85ad13ae077c03b80ad00a2286c0b3408380c2202405884bd0fde203c2f180830fca24143c2808908f633c406a82f7100e06ac20c84610ffa1ce44938cdb0fea20043ec835d01cd02263f787e5120a1e1439d85e30f3a251c30085010fde1f94482879d02861ecc51780c101720a8c23687870e2a1e1437286a70f06153c17184bd1a6e201c04487fd096603d421587f5068a11dc48f84db07f602443cd87d90272039445e81088123200418881df01ee34441d140898fde1e740a187b3145e033401582a30122022c3e080750e9a0b4404e81df0b5a2f02041c0b100c21fbc40785e3101212f4266811f0c4e331c060802b01561ecc18580b90fb20c3414f87cd01ae1e740728d37100e020c39c809101161fd43e082570e9a0dc412181df0b5a16f44f082488107201c2368cc701720c343e6802b0182189c08f85e30ffa2104049896d011216f403a892d0e9a0c3c041804510021634068865d07621fd42a286f50735035e1198cf68157047c65f80aa81a30ff41a184b3083206041dc870b0e1e330c38e80fd01e902c60308809102219fc3f7880f18ba178c3ce82a3101e035c6e28a2f138a201a030c80918ca02c4090881102020184071879c80c320444048c65101e12fc087859f09b6201c03087b312b6036c11a87e480c3178c2e1861b00061f0406887d91ada1f9416a806102fd043e404881102021ce43fa8c65101e186c1fd840910020d7408787b305f61f342ca846d00061f0418182ff0fb21f946ac82a105aa27da087ca2f005602e404582e119c234ec03a41019012319440785e3097e000c3e087fd0356160c3d98a2f0e0e036c05c84450fca338426d82d505760fec0ec40e381a6023c25f812f094e11ec468810e81632024632880f101219e461d84cd000610f408087e5101202c408b84bf0cf222d41f18c3b088a1334001843d020204c422d89070f3a201c3d9841901c504c600187c11b5a1c1c44b83d1047d038e2f188090356038c3bc87fd0f0a10244b0843a822f19e468487f4816302c440441019852281a058c13107c60fec61d845b087a19e468488b5120e319400184cd0f3a203c40387f50bc6038c20c8101140e1ff43f284b30686)))) (q (q (ReplayFast.packedGroup 6 0x2e466681d30192022c02d8416819303244ab40fb87e60fd41b285aa81ef01dc46b89c10cfa1aa40c840a9815e133c030804304a60cd4001808700f6007c0878033015a047c27888f701ee321c505826d017202a4063823b04fe238c304879081ef000c03d8253015a02bc2678087021e047c00f806101ee207c46b81d509fa255a07bc331129d02be030804304a60cd400180f701f602bc047802b082606c417b80b6815f0cd412980f701f6132c2d680610086000c05784a5094e01e4095811b04fe004432085dd0ba215ec48e40af997e02ba07dc003059a043a07bc0610cfa01841298335000603a4057c0af01ee0b9a057c2e704da02ba06fc5bb1239032606484810049029e15a8218813712941f3813e8133333407a405b84ea1d1a021c00304d6060c021809b00b6071c549405b866a09ac04c804300b6000c0c181770136029c29782530636037c53c828701f6059436186eb054a0a9c0fb85fb04ee2a1207dc00304a609ac0c183350132010c04d8177014e037c5408a79005a0814164807702a632dc15d40df80b6000c0c18177014e14bc0c58003014e070c55881f90562132406f40a794e2299c0e18a6281370cd413580990766010c02d8177030606141298003014e026c0e180fb01fa2d2c083814b14be2d4a0a5c10706360f345ac8d210d2e1bac15582a50bf60a0c5b08273166903f600181c3076600f40a580fd0616006c600414b807a03f4185814b1a420f34603414b8a5e0c6c349869718fa1bac0b482ab050a17ec5da8273181903f618d815081f7070c1d98b3d179207e41588c6105461b141e6869917a634843e282ad03ed026e053833504d60264021805b02ee026c5df8bb7166e07e412f8c6117721b1c1e6873114a22eea053c04304d60cd404c805b02ee026c5bd8b29014e03ec030826d12ad029e01e83b3014e2ddc1e68b7500370dec339801b19ad029e5288da71a41026e083830880b705dc0c1818500060c6c0ce805b01362cb45bc8107050e00b405382a5040a1bb456a86af00ee054c0a584d3196e255a04dc31b01362ef40a88b408137000c18d81c317aa05445af405b95822a8c0e18a7e808702640c1818504d6094c19a804300b6026c5518aaf02be29fa04dc0430132060c0c2826b01362de41e883d5020e0e645cc80fd172905460fc80a68137010c04c8183030a0cd404d8bc707a20f540838399180a2ffc07eccb706ea1e4a04dc05b008602640c1818504d6094c19a81f90135029e01e8107050e0a942a58162813732dc26482eb07a20f541cc87c9013606a40a8409b97d22f44158876480b7010c04c8177030606141358335168229bc5968b4905620f441eb83d507322d5c5a88375014d010e04c817703060614135814d066a010c02d8a6714d2298c15883d107ae0f5404d839914d60dcc053c2eb0fbd016e02d8043013205dc0c1818504d6053412983350006029c53c83d107aa026c1cc8a7b06e632dc13687c904022a0c0d680fd0cee19e44368a8483172a7414381f902ca1b0c375831b054a0a9c52d85fb04ee2a9a053c0430132060c0c28253066a0f540538a9d03f20f441cc82b30f91029e0218099030609ac0a68253066a029c1e8809b06e62aac0afc3d7056207e406fc2eb0f89029e04c83d10132060c0c2826b04a60cd4001839907ae0bac461405b808602640bb8183030a09ac0a68253066a2a545498a7514ca0ac40fc83d107ae0f5404d8399152e0dcc17588ac8087029c0218099030606141358253066a000c06f80a7008602641d98183030a09ac19a8b7307a20f5c1ea839916ea057c175826d00b61f7c17887ac81bf0f441ea839901be057e1be82571799037e3e48d5703f206645e587df048606b2053c043013205dc0c1818504d60cd459c8b3716520ac41e883d707aa2cec1cc82eb06fa1f7a021c10701320ecc19a831b07a20f54053803d0086057c15585f50bf6037a0afc6e90dda1bf434c86731a422ff206fc09907aa0ecc19a800301be03f452f8c0281bf02641ea83d107660cd406f8c03181201cc60740df816602641e383d507ae00b41e8851f02ee060c12983350316000a053c0b301320f1c1ea83d7005a0f44083851f076605dc0c18253066a000c18d80a702be0aac2fa85fb01be062e32082770bc2039c09c81d119521f446208a1d0315057e37486ed0dfa1a643398d21169d037e5b18b5500e62d6a053c0b30132060c016851f02ee09ac19a80030ad206b407e86770cf218f41368067014e32dc6c6881b0bf606945a6404383420a1c02140a7898e0a4c13182650f322474481829a813302644b8863d0c8619e433b8641066a029c0c18185000600b464380b3196e36340af80df13f21c8a0afc02d142a1c8a06fc5fb143e1c8a053c0990006147c556856d12e218f4321867901ea0cd4053802d016606ac39181cf11da28a2053c09912e218f4321826b014e001c001802d01661c8a053c09912e219e40c1826b066a0ac46438243196e1e3a04cc177030606141358253066a000c18481f704ee00c404c80a70386063c06f8b29017206ac17d8ad081bf000c18d8107150a29fc53185fb03560a1c1538a530dce31f40af40a7814e2edc0838a9c814f09dc0538b37177a2a4c5b881f904be037c5dc40a7820e2a8c5538a6714ee14042fd82870a5e07e40b286c70e62) (ReplayFast.packedGroup 6 0xf404e810d832601a4421409d81120474224844b020609c414c8277002e02744ca829d021a18d40eb87d8821b04344ee410382f605e427440178836022429280170266095407dc08908360e4413b809d04e6061405c810301f62772081c1c90219005e099841b01120ba400b409d888e106c21e8089035e00f42aa85b0802f107c081801704c2022401a84490896044c04e81ed1086055c0808772822702240c2841b0a4a081c12a4017812e040c138844b0112106c09983911886107c20e826f0a4a0dac24f84490e8e05ec2ac8555030a157c107811d002e00f415e80b902260c9c47541138672017e030867c807b106c1748206802f106c4a689e512fe24446b7803d002e017c429882f10961a4c37085c50b7e0a1c396811313a2058417f8828823b04744e44133811200d420d81150a4904764fc841b03920ba45014115883e10f404583cd00960052089c8c1054220fa081c0970206090404480350836149420f8449087a0214103810d039227e44f583cd00f600540b7804b02f61f641428984810b0214044410d8112090401a841b0a4a107c224843d140627c410383cd00f600540b7804b02f619b44c841038112127c20d84470892112c247843d02061d1c08681af0fce05dc3278a0313e219c414c80fd13210436044810308360ba44ee4103812e03ec07fc7e7030613a207ec285118d03ee044857d006a106c292841f089210f410383cd00f600540b7804b02f6177c3ec40978112106c12a85248113025c04440e7822624a2054c44908960a6421e8613146e27fc4f6898b146218d414285fb118d025e054809701ce274c10340e7888e10f40734097888e10f404b80e7830a060c1cd409785b609c413b841d01ce283450f89cd13d614342d98097030e0a042ac817b1232286c2af898512b20aba04bc2db01ce27e413b8a1f08921d1c28f80310152127c24e8497088e123c21e839b142a361c0bc80f50bf6024c49c83f913a608e404b40e785b602a4011851f0062127c24e8497088e123c21e80e70736361c0bc80f501260fe44e98007047206ec0ef83290de624ca073c2db04e202a4250849f088e1124225843d030e1dbc140817b072e375c0248007059e08e40dd89c713c225fc2ef8933056e082445340d194020a144c640b98222067c3ce40a985b6095413b80a9081a127c247843d0172193c04580e101a2039c2ad861901ef06d43428a4b144a07244f440e7887a02a424780b901160384069849f04ee193c068840d088e1124225839b0c26361c4eb861909dd03460c2836281730f44054c447087a0e5c0c38394813325dc4bc84a880e3085455b403b81ce284c5088c588047000c038811d0996008c28f802d0d3a00ec34484a1017100ee05d8023000601c408e851f01a213ec01d888b091a132c0958099099e10bc0d880e71425026605d8023000601c408e851f0d3a04ac06884fb0ada03d4016803b1116123426584a90ada06ac47681cf01ce2842011c03b0176123401180a9067d00ee05d800300e2132c0118335023a192c34e851f195600ec182808c8077000c05d80710996008c19a8859025e00ac0d5811d0c961a7428f8bd90a260b8c120848d01ee026401d81cf11da31dc6c680290006091c10185fb182d03de265833519560c0c04640bb866e002c19d402381761904011833e81cf032462c89db037626c2064c00703762762011c0bb09960324097811b094a12846638dad0166190419d848d0a36000c07a863f0b7a15f40b3872303ea00b40358023007623b400081cf0f1e175c49d88d501ce06fc0cc8431049d039e5ce88370425032605980bb0c820cec246851b000603d431f84cb005604ac13b80c90ada316441d81f3000e06fc0d581cf11da25aa064c2df000502ee03880028173126c39140af8516064a037c0a70001016e005800300b602a4320807107aa036c2b5806f037204a40db80af0172039c3a489568173016c054800b0c82000c06d856b037204a403781b7015e19ec4ab40af8006190403883d500de10d407480e68153002c001805b00de06e4094833704fe06dc253863d01361ee415f827a813701bc62c8139155a18f4345406f8c860f5c038405b8016078a026c12d11c500be0be8845028a050a005c06f00b602a405784cf00c2010c12983350006026c05c8077103e235c00589c1009a00bc1b3819109920e9c6278535106a16ac0d1810d03820f642b983850256110c05d40b9899e02e407b876b013218f426580c907e903de1d389cb0ad203ea05cc10d01fe04cc10b409b866a282c136802f80de02a4030804304a6000c09381ab0cfa1dac011802f0ebe06cc05b406f815e018419a8003017201bc50581190136309409e83e9088a132c264867d082e08940d5406f8172000c129805b015202bc267806100860cd403784c901160f440d1810d038226e4095811b0f1602ee3c782f50176040c41087a481770bcc409406f82ce105c40f806f099602ec04c88ed0193127408a40bb82ce207c08680ff02661eca037c167103e1dac08681c101fe04cc0be806f0f1e029c5c481990f4901be035806f0f5e0be408540b9866a124c253812f01720184253849318ee255a02dc0a9015e01840218253066a36fc12182c700ce047c3b885b9094618ac01580b9017603dc07d805b129e23e465e405b8cfa)) (q (ReplayFast.packedGroup 6 0x940058192804b000c007800b066e088c04381a700f60a5c08780ad09f20b04012843d087e1bd40c4812d012e182c13e40258006002c19b800f052e088c087830105fa13d40ba8025057501160308092801f002c00b800303c600b40308337001e0464183830519c2011402780631a8e01d409d816700fa016c118817b130218dc2928db3081e017c0e7889c80c7000c0058017009e01b40f1404f808a002c19b800f002e078c016808b1b6e01d406e808519c2013c02dc00b0006017c02d879d013e06ec0f38b4280b7016c3ce405f80be02743ce405f800607240de809b069e1e72022c00b002e078c0bc8003002e002c0f18337001e0c046708305060e01140788063014207240e1805f159e2c9c1048b6d001613dc137866d16c902860058337001e33840318017000602840dd8ad703e22cba050c00f0016005c19b8ce103c6000c5b58b3303f62b6c022c06d008a02146db409f96f6041c540400f80c2003c4ab409d8016000c02f810705b22a2a02fc00b0006026c0e18b66801f03a4030800b002e078c18d866100be09cc05f800e80bf005c02f8d03197d026e0018bbf014a25ea049c21912ea363203cc7390ab9016e5478107175100ee3ce82a108d21f5a00bc079004602fc02d80a1004636dc08c84d1011e022c04983d107ae002c00180cd013619dc19b830119c201d404e809f0372005c003823503320d5401d409b82321344011809307a20f1c1eb80790016000c33e858f0c7a22ec04d813d0372005c0038ce1060e028c0cc883503c20d540648a108147008c6db80cd011e022c03a80e1008a02ba050c95700b7024c01183d107ae01e400184cd0cf619e42cf84db028210f404e805b046a15ac0db828c813b008c1eb80030232077434587b90271025e15e8dc1051902262f9816e810b022c070407980c200340428271017a01e43c5811912ad0216006802307ae37e2006c00b0112025c19b800b000601ec04285b7057a069c080846b01aa12e400640978016000c04280890126071418a807b0992023c002827510be0042049c00b0b690226042800b03c6016c01182751b6d02160058003010a008c044812900b606e408c868b04da16e40484089810a15bc0058a9104d20222048c301060a20b2044c337057a0554416400d801a09ba042c00b03c60a5400581e3000603540ec84f910be20b2021c4bd0085011e042804704a61fbc3ce814910110216129835080ef0464051406d805a06aa02bc1c3174a2e842fd805680d707cc4bb81cb1495015e0e1863504ba23f202aca910626015458d8245037e2e4a00fc149003d012e0588194808f33f410e8d4680870f4426f403d810600c40e18761173e17e45d04035826e008a018c031136a2f5c2fb8bd4806300c460e85fb183500c62fe85f91831007e3ce801f0062351c069888d00ee01ac12c810a8063007c0a388910f6a00c46718237100d007e0a3831b09a6007c01a87a70bd21b2c3c1878518ce1cec01e8c270c360c6c00f8c53019632dc023806b0032005457184b7049500f6232829f130e0ae412640358962186c08c8cfd1a8e1c4c170880708ba31540698c771b6e124411b80eb0636134c3ed87ff0f120fec1ff8197100601b41af8d9f01e6027a018c12305a60bb440280d701de16f416b82490f69007e00f81db0441007e00f8b31003e3194020401f83b600a200dc2db0036128424f803104ee09c400f82cf0ade00d200fc18309fa05dc055851f002e007c01e80f5093e125c223848f087a1ebc0d5809314c2104426d84ee807b060c1e8808b045610f424784db030613f405584a1093e127427781810279007e0258007089210f40c2861302ee060c0558017093e1274223848f0046010c12983d1011608f419d864b045606b450e899b19c200840cc83551475006e00d827105b5006e250848f007a04bc0488185005a106c00b82a90942127c20f84470896123c13b864f059e05dc03d801f002a060c01b805703560ecc04b80851466280c491816b00350216224843d0c26106c00b82a9010a022405440978892112c14c849f091e193c250826713de03443ee40898112025c1bd86730d921d2c0f78a4f0bf6281204bc9170bf624a2044c44908960a640508917122a242407380fc810b27e45068a15143e24642fd80a0807b02440c2841b002e0aa4224843d0096001c01e82770c2602140e18a0d142a287c04481990306246412f817713090226048804b000e070c4fc8185142a17ec20d801705522834469837b03062462042c449087a0614309849f091e193c02580070122106c4f88671142e291c15b88e105ae18c44648043149500f60258007030a106c00b82a9030604440428a331406254c4f88a3d12460dec082803d056e20c2042c091038600f2025c091005a05dc03d8109030608aa01ec1850836005c1548449089627e450689eb142a060c0bb81111232067c14c898506f60a1441540358942127c16782cb042200ca00bc0ff0206022401a841f012e00f40868089012e021402580170c5e106c292855b0e7203da025c0170c5e022400180ff007a2acc0448003013a03fc01e811d0896334400b80350836149420f843d079a01ec00a804b00d203ec4ca80b90c6a254c49181050f3903fe0448035083614940c28114813b09dc13880ff000602240818035083e) (q (ReplayFast.packedGroup 6 0xc00582dc802300140078935000d003e0028003001e12f442a8135001e001432485dd097a2154433864d001a00440f182530d3a356c34481270176111413a89d70029003e002800d001e000c1168d5b08f20482007c00f0006356c25f80bb004e0844071400f8976003c05d84cd0006053c009400f8076009a002c0170002001c011800d001e00441e383d7000602ec08f892500320afc010800480330b3c13d862912a9003e24680ba80171324003811f000600841d484f909e200142b781e900d62432002c025006e12a2000c027001600040118003003600641d4817f000e2f64624800f07ae047c62582890dea03b43084001804e000c006801b0002002c1298041045a07a4035807b00090006129800b001a000c00084f500a6087c55e81b3006602da000c2530016006c003800d0006059c63f881f0052021c03881cf11da00040208b210396304a014c00d008d006e2bf800680332f64028400d804e01840038009000600a4655801b008602ec0018019025a00340598012801b02ec003830112ae02ec00481850306001c180800300520034010886b000e000c011802b137a149442e841703661812015cd8d005e00c200cc0bb0012000c0038029001a047c180818300020614016812f021637042648023019e149400c8d8c8053047c016827304ee04bc26480cf05a1001e01a8029000e009c0058183000232dc00d80b30a3e008c264802b000500d6013800b0052008c1298034802b05c418c4007804e00a4548800b000e000c0148023004a005406284c9008a02ec01c8c59023201ba01cc0290006050408b80db012200f2003c0290046005400582530052000c01c80c5004613240228021031a086c01f8199000e00ae0158138808b036406981e509020bba014c02700920614022800b0052000c027804b030632da027c055004e0124022800b00ae060c0274057804e002c014800300b2000465b80a680ab009c0248185008a002c014800301ba012c4da8183045e013e0018001150e070c562404b8042096c0c1860f04ee07da024c045004e002c0148047800601041164045808a009a014c009067e002c43380470d12000c00588b30051011e265800b026a000a022c751017500a6014823e8087094c0134019803200c402b89b4807b183c6c680a7010500ee10880ba806b000c2638131002b00440c286ef02ee094c0c1800b0482056c001814d076602ec17080150632359c4898277011619243a680750afa0f441ea8095073200d40e686d10da608340148ba1150e2e5c0398b9c806b16b4061819906aa2d740fe8c14802b056c26385bb006a022c6c1812f002a1c7c1398867009201fc14c853b185d00d62dd815d04ee09c404280890c8d00560458d831a9a09cc07c845300b9004601e808f011600ec06284c7001210e4021858b0b1e0f44659801509422164095811b0ba200446a686f70f161c7c2f9836908b2120c2ac80690e21005601d800900860cfc12a804519660f1c1e8858f0b1600d401e808f0116031426380150d16001c0618024802b1a240668009196602ec311863f04f6023400a86f7125a32840b98767143a02d40c84045808600ec004833f006a02ec01e808f018a0954263830300220234095863f0bae1a2c0148024808700ec004803d04aa22cc014822c807b018401d4035801632ac313811f006900ee01e85d70076163c2c580c5078e32cc31e827f04660b1201ec03d0d06010c01d83c7007a163c2c580c504aa131c0ff86a5004a020421c808b011e062402a888d01be087400a863f036e1a2c13c8c4105aa0a3c148842906d211640b68482802b223406f84390dc609fc13d86f7002a1c7c069829108520da42418498808700ec1e3803d018a095426381ff0d4a02040128125187e18fc047808d044e01da01ec03d008600ea01ec03b0c7a131c1e883c704a200ec31e8641018a095426384a1036e09fa01dc03d0bae00ec33a825503c60204023827e807b00ec0ed86828077095411688a903b607fa012c025000d00de24d820b013100d603388bb05fe0bf413a891280570464053402780120cfa012c977037e289200cc03d006217f40e18760802f002401a400f8ade0142006c1850c1d0026007800b066e0024183800d004a274c15d8065003100260058337004a002400b800f0582000c13b800d025e132406340178006043c0074009801e000c087802b0006003c043800d004a05e4013818700160cdc00b82bd06020b0c160830f02ba249413e80cd00f60a5c060812d002a157c172803700d207ac1ab8045132a0b1451080090392279a015c00d0006003c0328019018d0096007800b066e005c14b85790aee00ec001400d801e005c005802500f6000c0e28315001a012c01580cf000a04b40958159095215dc14b85948097009400682788077071418a800d058a09e2004c993146a29244ef89f3148a0024299850d0e7900960058337001e000c0278519004a0a5c016810f019e13d4180805b10d6255a012c00b066e0bfc183800f0452013c28c8025000601ec14b802d019e08ac27a84f9099232dc02d879d0076029c52d812b01c20ccc025403b809e000c0078cb700160cdc181830705fe01ec072802d019e132428c829709ea016c3ce80170cee193c6c682770076296c32b81c911e1016e33d8078809f) (ReplayFast.packedGroup 2 0x1db1012000400284cb0292000c3ce40059022000400f801c800731dc4be8cb680031fbc0048005001e001c49a8005001a00040078046800302ec006800f004e08440088001006613c400184c50099000e006800f000e009c108803309ea0b0c08f80110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21698 : (runProg 6 (evenMask 217) (s21698,get4 s21698 0) p21698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h72 h78 h84 h90 h92 h94 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u81 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u63 := (R (R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120) u127 127)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s21698 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1163,(R Z6550 u92 92),Z1163,Z1163⟩,⟨Z2054,Z7799,Z2054,Z2054⟩,Z3075⟩,⟨⟨(R u65 Z232 65),(R (R Z5299 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,Z6814,Z1360,Z1360⟩,(R u107 Z2278 107),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u16 Z576 16),(R (R Z5864 u56 56) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1601,Z7419,Z1601,Z1601⟩,(R u49 Z2524 49),Z3639⟩,⟨⟨(R u84 Z1025 84),Z6356,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1859,(R Z7597 u94 94),Z1859,Z1859⟩,Z2751,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4968,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,(R Z6596 u94 94),Z1184,Z1184⟩,Z2155,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨Z342,(R (R Z5499 u56 56) u120 120),Z342,Z342⟩,⟨Z1423,(R Z6850 u94 94),Z1423,Z1423⟩,(R u109 Z2324 109),Z3413⟩,⟨⟨(R u109 Z657 109),Z6012,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u16 Z1628 16),Z7478,(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u113 Z2556 113),Z3713⟩,⟨⟨(R Z1064 u17 17),(R Z6412 u92 92),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1890,Z7626,Z1890,Z1890⟩,Z2787,(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5023,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,Z6680,Z1201,Z1201⟩,(R u107 Z2228 107),Z3195⟩,⟨⟨Z459,Z5670,Z459,Z459⟩,⟨Z1506,Z6874,Z1506,Z1506⟩,(R u109 Z2360 109),Z3501⟩,⟨⟨Z776,Z6152,Z776,Z776⟩,⟨Z1731,(R Z7534 u94 94),Z1731,Z1731⟩,(R u113 Z2617 113),Z3774⟩,⟨⟨Z1102,Z6444,Z1102,Z1102⟩,⟨Z1972,(R (R Z7738 u92 92) u94 94),Z1972,Z1972⟩,Z2952,(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z5225,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u90 Z1281 90),Z6787,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u43 Z2245 43),Z3264⟩,⟨⟨(R u90 Z505 90),Z5750,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1572,(R Z7140 u94 94),Z1572,Z1572⟩,(R Z2486 u80 80),Z3557⟩,⟨⟨Z954,Z6308,Z954,Z954⟩,⟨(R u107 Z1818 107),Z7562,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2682 49),Z3842⟩,⟨⟨(R u70 Z1140 70),Z6482,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2020 u47 47),(R Z7776 u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2993,(R (R Z4851 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R Z6568 u92 92),Z1167,Z1167⟩,⟨Z2077,Z7806,Z2077,Z2077⟩,Z3089⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z5308 u56 56) u120 120),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1371,(R Z6819 u92 92),Z1371,Z1371⟩,(R u45 Z2311 45),Z3320⟩,⟨⟨Z589,Z5974,Z589,Z589⟩,⟨Z1609,Z7433,Z1609,Z1609⟩,(R u49 Z2528 49),Z3654⟩,⟨⟨(R u84 Z1034 84),Z6372,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1873,(R Z7601 u94 94),Z1873,Z1873⟩,(R Z2757 u56 56),(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4977,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1188,Z6606,Z1188,Z1188⟩,Z2176,(R u109 Z3150 109)⟩,⟨⟨(R Z347 u72 72),Z5522,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1437 u20 20) u26 26),(R Z6855 u94 94),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,(R u109 Z2328 109),Z3439⟩,⟨⟨(R u109 Z664 109),Z6022,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u16 Z1637 16),(R Z7491 u92 92),(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R u49 Z2576 49),Z3719⟩,⟨⟨Z1070,Z6420,Z1070,Z1070⟩,⟨(R u109 Z1924 109),(R Z7648 u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2834 u120 120) u127 127),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5043 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z6696,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,(R u107 Z2233 107),(R Z3206 u94 94)⟩,⟨⟨(R u78 Z486 78),Z5711,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1514 u94 94),(R Z7073 u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 (R u78 Z2364 78) 109),Z3517⟩,⟨⟨(R u16 Z796 16),Z6182,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1755 u33 33),Z7541,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R (R Z2651 u20 20) u56 56),Z3797⟩,⟨⟨Z1110,(R Z6454 u92 92),Z1110,Z1110⟩,⟨Z1980,(R Z7744 u92 92),Z1980,Z1980⟩,(R Z2971 u26 26),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5248,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1287 90),Z6798,(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u43 Z2250 43),(R u63 Z3270 63)⟩,⟨⟨(R u107 Z542 107),(R (R Z5783 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1580,(R Z7217 u92 92),Z1580,Z1580⟩,(R u49 Z2496 49),Z3582⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6320,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u107 Z1830 107),(R Z7569 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2708 113),Z3858⟩,⟨⟨Z1150,Z6490,Z1150,Z1150⟩,⟨Z2029,(R Z7782 u94 94),Z2029,Z2029⟩,(R u63 (R u43 Z3018 43) 63),(R (R Z4860 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1176,(R Z6578 u94 94),Z1176,Z1176⟩,⟨(R (R Z2098 u72 72) u120 120),Z7822,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,(R Z3101 u92 92)⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z5426,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1399,Z6833,Z1399,Z1399⟩,(R u109 Z2315 109),Z3339⟩,⟨⟨(R Z615 u92 92),Z5982,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1620 u127 127),(R Z7453 u94 94),(R Z1620 u127 127),(R Z1620 u127 127)⟩,(R u49 Z2532 49),Z3675⟩,⟨⟨(R (R u84 Z1039 84) u92 92),Z6386,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1879,Z7608,Z1879,Z1879⟩,Z2778,(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5003,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,Z6634,Z1192,Z1192⟩,Z2201,Z3171⟩,⟨⟨(R Z351 u72 72),(R (R Z5577 u56 56) u120 120),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1468,Z6859,Z1468,Z1468⟩,(R u45 Z2332 45),Z3488⟩,⟨⟨Z724,Z6120,Z724,Z724⟩,⟨(R u16 Z1642 16),(R Z7503 u94 94),(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R u49 Z2587 49),Z3756⟩,⟨⟨(R Z1091 u81 81),Z6428,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1939 u97 97),Z7674,(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R Z2839 u127 127),(R (R Z4779 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5052 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1229,Z6708,Z1229,Z1229⟩,(R u107 Z2237 107),(R Z3210 u94 94)⟩,⟨⟨(R u78 Z496 78),(R (R Z5721 u56 56) u120 120),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1521,(R Z7097 u92 92),Z1521,Z1521⟩,(R u109 (R u107 Z2421 107) 109),Z3527⟩,⟨⟨(R (R (R Z905 u17 17) u20 20) u26 26),(R Z6198 u94 94),(R (R (R Z905 u17 17) u20 20) u26 26),(R (R (R Z905 u17 17) u20 20) u26 26)⟩,⟨(R Z1778 u97 97),Z7547,(R Z1778 u97 97),(R Z1778 u97 97)⟩,Z2662,Z3811⟩,⟨⟨(R u70 Z1124 70),Z6462,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1985 70),(R Z7754 u92 92),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R u90 Z2979 90),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5264 u56 56) u120 120),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1341 90),Z6802,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u107 Z2270 107),Z3277⟩,⟨⟨(R u107 Z551 107),(R (R Z5807 u56 56) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1586,(R (R Z7248 u92 92) u94 94),Z1586,Z1586⟩,(R u113 Z2507 113),Z3598⟩,⟨⟨(R u84 Z971 84),Z6336,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1847,(R (R Z7588 u92 92) u94 94),Z1847,Z1847⟩,(R u113 Z2718 113),Z3864⟩,⟨⟨Z1154,Z6518,Z1154,Z1154⟩,⟨Z2043,(R Z7788 u94 94),Z2043,Z2043⟩,(R u107 Z3041 107),(R (R Z4865 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4931,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1180,(R Z6588 u94 94),Z1180,Z1180⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7844,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3105⟩,⟨⟨(R Z321 u8 8),(R (R Z5460 u56 56) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1410 u92 92),(R Z6842 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2320 109),Z3357⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5994 u94 94),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1624 u127 127),Z7464,(R Z1624 u127 127),(R Z1624 u127 127)⟩,(R u113 Z2552 113),Z3707⟩,⟨⟨Z1044,Z6402,Z1044,Z1044⟩,⟨Z1886,Z7618,Z1886,Z1886⟩,(R Z2783 u120 120),(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5013,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1197,Z6648,Z1197,Z1197⟩,Z2206,Z3181⟩,⟨⟨(R u65 Z434 65),(R (R Z5582 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1489,Z6870,Z1489,Z1489⟩,(R u109 Z2356 109),Z3495⟩,⟨⟨Z767,(R Z6134 u94 94),Z767,Z767⟩,⟨(R (R Z1673 u92 92) u94 94),(R Z7523 u92 92),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,(R u113 Z2605 113),Z3763⟩,⟨⟨Z1096,Z6436,Z1096,Z1096⟩,⟨(R Z1965 u6 6),(R (R Z7734 u92 92) u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u113 Z2937 113),(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5211,Z141,Z141⟩,⟨Z1254,Z6751,Z1254,Z1254⟩,(R u107 Z2241 107),(R u63 (R Z3234 u47 47) 63)⟩,⟨⟨(R u90 Z501 90),(R (R Z5743 u56 56) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z7109 u94 94),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,Z2482,Z3547⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z6298,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R Z1782 u97 97),Z7553,(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u84 Z2670 84),Z3823⟩,⟨⟨(R u70 Z1131 70),Z6470,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1990,(R Z7765 u92 92),Z1990,Z1990⟩,(R u90 Z2987 90),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5273 u56 56) u120 120),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z6810,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,(R u107 Z2274 107),Z3306⟩,⟨⟨(R u107 Z558 107),(R (R Z5853 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u63 Z1591 63),(R Z7413 u92 92),(R u63 Z1591 63),(R u63 Z1591 63)⟩,(R u113 Z2515 113),Z3613⟩,⟨⟨(R u84 Z1018 84),Z6348,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1852,(R Z7592 u92 92),Z1852,Z1852⟩,(R u113 Z2726 113),Z3875⟩,⟨⟨Z1159,(R (R Z6534 u92 92) u94 94),Z1159,Z1159⟩,⟨Z2048,(R Z7795 u94 94),Z2048,Z2048⟩,Z3065,(R (R Z4877 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4886 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1164,(R Z6554 u92 92),Z1164,Z1164⟩,⟨Z2060,Z7801,Z2060,Z2060⟩,Z3076⟩,⟨⟨(R u65 Z233 65),Z5300,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1361,Z6815,Z1361,Z1361⟩,Z2294,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u16 Z577 16),Z5866,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1603,Z7422,Z1603,Z1603⟩,(R u49 Z2525 49),Z3641⟩,⟨⟨(R u84 Z1027 84),(R Z6364 u92 92),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1862,(R Z7598 u94 94),Z1862,Z1862⟩,Z2754,Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4971,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1185,(R Z6597 u94 94),Z1185,Z1185⟩,Z2172,(R u109 Z3137 109)⟩,⟨⟨Z343,(R (R Z5503 u56 56) u120 120),Z343,Z343⟩,⟨Z1432,(R Z6851 u94 94),Z1432,Z1432⟩,(R u109 Z2325 109),Z3417⟩,⟨⟨(R u109 Z659 109),Z6014,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1630,Z7482,Z1630,Z1630⟩,(R u113 Z2557 113),Z3715⟩,⟨⟨(R Z1065 u17 17),(R Z6414 u94 94),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u45 Z1892 45),Z7629,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u63 Z2804 63),(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5026,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1203,Z6682,Z1203,Z1203⟩,(R u107 Z2229 107),Z3198⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5694 u56 56) u120 120),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1507,Z6879,Z1507,Z1507⟩,(R u109 Z2361 109),Z3503⟩,⟨⟨(R u16 Z783 16),Z6156,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1742,(R Z7535 u94 94),Z1742,Z1742⟩,Z2626,Z3793⟩,⟨⟨Z1104,Z6446,Z1104,Z1104⟩,⟨(R u70 Z1973 70),(R (R Z7739 u92 92) u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2958,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z5231 u56 56) u120 120),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u90 Z1283 90),Z6793,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u43 Z2246 43),(R u63 Z3265 63)⟩,⟨⟨(R u43 Z519 43),(R (R Z5779 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u63 Z1576 63),(R Z7141 u94 94),(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R u49 Z2490 49),Z3559⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R Z6312 u92 92),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u107 Z1819 107),Z7564,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2688 49),Z3843⟩,⟨⟨(R Z1143 u94 94),Z6484,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2021 u47 47),(R Z7777 u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R u63 (R u43 Z3005 43) 63),(R (R Z4854 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4895 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1168,(R Z6572 u94 94),Z1168,Z1168⟩,⟨Z2080,Z7808,Z2080,Z2080⟩,Z3090⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z5419,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1385,(R Z6820 u94 94),Z1385,Z1385⟩,(R (R u45 Z2312 45) u47 47),Z3322⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5976,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1610,(R (R Z7444 u92 92) u94 94),Z1610,Z1610⟩,(R u49 Z2529 49),Z3671⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z6374,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1875,(R Z7602 u94 94),Z1875,Z1875⟩,Z2768,(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4993,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1189,Z6616,Z1189,Z1189⟩,Z2177,(R u109 Z3151 109)⟩,⟨⟨(R Z348 u72 72),Z5532,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1439 u20 20) u26 26),Z6856,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,Z2329,Z3460⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z6112,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1638,(R Z7492 u94 94),Z1638,Z1638⟩,(R u49 Z2577 49),Z3733⟩,⟨⟨Z1072,Z6422,Z1072,Z1072⟩,⟨(R u109 Z1925 109),(R Z7651 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2835 u120 120) u127 127),(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5045,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z6698,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,(R u107 Z2234 107),(R Z3207 u94 94)⟩,⟨⟨(R u90 Z488 90),Z5712,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1515 u94 94),Z7078,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 (R u78 Z2365 78) 109),Z3519⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z6184,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R Z1756 u33 33),Z7542,(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R Z2652 u20 20),Z3799⟩,⟨⟨Z1113,(R Z6456 u92 92),Z1113,Z1113⟩,⟨Z1981,(R Z7745 u92 92),Z1981,Z1981⟩,(R Z2972 u26 26),(R (R Z4818 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5251,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1290 90),Z6799,(R u90 Z1290 90),(R u90 Z1290 90)⟩,(R u43 Z2251 43),(R u63 Z3271 63)⟩,⟨⟨(R u107 Z545 107),(R (R Z5784 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u63 Z1581 63),Z7219,(R u63 Z1581 63),(R u63 Z1581 63)⟩,(R u49 Z2499 49),Z3585⟩,⟨⟨(R u84 Z967 84),Z6326,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1837,Z7574,Z1837,Z1837⟩,(R u113 Z2712 113),Z3859⟩,⟨⟨Z1151,(R Z6498 u94 94),Z1151,Z1151⟩,⟨Z2032,(R Z7783 u94 94),Z2032,Z2032⟩,(R u107 Z3028 107),(R (R Z4861 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4923,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1177,(R Z6580 u94 94),Z1177,Z1177⟩,⟨(R (R Z2099 u72 72) u120 120),Z7839,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,(R Z3102 u92 92)⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R (R Z5427 u56 56) u120 120),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1407 u92 92),(R (R Z6839 u92 92) u94 94),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2316 109),Z3351⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z5984,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1621 u127 127),(R Z7455 u94 94),(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u113 Z2549 113),Z3677⟩,⟨⟨(R (R u84 Z1040 84) u92 92),Z6388,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1882,Z7611,Z1882,Z1882⟩,Z2780,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5004,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z6638,Z1193,Z1193⟩,Z2202,Z3173⟩,⟨⟨Z352,Z5578,Z352,Z352⟩,⟨Z1469,Z6863,Z1469,Z1469⟩,(R u45 Z2334 45),Z3489⟩,⟨⟨(R u16 Z732 16),Z6122,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1644 16),Z7508,(R u16 Z1644 16),(R u16 Z1644 16)⟩,(R u49 Z2588 49),Z3758⟩,⟨⟨(R Z1093 u81 81),Z6430,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1943,(R Z7704 u94 94),Z1943,Z1943⟩,(R u49 Z2902 49),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5054,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1232 84),Z6735,(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u107 Z2238 107),(R u63 Z3220 63)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5722,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1523,(R Z7098 u94 94),Z1523,Z1523⟩,Z2435,Z3536⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6218,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1779 u97 97),Z7548,(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u84 Z2663 84),Z3813⟩,⟨⟨Z1125,Z6464,Z1125,Z1125⟩,⟨(R u70 Z1987 70),(R Z7755 u92 92),(R u70 Z1987 70),(R u70 Z1987 70)⟩,Z2983,(R (R Z4839 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z5268,Z194,Z194⟩,⟨(R u90 Z1342 90),Z6806,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u107 Z2271 107),Z3280⟩,⟨⟨(R u107 Z554 107),(R (R Z5812 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u63 Z1587 63),(R Z7253 u92 92),(R u63 Z1587 63),(R u63 Z1587 63)⟩,(R u113 Z2508 113),Z3599⟩,⟨⟨Z982,Z6340,Z982,Z982⟩,⟨Z1849,(R Z7589 u92 92),Z1849,Z1849⟩,(R u113 Z2719 113),Z3866⟩,⟨⟨Z1155,Z6520,Z1155,Z1155⟩,⟨Z2044,(R Z7789 u94 94),Z2044,Z2044⟩,(R u107 Z3045 107),(R (R Z4871 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4933 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,(R Z6590 u94 94),Z1181,Z1181⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7845,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z326,(R (R Z5469 u56 56) u120 120),Z326,Z326⟩,⟨(R Z1411 u92 92),(R Z6844 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2321 109),Z3359⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5996 u94 94),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1625,Z7467,Z1625,Z1625⟩,(R u113 Z2553 113),Z3708⟩,⟨⟨Z1056,Z6404,Z1056,Z1056⟩,⟨Z1887,Z7619,Z1887,Z1887⟩,(R Z2784 u120 120),(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5017 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1198,Z6670,Z1198,Z1198⟩,(R (R u43 Z2225 43) u47 47),Z3182⟩,⟨⟨(R u65 Z440 65),Z5653,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,Z6871,Z1490,Z1490⟩,(R u109 Z2357 109),Z3496⟩,⟨⟨(R Z772 u80 80),(R Z6136 u94 94),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z7525 u92 92),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,(R u113 Z2612 113),Z3765⟩,⟨⟨Z1097,Z6438,Z1097,Z1097⟩,⟨(R Z1967 u6 6),(R (R Z7735 u92 92) u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2942,(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z5219,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R Z1275 u17 17) u26 26),(R Z6755 u94 94),(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,Z2242,(R u63 (R Z3235 u47 47) 63)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z5745,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1541 u26 26),Z7114,(R Z1541 u26 26),(R Z1541 u26 26)⟩,(R Z2483 u80 80),Z3551⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z6300,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1784,Z7555,Z1784,Z1784⟩,(R u84 Z2674 84),Z3825⟩,⟨⟨(R u70 Z1133 70),Z6472,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1996,(R Z7771 u94 94),Z1996,Z1996⟩,(R u90 Z2988 90),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5282,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z6811,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,(R u107 Z2275 107),Z3309⟩,⟨⟨Z565,(R (R Z5858 u56 56) u120 120),Z565,Z565⟩,⟨(R u63 Z1592 63),(R Z7414 u94 94),(R u63 Z1592 63),(R u63 Z1592 63)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3632⟩,⟨⟨(R u84 Z1019 84),Z6350,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1853,(R Z7593 u92 92),Z1853,Z1853⟩,Z2731,Z3876⟩,⟨⟨Z1160,(R (R Z6536 u92 92) u94 94),Z1160,Z1160⟩,⟨Z2049,(R Z7796 u94 94),Z2049,Z2049⟩,Z3067,(R (R Z4878 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4889 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1165,(R Z6558 u92 92),Z1165,Z1165⟩,⟨(R (R Z2072 u8 8) u56 56),Z7803,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,Z3077⟩,⟨⟨(R u65 Z237 65),(R (R Z5303 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1362,Z6816,Z1362,Z1362⟩,(R u45 Z2301 45),(R Z3316 u120 120)⟩,⟨⟨Z579,Z5906,Z579,Z579⟩,⟨Z1604,(R Z7425 u94 94),Z1604,Z1604⟩,(R u49 Z2526 49),Z3652⟩,⟨⟨(R u84 Z1028 84),(R Z6366 u94 94),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1866,(R Z7599 u94 94),Z1866,Z1866⟩,(R Z2755 u56 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4974,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,(R Z6598 u94 94),Z1186,Z1186⟩,Z2173,(R u109 Z3139 109)⟩,⟨⟨Z344,(R (R Z5504 u56 56) u120 120),Z344,Z344⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z6853 u94 94),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,(R u109 Z2326 109),Z3432⟩,⟨⟨(R u109 Z660 109),Z6016,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u16 Z1631 16),Z7485,(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u113 Z2558 113),Z3716⟩,⟨⟨(R Z1067 u17 17),(R Z6416 u94 94),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R u45 Z1899 45),Z7632,(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u63 Z2807 63),(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5032 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z6692,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,(R u107 Z2230 107),Z3201⟩,⟨⟨(R Z483 u26 26),(R (R Z5698 u56 56) u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1510,Z6880,Z1510,Z1510⟩,(R u109 (R u78 Z2362 78) 109),Z3505⟩,⟨⟨(R u16 Z784 16),Z6160,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1749,(R Z7536 u94 94),Z1749,Z1749⟩,Z2628,Z3794⟩,⟨⟨Z1106,Z6448,Z1106,Z1106⟩,⟨(R u70 Z1976 70),(R (R Z7740 u92 92) u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2960,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5233,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1284 90),(R Z6796 u92 92),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u43 Z2248 43),(R u63 Z3267 63)⟩,⟨⟨(R u43 Z522 43),Z5780,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1578,(R Z7142 u94 94),Z1578,Z1578⟩,(R u49 Z2491 49),Z3575⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R Z6314 u94 94),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u107 Z1827 107),Z7567,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2694 49),Z3847⟩,⟨⟨Z1148,Z6486,Z1148,Z1148⟩,⟨Z2025,(R Z7779 u94 94),Z2025,Z2025⟩,(R u43 Z3009 43),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4896 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1172,(R Z6574 u94 94),Z1172,Z1172⟩,⟨Z2086,Z7813,Z2086,Z2086⟩,Z3095⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z5420,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1397,Z6823,Z1397,Z1397⟩,(R u109 Z2313 109),Z3324⟩,⟨⟨(R Z613 u80 80),Z5978,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1612,(R Z7449 u92 92),Z1612,Z1612⟩,(R u49 Z2530 49),Z3672⟩,⟨⟨(R (R u84 Z1037 84) u92 92),Z6382,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1876,(R Z7604 u94 94),Z1876,Z1876⟩,Z2769,(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4998 u56 56) u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1190,Z6620,Z1190,Z1190⟩,Z2178,(R Z3153 u127 127)⟩,⟨⟨(R Z349 u72 72),Z5533,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1466,Z6857,Z1466,Z1466⟩,(R u45 Z2330 45),Z3463⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z6116,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u16 Z1639 16),Z7496,(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u49 Z2578 49),Z3735⟩,⟨⟨(R Z1089 u81 81),Z6424,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u109 Z1930 109),(R Z7656 u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2837 u120 120) u127 127),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5047 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z6700,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,(R u107 Z2235 107),(R Z3208 u94 94)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5714,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1516 u94 94),(R Z7086 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 (R u107 Z2409 107) 109),Z3521⟩,⟨⟨Z883,Z6186,Z883,Z883⟩,⟨Z1768,Z7544,Z1768,Z1768⟩,(R (R Z2653 u20 20) u56 56),Z3800⟩,⟨⟨(R Z1118 u6 6),(R Z6458 u94 94),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨(R u70 Z1982 70),(R Z7748 u92 92),(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2973,(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z182,(R (R Z5254 u56 56) u120 120),Z182,Z182⟩,⟨Z1292,Z6800,Z1292,Z1292⟩,(R u43 Z2252 43),(R u63 Z3274 63)⟩,⟨⟨(R u107 Z547 107),Z5786,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u63 Z1582 63),Z7226,(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3586⟩,⟨⟨(R u84 Z968 84),Z6332,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1840,Z7575,Z1840,Z1840⟩,(R u113 Z2713 113),Z3860⟩,⟨⟨Z1152,Z6506,Z1152,Z1152⟩,⟨Z2035,(R Z7784 u94 94),Z2035,Z2035⟩,(R u107 Z3033 107),(R (R Z4863 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4928,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1178,(R Z6582 u94 94),Z1178,Z1178⟩,⟨(R (R Z2100 u72 72) u120 120),Z7841,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,(R Z3103 u92 92)⟩,⟨⟨Z300,(R (R Z5450 u56 56) u120 120),Z300,Z300⟩,⟨(R Z1408 u92 92),(R Z6840 u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2317 109),Z3352⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z5986,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1622 u127 127),(R Z7457 u94 94),(R Z1622 u127 127),(R Z1622 u127 127)⟩,(R u113 Z2550 113),Z3684⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z6392,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1884,Z7613,Z1884,Z1884⟩,(R Z2781 u120 120),(R (R Z4743 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5006,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1194,Z6640,Z1194,Z1194⟩,Z2203,Z3176⟩,⟨⟨(R u1 Z408 1),Z5579,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1470,Z6866,Z1470,Z1470⟩,(R u45 Z2335 45),Z3491⟩,⟨⟨(R Z750 u47 47),Z6124,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1660,Z7518,Z1660,Z1660⟩,(R u113 Z2602 113),Z3759⟩,⟨⟨(R Z1094 u81 81),Z6432,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1949,Z7708,Z1949,Z1949⟩,Z2916,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5208,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1238 84),(R Z6739 u94 94),(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u107 Z2239 107),(R u63 Z3229 63)⟩,⟨⟨(R u78 Z498 78),(R (R Z5734 u56 56) u120 120),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1528,Z7102,Z1528,Z1528⟩,(R u16 Z2455 16),Z3545⟩,⟨⟨(R (R (R Z907 u17 17) u20 20) u26 26),Z6220,(R (R (R Z907 u17 17) u20 20) u26 26),(R (R (R Z907 u17 17) u20 20) u26 26)⟩,⟨(R Z1780 u97 97),Z7550,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u84 Z2664 84),Z3817⟩,⟨⟨(R u70 Z1127 70),Z6466,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1988 70),(R Z7759 u92 92),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2984,(R (R Z4841 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5269,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1343 90),(R Z6808 u92 92),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u107 Z2272 107),Z3302⟩,⟨⟨(R u107 Z556 107),(R (R Z5828 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u63 Z1588 63),(R Z7264 u94 94),(R u63 Z1588 63),(R u63 Z1588 63)⟩,(R u113 Z2511 113),Z3601⟩,⟨⟨(R Z988 u81 81),Z6344,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1850,(R Z7590 u92 92),Z1850,Z1850⟩,(R u113 Z2720 113),Z3868⟩,⟨⟨Z1157,Z6524,Z1157,Z1157⟩,⟨Z2046,(R Z7790 u94 94),Z2046,Z2046⟩,Z3052,(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4960,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,(R Z6592 u94 94),Z1182,Z1182⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7851,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z340,Z5491,Z340,Z340⟩,⟨Z1419,(R Z6848 u94 94),Z1419,Z1419⟩,(R u109 Z2322 109),Z3385⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z6006,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1626,Z7475,Z1626,Z1626⟩,(R u113 Z2554 113),Z3710⟩,⟨⟨Z1057,Z6406,Z1057,Z1057⟩,⟨Z1888,Z7622,Z1888,Z1888⟩,Z2785,(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5018,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1199,Z6674,Z1199,Z1199⟩,(R u107 Z2226 107),Z3186⟩,⟨⟨(R u65 Z449 65),Z5660,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,Z6872,Z1503,Z1503⟩,(R u109 Z2358 109),Z3498⟩,⟨⟨(R Z773 u80 80),Z6140,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z7527 u92 92),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R u113 Z2614 113),Z3767⟩,⟨⟨Z1099,Z6440,Z1099,Z1099⟩,⟨(R Z1969 u6 6),(R (R Z7736 u92 92) u94 94),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2946,(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5223,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1276 u17 17) u26 26),Z6758,(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,(R u43 Z2243 43),(R u63 (R Z3236 u47 47) 63)⟩,⟨⟨(R u78 Z503 78),(R (R Z5747 u56 56) u120 120),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z7133 u92 92),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,(R Z2484 u80 80),Z3553⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z6302,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u43 Z1789 43),Z7556,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2675 u120 120),Z3830⟩,⟨⟨Z1134,Z6478,Z1134,Z1134⟩,⟨Z2006,(R Z7772 u94 94),Z2006,Z2006⟩,(R u90 Z2990 90),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5288 u56 56) u120 120),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z6812,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,(R u107 Z2276 107),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z567,Z5860,Z567,Z567⟩,⟨Z1599,Z7415,Z1599,Z1599⟩,Z2522,Z3633⟩,⟨⟨(R u84 Z1021 84),Z6352,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1856,(R Z7595 u92 92),Z1856,Z1856⟩,Z2734,Z3878⟩,⟨⟨Z1161,(R Z6540 u92 92),Z1161,Z1161⟩,⟨Z2050,Z7797,Z2050,Z2050⟩,Z3070,(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1166,(R Z6560 u92 92),Z1166,Z1166⟩,⟨Z2076,Z7804,Z2076,Z2076⟩,Z3083⟩,⟨⟨(R u65 Z239 65),(R (R Z5307 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1365,Z6817,Z1365,Z1365⟩,(R u45 Z2310 45),Z3318⟩,⟨⟨(R u16 Z582 16),Z5960,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1606,Z7430,Z1606,Z1606⟩,(R u49 Z2527 49),Z3653⟩,⟨⟨(R u84 Z1031 84),(R Z6368 u94 94),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1869,(R Z7600 u94 94),Z1869,Z1869⟩,(R Z2756 u56 56),Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4976,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,(R Z6600 u94 94),Z1187,Z1187⟩,Z2175,(R u109 Z3141 109)⟩,⟨⟨Z346,Z5521,Z346,Z346⟩,⟨(R (R Z1435 u20 20) u26 26),(R Z6854 u94 94),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,(R u109 Z2327 109),Z3434⟩,⟨⟨(R u109 Z663 109),Z6020,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1636,Z7489,Z1636,Z1636⟩,Z2575,Z3718⟩,⟨⟨(R Z1068 u17 17),Z6418,(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨(R u109 Z1918 109),(R (R Z7643 u92 92) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2810 u56 56),(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5037,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z6694,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,(R u107 Z2232 107),Z3205⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5705,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1513 u94 94),Z7069,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2363 109),Z3506⟩,⟨⟨(R u16 Z787 16),Z6168,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1754 u33 33),(R Z7538 u94 94),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R (R Z2650 u20 20) u56 56),Z3795⟩,⟨⟨Z1108,Z6450,Z1108,Z1108⟩,⟨(R u70 Z1979 70),(R Z7743 u92 92),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R Z2968 u26 26),(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,Z5247,Z176,Z176⟩,⟨(R u90 Z1286 90),(R Z6797 u94 94),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u43 Z2249 43),(R u63 Z3268 63)⟩,⟨⟨(R u43 Z531 43),Z5781,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u63 Z1579 63),(R Z7144 u94 94),(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u49 Z2495 49),Z3581⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R Z6316 u94 94),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u107 Z1828 107),(R Z7568 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2700 49),Z3854⟩,⟨⟨Z1149,Z6488,Z1149,Z1149⟩,⟨Z2026,(R Z7781 u94 94),Z2026,Z2026⟩,(R u43 Z3015 43),(R (R Z4859 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1175,(R Z6576 u94 94),Z1175,Z1175⟩,⟨(R Z2097 u72 72),Z7815,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z5421,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1398,Z6825,Z1398,Z1398⟩,(R u109 Z2314 109),Z3328⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z5980,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1615,(R Z7452 u92 92),Z1615,Z1615⟩,(R u49 Z2531 49),Z3674⟩,⟨⟨(R u84 Z1038 84),Z6384,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1877,Z7607,Z1877,Z1877⟩,Z2777,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z5000,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1191,Z6624,Z1191,Z1191⟩,Z2179,Z3158⟩,⟨⟨(R Z350 u72 72),(R (R Z5547 u56 56) u120 120),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1467,Z6858,Z1467,Z1467⟩,(R u45 Z2331 45),Z3473⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z6118,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u16 Z1641 16),Z7497,(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u49 Z2579 49),Z3737⟩,⟨⟨(R Z1090 u81 81),Z6426,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u109 Z1931 109),(R Z7659 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2838 u120 120) u127 127),(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5051 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1228 84),Z6702,(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R u107 Z2236 107),(R Z3209 u94 94)⟩,⟨⟨(R u78 Z492 78),Z5715,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1517 u94 94),Z7095,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3525⟩,⟨⟨(R (R (R Z904 u17 17) u20 20) u26 26),Z6188,(R (R (R Z904 u17 17) u20 20) u26 26),(R (R (R Z904 u17 17) u20 20) u26 26)⟩,⟨Z1772,Z7546,Z1772,Z1772⟩,(R (R Z2654 u20 20) u56 56),Z3810⟩,⟨⟨Z1122,(R Z6460 u94 94),Z1122,Z1122⟩,⟨(R u70 Z1984 70),(R Z7750 u92 92),(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2978,(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5258,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1306 u81 81),Z6801,(R Z1306 u81 81),(R Z1306 u81 81)⟩,(R u107 Z2269 107),Z3276⟩,⟨⟨(R u107 Z548 107),(R (R Z5792 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u63 Z1585 63),(R Z7228 u92 92),(R u63 Z1585 63),(R u63 Z1585 63)⟩,(R u113 Z2506 113),Z3591⟩,⟨⟨(R u84 Z970 84),Z6334,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1841,Z7577,Z1841,Z1841⟩,(R u113 Z2714 113),Z3861⟩,⟨⟨Z1153,Z6514,Z1153,Z1153⟩,⟨Z2038,(R Z7786 u94 94),Z2038,Z2038⟩,(R u107 Z3035 107),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4929,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1179,(R Z6586 u94 94),Z1179,Z1179⟩,⟨(R (R Z2101 u72 72) u120 120),Z7842,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,(R Z3104 u92 92)⟩,⟨⟨Z320,Z5451,Z320,Z320⟩,⟨(R Z1409 u92 92),(R Z6841 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2318 109),Z3355⟩,⟨⟨(R u45 Z634 45),(R Z5990 u92 92),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1623 u127 127),(R Z7460 u94 94),(R Z1623 u127 127),(R Z1623 u127 127)⟩,(R u113 Z2551 113),Z3694⟩,⟨⟨Z1042,Z6394,Z1042,Z1042⟩,⟨Z1885,Z7617,Z1885,Z1885⟩,(R Z2782 u120 120),(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5009,Z88,Z88⟩,⟨Z1196,Z6646,Z1196,Z1196⟩,Z2204,Z3179⟩,⟨⟨(R u1 Z414 1),(R (R Z5581 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,Z6869,Z1471,Z1471⟩,(R u45 Z2337 45),Z3493⟩,⟨⟨Z764,(R Z6132 u92 92),Z764,Z764⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R Z7522 u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,(R u113 Z2603 113),Z3760⟩,⟨⟨Z1095,Z6434,Z1095,Z1095⟩,⟨Z1955,(R (R Z7733 u92 92) u94 94),Z1955,Z1955⟩,(R u113 Z2928 113),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z5210,Z139,Z139⟩,⟨(R (R Z1251 u72 72) u120 120),Z6742,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u107 Z2240 107),(R u63 (R Z3232 u47 47) 63)⟩,⟨⟨(R u90 Z499 90),(R (R Z5739 u56 56) u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1534,Z7103,Z1534,Z1534⟩,(R Z2456 u47 47),Z3546⟩,⟨⟨(R (R Z908 u17 17) u26 26),Z6296,(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R Z1781 u97 97),Z7552,(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u84 Z2669 84),Z3818⟩,⟨⟨Z1128,Z6468,Z1128,Z1128⟩,⟨(R u70 Z1989 70),(R Z7764 u92 92),(R u70 Z1989 70),(R u70 Z1989 70)⟩,(R u90 Z2985 90),(R (R Z4844 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5271,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1353 90),(R Z6809 u94 94),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u107 Z2273 107),Z3303⟩,⟨⟨(R u107 Z557 107),Z5844,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u63 Z1590 63),Z7411,(R u63 Z1590 63),(R u63 Z1590 63)⟩,(R u113 Z2512 113),Z3602⟩,⟨⟨(R u84 Z1016 84),Z6346,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1851,(R Z7591 u92 92),Z1851,Z1851⟩,(R u113 Z2725 113),Z3874⟩,⟨⟨Z1158,(R (R Z6533 u92 92) u94 94),Z1158,Z1158⟩,⟨Z2047,(R Z7793 u94 94),Z2047,Z2047⟩,Z3063,(R (R Z4873 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4962 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1183,(R Z6594 u94 94),Z1183,Z1183⟩,(R u109 (R u107 Z2141 107) 109),(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨Z341,(R (R Z5495 u56 56) u120 120),Z341,Z341⟩,⟨Z1420,(R Z6849 u94 94),Z1420,Z1420⟩,(R u109 Z2323 109),Z3388⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z6008,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1627,Z7477,Z1627,Z1627⟩,(R u113 Z2555 113),Z3712⟩,⟨⟨(R Z1063 u17 17),(R Z6410 u92 92),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1889,Z7625,Z1889,Z1889⟩,(R Z2786 u120 120),(R (R Z4748 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5019,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,Z6676,Z1200,Z1200⟩,(R u107 Z2227 107),Z3189⟩,⟨⟨Z455,Z5661,Z455,Z455⟩,⟨Z1505,Z6873,Z1505,Z1505⟩,(R u109 (R u78 Z2359 78) 109),Z3500⟩,⟨⟨(R Z774 u80 80),Z6148,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R Z7533 u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,(R u113 Z2616 113),Z3771⟩,⟨⟨Z1100,Z6442,Z1100,Z1100⟩,⟨Z1970,(R (R Z7737 u92 92) u94 94),Z1970,Z1970⟩,Z2949,(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5224,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1278 u17 17) u26 26),Z6760,(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,(R u43 Z2244 43),(R u63 (R Z3237 u47 47) 63)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5748 u56 56) u120 120),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z7138 u94 94),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,(R Z2485 u80 80),Z3555⟩,⟨⟨Z936,Z6304,Z936,Z936⟩,⟨(R u107 Z1815 107),Z7557,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2681,Z3837⟩,⟨⟨(R u70 Z1137 70),Z6480,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2012,(R Z7775 u94 94),Z2012,Z2012⟩,(R u90 Z2991 90),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5289,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z6813,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,(R u107 Z2277 107),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨Z568,(R (R Z5863 u56 56) u120 120),Z568,Z568⟩,⟨Z1600,Z7417,Z1600,Z1600⟩,(R u49 Z2523 49),Z3635⟩,⟨⟨(R u84 Z1022 84),Z6354,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1858,(R Z7596 u92 92),Z1858,Z1858⟩,Z2742,Z3880⟩,⟨⟨Z1162,(R Z6542 u92 92),Z1162,Z1162⟩,⟨Z2051,Z7798,Z2051,Z2051⟩,Z3073,(R (R Z4880 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21698 ok21698)
