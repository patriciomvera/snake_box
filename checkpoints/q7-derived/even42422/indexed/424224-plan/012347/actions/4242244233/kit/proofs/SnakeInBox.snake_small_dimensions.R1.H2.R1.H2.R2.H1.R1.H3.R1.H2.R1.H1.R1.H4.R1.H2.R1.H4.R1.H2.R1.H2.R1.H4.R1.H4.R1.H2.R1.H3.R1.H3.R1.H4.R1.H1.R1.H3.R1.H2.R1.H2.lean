import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s27567 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 202053) (lf 3589) (lf 3589)) (node (lf 5372024290913567754) (lf 15413589069848) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31327621829) (lf 14523736024072) (lf 31327621829) (lf 31327621829)) (node (lf 29153899) (lf 6697969033705486) (lf 29153899) (lf 29153899))) (node (node (lf 13764334260870) (lf 215421) (lf 13764334260870) (lf 13764334260870)) (node (lf 46487696) (lf 17477865592860) (lf 46487696) (lf 46487696)) (node (lf 13040392721) (lf 16246160021542) (lf 13040392721) (lf 13040392721)) (node (lf 17624191848624) (lf 6909079025907754) (lf 17624191848624) (lf 17624191848624))) (node (node (lf 27955371144) (lf 33855407662) (lf 27955371144) (lf 27955371144)) (node (lf 8202774059) (lf 8878302755313694) (lf 8202774059) (lf 8202774059)) (node (lf 25473561) (lf 15971293122640) (lf 25473561) (lf 25473561)) (node (lf 66975467) (lf 9023579756747836) (lf 66975467) (lf 66975467))) (node (node (lf 16005653) (lf 17474107494416) (lf 16005653) (lf 16005653)) (node (lf 17062196783) (lf 8951422158153772) (lf 17062196783) (lf 17062196783)) (node (lf 17622443342040) (lf 8177086256685064) (lf 17622443342040) (lf 17622443342040)) (lf 198925))) (node (node (node (lf 68101) (lf 201041) (lf 68101) (lf 68101)) (node (lf 8200149517) (lf 7471889128649752) (lf 8200149517) (lf 8200149517)) (node (lf 53843595) (lf 28369254412) (lf 53843595) (lf 53843595)) (node (lf 12815647313020972) (lf 6626776460582932) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 4830535838627795972) (lf 14044983498768) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 15719492147) (lf 14592710305820) (lf 15719492147) (lf 15719492147)) (node (lf 54893201) (lf 16795916888106) (lf 54893201) (lf 54893201)) (node (lf 64349909) (lf 9023989657692202) (lf 64349909) (lf 64349909))) (node (node (lf 11422413333) (lf 14183643782220) (lf 11422413333) (lf 11422413333)) (node (lf 8809175004832938) (lf 7895889108576286) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 38427) (lf 12112894105608) (lf 38427) (lf 38427)) (node (lf 9024618900863164) (lf 9023448223373416) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 15901) (lf 7260369503938576) (lf 15901) (lf 15901)) (node (lf 16546353) (lf 17347405463598) (lf 16546353) (lf 16546353)) (node (lf 124651) (lf 12939141589004) (lf 124651) (lf 124651)) (lf 202023))) (node (node (node (lf 10231303) (lf 217441) (lf 10231303) (lf 10231303)) (node (lf 6589011471) (lf 12390725860380) (lf 6589011471) (lf 6589011471)) (node (lf 29717011141) (lf 15349981936654) (lf 29717011141) (lf 29717011141)) (node (lf 122479) (lf 6274935152992294) (lf 122479) (lf 122479))) (node (node (lf 27821153927) (lf 17343520503832) (lf 27821153927) (lf 27821153927)) (node (lf 92821) (lf 15418152481820) (lf 92821) (lf 92821)) (node (lf 32939281045) (lf 16246163167282) (lf 32939281045) (lf 32939281045)) (node (lf 33353331) (lf 9020691928090672) (lf 33353331) (lf 33353331))) (node (node (lf 14592727393412) (lf 7188076613873680) (lf 14592727393412) (lf 14592727393412)) (node (lf 16017949) (lf 14595394670632) (lf 16017949) (lf 16017949)) (node (lf 8811378329097370) (lf 7329775102217224) (lf 8811378329097370) (lf 8811378329097370)) (lf 9024756340341950)) (node (node (lf 26147) (lf 8880499899537424) (lf 26147) (lf 26147)) (node (lf 5840188786643076100) (lf 7895892329801782) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62245573) (lf 15966568210444) (lf 62245573) (lf 62245573)) (lf 201009))) (node (node (node (lf 4757210232804084740) (lf 204141) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 14910508559) (lf 27400359964) (lf 14910508559) (lf 14910508559)) (node (lf 32132931275) (lf 14526155098132) (lf 32132931275) (lf 32132931275)) (node (lf 62771921) (lf 8597928361883686) (lf 62771921) (lf 62771921))) (node (node (lf 10876100105) (lf 30115938332) (lf 10876100105) (lf 10876100105)) (node (lf 50163367) (lf 17344989535260) (lf 50163367) (lf 50163367)) (node (lf 111303) (lf 17622165946428) (lf 111303) (lf 111303)) (node (lf 64344793) (lf 8386962519522364) (lf 64344793) (lf 64344793))) (node (node (lf 40185481) (lf 14587878455312) (lf 40185481) (lf 40185481)) (node (lf 17342724139180) (lf 7893691964352556) (lf 17342724139180) (lf 17342724139180)) (node (lf 66435797) (lf 6697281033626632) (lf 66435797) (lf 66435797)) (lf 67500769)) (node (node (lf 47795846) (lf 12802238986264) (lf 47795846) (lf 47795846)) (node (lf 60658375) (lf 8952251086848076) (lf 60658375) (lf 60658375)) (node (lf 64868007) (lf 14319978842124) (lf 64868007) (lf 64868007)) (lf 220471)))) (node (node (node (node (lf 4650039322884967428) (lf 211273) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 25009673866) (lf 7893139524179992) (lf 25009673866) (lf 25009673866)) (node (lf 31325522569) (lf 14526151952392) (lf 31325522569) (lf 31325522569)) (node (lf 65919723) (lf 8316450161850382) (lf 65919723) (lf 65919723))) (node (node (lf 7084555) (lf 213375) (lf 7084555) (lf 7084555)) (node (lf 5516420680164066322) (lf 26862443548) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 11828556983210000) (lf 16797526452262) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 17623922352304) (lf 8386822664648746) (lf 17623922352304) (lf 17623922352304))) (node (node (lf 27963499144) (lf 14044993460278) (lf 27963499144) (lf 27963499144)) (node (lf 5660817894048293914) (lf 15414394379294) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 111317) (lf 16386429344872) (lf 111317) (lf 111317)) (node (lf 129661) (lf 9020693807138878) (lf 129661) (lf 129661))) (node (node (lf 81439) (lf 7893138450438160) (lf 81439) (lf 81439)) (node (lf 17062194719) (lf 15417347172398) (lf 17062194719) (lf 17062194719)) (node (lf 54885) (lf 9021511193108488) (lf 54885) (lf 54885)) (lf 208141))) (node (node (node (lf 5511685) (lf 217429) (lf 5511685) (lf 5511685)) (node (lf 10559441249522700) (lf 7472851201331224) (lf 10559441249522700) (lf 10559441249522700)) (node (lf 105037) (lf 28371355660) (lf 105037) (lf 105037)) (node (lf 62248653) (lf 6909076073117716) (lf 62248653) (lf 62248653))) (node (node (lf 73231) (lf 20410284056) (lf 73231) (lf 73231)) (node (lf 10844766129644564) (lf 12806265531420) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 59089553) (lf 14525357128752) (lf 59089553) (lf 59089553)) (node (lf 32947153589) (lf 6909079831214128) (lf 32947153589) (lf 32947153589))) (node (node (lf 4974933053048890372) (lf 14596229081166) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8809174868251802) (lf 12530044393512) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 113363) (lf 14311925749768) (lf 113363) (lf 113363)) (lf 130687)) (node (node (lf 15889) (lf 8949219376785424) (lf 15889) (lf 15889)) (node (lf 66111) (lf 7893830477048884) (lf 66111) (lf 66111)) (node (lf 117349) (lf 12941557517324) (lf 117349) (lf 117349)) (lf 197931))) (node (node (node (lf 52236935) (lf 197987) (lf 52236935) (lf 52236935)) (node (lf 14911036967) (lf 14039999593500) (lf 14911036967) (lf 14911036967)) (node (lf 15146256012484) (lf 16385203297294) (lf 15146256012484) (lf 15146256012484)) (node (lf 17074789935) (lf 7330466323521574) (lf 17074789935) (lf 17074789935))) (node (node (lf 10877042234502) (lf 51141660) (lf 10877042234502) (lf 10877042234502)) (node (lf 64322229) (lf 14183076237340) (lf 64322229) (lf 64322229)) (node (lf 8599858840176788) (lf 14526165583932) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 130807) (lf 9023440707180592) (lf 130807) (lf 130807))) (node (node (lf 40185491) (lf 8876926486720528) (lf 40185491) (lf 40185491)) (node (lf 32799261) (lf 15421642156072) (lf 32799261) (lf 32799261)) (node (lf 32817757) (lf 6907837511914504) (lf 32817757) (lf 32817757)) (lf 131713)) (node (node (lf 60123781) (lf 8951006083193872) (lf 60123781) (lf 60123781)) (node (lf 30789702341) (lf 7895892866672698) (lf 30789702341) (lf 30789702341)) (node (lf 117445) (lf 15966836646924) (lf 117445) (lf 117445)) (lf 199987))) (node (node (node (lf 4758337233298133510) (lf 205711) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 5444222897855679502) (lf 33855393820) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 7825252091006094) (lf 16383594257428) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 62759601) (lf 9020690585913382) (lf 62759601) (lf 62759601))) (node (node (lf 10876099081) (lf 26213899294) (lf 10876099081) (lf 10876099081)) (node (lf 25683650215) (lf 17483234322460) (lf 25683650215) (lf 25683650215)) (node (lf 126675) (lf 15972899016766) (lf 126675) (lf 126675)) (node (lf 131801) (lf 8317006091683900) (lf 131801) (lf 131801))) (node (node (lf 79387) (lf 10877016751120) (lf 79387) (lf 79387)) (node (lf 16545327) (lf 8878991829134380) (lf 16545327) (lf 16545327)) (node (lf 48719) (lf 8175711867140104) (lf 48719) (lf 48719)) (lf 199939)) (node (node (lf 30917873286) (lf 14588952197144) (lf 30917873286) (lf 30917873286)) (node (lf 8106588688450694) (lf 8881883415887956) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 24753131276360) (lf 16383181627404) (lf 24753131276360) (lf 24753131276360)) (lf 219451)))) (node (node (node (node (lf 99973) (lf 212301) (lf 99973) (lf 99973)) (node (lf 31455794826) (lf 12802238995480) (lf 31455794826) (lf 31455794826)) (node (lf 7614145052117128) (lf 16246152157192) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772939) (lf 8317824551395342) (lf 62772939) (lf 62772939))) (node (node (lf 44906123) (lf 221567) (lf 44906123) (lf 44906123)) (node (lf 25146254995) (lf 30089960476) (lf 25146254995) (lf 25146254995)) (node (lf 28105872017) (lf 14523744937002) (lf 28105872017) (lf 28105872017)) (node (lf 65922739) (lf 8316591358901290) (lf 65922739) (lf 65922739))) (node (node (lf 47003283) (lf 17480967322678) (lf 47003283) (lf 47003283)) (node (lf 25685227163) (lf 7893690085304350) (lf 25685227163) (lf 25685227163)) (node (lf 59093657) (lf 16799286225004) (lf 59093657) (lf 59093657)) (node (lf 16807942717) (lf 9023442586228798) (lf 16807942717) (lf 16807942717))) (node (node (lf 25677344399) (lf 12801165253648) (lf 25677344399) (lf 25677344399)) (node (lf 34275686047) (lf 14181197181998) (lf 34275686047) (lf 34275686047)) (node (lf 6381115388755739682) (lf 9023572777425928) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 205077))) (node (node (node (lf 70277) (lf 214359) (lf 70277) (lf 70277)) (node (lf 49633963) (lf 8880500973279256) (lf 49633963) (lf 49633963)) (node (lf 10891856397) (lf 31730751500) (lf 10891856397) (lf 10891856397)) (node (lf 62245581) (lf 8175850916707348) (lf 62245581) (lf 62245581))) (node (node (lf 10615529999) (lf 20418681880) (lf 10615529999) (lf 10615529999)) (node (lf 47539861) (lf 14592978742300) (lf 47539861) (lf 47539861)) (node (lf 108227) (lf 16246162642992) (lf 108227) (lf 108227)) (node (lf 64342741) (lf 8386823469955120) (lf 64342741) (lf 64342741))) (node (node (lf 28635900563) (lf 15421668114516) (lf 28635900563) (lf 28635900563)) (node (lf 16021021) (lf 17340426115112) (lf 16021021) (lf 16021021)) (node (lf 128735) (lf 7328125834763272) (lf 128735) (lf 128735)) (lf 6886012573489609790)) (node (node (lf 14865) (lf 7894100523119632) (lf 14865) (lf 14865)) (node (lf 66097) (lf 7473129837336628) (lf 66097) (lf 66097)) (node (lf 30726757) (lf 12942094390284) (lf 30726757) (lf 30726757)) (lf 207147))) (node (node (node (lf 52252295) (lf 199017) (lf 52252295) (lf 52252295)) (node (lf 8468059687) (lf 17338547059740) (lf 8468059687) (lf 8468059687)) (node (lf 16247379040964) (lf 14522128550932) (lf 16247379040964) (lf 16247379040964)) (node (lf 66969319) (lf 6626916315456550) (lf 66969319) (lf 66969319))) (node (node (lf 14177456166022) (lf 26894700572) (lf 14177456166022) (lf 14177456166022)) (node (lf 10911423350197270) (lf 17481623703580) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 45591) (lf 16246165788732) (lf 45591) (lf 45591)) (node (lf 64874167) (lf 8316454993688626) (lf 64874167) (lf 64874167))) (node (node (lf 41758355) (lf 11839088900112) (lf 41758355) (lf 41758355)) (node (lf 25416264365) (lf 13766999694380) (lf 25416264365) (lf 25416264365)) (node (lf 24422941) (lf 6626774849970184) (lf 24422941) (lf 24422941)) (lf 33880673)) (node (node (lf 59861124) (lf 8881874289082384) (lf 59861124) (lf 59861124)) (node (lf 8036632798268098) (lf 7895344989902920) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 29150759) (lf 14318905096204) (lf 29150759) (lf 29150759)) (lf 211253))) (node (node (node (lf 27017941639) (lf 207221) (lf 27017941639) (lf 27017941639)) (node (lf 12869161) (lf 12530044393500) (lf 12869161) (lf 12869161)) (node (lf 107089) (lf 15348109172774) (lf 107089) (lf 107089)) (node (lf 67492561) (lf 6626779413372970) (lf 67492561) (lf 67492561))) (node (node (lf 12853769) (lf 14044990838828) (lf 12853769) (lf 12853769)) (node (lf 48065177) (lf 11840967954462) (lf 48065177) (lf 48065177)) (node (lf 126663) (lf 17620555857982) (lf 126663) (lf 126663)) (node (lf 33356411) (lf 8388199470112828) (lf 33356411) (lf 33356411))) (node (node (lf 41760403) (lf 7892176377756688) (lf 41760403) (lf 41760403)) (node (lf 16543263) (lf 8880228779724844) (lf 16543263) (lf 16543263)) (node (lf 114383) (lf 9020136803563528) (lf 114383) (lf 114383)) (lf 207763)) (node (node (lf 14105727497) (lf 10878088920088) (lf 14105727497) (lf 14105727497)) (node (lf 14112033289) (lf 28355598344) (lf 14112033289) (lf 14112033289)) (node (lf 24753130737704) (lf 17623358165004) (lf 24753130737704) (lf 24753130737704)) (lf 211265)))) (node (node (node (node (lf 75403) (lf 215375) (lf 75403) (lf 75403)) (node (lf 14642600491) (lf 7893689279997976) (lf 14642600491) (lf 14642600491)) (node (lf 8177645701662856) (lf 28358748172) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8812479994762410) (lf 6907564244618260) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10346570253) (lf 13421542128656) (lf 10346570253) (lf 10346570253)) (node (lf 16654588274322) (lf 12805997094940) (lf 16654588274322) (lf 16654588274322)) (node (lf 54893257) (lf 14526160865322) (lf 54893257) (lf 54893257)) (node (lf 16807938645) (lf 8177090820087850) (lf 16807938645) (lf 16807938645))) (node (node (lf 11422411283) (lf 14045667956808) (lf 11422411283) (lf 11422411283)) (node (lf 25684698795) (lf 7894102402167838) (lf 25684698795) (lf 25684698795)) (node (lf 47691) (lf 17624993693812) (lf 47691) (lf 47691)) (node (lf 34560391869) (lf 9023580830489668) (lf 34560391869) (lf 34560391869))) (node (node (lf 15281266961550) (lf 17474107497488) (lf 15281266961550) (lf 15281266961550)) (node (lf 17480431529118) (lf 14045636759598) (lf 17480431529118) (lf 17480431529118)) (node (lf 117443) (lf 14312731057164) (lf 117443) (lf 117443)) (lf 220445))) (node (node (node (lf 100997) (lf 207763) (lf 100997) (lf 100997)) (node (lf 62225069) (lf 8952244107526168) (lf 62225069) (lf 62225069)) (node (lf 5984586550283113540) (lf 15348102881294) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62233261) (lf 6626366559638566) (lf 62233261) (lf 62233261))) (node (node (lf 4865508142411944966) (lf 14044985595928) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 64318131) (lf 13768878748700) (lf 64318131) (lf 64318131)) (node (lf 15725791765) (lf 14525089216562) (lf 15725791765) (lf 15725791765)) (node (lf 34021427893) (lf 8175854674803760) (lf 34021427893) (lf 34021427893))) (node (node (lf 12389946041476) (lf 10464695169040) (lf 12389946041476) (lf 12389946041476)) (node (lf 8202770973) (lf 15417347172392) (lf 8202770973) (lf 8202770973)) (node (lf 108187) (lf 5992768952880136) (lf 108187) (lf 108187)) (lf 34560925375)) (node (node (lf 49689) (lf 8880225021628432) (lf 49689) (lf 49689)) (node (lf 102083) (lf 8952247865622580) (lf 102083) (lf 102083)) (node (lf 64344805) (lf 16240641856524) (lf 64344805) (lf 64344805)) (lf 216367))) (node (node (node (lf 5509489161) (lf 209257) (lf 5509489161) (lf 5509489161)) (node (lf 14914706987) (lf 24172843036) (lf 14914706987) (lf 14914706987)) (node (lf 6020121941324106766) (lf 14525081352212) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62773993) (lf 7331290957248550) (lf 62773993) (lf 62773993))) (node (node (lf 6581132813) (lf 27700010012) (lf 6581132813) (lf 6581132813)) (node (lf 50163379) (lf 17344721098780) (lf 50163379) (lf 50163379)) (node (lf 60951) (lf 16797532219452) (lf 60951) (lf 60951)) (node (lf 67497717) (lf 8175854943239218) (lf 67497717) (lf 67497717))) (node (node (lf 48049799) (lf 12801165244432) (lf 48049799) (lf 48049799)) (node (lf 25416001708) (lf 15416273427500) (lf 25416001708) (lf 25416001708)) (node (lf 59095765) (lf 8174887233413128) (lf 59095765) (lf 59095765)) (lf 67501793)) (node (node (lf 5299825684777029154) (lf 11840162641944) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8036632797480068) (lf 8952250549977160) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61197991) (lf 17617452562444) (lf 61197991) (lf 61197991)) (lf 210231))) (node (node (node (lf 27017945737) (lf 201607) (lf 27017945737) (lf 27017945737)) (node (lf 12868113) (lf 14179318126620) (lf 12868113) (lf 12868113)) (node (lf 13040393801) (lf 14525354507302) (lf 13040393801) (lf 13040393801)) (node (lf 67490481) (lf 6626916852327466) (lf 67490481) (lf 67490481))) (node (node (lf 28089589385) (lf 24982090798) (lf 28089589385) (lf 28089589385)) (node (lf 47802520) (lf 14177439076382) (lf 47802520) (lf 47802520)) (node (lf 25473621) (lf 16246167885892) (lf 25473621) (lf 25473621)) (node (lf 66451187) (lf 9023167439884348) (lf 66451187) (lf 66451187))) (node (node (lf 49100427) (lf 19339431952) (lf 49100427) (lf 49100427)) (node (lf 33324575) (lf 7895478670761004) (lf 33324575) (lf 33324575)) (node (lf 33866321) (lf 8316586795498504) (lf 33866321) (lf 33866321)) (lf 200969)) (node (node (lf 7931189803) (lf 7188490004479000) (lf 7931189803) (lf 7931189803)) (node (lf 31325523653) (lf 14522125405192) (lf 31325523653) (lf 31325523653)) (node (lf 119525) (lf 6626088460504078) (lf 119525) (lf 119525)) (lf 220481))))) (node (node (node (node (node (lf 5637) (lf 204101) (lf 5637) (lf 5637)) (node (lf 5372024291182003210) (lf 17475181236248) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 28104297097) (lf 14525078206472) (lf 28104297097) (lf 28104297097)) (node (lf 28628523) (lf 6909075267811342) (lf 28628523) (lf 28628523))) (node (node (lf 13764334260868) (lf 219517) (lf 13764334260868) (lf 13764334260868)) (node (lf 91699) (lf 24172846108) (lf 91699) (lf 91699)) (node (lf 13040390673) (lf 16247770634278) (lf 13040390673) (lf 13040390673)) (node (lf 16386971771056) (lf 7331291494119466) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 14317311564936) (lf 33874049070) (lf 14317311564936) (lf 14317311564936)) (node (lf 8471209515) (lf 12528165346334) (lf 8471209515) (lf 8471209515)) (node (lf 23368217) (lf 16246171031632) (lf 23368217) (lf 23368217)) (node (lf 66975419) (lf 9023992073611324) (lf 66975419) (lf 66975419))) (node (node (lf 16005645) (lf 11839089432592) (lf 16005645) (lf 16005645)) (node (lf 17062196767) (lf 8881878047178796) (lf 17062196767) (lf 17062196767)) (node (lf 17622443342032) (lf 8317823746088968) (lf 17622443342032) (lf 17622443342032)) (lf 199949))) (node (node (node (lf 3412485) (lf 211285) (lf 3412485) (lf 3412485)) (node (lf 14645748269) (lf 7894101596861464) (lf 14645748269) (lf 14645748269)) (node (lf 61710027) (lf 29979867148) (lf 61710027) (lf 61710027)) (node (lf 12814616116631596) (lf 6908251439390740) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 4830535840239196682) (lf 15419373043728) (lf 4830535840239196682) (lf 4830535840239196682)) (node (lf 15717393941) (lf 15417347172380) (lf 15717393941) (lf 15717393941)) (node (lf 59089609) (lf 14523746509872) (lf 59089609) (lf 59089609)) (node (lf 64349877) (lf 6626917657633840) (lf 64349877) (lf 64349877))) (node (node (lf 11422415381) (lf 15420594372684) (lf 11422415381) (lf 11422415381)) (node (lf 8809175004832922) (lf 8881876168130590) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 63003) (lf 12937530972168) (lf 63003) (lf 63003)) (node (lf 9024618898766012) (lf 9023585662327912) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 25443869) (lf 7471475738044432) (lf 25443869) (lf 25443869)) (node (lf 32317) (lf 17484844941358) (lf 32317) (lf 32317)) (node (lf 120515) (lf 15962810099724) (lf 120515) (lf 120515)) (lf 208167))) (node (node (node (lf 37556871) (lf 218465) (lf 37556871) (lf 37556871)) (node (lf 14911036971) (lf 12528165338140) (lf 14911036971) (lf 14911036971)) (node (lf 31864494789) (lf 14526153525262) (lf 31864494789) (lf 31864494789)) (node (lf 17074804303) (lf 6626778876502054) (lf 17074804303) (lf 17074804303))) (node (node (lf 27824824975) (lf 17480959458328) (lf 27824824975) (lf 27824824975)) (node (lf 125621) (lf 17342305170460) (lf 125621) (lf 125621)) (node (lf 8600134121530564) (lf 16795918985266) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33353319) (lf 8177091625394224) (lf 33353319) (lf 33353319))) (node (node (lf 14592728181380) (lf 7258445358575632) (lf 14592728181380) (lf 14592728181380)) (node (lf 32799285) (lf 15420031537192) (lf 32799285) (lf 32799285)) (node (lf 113245) (lf 6204150064894984) (lf 113245) (lf 113245)) (lf 9024756338244798)) (node (node (lf 47536773) (lf 8950868644239376) (lf 47536773) (lf 47536773)) (node (lf 5840189336398889988) (lf 8881879389356086) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 121573) (lf 16241447165964) (lf 121573) (lf 121573)) (lf 207153))) (node (node (node (lf 4758336132710927364) (lf 207213) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 14914706959) (lf 27669319708) (lf 14914706959) (lf 14914706959)) (node (lf 32132931215) (lf 14527765717012) (lf 32132931215) (lf 32132931215)) (node (lf 62771889) (lf 9020140830095398) (lf 62771889) (lf 62771889))) (node (node (lf 12853775) (lf 33855407644) (lf 12853775) (lf 12853775)) (node (lf 50163351) (lf 17482429013020) (lf 50163351) (lf 50163351)) (node (lf 126681) (lf 15350799829054) (lf 126681) (lf 126681)) (node (lf 125673) (lf 9020281221839932) (lf 125673) (lf 125673))) (node (node (lf 40184457) (lf 15412515321872) (lf 40184457) (lf 40184457)) (node (lf 33872505004) (lf 8878854390179884) (lf 33872505004) (lf 33872505004)) (node (lf 66435789) (lf 7330599735944200) (lf 66435789) (lf 66435789)) (lf 131809)) (node (node (lf 60386471) (lf 13764315330584) (lf 60386471) (lf 60386471)) (node (lf 52792967) (lf 8954175232211020) (lf 52792967) (lf 52792967)) (node (lf 60657319) (lf 15969252575244) (lf 60657319) (lf 60657319)) (lf 210235)))) (node (node (node (node (lf 69253) (lf 213321) (lf 69253) (lf 69253)) (node (lf 31455795371) (lf 8878301950007320) (lf 31455795371) (lf 31455795371)) (node (lf 29180138121) (lf 14527762571272) (lf 29180138121) (lf 29180138121)) (node (lf 62248651) (lf 8386818906552334) (lf 62248651) (lf 62248651))) (node (node (lf 11278859) (lf 215423) (lf 11278859) (lf 11278859)) (node (lf 5516420955041973266) (lf 27400363036) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 54894285) (lf 17620549566502) (lf 54894285) (lf 54894285)) (node (lf 30729779) (lf 9020141366966314) (lf 30729779) (lf 30729779))) (node (node (lf 13380115) (lf 14182432414774) (lf 13380115) (lf 13380115)) (node (lf 5660817894048289818) (lf 17338547067934) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 56994457) (lf 16798746208360) (lf 56994457) (lf 56994457)) (node (lf 17346914925) (lf 8177093504442430) (lf 17346914925) (lf 17346914925))) (node (node (lf 16530959) (lf 8878300876265488) (lf 16530959) (lf 16530959)) (node (lf 17062190623) (lf 12806265531438) (lf 17062190623) (lf 17062190623)) (node (lf 54887) (lf 8319473013542920) (lf 54887) (lf 54887)) (lf 206095))) (node (node (node (lf 18094597) (lf 218453) (lf 18094597) (lf 18094597)) (node (lf 10562741395806732) (lf 7895063669542936) (lf 10562741395806732) (lf 10562741395806732)) (node (lf 10891859469) (lf 28374507532) (lf 10891859469) (lf 10891859469)) (node (lf 62248621) (lf 8316450967156756) (lf 62248621) (lf 62248621))) (node (node (lf 6312697355) (lf 20418672664) (lf 6312697355) (lf 6312697355)) (node (lf 21181183846932) (lf 13768341875740) (lf 21181183846932) (lf 21181183846932)) (node (lf 7895689420968080) (lf 15349990849584) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 66448101) (lf 7331292299425840) (lf 66448101) (lf 66448101))) (node (node (lf 4974933053049678340) (lf 15420862808142) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 96829) (lf 14041878648872) (lf 96829) (lf 96829)) (node (lf 113355) (lf 15961199482888) (lf 113355) (lf 113355)) (lf 6886012574028586078)) (node (node (lf 49695) (lf 7471613176998928) (lf 49695) (lf 49695)) (node (lf 31281) (lf 7190417907938356) (lf 31281) (lf 31281)) (node (lf 28627557) (lf 14315952294924) (lf 28627557) (lf 28627557)) (lf 199979))) (node (node (node (lf 43851399) (lf 200035) (lf 43851399) (lf 43851399)) (node (lf 8468585999) (lf 14177439071260) (lf 8468585999) (lf 8468585999)) (node (lf 16245767640260) (lf 16795909548046) (lf 16245767640260) (lf 16245767640260)) (node (lf 12885122300288046) (lf 8315628749348902) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 14175577117830) (lf 26219669532) (lf 14175577117830) (lf 14175577117830)) (node (lf 64318101) (lf 14595394670620) (lf 64318101) (lf 64318101)) (node (lf 8600133718083732) (lf 15350799304764) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 126695) (lf 9023990462998576) (lf 126695) (lf 126695))) (node (node (lf 41759383) (lf 8947295231422480) (lf 41759383) (lf 41759383)) (node (lf 8201198109) (lf 17347405463592) (lf 8201198109) (lf 8201198109)) (node (lf 25475613) (lf 7330049980126216) (lf 25475613) (lf 25475613)) (lf 17347443297)) (node (node (lf 47274116) (lf 7895887229528080) (lf 47274116) (lf 47274116)) (node (lf 30791799493) (lf 8881055292500026) (lf 30791799493) (lf 30791799493)) (node (lf 118375) (lf 17616110380044) (lf 118375) (lf 118375)) (lf 202035))) (node (node (node (lf 4758337233298133508) (lf 209263) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 90673) (lf 34124353564) (lf 90673) (lf 90673)) (node (lf 8389164252632206) (lf 16795911120916) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 67492585) (lf 8317827772620838) (lf 67492585) (lf 67492585))) (node (node (lf 12853773) (lf 14182426123294) (lf 12853773) (lf 12853773)) (node (lf 25683644055) (lf 17347405463580) (lf 25683644055) (lf 25683644055)) (node (lf 108183) (lf 16247776925758) (lf 108183) (lf 108183)) (node (lf 119513) (lf 9020693538703420) (lf 119513) (lf 119513))) (node (node (lf 15481371) (lf 6344063994313744) (lf 15481371) (lf 15481371)) (node (lf 16545311) (lf 7894104281216044) (lf 16545311) (lf 16545311)) (node (lf 65119) (lf 8316449356544008) (lf 65119) (lf 65119)) (lf 201607)) (node (node (lf 6587436553) (lf 15413589063704) (lf 6587436553) (lf 6587436553)) (node (lf 102985) (lf 8952252160589908) (lf 102985) (lf 102985)) (node (lf 24753131276328) (lf 16248963387404) (lf 24753131276328) (lf 24753131276328)) (lf 205117)))) (node (node (node (node (lf 71303) (lf 216397) (lf 71303) (lf 71303)) (node (lf 88621) (lf 15413589072920) (lf 88621) (lf 88621)) (node (lf 8177095005538440) (lf 16383591111688) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772907) (lf 8319473818849294) (lf 62772907) (lf 62772907))) (node (node (lf 53302923) (lf 13420736819216) (lf 53302923) (lf 53302923)) (node (lf 32664021683) (lf 33855396892) (lf 32664021683) (lf 32664021683)) (node (lf 59089615) (lf 14525087119402) (lf 59089615) (lf 59089615)) (node (lf 8813030826419378) (lf 9020278805920810) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7400970914441363) (lf 14044994508858) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25416263339) (lf 6556821374921758) (lf 25416263339) (lf 25416263339)) (node (lf 111305) (lf 17623916806252) (lf 111305) (lf 111305)) (node (lf 6849983639570135100) (lf 8317831799152708) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 15277104901262) (lf 14587878464528) (lf 15277104901262) (lf 15277104901262)) (node (lf 34275683999) (lf 15418152481838) (lf 34275683999) (lf 34275683999)) (node (lf 118501) (lf 9023985094289416) (lf 118501) (lf 118501)) (lf 206101))) (node (node (node (lf 51712645) (lf 210267) (lf 51712645) (lf 51712645)) (node (lf 62216875) (lf 7895475986406424) (lf 62216875) (lf 62216875)) (node (lf 12503521805) (lf 32804497420) (lf 12503521805) (lf 12503521805)) (node (lf 62245549) (lf 9020688169994260) (lf 62245549) (lf 62245549))) (node (node (lf 10615528971) (lf 26212326424) (lf 10615528971) (lf 10615528971)) (node (lf 64318131) (lf 15417615608860) (lf 64318131) (lf 64318131)) (node (lf 124627) (lf 16385212210224) (lf 124627) (lf 124627)) (node (lf 64342709) (lf 8597929704060976) (lf 64342709) (lf 64342709))) (node (node (lf 28628560517) (lf 17347424090208) (lf 28628560517) (lf 28628560517)) (node (lf 32799291) (lf 17477865592872) (lf 32799291) (lf 32799291)) (node (lf 114331) (lf 6624850704607240) (lf 114331) (lf 114331)) (lf 6885977045520137278)) (node (node (lf 25442833) (lf 7191375148781584) (lf 25442833) (lf 25442833)) (node (lf 22007428708400) (lf 7895342305548340) (lf 22007428708400) (lf 22007428708400)) (node (lf 28625477) (lf 13079533868044) (lf 28625477) (lf 28625477)) (lf 208171))) (node (node (node (lf 70153) (lf 201065) (lf 70153) (lf 70153)) (node (lf 6319525391) (lf 17475986537500) (lf 6319525391) (lf 6319525391)) (node (lf 106063) (lf 14522665423892) (lf 106063) (lf 106063)) (node (lf 62770895) (lf 6697285060158502) (lf 62770895) (lf 62770895))) (node (node (lf 74257) (lf 27431573532) (lf 74257) (lf 74257)) (node (lf 10915272581735462) (lf 14183613110300) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 42519) (lf 16247776401468) (lf 42519) (lf 42519)) (node (lf 66973415) (lf 8386823738390578) (lf 66973415) (lf 66973415))) (node (node (lf 48049811) (lf 19339425808) (lf 48049811) (lf 48049811)) (node (lf 34006726325) (lf 14041878649900) (lf 34006726325) (lf 34006726325)) (node (lf 32815693) (lf 6697143594672136) (lf 32815693) (lf 32815693)) (lf 67501821)) (node (node (lf 30648916100) (lf 8952243033784336) (lf 30648916100) (lf 30648916100)) (node (lf 7473132551373956) (lf 8880507415730248) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62771943) (lf 15968178829324) (lf 62771943) (lf 62771943)) (lf 214325))) (node (node (node (lf 20573393541) (lf 203659) (lf 20573393541) (lf 20573393541)) (node (lf 6589010449) (lf 12804923349020) (lf 6589010449) (lf 6589010449)) (node (lf 10892384841) (lf 15348377609254) (lf 10892384841) (lf 10892384841)) (node (lf 67492529) (lf 8174891796815914) (lf 67492529) (lf 67492529))) (node (node (lf 21242377) (lf 15419380383788) (lf 21242377) (lf 21242377)) (node (lf 93877) (lf 12390725865502) (lf 93877) (lf 93877)) (node (lf 102039) (lf 17622166470718) (lf 102039) (lf 102039)) (node (lf 32831035) (lf 9021518172430396) (lf 32831035) (lf 32831035))) (node (node (lf 41760395) (lf 8877338803584016) (lf 41760395) (lf 41760395)) (node (lf 33324599) (lf 8950597524426796) (lf 33324599) (lf 33324599)) (node (lf 130783) (lf 6909211901459464) (lf 130783) (lf 130783)) (lf 209815)) (node (node (lf 20347418332168) (lf 6062590089247768) (lf 20347418332168) (lf 20347418332168)) (node (lf 14114132489) (lf 29966211080) (lf 14114132489) (lf 14114132489)) (node (lf 119527) (lf 17623895037964) (lf 119527) (lf 119527)) (lf 213313)))) (node (node (node (node (lf 99979) (lf 216399) (lf 99979) (lf 99979)) (node (lf 8199099917) (lf 6556820569615384) (lf 8199099917) (lf 8199099917)) (node (lf 20748875) (lf 28363475980) (lf 20748875) (lf 20748875)) (node (lf 121453) (lf 6204151675507732) (lf 121453) (lf 121453))) (node (node (lf 10346576397) (lf 26210229264) (lf 10346576397) (lf 10346576397)) (node (lf 16655125145234) (lf 13768073439260) (lf 16655125145234) (lf 16655125145234)) (node (lf 28105347729) (lf 15971283161130) (lf 28105347729) (lf 28105347729)) (node (lf 16807930421) (lf 8317828309491754) (lf 16807930421) (lf 16807930421))) (node (node (lf 7121154581) (lf 14183106911304) (lf 7121154581) (lf 7121154581)) (node (lf 25684694683) (lf 8949633572697118) (lf 25684694683) (lf 25684694683)) (node (lf 63069) (lf 9776422983688) (lf 63069) (lf 63069)) (node (lf 34021431997) (lf 8319482677219408) (lf 34021431997) (lf 34021431997))) (node (node (lf 7824008685366414) (lf 6415944567515152) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 34141467806) (lf 14183076237358) (lf 34141467806) (lf 34141467806)) (node (lf 120551) (lf 15962004790284) (lf 120551) (lf 120551)) (lf 218399))) (node (node (node (lf 69127) (lf 211297) (lf 69127) (lf 69127)) (node (lf 16243075668650) (lf 21216902172) (lf 16243075668650) (lf 16243075668650)) (node (lf 5984022775292528652) (lf 14525079779342) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 31869737645) (lf 6696735304340518) (lf 31869737645) (lf 31869737645))) (node (node (lf 4866635141830415366) (lf 14182424550424) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 96949) (lf 14043757704220) (lf 96949) (lf 96949)) (node (lf 6128983214411523140) (lf 15349991373874) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34021419701) (lf 9020279611227184) (lf 34021419701) (lf 34021419701))) (node (node (lf 14588969297028) (lf 5569595485728784) (lf 14588969297028) (lf 14588969297028)) (node (lf 16793237037) (lf 15418152481832) (lf 16793237037) (lf 16793237037)) (node (lf 128715) (lf 6203875186985992) (lf 128715) (lf 128715)) (lf 34291441343)) (node (node (lf 49681) (lf 8950593766330384) (lf 49681) (lf 49681)) (node (lf 104131) (lf 7894105623393334) (lf 104131) (lf 104131)) (node (lf 61196997) (lf 17615036634124) (lf 61196997) (lf 61196997)) (lf 219439))) (node (node (node (lf 9804456457) (lf 199021) (lf 9804456457) (lf 9804456457)) (node (lf 14910510607) (lf 24441802780) (lf 14910510607) (lf 14910510607)) (node (lf 6020685853485732878) (lf 15349715073044) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62773969) (lf 8175715893671974) (lf 62773969) (lf 62773969))) (node (node (lf 10876100109) (lf 28505319452) (lf 10876100109) (lf 10876100109)) (node (lf 48064167) (lf 17482160576540) (lf 48064167) (lf 48064167)) (node (lf 6165082517612825622) (lf 17617452574268) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 126709) (lf 8316592432643122) (lf 126709) (lf 126709))) (node (node (lf 78361) (lf 13763241588752) (lf 78361) (lf 78361)) (node (lf 17342724139180) (lf 17340426116140) (lf 17342724139180) (lf 17342724139180)) (node (lf 59095757) (lf 8315624722817032) (lf 59095757) (lf 59095757)) (lf 67501793)) (node (node (lf 5299825134215644166) (lf 20413167640) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 101959) (lf 8954174695340104) (lf 101959) (lf 101959)) (node (lf 64872167) (lf 15968447265804) (lf 64872167) (lf 64872167)) (lf 213303))) (node (node (node (lf 10464723799172) (lf 211325) (lf 10464723799172) (lf 10464723799172)) (node (lf 12866065) (lf 14591636559900) (lf 12866065) (lf 12866065)) (node (lf 10892382737) (lf 15349988228134) (lf 10892382737) (lf 10892382737)) (node (lf 61186737) (lf 8315766725174314) (lf 61186737) (lf 61186737))) (node (node (lf 28097979023) (lf 26894700590) (lf 28097979023) (lf 28097979023)) (node (lf 95803) (lf 15414394376222) (lf 95803) (lf 95803)) (node (lf 23374409) (lf 16383606840388) (lf 23374409) (lf 23374409)) (node (lf 66451179) (lf 8390123615475772) (lf 66451179) (lf 66451179))) (node (node (lf 12803069781130) (lf 12388846817296) (lf 12803069781130) (lf 12803069781130)) (node (lf 8471211567) (lf 8880641096588332) (lf 8471211567) (lf 8471211567)) (node (lf 6345578553394901072) (lf 8386955540200456) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 201993)) (node (node (lf 5370334616419582986) (lf 7258858749180952) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 27030030985) (lf 14522662278152) (lf 27030030985) (lf 27030030985)) (node (lf 61197001) (lf 6626363338413070) (lf 61197001) (lf 61197001)) (lf 222127))))) (node (node (node (node (node (lf 5639) (lf 206149) (lf 5639) (lf 5639)) (node (lf 25144153739) (lf 11840163174424) (lf 25144153739) (lf 25144153739)) (node (lf 31329718981) (lf 15349711927304) (lf 31329718981) (lf 31329718981)) (node (lf 29152811) (lf 7331287736023054) (lf 29152811) (lf 29152811))) (node (node (lf 71179) (lf 210303) (lf 71179) (lf 71179)) (node (lf 7933291059) (lf 24441805852) (lf 7933291059) (lf 7933291059)) (node (lf 11827525788405776) (lf 16383598976038) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 17624191836336) (lf 8175716430542890) (lf 17624191836336) (lf 17624191836336))) (node (node (lf 27963499150) (lf 14182431890484) (lf 27963499150) (lf 27963499150)) (node (lf 5658706694147429402) (lf 12803044301854) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 59093717) (lf 17620560576592) (lf 59093717) (lf 59093717)) (node (lf 65922747) (lf 7331843934292030) (lf 65922747) (lf 65922747))) (node (node (lf 8194894349) (lf 7048713514014736) (lf 8194894349) (lf 8194894349)) (node (lf 8470158879) (lf 8952246791880748) (lf 8470158879) (lf 8470158879)) (node (lf 17622443339984) (lf 8388192490790920) (lf 17622443339984) (lf 17622443339984)) (lf 203021))) (node (node (node (lf 5509637) (lf 212309) (lf 5509637) (lf 5509637)) (node (lf 14642600461) (lf 8879264022688792) (lf 14642600461) (lf 14642600461)) (node (lf 54367883) (lf 28369779724) (lf 54367883) (lf 54367883)) (node (lf 6561611424266754092) (lf 8315626333429780) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 4830535840238408708) (lf 17343518406672) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 15719492117) (lf 17341499861020) (lf 15719492117) (lf 15719492117)) (node (lf 30253879953) (lf 14525088692272) (lf 30253879953) (lf 30253879953)) (node (lf 34021435093) (lf 9019454977500208) (lf 34021435093) (lf 34021435093))) (node (node (lf 4974931403244577796) (lf 17344739735628) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 8809175004828826) (lf 8952244912832542) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 6237280849675981850) (lf 13074970449928) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 8918858818762940) (lf 9023998516062316) (lf 8918858818762940) (lf 8918858818762940))) (node (node (lf 15897) (lf 7893688206256144) (lf 15897) (lf 15897)) (node (lf 33848893) (lf 17488603052078) (lf 33848893) (lf 33848893)) (node (lf 124611) (lf 17612083832844) (lf 124611) (lf 124611)) (lf 214313))) (node (node (node (lf 39654023) (lf 220075) (lf 39654023) (lf 39654023)) (node (lf 8468586023) (lf 12803044293660) (lf 8468586023) (lf 8468586023)) (node (lf 31867640517) (lf 16246153730062) (lf 31867640517) (lf 31867640517)) (node (lf 17074804271) (lf 6697147621204006) (lf 17074804271) (lf 17074804271))) (node (node (lf 27824823947) (lf 26213891100) (lf 27824823947) (lf 27824823947)) (node (lf 64318101) (lf 17479744648220) (lf 64318101) (lf 64318101)) (node (lf 7755433910044820) (lf 14525360274492) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33353271) (lf 8317829114798128) (lf 33353271) (lf 33353271))) (node (node (lf 14430743) (lf 7469551592681488) (lf 14430743) (lf 14430743)) (node (lf 16013853) (lf 17481623703592) (lf 16013853) (lf 16013853)) (node (lf 25475669) (lf 6626362533106696) (lf 25475669) (lf 25475669)) (lf 9024755801373886)) (node (node (lf 60123821) (lf 7473262444452880) (lf 60123821) (lf 60123821)) (node (lf 5840189336935760900) (lf 8952248134058038) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64342725) (lf 17615841943564) (lf 64342725) (lf 64342725)) (lf 208177))) (node (node (node (lf 4758337232222555140) (lf 209261) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5442533085787212814) (lf 28476198940) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 32132402831) (lf 15971277393940) (lf 32132402831) (lf 32132402831)) (node (lf 67493585) (lf 8175853332626470) (lf 67493585) (lf 67493585))) (node (node (lf 4463113) (lf 33874049052) (lf 4463113) (lf 4463113)) (node (lf 48058007) (lf 15421642156060) (lf 48058007) (lf 48058007)) (node (lf 111255) (lf 15352410447934) (lf 111255) (lf 111255)) (node (lf 125657) (lf 7331843665856572) (lf 125657) (lf 125657))) (node (node (lf 56963721) (lf 17336668010512) (lf 56963721) (lf 56963721)) (node (lf 97855) (lf 8949223134881836) (lf 97855) (lf 97855)) (node (lf 17347430951116) (lf 6909074462504968) (lf 17347430951116) (lf 17347430951116)) (lf 197891)) (node (node (lf 60378758) (lf 14039194286104) (lf 60378758) (lf 60378758)) (node (lf 60661447) (lf 7895895551027278) (lf 60661447) (lf 60661447)) (node (lf 8671741968485542) (lf 15970863194124) (lf 8671741968485542) (lf 8671741968485542)) (lf 212283)))) (node (node (node (node (lf 71301) (lf 214345) (lf 71301) (lf 71301)) (node (lf 31452124810) (lf 8948670694709272) (lf 31452124810) (lf 31452124810)) (node (lf 31327621769) (lf 15971274248200) (lf 31327621769) (lf 31327621769)) (node (lf 62248619) (lf 9020137608869902) (lf 62248619) (lf 62248619))) (node (node (lf 11279883) (lf 217471) (lf 11279883) (lf 11279883)) (node (lf 25146780339) (lf 27669322780) (lf 25146780339) (lf 25146780339)) (node (lf 30253883081) (lf 14523476500522) (lf 30253883081) (lf 30253883081)) (node (lf 64349875) (lf 6909216464862250) (lf 64349875) (lf 64349875))) (node (node (lf 47000211) (lf 15419383005238) (lf 47000211) (lf 47000211)) (node (lf 25685227187) (lf 17475986545694) (lf 25685227187) (lf 25685227187)) (node (lf 59093705) (lf 16386966215788) (lf 59093705) (lf 59093705)) (node (lf 17346914877) (lf 9021518440865854) (lf 17346914877) (lf 17346914877))) (node (node (lf 5155429569463331854) (lf 8948669620967440) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25684700831) (lf 15417615608878) (lf 25684700831) (lf 25684700831)) (node (lf 58987) (lf 8601222870259720) (lf 58987) (lf 58987)) (lf 198933))) (node (node (node (lf 18098693) (lf 221525) (lf 18098693) (lf 18098693)) (node (lf 46488235) (lf 7473126079240216) (lf 46488235) (lf 46488235)) (node (lf 14649955853) (lf 31193878540) (lf 14649955853) (lf 14649955853)) (node (lf 31871310509) (lf 8597925945964564) (lf 31871310509) (lf 31871310509))) (node (node (lf 6316368399) (lf 26212317208) (lf 6316368399) (lf 6316368399)) (node (lf 49638067) (lf 14043220831260) (lf 49638067) (lf 49638067)) (node (lf 43603) (lf 14526162438192) (lf 43603) (lf 43603)) (node (lf 66448085) (lf 8175717235849264) (lf 66448085) (lf 66448085))) (node (node (lf 24333593235) (lf 17345008171086) (lf 24333593235) (lf 24333593235)) (node (lf 16021045) (lf 14591636559912) (lf 16021045) (lf 16021045)) (node (lf 128733) (lf 6202225919532040) (lf 128733) (lf 128733)) (lf 6886012574028577854)) (node (node (lf 14873) (lf 7893825645210640) (lf 14873) (lf 14873)) (node (lf 33847857) (lf 7894105354957876) (lf 33847857) (lf 33847857)) (node (lf 30724709) (lf 15965226028044) (lf 30724709) (lf 30724709)) (lf 203051))) (node (node (node (lf 52240007) (lf 207203) (lf 52240007) (lf 52240007)) (node (lf 14914708015) (lf 14589757504540) (lf 14914708015) (lf 14914708015)) (node (lf 16247379040970) (lf 16797520160782) (lf 16247379040970) (lf 16247379040970)) (node (lf 66969323) (lf 8597103728156710) (lf 66969323) (lf 66969323))) (node (node (lf 14177456430730) (lf 26220194844) (lf 14177456430730) (lf 14177456430730)) (node (lf 93751) (lf 15420031537180) (lf 93751) (lf 93751)) (node (lf 45639) (lf 14527776202812) (lf 45639) (lf 45639)) (node (lf 126647) (lf 6697973865543730) (lf 126647) (lf 126647))) (node (node (lf 40185479) (lf 10877012555792) (lf 40185479) (lf 40185479)) (node (lf 16793233949) (lf 17484844941352) (lf 16793233949) (lf 16793233949)) (node (lf 24422989) (lf 8174474916549640) (lf 24422989) (lf 24422989)) (lf 33881725)) (node (node (lf 59861164) (lf 8881049655355408) (lf 59861164) (lf 59861164)) (node (lf 30791801541) (lf 8881879926227002) (lf 30791801541) (lf 30791801541)) (node (lf 29151847) (lf 13081949796364) (lf 29151847) (lf 29151847)) (lf 207155))) (node (node (node (lf 20573393543) (lf 218023) (lf 20573393543) (lf 20573393543)) (node (lf 6589012521) (lf 23097530396) (lf 6589012521) (lf 6589012521)) (node (lf 8389164252630158) (lf 17620544847892) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 62247633) (lf 8319477040074790) (lf 62247633) (lf 62247633))) (node (node (lf 21242381) (lf 15419376713758) (lf 21242381) (lf 21242381)) (node (lf 33201942183) (lf 17484844941340) (lf 33201942183) (lf 33201942183)) (node (lf 126687) (lf 16385215880254) (lf 126687) (lf 126687)) (node (lf 17625267687640) (lf 8177093236006972) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 15482395) (lf 6414432739015696) (lf 15482395) (lf 15482395)) (node (lf 33324603) (lf 8879266707043372) (lf 33324603) (lf 33324603)) (node (lf 48671) (lf 8386818101245960) (lf 48671) (lf 48671)) (lf 201987)) (node (node (lf 14105727527) (lf 17337741752344) (lf 14105727527) (lf 14105727527)) (node (lf 14114132549) (lf 8954176305952852) (lf 14114132549) (lf 14114132549)) (node (lf 12673603213496360) (lf 16386402865164) (lf 12673603213496360) (lf 12673603213496360)) (lf 208189)))) (node (node (node (node (lf 75399) (lf 210255) (lf 75399) (lf 75399)) (node (lf 8200149547) (lf 17337741761560) (lf 8200149547) (lf 8200149547)) (node (lf 8177644761352328) (lf 16795907975176) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65918635) (lf 6203876797598740) (lf 65918635) (lf 65918635))) (node (node (lf 13904191757451) (lf 19344930832) (lf 13904191757451) (lf 13904191757451)) (node (lf 12806297577106) (lf 34124356636) (lf 12806297577106) (lf 12806297577106)) (node (lf 54894225) (lf 15349720840234) (lf 54894225) (lf 54894225)) (node (lf 125557) (lf 7331841249937450) (lf 125557) (lf 125557))) (node (node (lf 76309) (lf 15419384053818) (lf 76309) (lf 76309)) (node (lf 25416263323) (lf 7893827524258846) (lf 25416263323) (lf 25416263323)) (node (lf 56988313) (lf 17623919951980) (lf 56988313) (lf 56988313)) (node (lf 6849983639568037948) (lf 9021519246172228) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 15281266963606) (lf 15412515331088) (lf 15281266963606) (lf 15281266963606)) (node (lf 25684438174) (lf 17342305170478) (lf 25684438174) (lf 25684438174)) (node (lf 120549) (lf 12113699413004) (lf 120549) (lf 120549)) (lf 213273))) (node (node (node (lf 76421) (lf 212315) (lf 76421) (lf 76421)) (node (lf 49636013) (lf 7895888303269912) (lf 49636013) (lf 49636013)) (node (lf 14651005453) (lf 34415116300) (lf 14651005453) (lf 14651005453)) (node (lf 66443981) (lf 9023436949084180) (lf 66443981) (lf 66443981))) (node (node (lf 10615528967) (lf 13424765463576) (lf 10615528967) (lf 10615528967)) (node (lf 49638067) (lf 17341768297500) (lf 49638067) (lf 49638067)) (node (lf 108179) (lf 16795918460976) (lf 108179) (lf 108179)) (node (lf 64334517) (lf 9020142172272688) (lf 64334517) (lf 64334517))) (node (node (lf 28635902613) (lf 17484863044704) (lf 28635902613) (lf 28635902613)) (node (lf 8202775069) (lf 27400363048) (lf 8202775069) (lf 8202775069)) (node (lf 108235) (lf 6906325683415048) (lf 108235) (lf 108235)) (lf 34560931567)) (node (node (lf 49693) (lf 7472850127589392) (lf 49693) (lf 49693)) (node (lf 35395) (lf 7895892061366324) (lf 35395) (lf 35395)) (node (lf 30722629) (lf 14316489167884) (lf 30722629) (lf 30722629)) (lf 216365))) (node (node (node (lf 5507387911) (lf 202089) (lf 5507387911) (lf 5507387911)) (node (lf 14910510631) (lf 23097004060) (lf 14910510631) (lf 14910510631)) (node (lf 14919441935) (lf 14523470733332) (lf 14919441935) (lf 14919441935)) (node (lf 66969295) (lf 6697972254930982) (lf 66969295) (lf 66969295))) (node (node (lf 2285640201) (lf 27669317148) (lf 2285640201) (lf 2285640201)) (node (lf 10915272581735446) (lf 14595931543580) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 60999) (lf 16383604743228) (lf 60999) (lf 60999)) (node (lf 66973367) (lf 9020142440708146) (lf 66973367) (lf 66973367))) (node (node (lf 41758343) (lf 12388846811152) (lf 41758343) (lf 41758343)) (node (lf 34006726317) (lf 14179318127660) (lf 34006726317) (lf 34006726317)) (node (lf 24418845) (lf 6908249828777992) (lf 24418845) (lf 24418845)) (lf 67501821)) (node (node (lf 7394316839) (lf 10878086297624) (lf 7394316839) (lf 7394316839)) (node (lf 8036082504795268) (lf 8950876160432200) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 64869095) (lf 16243057784844) (lf 64869095) (lf 64869095)) (lf 219445))) (node (node (node (lf 27015844485) (lf 215971) (lf 27015844485) (lf 27015844485)) (node (lf 12869137) (lf 13766999693340) (lf 12869137) (lf 12869137)) (node (lf 13040393805) (lf 14525086070822) (lf 13040393805) (lf 13040393805)) (node (lf 62235313) (lf 8315629286219818) (lf 62235313) (lf 62235313))) (node (node (lf 10884489737) (lf 17343525746732) (lf 10884489737) (lf 10884489737)) (node (lf 93849) (lf 13765120643102) (lf 93849) (lf 93849)) (node (lf 126615) (lf 14527778299972) (lf 126615) (lf 126615)) (node (lf 33355323) (lf 8319479992864828) (lf 33355323) (lf 33355323))) (node (node (lf 49102491) (lf 8947707548285968) (lf 49102491) (lf 49102491)) (node (lf 16539167) (lf 7473128763594796) (lf 16539167) (lf 16539167)) (node (lf 114335) (lf 7331424369671176) (lf 114335) (lf 114335)) (lf 220075)) (node (node (lf 20354936361510) (lf 6344065068055576) (lf 20354936361510) (lf 20354936361510)) (node (lf 5912387943877872708) (lf 14518904167432) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61198025) (lf 17624968783884) (lf 61198025) (lf 61198025)) (lf 217409)))) (node (node (node (node (lf 99987) (lf 218447) (lf 99987) (lf 99987)) (node (lf 14645746219) (lf 7893826718952472) (lf 14645746219) (lf 14645746219)) (node (lf 54368971) (lf 28364526604) (lf 54368971) (lf 54368971)) (node (lf 16805829165) (lf 6626364143719444) (lf 16805829165) (lf 16805829165))) (node (node (lf 4829408839209325572) (lf 13424763366416) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 92725) (lf 14042952394780) (lf 92725) (lf 92725)) (node (lf 59089613) (lf 16246161070122) (lf 59089613) (lf 59089613)) (node (lf 6705727163172169780) (lf 8319477576945706) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 11416121877) (lf 14595423774792) (lf 11416121877) (lf 11416121877)) (node (lf 33738815147) (lf 7895064474849310) (lf 33738815147) (lf 33738815147)) (node (lf 63059) (lf 10188741416968) (lf 63059) (lf 63059)) (node (lf 9024618900871388) (lf 8390126299830352) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 8141337) (lf 7049263269832720) (lf 8141337) (lf 8141337)) (node (lf 34141465758) (lf 14183613110318) (lf 34141465758) (lf 34141465758)) (node (lf 124647) (lf 11427307333644) (lf 124647) (lf 124647)) (lf 197927))) (node (node (node (lf 3936775) (lf 213345) (lf 3936775) (lf 3936775)) (node (lf 6589011495) (lf 11840967949340) (lf 6589011495) (lf 6589011495)) (node (lf 28105348805) (lf 15349713500174) (lf 28105348805) (lf 28105348805)) (node (lf 34019318445) (lf 7330054006658086) (lf 34019318445) (lf 34019318445))) (node (node (lf 21378702987) (lf 14594741413912) (lf 21378702987) (lf 21378702987)) (node (lf 49638037) (lf 14181197181980) (lf 49638037) (lf 49638037)) (node (lf 6128138514200037396) (lf 14526162962482) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8883330578753716) (lf 7331842055243824) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 14592728181394) (lf 10464699887632) (lf 14592728181394) (lf 14592728181394)) (node (lf 16793237021) (lf 14045636759592) (lf 16793237021) (lf 16793237021)) (node (lf 104091) (lf 6626087655197704) (lf 104091) (lf 104091)) (lf 34290392767)) (node (node (lf 20003) (lf 7473125005498384) (lf 20003) (lf 20003)) (node (lf 100933) (lf 8949636793922614) (lf 100933) (lf 100933)) (node (lf 119525) (lf 12942899699724) (lf 119525) (lf 119525)) (lf 220463))) (node (node (node (lf 9808650761) (lf 200045) (lf 9808650761) (lf 9808650761)) (node (lf 8468057615) (lf 24979722268) (lf 8468057615) (lf 8468057615)) (node (lf 6020685853485730830) (lf 14525349788692) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62773937) (lf 8316453383075878) (lf 62773937) (lf 62773937))) (node (node (lf 4464137) (lf 30089954844) (lf 4464137) (lf 4464137)) (node (lf 48064151) (lf 14596199980060) (lf 48064151) (lf 48064151)) (node (lf 111315) (lf 17620555333692) (lf 111315) (lf 111315)) (node (lf 126697) (lf 9023440975616050) (lf 126697) (lf 126697))) (node (node (lf 6564361) (lf 14038120544272) (lf 6564361) (lf 6564361)) (node (lf 33872508084) (lf 6556685815015468) (lf 33872508084) (lf 33872508084)) (node (lf 66437853) (lf 8385993467518984) (lf 66437853) (lf 66437853)) (lf 131837)) (node (node (lf 5299825683971458054) (lf 12389920552984) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 20746823) (lf 7895895282591820) (lf 20746823) (lf 20746823)) (node (lf 62770887) (lf 16243326221324) (lf 62770887) (lf 62770887)) (lf 214327))) (node (node (node (lf 13763258682500) (lf 212349) (lf 13763258682500) (lf 13763258682500)) (node (lf 10699422554935312) (lf 15416273426460) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 13040392777) (lf 14526159816742) (lf 13040392777) (lf 13040392777)) (node (lf 67478193) (lf 9019454172193834) (lf 67478193) (lf 67478193))) (node (node (lf 28097979017) (lf 27431573550) (lf 28097979017) (lf 28097979017)) (node (lf 8471737907) (lf 6556134180149278) (lf 8471737907) (lf 8471737907)) (node (lf 23374361) (lf 16795923703876) (lf 23374361) (lf 23374361)) (node (lf 66451131) (lf 8601229849581628) (lf 66451131) (lf 66451131))) (node (node (lf 3899402765) (lf 15412515328016) (lf 3899402765) (lf 3899402765)) (node (lf 8471211551) (lf 8951009841290284) (lf 8471211551) (lf 8471211551)) (node (lf 9022690991124688) (lf 7331836686534664) (lf 9022690991124688) (lf 9022690991124688)) (lf 206089)) (node (node (lf 5372024291182269986) (lf 7892177451498520) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 28104298121) (lf 14523467587592) (lf 28104298121) (lf 28104298121)) (node (lf 119497) (lf 6626775655276558) (lf 119497) (lf 119497)) (lf 198981))))) (node (node (node (node (node (lf 9739) (lf 209221) (lf 9739) (lf 9739)) (node (lf 31590275755) (lf 6415395885439000) (lf 31590275755) (lf 31590275755)) (node (lf 29178038921) (lf 15349980363784) (lf 29178038921) (lf 29178038921)) (node (lf 62773995) (lf 8175712672446478) (lf 62773995) (lf 62773995))) (node (node (lf 3938827) (lf 211867) (lf 3938827) (lf 3938827)) (node (lf 5514450355327091730) (lf 24979725340) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 11828556983734288) (lf 16795915839526) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 17624190787760) (lf 8316453919946794) (lf 17624190787760) (lf 17624190787760))) (node (node (lf 14317311564936) (lf 15419382480948) (lf 14317311564936) (lf 14317311564936)) (node (lf 5660817894048293930) (lf 14589757512734) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 56994505) (lf 16248990390376) (lf 56994505) (lf 56994505)) (node (lf 65918651) (lf 8176268870715454) (lf 65918651) (lf 65918651))) (node (node (lf 5119330265992800268) (lf 7259819748120592) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 17062194735) (lf 8954170937243692) (lf 17062194735) (lf 17062194735)) (node (lf 52837) (lf 8599298724896776) (lf 52837) (lf 52837)) (lf 206093))) (node (node (node (lf 18092549) (lf 214357) (lf 18092549) (lf 18092549)) (node (lf 14645746189) (lf 7191376222523416) (lf 14645746189) (lf 14645746189)) (node (lf 8247326714725514) (lf 29980392460) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 66444011) (lf 9019313780449300) (lf 66444011) (lf 66444011))) (node (node (lf 4830535840239196676) (lf 17480957361168) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 21173665817620) (lf 17478939338780) (lf 21173665817620) (lf 21173665817620)) (node (lf 54891153) (lf 15349722413104) (lf 54891153) (lf 54891153)) (node (lf 34021435061) (lf 6697973597108272) (lf 34021435061) (lf 34021435061))) (node (node (lf 4974933052512019460) (lf 17482178690124) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 8809037429298330) (lf 12392604915752) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 114397) (lf 13487288883208) (lf 114397) (lf 114397)) (lf 9024618093459644)) (node (node (lf 25443865) (lf 8878850632083472) (lf 25443865) (lf 25443865)) (node (lf 32305) (lf 6556824327711796) (lf 32305) (lf 32305)) (node (lf 16661580728514) (lf 12116920650764) (lf 16661580728514) (lf 16661580728514)) (lf 216361))) (node (node (node (lf 43848327) (lf 221537) (lf 43848327) (lf 43848327)) (node (lf 6589009423) (lf 13765120637980) (lf 6589009423) (lf 6589009423)) (node (lf 8318658068976836) (lf 16247764342798) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17074802255) (lf 6908253855309862) (lf 17074802255) (lf 17074802255))) (node (node (lf 27824823943) (lf 26217568284) (lf 27824823943) (lf 27824823943)) (node (lf 49638037) (lf 14045636759580) (lf 49638037) (lf 49638037)) (node (lf 8600134121530516) (lf 15349993995324) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 126707) (lf 8319478382252080) (lf 126707) (lf 126707))) (node (node (lf 14433815) (lf 7891764060893200) (lf 14433815) (lf 14433815)) (node (lf 32799277) (lf 14595931543592) (lf 32799277) (lf 32799277)) (node (lf 25475661) (lf 6696731277808648) (lf 25475661) (lf 25475661)) (lf 8989227831901374)) (node (node (lf 60119685) (lf 8880637338491920) (lf 60119685) (lf 60119685)) (node (lf 28642218693) (lf 8880230658773050) (lf 28642218693) (lf 28642218693)) (node (lf 125669) (lf 13080607613964) (lf 125669) (lf 125669)) (lf 197939))) (node (node (node (lf 4758337233296296964) (lf 197999) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 5444222897855681550) (lf 30089957404) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8389164252632262) (lf 16246155302932) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 67493553) (lf 9020278269049894) (lf 67493553) (lf 67493553))) (node (node (lf 6581131785) (lf 34142485532) (lf 6581131785) (lf 6581131785)) (node (lf 64843431) (lf 17345794844700) (lf 64843431) (lf 64843431)) (node (lf 108231) (lf 15971288404030) (lf 108231) (lf 108231)) (node (lf 131817) (lf 8176268602279996) (lf 131817) (lf 131817))) (node (node (lf 14863981684872) (lf 17474107488272) (lf 14863981684872) (lf 14863981684872)) (node (lf 16545335) (lf 7893829403307052) (lf 16545335) (lf 16545335)) (node (lf 49759) (lf 7331286930716680) (lf 49759) (lf 49759)) (lf 199555)) (node (node (lf 30917873286) (lf 14176633763864) (lf 30917873286) (lf 30917873286)) (node (lf 54365831) (lf 8881882610581582) (lf 54365831) (lf 54365831)) (node (lf 119401) (lf 16245742149644) (lf 119401) (lf 119401)) (lf 215355)))) (node (node (node (node (lf 75397) (lf 211277) (lf 75397) (lf 75397)) (node (lf 16105367230090) (lf 12527360039960) (lf 16105367230090) (lf 16105367230090)) (node (lf 8177645701663940) (lf 15972884860936) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65920747) (lf 9020687364687886) (lf 65920747) (lf 65920747))) (node (node (lf 44899979) (lf 219519) (lf 44899979) (lf 44899979)) (node (lf 24609384083) (lf 28476202012) (lf 24609384083) (lf 24609384083)) (node (lf 54894281) (lf 15348110221354) (lf 54894281) (lf 54894281)) (node (lf 64874163) (lf 8175853869497386) (lf 64874163) (lf 64874163))) (node (node (lf 47001235) (lf 17343528368182) (lf 47001235) (lf 47001235)) (node (lf 25685227179) (lf 6556683935967262) (lf 25685227179) (lf 25685227179)) (node (lf 115417) (lf 16799283079276) (lf 115417) (lf 115417)) (node (lf 17346910781) (lf 8600955240108094) (lf 17346910781) (lf 17346910781))) (node (node (lf 21381328527) (lf 12388846820368) (lf 21381328527) (lf 21381328527)) (node (lf 34275686071) (lf 17479207775278) (lf 34275686071) (lf 34275686071)) (node (lf 58947) (lf 9023435338471432) (lf 58947) (lf 58947)) (lf 202005))) (node (node (node (lf 39129733) (lf 210263) (lf 39129733) (lf 39129733)) (node (lf 31856089771) (lf 7895338547451928) (lf 31856089771) (lf 31856089771)) (node (lf 14651005509) (lf 31197024268) (lf 14651005509) (lf 14651005509)) (node (lf 66444005) (lf 9020138414176276) (lf 66444005) (lf 66444005))) (node (node (lf 10611335695) (lf 13423423281176) (lf 10611335695) (lf 10611335695)) (node (lf 92851) (lf 14180660309020) (lf 92851) (lf 92851)) (node (lf 109267) (lf 15972895346736) (lf 109267) (lf 109267)) (node (lf 66448053) (lf 8316454725253168) (lf 66448053) (lf 66448053))) (node (node (lf 28628560531) (lf 17482447125582) (lf 28628560531) (lf 28628560531)) (node (lf 16021037) (lf 15416273426472) (lf 16021037) (lf 16021037)) (node (lf 113307) (lf 6624438387743752) (lf 113307) (lf 113307)) (lf 6886012574026480702)) (node (node (lf 25442841) (lf 7471888054907920) (lf 25442841) (lf 25442841)) (node (lf 66109) (lf 8879267780785204) (lf 66109) (lf 66109)) (node (lf 27576901) (lf 12117457523724) (lf 27576901) (lf 27576901)) (lf 204075))) (node (node (node (lf 43855495) (lf 209251) (lf 43855495) (lf 43855495)) (node (lf 14911036943) (lf 15414394371100) (lf 14911036943) (lf 14911036943)) (node (lf 16247378252996) (lf 17622153887758) (lf 16247378252996) (lf 16247378252996)) (node (lf 62772943) (lf 9019316196368422) (lf 62772943) (lf 62772943))) (node (node (lf 14177456430726) (lf 26221245468) (lf 14177456430726) (lf 14177456430726)) (node (lf 8470160935) (lf 17344184225820) (lf 8470160935) (lf 8470160935)) (node (lf 61017) (lf 15971287879740) (lf 61017) (lf 61017)) (node (lf 66973427) (lf 7331292567861298) (lf 66973427) (lf 66973427))) (node (node (lf 48050839) (lf 19337852944) (lf 48050839) (lf 48050839)) (node (lf 5696916990821685276) (lf 17488603052072) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 32815701) (lf 8385581150655496) (lf 32815701) (lf 32815701)) (lf 33881697)) (node (node (lf 59857028) (lf 8951418400057360) (lf 59857028) (lf 59857028)) (node (lf 28642216581) (lf 8952248670928954) (lf 28642216581) (lf 28642216581)) (node (lf 27577895) (lf 13494268229644) (lf 27577895) (lf 27577895)) (lf 208179))) (node (node (node (lf 27015844487) (lf 199029) (lf 27015844487) (lf 27015844487)) (node (lf 12869165) (lf 12392604915740) (lf 12869165) (lf 12869165)) (node (lf 8389164117101710) (lf 14522670142502) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62247601) (lf 9023439365003302) (lf 62247601) (lf 62247601))) (node (node (lf 10884489741) (lf 17587240) (lf 10884489741) (lf 10884489741)) (node (lf 8668436843023510) (lf 17488603052060) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114327) (lf 16797532743742) (lf 114327) (lf 114327)) (node (lf 128635) (lf 8317830725410876) (lf 128635) (lf 128635))) (node (node (lf 15480339) (lf 7469963909544976) (lf 15480339) (lf 15480339)) (node (lf 16543279) (lf 7191378906877996) (lf 16543279) (lf 16543279)) (node (lf 115423) (lf 8597924335351816) (lf 115423) (lf 115423)) (lf 203659)) (node (node (lf 14103629321) (lf 17475181230104) (lf 14103629321) (lf 14103629321)) (node (lf 10890807817) (lf 8954177916565600) (lf 10890807817) (lf 10890807817)) (node (lf 24753131261992) (lf 16798721298444) (lf 24753131261992) (lf 24753131261992)) (lf 209815)))) (node (node (node (node (lf 99975) (lf 213327) (lf 99975) (lf 99975)) (node (lf 6588487181) (lf 6556683130660888) (lf 6588487181) (lf 6588487181)) (node (lf 8177645701663880) (lf 17620541702152) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61707947) (lf 6626089265810452) (lf 61707947) (lf 61707947))) (node (node (lf 10342375949) (lf 26210220048) (lf 10342375949) (lf 10342375949)) (node (lf 16655125670067) (lf 12531118139420) (lf 16655125670067) (lf 16655125670067)) (node (lf 30253882057) (lf 15349989276714) (lf 30253882057) (lf 30253882057)) (node (lf 16807945813) (lf 8176266186360874) (lf 16807945813) (lf 16807945813))) (node (node (lf 11415071251) (lf 17480968371258) (lf 11415071251) (lf 11415071251)) (node (lf 33738290867) (lf 8949358694788126) (lf 33738290867) (lf 33738290867)) (node (lf 111257) (lf 16799551514734) (lf 111257) (lf 111257)) (node (lf 34560404157) (lf 8319481066606660) (lf 34560404157) (lf 34560404157))) (node (node (lf 15281266963598) (lf 17336668019728) (lf 15281266963598) (lf 15281266963598)) (node (lf 34141467830) (lf 17479744648238) (lf 34141467830) (lf 34141467830)) (node (lf 124645) (lf 12938336279564) (lf 124645) (lf 124645)) (lf 214297))) (node (node (node (lf 51718789) (lf 218459) (lf 51718789) (lf 51718789)) (node (lf 62218925) (lf 8881875362824216) (lf 62218925) (lf 62218925)) (node (lf 14649952781) (lf 14519711049742) (lf 14649952781) (lf 14649952781)) (node (lf 66443949) (lf 6204154091426854) (lf 66443949) (lf 66443949))) (node (node (lf 10615537167) (lf 13425302336536) (lf 10615537167) (lf 10615537167)) (node (lf 47539861) (lf 17479207775260) (lf 47539861) (lf 47539861)) (node (lf 109141) (lf 17622162800688) (lf 109141) (lf 109141)) (node (lf 34021427925) (lf 6909217270168624) (lf 34021427925) (lf 34021427925))) (node (node (lf 28635900549) (lf 17488621141116) (lf 28635900549) (lf 28635900549)) (node (lf 16793237045) (lf 30089960488) (lf 16793237045) (lf 16793237045)) (node (lf 128723) (lf 7328538151626760) (lf 128723) (lf 128723)) (lf 34560931519)) (node (node (lf 12817) (lf 7895062595801104) (lf 12817) (lf 12817)) (node (lf 101059) (lf 8881879120920628) (lf 101059) (lf 101059)) (node (lf 62247653) (lf 15965762901004) (lf 62247653) (lf 62247653)) (lf 215343))) (node (node (node (lf 9808646663) (lf 207209) (lf 9808646663) (lf 9808646663)) (node (lf 8468059663) (lf 12079132) (lf 8468059663) (lf 8468059663)) (node (lf 6020685853485732934) (lf 14523739169812) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17486886587598) (lf 6909078489036838) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 4464141) (lf 27669333532) (lf 4464141) (lf 4464141)) (node (lf 10915272581729302) (lf 15420568410140) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 36375) (lf 16795921606716) (lf 36375) (lf 36375)) (node (lf 64868023) (lf 6909217538604082) (lf 64868023) (lf 64868023))) (node (node (lf 48053911) (lf 12526286288912) (lf 48053911) (lf 48053911)) (node (lf 34006723245) (lf 14591636560940) (lf 34006723245) (lf 34006723245)) (node (lf 32815645) (lf 7330462296989704) (lf 32815645) (lf 32815645)) (lf 131839)) (node (node (lf 5298136284355380230) (lf 20411594776) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8036632260609156) (lf 8881881805275208) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61198023) (lf 16380497262604) (lf 61198023) (lf 61198023)) (lf 220469))) (node (node (node (lf 27017941637) (lf 199555) (lf 27017941637) (lf 27017941637)) (node (lf 12868137) (lf 14041878648860) (lf 12868137) (lf 12868137)) (node (lf 10892384785) (lf 15349719791654) (lf 10892384785) (lf 10892384785)) (node (lf 67490513) (lf 9019316733239338) (lf 67490513) (lf 67490513))) (node (node (lf 23794622089) (lf 26220194862) (lf 23794622089) (lf 23794622089)) (node (lf 92825) (lf 14039999598622) (lf 92825) (lf 92825)) (node (lf 8670640303869078) (lf 15971289976900) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66976507) (lf 8389848737566780) (lf 66976507) (lf 66976507))) (node (node (lf 49100435) (lf 11839088906256) (lf 49100435) (lf 49100435)) (node (lf 33324591) (lf 8950872402335788) (lf 33324591) (lf 33324591)) (node (lf 115297) (lf 8175849306094600) (lf 115297) (lf 115297)) (lf 198921)) (node (node (lf 87595) (lf 7047752515075096) (lf 87595) (lf 87595)) (node (lf 5911824443228325896) (lf 14519709476872) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 61198025) (lf 6203875992292366) (lf 61198025) (lf 61198025)) (lf 219457)))) (node (node (node (node (lf 13351210519684) (lf 221519) (lf 13351210519684) (lf 13351210519684)) (node (lf 14641550861) (lf 8878989144779800) (lf 14641550861) (lf 14641550861)) (node (lf 61709003) (lf 28366627852) (lf 61709003) (lf 61709003)) (node (lf 12815647313021004) (lf 9018901463585812) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 4830534739116168196) (lf 13425300239376) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 8201201173) (lf 14180391872540) (lf 8201201173) (lf 8201201173)) (node (lf 30253882001) (lf 16385210637354) (lf 30253882001) (lf 30253882001)) (node (lf 66448115) (lf 9023439901874218) (lf 66448115) (lf 66448115))) (node (node (lf 11415071237) (lf 17344202864712) (lf 11415071237) (lf 11415071237)) (node (lf 6697975103968410) (lf 7895339352758302) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 63051) (lf 11425696716808) (lf 63051) (lf 63051)) (node (lf 9024618900871356) (lf 8390129521055848) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 8141329) (lf 7190000759236624) (lf 8141329) (lf 8141329)) (node (lf 17480431529118) (lf 15421642156078) (lf 17480431529118) (lf 17480431529118)) (node (lf 118467) (lf 12114504722444) (lf 118467) (lf 118467)) (lf 200999))) (node (node (node (lf 10228231) (lf 215393) (lf 10228231) (lf 10228231)) (node (lf 8468586027) (lf 21218475036) (lf 8468586027) (lf 8468586027)) (node (lf 31863445189) (lf 14525348215822) (lf 31863445189) (lf 31863445189)) (node (lf 8882779749193900) (lf 8174478943081510) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 21378702983) (lf 15419375140888) (lf 21378702983) (lf 21378702983)) (node (lf 64322229) (lf 14593515615260) (lf 64322229) (lf 64322229)) (node (lf 6128983214411523092) (lf 15971285258290) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 126583) (lf 8176266991667248) (lf 126583) (lf 126583))) (node (node (lf 7471476828873860) (lf 7047339124469776) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 16017965) (lf 14183076237352) (lf 16017965) (lf 16017965)) (node (lf 128667) (lf 6696456399899656) (lf 128667) (lf 128667)) (lf 9024756340350174)) (node (node (lf 22051) (lf 7895337473710096) (lf 22051) (lf 22051)) (node (lf 11428729413) (lf 7191380249055286) (lf 11428729413) (lf 11428729413)) (node (lf 64346853) (lf 14317294477324) (lf 64346853) (lf 64346853)) (lf 198961))) (node (node (node (lf 9808654857) (lf 203117) (lf 9808654857) (lf 9808654857)) (node (lf 14914706983) (lf 26862440476) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853350202382) (lf 15349983509524) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 67493609) (lf 8386822127777830) (lf 67493609) (lf 67493609))) (node (node (lf 6581132809) (lf 30089971228) (lf 6581132809) (lf 6581132809)) (node (lf 64843443) (lf 15420836846620) (lf 64843443) (lf 64843443)) (node (lf 114393) (lf 17617452580412) (lf 114393) (lf 114393)) (node (lf 131829) (lf 8316593774820412) (lf 131829) (lf 131829))) (node (node (lf 9857674860046344) (lf 14175560022032) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33872508076) (lf 7190004517333036) (lf 33872508076) (lf 33872508076)) (node (lf 58043085) (lf 8597099701624840) (lf 58043085) (lf 58043085)) (lf 67500769)) (node (node (lf 5299825684776764422) (lf 12527360030744) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 54366919) (lf 8881882342146124) (lf 54366919) (lf 54366919)) (node (lf 62770855) (lf 17617720998924) (lf 62770855) (lf 62770855)) (lf 217399))) (node (node (node (lf 13764332424324) (lf 213919) (lf 13764332424324) (lf 13764332424324)) (node (lf 46488209) (lf 17340426115100) (lf 46488209) (lf 46488209)) (node (lf 10891858449) (lf 15971282112550) (lf 10891858449) (lf 10891858449)) (node (lf 17624191848656) (lf 6697972791801898) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 23660403848) (lf 30115938350) (lf 23660403848) (lf 23660403848)) (node (lf 8471737899) (lf 7893140329486366) (lf 8471737899) (lf 8471737899)) (node (lf 25473609) (lf 17620557430852) (lf 25473609) (lf 25473609)) (node (lf 66975475) (lf 9023442317793340) (lf 66975475) (lf 66975475))) (node (node (lf 7612941) (lf 17336668016656) (lf 7612941) (lf 7612941)) (node (lf 17062196791) (lf 7895890987624492) (lf 17062196791) (lf 17062196791)) (node (lf 15491736383696) (lf 8316999112361992) (lf 15491736383696) (lf 15491736383696)) (lf 208137)) (node (node (lf 5372023466279846922) (lf 11840162648088) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 31325523593) (lf 15348101308424) (lf 31325523593) (lf 31325523593)) (node (lf 120427) (lf 6626913094231054) (lf 120427) (lf 120427)) (lf 200005))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c19a52225886e5af84626a58ece3b7cc060df811621b8edd3d4ced66c39ef66be8b6a1da839a0e8846211c804201a9a963b39a526c19a6e0df8116301886e25c83fe1e28f5243b8ff93b5cb8e3b596566b385921188399698c0960f2566b0f083c60098b3610856573b590ca2e384665959a526c183b201c838601a9afa2259a6e21b830a54e50cb2e390c93b5cb8e3b590cb16183993b5c3923b590ca11d565716183a1432da963b59b063018ece0df85927bd9a526be811621b8b663b7de9e0ff4ecf6a583926ab9e8a1208ece0259a613b5c4726b383926ab875a36f9b113b3da960e49aae7a284860f28bbe6c243b314e9a820ec85f63b58ece0e8801e3b79b0e7ba86c211984726b19a961809acd3b7c53a3b383a201a9a6e69480420078ed61099ef66be876a6a083b217d83922da85461529ac66b3852a11884727b99a966c19ef2045886e0ff9eb27a84ecf6948ed61098b8659a9a960e49b062e39b0e7bc838e2d48b2614e9ef66be876a6a08056045886e31190b642f8ece3b78f5240083fe1e29e8a25b89720f29a6e00a82813b5c53a0e49aae0e68b866c18ed65954ee73b990c97b6d0ee3ce5a830df9a9614e9a8259a9b032e184660e65a830e09ac60df9a961099ee20e5566b7ba965659a9b0d0ecc53a0e49aae0ec84260e68f572e19b063b5c44a69443b314e9ef66be83926ab9efe2e1839a0e88472119801e008804201a9ace6949a9669b8116152853e6c39ac634685321669ee616d9eda6a08f523d58ece3b58f3e0ec83da3719b017bfdeea6c3965659a9a967bc9b062d8853a7bd9afa6949efb045886e7a784017bdc0722e483a1595deea6c39b0614e83926ab9eae0e683966be8b262de801601a9b02694889669b886e15196566b185b60f45ef37ba9b0e6c1853a2ff8c066a5966a0e59eef006841959adb0614e83926ab84626b39a52150854a6b19a6e01a83a22cb8b7a2e49e4e6c09afa22585b616c886e6a09aea0f6848a59a5eeb0e48dc636f8d11428d0a23ce4f433b78f41427cb223b9909d026c77202688ca2ee87d1305cc060fe4c133048c162a05edb0e49eda6ab5ee76a59aae7a2847e1749ae93dfcf3a43b8f7d7b8da5200683926ab84421129ace6c186267af5edf3df84f97b6da52437c11610b83f50ecc76a0ec8b0e2e58ba27a88b4e6c2886e3039b050e4d0de0e45ed743c8f55228ded60e78b262ca88a17b5c01600683ca2cd8419143c2161435ed37ac8f017b3c76e01c8b921ea5ecb1db80722e487ad7afcc1a1074f2728489913b8cee23c95eb343b8f513e4cf3e43c8f91228c3ca0098419225c8a22958895437c46e11a845a6c19ace6949a964379eb26be8b920e89eb26be8b9211b9b0611a9ace694845a6a590de301842614e858269b9ebe1579ac57b1c14a7b0d0c63c3d0723c35ebf014830a1db81160df860208584023d48ece3c08f1a0528252214896e1ec5eb3694845a6a5811611b9b06301837e11a9ace1098b6621b80567ac9ebe6b186021008f523b38f0242d814a312830a3889a6e1659b0d7afc0561da856e15c9a6e6c3830a25c814a1e29ebb3c29eb743990017acda52015846e6c1886e2d9876a11a9ace1169a964378116301837e10983a22cb8b8e6c38e2231290b642f8ece3b78f5240084021e285f618089726b19ea669b50df0458c060df8426007804201c838601a9afa69b876a2d9886e0c2814a3c08f0a3b38ede3d49002100878a17d860225c9ac66c386c334685350e4deae6be90de006804201a9a5269b83920e6853a157858615d9ac66c39ace0e0821634589720c282523c68ece3e3851617d86021049a950e4c06a69b9a52010801a1da8b2a2d48b862e383926c19b0e21b89721e28ffa4008ece3b78f523c290be1069a960df8c06045843e100814a31285f60c28e121b09acd437deae6be83960e7853a160855e16185762ca8b522e19a6e6b19b0e6b39b0608589720e08d163888d3a4378ece3e3851617d86021059a957abc0722e4839d7aacc2e049841d7a9c21a14d56576a083da5955ea33c08ffa05282461e250a33b390a22f55e9f3119e9b3d490ee42d5e9714a852e0078b2e0e95e932ac8a0a2bf5abb0df808212983b5067cb8238e419b06680260675a9f01f8b9e0ed5a876a19a9e6a984b26ae5a9f121847e6bd5a876a19a9e1269a8d69dda7669c9a861229a8d69dde9269f847e69d5e93128847a6a95e8f2ef8c0e32b5e8b6a09aae11e9a95613cade2878ec62c047f320287f227b584b612984e27b5e8730a84197a0c64e383ce0e3828b4d20cc2e600f482720c89c220949831db89822e287b1307cc223078a8179fd07a2f8d0fe4124bdf2f88b0e2f75e7b20d88753baceea40e5e773818e8579cc83a2235e6f309842119ac2d619a861179ac7de1e08912190cffe43c904118fc64229f863d799cc063105e632e68c0a3255e5f797958219794f9797c6621a296d5796c2ea0ca5e571b3850a16a5e53142865a1545e4f0868531) (ReplayFast.packedGroup 6 0x4159105440cade7d450171ee9e7a1fb90164084e273898246440606f0ea9cc5412d04a1fa606b2518b09819c17a05f803d24bcab624b8afd818c94e03c82ce279882d817c57a17c605b0ea9c85813cff21d9604759487657e2cdf637c8b4d406ca5e29f8e493dccf7228b8a1e80d4f7b43a90193dccf723ae8f7a0daa05e3ae9f8a479a04d805cc5e8164f733aea0620da8f7a8198eba0d8a0167e293125c28dea1b6a0465bc970a0a581065ac84e232485ea5ac970a2b58aea1cb96ce0cc8d8a0ea81523dc8e65819df725b54f333fd8f31818c36a817c35a7e29411816cc4e2d360177e294ab0d0a015442d10a13894a9815c57a1ac5f472b79f45814d10e2b5910a3965f8b2b79f893e5d0e63e55f5b37a8ad61bf8d8a3964fcb7d68fc9813ceba28b8ae637b8d927e68e7e3768cb217b86b238f604b37a86fe19a60470a58aea061833217a872d7e4cade7e460432b98caa39f8e8636a87297cbcaea1c99f2d80fcaea32a818639f89e2236501340a901125ec95a25e600b2ba8aba8024b032b78b01598ca125984f7b0d08f7980ec2f22108a811c7cae61c75fc71ef9fc53dedf723de5057422905580ccade802ca222c0502b44390297cdc70e7ff4f7b3dea01540ecd923a99f9a3eecdda7ef9f4d3dec36a8028aea7cd82960da81061c696ce5ac83aa13887225c28d8a2b586ca0ba8aea0d883264c4815206196f232484d23dd8f6e3de908a43a8ff640e8fba448a03239989ae28f88bd598c95e598498725789853cec95e3ce60370daa00980cc6ca16b83aa5ac602f2b18c6a38e602b3658be6376602727b8dda2fe87d1808cac638e601f37e872235dcae63a98d923a0487f2578ac235d887d806c7222b99f35805c36a57f56633569661804ceba342600f2ba9f35796caea796600b0d69411801ceba7e060033fd8f797ffc3aa16b4f73134911a263d0da3dc426f257898d098c26e098803d7fecaea0ab82ea0cd5ff729e889d7fccd4a2d35fef19b8e257daca5a29786457cccaea7da471f1c79f317fac0e6036803d0b6c2da16a9fe71849fe33ed9fdf43f8fc97f6c95a1df89757decde27de4fb34438fb1417d10e41789b57f5cd9e3698b4d7f4cade2518a1a2be4ff33fd8ff17f3d11a40dd0da40d5fcb31a89422265f932548b0519ac50a19a5f8b2ae8b01263c26a2635f572598a81236c92a2365f532ad893a2be5f432fc8b4e7c3cc4e37d8e39599cb7a0e656632b0898d597c95e7c3565b2ad893e2bf564f43a8fb93cbd0ea3cb55e33658d8e2d341070419f8a57854ab443964d041d4aa0418a2e7e441077d5965e3b18105594df42442564f3f88765041d4aa7e48aea041966617b85ea59396521a0836a5979f522c096622a18ab27dd8d365965fc732a88cd7f0ce0237f8b4d7efc96637f8d253c9c95e3c95fbb12d9d617edc95e2af898d7d9c95e26341070418eb27d949871e389854ffc95e261508742290854bbc21a14a41070418a2e28793fe0dc965d041df660418ae62548b09041d2ee0d894a9040c10200581057eccaba3905f4f2fc9f4d7ebcd463598b4d7e6ceae3648ae634f8d5637b9f997eac51a18f5fa737986663895fa31429d997e7c51a1915f9b39f9f973268ca22d35f930d693fd7e3c2e605e83257e2c34252a4fc33fd8fc17e1d10e4425f832b18c6a3915f3f1a49f3d7dfcad636286e63965f677d994a97decad636287123965f7736286e67d85f732b79f517dbc7be20b50fb43f90f9440d1027db897d413d04e38990ea440504b412901743f90157dbd0ea4135f6b1c682ae7965f670da965d7d8cad63788e9a7cf8e5a7d7d0fa7d6d0fe4444f2b41290fe3ca5f570da94a97d4ca1e7d15f4f3648ae62f98b4e3808c9a39f5f4b34f8d562d34f374228f357d1caba3af8b017d0d10e3f85f3f3a69f3b3788e257cdc2967965e932b79e913cecabe1e389893bbc0ca3ce90ee3bb5f333819f2f36a8e810f3cbc60f35f2b7ca85ce7c2c9ee2f19f097cac3c66c3cd966c35f2702383c97c8c1222a05f1f30284b604683fd7c6cbb26984fd74348fd57c5c11a12983fd7c4c5d20f15f0f2ac898d7c2c0a20f25f0704784197c0c76a21b8789159c5667bfcd1a14c500b41c90097bccc1a1065eeb7ac83fd0fdc4a217f83fa0fd8b1600283bd7b9cbaa2d35ee31f1803d7a8c76a25c87857a7c30a6c45e8b39c872d6c4c10e06c8139315cc562d343cf02883cd6c3cbc627b498301b898142ad0e642a5b0b0bc82ee00f4f0743c8f056bece223125abb3d68f426ae4ecb3b280116b1c2ee1914ed33b480116a0d0e642f5a6f1da8b6a25c87893d5cf1e4398f0921fca0e26343b3222887e2a043930e49aae0ec84263d5839a694844215d9acd3d5c3b20e48f566ab4f8f43b8f8d5afca7622650e334e82523b8cee243856573008b9a3d4cc42393cb2242d90ee4244e3f38f8a5a39343b30ec9ace0e487566ab4ed707581391ecc76e1ec4ecf02889ed0ecc5763b59b0e0ec9ef66be8b6a3d48b86)) (q (ReplayFast.packedGroup 6 0x188b860e74d6f2e38399067cac235b819e4ff61f3309841587bc0320a061eb4ff8281879cb860e661e30089fd5877caaa04d830d83fcbbe83f61db2ac8a0a2c061d72b08c5e35b8e39874ca8e2b361cf2a388fa2b361cb34488c634061c701a8072262615f283a15d86fd3fe86f9f65348c52e3488d1e3a061c37d993fe086a1bf01b827186eca5a297864986dc94e7b3484b27982aa234884a00f4f3b2838f3986cc41a3098c1a34261af1c3a09f32487ba20da09e3996067866a06620ce19a0cc832e0aa883186adfd63a261a72478caa34361a32cb852d867cdea68c47cf0ba832d060c7ce06088d1866c2e20a88329865c94e0845f3f0b89f3d864cbda032a18f3be90ad862e04a3f29f59861c2e22a0618320d88b585fcc6e3915c5b0919c59818c2aa818609b04ba09985eca1a2528b0985dcc6e38f617328689462c25fe31bd83f2749455325f9fe2154616f30e8e2981fc01681f471701a87132e383a51c1c7121c187161c096251c1d6061c197151c4cbae1bf87125824baf1c286f61c396352eacbae2ea89ed85aca8a25f4b6f7e28b722db6053142935968ce0522b3473f2ba8ae61cf5a2b68a8e2268c61671df89797d4df527ce4b072498b05858c40e2d34fc33f091217f8d0563ea5ed714286fe362a04a7f885a93e0ded63e0615f1ef891e20b615b35c8e3d855cee63115e7331a9e71814e05241d42872b18c6a223427b0a1801e09e61532898bfa207614f2508205852c11e00f4b6f2db8e3d1a6cde21a64b232c88ff9851cdea1c08ad9850c7762a0613f32a88cd7fbcd367fb613b1df9dc984ddfc239f61332df8c0e2d35fef3799fed84bdeba1e0612b2e087a9062c2e60628325849c7d227b609b2a69e7a8268975848c28e7de89b736289b6445611f2e287a1846c7be23361173638d25844c9c627a82cd843cc6a2508d11842ca7a22661072e287ad840c7ba6a760ff02583d179cc91679c60fb3a98dee83dcd9239f60f3362a04183bcb921ec508340d908183ac7260ca60e722b9fce39560e329d889d837c72283560db00a8271835ce063a060d3445828a26d60cf0198895832c83e2d34a3f28f8e5543aca0a43a60c72d3a0c32118c9e23360bf2f88975147c03209c42a70a9851d82ecc2610660b77f58e7d82ce02a7e28e4182bc7ba22c50672f5906642960ab01987a5829c83e2a050e72878ec62c242b30ac90e5828ca1e5964ebf2878afd2beca1e3af8af979fde7e25d609f7f388ad826d026414609722e9fce397504b2a6877e4128979818c2a200f60433788ad980fc3320c982ea1cb451f14782257f1c83a2335f4f1ee88b97d0c83622c5f3f0a882257cdcbbe0f45f1705488b13c6ceca3c65f0301c8b920e95efb32a9e6b37b8e7d6a7c83622b510f01b87a943fc0123c250f31ef881d024c09227b50ef1e693fd43acab22be50e70a9803d437cbe67d050db2d99ef9435c76a79a50d380fa0410fdc37a0fd50cf28aa06142ecd8a7cd50b33ab9f4d3b7c43e3b7509b2479fc5236cae223650972ab9f3d422c37a7c54ff72d99f01143c3821434e5b0f79a9d305c37e4374af70df8c150ebc37a0eb45130e08511145c38214543b70de83b50efc37a0ef43ff0df83fd100c37e10043fb0df83f9101c37e10147831da87811e1c76a1e1478b1da878922ccad222c497f256897d25dc95a25d4acf2b38af52b6cad6396431b2b68319397cad63974e572b58e55399cad639948bf2b488bd22ecad222e48af2b488ad22dcad222d4faf3fd8fad292d08a292401343980113c7d0e63c74ef74398ef5419d0f24194ed343c8ed13ffd0f23ff509343c90b9409d0da4094f6b4368f693d3d0da3d349b743a89b53d2d0ea3d24fa743a8fa53b6d0fe3b6502343f9021418d10e4184fc74438fc53f7cfde43550733f790b1403cfde4034f1741c8f153bed0723be4f234348f212c8d0ee2c84ecb43b8ec941bd0ee4334b234248b2141ad09a2c850674258b21292d06e29250634198a493b6d06a29249b741889b5004ceda0045eeb10e8c060df8e1e7999eea42d43bb0de83b9261ca0e2af8985824c2960ca4e632b58e61596cade5965a6f0169a6d7c7c37e7c75e772b99e751e8c76e1e847af1db87ad349c966349422725a82252c1cade2c14aff2b78afd2becade2be49972578995262c95e26249932578991213c77621347a71db87a51eac76e1ea48d32b888d12c2cade2c247d31dc87d1235cae223548cf2b888cd237cae22374e8f2b98e8d39fcae639f4e872b98e850cccaea0cc43272ba83250cacaea0ca4e832b98e813a2cae63a2492f286892d7fec71a7fe4d7737b8d757efcd9e7ef48a311688a1823c2920b343372ba8335822c7c227b60871df87ed820df3217c49231ef892220b607f00a827d81ec83a22660772898eba81ccbfa376432f2ba832d7e3caea7e3606b1429ca11ffc7fe27b5a8325c99691a6cd361a6492f2b7892d400cade2898ec681a4e276a090011a6c95a2ab869a3895f53) (ReplayFast.packedGroup 6 0x126c57612649bf0d6836a4fe449b52a849a611868a299449b293849a2b78aea26f981e16085867d998b666c9eae0bf999625c949a0d595c9607c306299ca661268a622b98ade2ba855e607834a0d59e5e4f586461788739607cade2ba949e0dc980f17b93a952ac49a2b78aea52a947a0d594f95cbc5c25c8cbb20f1571f3458515586d7063a7970d585cb7a583c0620e74f8325c95cd3b7c42e3e04baf21b96dd277c0527a749b30d2949d1d6cbb20f447072d98edd169cc060ff449b15d8499146c51a8b09611146c3425cb449b88f8ae62ba875a14685a61c183c60f0849a2ec808e1ce981d1c1c55e169851a1d6a23e2b98aea1ce8a6629886461c198f60f6849211e99d2676a24a64b47072b98aea1228bae1c198ee63985fa5de449b126874626c45a7146875a169a23e277853a2998a622b78aea29389be15785861609f6658586465c798f667798be65d83d60f68d16085980e674a216671805a25c8b6a583973e0d190e1585cae62ba8739277cae62ba83c60f08bb2023855e1ce8a6629886465c7981d146c51a1d684d62998a6215785c2191961a8aa451b88f875a13885a629889da2b789de2ba8a4e1578586177851a1198e4a5d08356585475b2998a622b98aea5c885e61ce99561d696195c8c4fe659474b7999e9a7c747472ef83c5169c74a1d1972261e994e64485e616957ff02583c1169ca66298998e169971e1d6c55e19145a7122847e63b85a664a474b644874a5ff8759607d80e0f899d11d6c7421d657ff2998a6261c99125ff864a1d2874688f988260783da11d8cd658699d1620c09617983c1607ca66298864a58698f55ffc74a61ca23e169811e89c9a2211997fe36f99055ffc3d60f68dce607474b61c99121d1a23e1d29882169811e638a2725ff83de373995d620d9562998a62192961b89e96191d2c74664499561d2996d61cc7465c8991261c874262047475c88ae22ba84fe066987a1d1988e3888e1e6268dbe62747472ba8ae213f819a61e845e1468746620572f0d595215c8d9ca644972e66398922998a62116864a13f86665c859cb644972e66398922b88ae6116992e12d84a667698f67a38cce89899d5647cc02311572f644972e1bb8ae62ba86ea89e86de7e7962d5cbd9122b98aea5869f9e8a886f21b99605586cae62ba961a5cb86f2582561b2b98aea1b586da58658936448a662989892192991e67299e665559cb64498926478a66298864a67299e7179971f2b98aea1c1961a895971d672d91288f998e67298f60f699d216199de3868e226798cd667559cb644989264b998e647842689399da7c78f663f785866778e1a38899e66758cd633899d267288aa798624f6638ae22b99e8e6758e2216199dd647d91e125848264b591f65584ae647589364481528b19892893a2ce63d849663862cf12e848e65562c72b78aea8b1a2cb584834254862c72ba83568b0c36a51f62bf3a88e9a5d15f9f2998a627e759132b98aea1798739641d90638899118adc08e0f05a231199a218a2c08e68acbb20f25a2368899c26698e1616199b1688c58668a8e1e3869a218a1ca62293a17d659cade2baa2b5624d892659849a8a259678a19955624d892676849665962b78aba2b68aec36a0d892e18adcade8ab8aea8acd49e0dd92998abc3520d083564b162ab655875666362a71bc86e61b696258a8d61a1b8971d8a7d4768a6c36a57d62970d0a2930d594cd8a3c2fe04e473701f87358a2c4c612f987216998e18a1c49e124988216998f58a0cbbe0f2627f12b811a0ff627b2b98aea1bb86ea1b496351d6d98e1d699e589dc7e62f662732b88aea02181a189bcc0a0ff626b2e68bd9899c0821308735898ce1e679625b300a259146cae62ba851a1ce625f023803d896ce1e31062571be972d1cdcba20ed451b14687351c1cae62ba87055c8cae22ba960a5c8815e4c862533168b4d59fd68659f88ea59e624f2b88ae63098bbe32b624b2b88ae63098ba632b62430479e6d146ca66298851a19350732f690723d1623f17b8ade892a24288f94cd892caea8929475890c33a890624b2b78aea4f8d5f60d793e1891d3ae890c346500623f0d393ad64fcbbe69845a72b88aea16949b32b88aea11f849664f9892169c11e02581a1168c5a626c85a188eca2628b80fd88dc0561e09eba04f6233306845e7c14f830458f8188bc8067b34f83302848613e8f820ff4f7f0208b9e2c5c48e13e8f7e0ed4b0f2c38b16311622b4038efd889c11611e83fd888cc92397621f1ee88f222c621b2848ac235693fd318cca61f288cd1e6cabe20e8916318879a22362172048b7601987ad884c9fe23c8acd883c9fe2a48acd595cb56595620b446911e40d908622b899a2b3620728580e609982cd880c0662dd88121ea61ff2b08ac61ec4b8b2e08b8a38f61fb32a89563445bbb6e49e4e6d15b9b10f9ddd09dc01600a82756d9db9a6d99d2210d9bb96d9c43a1139b656e6ddbe73f843e6e661e32e1a1e20e761f7))) (q (q (ReplayFast.packedGroup 6 0x4c163e30c2825130acc2a10763b740a9f868ed63df0ea84d18f6ccaa83e62e37e1902a324a2e239563d700983c935ed8e235e60bb15a84621898b4214d803282e63a3118a3a18f4c0520c281398f3c58685963cb020848e0ed63c702380fd3c6db0e849441730a8415092cf1a09259671ab99658f0cd8a3a79a318efcac237b8e398eec95e2598d798edc8ba22d89aa28f63b3364984e4398a5a3348e7d8ebc9e60c963ab3818e7d8e9cc0a12c83f98e3c01e005a38e14c63a318784112d0c01e0068626118841e2d085358e7c0462d5886e8e6c7e21e04af710e8af58e5c63279b639311983a58e3cb3a0f4638b25490e58e1ca1e3ac8b017d8c99e7d84c2f30b84195f6df9a8cf57b73a78ea25f656373a897b543bcd6228490ed58bd63658b59d70d699d585ac9f285a59db27d99d9672c2e2672456330b8561809e02a80950df3ae90dd827c8e682761af362a1ad212c2a221261232b5a121405c8e640550db0df90d9435c04e4355abf3889abd8e0ccee33588958dfcbee1f0881d5edce9e5ed637b89284758ddcde238a600737ea0058dcc96a25985318dbcde2397636b2849fb58c4cbfa2095fc72b8883a245a3127f162e323aa2e12fdcbf62fa8b4d8d9c84204a6143258a1418d8c43673b635f2a48e298a9cce28a95f3b2a49f398d6c83a23563433c890051e6c95e2b8883a2458c621e6479f1e789898bacffe429479b1e6a2e97d5cb4e3839f557f2cac67f261df37b8eaa8d046971a5a1dd887ca8e88763577ef9f9540cd0323dea339434cdee43463537d989962839ecd367cd9e3a04b832e087b18d3c06a0a057171b89715430cfd643042ef01a8395096c25a0bb56371bc96358d2c3420d595991cdc3d61cd63472e287b18d0e02e15f9f818cfceaa37ba02d6c2ca5a3a041832b8883a1e68c623838a820609b098cec7ba23987ed7ffde9a00f4e8739f8e867e5470b0a3870a7ff63371ca8e818ccc79e224504f2a7904d8cbc9420845b3f573959e1df95b10bbc2ee6cf632b25088957b0c1427b08c455c5c6ea5c5632725082098c8cab624e8afd064c0960644b072c18caa2498a5629688ce8c7c9e239f6103239a1018c6c34a4ee63170d595d58c4c9ce2a0630f0d283560d093d58c2c68256163072538d118c0d4ae13d92a5822c9523ad8b0936bcdae82262ff2e087a18beccb238e616f13b8765434ceaa4345fa72a9868e85b4d732a99fa5353cd723538b4d8bdcf423c262f330b884d8bbc8ee79e62eb3838a818b9ddca21b9ba13facf6a3fa565f282965d8b8c9aa6a75ee31dc9ee185fcec285f4ef33c18ef12c1ceb62c162df7e58eb639f62db36a8e7d8b5ceb67f4504f090904d8b4ce5a01f8eed8b3d66e13781058b1c67e1d962c340d905182dccaa82d62b308488c607f62ab0218191865c0f286560ef01ca0ed8a9ccb639f62a33b6911189ecb8a1e86273160a26301a83a1895c06a0e9624f0f083c60279b0d158c126108421b086856214c624b2e183a188fc08603d622736a8e89887c83623a8c928828e6187ecc92058a181874c8ea87443a72e183a5869def620961672e383a182dc92a235509b32a909a8698a762118bf682d61531f08bc984fe1fa340613b3789a3179fc8fa1df9e7e2b3577b0fc861558dc6e21b5977958be2a658b963583ac0160068191748c65a199865e5b15cf773d9d2276d860276f5cf783a9d0e17e9cf583ac60617f9da182ec41e2ca83a5823c77225889ed7e7de5e23a95917dfd12e0dd91c17a7d18a0d591c17a6ca16097a08d797c8e623e95bd787e2ae8ac5c6376c9c621519e1d6cfc522089c2920895a3b879839a2e38e39688db3a68e83d66cf562f1b5962d679d1127f786113b6c95a2a68ed9466d1b600f40d7466803d034c0d200080d5677ce627f3a18155bc6da1b3956d676ca9a859562f1b386da58b59d70db83724b153fb4fe83520d5928d4fed3fa0dd92753dfc3da3df504b27d9049674c42e88959cb0a8832565bcae665b58932a29891183cde218359c7018839566cc2ae83a509b2b990993fdc0563fd4a472828a451c5c5961c54afb2ae8af93a1c5267ef4d9f3698d9e7f09f963a148af23c87ba22b59970ba8aea37e8ac62a0598f0ba832565dc836887596f258877228b8d9227b59673578e3d413cd36413897d657ca0a2ac93fd653c93664a592f29f8e45490c94e64a52370d1912d18dc6362a0428723898e60a1923348c88ea23e923548cd24223c92310a1c76e1dd828564ac76e1dc80f228a8821644c92a63b59071db87762b18c6a22758f7239a13963bc7761dca13d639c76e1dca151638ca1226258bf28b89621dc8d9a0a789ed62dc342470589f0d691c1626ceae83d589327c8acd43cc91e43c588f3208bce3404a472ac8989183ce9a7df460b1838a461825883047a0b961ec8867b35873005801a06852074818b4d611cbb22de839e00583c9299c412105801a299581f3498b4d2c5c0822c54e5b0de8e5952ac08e03d4a672ca839d) (ReplayFast.packedGroup 6 0xdc93b1506c5c21d1531b01b87a5440d61a4408e9a4c68f728e283624c5531b4408e9a53f9f7258651035869f723a4961a8c78a1e44096ee5c396e6540a1da5c089f61df835a50685ee91796ca8e288e22498d364c6a09a5be631f5868e9285c561b5868f728c78e9e540631f5868f7253e479b2af879982ce21a3568ac22e2a0b182de19a14a9ca57f9dfe61685313054815a05b93125bc8caa82d88da29da31d79ac3c61d18da679a64ef0f197fe0f08b3e005883193ac6f672942f700d803a0bda141939e1e635b8e3d3cacf2a0af5fa31b39fa15aec68674896b90b6c50a0b664e35b496da1b79d227e864df0db92a15c2c3725c1561b5868ea23a69709936c35a53f64d73509f95934c3424ec64cf0d694f92f7c07a1f880ca8638bdd932c61a156852d8d0c37e046807a3b2424f25c8b66085824e30ea341931ca164ff50730f78b9e1f88b6641c8e597a8c05a7a843bb01f8b9e0f783b90b0c08a0b080f530fce2630f571f085971d033d00e3bf80cd930c06684a64bf2788dd992ecdda3668d8e14c64b7161a1e5516c86e25c9459438c9720168216345854643864b30d69545925e49667664af81889ed92ac7ba23d88b9825cc92825647b91e9891813e04e423503b28b90393eecd923ee64a728ba4a33648eae91f8dd9927cd8a28f43e70ea83e590dc7ba20da43528fe212324907640a9f8628f88ad926cac631ea46d925d04640aa101835cd928356493054832d920cd92837644335aa369399cc92399643335a826d8f9c2967e3a4327fa639b3a786ee8874c23308884d898cb7637653572a388ea4d54d7b289882d346cb8e898863e86e85723469ef635e5e472e3a2616c2cd926c2a38578ccb5e8e65d2b2e88c0a12aa441703dd0a72d84a670350a342883b56c8db2279187e278c5a9774a87e26a563df31b8eba91b488f2af878e2234b0b2878b096cae47e33f5a5b7809d1612a9cc55c5ce964b344e7139a3dd5acc96614d560b0a58325581c6d658296261b49605582c6ce1b796095abdeba05241bb06e81ae69056ab1f8a2355a9c29a02446d71b597155a8da5a0729b29596c29e0a587294c1d3065ac540b36499e23268ca292053074c1a4925028a1e596a3e54c1cec65a9a492502a1da85c96ae5a889fa2a6877e8e290e64c1892602d96aa536812e40564938e28a224c1a3227dc96b65a98aa64398ec6400892687696a25aa94da5ab877e04b89f640580ba041648f1c7841687c8e7d922ca121eb6487331a47d86bc2e60c9615b317a159869cc9e8465f2b2538bfa8695ccf03680f20b0a125232c8ca06659e728b8d920a58aea3aca0322948a5a29789ee83d809a0c959e3330a47d5dec2c65de596711a99c55dec05e07ba23d4e7e24e1729f29189c62614d4c971248c954e6c2966634afb2ae8af94e5d02a7e19a9e26a8e554d7c05e0a04fcb1c0935e3f2a1454e2c50a6799f594dee24e81b536b678a24e733535f37986765de4613379867a0b586114a2d11244591227f7964e3fc860a4a285a14d5cc9220da20a888534731b8eba65953277cb92df29f99b11edc7b64e552c326a88bd1edc7b64b783424b04afb9218af94a2c47a1d947b71ed935e4a29f324d5528b4a2939e7dc939a3788a1e3b191024de8b0a85c932623889264daa1ae4e247b71ed9f724e647b74a2939e3a687b617a9345921cdee364a2a67e68e39920dfae376528b3ac8d922878ade8e18a522968a5e83d92c20d6928a0a5832627ba172026647f42c8dfe62647b71ed93474a2835a4b047b74d586ce1ed939e83c91127f792c24d586ce379866a17b93451edd3962878ade3648eb24b0a47e40b83424b7835a8e18b0a4a28a522968a5e238829627ba0f60c987b62328c8205488ba4e2647f4d592c21b38de67f7866a4d185ee0d692894e5d3960da92c191ee3b641d64771a1876591cd6527d6646f37e86aa3915abb6ae908991acd923a264673a7989a5c3627f301a27d918c85e1f78781917ca222c2645b0a78a2a36b645711a85760e66453045a44f30184018aecc72225409f0f383d202789ed787e2ae8ae9e1d912c02600680f9911c4665854513345851105dc11a7c781763c58f613d1cf463d9a4430ed800a0ff643f29f83357b8ca2a7b8803e038882190ec4d61d96437676a2c38b088b18fdc18624aa3f590cc1f20b8832590bc29a05f83253b8c36a0d8928d34ec3620da9349093c21625c8d160938ee234e6343093a3421e2642b16c8529814d3628149349909dae21f89dd5908c7c220a641f00a8032065421f14a92ee08782cd906ca8a2a38a9656a5c5b34d9c59905def60e88b7a20a641304784218b3e2ce13884ee5ac622b2d787e2034a22a1e0640f89284760e551074419086624640b018a4072de83a1900c11e10463ff25a895e0a063fb346852d8fdc2967e3832608382e27fa61d737b8eaa7cb5ff32b0a1d67fc8e39898c59689863f301e804606a80c98fbcb562e7a2758fac01a065426f285826d8f9c36e)) (q (ReplayFast.packedGroup 6 0x2ba98be0da8a92199876e008803a00d802e47391b603591a27dd8d2a09a898646585aa46942877248aea45d917a49b918262f921e7d6911e42182852a5ca962a292150a1c286624836a485517b72491762b7876e886919a461917a37a86da0a1989241d9f868889165466cade2ba98be008803a00d802e466836a035519b1dba21a008803a00d802e78c836a4665e331b38aee27c8a8a0da9f7e4738dea8f088e223c992a4685c933a79c92748c36a4735c9345d98e7795989f0da915940cc77e27ea49684082ba40c42872b788f22388286639923d497c36e44b525b25198e5450d142495ca1e8c8525325398e526dc28a26d9f59488c76e4944adb35f8d9a48886da2b65253499a21a49852171db802200e803600b919a88691c945dd1760d6836e8e2912d46cc35e49951770dc989d2b7cade46c9175482cdfa72451b30d691b1475c9fa1a1904d425ce2221c4db32848d6a2644adf46c91d674892562b78a220a5a08e36c8d9a4854db374892562b78a220a5a08e1db9096494995e36ca1d9425de3249786e6748925628882962b79f724968e9a8238d7e810911243e909634d85ee482509778c925e42591b178cde32795c29665b5e3346c91d70d091d5748c36a46c5c932ba82ea850426b2858269720cd9a2ba82ae8235b0b29b8a6227b592f03a82115c3cc1a7c1570b297992d2dbcb6e391570711a9101319cac24ff4c573198c55163c06a16383955c0c1e61f980d15bfcb5a1f89ea15beca1e3ac8dd95bdc45a58351072a491067fb56f301581493cac9f63ca99d95b8e3ce37656db54495161df951d5b4e41e5b482ce5b5c282005a3e95b4c0869128195404c7ba1df88368ce901222c56cf164a1655b2cd3685a56c75b1876e88656c7284a0b15b0cc7234256bb86883a15addc5e0ae9ae1586c06203f55fb8939ca14dad5fa503931653e8ac63ae936a357960380b8a767f2536b4da95ff17a96194daceba04195022ba831a538961a28b94da1c383aa4da872e37e9a3957ed40e4c594fa54094ee3ae95fe53785ee35793b228095fa53c818624a85e680f89ca27989ea23688d23768a5629da2f957fc3724ec95fe17a94e157fd5020dc93b20a5831a1668d8a57f94e616a94f2061a03d57fc31a6639e5a53681861b2a21e53c55fb0c6a1d241d95fa5389f3253694e637aa2e157ec31a36294da53fc70e88745ab1429f5a4479086445964e1bf8d8a87489a216a54174469036840540f7dc93152c1ceb62c1426b09a89914c5d4fe0da97068e293160d894fd502d0fe04e530b40093094f9c2961cb83294c2d4ea0d8a38a4c253130d6a4dd4c1cde2362870e82752c31c9a2253c6c9e2363a0c53b3cece3c651eb25aa185457cac679c51031648d6d3a1c28a42e4b033ec9e55232c04e78c46b7296a3850c6d6ca23285ee0c6a4da505431b23285ee1ad831a5b291023a48e861a491ea0d6915e2c051eb364a0de1af81062bb93061388a1e16ba3b272183aa0d6940d3a1c1062bb93061388a1e16b8d92538918e0ea8b0283786be53986668ec9c852c0ca1e3648b02296a0f68cd8ca23269fae3768bf23a148cb3a491020c6984e2878d92296a0f623290173308b093cddc866fe84a673848cb35b8dd91adc31a4408e9217a86b6348a4d24f946b73a491021c796ca17986b60c68aee4c18a1e3648ae693696ba23286ca1ba86d291a8e8257e8a5a29b8a7e0aba2d627b809a0cd48cb0418aee4c184e2364a48e2b98d223cd85c6170a3b22bb93062879c86738994a12984aa27b9bfa758809a85e88c93cdcd9291a8e827538a5a3348ebd348c7266c2431b5b2831a17a8d210c6d6ca0c68a2e348cd225058ea25044d235b2970a3a8a4cd290c77e405431b5b291023a485ae0c693063a896b516bcae61d1a24e162ca6e83d431b5b2910236481063a48d221b2858a8ea872232084e232a831a3a88356580431b5b395fe5bc83aa0a393121348f763db8f363ba964e0c685ae29092c1479c50a19b9e96728458b5b291023648ae60418e92138858a3a896d25b683aa4798caa32891ea17c86b674896fa5b151eb32a96f63288c9a47a8d927eb940a3768bfa33196e223c9c91479d6ca3a891029198dfe47985ee0dc9415479d6da5b486b674896fe5b1458b04184e247996ce5c196d60ea86665c0a0f69288dfe16286b65b096ff14ba069162c5ee35a857e16294125bf9c2e08e94f95c0d7065b586664798d923268caa32897027eb8fba376855a3319c855c0d7065b586665b38ae617c86b65b096fb63a9c8614285027289cce0874d235b291020418e928358d223a896fa5b54d233648e8237fa0d691a91ea42c9f963768d6634886b693896c55bec6d23648e8237fa0d691a91e65b3970642c9f960ea86663768d661ad9ca95bbc3aa93a56e771b9c861809c815b2d1023a496ca3dc8a2e17aa0fa35d8106506918e2be8d927bea0fa46394fa53894da5f69f9a0ea84e253b8dda81d9f9e3308cc672456cb7dc8f7253e961b) (ReplayFast.packedGroup 6 0x29a9ef6227866254e467714f85426299e46650467343299422cc8a7229b895e6299eae64c897219c99362de9666915983a1579926648864e0c290e255f867653d46736299eae64c897209f89d626e82ce27389ba09f8bce20a97f664c87e225782ba514427f0188a7229b895e294a3ce650827e629920a58399c67ab8b8615d855e64c993a3929926648864e25c8e22438979619c9315482c27e62980628f3994229b8a6a2578a5211a846e60e992664e8e4a388830a573897264ca0ee7b28806226427f018895e25a85820b1827d481cb9e8f251ff02180f92e0c0662e040d30dc80d11cdc4921cd51fb25c886e5ba51f7257896a15e935d242c57e2424e3717d86bd2dfc07a06f80c9242ce362df46431e0864224251ef2af8899474c42a6ea51cb47291d26d7843a6de51d3113843e73851cb6e19cea10d9d5d46cdece79193fd468c86e67a4b7f2dfa3b9467c86a67c513727d9fd90fecc0a12a83f918ee24218dc63a18d4ee301181d20324da33689ee51e8d9d63b893d60dd92710d9c7a2847a2610d1c03a466834647f892a0d9434744d919a47f803a1dd877223481860d1519b00e919324990e544dd1360d891913adc7e26c143474748346464436744d83664644afb3ad8af905dc4b605d5197014a3e1461c04e88a441f118841d460ceba5b150e32da90e145ed9065f651732d9a46145bceb28ec514f2a3914d417c43e417516b36496f9459c5465c7514b16ca4c9211c84686951432da9ea12d0c0628f1456b15a8b4144fc0628f34127049a2f130bc12630b50ef2af90ed44ed8ee00e51336448039449da622cd9f05436c03a809505f30190d93b6ce967ce473f2a79fed027c73e0274ed70a5a206819467b30181163fe900a4039eb24318f121008c4a19e814930fc08e8a04b3301a85820e54adf00d8aca8bc88311e7cabe1e7441f15d841d20ccaea2a089d60ca403700680360478831107c39a0e58b2a006841d2b6e40210482e60cb478b2d98c3e1e24ad32758a812aac9922b24a9728a80ee0b34a874c092fa3a592fd28fc2fe3b54a3b52c83aa54b49bf1f587d1269e30e26f93aa0dc949d262ca2282248bb2ae8dfa1aaa17d165d3fe165898921dcac248242fb32486ee3984287840902e4088aaa20d8ad21dfa4963b682fa21d403b0a188ba2b6803916aca9e16a48bb00e83428e289a516ac686450428716a88ba0a18a3a0d8919d28ec8ba466836245e48bb0a1913e46691260d6912d16ae38a00ec03a035c0222cc91c20d6917e17b83a100ec5aa00e80d64889d21035c28648b9e560dc916d00ec286035803a2a585aa22e8ade3a7913a362913228f88ea2a38ad24528a020a28ace68c907628e905e1ee8a85452ca3e45289fe23a8a8e2b3907640a9976054939a459514b459924247d513b28f9f3247b51331b28a3e23a8a8e1f3a00e45981522808ace41d902a65d8a8749491f528fc8ea2a38c922d28de228da21e28f86ca1c387ce054a3b691e907644ea1d22898a02720a00e45a4a3723a8a8e26789aa2b390826a748bb0a18ade4898a867cc921248891fa4938c921c38d8a3a78a36398911a44790364218ace2668a0222e917205493992a1d25248c4a372bb8a8628d8a924829185395cd923aba3a92d2ca8e20da20a4e58e5641d899e2b34a970dd8a952cfca2620a4a970da912d00ec37600e8a9648d91312a5ca9600e803600b91962ab4a9700e8286467836644f403b00e8286035c36a467403b16a8ade1dd8962665922248e9f322bb8a961dd8962665802200e803600b8b3e0da914a47380d646486e63628de228fa3c24688a0265391592cfcaee2a58b462d28b3e2cc91ca487920646c9182795994e49ba49e48f51b32bb91b148ece9e3a8926d488cd923aba0dd485c95291751b725c9c55466c03600b91970659399462d07a87444db0ea84da71b5187499924a4d5926d45ed25e4564a47250a2b91c5ca461c5995d45dc7267cb82ae90f514f27c9e7d452c8f249491a12abd1260d7912d2a5ca964708aae2a8922144ec76e48ea21a48f4a972a48a953f4ca7e38e49a70d4912d0a1c9a645e91760a1834245642870a189a645e83520d08ec6917895244b4a4b407904621c8e1625d42870a189a662d9179269c28645d8ade4619e5644e926a37a8aea62f921a2b491c20b5914a49188362aa85ee483a04a3f49ed62698a49452d1c245285ee483514b8628e9a6419265450cd367dd513b2ba98be7958296008803a00d802e7dc913a47391ca0359256496984e439860e46991a229788e244688361ee832640d9f1544ede567dc918a2ba98be2b482d6453836245088363b1a38a876913a45287b68a8860d450e38a450514f8e28362453518b37a8de649b518745fa38a4568362449517b0a191da2b6e38a44c836246242870a185ab0d5836a462428745d98e672491762b782866278de62ba8a2e0a5a08e16a90767e18ada7d69d2116aca9288485aa2bb98920da88e2468992a7df45ab2a4a212)))) (q (q (q (ReplayFast.packedGroup 6 0xf585fb87d91f5164c382164844215d98e9164c38229a895e29485fa164a0ee7b2916222698fe20183e25fc45930e085fa64098a2014864664298fa2d9886e17890be4319eb63c39a6e164830a075814d17ec3821918a3e08d89ce27484662e5831a2f28cd664545e3300886e31143831789f263e08a3e08d85e22e585860e09806608982a118844a7ab8bae60443833e0858628f82361788b9617e83e215d805266899ae667855e7c6916265c98766648382085810e01e876a25c8eca3fe8ff53e0ca3e08d85e217e86463e085860c286562e58a6e2948e4a8f58f9a609982260a8e22698952612797e93e6c96225a80628974f832e583e2161830a11080523e09a161579f1a458998662599fa0e08216043807a6c4876a43f4f832948a6e1958e4a073830a3e69f1a458830a257855e477998265e8e223e051df07380a60c28052135895e0e08216477897207f87b5477c44267c9886388810e01e9b1247190fd458ca6a2578a5283b9eca20088993e6c4d62579a0e1578e2265f90e24b299ee341894283b4b9725989623068b862d345e317e864628f82362578b962ec85e20f89a12157858615d997e685999e0e08d16110830a3e484667ab94f625c99ed3e4d99e6858a6e2948e4a6838c023888b6231091c639345e32ec85fa1918a3e08d8a6e29485e2609981a47d8656110830a1578586600982a0e08d161d084666088e4a38891c659547432579eae53d897260445e32ec8b2617e864628f8236135896225a8062023839e00f8462119811e102966a1d09a1a668988a127830a06c85e11d0ca3e08d8b26018839e258896a023803e102966a04784623e49876170874261f4f9328f82362c980620e7896225a808e00f840a59a84621198bb217e864613581b23e49a12667849e0c285e34a98d0625385e22d04f9328f82362c980620e7896225a808e00f840a59a846204284262e585fa1918b56166805214e855e16185e22d087d63e499aa65c99ae300849e0e0821634585123e68f9e3c3909e6c4835a4584f932d581b28f48f0a3cfd0aa2f445fb1918a3e08d8a6e258896a29498d217e8b262ec98ca0f8855e5fb858615d98ae018808e63598b20e08d160e7803e110846604798ce392986e388849e480965517eca3e08d86466348a6e25989622949f265fb83e215798ca161857662b9f1a2de98d662c986e2d384421278c1a6338e4a3889316103972e5ca85fa62e4ed30f6920519cc01a108464728f82363099212157858615d8646506875665c99ae62c999e63a838208580520f68b9e19c9876043848e020a3ca3cf91de3b446730148c26484999e258895e25a811e620a2420e185f600f916601d80863e691f64028efa07396fe032867266449df54984e2534464715d85861578a3e08d8c26484853a29c8a6e191a2424898f92277874263c49df110874261f99ce27783da8bd92053e4d97266b98b2667998a61d8f9263a522730989662588bbe2d3921f0e2a1f13e4c21616783da4818f92144521325989622e98b7a2d349df66298ba277987d482d8ce21b98c147ecb56311519f218919d28fc75628f855e15d9971461c5c25ff4a3f1d58a3d2c6c966258a13128fcb1a18185f615d98b21798576014842e045918628f8759461d98a259896266a91860e29f961cb518766a998a10b831a7a299b92c6cb1a15d98b12c6c42e04580524618216014842e045853a1458b1a1008a3f28f8f6147dc57660151873e68a3f3c38a3d164d8ea164990d2ebca521de8a6a227895e60891fa5fb490b7b481411d6c48689b423748282361d68576902475b08d8062482827e6468a6a259895e25a8a5264d875a64c983a44f994247d8576629a24a25c993a227886e5a397620f68546637992216d85311d6c95e7b28236201a0ee4828a6a294889a11c85767c04237482827e64697f615d82360ad875a64d890a0f8847260e993a0738bae7bd99312ebc86e461475b48285765fd827e6468a6a2578a522de8dc690199425999ef689c801660e847264c889e629993a21b89725a397620f58546637992216d875908dd20a15d97f609f991a29a895e2948bae2de8dc690199425999ef689c804260e842611c993222798a6073993a21b89725169a6e5d8900e08d8f120534baf48297f609f991a64d83e260e890a109847264e8b562eb99321f8a39e21b900a43190ae2c38bd92ebca6a2578a5283b9eca24c8899242d93648285765fd89ce26e9f0264c882a1f88bae242a25665092126294baf64c983a09f991a29a8a5264e889e1128bad484d7f648285767c099321f8827e64683e225789725a0520b09f991a1d5992519dc85283b46731f59ec909fc67211a8a7229b896625a827e157853614c864b16c864909fc67211b993a11a992660e827e5fd8a6e29a895e294992219d858216198a66508e4a0c28e22438993283b9eca072889a24d92c919dc67211a9926648867629b8a72193846e64e983a29a8a527bd9932227886e5d58a52) (ReplayFast.packedGroup 6 0x1ad95461d58b970d59481258c66a2968e9280c8ea23a48e060cb85a219a8dfe14b864637b86ba29b8ae6551920e5d48a2e89396723ee83aa1389c8639a8d3919ac32e1ad866a4ee836a50c466b0cb86b60dca4b1184c6d21b7974d168ca5a8e18a7e66c85ea269459f0208b9e12390a10cbc66a1a18dee38186ba37f8a5a8e1859e0cb85a2269861217a852e7e895660d59485184c9a638185ea1ca45a3381948a0d595810cbc59e296a38619a868637b8e061ae8a7e29b8ae666c832e55495823a883724f0a09228b8e6e52ea24e81b950d0cbce0637f8a7e66c852e167832e19a868637b86ba1688ea20dc83762f586127e8a0924ef461329f99b23808e0629b8ae639b9daa142950a4ef92ae28b82967e3a24e1089a59168ce0637f8a7e66c852e1678a5a8e1866a1a18dee1ae8e025599fa21428e7676995222589ca20f097fe17c829a0c9459f19a8dee38186ba184831216785a1184ce060da8a5a8e183421679631168c35a29f99b2296a3861a18e0629b8ae60da83625dd944648a93628248a2e0a58e6e39d832689396765c984e20ea9c8607d9b2a92984fe92d459f296a3860cb866a1a18dee38186ba37f8a7e16799b214b835a0da85a27e8a09250e45a3296a3860d683620da8e0637f8a7e66c852e1a18e0229b8ae639b8e762e586127699daa3f387625939d462f785a225894260d1932a9298e6b13f8d6d2f7d43a5c68a2e25895f92e5ce763818dfe29f99b214b8a5a8e1850a814943a4868a2e0a59f8e9299e4608987537fa82cd167ca5a8e1866a37b8e061ae89a60da85ea1a18dfe381852e58a872a7e8432f29f8a5a0cb859e66c8b951b5c2424f5459f17a832f1b2832e1b4859e37b8e061ae866a1a18dfe14b9fa2296a3861d4459f37b8e061ae866a1a18dfe14b86ca0cb9fa21b58a7e296a3861674753542941e0d79719167e092521836a58a432f296a38619a86862f78e6a3e08f923818dfe14b86ca37b86ba29f8a5a0ca832e86689ea0a5a1be36f8f9a16787523d44f9b1d49da93e4c6d63818f925224f831b58e063e0948a1ad8f930da96313e0cbde1b28a7e296832a0a5a3863818f8255f97920d794413e0c6de19a8e063778752475942139ac6ca29f89ca0ca8e693d4ce8a3b2e0fe7314e6b38196052f7c6d61b28e0655496261d5835a50d475729fa0911b5ce061b5466b1d5866a2f74e4f01aa4052f7cdee296a38628f4bd739d8e6a7714baf12984b672f4b978e189a528fc36a0d0964519ac7563818dee29f866a28f832a0a5835a5124a3f37b8e062968e6e0da835a5e6a032512466b1d5836a1d58e0637f8a7e66c852e37b86761ae8a5a19a850a5e18b9639b832a0a58a3d2e5e03228fc35a50f466b29f99b237b8a5a0d6866a5e1943e0a5a03239b832919ace0237b8e063778a5a1b3866a7668fce39b8e765939da616889625d0a03250a496313084aa6ffa41273c47573818dee19d86ba37f8a7e29695861d5852e55a86ce1429d9a39b9daa28f94a225887620dc8af20dd9d464f69d9e4b281f65824a3f37b8a5a0d589638e195d51d5ca5a4b7a38637ba31652847436a883de7564677196a309191c6921999531164c96a5ac45771b98383811a0f10c1d19e4689a05030c6460e080c215d8a3e08d830604184661d5895e66899aa6678c022e68b562f590a642485e23118676664430727389d210984420c19eae62c999e2e18b9666480520e78bca018912660198760738bdd0c1c44211299a1050d8ce687897267c40c315d8a521648a6a458889e0e080c266898b2664886e0bf94c1030c0c22948592458838229b8142482919e0c2896225794ca21b877e681881a52f4143294859229a916222783820c194c1030ca521648a6a458889e0e0864603081425fb9812608830a21b94c1050ca5216491620e08a6e0738142482919e0c28742258d9f267a8cee39199fe38794d11d0d162467895e21b9a06532929e1df894e52f41431108a521648a6a458889e0e08646530830a63498ce05098c22d985e1050c04607390b64319eda3c3873605098a20438bb2698986d030d9a260198b266a999211281ce0118b6621b85e242f90c67ad8ef63c38ff6050814e002823a03045932de838228f823629a89662588a5230684669118bf633681067ab839e11088920068c7e7af86a6601999266687de21896790e0c64628f823627389d20e085920f58bae3938b961198bca0c6961617e982e5fb830a36f874260a4e4f3b286562eb85920f6837a191855e1618e4e6329a1265f9a160c28ba23458f91393ca5229a91622278a6e1958e4a39398ce6609a1e67c830a4388e1a3739a25393c37a3d498d263098ae6358ba2300876a2d985e23458e4d3d4c30a3d49a2e67e849221b95153d4c37a3888b6247195b221b99f665e8ba23008d163d44ecb16483da0de864615d98b266899aa667855e1618c022e8916265c99ae6648d162d889721da906a4028ff52ebc4421128bae15d99a12ebc4421098592)) (q (ReplayFast.packedGroup 6 0x72184fe105981d380c35a0da9402509943a51182d651b8de61d5850613883aa1e88eae3648fba7ef89c22728dd67e396e66268a7e380832610897fe2f2981e13f8c56340581f0d6836a511a0361af83f271c56e77ef8ca21d19e6e60996e63859c9a6079cc15b9d6e613f8cba1af9cb95b9d6e67258c561af58277319c9e607c4fe1af4aaf44c8aae451581b0d6946d605ceae364a0de2695813091a495246ceb228b8d922b98296679a45e80ca17a2468a5229789ee0c987fa17b92274899209600dfc283d57f719886925e64b031a08645267ca720c945531429e521548fa2268899e2c057f329783255fbc5ea58a57eb07e889549dc36249d542f198868250b4d233ac8d2149dc34249d57db0fc9c395eec77e6e74c7b31ea0215eac7e6579544b1988692512418f1a086925db418b062818e00f48bb38488ba5035797058a4a95dddf7257357631f08cad53fd35e32b515f36294fd367ca5629d8e41318c9164578b8a3184bd72f58d9d5d7c41683d57572968a76224574f3aea10d5cbdf8a7e0572b2508a4613fa10e88582115c7c32e62656ff1a9a005492c94249256fb7bd8a455bac8de00e524b31a8eba7f28d1280b883e49255ab3ab85e648d492303c892146cd1b256aa38a5ee55ab0da95a946cc7b60d895a9165c59646c56d70498635176c5d61768ecd165dece16551b387191b2859a351482ca2248246771a18675191c64655286625d756c76d09c5610f9c395acdbb277f843e745565f061892a08284fe597568f5768e9a57556777d28e3d597d9c6080565732a8a7b061892a23588da29ea3ad589ca5e19342cb0b29ccd57ecc5e31aa21a578806e81da1292b8d7fe8ad81fd0bdc03a49b8ae206182f51c4c7e257943a70e9871238f433b0ce94cd579c07e2e7a191516dd6a0c09c4d514dd121279bf5513cdfa193526f1dd926d510dce66e08436756543f10b8442742543750d9d161109b7550dc42e10a9bb1233c7721dd88ce00e542b1489ac54ffc7721dd803a24a93fe2335423270a4bd4ffd88230b88d1352cd4a2d3435f161a4e50d3c35e0d394754fed87207f53972a691354d7cd0a2e98d11352cac237c8d4a390526f1dc926e00e53574d583da0f59a554d5da3e0f89b59474da426d383de6e04c6329d8c627e251cb47293564d7842e474535f4d59d0e1109b714d5c44611284326d852f71239c71497d25e09e52e387996660e68d028728b262ca8cad49bc92a234525f7e29ff10a0c02a0058281496c41290092530488325265cac2265524f006a1ed492cbe67d24a4f2938a6238e52476c39f25490c06a7a98b2e0e8433f4bd94b20cf95e53a0cd923a0523f8248a5e80c5237364832e3a0523329d8e7623745271498d2548bc162825522b8a5a29d47bc7aa264492328a8921158cc72291894211d9eca15891ed489e41e5b5521b378860e7d79fa5484df9a480520f1b9a3c1482c2960b34e272d991623898c49471d3fa0db91c5481c36a0dd92a1480ca263648eae81c51f71388765477d95e443965d471d3fa0dc834a4b851a302188c607c9125467c57285951632d980561e05127047819543fca2617c857e3764e8f3a38cce3a050e356b90a30dc93c92bfc2ba0314adf30284aa0ff427f27b8a5207d8afe07b8a6a6c290922088892428827e61597e26189852217912509fdb0a27b909207b81f620890a229a8a5222484fe2bfa08e4388e920c68ade2bc83065e8827e67c87de608427f0c68e922598a5210f827e6208cfe39f97c23a697be4378d5e68e4adf29481f62bf81ee29c8a6a2579a06113843e666827e1639102620811e0b38e3a233a3a22b789a5438c3062948afe06990e233c916267a981668087e243f5163458981267b87e643f5163449981a1f690fd449c7de43fd7a20da958d438c30667f982e6829a2601591721f7900e5e88f123bf83720da80c6002813d428c1f629a8a5222484fe2bf81ee3398cba3378e7e2e1839e01a82ce43890fe42899fe60b98da21887de0ae944d43fd9ea0e498c668082ba0bf87e24f150a343f981267b98c22bc87e642850ff21890fe1f787da60650ff5e88e9e5ea50e361597e2614986a60c87de2bc90a30ae9455424c4fe7ab506b34f8d253fdc0468b44f9b8e5981d3e4ca1227b4f832afa0793d4c5ea8c34e6f86f827939ac7565004bdf6b79ae23859ad5181ddc61819da92f5cdfe3809f9686a4b731428755258c01683646071819d151d5c6f60ea9fe51adcc72226451f006851d168ca121688d62376466b558850a55f45a32dd8b724ff432f37b832e168954a1ad836a5db45a329f866a1d585a239ba091168c32e1688a5a19aa0325c4836a54147571ad832e2f586132e59545168c66a1688e060cb864637b86ba25886b61d586122f5c36a0d09621184ca7e824829638186122f58e0229f8e6e0c98d3a904a42e0f09a591d5c6b637b8e061ae832e19185a218489622f5866a3808a7e5518b960a5875639b832690497fe696475719a832e) (ReplayFast.packedGroup 6 0x6392568e28ec6917a03285c88e224985ea297a0920c986ca05485ee0d885524e0934e4dc938e091a435154caa2154869a4cf93424ce93361ee88361839fce22c45534d493864dd939234d91361ee88368b0418f0a1833e154885a0da8b0206397de5e6976e0b58dea17a96965e1850a1d59741063cfca5c485ea0634fcb5879745216c5ee0a145537cc82860cf855257b468b36282f9198c4f613a966d154c2ea0a1833e803965a90b83c21b285521a2836a17b8662063976e5f397420918c9292597ae0e0c0f27ca418f063869a50796721388381198d69a5dc97de5e297460ea824634d84e219884fe7269e4670a466306386c6198468b0da97c217b97be1a69765154c28680386ca0baa42e0f0833e0da85ee5be818e1b1a2ce1988382091869a5a597865d083aa15443835db97523a68381198d69a5dc978a5d183aa09185532cc9c2d0c3d78a5a683aa5d142870c38a1e7d1830e0cf835a15490028e292560d890e646492924a0927e4a188e237882863249279154e38a57c430f0cf8fca1a2836a5bb8ad60d68eba511866237a8552504830e357943209187a22168bfa5198c6e13fa305216c7a225b827a5179456847877e7149c661ac876213f9c450c3cd9a517944619882d63ae8aa225b895a81d940251587a250984e2179827a50c824651999da31b84fe411905a71290623cc885a0c3541317c835a5bb94461b69346500941250e9446509872e0fc83aa93b8ada71d56e727289ea37645530d694461988eba25b85520ab85e609e943209187a27e3972a50984121ac97da50445531988aa250e96e634a8d5e15494315b9ceba80b8a767f287a1519c6b2939545b2fe8a2643c468b3f2835a0da9f3217c917e3ae896e35793465bf86a6504945e8568e3e1a2813631395e281d945689e97b93f2c33e5b98fca5bb835a0da946e50c94461b686993f2d6e60cf8fca0d6836a5164e5f397a2223208a7a51957131bb86da5c956ef0d696ed3f2c59a0d687a20da981a511947245f8e9a0b58d8a509872e3f2a0660e1a0355b9d6e60d6836a7cc94395bbc36a51c56e75b9833e0d6836a51c946e16a94315b9c33e179835a0da942651c943a51b86ee1a48e9a18391223fc87660da835a1389401596c1864e6565359482f9587c5ea5e797722ba8a2e1cb978a142a0928668a7214aa24e5bb96994b7c5ea4d652db19886825d6489b4b78793225889a1e4a0c94b5d2da16a92d557cc3624a555ef57b93a30d8836a4e855ef0d8836a4e985ee4d285aa4d652eb0d092e957ac93e225545b17994391a6ce9a1a48aa234d9f621a6541f5c685aa17b9711442d10a18353f71bb86e650753f37d4897d4fbc6aa85d531f1ee88e640a9f414b7cc7689452d379a9cc5412c7ba23990493a3cdaa1c992de3a35253106801a0e74d3b02191252abd43675a491b6fe9fba73847d31c89e75188ca5630c433f2ab862217b832e364833e8a990e50cfc62245b896e2ab862224685ee0cb8d923ab8d3a17aa33617d916a62687462c18c8248d92562628a2e34489460d987d2187833e2e3a27244f9252091834268892d270d9c4a4179c45494c3620d092d50cfc33e091834257c95ee92595e91f4c6222ab8d3a3ab896e24685ee0cb989a17a874645a898a2e3a27244f87d20918682717876271047d30cf87d2474945a1d782fe7104d3b2c1803a67890e51f4c4e213d931d188caae17b832e6268eae48d85ea32a803a3288a2e36486224fa8dda34a9f9a2c087d235b84fe2a883620da8d3a4d885524d64b1b79ba24249447d31ae965a32a8ca20cb8ae64fb8b1a8a989ee8599ef644f801620987d14fbcd6e11d9e6e006a1654fac5ea00e8a2e3ab8d922b98bfa37190b23ee8966348c84e14a46232ab85ee3ab8a2e3648d22376a0de1888d6e13f9e1d188caae17b8eae364a0de0cb989a32a8a2e3488dda859913e61c86228a9820678746233ab8d922ab85ee0cb989a32a803a28b8d223769f9a48d8ca2326896e1888d6d4b4c4e213d92d1188e0de2b98b8e8ee8621348c32e6268eae48d8caa00e8bf23718cb23318fba186863211d8399188c622787484f00a8292849462300e96fa2b296d611d86227d5884e00683a12abcaae0d0942e0d6832e6268c824958b064fb8d224fa53ef50b85f14fad0024fa93ee4fd98124fc542f50b8d663518d922c1803a8b78a5a613542f2878eae2c1803a1578fb92abc3623ab8aae48d942e1c989a5512c6621a0961d50bcaae605835a50b832e6268caa00e944a7e6832e6268caa32092028cf836a50c94665159812517544b2a8944a34a836a50c943a1549445512c6ba25b827a0da94327169819154c2461544aaf269981656a8aae1a2944a4d18f71512c35a51255ab1c995a92abd8162ab8d768f6a0fa357a1de4d1920287c941a3dc835a0da942650e94465009466517a2ce51583f20ea88e671b8e033349c792abd8163ab8aae0d687a20da942650e94020ea84e23808d66351857e3729f9616b989a))) (q (q (ReplayFast.packedGroup 6 0xdb93a93f2c3520d292713eec1d66ec4faf7b487593eac2ae4964fa71ed8fa337885791a5df3226943431a583413ddcc3a6f94f7313fa3253dbd11659390b93dadd168909e013cee0ce05f80fd3cccc9223b81626774f1b1f99d55307cc1e53f4eeb7c982053b2de023b29c1939adaa275587de7544e5f00e818649b424f6a881aa6fe405b016824d382e2067ff4663198932a13a84e24be4d8f13fa32d358c22a4824d2382a931a4824c975fca0312d2c8ea2d246ff3ab86fd19dcba2325465337a8651191c6761914c572d5991d2dcc3de8fb456f15b924128dc86e45845273828525268cd8e41a488f11ba4b5216c04e45c46972858695211c91e21148433288c9a32a803a2d3479f83e8c9a328a3da00e9f491bec5f647942db1be82d91bdc6f64a247533658f191bfc8ce6ca46833ab8fb9194c6fe4e2457b27e904d148cc9250582f90dac5227cf436332497950d0c9320d0888d0d6df3e0b543432108f3a1e389320979ee10c3c8361e742d70a59f8e1d4421f1dc87765ba418f06383620878ec68e2827f87687b5087c3420da818e15e821e59097ee0da834258485ee588868209f964a0c3963237a82d62dc95f50c3c36a0d085ee588868209f964a47682f659196125fb86821a495f50bdcd5a5988ac23ae9f0e37e95fa38e427f4768a2e3648eae304885a48d8dda57d961217a872a5c8a486138962a186a059087c36a0d8835a09f821e0bd932a0c393624b78dea0b583620da85ee4d286822dc92f90c3c36a0d882f64ca9146087830e4e88eba1a6430f7cc935a17b934a1a086924be42f70878e520a59f8e88185ea0c3872e824a19a0cc8a5e29f817e0bd803d0c3c2967e3a20617b82ea596a42e00e803e4e6a00e0a5a2060979e9a7cf81ee18c861a903421f17b895e2ba8a2e0da836208793a64518d9248895aa5c789a22168caa3288d21087c5ee25782962ba8a2e0daa20617aa24e0c3821e1949e56216ceae3048fb9194c72e49a8ed50c3c2968819f8e0da82ea806a00e4e6a42e5d1926a5dc969a0c3803e13886820979e9a7cf81ee28d427f1ed885a17b97825da96921a0973e1b784e20ea86525f586925f4827e5e4872e142a4ee82d427f5f596925cf83aa0a58a2e596939a5f28152324827e13491b23dd8f6e20d8eea59388be26b90b91a4c6de3a69109194d7825a4973e0ea976a1a0926228b92223ab971e5e485ae32a8c9a32886521429f4a8fe86ba728457b0da835a06389a61e8946a45f8a125098c561a4946e356966288691822b08eba01b857a1a69f0e80aa06657e925e1cb8d9a23946930da835a269942631594721a48e9a37886ee1e88e5e4488ff247d9401315ca1245f922256a8eae067944650e946e5fd82d63798c123ee850639a4c133ab8d922398d6a3509f965c74b031b687f12a8c72e819421f17b8a2e14ba3fa08792ee2cb80f28da91ed067e01e0674a3f3b1a1d928dc61a72149e33568a12364a0fa3a9a3be32c8dd9268cd923ab971e48088e6935498300e892a23348e72848d622fc8dd91adc9421ad479f239a0ad1a5c2661e7454f1a597b63a697d1067c54e067497f32a9899234cd965788e0e82948b32ee89ed216c5ea51a47f3324941688847573248a368e6469b5988d5a2b0895e2ba82ea37e8e3a30495f91a5d7b65f5465328b8ca236493ea376419f3a98dee3648aea2578a122b08d5a598a21a0678e42376910e15e87f20a58551155c8d200e45530cb9f2e17c454f5988d5a2b18ea637b8c7a8158e41114c9368df433f27d88e640442872b19fc5063c18e154885a22c82860d08a2e7d185ea8e283624b592e50a1c8b22168552063833e0d085ea0a1a29a0da944a588963258a82d637a850a1d5a2c90a1c5ea8a682862a88a3e0da9e1e588962a09186821148d2a1558fa23ea8fb2415897e26890ba8b244531a08dfa3ae93ee80b8f7258f84ee114963a2fea0762788699114c1360918dfa67690524168f6a3eb8f32114854e1a583ee14182d21ce86511a6c0f22538d790a1c5ea0da96220a1869922cc5ee154485b0cf818e22c83420cf818e21648b38e283624ba485b0da96491e4cd963638c55154c18e0d689a68e292750a1c6e61bc9629063c33e0a1818e0d88eba80285ee22c879215485ea0daa0524d6934a4b69362091a04a3f38fa615345531e485ee3ae829628b8aea17a872e82483322978a7229f94663ae85511e4c5ee3aea00a0a58a2e1e485ea0da8eba2ba932a4d6934a4be885a09186820ea8c6e8f7a49a1aa93ee294937e8939c2e72e89826d4886e72b485b14092e2663479317b8eba0a58a2e2ba939a21692e207b8b320b3427f00e8dfa3ae8aea2b18c6a250a02e34f8db6371974e33f827e0268bba1e448b317b8eba802829628b8aea0da93a63f297465dc9f324e68dfa091969a5e297fe0ea885a3dc88b25f081362cc9b3922ccac668e455331b84fe1548e39216ceba31ba3de4fb84fe294855336d8dc68c189ee0268d01063c2860a5833e) (ReplayFast.packedGroup 6 0x6ec9dfe2e08fa9348dd6a6ec9dfe3489de645c886a4ae4d2336b9ae275a9bb277fa22e77590623484daf6ec9dfe75a844a01181ce3f292ba4a89de621b8dae11d9dd61f5880277c8b560f895e63bc9cc62479c1a02591252dfc04e2d78b7e863a269173c5ce27b527f120847a3eecfba7064ef301190563bc8b7d451ccea7794f3f0458c067178c460149ec52c4dd160458cb67808b9a1d68f3e3d6486775a9bb277981de2c484262ab961677c8d0e21998820439c192c4c862077805649b814e2c48b5e3c09df27aca4460ff9d15418c7d649f8b6628d844a451900a49b91e206c90c67798116706906274552d72e1846e583528b28d900a4318c563349e0147fc10e47f528728d900a4318b66478991e045810e7809d16706845a620526f01581de218a12e05351ff06d8865478c0565ab8781418c81a4689df23159e012faccb67804b6b1f59ae2073914677f8b86015877a7798826218814e3c28f027ad9eb21e08b122da9e060ff9d16306846631f8bea4788d4e6c043ff04599d20ff9cc61209061451c056112886e28d9eba05350f71de8cde209509b074886288d50637c69c19413c1f203e4ecb01592823b28f0a3c09eb67ac904e77c8b5e1f68781413ccb29119e023dadd1604587593b7c75a7804ecb07792820534d2377f8b6675a844a015809e2bb89563489c1a06c9b123c48ee61789e023308ca677c9f2649b4d2301891fd2e0dde601181ce1128b6621b814e3c28f127ad8ee623285e277c8cc2780490f0f881ce3b79d1630687e22d7a26a42b8efa8fc9c1a1199f05219c7da2188b5e88d48572d5886e5aa445f074886a117936613f96de59e973210f9d162289cc60f783aa77c977e1799665117c7de3ea4113045810e3489d15027cb8256b845e0279bb24518112037927e5339dfe4a19d6a2539de62189dd68809df234383da7319eae7bd9f3650684667ea41134519bb22e095ae11781a60279286253820604494fa3da8aad044dde621a9dfe75a9ae201199b666f842631b952257581121199d161218eca11e9e021c79e8e7314113219885621a87d647088a6426890e5769042378904e3c190f604e81124185287451845e2539bb22e095ae1179de6218909277551476ec91461178b8256b928277981f270681fa75a8dae5488cb61279e014a0c86a2189dfe9309dd5451cb825489ae256699ba67094ce02f93d617a8a2e4de95653dac11e86c4b8311789522c247d30ae9c5d175cc1a50d445f6ec845e75a85d607592c5175c7d23da92ba1759fd22518ab27799bb249f886277f8b8277545d76ec85d63dadbb211781d675a47d31f49bb13d4d2b61df87b51f4dae21179d6a07392ba1759fd22518ab2779886283b9dd5175d2ba0278dae3d4892632d914678087d21754daf77f886e3ea4d3b06b9c19117c45e14045db07692b9175d2a64af8c924b3445f34e95ae4b195221768f6a6ec99ba670927e77f8cea32e845e7799e027459a5a21884b28ad9f267759dc6175880e36b527f21a886e779925f2019dd53dacd3a56b92c602785f656688fe6ec9de633a927d176c5da6ec4d3b85c8f6a02785f66ec8d3a4978cea4a04d3b3da81020279282249914634e93994a0e45e0404f6b85c9ae2479928233a90ea3da52836ec809e17d927f116925f7459dfe10981169139ece3d89dd63c3886e5bc51e74ae94c202e958d3d4d0ea3d49de53f2c86a3f2505704381aa04e4fcb07492b93eed93e7314fab7b39dd53dadde66ec8f5321a88624154d2388c9c19176c1ca6b8409f3d4809e8e285d92c6d3b60fc93b1176e1728768b1a3ee85da75a4b1b4ae92b61ed877e7758d2282a931a5ad9271176cb1a4c9920a771a1728768f6a14085da0409ae23ea92724ad80be4a74fab0db93c602e93ad176e17266e99c2288a45e2498cd2176845a6964f6b3f296da3489dd52c6d0ba771916e1cb409f3d4927e027952206195be05f95823ea9d6a1b49dc62c6872617095da7318c923da4b1b3b29d16904a242497409f49f8f527068faa75a99ba5488496120849e1239dc67459e027318b1a2ef89ca27a82ae0274fab56084fe53e95220fc9d163ea91e549fd1e649ec5ea1e852777b69edd49bcf7e73151db02c91d93dac47a3da526332a923239f525f2cd9e020f48492731524355b958a1b9955142ed0ba54386ce542520b48286d21bb9589482d50e1b6952947be42677c50bb1b486de5544fcf0db92b93f2d3b60db92a5325c2963254f533f38f5242ea38a3f250bb17a90b93d4cfce3d490b93f3d49e42ea38a17a8fcd45cc1de6ec514745c9145479d56654894ce0ea9cc61d197fe59a9e0270684b674551db02d968545fd28e02e945545cc19a706816f05692be05b92a5056c15a0579519451d47e525929a0669145458d492523877e52651470589c1944dc77e55c510f56d877e5684ecb11e84821218ec9442df2210850bb581872a771506b17a9559416c3524ae505777fa2fe775504f2a9a375404cfca3f3d29a)) (q (ReplayFast.packedGroup 6 0xffc3b603483fe117c42687d43ff18e9e02343863a77983b60349d6a02788529119d163029bb20ff81de045845e3d8463b03483b62e180622e083b618e8be919dcb86018867518ec3b62e180d2018809e6ec8886775805675a885218e9d1619dc4660e7463b0458fae05243b718e83b6344445f3c381450edddfe18e9df22d59d6a034809e2149bb211287520ed9e022d09cc60f68b9e1179d164689c1a06c8f7d0edddfe02780d218e9bb21d49d6a1129df22148c022e68c5642d90c63b99eda7ac906e3c38f8a1d69cc60f684923b49d2a19d84fa0ed9c1a74588a60698076449475b018809e214808e17880fa70681a604381451d4c0d275a9062497463b034809e2dea40a18e8cc22258496885463b7808d0a77f9d6a6ec80d25858426018809e214881a1789c1a04381b20518f123b9913e6478b6278145e3021904d117cc0611ea1563d142531f580f9034dd6a03482521099436108cc1a2e19251094c0d26b89d6a02788520949de607a9bb2011814e3c28f023bd9eb2108845e77c83e21f98ee23bc807e3ee445f034809e75a9ae20949bb2011885277981ea0538f027ac8cb2108dbb275a9e023da9e0275a9ae277981ea119970e70682068d688aa4c3425302788522219dd66ec804e073814e3c29eb62328cda77c40d36b89d6a027885277f9bb2011844a073814e3c28f023c48f0e42a8f427ad9eb23b98f860949d160349de622580722c3845e1089df22d583e289d44236ec844a011809e21481ce0538f123b98f023c28ef67ac825274580722e499ba6708422731807e0f580ca1f59eca901849789ca441108cb921db8c262e98b4e01c97228f59ef60ac8da21089f0a3708525117ddfe780991e2d8a3ce78142531128c060ff91fa77c40d3214844a0349e0207399ba6708cc277c83e22328b0e13e9dd621e88820949cc68f2848a706863a77142530949c1a125941a77142532ef8c26231a24283f871e32b40d36478c562d98b6277c9dd67818072200a16635aa105031e426232a2ea89a409f03180d24b580d20318b86018839e02780d2031845e1f58866775a0ee25b9bb275a9de645c80622e184668de853a89c855e7179daa01482161d48f56094445f6ec809e779845e77c80d27b3928277587da563409f03480620318b860e7809e1f580d288b9dd60319bb21179df22d79d6a10984662c4409f03180d20188b860e780c60349bb21199d16045842688b9dd6015845e77c9d6a0278aee32d9e02121875a3d88f663c38fde1d49e6206988a6255445f75a80d2031961688084267759bb21179de621987d63b245d70dc93cd034c0c66b880d211b9bb21759de621f90f624345db179a1e5175c0d233a80c5034dae2031809e75a9bb21f49de621f880a77c88260f8876e83b8a0e7db882e1f080d217885d617640d321f87d60738046031809e1d48f0a3bd80d1202dae26ec87d20319d6a202820623a8b6a5c394352dac7d27799d6a23a9ae26ec887e2da890f7ab9dd523adae26ec9d6a0738046031842611987527458f020459eb21d68cb2780480b779887e75a81ce031809e4ae912e21888ea77592be83b8072202884632c8bf6892a11a3548a561609f6521fdece77588621f7958d1f4c7d22539ae275a9bb207387d21179df20318b862f492a232d94367808c1a2438c7e775a0ee7c0858221f4bd30738046031842611987527458f020459eb232d8edd1f4dae275a9bb20319ece775845e77c8cb62439e011d4c426119813a0459d15178cb863528c7d176d4ee23a94f1123cefa034445f33680c70278aee77f9bb21789de621a80c6117848e03c90e1123c45e0319dfe6ec85e2779886a1239ece5639dd61f69df213f9615117ddfe6ec85e2779886a17640c777f9bb21789de61239ae23f2845e031909220940c76b8845e1f585e27799bb277f886a123809e0319dd67bd85ee42840c72de81d2011886a2d99286426885a109800a403839e3bf806a1f480c5117ddfe6ec85e2779845e12345e31239bb277f85e207e8cf677c8b56018a22e775886e4ae87521f58a364a2900a10f90ae74588a27318b9e2f4475303e808634e45e31239bb277f9ae2011875206981f6706810e1789df22159dd62e4a0ee7ab9ef689c896e109853a71790560ae8f0a3c78255348c8027b347536ec9ae2011848e77f875270681aa44a92ba21b9dd67ab9ef6109845a160855e4159d167179daa3c082168d047536b8848e3349e021789df21d483de731918622880960f09dc674585b612c860618f950d2e0c4260e7475302783764a745e333d848f6ec9dfe0279d6a11285e2779886a46994ee3428d124d784763098b7a2d38b82880a40a7758b6649b88f2569875235185265459f268909cc61239c192e0dbb277f9d6a1789de621a8d0a3489ae2081993e73183d653045e33489bb277f9d6a1128b826b881f2706a22e77580562d990626c48f0a3c48f423b985e27808cc277c8ed27318b432d085ea1d14b832388d2275a894e) (ReplayFast.packedGroup 4 0x58388a27ab9df22d48b8e7319dd62e69e060de876a2cc855e0ff9c5d031c26e1099e0277f80c60eddd1610f9bb1031dae277f80d202788522289cc60ed9df22d583de7ab80c50edc0d20279eae33d8895031dae20319dd509bde0277f80d2027885209b9df231590b642f9eb27ad83b66b884fa73185a67458ade0459bb1169d6f61168b8e2e49e067759a6e2cc9c5d13ec06266e99c2228808e7459f1e70681ee698a23e03ea2b60a78a2a6c343b7780809e2148c564318f0e42f9eb642a90b67b680d266e99c22329dd60ed9cc60f78b72396a2667799a5a12f9c1a21e88821169dc618da4010edc0d202788522289d166ec8116011814909bddfe78080d202788522de9bb20ed9ae290296f674581168a29cc62b78f623c3814a051805201581a67179dd6791a2162048abe09b81010edc0d26ec9e02027885201183b62de8c02228845a731839e5999eae0de8ba201a9dd6717876a2d985861579e060ffddaa69b8d162c843b774581160528f027ac9f1e1699c1a7c69a59034c0d20ed80622e18b8275a863a779875277c83fe0ed80d202788526ec81de19d9d1649f81160518f023c39eb23e18c1613e83da731808e7cd941a16d86051d4c3fe32c83b5))))) (q (ReplayFast.packedGroup 3 0x21480460f79cc664f88a25069c1a7459dc610f81127b4a27d0dec09e03480c677f826e77c8b56214837a6b88c3e0189cc62e78cd22258b927ab96f61099d163019aba3119c1a42f81ee02190aa03e87d62f6437b77f826e77c9bb22d580460de9cc60ed9de607497a90edc0d233480c50dec0d20319dfe09b9df26ec993e1d188a27069d1604681aa2159dd61799ef509bc0c633180d1052c45a3099251044c11610f8149031c26e77c80d203192d66b8846e7ab9bb2775a4260448b5e426914509bc0c633780d1031de02034809e77f826e03183b61099dfe300885258599c6) (ReplayFast.packedGroup 2 0xffd4023a594050edd9ae664897262c437b51484861209c1509bdd0a1219ded044c7d61ea40d31f88b7d031c762027c0d20318cba034809e2149dfe09b9df22d59bb20449ae20ed88962e49eae5bda2721098f3e74541130de809e03480c677f826e77c9bb2)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(4,7154040715702963204),(13,25546276491),(14,105667),(22,1081100529051486138389),(36,4439367835568378503),(38,32130567823),(39,17617452562460),(48,14524141822477),(49,17617434731036),(51,5857215542374697988),(52,2003297341852884489),(53,58820192),(64,26883465353),(65,45111336),(68,15695472822345),(73,27702433451),(80,4403831274281687125),(82,32137896619),(86,14160380305935),(91,14175547701263),(93,2002345645007969798),(96,532935165353707979378860676),(98,3735817206215810692),(99,29),(100,11497396838026),(102,27690344591),(103,34291952287),(110,12112894108175),(134,32528492181),(135,62490254),(137,12252776573075),(141,55399466),(146,203411527983025379720301572),(147,1737169482601117786637),(148,9914027673673),(150,25146241683),(152,7507627165947014),(154,16796192172697),(155,2199348511583874605615),(157,28494080647),(158,28501422229),(159,17622422824976),(160,28501420679),(161,8918858005846682),(169,12599998097555),(172,13356179985540),(176,20304695940),(178,2273100658112838574729),(181,3897946793204327569),(182,1127379202644571864598),(187,47274133),(189,34013021371),(190,13449243307580975),(193,8318039591262733),(195,22962928652814),(198,45154860),(201,21381065870),(202,25543128214),(203,66975412),(204,25543126158),(205,13078081645710),(206,15406058192409),(207,2996110820121608),(208,8318176628933785),(209,99886),(211,21231849497),(214,3897948099681003665),(215,17626207451308),(216,11760318273576465),(217,4620356245875953861),(218,12874877315219),(222,4294053208595128879),(224,27025027729),(228,27952979976),(233,9024610562562180),(235,10347922430381574),(236,4511953607518947994),(237,4402950633113561660),(238,20217633197577),(239,10351222040579590),(243,52260007),(249,10418360164307464),(253,2753863320959099885095),(254,10492578540574247),(255,4583548983463661592),(256,10492234943190538),(257,10492234943714826),(261,33737496747),(263,49640619),(264,62216363),(276,8142460926920849),(279,62198317),(291,14256346159390729),(293,30657583797),(294,114357),(310,1626381770624710497321),(313,2787442124183145030158),(323,10770410850248213),(324,10774465299375634),(325,10774259677816338),(326,58801198),(327,24199113355),(328,2310319543990653487),(329,16937804199605),(339,8954177939112532),(340,17626458832536),(341,14320815146638),(344,3700001513133922961),(345,32931145362),(346,25414162053),(347,48850581),(349,4512343793888816),(350,2310249450925222425),(354,34426707155),(355,49633429),(356,28368791731),(357,15147331852488),(359,3701237604175375),(360,17625263749333),(362,8744173071925),(363,17626468281511),(371,4006810751189470870),(373,14176638770204),(374,62221996),(376,14389251740292),(382,8353220333172744),(386,11052161512006698),(387,51304528439),(388,15417363425308),(392,8812479994772138),(393,8527630232802962),(397,4006951489216804523),(399,13081982624938),(400,923799119578130554884),(401,33871718461),(402,4510227164474201242),(404,2310315555570870810),(408,30102569009),(410,3825609295451678236),(412,31455794821),(414,1535776258602712896903684),(416,17556272415922),(418,13449243297345071),(420,4477013257379369),(421,30113885848),(422,9024613921683103),(429,15145852557969),(432,16861283575442),(437,4040579899173648405),(445,6904022359860864047),(446,455417242186275226243590694),(447,34288031952),(449,7499696068109),(450,10915271640109599),(452,970257934196391547396),(453,30254925996),(455,34426681015),(461,20218437193225),(463,13378874286306869),(464,2143215221273492738599),(465,62745767),(466,2237698384333919759),(469,4512340040784431),(480,11406618723912196),(481,11406619797654020),(482,2237627807292230148),(484,33214006445),(486,7508523752191642),(487,66976501),(488,58798224),(489,14595962014340),(491,15696547383940),(492,15696548432516),(493,28491950096),(499,25550470798),(508,1182883747260702948399),(511,2273154701721233337481),(521,15970888681608),(524,8811238468959898),(528,34289082084),(529,61710025),(530,3754291407953403012),(531,1163827537165161588667027),(533,1007241493508636546057),(534,22279761463817),(541,17414667204255),(547,64346801),(549,31730014916),(550,2236207099459114730669),(552,46487207),(555,11759152459977801),(556,4439967002313991318),(557,11759150178276366),(558,34016163372),(559,11759150042745870),(562,22279223282185),(563,62496963),(564,1168531457044694876911258),(565,16383207117966),(566,16383070511758),(567,16383071587470),(569,34424343253),(578,5388982192421737476),(582,2198555455842092605487),(584,15970754441873),(587,59087561),(600,24199113351),(605,11970670340647492),(606,11969020535539732),(607,66974927),(608,62490257),(609,32805067465),(610,34284581521),(611,217903),(612,16796599290004),(613,17418832677012),(615,28361698446),(616,34022745778),(617,58801304),(620,15414394370073),(621,605635974511324186832409),(623,15833180736585),(631,33855398428),(632,66976469),(653,22279759104525),(654,6415932217642524),(655,115413),(656,850138490570293909512),(657,27566103185),(658,996765215220675970566755396),(659,17626207213791),(665,48847019),(670,31998164625),(673,4584539095698788368),(677,13833189533829),(680,4582495795885712004),(682,2328693163039113971860),(683,4618312797858592813),(691,12393708111573072),(692,8811378326975639),(694,13081710253727),(695,10492576661261834),(696,24473849489),(701,10492441507945515),(702,34291958466),(703,4758335926552497156),(704,1182883747260702946863),(705,66962127),(706,67224272),(709,1839195711235432463),(710,6062165289875480),(716,88213),(719,15969948371080),(722,2310319823034555981),(731,2365749203812100441276),(732,12673878489058825),(736,59836461),(738,17626203261628),(741,12390737668124),(746,8213862748890262),(747,4294052922707957263),(757,17626471433406),(759,2365587071120497211400),(760,213845),(772,34289855170),(775,317527915199733740027885740186),(776,16451657373322),(778,17273598334602),(779,53303467),(783,62738057),(789,12814753959548972),(792,4620604940991431868),(793,17418833472196),(798,9024618900855469),(805,17622426792590),(838,8883323588933290),(840,31327623365),(841,17212950832818),(851,8918513877615797),(856,15483263062037),(859,64317612),(860,13378874294442555),(861,66976446),(862,15970888682632),(867,27560059528),(871,17626207196860),(876,28639849108),(896,4311680582238098470),(898,1968078430697255669894),(899,17279518606523),(905,1145665436783329171469),(909,33872500795),(911,17626207213756),(915,61171861),(917,66968763),(919,51199633),(920,13449243307596862),(921,6885977045511994415),(922,1921998832548505221168),(923,4403268665779235474),(927,17626477227246),(928,34426713278),(929,10915890115400217),(930,17626476174526),(931,34273583775),(941,2180467588098120782405),(943,59095248),(947,2272956331818542517910),(949,7507628376535697),(950,13378805574976060),(953,208749),(954,8106722897765006),(955,5316783586016496644),(958,207625),(961,201485),(963,207629),(965,207631),(966,1921854290260422320137),(968,204565),(969,32805062804),(970,1533938089839831048),(971,215833),(972,1182883606523211701777),(973,1737170469836129591343),(974,1116400651340417761353353),(976,203559),(978,215849),(979,217897),(980,3826099264385464336),(987,13484349277884950),(988,27560059534),(989,4619998343130798604),(990,215881),(991,3697732239499279),(992,16246439517901),(995,199475),(996,8670639901215894),(997,203571),(998,310080955790626680631388362378),(1000,2310320025827830297),(1001,1002472170261694343557648),(1004,211767),(1008,196407),(1009,211771),(1011,14038120544281),(1012,9024618093459611),(1013,204605),(1018,164653),(1020,222017),(1021,969752721797568010761),(1023,201541),(1024,115401),(1027,208709),(1028,21246320668),(1029,34422510305),(1030,17418838702235),(1032,213837),(1033,217933),(1034,211791),(1036,3876132708717081),(1037,217935),(1038,17557474600089),(1042,3665026476184084),(1046,14038120545820),(1047,7499699213837),(1049,1053377639825344581666),(1050,14039328517148),(1052,3842321375841801),(1056,181071),(1057,220001),(1058,10492233063878159),(1060,51733137),(1061,1568980704744424811825213),(1063,7335878509758284834),(1068,34289078978),(1070,25012239900),(1072,187197),(1074,125612),(1075,15969936550033),(1076,17557478012049),(1077,1804823127164985353),(1078,1211199172474734013656198),(1079,8918446232680642),(1080,15420583090204),(1081,115408),(1082,34418830032),(1083,60140237),(1084,15971963998916),(1086,213885),(1087,4620357343907245208),(1088,64322220),(1089,2310247732943550005),(1090,2310066204542040110251),(1091,4582848594143644188),(1100,66946705),(1101,3609429846613324828),(1102,66953411),(1103,125577),(1104,22280832846357),(1106,32530856627),(1107,4511584128113225),(1111,2310318100881632815),(1112,3826243861036153884),(1113,21043878585877),(1114,34289602785),(1115,66962097),(1117,17626459618958),(1118,66976461),(1119,2069643573890423992329),(1120,66431676),(1121,50155151),(1122,14645507924205133),(1124,115407),(1125,4974933674745406477),(1126,115395),(1127,64317060),(1128,16452051345033),(1132,28507678796),(1133,2180107722959275461180),(1137,30106267792),(1138,16243075666989),(1140,4185544329386807820),(1141,4512205958834713),(1142,7895056134709769),(1143,8600685085300936),(1144,923708835994545429002),(1145,7191375148759049),(1146,8811378326978195),(1147,2365369490963500667452),(1149,11267803498700329),(1151,3699934615313933),(1152,66971849),(1153,23123247660),(1154,34140093980),(1155,2292127782259433527),(1156,34291946178),(1157,34418799249),(1158,4512343798345261),(1159,16454739651243),(1160,66942623),(1161,1064491530827710284766856),(1162,58801192),(1163,605636478632801317969425),(1164,8989291306385038),(1165,34426682548),(1166,17488621142625),(1167,17622434922137),(1168,17479759330844),(1169,7825802240273545),(1170,8918853573238929),(1171,28501420683),(1172,31466805419),(1173,115405),(1174,12804953030294),(1176,4620674966136389262),(1179,923798907987768129549),(1181,10382763206135824),(1182,58814096),(1200,17626474049183),(1204,2365785827644601825318),(1205,62218889),(1211,12806297577109),(1213,1737062235410834150415),(1217,2292232096407907887),(1218,30244114476),(1220,23123220505),(1221,33868019756),(1223,28391767314958),(1233,66415277),(1237,8174200024224268),(1242,4581719879298603036),(1253,23380213668425),(1254,25140474510),(1255,29853066407),(1272,7892177436818461),(1273,8949636802622617),(1274,4601885411791956121),(1275,17626207188653),(1276,605636533943530016765972),(1277,12527379185176),(1278,7260096522686597),(1279,26217633425),(1282,159786306414064146735172612),(1283,30244141100),(1286,62750375),(1288,34423820487),(1290,8809175004834451),(1291,66962101),(1293,9020141366960685),(1295,4185966812435077645),(1296,4185967233624727597),(1299,8914590545564826),(1302,54366916),(1322,11496591528580),(1386,66940575),(1400,33213237442),(1401,970258039749507813892),(1402,16248049338513),(1407,12598775142428),(1408,17626207197841),(1410,21381067406),(1411,59857033),(1413,61167753),(1414,26883461766),(1417,8811305308611754),(1419,17479759379519),(1421,8954174696112712),(1428,11302996610162223),(1429,34279866001),(1430,14250072158865),(1431,27830337169),(1432,66431636),(1433,61171884),(1437,4620603913829713084),(1439,4042487292412334120),(1443,8954177917337628),(1448,6202225919533582),(1449,4439367835569164935),(1452,4620002472352577581),(1454,12806297577092),(1455,17280321822925),(1456,9023582461321389),(1457,4258024412381469204),(1458,11971289486223892),(1459,64322180),(1460,1021990233187014030205071),(1461,2051559162755627710123),(1462,7473132517743644),(1464,17625264533636),(1465,34423820439),(1469,30648129161),(1470,27561908881),(1472,9295900658642953),(1473,64322225),(1474,17626205091995),(1475,31854777999),(1477,4580732652604373008),(1479,66968756),(1480,61172903),(1483,4620603500700992700),(1493,33743280836),(1495,9024754713974955),(1496,8953285926556359),(1501,15490368972828),(1502,23795670665),(1514,970258356408856613380),(1530,8317625658843785),(1535,47795855),(1536,9024754725537986),(1539,12459439568920),(1541,34284336792),(1553,61167783),(1554,4439155489700871180),(1564,27690344069),(1566,31864492229),(1568,32123213455),(1571,17623907622505),(1574,66974958),(1592,29583837332),(1597,1921998826287383482940),(1601,66427587),(1611,14320675136133),(1615,62738063),(1625,25414427273),(1627,34276717206),(1635,25140472974),(1649,47274121),(1650,41756302),(1657,17553718066841),(1674,61165190),(1688,60378767),(1693,3428939870916075016),(1696,4402949244878872597),(1697,4294123993434185224),(1701,1921998196476869644842),(1711,2253678104809418547208),(1726,3359418948435011729964),(1731,8142874722520726),(1736,2365478844541708590153),(1743,4547101556921633308),(1753,8316593791073325),(1766,2180469415755275064845),(1774,2236241789312253306892),(1795,2143215012239865051183),(1816,2254688814729420373045),(1853,4258096022131628091),(1927,58801296),(1937,125589),(1939,16654588274325),(1942,25550470806),(1943,7895466451964444),(1945,12815647311419435),(1946,17626477980839),(1947,32126883466),(1949,17626474052795),(1950,5984022775561750540),(1952,2125489690049352651930),(1953,33733826186),(1956,59091664),(1959,30115970076),(1962,27295045803),(1963,101036),(1964,199467),(1965,203589),(1968,515717428185586969351172),(1969,6577932495658161156),(1970,55677125),(1971,53579973),(1974,199463),(1978,2327699384427894282),(1979,31452124805),(1980,31854777994),(1981,101044),(1983,16860746704530),(1985,31452124815),(1986,8670640303853206),(1987,17626207213276),(1988,30920238759),(1990,61165199),(1991,20493313791503),(1993,60378761),(1995,17626477194911),(1996,49114783),(1999,23932512403),(2001,66437848),(2002,17418972417218),(2003,11759150178275854),(2004,6147422235541944380),(2006,26268053304887),(2010,15212555105970),(2011,8177645703238280),(2012,129761),(2013,4477020783278135),(2014,13449243309403679),(2016,17626208770748),(2017,211839),(2018,17419776673986),(2019,21380014731),(2020,34418833553),(2027,16867739141301),(2028,9024618900865724),(2029,16796599294612),(2031,34289608370),(2032,17557215627458),(2035,196431),(2037,17556679805122),(2039,213819),(2040,2364611967298905595437),(2042,6836301899043977),(2045,16247378249883),(2046,25146769038),(2048,221999),(2049,34010921147),(2050,17626202193561),(2051,25550470809),(2052,17418033406128),(2053,17418570550466),(2054,34274623129),(2055,34291938975),(2058,34423819992),(2060,34418833561),(2062,4511425704498656907),(2063,17479216475278),(2065,26336755742768),(2067,24275171440688),(2069,25415997589),(2071,25414938773),(2072,13352958760068),(2075,2364575797764532493865),(2079,14592728181383),(2080,25145982616),(2081,3026854291336740506632),(2084,25543128217),(2088,59087505),(2091,11757088458445326),(2094,32530327211),(2095,14679866991487556),(2096,31595798214),(2100,3534680502528812543513),(2101,34426682555),(2103,17626476148383),(2104,17280321821380),(2105,605636479971939107771462),(2106,21244223109),(2107,55679173),(2108,13449243309407287),(2109,34426713326),(2110,66976494),(2114,16247379040923),(2116,33191962760),(2117,33618519730),(2120,1182883853432964804127),(2125,4620674970305546434),(2126,605636534014242895994942),(2127,1211282039060270300618896),(2129,13449243307570735),(2130,6837538849098884),(2131,14111153134728),(2132,8671741968487078),(2134,17626203257013),(2135,15971561345672),(2136,4367592539003116203),(2137,64317572),(2139,11267803498699305),(2140,67224265),(2144,11759150178277902),(2147,185097),(2149,27023979153),(2150,49888915),(2151,605636407174237379394619),(2155,21380013195),(2157,28105083537),(2158,15212555105962),(2160,4403268670215775896),(2162,9023448244117647),(2163,12393708110518857),(2165,34291936927),(2166,67224277),(2167,34291948213),(2168,17556680594604),(2169,62220460),(2170,2254473557982238286980),(2172,32126884011),(2173,62216329),(2174,6021283025603812881),(2175,17416687291012),(2176,31326309001),(2179,12393711870976073),(2180,12393708111568457),(2181,31328406153),(2182,66431684),(2184,6886012574018337839),(2185,17626474052791),(2187,28105083529),(2188,31856088719),(2190,29161229444),(2191,10464725373572),(2192,32126883471),(2193,15413574385176),(2194,62220420),(2195,15284770008231),(2198,6561787483968797228),(2202,12674015933009960),(2204,116885),(2206,4620602260527876796),(2207,10492441772709391),(2209,17626201684141),(2211,4829408358172988420),(2212,30075272732),(2218,10877042234505),(2219,58794015),(2220,16451784221320),(2221,47795849),(2223,17484845742638),(2225,11267803496865837),(2230,17626477223095),(2233,3753903960814033468),(2235,5984022706571452940),(2240,19340221468),(2241,9023448242544785),(2243,58798111),(2244,27970078856),(2246,12389920554524),(2250,31729223825),(2252,7755227079218309),(2257,4620602260527085700),(2258,30117236767),(2259,28501420690),(2260,16797136165012),(2261,8988814572881074),(2263,6849983639568040508),(2264,2364359765720039447053),(2265,14110350187659),(2267,13449243309431870),(2268,28367743155),(2272,34555140804),(2273,66962140),(2274,115345),(2275,12531150966405),(2276,31856875140),(2278,4476537193404975),(2281,10492579215333419),(2282,17626476174523),(2286,17350251357876),(2291,125572),(2292,4830008073718340106),(2294,66976463),(2297,7366886725853833),(2301,7296520264954513),(2302,16861284100275),(2303,28367202948),(2304,25009673871),(2305,61171844),(2306,61171849),(2307,12943467041924),(2308,31455794831),(2309,7613663608377476),(2310,28507685469),(2312,8178677567555720),(2314,13150431831698),(2315,10947106513543),(2316,29583829657),(2318,22014022679612),(2320,28642208404),(2323,10492441101620746),(2324,10492441101620749),(2325,59865777),(2326,8142873914863257),(2327,34418827417),(2330,34426707134),(2331,9024617015506605),(2332,22076165223991),(2333,11267811954944560),(2335,34288030402),(2336,34426680991),(2337,34286699697),(2338,15697218472580),(2340,25543128079),(2341,3876132708717076),(2347,1163753641890543205946500),(2350,4620286977173972626),(2353,16797136160921),(2359,11839088900121),(2361,17626192505004)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27567,get4 s27567 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27567 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13f831a1ea878a04d875a6d48cf607e8b990c8c09a13f8f3d026c09a0c883470638d210c8ce3e1e78ef5026c4ae026806202180fa2f68865026c09a21983223318cd23268ca244e84ba7bd9fae3e1432321984ae140834612f9e1e0c886fe33d838a65b87a10d1c3469218389219c09a3bc44bb2258e89026ce3e44f8e3e2e384ae12e8cc63348d5e7bd83a22098016006802202681968308ca659d44bb38f8b8e18e84ae2eb818e35788667bd83a2005801a06584ba33f88c624791e512eccf62fe875a47944af1408d4a12e8f6a3e0810239d84ae39e8f8b2b980622f685a53e1ccd244e8b923069ef53e0cae601883469218d922f696e226e85a53dacd4a3bc44bb10984ba3d5c18e2fd438b5c7855e0e285861f48681352c5021098e3e18e913e12e463b38f879e35244bb0408cc63349c0e12e9cba6d49c7218e9a7a72c8b560118116301886a7b044bb0f784b9352c18e3524f472558cfd3cfc35e38f4f1f17b89a535eca2635e9f6e5d84f0b06395213c0c5ee1e84ef70638d51027c18e0274ef306387a92ebda8a2eb9ad93b8dec631541b76b39a4606d9a5d368cda26b64ecb77a9d0a10f9ba5396ced277387e66b244af12b8e593a2ceca2cf47131c49dca7739b9e72b9aca2cf8e891c4c8263b28d4632a8ee2776839272c9ba22d780461c44ee33b4967d3b2c8262318eca3b7d7a23a897a53b2ced23b29dd93b4c7da1f79ad13b2c3920f79cb13a2c0465ea4af32bc92f939dc23661d84a663a4d473518ea23a6969912eda5e1299a8912bc4ae6fc84a26fd44af12e84ae71c4e5b7009caa1299cfd385dbae6d884b66cb4b430f183c22c980160e74b0f0189f26023a23a2d048c72cf8b9a2c39cb91d6c75a77788c66ea4dc37749b9e10f9d012e6cb3e19d83de77a886e6e94a8728b85f10ffcb9a2a183fe351441739fa3aa1054dab395975d369d6363708e9a5ec4da36a29f1e6974b9b3688b9a02f96364db4da302e80b258d917d351d6963a7969d345da8a6b684b66974bd38af97423a797492ebc4aa69e4ba72578f912cfddce6b283de72b44bf2cf84be72f84a27444b3f73f9dc212a9ca90acca0e1628ae62cfa2da36a82b248c89c27c24b3f0f383c63699261283c58a2b9a2263a289c689344bf12f84b271c48df2378b3e255493b1df854d231c862774475b8b9886a2179b9d05ddf1a2ec9f267049ad601e88aa070817518edcb269e81c26fc41030409cbe71c84b66fc41030408bae12a9c15040dd121309bf5031c1020319d5e2839d5a344894624e863a45a9ece44f9d526de9aa221b87e2563463b03181022838d12251893a027875a2499ece7548a1e7569d5e6de863a21b8c265638cae1f888c680a485753488565494a0f04090161d648570ea9569040c0c6027875a2e98bd26de863a0408b9201c9ef6210a3ce345410334480c6756875a3288c9a32a803a59d8d927579d522838e1624389326fe88566a880620408a2e5b84d270dc93d9348d4ce3a894d12f4c75a326809e2fc8bd218e4ba70319d5e1d6809e35187aa38f8d5e2e99d5a3448d52349a1667bd8da26de80627548e5a6fe4ba738f8d5e2e98d223494e5b6a8885704381aa2154e171d68caa00e8d923288c9a0319d5e7568b5684f890e1f592022f69bfa7eb8d6e01c810e1099d5221b91e1370d6365eb424f0939b7936bc2160044da364f91a272183de6a84d535338e9e5354d4b5488e9e54a4d474708e9e4734673859867211d4d3b357a165349c4769394d233099675345c55e7ef4d0b5789fae1578d2531fc02600680fd2f5dece3e09ec92c3c86e6d44a0f44c8caa3648c9a2b98bd639d81262838b0d306c55e8d541272e388e637689ba0494b0f44c8bd639d8caa3268ae621083a2259801a0498d422c34bd748da0d64878bd52f4cbd249441278ca8aca04996d64424c178c084ea138929d300d2ca3a692cd2fdd5223a895252fadd0611e9cb12f6e3ce4804bd332a803a2fc8bd63289fc23718b0e8d58032102855e90a4bb75178ea25184b7f2898b4201c8b7d2e6d2964a48e964a34b7f289a4220188b412dacaea92b4b438f3a0292c8d23a49a8e9a4994b132ed8cad2c3ccaa00e8ca23269fd63e68bd5283c55e161a355243c19a837a24123adeb645044831209bf611e9bf1120c4824bd41eb07a81ce6e848c744f9aa1202c06252a475b0278d0a3408b7a2f9875a24e891600e88091d6c09e0319d5e7588c023428d023489d522de8dc689c9d667109b7a3858759229ce3e161886521fd47e05692a5219def62b1a0e2391480b91f972e1ea414f4b197164b24147051800605342db0a382d9200e07e88e40cb01180c91f4c9c22718bca84d47c303098411ead68e3a88e9e577478b1e297c23a697bd1e2cea23a797c51d6c86e01589721e247537309cae25c9c2d19dda466b5886e6b246071819a4606c9a5d18ec4764728319181c1be0739b2d169c0fa0408a2e5a944fb0f883d672d44872708dd90ffc3fe47680b63a59689) (ReplayFast.packedGroup 6 0x7082da0259a2a5ff9a6264f8bd23518b7e36991861799a867bd826e02642db00880c65ff802e1798c6e879426f0f8826d0acc2b21e2424f396835d070c4665c3414f1708a0d027da2a02740c700880c6053834600b40c700b80c6053846e14040c709383a600b814e0b681c207780c50e9c02e32e80221d1814e17a83a645d91c50e9c02e32d8cb230382da35e8da61d89aa23c69d590b6c02e31b814e140802e00883a668a83ca2ef82d90e9c0160e943ff06392410f3c5ca1734347202806217ba2490b6cd0e053802200b8c6a31ba1e67ab85e635783ce36788dd0acc93a369421f3628dea0b6414f05384fe087414f053821f008802e07ac5da2d0414f00b8022053821e07a879207f808e027414f008802e2ef8cba32d8ee9008c346008802e2e188422598c0e32d913a7f5814e1218f89053c02e0088cba32c82b232d814e121834644e8caa3038b867f5848224384ba2bc83fd120c02e2e1802232e8cb20ac8cb6053848630392f212084664944487121834600b802232d913a2e180620e8a3ce306448700b802232d842332e82110ffcbea755439f01882110d7ddda6b387e2772434700b802232c83460d78c6e2c883fe021839d0ffcc6e0ff435f00ba1f600b802232e8cb20d7434700b802232e834631b8466121434700b8b865838346008802e0ffccb232e82b2351434700b8b86583802e0088cb632e83a6006824e0819ef212084b90cac7721dd8555008c022077802d07accda08241df1198421074c01e14a414f05381d275581ea6b341d307481de6a8414f6de81ea691409f018814d008c346018802e2e18022364809e260a47e1f496e1027cd921628f89008c346018832a008802e121808602781f23438bfa90285ee03f409f0218b22018809e0e7c0622e1839e88e87925b843470ca80220ff82b20d144871208bd10ffc32a008802e2e18cda2fe8be623398023518da689c8dc637583fe31c878a7b38e6a264854e24e87520f59ac90ffcd460c69eae13b8e690cac02e0ca80620e9cb8631b839d0cac32a83e80220d7cef60acc35e0ac9c850dec296787432b00b8b863138c6e3368be687988ce8059f8a342402300b80222e18d923378cea23387d22238dd9008c02e4b5846e2e18cde0e79eae8798cea00888260ca8da63518b3e3b483921f89dd90cacb863138d5e578855e37689c22f2a0167e289a10c8c7c265242b30d784fa69e41c34ca8ea24cb41b71218bc905dc18e4b1409f2fe80f900bc02e027414b2cd8b4660040c70de8919026dd521f89d5900bc0c602688a200b4103018808e202a45a03e402f00b9d0e026817677a81c213f81022ef8c3e64f874633483ca6b59dde00587e606d8d9a05296e1040c1c213f802e0269d0e05d99a26699df633f83226b5810269897fe0ac9d0e026863a12c918676f4323023880a018871203e41c300b809a743817677a9eae0c88bbe30f8cd20f29ad677780161f9839e0e5a15a07043230c6809a7ab8dc200b9d0e05d9dea77d8cfe14081fa25381f66b59c121f884b6063951105dccc633d9df67779846109817504bc18e4ae402f00b809a04b8bbe0f280161d1993e13f83221bf402f026812e2ef83ca00b801630f831a7ab98460e78eca12f8dc22ca87e20e981c3334875a22588263b7414f88e96e104bc12e02684fe0c69eae6118eca8ca8dc233f81fa25381f612f87e23cf8f563b7886e385412f04b8502053809a0409a625ff81c20accb7e17a83fe3a39e1d070c09a140814e04b81025ff970a0c8a0ea0ab91860ca410333f809a08781c23bca0f6364971e29d8a7e0e1812a0ac96e22f6814a0408955070ccfe029809a38fa2868f388a600580720f28bc637288de29a939d04bc09a2c38502109814e0269ad2691812e69897fe2c981c289c9a660bf9e1e4b087a9070c09a14084260539ad2691812e69897fe6a281166019ada6028e3e7919a6678780520bf82ae3b89b0e052867504bdada3688d163d9863a12e8ee62fd812e31541b720981c21d688964d9414f0268bb20539f2606d414f0269f1a0878b7a2ec8cf668a81c2005814e9018e3e2db9f8a1888d4d06dc09a7c68d1633d81b612e47137c9a2b60a788166c346ff3bc917678746073728e3d053e47e063814d093c60609343a738f8d4e0e945a77419b9a6e844bf691843e6a244bb06392a5070c1c26e881aa70241c307481c26cb409b02680c706380c5022c08a02444831208f3512bc062859438b36e8dd60b087fe169435f1d083da0f59ad1089c2267fa40cb01f80c9026c09a027432334e8e3d08ec39a0e58b2a7bb414b2848a267b2412729696bd040ca5a838409b026810208e845a140845a2998e064ff9eae2b98d9236aa4868358c260528caa049423b0408ef104dca5e84241030268e3e116835d026c09a0c88345026c09a13f9eae8ca831a37081a60c8813644c8d929218eca2d78f560408cd21c4875a58399c623985ee46c8bb64388b3208e96c5040c6fe07d810104de32a)) (q (ReplayFast.packedGroup 6 0x1c0c12265946fb27488d11abcbe64fa46a714e86f91a6d906318469325a884d19ec3de579456313f856117ec5fa879462310f8679176c6861a4459f21d8699136d35647444cb0f78ff5105c86e38944130f6859d008c02275a41673a48021048c5ee063814e04893d6104818e053812205984da56b80d683ea3da105921232095be5729032566441317b814e26985ee059814e04886ae06394fa1a995823c283f213795da1b686564f594ce17987d21cb8e860ea8fb63ef9fde26385da10484c9136c14e3c084da05945db1c0862115dc9f228093d1105c1661ab86a610544db3578eba58044178159661048c5ee05389a60dc87a2059818e1a993c21ab8b1a4ed93b20538d5e17993be3ae93ae0ea841683e812248090d28779e6a4f193ca1369e5e380441706393be4ed93c24ec93de1cb8e9e2b69fe1104c2d2924412337b8aea7aa841649684120488e322b44167059814e1d885ee0638d26059c16605385da15d86bd1f4c18e559457705985da179818e05386561ea95663c294ce13885751f0cc723638f722508f391dcc18e529476f0d59479176c5ee17646a3063835652245db12085ee1dc85ee1db86a20638e9619583727cc93b24ed93f617693bd1dbc5ee1db818e1e4c3724f0476f17b814e269876e1dcc166063823d1dbc14e1e88e363a585f6059814e179818e0dc93be4569f5a44790861dc93c62a884fe1db47732a4a20e0dc818e88488fa4f390e20618f711dbc94e64b46bf06395d918ec18e527455b2979ff50a2c18e577423f0dc93dd08bc18e0d594a5059c22e059818e053958217b9815059c22e063814e17b93d626c818e053822e17b93d617d86be10991be46e8eae36485e6548855a55995ca0a289fa533876e566836e02f92c6595863a56f816656b422f17b848217b822e48886bd08bc14e1e88426063822e0638d26179818e0dc93b61b48ea22a48d921958eae59593ce1db93ae4f184e2813a21108bc3721dc41eb2578a127c2416b3aba1f236a41670cf8f2a07a816a059823e08b94091dbcbfa43f455b35a8a12817855a1db478b35a87772848dd91dbc9921db8681062c2967cf8a9606247734ec86a24f0476306395d51c7c9425b0441787c925a27a841515fc14e787448305389a509bc7a2053c18e8e29f7215f814e3b186ba1c7a48209b84ba4a692ae2878b06066816e4a785ae30583aa45b9bed09bcec6495814e15f86ba920826e0d4814e2c1803a15f86ba3b1a4820cb949651f8a1e48da0f623b81621868c821a0a18234a8c1240b8be285c84811d6c35252047470db93b91c4d3c61df93d115fcec60538b0a15f8d928e18a5a3308e7d1bfd31e407414f063814d162d7e203097f9155c242719448312f9396155414f8e2814d0d1df3217986b9053df7205342db27d81e9053c482300814e0b6858a4f795de0d18aa63b1a45e238892657188361c4458b1208e9a1208c0205382da4f6858a3b1a45e325a03225189260548ab217b959e57095ce0cf80a6489448305382da12092724b386fe46492bd1bfd2ca3788ec62c2894612186fe13b827e1ee895a27da12217a92ad1bfc4863b1923e1b287f212e448346482da1bf8aa605384824f795c623b88360d187134958ec69178c9680c89460548ab256885ee82b95d2553902e44389f634da0bd120c2da1bf814e3b1865612090021d1835252394821c4a1da52647132a987111d1c35260344831bf814e2878ec62c2894687684821ae9f321d18c960a596d11d1d3ba4f485aa4ef45cb54d959616a9555120cec687682da05386fe1958b0a12089462388de22a986a217b85e64f0924245591524f393c64f493be7d688361ee89f61df8d8a7dd9116448a0e634c8d2e3de8ff23238c861fa85ca41944833b186c617b84824ec46ff05382da57793da464858a3b1923e1b285ea55a8d8a1bf414f053836e300448304c84f21208cea6e2448304c8f75053c14e3b18656120836e87692aa3e992c9120c2da1d1836e13e8ec687687b627e895a85c919212185e64af92ae1ee84811d4cde237a95851d1c6a2179836e4c492ca48692ad0b6df724958ec60b6a1da46c42db49582da1d0c74656c42db495874256c896e1d492560b6475319592561d095b256d8fa254e47473a695b51d0d2561d085ee4f247434958fcd1c4c77e27d8d367d489751bfd5263cc95c11bcc18e570467706394a118ec6be7b28a4515fc57e45a40c72a780c5188cdea18545db18384de81145cf0db93d9172c4f61d9458b0d494a1155c18e52644fb06392b113bc18e4a644bf063948d121c18e4ad44832b589b5071cdea2c041bb07181ba5a841c707881c60759a350e9c18e1bc86e6521435f06385ea40443470d494a50b6d5b64f2953a46c85aa41a426f416949107aca9a29041c32b58d8a834860d053c36e4b340c72a991b1027ca9e4fc409b1bc947d00bc18e4044023008809a00b846e07a409b00880c60269a622f08096027409b00880c664f97fe053802e00880c6) (ReplayFast.packedGroup 6 0x7bd439f2ba839e007896a0b882a21088c6a13f86b6291883e7bd8b92048876e904825a1f08d8e1be8a6131ac39e0078422224c9423458895108cb862e08c710e7c18605e817e250803e22480720188e3620f8a462258c6a3488122108839e3378ce67e48d2f39a8d2e39f4e6b2098ef20638e6a567959256895121a38c927804e6b0639b2247b868e1bc95de32495250e7c94205f817a0e7803d08fc23e5764e670dc93c5397d3b60dc8f09396caea47a8893224803d38dca76296889301c889138cc03e389c5821579f3d387c68e1979585385cb5e1f88679383db966d285466fa4e0b7139d4a1519d95381c3562e64e032e6814e20ec35628341832af892a20ea3320604ad73a795d1109c42643246731098ad5041c6720414c8f3238105114c45204146b71ad8105219c866041416b10981691f0c7c2041487721d81051c7c71e041423b10982390bbc4260bb4de73dc8105363cd8e0414dd74fb8105372c4267bc4dc3109925131ecc7a0414dab5be81051c5c4261c5456315881052b6c4262b645fb10985f92ccc4262cc458f109858d369c4265c34a472918105368c4264404d9f109960d35ec4265994d6f1098d6d35ae46e0414c2b1098c29353c4269004c2f1098c2d352c4266114d43109961534ee2860414d33109988134bc4268784d2710999c5348c4268794d1f1099f05345c4267ab4d0b1099e85316cc5a041447311c810511bc46e04143870e1810511ac46a04146ab1aa8105119c46604144631188105116c45a041440f10381050e6c4260e643971098395140c42614044ff13f810531ccc72041441b109841931dcc76041438f0e381051b1c4261b146b310986b1102c40a0414b8b0538d5a8868b8a4774cff23b8f3226a922d331e1ae00f4cb7560850a55946d71b5954532ad2ae14292b1329c18e4a749a30599dfd00ec03a2684c8f00ea161114c03a114435b00e83591a4c03a1a448a700e88a521dc03a21d418b00e81892dac03a2da4c8700e8e090d0c03a0d042f700e82f50b5c03a0b54c1300e8c111bec03a1be4c6f00e95e1319c03a8fd4c6300ea015315c03a8f94c1b00ea061303c03a40e468300e8681300c03a9214afb00e8af92fdc03a91f479b00e87992fac03a7e24bdb00e9fad2f2c03a4374bc700e9fe92f0c03a7d2426300e82612edc03a42c4bb300e8e0d2ebc03a7a04b4f00e8b4d00fc03a00f418300e89422af895e0604bab776844e6f242737639d5a1139b81089c03a0b1822501bc27209e806e3194b9b06394912e5c3724eb4b6f0638833053a29251d47cf6569a8262a431f1f388320c79e592d5c18e5664b471f884c92d0c18e4ee4b3f0539fb12cecd92366872d2c8ce3e194cc6e04142d319482d24f943f30fc865e745466f362866d2c6c3724ee4b0f06394812c2c03a8524b0306395052bcc18e2e54ad7879876d28eca3a541497f197897d2abc166771497f91ca16d1fac18e55140d725f8aad00ec03a46480d639787e92b4c9fe8734aa34d18105299c7da6bb497f50da3626e248f70cb897d035c18e44b919a0dd80d51dbd1ca11dc47604146a71d781650c6c94e8c441eb23ea085041c18e04194fa8e288f5041c1061db81ea23d83722b4965d07ad4f223c94ea2fe88f60dc93b217b82ee43341070dc81ea4c58aa25408ad253793b20d5947a80694e61ac865a53682960c68a2e8758ea65388106233a06d07acaa25408ad253793b22b988f6463831a38486c60d5947a0a5a01a53694e64418a663b587265388d9207a81060ea86a52a8caa20dc8ad317b93b12a8d4da2a895fe5384aa35378e5223d835651e936a17681052a7ca9284e48f72a7919253688f693793b123dd4f223d92a20d4947923dd2a223d8a9f48194f923dc31a503930a1f588f61ee99e654086ee378922d299c18e53d4a631fd880e27b4a4306395bd283c18e56b4a0306395a527ec18e55c865a54d49c37cc853526dc18e52b49b31139d91114cabe114487f2afa4c5056c87e056816252549a329b8a622ea9f89267c18e553498706392ad1c3c18e4ef466f1c38f3115ecde619b8579074c1d25ae49830599df125dc16676a496f3879b1924ed4860ea947d226c5828d442c30f197228938b26365a3ba376421b347821903dc3c60f08b3a00a8531024c2c202480f50d3ce861c38fc283c428f0a38f6e7de433b0ce93e251d433b891834e0ce478f1129d55114c78e261845224d8d42226491b02983e5243c12250a48df28b879e364a3da1ab8dd9234e4966239049219c4fe21946931a482d5233caea5ff899e89348c77919ef601aa1e91a4c2962ba82e27cf832614b81862ce8d1e1a448a73298c9e59d487731b84fe250812649248672fea305213c92a804484b362870e39948430ea870e722469b1a69f81016c546016432b0ca88491c7c4fe1c7481706987a1202c18e48240d30f880d11ffcb5689a445328984511fac18e7a7462704886251b1c1221b146b304886b11aec1221ae476337c89a1))) (q (q (ReplayFast.packedGroup 6 0x40095461c68b0254f471b06386ca1c9871a28c953640095462a7954e34b8dea5418c922d2a22254e91223fc83764aa8daa29f94b128cc18e1c9954e1c68d2e54186ca28c827e2cf8b43464953d2cfc18e5538dea071a22254e911a40d836282892a928cc18e1c9954e1c68d2e37a95061b295462a78b0254f88af324a222446911e40d908622b8a328844b03063965e3874a9f0638e923a7832e553497f7cf803d06dcd9606d46cf1b3897d281ce962a7415b0698159256cbee2df45bf0138e15086c5be08648df37b8eaa3a0879e1a0a0f63648dda32c8e3e186812216c88de17c45cb06385c91bfc35245842db44d957d073c77e4079046425939506fc8ee1df82da07381be1bf9e79155d00209f81c2063925646485564f293c64f388fe7dc87ba4f68de24ed86eb1bb922d09fcec685c8ec68768e9a063827e7dc959d09fce52495827e7dc86e9155c36e070427f3a6818e5dd81c23a68ec6063836e7dc93da46495c20d4867632581520cf80ba53441ab4149026411902a1df8a9a8bb81aa0c341c3063a38a0708e9a7dc92c9070e38a4398946121818e49592ba3b1814e09f927207092ca2e2a27a2c087b6357877e4aa827a15541c38e290e62518486063827e49c8a0624992be1ee8de228f87b625691d607092aa17992ad09fe38a0638ec617b85ea4aa92ae7dc92ca16a827d2c3c68e13f4b03287814e2cf8e3e80a8df23184aab33a9d810b6c33e06c82d92a1ca5a5894a7f197a16d277c18e56449c3063959d267def6348889525bcbde267896e6c9499f3868e226c747430218b09149cbda14946eb0638741026c18e1ba809a54a48e706389dd1bac6ea1bb8771230dbce1119b7d211c18e54548435f897e62a044336dd84326f947eb80698711e6cc12480479719f865e34b470b2308c211b8cd32082462b1ae8e2e3558dc618a847204886e2344857e24a93fa0e846fb0f783da6a946e3053864313f9e1d18ac12212b45df2a18dd903dc5d203d40ff1f580fd14ac7da0158b5e2188641134c7da2d7926d128c18e3054453048914a86689c214c43eb16d80f50f9caaa2a0432f0cb9f2d0e0c12217c4223048862a08885290d2c14e3bc4343048814e82089a50cac4a241c421f0d5814e08787d2063834a17a93d5087c3560ca83420bd818e0538656576821e56086aa1ea95d6533828e3c2425f097803d0cac122053a30e8ab838205383560c483428c3a2ae3ab814e06383e61ae8a2e048832e3a0a0f63c2941a53383aa0538f0a06394ce13881220cb8e82186959a364832a13f8daa5728366283877e72343e716686aa1ca8d750d0c3560d08e121b143430d086c616683120f9872a1ce861a303814e8c343e7063814e35d95d90d0c3420c4859a394873a36286e2063814e8c38f0a1378a2e3ae83e66549956893884253343e70538f0a137818e533870a0ea8fbe3d383ea0f98bce02984510d0c14e0c4859a1958e521ce834a36286e25d0946e13783425a5870a0ea8fbe3ec8f4e3f883ea0f991f62f380a63a4845328b97062cca112376434328b97421669952655a24e21096950bdc14e04882f61fa432b30486810bdc1220638b0e0bd954a3a88a921ae92222678de20d0953a0ca953627f88fa2b4920e41d952e40a9ffa054830e54f8186387432b2c3812206382f60c4954a3a884d2284895e2ba8bfa114953e857891e43c88461ef80661e58c6e20f83762da832a05e92a9114c122063834254e82f65528b0e1ae92222678de23a88b4a3248b010d0c18e04882f6552814e2c386ba488899e0c48ea213482ea1b18c721e685de0d084521e845df048818e54f8b0e0c482f65528ea21348abe1ae82ea2ba90ee1be8de2284895e2a4865654d89fe88488f241e920e43e952e3b682ae1c68d2a3b385de17aa1c10bdcb0e0c48122239a01e2678e9e0bd84d1239ceba0488b0e0c48bc62678e9e1348d5a2848ac21ac865280a8e3a29f8bea23983722d08d9a4f94bc7048818e3a988de2c64b0f0d58b0d134cb0e134818e0488bc6363c5ea2c64bc7048818e2f1899e36381222c64d8f1ae81223a988dd2f1c122063952e54c86ce5508a8a27c86563948dea0dc9f5a48383764ee912223892aa4f982963fc9f8e0b88bc690e8211134cb0e06381223638de61aa952e5528e3626783721b9860e4ee911a0a58376263998e4aa81520618b0254f94b228e8c9213884d138dc18e04887228038b19387c3764aa4de7063812219586c654ba01e2678d8a0dc86e64ee83764aa965a52c8b0254f965285b4d8f7cc8b0f0488b0d34bc18e54c469f063869d31ac18e5604c5389c82cd2adc18e57586665604a630638e1d224c6da1b9889256042d728b82d5224dffa1f4488b30683250a9c36a0a9872d1adcb9289c439f0e786b6379483f31b8ba51adc6b6345839e25088961f0d2d608046b7250820a0e7c39e1ad888a3148c722e18ac62ad8a5a06189420e68d9e04882123378cba3398d2d1adc89205e817e291807200f8e26) (ReplayFast.packedGroup 6 0x1d9418b05082360d584ee7cc818e4ab86e636282361aa8dfa04f81420d584ee0ba865612e84de1d98fe23fb9f864218e620be8c824af82864ae8ad212182ea803960a186858e062423713e81760bd865604f818e2618caa7d686f612e41770539279050c14e05d413f070818e3a792c504acaa629240b33098d0102bc0523c1818e04f402f257800e7b28a7229a89662758a5202b80b2227802e0bd846a5c1a4561c082ee35e8b2a04a8142092843e08da0ba1878d1e29f833621b8e01092c2f629c8a6e29a896625a89ce27489d629489ba6148a9e210985a189861a14c85b608d984a0ca9835050c95e0039eca259896a67c8a966088142683853216d87e264083de5a0412b0bb82f6259896a14d841e2a58a9e10f823500bc0ae02c895e25a80c28d3802d030ca6e2948b8e8ee8dbe391402f29a8a52257800e7b280ae02c889e29c8a6e259896a00b84161648532116864902ccd2211b40af0488582157858600b846e07782360638b862e0804229c895e0039eca29b837e0fb864e02c99920ed984265c98b217e876a56594ca045821602b80be09240b325784366149832619983e25c80b100bca5229c895e0039eca29b8a6a2278e4a105845a08d864e00b80c2188879e66b8af2661860255d40c325799a2114998205080b3180957d00bc18e257800e7b295ce6cf95860ed860265e400f0039ef617b895e003890683b400f00b858200b858600b812228c87d627389ba0c1882a208812a1f3858a252800e3368465003c94a0c8853a25780c201198aa65691420c29006403898a3c88f1255f9196095865e003a3d202c94c9252d86603099691f3c30625244672578a5229b8e4a618879e06395cd04ac02e0c1812a25287cd04ac4d604a430700b83064b5818e11987ce04ac12a0309865119d2d60c8895e119957e197866619495cd119ca720488b860188a6e1578b82119864d262c5f665a98aa65691423fe8f8e459855e6514323048832104ac7ce03081290c1c18e0c1479f257862238883b646c445361899a20c298cd0c1c02e28c812229b8a52392895e11491b2573862261899a268780c20c18e1a6588cfa6894623188886e67e8e2266446236108e22619445328c802e04884161f58142114812a29b8a5200b81223928a320ed81421f584161148e2256c80c20c187ce07e89463c0445304883b667e98660158a362d9886e03086221f3845a08d441729b8a52392818e11483b605084161139865114c95e46c95ce30e868e66844170ed8142113812b60c8972614402f2b68d262b6806227389ba902881e00b846204a823644f879e1f5841617d814e11c82f62599e1e1148a7e2a7905e2a5412b29c8a6a25a80de07c812a00f402f2b6913e2b680628928a3a1e78a522b6806229b896a1db8e4a00b80e200f840a2624af363598660c299ad00bcada9028a7227389ba2078062275802e0c981f288f4adb26e89ce2fe8829262c96a2598536262441711c82f6259896a1ae85363848a7e2a58a9e30184152a7d832619854660f4a976339a1e151998129fd9fa630854665e4a3b28e8949262c4e61918989252c9ba273882233d882900bc02e25289a528ec06227389ba902881e27489ba33e96e128cca321e78a6a294889e28c89d62418a968924a3317b8905262d8b266b854665c490729c8a6e29a89d6294892e1e889a624d9f8e0c9817e396490306393d11a5c14e1a586b11e7c06a8ff47276db87266e9431f0c7958e24192b90c7c90223e92b500dcc2e2b68036342831d1e5c7e61f79bc5033c7e2232804e033475b2dca18e5c047576f3843674d47471d19b6e1139d391d1c43a10d9bd51c9c42a6e0471b372801a8e446df00889b26e2469b5168bfa2478a267db8066460869a8d146133a78755139c18e139861206386de4aa86ce1399482262a3191b3c18e55386ce55181c21b7c18e13987591b3caf2139c18e1b38ec65518b1a1c9818e1c6952e1b7954e36286ce3b19546139965a541953e8e6839e54e472706387261d193b91c9c18e1b38ec61c947471b7871a13993e629782e228b88c60b546df3ab86cf06387465518b1a1e5818e1d19546139871a54b82f628b94b2237965e553953e36286ce80195068e695391b3c18e55387961b7871a54b82f634b93e61b386525c2479706384e61d1954655283724ee94b228b86de1c68aea0bd950628e82c21389cc62c39c9d1d1e38a13946df139818e1e5a38a55144e706392aa1d18796551827e55395062c1953e058925654e88ee1c6952e1b7971e320a18240fa00213994b11e5ce920bd818e2bb8ea23a78166552954e488879e1e58b211d1c18e4aa8a3206395061c6952e495953a1d1954e19b8b411d1cec6063925654e871a54b95061b784ea1d18b0654f88ee29f86461c89e7675d8cd27864a7f3b182f645b9d691d1c18e3b0a00a1d14a330dd95451c9c372551471b063871a5538eae0cb471b1c6818e1c995463b1923e15547270638d8d1c6c18e28c9536)) (q (ReplayFast.packedGroup 6 0xcc02a7918a2e00c812200a8d6e1aa40330d6802a1ac862900ac15a1b184721ae8a2e02782f6048814e7bd846a05b861a835821e35187aa80a822605088668ca802a00ca40a393899215382b20919c4669a83d670c403305686ba027816e186a0d605381227bd86c611c8226050a32a17aa37218b822211a8a2e00c402b02785ea28b81220f4a38e00aa40692e4227069815a1ae816e186814e0899e1d087c16e08781a605686ba186a00e15f421f05686ba027816e186a0d604885ea1b184627bd85f611ca00e087828100cc5de92e8d0234489da08680321c283e50a0dbbe7889e120a09d250d7c2827379b1e790847a2d143077649b8a7609cee0a0c056045a45221b890905bc15a1b1846211a81221ae85f60278a2e0bda02a0c182822de8e4e9018bb205b8e0e010a1160458b4e2ff84023d88f0e0d7834b06381390a0c3060488a2e1a0815a1b1846a7bd84720278d120d2887e2508916050835e0b1851e0a0819606e435f02782f638381d6382434b027815a1b1846a11c8d02344942217a8122177830628b86820bd834a3838e0a0d780620e88b2a075814224a8b110d7c15a0278a2e17a81221a085de508a1120d2c09e1b1846a11c8d02048a27201a82c62caa4160d281428ac8b110d2c09e344814e069895687281b90c1c15a28b86820d2421f08783a61dc415b027815a04885ea0d785de27a83050d7c15a0488d79056ca2e23785ea1aa872e027815a11ca0922978fd1056c57e1aa812217a815a0748761056c12221d809e11c886628b835e05682822b08595056c35e036809e10785ea04881590d7c09e13f84721078d02344892a28b88de80a835e7c38cad0d7c6aa0488a2e237809e17a8a5e4f98ac213f84721078d1224a835e0b1924e06881fd0d7c6aa0488a2e237809e17a93e61cc962e80a83d213f84721078d1224a8d0214b8a4e0bd9c6232b81222ca83a22db80621be835e0f89a7d107c6aa027847213f8a4e28ba02a36e8bca2fc8a522958a5a2d385ce0b28212330841e30c45cf327884d168c5a26ba9e0a1f89e15168c5a26b987e678345a31f78a65164c72650f9441147c51e21f924d163c6e2341458b39c873915ada9210f9a4d027ceba1ae809e0d045474c195990d1c37208f93b64f3915e1c3409f06382f6027821e3ae85ea52186763a48eae52983a618391223fca47620c84e214d409f027814e3c28eba57586ba0bd85ea1f483461c895da17684510d1ceba089e00e1ae409f3ae86ba02783460ba829690b9f8e8038c8618682250d1ceba3ab8249027c34628b8eba1b186ba04882f61958e92151a01a596a00e1b2861a36a835a08a809e532951e55895ce17695d1027c9f215a876623996ca34d809e2f895b646295c515acfe23f99f862f896ca55a95260a2868a1bc454780682490d1ceba0d14537063947d115c4563fa87650e4c1ca07683910eec07e3bb83b90c2c1a60c244330908431099c3721c3425f099825d050c18e05045270a8829639b42bb86689a5016c2ba01644477cc86b110cc3725724397063821e24e419b10c844a110842e77f9d3e0bd8da2792839601a856a0664397112844277f81220e5443310c9be61119bb236882f60488396163856a38344ef07092cd119cb9a0d58ebe283445306394cd105cc263238c6e22c43b722a84c25ce43677469a8e1f89d1d0d7d9524e79c89092c37609243373aba4690c2de1e0c287a10cace4637e8c290c8c5ee139430b0a5830728b85ee2cc8d260b3428719f84e5095ca26095418b0dd8189095cdda8548bd9092d2ca06292cd08dd30206292fd066ddba1519c6905bdcfa70f8546750414305092cd056e11217741330dc8235032c7e242990ae3ff8efa232813203240c316180c104bc686196978d031d42e3ac90028e280c60cb99e617c40c7031942e3ac92360d78729031c24a05680c64958b063ac8d92287814e488a38a13b819a05b90021ed83661219c061df812d092c79a095416f063816d056c18e05680c628788de06fe38a4b2415b364815a3958ca2326868613985262f68bb645a415b031a38a19992b1031c0c6056868650b84e5056c0c60638d924008eb2287925609583660698b0606f9222056819a092875e70741bf031818e2be864617b85cd031c18e36490023ac8a1e49582560d98b0605380c62be959e1bc95b25739b3e2a681be0a1424b2be9b3d031c18e36490023ac8a1e49582560d981a62c1814e0319222056819a1bf9c05031d0020959256031824a0638d923ac8a1e0d98b06053957a55f957255d81be1df828745b9d51092d002199818e4958b063ac8d92287814e09580c60d9916e09284ea0db8352754916267987124f242574958eb23648ab21688c12477424b5b69516546951254781be75442370639271062caee39487a217a85ee1b3818e4ab813e18391223fc86e6305a475050c142063818a0dc9271062c236050818e0d584ee0629f324ab418b063818a4b2813e195860e1b991223fc8c16) (ReplayFast.packedGroup 6 0xa80467049d5e6ea81b2127806612e404700a80526b580460bd9d5d011c02a01480660119f1a72e85021169d0e12a802a6ea806633d839212e404700a80526b59baa011806677a83de72e88a269891860239d0e2c99dbe768863e73d837e302811689c84b24c8840647c9c5602a8dae3d6405300a806666899a6034802a6ea80ae0408066140845a74381167779cba2b78f623c3802a5de9c5601481da8a3410300a8066018a23e02180fa28a99a26699d5e1db8b0a0a4924672e83da0e29de902bc02a6ea8066018a23e02180fa28a99a2669881a1fe9dea02b9d5e0f69cba0f397fd02bc02a01999a266985021169d0e04580ae034da6204097fd02bc02a01985021169d0e021806203e880677487d672e8ade44f977a3d69dfa23a9c55028c066140408f15783e9019c02a06880660239ad607c9dd202880ae77787de68a88266ea8862063958d02bc02a07c9dd20239ad6069895225382b22689dea33e8cca1f88b5e7579df60f8968689a848e42b40a300a81f2774808e6b580660259c1202889520ac89a277a8cfa33280d275740a30198096023820e00a808e6b581f27749dde1f780660259c1202881a613584fe02b8e9233c8cce77a882677d88da22a852a5cd84c611540af00a808e6b581f27749dde1f780660259c1206989a20d092162bb82767159baa218810e24480ae41041f300a808e01981a209881f277a8b760bf9a2a33c80160d087b10bfdf1a0814263068a1b507cc02a2f3806607c9c1264f909234141f302381524248205023c06602381f213f83ca2c98d9d07cc02a0199d5e2b8874e1709dbd019c02a0689cba0c19ad607c9dd288082fe88b8d0677a9d5e0f68b9e01981a61db9ece7bd8d1683b80f20378b16704a2420478b0a7a482620da83390bfc02a07c909277441f300a9cba0c19ad60d69dea07c84fe07b81fa6ea9c1277791fe0bf8b3271541f300a9dea0c19ad6757835e70481f26ea876e1639dde06384d10d7cb5e104435b00a82b272e83066b581a26ea802a9029dde2188dce0d091b200a913e16091b677e430700a81a20d683061f5835e7b39dd10d7c02a06985be1f79dea0ac9ddd0d6c02a013804a77486b6715430700a81a60c19dea16f867a7748b5a7bd858677e434300a90ea268430700a8dce8e289a10acc02a2548cee26840d30349df5068c30606882b10c1d2560e789423c7899d068c02a0e7925629183060689dea8858abe0cae43226941a300a839e0c184fe757876e291894249581a62f38d060689c123df8c3e72e41a3021811e06889a62488bd50c1c02a13f9d5e6ea8942777925626881a66b5a14e01182f60c19dea34187e664f9cba13283ba122859a1629dbd0c1c02a0bd8cbe7c69df672e849249d87350bdc02a0f583e272e9f1a77a42b336a8942267428306380c613b426f00a818e1979dd60fc96d9090c02a3748605060c5ea1f4417700a86a505bc02a38f8ac9056c02a35e876e2de8be630085e6157814e1cb83fe6d9414f00a8bae18f82ea1ce41230489d3e1139b75048c43610e9be5017c05e05d409f0f7875901bd0822b4403b306998d00cc4aa1c1402b00a8482027812200c832e048802a17c403300c812200a815a284803a1ae9662356806e672802a09b812200a815a284803a1ae9662356806e00ca19a2b08526258809e2578aea0618b3a436403b00c9f3205b809e00c815a16786c611c814e3bc803a063802a1e8823e43881860d195d656f95225598866151416f0278032056859e1b182ea00a814e0c989ea1e884fe027812207fa40a44f877500ec15a00c803a1b186ba060816d00ed0ee2af8a122578aea048809e167966235686b21498c7a37d8bea00e883e6c38bba06d418313f84720ba895e2ba809e2af89420608c1e1c7416f053802a1e8415b053815a00a80320638ef20a082b20dc802a05387a200a812217c816e06384460bd8242048809e053847221d886656b959a234965e56f42b306393d63a793dd0a0cad6572415b00a814e0a08122063827a027815a0dc838254894ce05b84e2713415b048802a17c814e048818e00a93d64f48a8a15d827a0564283048818e00a827a05382824f593d215d8a8a048802a17c815b0bd865600c818e00a93ae05393d61e8809e7cc869605b880a4ed847247d84e23fb9d7642185b22b38e0a2388dc605642830bd814e10c40b302c876d091c14e2ae8329089c19a1b742231698756113843a6da4177284880105bc02a0d086b213f817500cc48200ac5ea00c802a0489efe007a165056c4fe344403300a803228b812212b9e46053837a0b341430728ca500cc15a17d8a2e04881420d68032069802a37185ea05b9ef62e3839a5c196ce11880160f082262db873a1368222091839611c809e05382822f4835e734428369d847e0f89cc9091c472027814e3bc8305088c396088422700a96ce5c18db6027821d088da7271f83e271b421f8ea81fe8ac87e905bc12212b8029056c0321ae41437918029)))) (q (q (q (ReplayFast.packedGroup 6 0x6381c64f08eae00885f62bb917a27880a22a883ca059816a09b412f179802102ac12e12180aa06395a20dd80c62d5412f02a818e56880c62d5812e0d583f212f412f04b818e567957219980aa56880c62d583720d593c612f85ee0a585ea28b805223384e654495561a483aa075c50a4bb81d504bc0aa06395a203181762d58ea604b84be807a1d654495560dc93c617b89fa01483aa101412f02a818e56880c68d240ab02a812e7dc8b5504bc3723a7812e02a8e5206395724f186da3ae85ee139810317a810104bc0aa7dc843502ac2d202a84363b1a1da155812e27042d309f817504bc5ea17b85c902ac18e02a84e6567957210e93c604b85ea28f85c904bc18e55c812e3948b560d584be17a82d2555443b063857a10e40ab17b80a910ed5960dc8a3e2d540ab15580a910dc18e10d959e2d580aa139802256895120d584be7cc9556176805102acb5606380a910dc18e2d583ce56380aa0638022568951218489de0dd84860d5965e12f441f24a8eba13f8652107a0110fcc18e0dca01a4f142730ea812102ac5ee3994053014922a063805211483764a783724eb85ea17b94b210d94d609c8d8a26d86ee35480aa53186120be94c24488daa3fc84de8b140ab063805211483764a783724eb82967e389b610d8d525968c6629e80aa79b84fe33383f110dc18e01484522e581c717b8021014c18e7dc80c610e80aa53494d63a68052531925640094c252f81c626d405353494d63a6843a10d80524a792563b1900224994c204e88fe52f4053069805110ec0c610e8352014443b03194d653494767cc8272183911a40d9476495805240094c252f836e4eb939a46481520c394c510dc0aa063866653444033358cda027432f1f883910b2c35e21b81d90b0dabe06b429f11982630639e5d087e38a0a0409f0da81161f78139008ceae48d971e23d809e0a78d920088dda1a08cb216c85f21ab863210e8401008c02206980c63ab8dc6087847a05982620a788de0cb971e32888f63648ae60b085f204882ca04585be7bd8369008c0c63ab821e02784a2008421f0a788de031864648889a60a788de0278eae19192223718d920319e1e5b8913e087409f0a78eae36480c63008dda02792221098641027c29e23784e63ab8d923008dda304832e2b985f20b082b648d86ca5c78cba3348ca223d84d6031a3fa1918436059826211e813a000812206387662158cb619a8fe643e809e0dd873e04582ca13e432f03185ea0cb429f0318a2e3ab855226942934808ca23268bd9019dac276b9db26e39ca676d886e01940a3197865a028410317d865a1cb810109cc18e52d40d30a7829214c40cf112844e254802233b82722539ece0d280ce283818e56387e206b90e20d58c562e640cf214886a120a1b603480ce000406701f8065123dd726a987e275b448b6d5844e735432f0cb89a5120c86e113844a0d2447f6cc844e708424f0669b8900ac02a093422700a822502cc02a02c40c300a80c111ec02a260447700a8591088c02a088447300a869911ac02a25b446300a8a85115c02a47b444700a8561110c02a2ea43f300a83f110ec02a19c427300a827110dc02a25d443300a8aad041c02a041402300a8021107c02a229416700a8165104c02a406440700a92d1035c02a035440300a84750fac02a51343e700aa40d0f8c02a1db43db00a97090f5c02a46043d300a8d190f3c02a80143cb00aa2790eec02a63d43a700a8d390e6c02a86e439700a9f690e4c02a6e9438b00a9cc10e0c02a390437b00a9b9d0dac02a775435f00a9ac90d6c02a740434b00a9d510d0c02a38f433b00a8e450c4c02a702430700a9de10bfc02a78042f700a9d4d0acc02a717427700a9a65098c02a66e423700a9d59083c02a6b741f300a9cb1076c02a69141d700a9ca106cc02a6de41af00a9aa1068c02a18f418b00a9d09051c02a6a2414300a9bb104ec02a779412300a9cc5045c02a6b8410f00a9d69040c02a77140d300a80d21e39ba1034c44e23040cf76284426f340af00a81225ac40ab06394b9028caa2139408f430869d019c3de033405700a8dc63738e3d014c18e07094d5011c02a6d4843e71c400300080c60008046019818e13b400300a800277d89a20149dbe39c80460198056757808e028932a4cc818a4cb40a31388236198408f00a8eba268405700a800277d8cce268405300a800277d874e3339d5d011c02a0118052757404700a800277d8cd200a9baa0769ddd000c02a0119dde6ea81da000404700a80467578002014c1d66ea40030008066329404701180a2116404700a9d0e00a80466b5802a00080660509ba9011c02a000806601885026ea8052704818e0114053178818e4a783762518451011c02a0459f1e06b8f623c3813a0518056214a22e774400300a806601485020119c121169d0e7c78f623c39baa04381ae02380020d2408f00a805201980467049baa06b85021169d0e12d9f1e3d88f1604381720c482827874053) (ReplayFast.packedGroup 6 0x1c46e1169b6e6f58c0603d9ef66f180066cd800a0049a5601881fa0e89bca2c9885e7c99b5a0929089004c45a6db80066cd811a03d9ef66f1876a0df846e6f5839201e804e0079b92180a44e3d68f5e0048fd60859b467919bde38885421a7401f0019b3601e800a069845a6db811a03d846e6f58c060e48506012808e0079b5a85983a2129908a6f78b2e3d8854a3c59bba05c85b20c59bb5012c0f6139401f01a9b4600783921529bde7bf86c216c839a0f48dbe35a400b1169b6e0019b36046846e6f580f67bd9bc62d9876a301837e0e481020129b5a02584a6020908a3d68f427ad800a69582d6013801e01a80126d18232152853e1e19bde6e480ba7bf859a0eb400b0129b5a02580f60e4985e00b806212b9bde150854a6e49b4608682c60178091001c0f67bd81560129b5a11b9bd66f18b660e4845a6db84e60019bca33e8cd26f89bda8968ba212a90b67ba9eda7ac800a0ef83fa166850a17d81d26e4400703d9ef6055846e6f59bc62d9845a6db8c062178c4642d90be7ac9eb62169a56018808601d80fa91387d60018781055c1f607b9bca2099a56042c79602a40f703d9b5a13f804903dc53a13f809713983861169b6e11b9bd630181e669580760ad908a9139b36042808638ca2a901dc45a0a49b6d012c5020e4826e6db846e6f5804a6ed85fe0bd8f5e3f580766e4808e0b6869e0e18e123888d2e0f49bdd023db920e4853a0239bde1529b4616da2722cb9bb9023c53a46785b68e340776f59b6e0e49bb617f850609e81a234b854214f9bde7919b45012c50209b9b6e11b9bd6301839204080766e48602023804a6f78f5a7918af69139b46042815614f9b361398096064838625f407714080f614e83860b6404b3e5837e30183920239bde7919b4614f821614385161668b1e8ad97fe0f09a566cd8076012811a004427b0e4860214e82f63d78fd609e42f78e9a27e6f6993e6cd42db140839209b9b6e11b9bd64679bde3888b620b69bb617f869e3f68ee679942db1409f121748bbe5ff9bda1d29b35079c2d6140839209b9b6e11b9bd607982b6180855e6e441e7140826e6db8392040855e6e486020fe9bda33481e66f242d7140839209b9b6e11b9bd60e8a1662cb8b526f78e221399e66152854242d9bba6e49eda7ac85b616685b26d683f66ed42b73d78fd60e4853a09ec27a1a742930e485f61809b9215b919e6d19bde157828315284e5092cc060e480623d98ee609284ae0e89bde2d49af9092c392092827b38885866f7424b14e8f5e3f58f663b98c060e48c4a1a78b621809bde15c9b9104fc7be02a41030a0827a06392c609284ba09e818e0f587b604083ce4ae8eba4b3813e4b186124af847202a83ca0c78f524539e2a34a8dd60d084de2aa410309e818e4b3813e13e86da3c084e63ae81021e8427b07187a1095ca1a02a408f1508b62388808e31042430639495052cbfa3ab92023648a2616b8292359814a095419f06393c9041c18e57140d300a82221d187da1f9856a6bf40c33418d320f840b33c78285019ca26922400f257800e7b24057059845500cc0320159f721e8405713f86520f880323ae83423558d3e2a883a6090805617c80c202c8d020418d6a10585ba171839500cc27a1948aa23ae8342355819e01980320159ef6256a3122fa8bc202c826e3348c31019c6522a88eba12b834100cc0aa28b82b63ae86520d08d562a8802213983da0e98db601585ea7bd83a2030801e4e7856600c80d20fa40330638c16014880a1cb85a21238066334826e32a836602e9af66bc9a4a6b9803269f40d322e8eba1948d6a29483423558d3e32383ce28b8aa200883a603483961ce829627b84161f28f45034de4e034427b3ae86520d08d562a884fe1079e460e884ae00782d64fe40d303482cd09cc0f202a426f1408459099c82602a41d70639579067ca5629d833905ac92e02a413b1158ce200a413309987d104bc1660da40a306380aa0288e1248881d604c8ca2014826e04b8666071879104bcea23ab80c606381c604b819e42e827a13888f205a8cd204e426f0148eae0318ab6548816604b83c609c956504cceae075922204c80c60288e1206380aa4b0826e2ad9522559816607193d601483aa02f81228ad811509bceae0088d9206380aa3a88a9209e88f2884826e41e86661a3902211184fe2fd9576340878a20d8c360b6887109ec18e07185d509bca923a8989a37f8dde0cd86ca3aba21241e908e43e8ff238a8c361d984d62ed8d01075d65604c419f0638e5d05ac2f639c810d04cc16a07180c606381324b1416b031818e0dd836e07193d5028c0a206380c65758176031a01e31a818e8759566548816a06795ca3a98dee02a81d635783820149e6a2b183aa56b83ca1df9cd1075c18e57284e609e86d619682b105ae1d63a980c628b829617b81761398052233865a09c40a306383720dd80a24f692ca8068a2e0a585ee17a95861a4885623384e619181d655a40a30dca01e)) (q (ReplayFast.packedGroup 6 0x2a413b2fe80a904bc81202a411b20380a9038c0e202a40ef03b80a9045c7c602a410f28980a9042c18e55d40fb06393c103dc18e55740f306395b5037c18e4f740d30639589033c18e46a40cb06391ad028c0b20289fce21240bf25180a902ccde202bc07e01540a323ba1f9027c032015409b01c8b9283ba1fe0209ef5025c20604040930638345023c24e06689b203d407f7dc803101eda961f687e66a4406374c9d2e1f79a99011c82602a806201e80466ab407b1f687e66aa406320980aa7619ab21f79d7d015c18e01595d601893da0db81bd018c05657580620318289018d52601f95861b480620408056575875209f808e1bca22233f8079023c05646495d501fc056575807e46486f101fc062040835219d9f3255aa01a0a28d8a01595d609f95260be866e01ed11a56c903624b836202a4063018805603195d5018c05657581a60708289015c376040835619d839e0d586760dc93da0dd81020008c661bc95b201580a20a2861254940570dc93da0dd8102000a19500cc0320188eba0158d5e05d823a02b40633ae8056357817619480621c680d5018c6520008501015c0563ae834219485020158eba0d0865205d80d63c08719015ceba0d0865205d80020358eba0d08c5e3138dc2194404f0699e1d00eca2a02a4023008814a02840070639485000c4fe000803a3398cf233e909200180560138f1e349404f3b18039001c002013803a3338cfa13f8c2e001801e07b88d62288ce6424a32a00080f28e280aa1468062098807720e8b99018c3120c184c207c400722884fe424803a33e8cf23338ce600081a6001848a01881ee11fa38a01e844e01d9bd101ede3a01dc4c2146406320980aa018844e01f9e35001d09200e8cfa33c800200180aa20980f2013400722884fe30b803a33990928ca8cfa33c8cce01d80061139e3e78b807a736886207b88d60ed9c2501dc7d613f823a30b803a33990928ca8cfa33380021f987da01d81ee36788d62ca8b8e1068c7e09aa38a3ae8aca0a7407f3ad9e2501edb161f79e2d01dda4e1139afd01acd165d54063001806269485be6f040631e587da693403b01884fe8e2803a000873a02680b210c40638e28002012c1c6269403b8e285ea00089a500dc18e175402f0d190e1000c4fe0008d260a1801d000c586012800207b81f600e839e00b84fe345831a02a806200d815a03440372ba8c2e353863600d40633c9a38a05ba38a3ae8db22b2404b1578002179888e07b81f613f8d16337882602880aa2e1a2323398cba5ff81b605383fe1cb85a1000c00233a87c1000c4fe161806a07e8d9e0188d422ca8002002805a012961901ac4fe007820233e8cf60d08a625b9998d000c4fe3458016000403b2cc84fd000c0260aa841a00e83261048a62007800202580de033809208887da02a405720980d202a404b27989ca3458d42207404775e87e27614043063955100ac18e546401f345802a0108cea337801d010cd16010801e00a804a3458042007802a3348cfa000808e015816601e807604b847a05081220bf80ca1ff4043000808e0158d1600a8b7a1408b82069804201a8cf633c8046059812e050809e04882b228d807e4038efe2bf4047011802a33c8cf61408d168ca8b7a2e0801a00080561c59192014921609180be85c80a902fc0be067890230e83ba1bc404700a80563458002024804614081a60008b6633d8cf208880ae21781662bb90d5011c002023804601580ce0f78051024c37a10f8359023c02a2288502023809602440cf062843e0e440972548cfa05980ad024cd16352801d023c02a3458d4a0234057015802a337802a0158d16023ccea007405700a8056345808e33e801d023ccf200a405700a800234582ca0d7811605987160158b7a1408b8257a806a46c827625c842608340570458166345802a007804b254850100ac09600a80020248d1604380aa042804a05982268ca80ce33b832e0de404b0428952025402b042810e61e810e02a802a03e847601280561f8808d043c10a2538095042c212025408f076842e05140570de842e0d6402b03e8096023810a253805625480aa0599ece00a410b0818d32343408f03e8096338808d03ec096336821103dc19a043409704080f6078809604040f713c81ad015c8863368ce201540c324c80a9015c932495805602a404b06b804a08d409707281b1024c1ae11281d9023c20636980c1020c586226407b059847a04583de04840773458055017c1fe06e8101016c296002404f8e289a5012c7e20d2402b1008139007c82600a80a9004c94e02a400b6728cc5001c00634585020e49bc60029b6e0049a565bd92d65fa81fa3498b8e6f584426f7885e3889bde6f1839200785826d1401f08a830225c95b226591b1004c0060e480120bb8d6e6d182826f7401315780126f580063459bc66e485821619b460169bdd004c00a0779b6d002c3920018d160fb87464b59a560029bca2098109002c0060e483ee33a8745) (ReplayFast.packedGroup 6 0x3821e1af400f00182d2003800a070801e29081d22838f0a006805637887f2004401b0708031004c00200481a1003c1c202781c22698006070863a3c282d201485ea0a387d1001c00a2bb800601d800a0018aee073800a00880060038a0203c8aee05d8296010833200686ca37a88ae211402300280060038a0203c8aee054802605e817e21186ee32480a2444911a4478be240d90860738296008825e04f88f27d3402300282962bb817690691b288489f2067813e08a897a1de8021009c00a0018e05003c00a0018aee007818601d4007003822e00380260628aee05d80020d589a60138ad241d9f862bb8005009c00e0098356090401f000818a068400f2ba80262a38aee05d8002003818605f802a03280ce04186ee00b859a04282ae37a803623e89fe2b4a19e41d907a35f8d823618fc67e190fa00c80a20158c8a1998d728d78c362d883e242783ee0078f9e185860a2cd82de26f85122e98d3607240370008012040819e00d402f009800e061810600a86ee0008aee05d80f600b8012040819e024402f3628aee23e89fe281809d003c00a0098aee00081a20628012041800e03da03e362829600b400f00081a2062802a2bb81760048ad241d9f8641f8f7a27f805e02988e2672800e0aba1460c989aa29781ea1fb81ca1de8a1217988c6638402700e8372009403b2bb81760008046054803a004804f0678101011caee05d80020108ad241d9f86011400700c85ea015860e00140472bb805e03980da01680320d580561dc860e17a8005010c002004810d00ec06e0c3402706f8612037402304e81b5002c0660028045005c01601a401f17da411006d98e010400f7fe8041002c01e03080660038c7601480ba245800a2e3838e01f805613d801a33e803a11a401b0f8802201e400b019800e31d800a156801e4958816582804d003c0c2245801e495881601380660028c72156960a205804e0a5800e009801a0698071003c8160138296003807328b8c5101ac01a0654067495830a007c19a000801d018c08605ea19a00f401f49580463458062225a3821178096369801d018c176035808e0188da602540633508069011cc72019401f007804610a806101ac45e3444067002889500ec086069402f05d802e0738a423c285221af4023047800f0218195002def617b800a0268b9201c811200389a6179802205b8052269802205d805604c860e4458f4a00e83720d38f0900ec13205d81b200b81be02a84e2246400f002a0ee2ac8081002c0722e4800a0488039002c5ee269800a116806a01c800e30682e605ea365003c06a002846e0348072022849a01c8b92003a2723898066910803e27b815604540d301c89ea02280d205f8e31034c07227a808a2718b92222813603e8145022c02606b400b17b89a601a800a12680722e4800e01980e2034817a3068089034c1a201780d2051408b003849a01c8b92019808a06b8e31022c08a05f805d038c9a627a8c6e3648d9a31683e22cea03e0ae817e2c2406b17b881500ec0fa05a400b038845a002855e118400b002825a01a849a003a03a00e40e3002825a003849a01a803a0bc840a0ec83e100ecb9201c803a00f829a31480fa038400b03b800903ec1d6055400b01a8072003818e1089256000819a0f8840e10280fe03e81920218742050812e046890e34189a61c882a20028b122da419300081b903ec18e000819a03e80ff01c8b9205580fe00e81d503fc10202180fd063c06a12680722e4800e0638146220887a06481562a082ea0ca41d78f3a2727ed418f00081a101ac06a0308b9201c8496055407b0b09ab5018c26601e806100bc18e00b41d30638891073c18e43841cb06395b906fc18e4ed41b306393d5052c18e5744127063951d02ac13a05280a9048c256282815500ec03a285815503bd25620540e303b80e200f410b7cc804103ec19e0518101034c08a03f406b049806a31c40a305da36e02740430288c6a0dc8041028c0a203181c203440a30db804306f8c6a01080c6034404303e81be31a91920759256042812217a804202881b106fc0fa0dd812106ec19a0404123087812106dc01209941b3063950d048c12217a8041002c18600241af05e800904fc03a06782cd048c07e31a8122191837217b80f9048c18e048813e0f581c601580d217b8d2e01485da543413f03e837231a412331a86a2063957e1668c6a05d813e0dc80fa0a58a2e54388ce01483aa0488ea617b8dbe0158d2e34d838904fc18e55f8c6a034837203e803201585aa17b8d2d043c19e02540ab043813e02a41a70698251065c1a606541030848101068c20a0404147051810103ac0ea04040130048101067c272040419b2508101064c93e040418b24a810105fc17e0404187061810105ec17a04040db0368101039c0e60404003000810105ccaa6073416f063823d059c2e20a9415b56a8021055c7d61eb414f1f587a502ac82e02a414b24780a9051c93602a40eb03a80a9050c7f6))) (ReplayFast.packedGroup 4 0x280022058322006801200286be00c805600586ee00084ea00186861d98fe27e1800d002c00a3b1a1da155a45e02f919200580b2238801e0728a227d1805617a80f616a8321007c00600087ba1ba400b0008352464801600481061dc81624398a3e02f814a00280f22a6833e27d877e02980b606a897a35880dd005c00a21180020068f0a464802a23b88363b180060db835287681be14d8126917a00a32580be0158152005830e1df814e40a81720da40130718011006c3760004013031881600040070b481764648e9200080c604180060378012054815e3258771004c00a004817603182d203c8002464810623b88363a4830e006a1da052401b40a877e27d812a02b401305d80c60b480060378e9202fa45d001c36e000c006000821e012400705680030878002146800608786be004805200c805617b84e61768181004c21e00089a5003c60e060400300280060878a0e1af800e05480020618a423c288361bb8c9202891164468f2e40d898e22d88be0c388e226b899a0618a421af8f0a32486ee05f817a0548102029819e03a81b2014806200f84e213382be0fb822a05983e5003c006)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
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
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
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
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1958:=zu 37 0 [39,45,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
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
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2552:=zu 49 1 [48,51,17] (by decide)
  have Z2555:=zu 49 1 [48,53,17] (by decide)
  have Z2557:=zu 49 1 [48,57,17] (by decide)
  have Z2558:=zu 49 1 [48,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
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
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  intro h16 h32 h70 h78 h82 h84 h87 h92 h96 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u18 := (R u82 (m.sepC 17 (by decide)) 82)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u81 := (R u113 (R u82 (R u65 (zu 16 1 [17,0,48] (by decide)) 65) 82) 113)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27567 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 33 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1067,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1067,Z1067⟩,⟨Z1875,(zp false [3,24] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z192 u84 84),(zb 61 2 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z2064,(zp false [18,53] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨(R u120 Z2888 120),(zp false [20,29,33] [] 0 0 (by decide)),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R (zp true [22,61] [32] 0 0 (by decide)) u87 87),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1471,(zp true [14,21,61] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.1.2.2.1.2,(zp false [39,51] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [29,54,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1587,(zp true [21,41,62] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R Z2484 u80 80),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 39 1 (by decide)),Z35,Z35⟩,⟨Z1109,(zp true [11,28,41] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨bk109.1.1.2.1.2,(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2756 u56 56),(zp false [9,23,29] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z270,(zp true [7,37] [32] 0 1 (by decide)),Z270,Z270⟩,⟨Z1314,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨(R u120 Z2091 120),(zp false [20,57] [40] 1 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u124 Z2975 124),(zp false [20,57,63] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z475,(zp true [37,38] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1514,(zp true [14,41,47] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3207,(zp false [51,53,63] [] 0 0 (by decide)),Z3207,Z3207⟩⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(zp true [7,25,38] [] 0 0 (by decide)),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,⟨(R u32 Z1627 32),(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1151,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z1980,(zp false [6,30] [46] 0 1 (by decide)),Z1980,Z1980⟩,⟨Z2787,(zp false [18,23,24] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z333,(zp true [11,61] [32] 0 1 (by decide)),Z333,Z333⟩,⟨(R u92 (R u82 Z1347 82) 92),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R u92 (R u82 Z1347 82) 92),(R u92 (R u82 Z1347 82) 92)⟩,⟨Z2201,(zp false [24,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk43.2.2.2.1.1,(zp false [23,33,63] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R Z510 u78 78),(zp true [7,11,37] [] 0 0 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u32 Z1531 32),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u109 Z2328 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,37,61] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1754,(zp true [26,41,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Z162,(zb 53 3 (by decide)),Z162,Z162⟩,⟨Z1167,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z1167,Z1167⟩,⟨Z2025,(zp false [9,33] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R u120 Z2872 120),(zp false [18,29,57] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z360,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z360,Z360⟩,⟨(R u92 Z1391 92),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [29,63] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u124 Z3092 124),(zp false [29,30,54] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1570 u78 78),(zp true [21,25,47] [] 0 0 (by decide)),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,24,30] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(R u120 (zu 63 1 [61,55,47] (by decide)) 120)⟩,⟨⟨(R (R (R Z983 u81 81) u84 84) u87 87),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨bk107.1.1.2.2.1.2,(zp true [37,47,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 35 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1089 u81 81) u87 87),(zp true [11,21,47] [] 0 0 (by decide)),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1879,(zp false [3,33] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 62 1 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1278,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1278,Z1278⟩,⟨(R Z2075 u56 56),(zp false [18,57] [46] 0 1 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 Z2892 120),(zp false [20,29,54] [] 0 0 (by decide)),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(zp true [26,37] [32] 0 1 (by decide)),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1489,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1489,Z1489⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [51,54] [40] 1 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3158,(zp false [30,33,63] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨Z724,(zp true [7,21,47] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1591,(R (zp true [22,25,47] [] 0 0 (by decide)) u87 87),Z1591,Z1591⟩,⟨bk49.1.1.1.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 41 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z1116 u18 18),(zp true [11,35,41] [] 0 0 (by decide)),(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1943,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),Z1943,Z1943⟩,⟨(R u120 Z2763 120),(zp false [9,29,33] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z300,(R (zp true [11,13] [16] 0 0 (by decide)) u78 78),Z300,Z300⟩,⟨(R Z1330 u28 28),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u120 Z2095 120),(zp false [23,30] [40] 1 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2982,(zp false [23,29,33] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨Z484,(zp true [38,41] [32] 0 1 (by decide)),Z484,Z484⟩,⟨Z1518,(R (zp true [19,21,26] [] 0 0 (by decide)) u84 84),Z1518,Z1518⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(zp true [7,25,62] [] 0 0 (by decide)),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u32 (R u16 Z1635 16) 32),(zp true [25,26,47] [] 0 0 (by decide)),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨Z2522,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z2522,Z2522⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 48 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1155,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨(R Z1991 u70 70),(zp false [6,54] [46] 0 1 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2807,(zp false [18,23,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R Z347 u87 87),(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u82 Z1351 82),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2205,(zp false [29,33] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [23,53,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,11,61] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u32 Z1535 32),(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R u82 Z929 82),(zp true [7,38,62] [] 0 0 (by decide)),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1769,(zp true [28,41,47] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (zp false [5,24,51] [] 0 0 (by decide)) u70 70),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨Z166,(m.conC 3 (by decide)),Z166,Z166⟩,⟨Z1173,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z1173,Z1173⟩,⟨Z2044,(zp false [9,54] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R u120 Z2876 120),(zp false [18,33,63] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z366,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),Z366,Z366⟩,⟨Z1397,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk107.1.2.2.1.2.2,(zp false [30,51] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u124 (R u92 Z3097 92) 124),(zp false [29,33,53] [] 0 0 (by decide)),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z618,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z618,Z618⟩,⟨(R u32 Z1574 32),(zp true [21,26,61] [] 0 0 (by decide)),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,29,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 0 1 (by decide))⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1833,(zp true [41,47,61] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R (R Z2649 u56 56) u60 60),(R (zp false [5,39,54] [] 0 0 (by decide)) u70 70),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 37 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R (R Z1094 u81 81) u87 87),(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1885,(zp false [3,53] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,39,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 62 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1286,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1286,Z1286⟩,⟨Z2082,(zp false [20,24] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨bk113.2.2.2.2.2.2,(zp false [20,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [26,62] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1495,(zp true [14,25,47] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk107.2.1.2.2.1.2,(zp false [53,57] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3176,(zp false [30,53,63] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z767,(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),Z767,Z767⟩,⟨Z1614,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z1614,Z1614⟩,⟨(R u49 Z2505 49),(zp false [3,54,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 9 3 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.1.1.2.2 82),(zb 42 2 (by decide)),(R u82 bk65.1.2.1.1.2.2 82),(R u82 bk65.1.2.1.1.2.2 82)⟩,⟨(R u82 Z1126 82),(zp true [11,37,61] [] 0 0 (by decide)),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z1956,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z1956,Z1956⟩,⟨(R u120 Z2772 120),(zp false [9,30,51] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z310,(R (zp true [11,22] [32] 0 0 (by decide)) u87 87),Z310,Z310⟩,⟨(R u92 Z1336 92),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [23,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 Z2986 124),(zp false [23,29,54] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z495,(zp true [41,47] [32] 0 1 (by decide)),Z495,Z495⟩,⟨(R u32 Z1522 32),(R (zp true [19,21,61] [] 0 0 (by decide)) u84 84),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u32 (R u16 Z791 16) 32),(zp true [7,28,47] [] 0 0 (by decide)),(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u32 (R u16 Z1645 16) 32),(zp true [25,37,41] [] 0 0 (by decide)),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 51 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1159,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨(R Z1995 u70 70),(zp false [9,18] [40] 1 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2818 120),(zp false [18,24,29] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1381 u28 28),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk43.1.2.2.2.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [24,29,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1550,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1550,Z1550⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(R u32 (zu 63 0 [61,47,31] (by decide)) 32)⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u84 84),(zp true [7,47,61] [] 0 0 (by decide)),(R (R u82 (R Z933 u81 81) 82) u84 84),(R (R u82 (R Z933 u81 81) 82) u84 84)⟩,⟨Z1778,(zp true [35,37,47] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 25 0 (by decide))⟩⟩,⟨⟨⟨Z176,(zb 57 4 (by decide)),Z176,Z176⟩,⟨(R u32 Z1206 32),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2049,(zp false [18,23] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R u120 Z2880 120),(zp false [20,23,29] [] 0 0 (by decide)),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u16 Z370 16),(zp true [21,37] [32] 0 1 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 Z1442 92),(R (zp true [14,19,21] [] 0 0 (by decide)) u84 84),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [30,63] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [29,39,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,14,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u32 Z1578 32),(zp true [21,35,61] [] 0 0 (by decide)),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,29,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(m.conC 4 (by decide))⟩,⟨⟨Z1008,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z1008,Z1008⟩,⟨Z1853,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z1853,Z1853⟩,⟨(R (R Z2654 u56 56) u60 60),(R (zp false [5,51,63] [] 0 0 (by decide)) u70 70),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,(zb 31 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1099,(zp true [11,25,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1889,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z1889,Z1889⟩,⟨Z2731,(zp false [9,18,33] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z263,(zp true [7,14] [32] 0 1 (by decide)),Z263,Z263⟩,⟨(R Z1304 u81 81),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u120 Z2087 120),(zp false [20,33] [40] 1 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2963,(zp false [20,39,51] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨Z469,(zp true [35,37] [32] 0 1 (by decide)),Z469,Z469⟩,⟨Z1503,(zp true [14,28,47] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk45.1.2.2.2.1,(zp false [57,63] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3200,(zp false [33,54,63] [] 0 0 (by decide)),Z3200,Z3200⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1621 u96 96),(R (zp true [22,35,37] [] 0 0 (by decide)) u87 87),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.1.1.2.1 82),(m.conC 4 (by decide)),(R u82 bk65.1.2.1.1.2.1 82),(R u82 bk65.1.2.1.1.2.1 82)⟩,⟨(R u82 Z1139 82),(zp true [11,47,62] [] 0 0 (by decide)),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1964,(zp false [6,23] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R u120 Z2776 120),(zp false [18,20,29] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z321,(zp true [11,37] [32] 0 1 (by decide)),Z321,Z321⟩,⟨(R u82 Z1342 82),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨Z2175,(zp false [24,29] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2990,(zp false [23,30,51] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1527,(R (zp true [19,25,47] [] 0 0 (by decide)) u84 84),Z1527,Z1527⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(zp true [7,35,61] [] 0 0 (by decide)),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [25,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨Z158,(zb 51 5 (by decide)),Z158,Z158⟩,⟨Z1163,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),Z1163,Z1163⟩,⟨Z2018,(zp false [9,29] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨(R u120 Z2867 120),(zp false [18,29,39] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z356,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z356,Z356⟩,⟨(R u92 Z1387 92),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [29,57] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u124 Z3079 124),(zp false [24,30,51] [] 0 0 (by decide)),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R Z1566 u78 78) u96 96),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨bk109.2.2.1.1.1,(zp false [3,23,51] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(R u124 (zu 63 1 [62,59,47] (by decide)) 124)⟩,⟨⟨Z958,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z1782,(zp true [35,47,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z185,(m.conC 1 (by decide)),Z185,Z185⟩,⟨(R u32 Z1215 32),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2054,(zp false [18,30] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨(R u120 Z2884 120),(zp false [20,24,29] [] 0 0 (by decide)),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨Z386,(R (zp true [22,28] [32] 0 0 (by decide)) u87 87),Z386,Z386⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨bk43.2.1.2.1.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [29,51,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u32 Z1582 32),(zp true [21,38,47] [] 0 0 (by decide)),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u16 Z2455 16),(zp false [3,30,53] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zb 3 1 (by decide))⟩,⟨⟨Z1044,(zp true [11,14,37] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1866,(zp false [3,18] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨(R u124 (R u120 Z2665 120) 124),(zp false [6,18,29] [] 0 0 (by decide)),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,(zb 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 33 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1068,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),Z1068,Z1068⟩,⟨Z1876,(zp false [3,29] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z193 u84 84),(zb 61 4 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1254,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z1254,Z1254⟩,⟨Z2067,(zp false [18,53] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨(R u120 Z2889 120),(zp false [20,29,39] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z402 u70 70),(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1477,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1477,Z1477⟩,⟨bk43.2.1.1.2.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [29,57,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1588,(zp true [21,47,61] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R Z2485 u80 80),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 41 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1110,(zp true [11,28,47] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2757 u56 56),(zp false [9,23,33] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z271,(zp true [7,47] [32] 0 1 (by decide)),Z271,Z271⟩,⟨Z1317,(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),Z1317,Z1317⟩,⟨(R u120 Z2092 120),(zp false [23,24] [40] 1 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u124 Z2976 124),(zp false [23,24,29] [] 0 0 (by decide)),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z478,(zp true [37,47] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1515,(zp true [14,47,61] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3208,(zp false [51,54,63] [] 0 0 (by decide)),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z781 16),(zp true [7,25,41] [] 0 0 (by decide)),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,9,51] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 47 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1152,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z1981,(zp false [6,33] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨Z2801,(zp false [18,23,29] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨Z335,(zp true [11,62] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R u92 (R u82 Z1348 82) 92),(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),(R u92 (R u82 Z1348 82) 92),(R u92 (R u82 Z1348 82) 92)⟩,⟨Z2202,(zp false [24,57] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨bk43.2.2.2.2.2.2,(zp false [23,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R Z511 u78 78),(zp true [7,11,38] [] 0 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u32 Z1532 32),(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2329,(zp false [3,20,23] [] 0 0 (by decide)),Z2329,Z2329⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u82 Z926 82),(zp true [7,37,62] [] 0 0 (by decide)),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1755,(zp true [26,47,61] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨(R u113 (R u82 Z2555 82) 113),(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨Z163,(zb 53 4 (by decide)),Z163,Z163⟩,⟨Z1168,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1168,Z1168⟩,⟨Z2032,(zp false [9,39] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u120 Z2873 120),(zp false [18,29,63] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [13,61] [32] 0 0 (by decide)) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u92 Z1392 92),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk107.2.1.1.1.1,(zp false [30,33] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [29,30,63] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1571 u78 78) u96 96),(zp true [21,25,61] [] 0 0 (by decide)),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨bk109.2.1.2.1.2,(zp false [3,24,39] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(R u124 (R u120 (zu 63 1 [59,55,47] (by decide)) 120) 124)⟩,⟨⟨(R (R (R Z984 u81 81) u84 84) u87 87),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨bk107.1.1.2.2.1.1,(zp true [37,61,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 35 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R Z1090 u81 81) u87 87),(zp true [11,21,61] [] 0 0 (by decide)),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1881,(zp false [3,39] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 62 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1279,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),Z1279,Z1279⟩,⟨(R u120 Z2078 120),(zp false [18,63] [40] 1 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨bk49.2.2.2.1.1,(zp false [20,29,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,38] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1490,(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),Z1490,Z1490⟩,⟨bk107.2.1.2.1.1,(zp false [51,57] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3169,(zp false [30,39,51] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z732 16),(zp true [7,21,61] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1592,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1592,Z1592⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 6 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 41 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1121 u18 18),(zp true [11,35,47] [] 0 0 (by decide)),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1947,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),Z1947,Z1947⟩,⟨(R u120 Z2764 120),(zp false [9,29,53] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z303,(R (zp true [11,13] [32] 0 0 (by decide)) u78 78),Z303,Z303⟩,⟨(R (R Z1333 u18 18) u28 28),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R (R Z1333 u18 18) u28 28),(R (R Z1333 u18 18) u28 28)⟩,⟨Z2097,(zp false [23,30] [46] 0 1 (by decide)),Z2097,Z2097⟩,⟨(R u124 Z2983 124),(zp false [23,29,39] [] 0 0 (by decide)),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z485,(zp true [38,47] [32] 0 1 (by decide)),Z485,Z485⟩,⟨Z1519,(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),Z1519,Z1519⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,5,51] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(zp true [7,26,41] [] 0 0 (by decide)),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 (R u16 Z1639 16) 32),(zp true [25,28,37] [] 0 0 (by decide)),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,18,39] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1156,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨(R Z1992 u70 70),(zp false [6,57] [40] 1 0 (by decide)),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2810 u56 56),(zp false [18,23,53] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u82 Z1353 82),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2206,(zp false [29,33] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [23,57,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,11,62] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1536,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),Z1536,Z1536⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zu 63 0 [62,61,47] (by decide))⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u84 84),(zp true [7,41,47] [] 0 0 (by decide)),(R (R u82 (R Z930 u81 81) 82) u84 84),(R (R u82 (R Z930 u81 81) 82) u84 84)⟩,⟨Z1771,(zp true [28,41,61] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨Z2575,(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),Z2575,Z2575⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨Z167,(zb 54 5 (by decide)),Z167,Z167⟩,⟨Z1201,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1201,Z1201⟩,⟨Z2046,(zp false [9,57] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨(R u120 Z2877 120),(zp false [18,39,53] [] 0 0 (by decide)),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u16 Z367 16),(zp true [14,38] [32] 0 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1403,(R (zp true [13,47,61] [] 0 0 (by decide)) u78 78),Z1403,Z1403⟩,⟨bk107.1.2.2.1.1,(zp false [30,53] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [29,33,63] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,14,25] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u32 Z1575 32),(zp true [21,28,47] [] 0 0 (by decide)),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(m.conC 1 (by decide))⟩,⟨⟨Z995,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1837,(zp true [41,47,62] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R (R Z2650 u56 56) u60 60),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,(zb 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 37 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1095,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z1095,Z1095⟩,⟨Z1886,(zp false [3,54] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,51,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1287,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u87 87),Z1287,Z1287⟩,⟨(R u120 Z2083 120),(zp false [20,29] [40] 1 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2942,(zp false [20,30,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z455,(zp true [28,37] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1497,(zp true [14,26,28] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [53,63] [40] 1 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3181,(zp false [33,39,53] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1617,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1617,Z1617⟩,⟨bk113.1.1.1.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 9 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 44 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u82 Z1128 82),(zp true [11,38,47] [] 0 0 (by decide)),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1958,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z1958,Z1958⟩,⟨(R u120 Z2773 120),(zp false [9,33,63] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z316,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),Z316,Z316⟩,⟨(R u92 Z1337 92),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [23,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 Z2987 124),(zp false [23,29,57] [] 0 0 (by decide)),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z500,(zp true [47,61] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R u32 Z1523 32),(R (zp true [19,21,62] [] 0 0 (by decide)) u84 84),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨bk109.2.1.1.1.2,(zp false [3,9,29] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u16 Z792 16),(zp true [7,35,37] [] 0 0 (by decide)),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u32 (R Z1647 u28 28) 32),(zp true [25,37,47] [] 0 0 (by decide)),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 51 1 (by decide)),Z141,Z141⟩,⟨Z1160,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z1996,(zp false [9,20] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u120 Z2819 120),(zp false [18,24,30] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z353,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z353,Z353⟩,⟨(R Z1382 u28 28),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk43.1.2.2.1.1,(zp false [29,53] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [24,29,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1552,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1552,Z1552⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R u124 (zu 63 1 [62,61,59] (by decide)) 124)⟩,⟨⟨(R u82 (R Z934 u81 81) 82),(zp true [7,47,62] [] 0 0 (by decide)),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1779,(zp true [35,37,61] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨Z178,(m.conC 2 (by decide)),Z178,Z178⟩,⟨Z1207,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z2050,(zp false [18,24] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R u120 Z2881 120),(zp false [20,23,51] [] 0 0 (by decide)),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u16 Z371 16),(zp true [21,47] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨bk107.1.2.1.2.2.1,(zp false [30,63] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [29,39,63] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,14,61] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u32 Z1579 32),(zp true [21,35,62] [] 0 0 (by decide)),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,30,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(m.conC 5 (by decide))⟩,⟨⟨(R (R Z1010 u18 18) u28 28),(zp true [11,14,21] [] 0 0 (by decide)),(R (R Z1010 u18 18) u28 28),(R (R Z1010 u18 18) u28 28)⟩,⟨Z1856,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),Z1856,Z1856⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (zp false [5,53,63] [] 0 0 (by decide)) u70 70),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,(zb 31 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1103,(zp true [11,26,28] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2734,(zp false [9,20,23] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z267,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),Z267,Z267⟩,⟨(R Z1305 u81 81),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2088,(zp false [20,51] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨Z2965,(zp false [20,39,53] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z471,(zp true [35,38] [32] 0 1 (by decide)),Z471,Z471⟩,⟨Z1506,(zp true [14,28,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3202,(zp false [39,51,53] [] 0 0 (by decide)),Z3202,Z3202⟩⟩,⟨⟨Z776,(zp true [7,25,26] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R (R Z1622 u87 87) u96 96),(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,6,51] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 47 0 (by decide)),Z88,Z88⟩,⟨(R Z1145 u70 70),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1965,(zp false [6,29] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨Z2779,(zp false [18,20,30] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z323,(zp true [11,38] [32] 0 1 (by decide)),Z323,Z323⟩,⟨(R u92 (R u82 Z1344 82) 92),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R u92 (R u82 Z1344 82) 92),(R u92 (R u82 Z1344 82) 92)⟩,⟨Z2176,(zp false [24,30] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨Z2991,(zp false [23,30,63] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R Z507 u78 78),(zp true [7,11,14] [] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1528,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1528,Z1528⟩,⟨bk109.1.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(zp true [7,35,62] [] 0 0 (by decide)),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [26,28,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 22 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 53 0 (by decide)),Z159,Z159⟩,⟨Z1164,(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),Z1164,Z1164⟩,⟨Z2020,(zp false [9,29] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R u120 Z2869 120),(zp false [18,29,51] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z357,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z357,Z357⟩,⟨(R u92 Z1388 92),(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2225 43),(zp false [29,63] [40] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [24,30,53] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z565,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨(R Z1567 u96 96),(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(R u120 (zu 63 1 [62,55,47] (by decide)) 120)⟩,⟨⟨Z959,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z959,Z959⟩,⟨Z1784,(zp true [35,61,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨(R Z188 u84 84),(zb 61 0 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u32 Z1218 32),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2056,(zp false [18,30] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨(R u120 Z2885 120),(zp false [20,24,53] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z389,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z389,Z389⟩,⟨Z1466,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1466,Z1466⟩,⟨bk43.2.1.2.1.2.1,(zp false [33,54] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [29,53,54] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,19,25] [] 0 0 (by decide)) u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1583,(zp true [21,38,61] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨Z2456,(zp false [3,30,54] [] 0 0 (by decide)),Z2456,Z2456⟩,(zb 3 2 (by decide))⟩,⟨⟨Z1063,(zp true [11,14,38] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1867,(zp false [3,20] [40] 1 0 (by decide)),Z1867,Z1867⟩,⟨(R u120 Z2666 120),(zp false [6,20,29] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1076,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1076,Z1076⟩,⟨Z1877,(zp false [3,29] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨bk49.2.2.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z194,(zb 62 0 (by decide)),Z194,Z194⟩,⟨Z1255,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1255,Z1255⟩,⟨(R Z2072 u56 56),(zp false [18,54] [40] 1 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2890 120),(zp false [20,29,51] [] 0 0 (by decide)),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(zp true [25,38] [32] 0 1 (by decide)),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1487,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1487,Z1487⟩,⟨bk107.2.1.2.1.2.2,(zp false [39,63] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [30,33,39] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z688,(zp true [7,21,35] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1589,(zp true [21,47,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R Z2486 u80 80),(zp false [3,39,54] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 41 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1111,(zp true [11,28,61] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2759,(zp false [9,23,53] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z272,(zp true [7,61] [32] 0 1 (by decide)),Z272,Z272⟩,⟨Z1326,(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2093,(zp false [23,29] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨Z2978,(zp false [23,24,63] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z481,(zp true [37,61] [32] 0 1 (by decide)),Z481,Z481⟩,⟨Z1516,(zp true [14,47,62] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨(R u45 Z2312 45),(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,(zp false [53,57,63] [] 0 0 (by decide)),Z3209,Z3209⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(zp true [7,25,47] [] 0 0 (by decide)),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R u32 Z1629 32),(R (zp true [22,61,62] [] 0 0 (by decide)) u87 87),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 19 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 10 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1153,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨Z1986,(zp false [6,53] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨Z2802,(zp false [18,23,30] [] 0 0 (by decide)),Z2802,Z2802⟩⟩,⟨⟨Z341,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z341,Z341⟩,⟨(R u92 Z1349 92),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2203,(zp false [29,30] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨bk43.2.2.2.2.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,11,41] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u32 Z1533 32),(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨(R u82 Z927 82),(zp true [7,38,41] [] 0 0 (by decide)),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1756,(zp true [26,47,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,23,63] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 53 5 (by decide)),Z164,Z164⟩,⟨Z1169,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z1169,Z1169⟩,⟨Z2041,(zp false [9,51] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨(R u120 Z2874 120),(zp false [18,30,51] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1394 92),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [30,39] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [29,33,39] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1572,(zp true [21,25,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R Z2381 u78 78),(zp false [3,29,33] [] 0 0 (by decide)),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(zb 0 0 (by decide))⟩,⟨⟨(R (R (R Z985 u81 81) u84 84) u87 87),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨bk107.1.1.2.2.2.2,(zp true [38,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2626,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Z2626,Z2626⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 35 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R (R Z1091 u81 81) u87 87),(zp true [11,21,62] [] 0 0 (by decide)),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1882,(zp false [3,51] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.1.1,(zp false [6,29,63] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 62 3 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1281,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1281,Z1281⟩,⟨Z2080,(zp false [20,23] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,30,33] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [26,47] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1493,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1493,Z1493⟩,⟨bk107.2.1.2.2.2.1,(zp false [53,54] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3171,(zp false [30,39,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨Z750,(zp true [7,21,62] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1610,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1610,Z1610⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u82 Z1122 82),(zp true [11,37,41] [] 0 0 (by decide)),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z1953,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),Z1953,Z1953⟩,⟨Z2770,(zp false [9,29,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z308,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z308,Z308⟩,⟨(R u92 Z1334 92),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [23,33] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 Z2984 124),(zp false [23,29,51] [] 0 0 (by decide)),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z488,(zp true [38,61] [32] 0 1 (by decide)),Z488,Z488⟩,⟨(R u32 Z1520 32),(R (zp true [19,21,41] [] 0 0 (by decide)) u84 84),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨bk109.2.1.1.1.1,(zp false [3,6,23] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u32 (R u16 Z789 16) 32),(zp true [7,26,47] [] 0 0 (by decide)),(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u32 Z1640 32),(zp true [25,28,47] [] 0 0 (by decide)),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,18,51] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 48 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1157,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1157,Z1157⟩,⟨(R Z1993 u70 70),(zp false [6,57] [46] 0 1 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2815 120),(zp false [18,23,57] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1360,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.2,(zp false [29,39] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [24,29,30] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1538,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z1538,Z1538⟩,⟨bk45.2.1.2.2.1,(zp false [3,20,51] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R u32 (zu 63 0 [62,61,31] (by decide)) 32)⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u84 84),(zp true [7,41,61] [] 0 0 (by decide)),(R (R u82 (R Z931 u81 81) 82) u84 84),(R (R u82 (R Z931 u81 81) 82) u84 84)⟩,⟨Z1774,(zp true [28,47,61] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨Z172,(m.conC 9 (by decide)),Z172,Z172⟩,⟨Z1202,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z1202,Z1202⟩,⟨Z2047,(zp false [9,63] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨(R u120 Z2878 120),(zp false [18,51,53] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u16 Z368 16),(zp true [14,47] [32] 0 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1404,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨bk107.2.1.1.2.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u124 Z3099 124),(zp false [29,39,51] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,14,26] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u32 Z1576 32),(zp true [21,28,61] [] 0 0 (by decide)),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,29,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 0 2 (by decide))⟩,⟨⟨Z996,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨Z1849,(zp true [41,61,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨(R Z2651 u56 56),(R (zp false [5,51,54] [] 0 0 (by decide)) u70 70),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 29 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 38 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1097,(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),Z1097,Z1097⟩,⟨Z1887,(zp false [3,57] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,18,23] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z244 u70 70),(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1301 u81 81),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u120 Z2085 120),(zp false [20,29] [46] 0 1 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2946,(zp false [20,33,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z459,(zp true [28,47] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1498,(zp true [14,26,47] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk107.2.1.1.2.2.1,(zp false [53,63] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3182,(zp false [33,39,63] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨(R u82 bk65.1.2.2.1.2.2 82),(zb 44 1 (by decide)),(R u82 bk65.1.2.2.1.2.2 82),(R u82 bk65.1.2.2.1.2.2 82)⟩,⟨(R u82 Z1132 82),(zp true [11,41,47] [] 0 0 (by decide)),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1959,(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),Z1959,Z1959⟩,⟨(R u120 Z2774 120),(zp false [9,53,63] [] 0 0 (by decide)),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z319,(zp true [11,26] [32] 0 1 (by decide)),Z319,Z319⟩,⟨(R u82 Z1338 82),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [23,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u124 Z2988 124),(zp false [23,29,63] [] 0 0 (by decide)),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z501,(zp true [47,62] [32] 0 1 (by decide)),Z501,Z501⟩,⟨Z1525,(R (R (zp true [19,22,37] [] 0 0 (by decide)) u84 84) u87 87),Z1525,Z1525⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,9,33] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R u32 (R u16 Z793 16) 32),(zp true [7,35,41] [] 0 0 (by decide)),(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [25,41,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 21 3 (by decide))⟩⟩,⟨⟨⟨Z147,(zb 51 2 (by decide)),Z147,Z147⟩,⟨Z1161,(R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u84 84),Z1161,Z1161⟩,⟨Z2006,(zp false [9,23] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 Z2821 120),(zp false [18,29,30] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z354,(R (zp true [13,38] [16] 0 0 (by decide)) u78 78),Z354,Z354⟩,⟨(R Z1383 u28 28),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk43.1.2.1.2.2.2,(zp false [29,54] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk107.2.2.2.2.2.1,(zp false [24,29,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1554,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1554,Z1554⟩,⟨bk45.2.1.2.1.1,(zp false [3,23,33] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(R u120 (zu 63 1 [62,61,55] (by decide)) 120)⟩,⟨⟨Z941,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨Z1780,(zp true [35,37,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z180,(m.conC 8 (by decide)),Z180,Z180⟩,⟨(R u32 Z1209 32),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2051,(zp false [18,29] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R u120 Z2882 120),(zp false [20,23,53] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z372,(zp true [21,61] [32] 0 1 (by decide)),Z372,Z372⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨bk107.2.1.1.2.1.2,(zp false [33,39] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [29,51,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,14,62] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u32 Z1580 32),(zp true [21,37,41] [] 0 0 (by decide)),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,30,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(m.conC 10 (by decide))⟩,⟨⟨(R (R Z1011 u18 18) u28 28),(zp true [11,14,25] [] 0 0 (by decide)),(R (R Z1011 u18 18) u28 28),(R (R Z1011 u18 18) u28 28)⟩,⟨Z1858,(zp false [3,6] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨(R u120 Z2660 120),(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zb 31 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 38 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1104,(zp true [11,26,47] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2754,(zp false [9,20,29] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z268,(zp true [7,26] [32] 0 1 (by decide)),Z268,Z268⟩,⟨Z1307,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨(R u120 Z2089 120),(zp false [20,53] [40] 1 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2971,(zp false [20,51,53] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z472,(zp true [35,41] [32] 0 1 (by decide)),Z472,Z472⟩,⟨Z1507,(zp true [14,35,47] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,5,9] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3205,(zp false [39,53,54] [] 0 0 (by decide)),Z3205,Z3205⟩⟩,⟨⟨(R u16 Z778 16),(zp true [7,25,35] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (zp true [22,37,38] [] 0 0 (by decide)) u87 87),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,9,18] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 47 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1149,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z1970,(zp false [6,29] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨Z2780,(zp false [18,20,39] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨Z328,(zp true [11,41] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R u92 Z1345 92),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2177,(zp false [24,33] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2997,(zp false [23,33,39] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1529,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1529,Z1529⟩,⟨bk109.1.2.1.1.2,(zp false [3,18,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,37,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1731,(zp true [26,28,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R u113 (R u82 Z2552 82) 113),(R (zp false [5,23,29] [] 0 0 (by decide)) u70 70),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,(zb 22 5 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 53 1 (by decide)),Z160,Z160⟩,⟨Z1165,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z1165,Z1165⟩,⟨Z2021,(zp false [9,30] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R u120 Z2870 120),(zp false [18,29,53] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [13,47] [16] 0 0 (by decide)) u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u92 Z1389 92),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [29,63] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [24,53,63] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1568 u78 78) u96 96),(zp true [21,25,28] [] 0 0 (by decide)),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨bk109.2.2.1.1.2,(zp false [3,23,54] [] 0 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(R u124 (R u120 (zu 63 1 [61,59,55] (by decide)) 120) 124)⟩,⟨⟨Z960,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨bk43.1.1.2.1.2.2,(zp true [37,41,47] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨(R Z190 u84 84),(zb 61 1 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1224 u56 56),(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2060,(zp false [18,33] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R u120 Z2886 120),(zp false [20,24,63] [] 0 0 (by decide)),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z398,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),Z398,Z398⟩,⟨Z1467,(zp true [14,21,28] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.2.1.1,(zp false [33,57] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.1.2.2.2,(zp false [29,53,57] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨Z676,(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),Z676,Z676⟩,⟨Z1584,(zp true [21,38,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2482,(zp false [3,33,39] [] 0 0 (by decide)),Z2482,Z2482⟩,(zb 3 4 (by decide))⟩,⟨⟨Z1064,(zp true [11,14,47] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1870,(zp false [3,23] [40] 1 0 (by decide)),Z1870,Z1870⟩,⟨(R u124 (R u120 Z2671 120) 124),(zp false [6,23,29] [] 0 0 (by decide)),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,(zb 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 33 5 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1077,(zp true [11,21,26] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1878,(zp false [3,30] [46] 0 1 (by decide)),Z1878,Z1878⟩,⟨bk113.2.2.1.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(m.conC 6 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1275,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1275,Z1275⟩,⟨(R Z2074 u56 56),(zp false [18,57] [40] 1 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 Z2891 120),(zp false [20,29,53] [] 0 0 (by decide)),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z404 u80 80),(zp true [25,47] [32] 0 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1488,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z1488,Z1488⟩,⟨bk107.2.1.2.1.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [30,33,51] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z696,(zp true [7,21,38] [] 0 0 (by decide)),Z696,Z696⟩,⟨Z1590,(zp true [21,61,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1115,(zp true [11,35,37] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1939,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z1939,Z1939⟩,⟨(R u120 Z2762 120),(zp false [9,23,63] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z273,(zp true [7,62] [32] 0 1 (by decide)),Z273,Z273⟩,⟨(R (R Z1328 u18 18) u28 28),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R (R Z1328 u18 18) u28 28),(R (R Z1328 u18 18) u28 28)⟩,⟨(R u120 Z2094 120),(zp false [23,29] [46] 0 1 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2979,(zp false [23,29,30] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨Z483,(zp true [37,62] [32] 0 1 (by decide)),Z483,Z483⟩,⟨Z1517,(R (zp true [19,21,25] [] 0 0 (by decide)) u84 84),Z1517,Z1517⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨(R u16 Z784 16),(zp true [7,25,61] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u32 (R u16 Z1633 16) 32),(zp true [25,26,28] [] 0 0 (by decide)),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 47 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1154,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z1990,(zp false [6,53] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2804,(zp false [18,23,33] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z344,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z344,Z344⟩,⟨(R u82 Z1350 82),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2204,(zp false [29,30] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [23,51,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,11,47] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u32 Z1534 32),(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨bk45.2.2.1.1.1,(zp false [3,20,30] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨(R u82 Z928 82),(zp true [7,38,61] [] 0 0 (by decide)),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1768,(zp true [28,35,61] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨(R u113 (R u82 Z2557 82) 113),(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 54 0 (by decide)),Z165,Z165⟩,⟨Z1172,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Z1172,Z1172⟩,⟨Z2043,(zp false [9,53] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨(R u120 Z2875 120),(zp false [18,30,63] [] 0 0 (by decide)),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨Z365,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z365,Z365⟩,⟨(R u92 Z1395 92),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [30,51] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [29,33,51] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 Z1573 32),(zp true [21,26,47] [] 0 0 (by decide)),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,29,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(m.conC 0 (by decide))⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨bk107.1.1.2.2.2.1,(zp true [38,47,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2628,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩,(zb 28 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 37 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z1093 u81 81),(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1884,(zp false [3,51] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.2.1.1,(zp false [6,33,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 62 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1283,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1283,Z1283⟩,⟨(R u120 Z2081 120),(zp false [20,23] [46] 0 1 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,30,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [26,61] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1494,(zp true [14,25,28] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [53,57] [40] 1 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨Z3173,(zp false [30,51,57] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨Z761,(R (zp true [7,22,25] [] 0 0 (by decide)) u87 87),Z761,Z761⟩,⟨Z1611,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z1611,Z1611⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,53,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 42 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1125,(zp true [11,37,47] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1955,(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),Z1955,Z1955⟩,⟨(R u120 Z2771 120),(zp false [9,29,63] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z309,(zp true [11,21] [32] 0 1 (by decide)),Z309,Z309⟩,⟨(R u92 (R u82 Z1335 82) 92),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u92 (R u82 Z1335 82) 92),(R u92 (R u82 Z1335 82) 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [23,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u124 Z2985 124),(zp false [23,29,53] [] 0 0 (by decide)),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z489,(zp true [38,62] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R u32 Z1521 32),(R (zp true [19,21,47] [] 0 0 (by decide)) u84 84),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨bk109.1.2.2.1.2,(zp false [3,6,29] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u16 Z790 16),(zp true [7,28,41] [] 0 0 (by decide)),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u32 (R u16 Z1641 16) 32),(zp true [25,28,61] [] 0 0 (by decide)),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 48 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1158,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨(R Z1994 u70 70),(zp false [6,63] [46] 0 1 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2816 120),(zp false [18,23,63] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1371,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨bk43.2.1.1.1.1,(zp false [29,51] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [24,29,39] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1544,(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),Z1544,Z1544⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R u32 (zu 63 0 [62,47,31] (by decide)) 32)⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u84 84),(zp true [7,41,62] [] 0 0 (by decide)),(R (R u82 (R Z932 u81 81) 82) u84 84),(R (R u82 (R Z932 u81 81) 82) u84 84)⟩,⟨Z1775,(zp true [28,47,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 24 5 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 57 0 (by decide)),Z174,Z174⟩,⟨(R u32 Z1203 32),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2048,(zp false [18,20] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨(R u120 Z2879 120),(zp false [18,53,63] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z369,(R (R (zp true [19,22] [32] 0 0 (by decide)) u84 84) u87 87),Z369,Z369⟩,⟨Z1412,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk107.2.1.1.1.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3105,(zp false [29,39,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [7,14,41] [] 0 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R u32 Z1577 32),(zp true [21,35,37] [] 0 0 (by decide)),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,29,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z999,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1850,(zp true [47,61,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R (R Z2653 u56 56) u60 60),(R (zp false [5,51,57] [] 0 0 (by decide)) u70 70),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1098,(zp true [11,25,28] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1888,(zp false [3,63] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z262,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z262,Z262⟩,⟨(R Z1302 u81 81),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2086,(zp false [20,30] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨Z2952,(zp false [20,33,51] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨Z463,(zp true [28,62] [32] 0 1 (by decide)),Z463,Z463⟩,⟨Z1499,(zp true [14,26,62] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [54,57] [40] 1 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3197,(zp false [33,51,53] [] 0 0 (by decide)),Z3197,Z3197⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,22,61] [] 0 0 (by decide)) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 44 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u82 Z1134 82),(zp true [11,47,61] [] 0 0 (by decide)),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1962,(zp false [6,9] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨(R u120 Z2775 120),(zp false [18,20,23] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z320,(zp true [11,28] [32] 0 1 (by decide)),Z320,Z320⟩,⟨(R u82 Z1341 82),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u82 Z1341 82),(R u82 Z1341 82)⟩,⟨Z2155,(zp false [23,63] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2989,(zp false [23,30,33] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z505,(zp true [61,62] [32] 0 1 (by decide)),Z505,Z505⟩,⟨Z1526,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),Z1526,Z1526⟩,⟨bk109.1.2.2.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(zp true [7,35,47] [] 0 0 (by decide)),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [25,47,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 22 2 (by decide))⟩⟩,⟨⟨⟨Z151,(zb 51 4 (by decide)),Z151,Z151⟩,⟨Z1162,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),Z1162,Z1162⟩,⟨Z2017,(zp false [9,24] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2839 u87 87),(zp false [18,29,33] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [13,38] [32] 0 0 (by decide)) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1385 u28 28),(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.1.2.1.2.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [24,30,33] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1563,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1563,Z1563⟩,⟨bk45.2.2.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,(R u124 (R u120 (zu 63 1 [62,59,55] (by decide)) 120) 124)⟩,⟨⟨Z957,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z957,Z957⟩,⟨Z1781,(zp true [35,47,61] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨Z182,(m.conC 0 (by decide)),Z182,Z182⟩,⟨(R u32 Z1212 32),(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2053,(zp false [18,29] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨(R u120 Z2883 120),(zp false [20,23,63] [] 0 0 (by decide)),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z385,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z385,Z385⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u107 Z2241 107),(zp false [33,51] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk109.2.2.2.1.2.2,(zp false [29,51,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,19,21] [] 0 0 (by decide)) u84 84),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u32 Z1581 32),(zp true [21,37,62] [] 0 0 (by decide)),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2435,(zp false [3,30,51] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 3 0 (by decide))⟩,⟨⟨Z1042,(zp true [11,14,35] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1859,(zp false [3,9] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨(R u124 Z2662 124),(zp false [6,18,23] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩,(zb 31 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 38 5 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1105,(zp true [11,26,61] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2755 u56 56),(zp false [9,20,63] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z269,(zp true [7,28] [32] 0 1 (by decide)),Z269,Z269⟩,⟨Z1313,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨Z2090,(zp false [20,54] [46] 0 1 (by decide)),Z2090,Z2090⟩,⟨(R u124 Z2973 124),(zp false [20,53,63] [] 0 0 (by decide)),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z474,(zp true [35,61] [32] 0 1 (by decide)),Z474,Z474⟩,⟨Z1513,(zp true [14,37,47] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,5,18] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3206,(zp false [51,53,54] [] 0 0 (by decide)),Z3206,Z3206⟩⟩,⟨⟨(R u16 Z779 16),(zp true [7,25,37] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1624 u87 87),(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 47 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1150,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1150,Z1150⟩,⟨Z1975,(zp false [6,30] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨Z2785,(zp false [18,20,51] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨Z331,(zp true [11,47] [32] 0 1 (by decide)),Z331,Z331⟩,⟨(R u92 Z1346 92),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2178,(zp false [24,51] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2999,(zp false [23,33,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z509,(zp true [7,11,35] [] 0 0 (by decide)),Z509,Z509⟩,⟨(R u32 Z1530 32),(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨bk109.2.1.2.1.1,(zp false [3,18,30] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,37,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1742,(zp true [26,35,37] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zb 53 2 (by decide)),Z161,Z161⟩,⟨Z1166,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1166,Z1166⟩,⟨Z2022,(zp false [9,30] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R u120 Z2871 120),(zp false [18,29,54] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z359,(R (zp true [13,47] [32] 0 0 (by decide)) u78 78),Z359,Z359⟩,⟨(R u92 Z1390 92),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [29,63] [46] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [29,30,53] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R Z1569 u78 78) u96 96),(zp true [21,25,37] [] 0 0 (by decide)),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨bk109.2.1.2.2.1,(zp false [3,23,57] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R u124 (zu 63 1 [61,59,47] (by decide)) 124)⟩,⟨⟨Z962,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z962,Z962⟩,⟨bk107.1.1.2.1.2.2,(zp true [37,47,61] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,30,63] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 26 3 (by decide))⟩⟩,⟨⟨⟨(R Z191 u84 84),(m.conC 7 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u120 Z1243 120),(R (zp true [13,21,61] [] 0 0 (by decide)) u78 78),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2062,(zp false [18,51] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R u120 Z2887 120),(zp false [20,29,30] [] 0 0 (by decide)),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1468,(zp true [14,21,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.2.2.2.1,(zp false [33,63] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [29,53,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1585,(zp true [21,41,47] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R Z2483 u80 80),(zp false [3,33,53] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zb 3 5 (by decide))⟩,⟨⟨Z1065,(R (zp true [11,19,21] [] 0 0 (by decide)) u84 84),Z1065,Z1065⟩,⟨Z1873,(zp false [3,23] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨Z2681,(zp false [6,24,29] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 33 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
