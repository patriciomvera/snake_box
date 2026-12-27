import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s21780 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 7527028273677414498334) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364644899552838074382) (lf 134155385176180) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 13503521126143666995278)) (node (node (lf 7379382255801213173892) (lf 954870334661230632) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583345) (lf 8265069178910537269288) (lf 16040583345) (lf 16040583345)) (node (lf 8117540287063797563540) (lf 7674584199774221926408) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13798732086116386390070)) (node (node (lf 26939175837705) (lf 1144026468625399884) (lf 26939175837705) (lf 26939175837705)) (node (lf 12819292327) (lf 1144024268595511368) (lf 12819292327) (lf 12819292327)) (node (lf 6241820749) (lf 140753327358060) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 10330573011789929414664) (lf 810734804546076696) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5302181895) (lf 1004384089891045384) (lf 5302181895) (lf 5302181895)) (lf 1892455) (lf 3506497))) (node (node (node (lf 1597575) (lf 900827137522073616) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 900818892124389406) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 140752454991910) (lf 62127843434513) (lf 62127843434513)) (lf 62129454063665)) (node (node (lf 1155085) (lf 131954482970736) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 927841590339813430) (lf 1450033) (lf 1450033)) (node (lf 1728663) (lf 1152999579327774732) (lf 1728663) (lf 1728663)) (lf 2105577)) (node (node (lf 97317584773261) (lf 837753103238496272) (lf 97317584773261) (lf 97317584773261)) (node (lf 105015911211163) (lf 927843790034157622) (lf 105015911211163) (lf 105015911211163)) (lf 1826975) (lf 3424531)) (node (node (lf 12550627467) (lf 9371702677753190219800) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147973) (lf 140752454746120) (lf 128106595147973) (lf 128106595147973)) (lf 62129454227497) (lf 3539279))) (node (node (node (lf 10000343173) (lf 918841536568459288) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 954865386187816990) (lf 1400875) (lf 1400875)) (node (lf 123709085573265) (lf 1071979318672736304) (lf 123709085573265) (lf 123709085573265)) (lf 141303419117745)) (node (node (lf 918828891648401540) (lf 918841538581725238) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1378131176212152338) (lf 1144024268058640456) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 1777877) (lf 882793497424855054) (lf 1777877) (lf 1777877)) (lf 1153058959936815324)) (node (node (lf 1677893651) (lf 98967590404112) (lf 1677893651) (lf 1677893651)) (node (lf 105015911309471) (lf 9372026953419035902006) (lf 105015911309471) (lf 105015911309471)) (lf 827459) (lf 3522847)) (node (node (lf 8191210140077751713934) (lf 954862087250280472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893214411) (lf 140752454778892) (lf 13893214411) (lf 13893214411)) (lf 7315742763) (lf 3440993))) (node (node (node (lf 11208351879) (lf 878301993499017246) (lf 11208351879) (lf 11208351879)) (node (lf 97318390243469) (lf 918828893258481704) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906933904) (lf 1062977070374420584) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2007283)) (node (node (lf 10671497359) (lf 123157785346115) (lf 10671497359) (lf 10671497359)) (node (lf 134702322573461) (lf 918834391621926966) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608356753915930) (lf 1153029266679037972) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881518900173848766)) (node (node (lf 1677910023) (lf 1008905282241953808) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 8265060189303468556360) (lf 1663171) (lf 1663171)) (lf 7852630117) (lf 3309867)) (node (node (lf 1368227) (lf 1008908581313708056) (lf 1368227) (lf 1368227)) (node (lf 130306960629957) (lf 1004407180440879124) (lf 130306960629957) (lf 130306960629957)) (lf 16175177963) (lf 3285391)))) (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 10847144904496058220550) (lf 98967590518814) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092566125265038) (lf 1004399484933111844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175194343)) (node (node (lf 7379454317793767399556) (lf 100067102187574) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040419495) (lf 100067639132214) (lf 16040419495) (lf 16040419495)) (node (lf 974937) (lf 7674638242969750470664) (lf 974937) (lf 974937)) (lf 2023607)) (node (node (lf 10035389090457605750796) (lf 1008922875703066708) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12282405033) (lf 1144026467618766924) (lf 12282405033) (lf 12282405033)) (node (lf 15101305037) (lf 1153025970023153712) (lf 15101305037) (lf 15101305037)) (lf 3449251)) (node (node (lf 84122774184073) (lf 7822131139562495524888) (lf 84122774184073) (lf 84122774184073)) (node (lf 15503843527) (lf 1004396184519131144) (lf 15503843527) (lf 15503843527)) (lf 7449927719) (lf 3293509))) (node (node (node (lf 1335443) (lf 878288798956634136) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 1008905283181477918) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192781) (lf 1004417077522071594) (lf 62128917192781) (lf 62128917192781)) (lf 13577312604388730732592)) (node (node (lf 9887797105876965343236) (lf 12483723427) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703057) (lf 1144014372453990454) (lf 7583703057) (lf 7583703057)) (node (lf 2023623) (lf 1153012773467504652) (lf 2023623) (lf 2023623)) (lf 2056315)) (node (node (lf 114910844690577) (lf 9371630615761105649680) (lf 114910844690577) (lf 114910844690577)) (node (lf 855786745484361882) (lf 1144016572148334646) (lf 855786745484361882) (lf 855786745484361882)) (lf 1585320401457348696) (lf 3473689)) (node (node (lf 1302559) (lf 900814493675225112) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 1004392886252634124) (lf 128107668906181) (lf 128107668906181)) (lf 13282128667113555558440) (lf 3473749))) (node (node (node (lf 11074117765) (lf 1080953530968047640) (lf 11074117765) (lf 11074117765)) (node (lf 1342130965958639626) (lf 7822338308443889827870) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912724066449) (lf 1004407182454145074) (lf 114912724066449) (lf 114912724066449)) (lf 9445818463007429755056)) (node (node (lf 17043571204103) (lf 1008913531129298998) (lf 17043571204103) (lf 17043571204103)) (node (lf 133603213615283) (lf 1144026467081896012) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101272217) (lf 140748226936846) (lf 15101272217) (lf 15101272217)) (lf 137455329968348)) (node (node (lf 117110136283283) (lf 918828891647868944) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200551866527) (lf 1008918479200059468) (lf 140200551866527) (lf 140200551866527)) (lf 1892581) (lf 3260709)) (node (node (lf 123705863905425) (lf 837769596450029592) (lf 123705863905425) (lf 123705863905425)) (node (lf 8634004080183119200394) (lf 1004392886386851854) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040960235) (lf 3539297))) (node (node (node (lf 1122313) (lf 927848736225869854) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 102266662354984) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1745107) (lf 1071986468652433516) (lf 1745107) (lf 1745107)) (lf 2007269)) (node (node (lf 13892706443) (lf 131954483085424) (lf 13892706443) (lf 13892706443)) (node (lf 134702322458773) (lf 1080963978207559734) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 140748629737510) (lf 1810587) (lf 1810587)) (lf 17249067233)) (node (node (lf 3691241495) (lf 7822239221555506102288) (lf 3691241495) (lf 3691241495)) (node (lf 46734143692805) (lf 8265096220299510841420) (lf 46734143692805) (lf 46734143692805)) (lf 7852564517) (lf 3244337)) (node (node (lf 1315073083908046852) (lf 7822338305145354944536) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8117504253868195217548) (lf 140751649538068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175177901) (lf 3178869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112163272884259) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 918828892587393054) (lf 15503532199) (lf 15503532199)) (node (lf 53331750412365) (lf 140752454975524) (lf 53331750412365) (lf 53331750412365)) (lf 9372026984762366017742)) (node (node (lf 1812062219) (lf 13087752364) (lf 1812062219) (lf 1812062219)) (node (lf 12819161231) (lf 113261778665550) (lf 12819161231) (lf 12819161231)) (node (lf 581655) (lf 7674728314962298044424) (lf 581655) (lf 581655)) (lf 17114783927)) (node (node (lf 88520417992845) (lf 1080987068958376032) (lf 88520417992845) (lf 88520417992845)) (node (lf 1499305) (lf 1008922876843917396) (lf 1499305) (lf 1499305)) (node (lf 1810637) (lf 8781587032269226901566) (lf 1810637) (lf 1810637)) (lf 3293453)) (node (node (lf 253979) (lf 774711505085333528) (lf 253979) (lf 253979)) (node (lf 57729796874309) (lf 1004407179635572744) (lf 57729796874309) (lf 57729796874309)) (lf 15638257863) (lf 3457353))) (node (node (node (lf 1409359877) (lf 107214464548888) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 7379517371482252951582) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750363153) (lf 1099000916034355242) (lf 53331750363153) (lf 53331750363153)) (lf 141303419363505)) (node (node (lf 112709673787525) (lf 123158390014048) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686381) (lf 116560716202068) (lf 16174686381) (lf 16174686381)) (node (lf 6510288981) (lf 1153025967607234572) (lf 6510288981) (lf 6510288981)) (lf 2089211)) (node (node (lf 1204243) (lf 7822131135164449013776) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 8855355989767643299894) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 9445746397716005191888) (lf 3391773)) (node (node (lf 10551960982613777367054) (lf 1008900884732313624) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560262142083443769540) (lf 1004400582834143244) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16175145189) (lf 3473751))) (node (node (node (lf 13221798021) (lf 756691603313459230) (lf 13221798021) (lf 13221798021)) (node (lf 15772115115) (lf 9371900839435329765406) (lf 15772115115) (lf 15772115115)) (node (lf 132506252353737) (lf 1062972120357503038) (lf 132506252353737) (lf 132506252353737)) (lf 16443662515)) (node (node (lf 9961376916589078724614) (lf 1080971125167358006) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8929061901273753084066) (lf 1008922876307046484) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 761931) (lf 855771900063236116) (lf 761931) (lf 761931)) (lf 14093884496544902529118)) (node (node (lf 810731505810817156) (lf 1080958478233501712) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114325151) (lf 1144027567533047886) (lf 17114325151) (lf 17114325151)) (lf 1990891) (lf 3211559)) (node (node (lf 123156108132496) (lf 7822239225953552613400) (lf 123156108132496) (lf 123156108132496)) (node (lf 100344237589254090412032012) (lf 1004417075643023374) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943787) (lf 3309923))) (node (node (node (lf 40134926016521) (lf 1008895937332641822) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879669927) (lf 837769597523771432) (lf 11879669927) (lf 11879669927)) (node (lf 1744981) (lf 1152998479547695112) (lf 1744981) (lf 1744981)) (lf 16443547829)) (node (node (lf 7600770206283894702214) (lf 927851487487967304) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437512784544503578646) (lf 113262181384270) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056395) (lf 936845490254381104) (lf 2056395) (lf 2056395)) (lf 2105585)) (node (node (lf 10671546515) (lf 1008908580776837136) (lf 10671546515) (lf 10671546515)) (node (lf 117111747322053) (lf 8855446074954330406990) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477) (lf 3277107)) (node (node (lf 1315106069256880132) (lf 8855446045267516456984) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 122607358967856) (lf 1695823) (lf 1695823)) (lf 15906480301) (lf 3211639)))) (node (node (node (node (lf 1335429) (lf 878301992559493136) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1080958479173025822) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434569) (lf 1004417077253636134) (lf 62127843434569) (lf 62127843434569)) (lf 62129856946225)) (node (node (lf 10403045515) (lf 113262785298510) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369638) (lf 139650057732222) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1777863) (lf 8781587002582412951560) (lf 1777863) (lf 1777863)) (lf 2023657)) (node (node (lf 114909770817679) (lf 5829855753602429288464) (lf 114909770817679) (lf 114909770817679)) (node (lf 1482905) (lf 1144037462735044704) (lf 1482905) (lf 1482905)) (lf 778271) (lf 3408145)) (node (node (lf 10671579283) (lf 7527028270378879615000) (lf 10671579283) (lf 10671579283)) (node (lf 99135164195684672269221896) (lf 1044957718224109576) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577781927) (lf 3359055))) (node (node (node (lf 2483200005) (lf 102264782217240) (lf 2483200005) (lf 2483200005)) (node (lf 11879653513) (lf 8264961087021922041886) (lf 11879653513) (lf 11879653513)) (node (lf 123709085573321) (lf 1004410480854859824) (lf 123709085573321) (lf 123709085573321)) (lf 141303419347121)) (node (node (lf 918813498284261508) (lf 139651064430718) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390276241) (lf 918844286689706056) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510288921) (lf 1153035863212032012) (lf 6510288921) (lf 6510288921)) (lf 17114816755)) (node (node (lf 10134659219) (lf 7600815242275805528080) (lf 10134659219) (lf 10134659219)) (node (lf 8523341879) (lf 8855392018564662329398) (lf 8523341879) (lf 8523341879)) (lf 9445746397715736690848) (lf 3408159)) (node (node (lf 8191075032088930599054) (lf 102266662223896) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262142083443769480) (lf 1044957718492545036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638012073) (lf 3440987))) (node (node (node (lf 2617368583) (lf 98966986539038) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577771) (lf 98967590600744) (lf 130304007577771) (lf 130304007577771)) (node (lf 8855446076609906966728) (lf 1062972120760156228) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2007157)) (node (node (lf 113809185431691) (lf 113262785413198) (lf 113809185431691) (lf 113809185431691)) (node (lf 12148170917) (lf 1144037462198173792) (lf 12148170917) (lf 12148170917)) (node (lf 1007699) (lf 1153012774004375572) (lf 1007699) (lf 1007699)) (lf 115457101795695841518534718)) (node (node (lf 954862087250813060) (lf 900818891184865296) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1597507) (lf 1080987068354396256) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 3162411)) (node (node (lf 319523) (lf 900822190256619544) (lf 319523) (lf 319523)) (node (lf 130305886871693) (lf 140752454795278) (lf 130305886871693) (lf 130305886871693)) (lf 1639371844329750628) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 1144021518340046878) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819243175) (lf 1144016571208810536) (lf 12819243175) (lf 12819243175)) (node (lf 102762974726248130400632852) (lf 7674512142180183867400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443416757)) (node (node (lf 44531361898509) (lf 927853686511222860) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819292339) (lf 139650460450942) (lf 12819292339) (lf 12819292339)) (node (lf 1810525) (lf 1071961175657136190) (lf 1810525) (lf 1810525)) (lf 3187075)) (node (node (lf 12282159239) (lf 9371900831738748370960) (lf 12282159239) (lf 12282159239)) (node (lf 8412670170696942895236) (lf 9372026976508780085344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676901) (lf 3350935)) (node (node (lf 6641602578041397330052) (lf 810740302506950686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100949364644900102929465414) (lf 122609506451536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826572574823) (lf 3195259))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 7600815249972386922526) (lf 1368103) (lf 1368103)) (node (lf 131405666967695) (lf 17181696160) (lf 131405666967695) (lf 131405666967695)) (lf 140203907735787)) (node (node (lf 7379454313395251101828) (lf 1144021519011135528) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040468623) (lf 8265096200508301541416) (lf 16040468623) (lf 16040468623)) (node (lf 9003002018649834406036) (lf 7674593206973476683784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023667)) (node (node (lf 44531361882121) (lf 954876383787122766) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015642742935) (lf 954875283268862028) (lf 105015642742935) (lf 105015642742935)) (node (lf 761941) (lf 140753461575790) (lf 761941) (lf 761941)) (lf 3293443)) (node (node (lf 1261056275853262868) (lf 6715326495137909162008) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 13893181639) (lf 122606285029384) (lf 13893181639) (lf 13893181639)) (lf 7449944167) (lf 3522881))) (node (node (node (lf 1204363) (lf 918841536031588368) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 918833290633904158) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750395977) (lf 1004399485335765034) (lf 53331750395977) (lf 53331750395977)) (lf 111225344864161882050265136)) (node (node (lf 1140957195) (lf 139651064365182) (lf 1140957195) (lf 1140957195)) (node (lf 3288670225) (lf 954863188104085558) (lf 3288670225) (lf 3288670225)) (node (lf 1827015) (lf 7231790286609372577804) (lf 1827015) (lf 1827015)) (lf 2105561)) (node (node (lf 114909770817677) (lf 7822104113566684741648) (lf 114909770817677) (lf 114909770817677)) (node (lf 138001528610987) (lf 954865387798429750) (lf 138001528610987) (lf 138001528610987)) (lf 1843297) (lf 3375385)) (node (node (lf 837756402512576650) (lf 98967590469656) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128107132035271) (lf 1004380791624548364) (lf 128107132035271) (lf 128107132035271)) (lf 62129453998121) (lf 3375445))) (node (node (node (lf 11074084997) (lf 927848735823216664) (lf 11074084997) (lf 11074084997)) (node (lf 163830118498314) (lf 1008908581716361246) (lf 163830118498314) (lf 163830118498314)) (node (lf 132505178595473) (lf 1099000916437008432) (lf 132505178595473) (lf 132505178595473)) (lf 9445818464107210014896)) (node (node (lf 1171471) (lf 927848737836482614) (lf 1171471) (lf 1171471)) (node (lf 1378164161762451490) (lf 927853684967718988) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 14564368537) (lf 936836692953399310) (lf 14564368537) (lf 14564368537)) (lf 140754267570412)) (node (node (lf 5704458261) (lf 819749699845537808) (lf 5704458261) (lf 5704458261)) (node (lf 140200551866551) (lf 1008916280176803912) (lf 140200551866551) (lf 140200551866551)) (lf 876647) (lf 3178789)) (node (node (lf 88521357598865) (lf 1008905282778824728) (lf 88521357598865) (lf 88521357598865)) (node (lf 15772262603) (lf 1004384090293698574) (lf 15772262603) (lf 15772262603)) (lf 8255299691) (lf 3473761))) (node (node (node (lf 11208417415) (lf 107214867251230) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577765) (lf 954857690277511208) (lf 130304007577765) (lf 130304007577765)) (node (lf 8855446076609772716176) (lf 1071984269629177960) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16443662517)) (node (node (lf 113810124972175) (lf 123158390063200) (lf 113810124972175) (lf 113810124972175)) (node (lf 12148056213) (lf 927841590876684342) (lf 12148056213) (lf 12148056213)) (node (lf 1827037) (lf 8781587009179482718228) (lf 1827037) (lf 1827037)) (lf 9408965512754617893054)) (node (node (lf 3691192343) (lf 1080962876280012816) (lf 3691192343) (lf 3691192343)) (node (lf 1613893) (lf 8265069196502723313736) (lf 1613893) (lf 1613893)) (lf 7315693637) (lf 3326251)) (node (node (lf 1400995) (lf 1080966175351767064) (lf 1400995) (lf 1400995)) (node (lf 130305886822541) (lf 1004410478975811604) (lf 130305886822541) (lf 130305886822541)) (lf 15906726061) (lf 3375473)))) (node (node (node (node (lf 548871) (lf 107212987195422) (lf 548871) (lf 548871)) (node (lf 88859811120682653817520134) (lf 819749700785061918) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 1004407181514620964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114734831)) (node (node (lf 1138699) (lf 100067101401142) (lf 1138699) (lf 1138699)) (node (lf 12819193999) (lf 12483723436) (lf 12819193999) (lf 12819193999)) (node (lf 729111) (lf 1153018270757289992) (lf 729111) (lf 729111)) (lf 17114783987)) (node (node (lf 10035389090457605750792) (lf 1008922877850550356) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12282405017) (lf 954876382780489806) (lf 12282405017) (lf 12282405017)) (node (lf 1843421) (lf 1153029268558086192) (lf 1843421) (lf 1843421)) (lf 3547567)) (node (node (lf 10805780631) (lf 8264852997332330070040) (lf 10805780631) (lf 10805780631)) (node (lf 13893165191) (lf 950356287525617672) (lf 13893165191) (lf 13893165191)) (lf 6912794663) (lf 3342661))) (node (node (node (lf 1597587) (lf 107213927677976) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 1080962877219536926) (lf 11342766245) (lf 11342766245)) (node (lf 53331750395921) (lf 1044957720505810986) (lf 53331750395921) (lf 53331750395921)) (lf 132507192107241)) (node (node (lf 95117487743115) (lf 13087752372) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369155862660448272) (lf 109963646435400) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 2023575) (lf 1153014972490792972) (lf 2023575) (lf 2023575)) (lf 8523833459)) (node (node (lf 6493974569610265067656) (lf 774706006990241808) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1126004372998078634) (lf 8265042165009354391606) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1585320401457348688) (lf 3490073)) (node (node (lf 10551960965571011592206) (lf 918828892184739864) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595131529) (lf 1004393985764278284) (lf 128106595131529) (lf 128106595131529)) (lf 16175145191) (lf 3539285))) (node (node (node (lf 13221601413) (lf 1080971123154092056) (lf 13221601413) (lf 13221601413)) (node (lf 1342130965958639626) (lf 7822347315643144585246) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132506252353741) (lf 1004410480989077554) (lf 132506252353741) (lf 132506252353741)) (lf 1990771)) (node (node (lf 43432789811215) (lf 1080963973643681827) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816619585683) (lf 954876382243618894) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777865) (lf 8781587005880947834894) (lf 1777865) (lf 1777865)) (lf 140753864851676)) (node (node (lf 117108257235077) (lf 927836090902626320) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819292319) (lf 1144026468021420108) (lf 12819292319) (lf 12819292319)) (lf 1925349) (lf 3309861)) (node (node (lf 88521290481808) (lf 7379517368183718068248) (lf 88521290481808) (lf 88521290481808)) (node (lf 1679437) (lf 1004393985898496014) (lf 1679437) (lf 1679437)) (lf 16846266603) (lf 3162467))) (node (node (node (lf 40133852209157) (lf 954852741804097566) (lf 40133852209157) (lf 40133852209157)) (node (lf 1062946280693907620) (lf 1008905283852566568) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728707) (lf 1099008066416705644) (lf 1728707) (lf 1728707)) (lf 2007253)) (node (node (lf 10671480967) (lf 139650460311678) (lf 10671480967) (lf 10671480967)) (node (lf 1098977826827436180) (lf 1144014372990861366) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827019) (lf 855777398426681386) (lf 1827019) (lf 1827019)) (lf 17249067249)) (node (node (lf 10671562903) (lf 8264961079325340647440) (lf 10671562903) (lf 10671562903)) (node (lf 55531042086981) (lf 9371900864724097204300) (lf 55531042086981) (lf 55531042086981)) (lf 6778560549) (lf 3162419)) (node (node (lf 1315106069458231330) (lf 8265060162915189489688) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8707800064226900869260) (lf 122606553661476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057627309) (lf 3195253)))) (node (node (node (node (lf 1106053) (lf 878285499884830736) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 927836091842150430) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434573) (lf 1004396186532397094) (lf 62127843434573) (lf 62127843434573)) (lf 1974385)) (node (node (lf 2885804043) (lf 109964250415176) (lf 2885804043) (lf 2885804043)) (node (lf 16040583335) (lf 116560313548884) (lf 16040583335) (lf 16040583335)) (node (lf 974871) (lf 9002893888271801679880) (lf 974871) (lf 974871)) (lf 16577781943)) (node (node (lf 114908697059469) (lf 1144037461594194016) (lf 114908697059469) (lf 114908697059469)) (node (lf 1499289) (lf 1080980470881976404) (lf 1499289) (lf 1499289)) (node (lf 794719) (lf 1153049060707205182) (lf 794719) (lf 794719)) (lf 3211535)) (node (node (lf 221203) (lf 810740302104297496) (lf 221203) (lf 221203)) (node (lf 44535120437257) (lf 950373879711924232) (lf 44535120437257) (lf 44535120437257)) (lf 15638257831) (lf 3375437))) (node (node (node (lf 2483101701) (lf 819738698689306648) (lf 2483101701) (lf 2483101701)) (node (lf 11879653541) (lf 7527091324072197799966) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192721) (lf 1004400585250062384) (lf 62128917192721) (lf 62128917192721)) (lf 132507057856721)) (node (node (lf 112711552868493) (lf 131953476264048) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653521) (lf 123157785968736) (lf 11879653521) (lf 11879653521)) (node (lf 5973385289) (lf 7674728317161321299980) (lf 5973385289) (lf 5973385289)) (lf 2056435)) (node (node (lf 3422724115) (lf 8264852992934283558928) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 7822347328837284118582) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8302034753247350751392) (lf 3440925)) (node (node (lf 86441664369572064459407374) (lf 1080958478770372632) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7969930299079227113608) (lf 950363984375562252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16175145161) (lf 3539287))) (node (node (node (lf 1105927) (lf 878294296917508126) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 8855446048566051340318) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085524113) (lf 1071979319612260414) (lf 123709085524113) (lf 123709085524113)) (lf 16577880243)) (node (node (lf 9961593089371192508422) (lf 1144021519950659638) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8929043885775664726162) (lf 1080980470345105492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1007709) (lf 936836693356052500) (lf 1007709) (lf 1007709)) (lf 14093884496544902398014)) (node (node (lf 954846693886673028) (lf 1144008873016803344) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019321196298398) (lf 1008922877246570580) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1925315) (lf 3227943)) (node (node (lf 1008894837821472912) (lf 8264961083723387158552) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344827939109294114947084) (lf 1044957718626762766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15772246187) (lf 3178857))) (node (node (node (lf 40134926082057) (lf 1008893184392585246) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819243179) (lf 927843789094633512) (lf 12819243179) (lf 12819243179)) (node (lf 64327135043605) (lf 720654014831771656) (lf 64327135043605) (lf 64327135043605)) (lf 16443416757)) (node (node (lf 1187857) (lf 954873085252239432) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 116560716267604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1663131) (lf 1044931881311469616) (lf 1663131) (lf 1663131)) (lf 2105569)) (node (node (lf 12282159251) (lf 1144016569598197776) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 8855446078252865290324) (lf 125908377247941) (lf 125908377247941)) (lf 15638241445) (lf 3359031)) (node (node (lf 99517413531813) (lf 9371954879332323426328) (lf 99517413531813) (lf 99517413531813)) (node (lf 61028331806735) (lf 122607493185586) (lf 61028331806735) (lf 61028331806735)) (lf 8855504637150434525356) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 102264245346320) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 1144008873956327454) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523123217) (lf 1044957720237375526) (lf 44535523123217) (lf 44535523123217)) (lf 62129856913457)) (node (node (lf 13624270987) (lf 116559776604244) (lf 13624270987) (lf 13624270987)) (node (lf 1071953479747289230) (lf 102266796605494) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 2023641) (lf 9002947931467330224136) (lf 2023641) (lf 2023641)) (lf 17248985321)) (node (node (lf 88520417976457) (lf 774702708455309328) (lf 88520417976457) (lf 88520417976457)) (node (lf 1384601) (lf 1144046258828066928) (lf 1384601) (lf 1384601)) (lf 1843423) (lf 3440913)) (node (node (lf 10671579275) (lf 7822176175558769311768) (lf 10671579275) (lf 10671579275)) (node (lf 99135754527527676485877768) (lf 1062972116733624328) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15503777959) (lf 3408207))) (node (node (node (lf 4630683653) (lf 102264782479384) (lf 4630683653) (lf 4630683653)) (node (lf 15637815465) (lf 8855256897381701435422) (lf 15637815465) (lf 15637815465)) (node (lf 132505178595529) (lf 1004417077924724784) (lf 132505178595529) (lf 132505178595529)) (lf 132507057660081)) (node (node (lf 7527046280383705464964) (lf 102266796531766) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 927851485944463432) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973286937) (lf 1153049057351761932) (lf 5973286937) (lf 5973286937)) (lf 17114816699)) (node (node (lf 10403094675) (lf 7822176171160722800656) (lf 10403094675) (lf 10403094675)) (node (lf 8523341855) (lf 9371900852629469298742) (lf 8523341855) (lf 8523341855)) (lf 843877) (lf 3440927)) (node (node (lf 8191210140627843104918) (lf 900818891721736216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443753096) (lf 1071979316256817164) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8855486620552901755048) (lf 3318163))) (node (node (node (lf 9597689991) (lf 98966650249246) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 819749701456150568) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 1099000917779185732) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 204517015437412)) (node (node (lf 87420906365063) (lf 116561320296532) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170901) (lf 1144046258291196016) (lf 12148170901) (lf 12148170901)) (node (lf 1007691) (lf 7674638249566820237332) (lf 1007691) (lf 1007691)) (lf 9445881521099734106334)) (node (node (lf 1237015) (lf 918833289694380048) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 1144037463137697888) (lf 565315) (lf 565315)) (lf 7315726437) (lf 3195179)) (node (node (lf 352291) (lf 918836588766134296) (lf 352291) (lf 352291)) (node (lf 130306155323589) (lf 122606285127700) (lf 130306155323589) (lf 130306155323589)) (lf 13429734148749317144652) (lf 3244397))) (node (node (node (lf 110512261177481) (lf 107214867333160) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879637135) (lf 7822320299542938452008) (lf 11879637135) (lf 11879637135)) (node (lf 121510330671253) (lf 1153002877594271752) (lf 121510330671253) (lf 121510330671253)) (lf 2023543)) (node (node (lf 26939175854089) (lf 954875284275494988) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282388647) (lf 954873084245606472) (lf 12282388647) (lf 12282388647)) (node (lf 6510321749) (lf 140750240350270) (lf 6510321749) (lf 6510321749)) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 8855446040869469945872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8412670172895966150788) (lf 630578720192692232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443547845) (lf 3375425)) (node (node (lf 8412526040113757855906) (lf 6715371534432717832222) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100948774286038799349235726) (lf 127558315409512) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826572574799) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (node (lf 10846928731713944436742) (lf 7822176178857304195102) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8191291231262545068174) (lf 1004393987374891044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194347)) (node (node (lf 7379454317793297612932) (lf 12081004707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819194023) (lf 8855446054063609479208) (lf 12819194023) (lf 12819194023)) (node (lf 9002984002601856041108) (lf 1153012773199069192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089207)) (node (node (lf 44533509398537) (lf 1008919579315667022) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802505322663) (lf 1008918478797406284) (lf 135802505322663) (lf 135802505322663)) (node (lf 761933) (lf 140753864228980) (lf 761933) (lf 761933)) (lf 3326211)) (node (node (lf 1261056275853262856) (lf 837756402310299672) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 15503794375) (lf 1004392885984198664) (lf 15503794375) (lf 15503794375)) (lf 7047274535) (lf 3547567))) (node (node (node (lf 1335435) (lf 1080971122617221136) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 927840489888661534) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843418185) (lf 1004407181917274154) (lf 62127843418185) (lf 62127843418185)) (lf 13577312605488510795824)) (node (node (lf 1140957189) (lf 100067638165539) (lf 1140957189) (lf 1140957189)) (node (lf 7583703081) (lf 1008906383632629814) (lf 7583703081) (lf 7583703081)) (node (lf 2023647) (lf 936836692819181580) (lf 2023647) (lf 2023647)) (lf 1908953)) (node (node (lf 97317584773257) (lf 8264825971336519286800) (lf 97317584773257) (lf 97317584773257)) (node (lf 102816351084699) (lf 1008908583326974006) (lf 102816351084699) (lf 102816351084699)) (lf 12986944728738600517712) (lf 3408153)) (node (node (lf 172045) (lf 819749700382408728) (lf 172045) (lf 172045)) (node (lf 114912455614601) (lf 1004384090159480844) (lf 114912455614601) (lf 114912455614601)) (lf 13282160193960349040680) (lf 3391829))) (node (node (node (lf 13221568645) (lf 954870333587488792) (lf 13221568645) (lf 13221568645)) (node (lf 163834346430498) (lf 1144016570537721886) (lf 163834346430498) (lf 163834346430498)) (node (lf 123709085556937) (lf 140751649767472) (lf 123709085556937) (lf 123709085556937)) (lf 8892402629997261095088)) (node (node (lf 17043571204107) (lf 954863187500105782) (lf 17043571204107) (lf 17043571204107)) (node (lf 1378164161560985618) (lf 954875282731991116) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 15101272265) (lf 1044923084010487822) (lf 15101272265) (lf 15101272265)) (lf 140754267570396)) (node (node (lf 5704425477) (lf 102266125287440) (lf 5704425477) (lf 5704425477)) (node (lf 12819325087) (lf 1144024268998164552) (lf 12819325087) (lf 12819325087)) (lf 942187) (lf 3195173)) (node (node (lf 123705863954585) (lf 1080962876816883736) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893197963) (lf 87970460360718) (lf 13893197963) (lf 13893197963)) (lf 7449960523) (lf 3490145))) (node (node (node (lf 13356032135) (lf 900827138461597726) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577741) (lf 1008900885806055464) (lf 130304007577741) (lf 130304007577741)) (node (lf 696403) (lf 1099005867393450088) (lf 696403) (lf 696403)) (lf 16443662549)) (node (node (lf 13892722831) (lf 131953878499363) (lf 13892722831) (lf 13892722831)) (node (lf 16443154597) (lf 954863188640956470) (lf 16443154597) (lf 16443154597)) (node (lf 1810635) (lf 1153052356423565332) (lf 1810635) (lf 1810635)) (lf 2105599)) (node (node (lf 2080563219) (lf 1144013271063314448) (lf 2080563219) (lf 2080563219)) (node (lf 46734412161093) (lf 8855392028460266979400) (lf 46734412161093) (lf 46734412161093)) (lf 7315693605) (lf 3178801)) (node (node (lf 1466531) (lf 1144016570135068696) (lf 1466531) (lf 1466531)) (node (lf 130306960629901) (lf 1044957719029415956) (lf 130306960629901) (lf 130306960629901)) (lf 16175177957) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 107213658325027) (lf 155659) (lf 155659)) (node (lf 10847144912192639614982) (lf 102266125402142) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712209) (lf 1044957720103157796) (lf 1712209) (lf 1712209)) (lf 17114718443)) (node (node (lf 1006739467) (lf 107214598930486) (lf 1006739467) (lf 1006739467)) (node (lf 16040583339) (lf 109963243782216) (lf 16040583339) (lf 16040583339)) (node (lf 778263) (lf 7674647250169005228040) (lf 778263) (lf 778263)) (lf 16577880247)) (node (node (lf 10035389090457605734408) (lf 1080980471888609364) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1499317) (lf 1008919578309034062) (lf 1499317) (lf 1499317)) (node (lf 14832804045) (lf 1153049059767681072) (lf 14832804045) (lf 14832804045)) (lf 3178761)) (node (node (lf 10805780629) (lf 8855148807692109463576) (lf 10805780629) (lf 10805780629)) (node (lf 8486430125394151096454) (lf 792708307583631368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040927463) (lf 3408201))) (node (node (node (lf 7158066364012550996100) (lf 98966247333912) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 1144013272002838558) (lf 11879653543) (lf 11879653543)) (node (lf 62127843418129) (lf 1062972119015325738) (lf 62127843418129) (lf 62127843418129)) (lf 132507192107217)) (node (node (lf 112709673787531) (lf 113262785364046) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686313) (lf 112162669690956) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002143725928598) (lf 1153018271025725452) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523833451)) (node (node (lf 7674566190327676371080) (lf 810734804009205776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1126004372998078618) (lf 8855337975369133785142) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1585320401457315920) (lf 3522841)) (node (node (lf 10551960982613777399830) (lf 927836091439497240) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668971721) (lf 1004396184787566604) (lf 128107668971721) (lf 128107668971721)) (lf 15638257865) (lf 3359063))) (node (node (node (lf 11074183301) (lf 1144021517937393688) (lf 11074183301) (lf 11074183301)) (node (lf 12550774955) (lf 8265096195010743402526) (lf 12550774955) (lf 12550774955)) (node (lf 123709085556881) (lf 1004417078864248894) (lf 123709085556881) (lf 123709085556881)) (lf 8255348851)) (node (node (lf 43432789794827) (lf 1080963977066709046) (lf 43432789794827) (lf 43432789794827)) (node (lf 133603213631667) (lf 1080977171810222158) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564270233) (lf 1153035863346249742) (lf 14564270233) (lf 14564270233)) (lf 2089087)) (node (node (lf 117110136316053) (lf 954857688666898448) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325175) (lf 954876383183142990) (lf 17114325175) (lf 17114325175)) (lf 1990885) (lf 3326245)) (node (node (lf 1008894837821472912) (lf 7527091320773662916632) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928551661581) (lf 1004399483456716814) (lf 59928551661581) (lf 59928551661581)) (lf 15906726091) (lf 3195235))) (node (node (node (lf 22541666230281) (lf 954870333990141982) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062946280693907596) (lf 1080962877890625576) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1990867) (lf 6493884492663606050824) (lf 1990867) (lf 1990867)) (lf 2007221)) (node (node (lf 13892706439) (lf 139651064479870) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 109963646500936) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 140748898172970) (lf 2056415) (lf 2056415)) (lf 17249067233)) (node (node (lf 10268893319) (lf 8855256889685120040976) (lf 10268893319) (lf 10268893319)) (node (lf 97926681079912863791333380) (lf 8265096221399022469198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906709733) (lf 3195187)) (node (node (lf 10773348921001831055364) (lf 8855392002071987912728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707854107422429315212) (lf 122606687879206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906676941) (lf 3228021)))) (node (node (node (node (lf 1138821) (lf 878288798419763216) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 954857689606422558) (lf 1384489) (lf 1384489)) (node (lf 44535523155985) (lf 1004399485067329574) (lf 44535523155985) (lf 44535523155985)) (lf 62129856946281)) (node (node (lf 9597722763) (lf 112161730093132) (lf 9597722763) (lf 9597722763)) (node (lf 16040386703) (lf 123157383315552) (lf 16040386703) (lf 16040386703)) (node (lf 103367511432038938879508502) (lf 8560226073697495678984) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17249001705)) (node (node (lf 88520417992841) (lf 1144037463741677664) (lf 88520417992841) (lf 88520417992841)) (node (lf 12148088985) (lf 1144030865665278036) (lf 12148088985) (lf 12148088985)) (node (lf 778319) (lf 1153052359242137662) (lf 778319) (lf 778319)) (lf 3244303)) (node (node (lf 221195) (lf 6715371531134182948888) (lf 221195) (lf 221195)) (node (lf 57729259970569) (lf 936823495659749384) (lf 57729259970569) (lf 57729259970569)) (lf 16040911047) (lf 3391821))) (node (node (node (lf 4630585349) (lf 819738699561877528) (lf 4630585349) (lf 4630585349)) (node (lf 15637749925) (lf 7600878300367170224158) (lf 15637749925) (lf 15637749925)) (node (lf 123709085573325) (lf 1004407182319927344) (lf 123709085573325) (lf 123709085573325)) (lf 132507057856689)) (node (node (lf 112711552835717) (lf 131954483036272) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686377) (lf 131953878990960) (lf 16174686377) (lf 16174686377)) (node (lf 5973385241) (lf 1153029266142167052) (lf 5973385241) (lf 5973385241)) (lf 2056427)) (node (node (lf 3422773267) (lf 837761899331649552) (lf 3422773267) (lf 3422773267)) (node (lf 1564735) (lf 8855364996966898057270) (lf 1564735) (lf 1564735)) (lf 9445746397716005191840) (lf 3473693)) (node (node (lf 105014166282391) (lf 1144008873553674264) (lf 105014166282391) (lf 105014166282391)) (node (lf 8560226109437932765320) (lf 1004407179904008204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16175145129) (lf 3359067))) (node (node (node (lf 1006706695) (lf 107213927727134) (lf 1006706695) (lf 1006706695)) (node (lf 97318390292645) (lf 9371954882630858309662) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178546321) (lf 1099000917376532542) (lf 132505178546321) (lf 132505178546321)) (lf 16846315699)) (node (node (lf 87420906365067) (lf 109964250529864) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929061900174174208146) (lf 1144030865128407124) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 761883) (lf 1071944682177413140) (lf 761883) (lf 761883)) (lf 14093884496544365527102)) (node (node (lf 954862087250813074) (lf 819754097892048912) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 516145) (lf 1080980471284629588) (lf 516145) (lf 516145)) (lf 1925283) (lf 3260711)) (node (node (lf 123156108083344) (lf 8855256894083166552088) (lf 123156108083344) (lf 123156108083344)) (node (lf 100344827939109294114897932) (lf 1062972117136277518) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9224444023324234301610) (lf 3211625))) (node (node (node (lf 79791760605864921497911300) (lf 1008913529518686238) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879669903) (lf 954865386858905640) (lf 11879669903) (lf 11879669903)) (node (lf 102762974726248130400632900) (lf 7674485120582419595272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443547861)) (node (node (lf 9346855575561) (lf 1008916280780783688) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512784544503480342) (lf 123157786034272) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056347) (lf 140749300826160) (lf 2056347) (lf 2056347)) (lf 17248952545)) (node (node (lf 10671546503) (lf 7822320286348798918672) (lf 10671546503) (lf 10671546503)) (node (lf 8412670172896167502018) (lf 9371954912317672259668) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443613413) (lf 3424567)) (node (node (lf 125905692598437) (lf 9372026936926361485336) (lf 125905692598437) (lf 125905692598437)) (node (lf 61028197556239) (lf 122608298491966) (lf 61028197556239) (lf 61028197556239)) (lf 1957999) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 102264245608464) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 819754098831573022) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192783) (lf 1062972118746890278) (lf 62128917192783) (lf 62128917192783)) (lf 62129856716849)) (node (node (lf 13624500363) (lf 116561320181844) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176731369614) (lf 900819992575541302) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1777815) (lf 1153035862943596552) (lf 1777815) (lf 1777815)) (lf 2105589)) (node (node (lf 97316510998665) (lf 810731505474273296) (lf 97316510998665) (lf 97316510998665)) (node (lf 100067639099544) (lf 900822192269885494) (lf 100067639099544) (lf 100067639099544)) (lf 1827023) (lf 3457297)) (node (node (lf 12550660251) (lf 8264898033328603856920) (lf 12550660251) (lf 12550660251)) (node (lf 99135754527527676485861384) (lf 1071979315988381704) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9076870068535266164902) (lf 3440975))) (node (node (node (lf 4630814725) (lf 107214867202072) (lf 4630814725) (lf 4630814725)) (node (lf 15637749897) (lf 9371765731446508404766) (lf 15637749897) (lf 15637749897)) (node (lf 114912858284177) (lf 1044957720908464176) (lf 114912858284177) (lf 114912858284177)) (lf 141303419314385)) (node (node (lf 918828891648401546) (lf 107214867447862) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1080961228892078224) (lf 954873083708735560) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272277) (lf 1153052355886694412) (lf 15101272277) (lf 15101272277)) (lf 16846315707)) (node (node (lf 12013707411) (lf 8264898028930557345808) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672799) (lf 8855446061760190873654) (lf 69823216672799) (lf 69823216672799)) (lf 876645) (lf 3473695)) (node (node (lf 8191210140627843104910) (lf 918833290231250968) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663051) (lf 1099000914021089292) (lf 1663051) (lf 1663051)) (lf 1925227) (lf 3375457))) (node (node (node (lf 10134560903) (lf 107214464598046) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125925) (lf 102266125484072) (lf 130303739125925) (lf 130303739125925)) (node (lf 8855378520966094717072) (lf 1062972121565462608) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1675403390463279188)) (node (node (lf 9731956871) (lf 123157785346083) (lf 9731956871) (lf 9731956871)) (node (lf 16443154611) (lf 102266796671030) (lf 16443154611) (lf 16443154611)) (node (lf 614427) (lf 1153018271562596372) (lf 614427) (lf 614427)) (lf 9445881521099733975230)) (node (node (lf 1677910035) (lf 927840488949137424) (lf 1677910035) (lf 1677910035)) (node (lf 1614019) (lf 1144046259230720112) (lf 1614019) (lf 1614019)) (lf 7047258181) (lf 3244331)) (node (node (lf 417827) (lf 927843788020891672) (lf 417827) (lf 417827)) (node (lf 114912724033677) (lf 1004396185324437524) (lf 114912724033677) (lf 114912724033677)) (lf 1639370194860933196) (lf 3342701))) (node (node (node (lf 110512261243017) (lf 900827139132686376) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468647) (lf 8265042157312772997160) (lf 16040468647) (lf 16040468647)) (node (lf 134704470204565) (lf 792721504474628104) (lf 134704470204565) (lf 134704470204565)) (lf 8523800691)) (node (node (lf 44531361898505) (lf 1008918479804039244) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282388631) (lf 1008916279774150728) (lf 12282388631) (lf 12282388631)) (node (lf 6510321741) (lf 140750643003460) (lf 6510321741) (lf 6510321741)) (lf 3219847)) (node (node (lf 1253401) (lf 6198817661073102192664) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 1004379691844468744) (lf 1630279) (lf 1630279)) (lf 16443547813) (lf 3408193)) (node (node (lf 8412490009117514285188) (lf 837761900271173662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100949364644900102929465358) (lf 129757338665068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826438324303) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 10847144912192706764834) (lf 8264898036627138740254) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8781650092566125297806) (lf 1004396186398179364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735783)) (node (node (lf 7379454317793767399558) (lf 100067101294627) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11476983951) (lf 9371954888128416448552) (lf 11476983951) (lf 11476983951)) (node (lf 729159) (lf 7674611221371986198536) (lf 729159) (lf 729159)) (lf 2023655)) (node (node (lf 10035389073414974177288) (lf 1144027568137027662) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653868811560468630) (lf 1080976072835465292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1153018272636338212) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 1261056275853246472) (lf 7526983234382605828120) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 13490512007) (lf 1004393985495842824) (lf 13490512007) (lf 13490512007)) (lf 7986864231) (lf 3260741))) (node (node (node (lf 1597579) (lf 1144021517400522768) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 954862087652933662) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388905489) (lf 1004410480452206634) (lf 44535388905489) (lf 44535388905489)) (lf 13577312605488242360368)) (node (node (lf 5167521805) (lf 100067638272054) (lf 5167521805) (lf 5167521805)) (node (lf 62125695639569) (lf 1080963977670688822) (lf 62125695639569) (lf 62125695639569)) (node (lf 1826967) (lf 1153011673955860492) (lf 1826967) (lf 1826967)) (lf 1153056760913527000)) (node (node (lf 114909770817673) (lf 8855121781696298680336) (lf 114909770817673) (lf 114909770817673)) (node (lf 138001260109995) (lf 1080966177365033014) (lf 138001260109995) (lf 138001260109995)) (lf 12986944728738600517712) (lf 3424537)) (node (node (lf 1279072873453092876) (lf 102266125352984) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 128107132035269) (lf 122606285062156) (lf 128107132035269) (lf 128107132035269)) (lf 108807456308923179341512744) (lf 3424597))) (node (node (node (lf 10000375941) (lf 1008913529116033048) (lf 10000375941) (lf 10000375941)) (node (lf 1342130965958639626) (lf 7822320294045380313118) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132505178579145) (lf 140752455073840) (lf 132505178579145) (lf 132505178579145)) (lf 9445818464106941382832)) (node (node (lf 43431850270731) (lf 954870335600754742) (lf 43431850270731) (lf 43431850270731)) (node (lf 102816619602099) (lf 1080976072298594380) (lf 102816619602099) (lf 102816619602099)) (node (lf 1843417) (lf 1071944681774759950) (lf 1843417) (lf 1843417)) (lf 140754267504860)) (node (node (lf 117108257235091) (lf 900814493138354192) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325179) (lf 954875283671515212) (lf 17114325179) (lf 17114325179)) (lf 106994141370981130044981282) (lf 3227941)) (node (node (lf 123705863954577) (lf 1144013271600185368) (lf 123705863954577) (lf 123705863954577)) (node (lf 15772246155) (lf 122606285078542) (lf 15772246155) (lf 15772246155)) (lf 7449960491) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 918841536971112478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 1144008874627416104) (lf 130303739076749) (lf 130303739076749)) (node (lf 679955) (lf 140753059438696) (lf 679955) (lf 679955)) (lf 16443662517)) (node (node (lf 10671480971) (lf 131953878499395) (lf 10671480971) (lf 10671480971)) (node (lf 16443154581) (lf 1008906384169500726) (lf 16443154581) (lf 16443154581)) (node (lf 2056413) (lf 792724804620124198) (lf 2056413) (lf 2056413)) (lf 17249067249)) (node (node (lf 2080563207) (lf 837769595913158672) (lf 2080563207) (lf 2080563207)) (node (lf 55530505183301) (lf 8265069198701746569292) (lf 55530505183301) (lf 55530505183301)) (lf 7852564549) (lf 3211569)) (node (node (lf 55528088969221) (lf 7822320290746845429784) (lf 55528088969221) (lf 55528088969221)) (node (lf 8707854109071898132676) (lf 1062972117538930708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16175177933) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 107214597963811) (lf 548883) (lf 548883)) (node (lf 12282306727) (lf 900814494077878302) (lf 12282306727) (lf 12282306727)) (node (lf 44535523156041) (lf 1071979317867429924) (lf 44535523156041) (lf 44535523156041)) (lf 17114718439)) (node (node (lf 2885787659) (lf 12483657891) (lf 2885787659) (lf 2885787659)) (node (lf 16040419471) (lf 112162267037772) (lf 16040419471) (lf 16040419471)) (node (lf 974919) (lf 7674701293364533772296) (lf 974919) (lf 974919)) (lf 17114783975)) (node (node (lf 79724190736521) (lf 1144030866671910996) (lf 79724190736521) (lf 79724190736521)) (node (lf 12282306713) (lf 1080977172347093070) (lf 12282306713) (lf 12282306713)) (node (lf 1810645) (lf 1153029269497610302) (lf 1810645) (lf 1810645)) (lf 3293449)) (node (node (lf 10805780617) (lf 9371657641756916432920) (lf 10805780617) (lf 10805780617)) (node (lf 1646665) (lf 1004399483054063624) (lf 1646665) (lf 1646665)) (lf 16577798375) (lf 3424585))) (node (node (node (lf 1089541) (lf 98966247596056) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 837769596852682782) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192777) (lf 1071979318270083114) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107185)) (node (node (lf 95117487743109) (lf 123157383241824) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686289) (lf 113262181318734) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 7674701295563557027852) (lf 1777753) (lf 1777753)) (lf 1702429936633921642)) (node (node (lf 7674638247921714299016) (lf 6715326490739862650896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1126004372998013082) (lf 8265060179407863906358) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 141302345375905) (lf 3375389)) (node (node (lf 10551960982613777399822) (lf 954857689203769368) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128107132035209) (lf 1004399483322499084) (lf 128107132035209) (lf 128107132035209)) (lf 15638257833) (lf 3424599))) (node (node (node (lf 13221666949) (lf 756691601501478942) (lf 13221666949) (lf 13221666949)) (node (lf 12550758539) (lf 8855392005370522796062) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579089) (lf 1044957721847988286) (lf 132505178579089) (lf 132505178579089)) (lf 7852679219)) (node (node (lf 43432789794823) (lf 1080963973643788342) (lf 43432789794823) (lf 43432789794823)) (node (lf 6863008549520194945170) (lf 1144027566593523790) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777817) (lf 792721505279934484) (lf 1777817) (lf 1777817)) (lf 69827243729007)) (node (node (lf 117110136283269) (lf 1008900884195442704) (lf 117110136283269) (lf 117110136283269)) (node (lf 140200551833759) (lf 1008919578711687246) (lf 140200551833759) (lf 140200551833759)) (lf 1892547) (lf 3162407)) (node (node (lf 123156108132504) (lf 7600878297068635340824) (lf 123156108132504) (lf 123156108132504)) (node (lf 100344827939109294114947140) (lf 1004407180038225934) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906726059) (lf 3228003))) (node (node (node (lf 40133852274697) (lf 1008893184392323102) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693858444) (lf 1144013272673927208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728659) (lf 7674476113383164837896) (lf 1728659) (lf 1728659)) (lf 16443547861)) (node (node (lf 13892837519) (lf 918844288233209928) (lf 13892837519) (lf 13892837519)) (node (lf 34638307680295) (lf 112162669756492) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826971) (lf 855780696961564720) (lf 1826971) (lf 1826971)) (lf 141304358904033)) (node (node (lf 12282175639) (lf 954865385248292880) (lf 12282175639) (lf 12282175639)) (node (lf 97926681115943859833552900) (lf 8855392031758801862734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443580645) (lf 3227955)) (node (node (lf 10773348921001831055364) (lf 9371900836136794882072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707854109071898083468) (lf 122606956314666) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906676909) (lf 3277173)))) (node (node (node (node (lf 1204357) (lf 107213927612432) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 1008900885134966814) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412361) (lf 1004407181648838694) (lf 53331750412361) (lf 53331750412361)) (lf 62129856946257)) (node (node (lf 11476770955) (lf 112163273670732) (lf 11476770955) (lf 11476770955)) (node (lf 16040583311) (lf 131953476337776) (lf 16040583311) (lf 16040583311)) (node (lf 1827033) (lf 8707800026287440527368) (lf 1827033) (lf 1827033)) (lf 2105591)) (node (node (lf 97317584773263) (lf 1144046259834699888) (lf 97317584773263) (lf 97317584773263)) (node (lf 1482921) (lf 1080987067951743072) (lf 1482921) (lf 1482921)) (node (lf 1040479) (lf 1153035866970128452) (lf 1040479) (lf 1040479)) (lf 3375377)) (node (node (lf 2080595987) (lf 837761899868520472) (lf 2080595987) (lf 2080595987)) (node (lf 99135754527527676485877828) (lf 1004417075240370184) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040911015) (lf 3457357))) (node (node (node (lf 2483134469) (lf 878301993096364056) (lf 2483134469) (lf 2483134469)) (node (lf 128104447385737) (lf 7822239229252087496734) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858316945) (lf 950367285326413872) (lf 114912858316945) (lf 114912858316945)) (lf 141303419347153)) (node (node (lf 774698310208405636) (lf 139650057658494) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686353) (lf 139650460385406) (lf 16174686353) (lf 16174686353)) (node (lf 6510288969) (lf 8781587004781436207116) (lf 6510288969) (lf 6510288969)) (lf 2056379)) (node (node (lf 82814444134824463330082835) (lf 7527028265980833103888) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228309023) (lf 8265096208204882935862) (lf 4228309023) (lf 4228309023)) (lf 9445746397716005126304) (lf 3359007)) (node (node (lf 105014166282383) (lf 819754098428919832) (lf 105014166282383) (lf 105014166282383)) (node (lf 8560262138234951729288) (lf 1004410478438940684) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789159081) (lf 3391835))) (node (node (node (lf 2617319431) (lf 98966649987102) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 9372026940224896368670) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 140752455188542) (lf 132506252353681) (lf 132506252353681)) (lf 9224480056519836713138)) (node (node (lf 9731956875) (lf 112163273785420) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 1080987067414872160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 680011) (lf 140748226986004) (lf 680011) (lf 680011)) (lf 14093884494345342271550)) (node (node (lf 954862087049461892) (lf 102266662158352) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 21475344432) (lf 1144030866067931220) (lf 21475344432) (lf 21475344432)) (lf 8929278100447367282850) (lf 3326247)) (node (node (lf 303139) (lf 9371765728147973521432) (lf 303139) (lf 303139)) (node (lf 130305886871749) (lf 1071979316391034894) (lf 130305886871749) (lf 130305886871749)) (lf 1941613) (lf 3342697))) (node (node (node (lf 110510650499207) (lf 1080971123556745246) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040468651) (lf 1008908582387449896) (lf 16040468651) (lf 16040468651)) (node (lf 102762089264516544363790356) (lf 720657313366704136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443547829)) (node (node (lf 26939175854093) (lf 1144024269602144328) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730988573316399126) (lf 131953879056496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956932425629850) (lf 140749435043890) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17248952545)) (node (node (lf 12282224791) (lf 8265096187314162008080) (lf 12282224791) (lf 12282224791)) (node (lf 8412634141899923931268) (lf 9372026969911710318676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676933) (lf 3506487)) (node (node (lf 99517413499013) (lf 774711505487986718) (lf 99517413499013) (lf 99517413499013)) (node (lf 61028197523471) (lf 122608701145156) (lf 61028197523471) (lf 61028197523471)) (lf 69826572574827) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 107214867136528) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 102266662273054) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412305) (lf 1071979318001647654) (lf 53331750412305) (lf 53331750412305)) (lf 62129722695729)) (node (node (lf 7453250302387237781643) (lf 123158389948512) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731336846) (lf 918834391085056054) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728711) (lf 1153052355618258952) (lf 1728711) (lf 1728711)) (lf 2007273)) (node (node (lf 114908697043081) (lf 6715299469142098378768) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015911276715) (lf 918836590779400246) (lf 105015911276715) (lf 105015911276715)) (lf 2089183) (lf 3522833)) (node (node (lf 12550627475) (lf 8855193843688383250456) (lf 12550627475) (lf 12550627475)) (node (lf 114912455614661) (lf 1099000913752653832) (lf 114912455614661) (lf 114912455614661)) (lf 1908841) (lf 3457359))) (node (node (node (lf 9463472261) (lf 900827138058944536) (lf 9463472261) (lf 9463472261)) (node (lf 8560081976655523119240) (lf 900822190659272734) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132506252353743) (lf 1062972119417978928) (lf 132506252353743) (lf 132506252353743)) (lf 141303419314353)) (node (node (lf 918828891447050372) (lf 900827140072210486) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 1080973873275338824) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 1153002877996924942) (lf 14564368585) (lf 14564368585)) (lf 17248985325)) (node (node (lf 1220629) (lf 8855193839290336739344) (lf 1220629) (lf 1220629)) (node (lf 12819325111) (lf 9371954895824997842998) (lf 12819325111) (lf 12819325111)) (lf 942181) (lf 3490079)) (node (node (lf 8191210140627843072142) (lf 927840489486008344) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302231115) (lf 140746884276236) (lf 5302231115) (lf 5302231115)) (lf 7449976939) (lf 3408225))) (node (node (node (lf 11208302727) (lf 819744752982736926) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125901) (lf 900814494748966952) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855446076609906966672) (lf 1071979320820219984) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 204517015322708)) (node (node (lf 113809185431687) (lf 123157785895008) (lf 113809185431687) (lf 113809185431687)) (node (lf 99517816152213) (lf 900819993112412214) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007643) (lf 1153025968144105492) (lf 1007643) (lf 1007643)) (lf 9445881521099197104318)) (node (node (lf 2080579607) (lf 954862086713409552) (lf 2080579607) (lf 2080579607)) (node (lf 1630403) (lf 7600977402648716738632) (lf 1630403) (lf 1630403)) (lf 7047258149) (lf 3260715)) (node (node (lf 1351843) (lf 954865385785163800) (lf 1351843) (lf 1351843)) (node (lf 130306155323533) (lf 1004399483859370004) (lf 130306155323533) (lf 130306155323533)) (lf 1639371844329701452) (lf 3211631))) (node (node (node (lf 6198790635083801870468) (lf 918841537642201128) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819243151) (lf 8265060171711282511912) (lf 12819243151) (lf 12819243151)) (node (lf 9003002018649834406084) (lf 936836692550746120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523800631)) (node (node (lf 44533509398543) (lf 1080976073842098252) (lf 44533509398543) (lf 44533509398543)) (node (lf 16577388723) (lf 1080973873812209736) (lf 16577388723) (lf 16577388723)) (node (lf 794717) (lf 1071971071261786192) (lf 794717) (lf 794717)) (lf 3227907)) (node (node (lf 1261021641035644936) (lf 774706007527112728) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 5302198343) (lf 1004380791356112904) (lf 5302198343) (lf 5302198343)) (lf 15369543845) (lf 3440961)) (node (node (lf 8412526037914533249156) (lf 7379454321087469649950) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364644900102929432590) (lf 130856850292846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826438291535) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p21780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4437e875b04850026045870b001600540268c83190e076c01d821503be081c1048d5d05de002463a8c8f052e32642e382470eba1c043b782c50d96193c100857d1935002e641803b0df6013412a800b191a02643ae87010ede1d6c37e87510eb21be43e98c83190e076c01d82151912081c1048d5d05de002463a8c8f046a0a5c64a8c990c360b1429f85a48133013464381db1b19002e045804d04aa320c64381db00760854385800b192e09b42e08095048e31d43ae87531ab9002e385803b03e607d40458027004600540268c83190e076c10a81df17262e5c396820704123574176800b18ea0b3c169809b01321af4197864b0ca213dc121829719361d7464c87010b8e1f3c2a3856719220e843b5c50f06f51cb60268c8703b61d4437e875b1b191c2e641803b0df7161411a8c948cbf171c64c412f98de09546448c75025e03dc4a046458df60042026c03b009a323416c865f046a325412a8c891932186c385825d049a191457b470b807608d464a82551912197c64c861b009a323416c81df152e19142bc8d730401197e12a8c8905830a346b1404d807608541158c83046a32542c2804d0df21d3c2bf425b836e31fa026c65f0d9600ec1158c83009a0bbc6478235192a095464481df04b60b0402482010af2325c146861f0c8a2a5a365c03b0456320c0ec82e505c6326c63c864f026704cc16242c198de32546bc8d5e84b71f4c01d822b190608d464a8585042a0954644825d0417325c30f855b0b49013632f803b046a32541158c830b0a076410a82551912077c1618d87058214fc2a2864f18f2002464d804d05d2082c2be82010e9e097412d86f9192e31bc3ec861f1b25197e01d82150456320c11a8c950b0a1db437e87510aff0764103820905de0164647828b18e911ce2c1861b0b490f861f1837a87430f841eb84f6807735cc01d41f98fee1daa028c70b0e5900ee34e8c9b1b36325c2b086cb18f2095464481df007615143278c8d05b201440ff8c910ae611cc64a861f0cbd00ee34e8c9b1b36325c2b086cb18f2095464481df0742323416c805103f207fc648857308e600ec3c38c950cba0f3430f87ed18de1c0412d87db1a62321a1d0c6cb18f2077415f81331ada1a7464d8d9b192e15843658c790fb21fa432e847108e632441ae857f06f60f2c1d085dd0b82321a6cdc6cb18f21a7464d81df0af207f40ff825d05b2321c64681db0c9e04cc1628d8d0ede1fcc3ae4d978cba0f2c6cb4a6d8b7e160c2ec85470fb21fdc3e546cb84aa077c17181ff0ae615e464a86cb0de21922365cc9704aa322430f82e314da087c6cd8c828d871b0c27386ca9b370b8c12a8c8906aa323c63f8301031a0c726ccc29118e9365e238847306f6324235cc35d06f5177e03284ac8b7b1fb432d43a186ba1a7464d8c970ac2095464481df17262e5c2ee85df0b7a184c30f8d1f192a16342ab85bb0d060e8432b84f10d72184414784048f0f0d6c1b7865d0f0e36563f087ee8cbf17643ed87010fda197a6b0c1df1ac11c1e38387dc9acb1fdc3a7405183be01442bf81fe8ea71c043a94d5f83be08042bf8c910af2325c12a8c8918de09841e68d651abd364e2ed83cb079a35546484d91831a31fa2e6c5c10489172e2e585cd09ed363e64a869b19391a7634e8c9c9b1b35bc1228c6f0b82099c64b4d6f811e090a12ac2551add362e3a88d898ff61d6a6c3c1330581361631c8c9c9b070d74028857f06ed360626084829aff07641034d7b8e9e081a272c7f70eb10fbe3a883eb8ff61db216fc12118fd09861f784e507d509560ef826118de35e46bd8c910afe095415681fe84ab098c64b826118de0954643808f05be35d26bec50f09050b7e2e081db05be0ba46468c9b0ac2193c12487590df21fa432d4d7b84c231bc1318c97079a158c12a8c87011e17040ed85dd0fb21be43ac82489af301346ba42d58ca20b526b7cd731add35de6378d75834a31e26b9c04d18f201246b8c1a518dd35be1198d6b1922077c0fc81fd05c60b64172855918f2323464d813308e60774327865d0fd235b637c876b058935ae0ef80510afe07f26b4c7f30e8d359e2b2803903e13596150859f112a08042bc8c97051e187c3228ac69ac70d546474d61859e0b4400b854d0401357e63782a118ea04bc07b89489abb076c02c82089ab7200439b4d598aee1b026abc0570b0a0822649c35b007a0dbc1b68c93072211cc63c4c9399360e4464947918fce1e426a0c51b08d212f42564c398a3610d41e08404986f14746a04bb5812e095c05b43a987520e842564bb3987230dc256449997662ed425643bb9a5e07040cd802c876b0eec24c83b49aab0d7423e857b06f5354e3df8d518ffa1e926a7c50308ee069c3d387f50e65353627f81a70a4e352e39887fd0f7d35261df83d088170f142054d478d0e1a0c35a8556891b124c24686d29a8b1adc6a1c24d065d35061c184089a7f0e0c69ec51b0872101269dc6bb0dbd34e628d84450a1214c269bc6b70d9134d639b88010e4534ce369832b8e7e1f1c4034329865613d41944d318b821762697c17103320702696c5190322349a695c5e30bde155a694c19d0375349e19b8d229a4b144c25884fb0a51348e0b481ac9a4313f421583d09a3f326464b86191911149625c85249a3b076c1224d1b827a0b4a68cc0470171) (ReplayFast.packedGroup 6 0x75c140865f04890f1e004820119010b7e3a187f70eb2091205dc1d703e1027e1158c8705be31bc1f28009190202ec643822b05be31bc01b808b05a2079463f8545022e027c1e385f30a9a0b4c16d8d748a8b002464081d7057a085411d8c950486157c3ae8d6903d90b7e11582d585be030205dcc8704560b5463782df01750b56168822b03ca0f942a285f30aa20b522a2c2d1045607942a682d585a60b6c16a8c7887cb023c0048c81006e075c31785e50bc232642a285c70d4a09221ecc3d907ca13da2a2c00919022e4c5cb856b0abe324464a83a10c6a17ca168c13d18f2005c011822b05a2325c16ac1a518fe31bc0908265016d0b4609e800918f2005c011822b1902075c2b28d670e8e1fcc3ed81a518fe31bc0908bb50172321c1e586fc859f024c64c828318e9094e1168212833f094c0f2819f05a2194464d82cf027a151463c419f85f6320c176825303ca0024640819f19360b5409e8c790072363c0048c8103ae157c2c2821b0ca607c20cfc6fb033e325237dc00919020bec64182ed0b0a086c11a86538e861fdc0048c8103ae35ea103c0091902075c5c98b9706f20ea464a85850436081a129c00919020b7464d856905b631e401c822b03ca075c0f887430fee1d3c3ac86530df61c0416b82ed05f6320c3848c87012e094c2e8870b84ea326463a858900b20832384c2450486150c003820c8e03002464081d70ad200e40f887470fe61f6c011801718fe04845da80b70172321c13283cb192e1bf62e085dc8df70b6c6bb425384ae094a128c009190215a430986310c720942329c2db18f20b742a28c9a8c03185453645458c96002464081d70ad200e40f887490fc21fbc32d42519932180464b422b83ca00246408b93172e32241158215042e08946418c9505f6164c109801f00ca018c128865305ad09466448009190208ac10b8c83042a0bec0f28225192a164c109806118ea018c0328021003e075c5c98b970ca60b4c16d82dd18f2326c01c85690df6321c0f882510e86155c3fb856d0eb2151464b46fb83ae024c12186a58eba1fcc3a381f08ca7194c2ddc6a5095908ae11585bb191208ac1428d6284ab024c12a45bb990e0b043a187f70eb216ec0498c75052a326437cc5c71a3916ee0048255190108ae11583e18fee1d0c160c0091902075c11a8c9b0582325c2b281ea8583002464081d703d2096e2ba8009190200bc01e8039006e324463c8c6f06ba11f41f0423583ae15a40f5422b990632240f280091902075c115823505b60b7463c8c9b04b60b042dd8c8683eb32642c485c703e90b060048c8103ae00e40f487470fe61f6c2b482c10ba2173c36542c19ae2002464081d7191200e40f487470fe61f6c2b4809704a6097c16086cb992e326468f86018b7e176212dc0091902075c644825b190508ae3ac874f001232040eb82ed045608142a18589000e016464c8c75048e0a3c6434235990632240f28235059e002464081d704b7096c2ddc7590e9e09141218543000e08222a2c0091902075c2e6825a846b1d6464481e5001232040eb8023002e00ac09e8c79007208d42a282d10a9a15443258651193615a40f787470e921fcc3f087db0fde16ec1298009190215a43008c971b2e1772300c25f1ae116ee0048c8103ae1d641228c868a8b002464081d7048a096a11ac00919021d643a78c8303ae150c104800700b208d463a425b990e0c7c6b1425583ae090a11acc89001232040eb82350486321a11ac28b1ac508ae0048c8103ae0bb417d8c83042e081a105c7430012320401b820183ae06de0f885690abe363c64d419f8d423272097c4bf0959026631585ba809b1a7c64d403b809e3552004c03b04560022006c1a1033e00b2004c04d190e076c01d821504aa32245ca8c83046a32542c2800d057e0b640978355191e0be40048a891ac20d141a3824514122a643ad81690cfe1bf417887510eea3574384873b0361002601d8215009a321c6418255046a32542c2812f03ea1be43e98c890012099c105400984aa322463f8355191e00ec10a804d190e320c11a8c950b0a04bc0fa86f90eca00240ed8c6f011e091c3ad86fd0ea21f7c1048d5d00a631d40db80991932186c155860101e60fc40784099990600ec11a8c950b0a08540268c8704aa076c0978c6f011e091c3ad86fd0ea2357463a8c8906aa0262097c00d05b209546448201025e358a100c04d190e171c64c8c83007608d464a8585042a0804647829718ea1cb46ae420184aa0d54644400d990600ec11a8c950b0a013464381db042a3234006875b0dfa1d441038d5d05de31d46478201191a320c01d8215009a321c0ed8255046a32542c2800d0eb61bf43a8820705de323c6ae8c750412014c3ef87590df21d940048c89052e326430d82ab0c0203cc1f8825b01e10036641803b046a32542c2804d190e0854006412f809a321c0ef85c10b8e325c64c8579025d080614b865e801b076c12282430a8a001c006820907de0b12097c201052e012409741f583b61d3c3ac82090137001c1234099852e323a005c5110d89002604c8009191a002c0118015009a320c64381db007608540ef823505b2325410085850a9a081c17682d281330024646800b011600540268c8703b6077c3a886fd0eb6091c2e08c970af20b6410040098116013464381db0012)) (q (ReplayFast.packedGroup 6 0x150603783988a77198c338855688f7182c36d43d98dd61a1428f86610cd21ac41ec43ef84ea33ba1f0c2c706590f6636d86030c0e155a103c517040d0dee40087bc8337145c0cd436f82ee06ea103c5290f7a20040cdc7370ffe081a06ac19b01aa06e2106c4b508ca0832193c7c50f8e1e02192c14313220bfe18c8a5885fb1ef416fc8010ffd0b5635b82d18a22179c36342cf8cda2962165c5170cfe0ce436942c38f7a3492160c5170cfe0cf4369425b868205dc6944253897214a2128c51b03cd09261c183b8848f1e94122c7fd0f1908ee3fa87a68457140c23284b108f2354c692420d88f2060c105c7a50ffa1c92103c1ad09261b4a100c3470db907d639b88010f7a14a20f3c4c703cd07c633086690aad07be3e3873e83db1ff439841e78a161bcc29a41578e6e04ce400877a826305ac69440c18a1e3602054c37f0731026e01e81ec811f01d43a787f70e1901962cd85990959013635d86910db9011e2b285da80131f1c3954005801232240028d62801f15b42f94009808e323434e8c9b0c9e0024640856903ae2e4c5cb809b190e013464181e104fa09ec0478c9918ea024c125875d0fe61dbc3e782c3058a0bb400785470b02160c1298c9500ca018c34c85ba809b026c6438047191a1a7464d864f001232040028c8f03ae0bbc16187710fc21d543af80a918ea0a0c64c85c70b120132054c09300b208ec125409b808e323434e8c9b0c9e00246408005191e075c13a827104ee31d46418c9905de01642c482c307de0832047c27104fa197c643404d81360832002c04d000a321a026c0c10012320413982851912085c64140058182002464081d7000a1fcc3ae82451912085c6418293052207ba002c0c1008e32340048c810e8e1f3c04780a904f20a046418c990436171c2c48c95009a075c327800503e102a6047876f0e8e03040048c8103ae322410b8c8305260a4464c8c75033e1d8c3bc87dd0d96011c64680091902075c0548c9b0c9e07c400182c48153002464081d704b607c2047c76f0dfe011c64680091902075c29f808f026631e2047c009190215a464d8565192e15ac64880c103ce150429e81d7009e11f46aa83cb07c631bc04782470ec21eec38880a903ea322413c827f190631d402c801105ce04c40ab41f581820024640821701ee366464140c1801232040eb80c119060a141498291190e326463a819f0eba1fcc3a382c081830304643800919020b040db874318ea1fdc14b81f4800b00142a340c1808e32341468c990b1215fc1f0874e817b02f400a80c083df326463a819f8b8e067a0dbc05903ae06dc104853b0a8607ac05f819e836f075c3a787510fee1fec3a1875b03d614f40cf41a18d621b120cfc093048d027e2838482808f027c17d8c8305da08ac023819f190e002464081d703421d0c3fb874f04ee1c2a0d0c009190231e401c8200833f00246408c790072075c12487f70e8606da023c09f05f6320c176822b001232040eb8047033e09641328c8718de09243fb820a833f2e5c5c9822b033e011c0f78c91040e321c04f82fb19060bb40048c8103ae09243fb874304020024640803718de0f8c0d04207809e15dc1ae8325064e173c1d0837b1aaa17cc28786390d8907be04f82fb19060bb40048c8103ae15ac01e81ef190e081c3a187f704931d3c3ac8708840f002405d8c8083df027c17d8c8305da08ac0048c81007a15ac0eb827704ea326463a858900b208343a787f70e8607c2023c09f05f6320c0cf82cb05fe0bf416382ed045607940048c8103ae325c2b281ef0e861d1c3fb87f30e9e1d643ed80470e1231bc6438327040e32441e68277193216fc2ee420785da0d74124824f040d092623e847b0d9108ee2a1820c840f002464081d7009e00b40298207041a15c42c28c9483df0024640809f033e0b2c16381ef006e011c63741ef801232042b280ba808f011c6c881508343011c16a409f8012320404f8c6f006e0b442a28c9b0ad207940eb81f10e921f843f781a503de31e423882db1a36192c32e409f813e325c0048c8105a2151464d85690456075c11d8257190e068404f8c97045608ec12b8c870b820b442a28c9b001232042b481e503ae000401c824918f21d7416d8d1b0fe6192c2de423b813e0b442a281e50012320411d802f007a00e46488c7906ba0b6c68d854d0caa1b24288876a8477002464082d10a8a326c2b4822b03ae07c43a3874b0fe61eec3ed8789059e321c04b8c9d18fe094409082bd176a02f411d804b008e0dba167c7430fee1d6404f8c97001232040eb85cc8343170416f81f0817f13943a1409f801232041688545193615a40cf822b03ae0f6404f81a1064a321c05f81f10e861fdc3ac86f9059e090a05fc009190200bc01e8037192231bc1f18265017d15160f282dd0ca20b4a1ecc6b7033d0dbe1e58c911926325204fcb93172e027c1e583a107b232446378009190200f42b5835b05a2075c0f781f108e21d2c1b783c78f761e220f7c1a518f231fc16d818d02a9027e0cf822b013e0964132832f190e31bc1228009190200dc3ae87f30e8e0f1a04fc09f0b9e08ac0048c8103ae09c413b82751906326463a858900b236142f985590aee15b46488c95007a086c0f7820907cb35943a1409f813e00bc643819f04560cbc1e387430fee1d64122c0091902) (q (ReplayFast.packedGroup 6 0x30425b84ff03222e4c38683190a322a2419b855117691c365bd84cf0c261bc452c8b8b0e1a1a1456a4b93932212c40d080c116f613fc26781910a320cec2a88b93176a1c345ca8ad2976b068454b8b95854a0d5a5c9cb7b0d6e1bc43968b8d86322a4a5c5c4cf0d4e0c642d98a8c96f719b43358a929323030418984ff032214640fa899094b31adc54b8a990a3e1a1436d8a590d4d29b61b28396859f17942f082ce94cf14643368a8903eb07d46934a658a3e1b94026470380221eec3814a6389fe0644365c5190d95297e33c870c8fc30d1c3f04a598c561b0a3ccc06d03091e160538ac88e3f250c0538a9e8c77146419e8d2283f7147c02640c18182142c0fd86f314ba28222a5c7850e3d07ee28586f314ba146c26381e7038e07140ce86b714be0d043e781770d12250431d82bd03420a8c28d853101ce03bc62284f7095a0d843cc8d3907460e941e48d0d1916152c2aa822703f6341a3ccc1a1010e2964645463b8342142c37984c70a361a244a082a3018614c42068759087e112c0438a59017a042c38b88010f32298c31d86c694c72e345c58c6d09ee12b405383bd06fa0fec5614a6190021e6252fc50b0de6297428d81e7038a0c7252ec6b70cda1b1252dc6b707c1254615282a312a1296603680711351061e40087e282ff061c245817e93ef1bd43ac47e18a3e1f821f7c46907dd1f9620f84ff0a260efc08487170e3a20043f387990f860fec243852686e311a41b84109814e105408447e18dce182c36f47df8fce1f923edc5110bce1b022d5c6870b561a9a3bac1630ce11dce28886c081830304255c6b7068e04c224ec6b7069204c628f86e50d0a1b72060c0c1143604c424e84a1868205dc3ef449d95b204c44da85131552058c25583450fbe12742508671027e050c6be8ad4895719b454c413186322a62060c131142e0304505830d1411030628b84ab12fe058c338813f028628240608a1489570c6450443ef8cd635f2098c3450fc21adc0ce8345065e0cb415f8521034204c455283390cfe120c4d8816305e21dcc3ba88010fea1dec40187df095607544a781bd05460fba255c17509561274552867f067206840f2851701c20d5c36b82a1054a17d414f8ad7152a084c378866d0b261a9a241c319152904c635b819d065a0afc0f2832f0a2e04c412787df093a056c25081750fb60ce433f82f10ee620043de8d2504a620ac4d789a30cd6143c3e984828fb71f6c4d247df833a148469486fb03811f6e24e815b094219c409f814315121f7c551413189fe1adc0ce832d057e14840b581310382070c06180ef13220ce418c8a910fb625024c8c31915111fbe3bd83568fdb12d4395470d88d2143c38647e18f9e096c070831303a91f7e3368d7c8fbb17ec31347db8cfe145c20f852b0f7a20043b987990ffe0bc4369849109b60fea060c66d01810b4637882d0887710ec61b47d99a6a06b23b8c5170ee11f4e0a7814900591f3e2908177033a07023d6c50f0d911e9e05381a68f3f0f0427b47898cca155a3c3c7370ffe06b426f86d28f07140c0a1815f04191dc669981ac84b7148412d404d868601320abc1ad02ae0d5a1b7c4e909c60dba3b6c46506ca11d23b5c8010ee51d8e306868a8ec320043d684948d171a2c34785568ebf137c165475b864e0d5a160c4df05811d6628d8451098a14c23aac7850f051d3e40287478fce1e7a3a0c0a707a51cfe03781848e6319e4396c50f0d891cae0a181828a6f115c29b47118dd2142c29a470d829a120a385c509089614c2384c5e10d6a1b02380c19900591bf625b84310a4d030623480c084a713fc12946fb81c207522a8c77b0f0220043e387370f8a15440d6409f88d2027a365c25302be1f240d686a58f0a1d02351c509089a14ca34ec7f50ee919c627f84b904a6060c32fc7c10cbb1fd439343258d4e0bfe34382cf8d06155a0cdc801033506860d0832505fe0b3c0e741a183422994167ca5d0de60b3c28586558d6e1b12329c0a7097601bc1bf8b7b030a125439188010f5906860d08a5b061a29620d0c4ff0342299c28b867f06720bfc4c8825302c61ef452e8801033a1adc3b982f1068a18be15f832c89f31dec3c088010f8e1cdc3e281ad09aa14a2192c1a114ce0c944fb833b0a2e064417f899102be06b439b873f10021f1c3de880714b20c3452d84f90de60b0453284d304a513e60d08a67064a27dc19d81910a2e0bfc4c8815f035a1cdc40087bd059e300c52e81e70d6e1b1453284f904a50c960d08a67064a1a8c3178a5c864b148419281e714c904ce09987fe8c0f1fcc3f643258342299c28b84ff0c0e264412987c10fea1c9c1928a5d0ca31484328432589720b3c0ad84a1030604fc1928d7d14c5181e290860714b919461a28d288c5f06742908345037633ec0bb833914b5181e1a2813086f70dec39b41a18dca0682301c0e308091736234850d090511fe234848286e30dc423f45bd88d211fa2cdc7c70f890686167868503421a9c28f8a5d0d761b1436186db001f14442e4862b001d068616784af099e130426384cb0b3606822ddcd350305166e5328a6314be264428984fb08ca1444530814308460d9423b8d530a49166628f83510c161b82044c175070e12b2043c087002602222bfc51f06a21b7204cc58d0ada02622a8c48b0a511516306860f0aad) (ReplayFast.packedGroup 6 0x15421ddc52107751f2e2328d4e8f77144c6a646fd8a261bf204dc56b0135022629080888f7308846ab41db83b635ba0d7c519035d08160ec82048a5b144c29642c583ba0b12104c1d90411090e0ed82428497076c125436d86b60db20f5c1d703d50fee28a83fa88f3119423c447588ca11d2295c5130a551b4e28b86d2836714640d941ab8a3206aa0d8c51903611b5628b86d48da3145c36846d98a2e1b62200c51508010ffe28a83fe87f314541fc43fd8a2a0ff20f4c1d703d11bfe3f986fe8d5f1fec35747b38ff61eca322c7fb0c891ede3fd87ea8e8b1fec3a247978fce1e5a38ec7e70e391c163fa8704826f1fd409b47af8ffa1eba3cac7fd0f291ec640087b08ef31de43eb478b8ef21e2a387c7bb0e1d151e3fb85468d5f1fe435746818fe21a022a3c7cb0a8d1ed63e885468f671f342a344e18f7213823d8c7b509c11ebe3db84e0892b1ec424a47218f661252382c7af092904de390813680231c1400846ff8dfe0042533c169035b14640d64a5f8972149e289852686e312fc28683708daf145c36b46a38a361a8a388c51f0e21067e0ed819e94b3147c69d440b8a3a102a0ffc1df03fd0dd61ae837486f30d741bc465788da195a0fec1df03f9084e0f082128a6b146c29a45338a3614ca298c51b0a6112062348480890b11a424243c986c20f221bbc35d06ed101628e84048a73146c29c438d86be0e32203c51d080d102628e84088dc7147c37146db8a3e1b6a36fc51f0dbd0b5e0f282d685a7079416941bf8a4206fa0dcc521037106ee29081ba837b14840de46dd8a3e1b72370c51f0dc1111626284448f9f0d043e741318d6204c24fbc4c51a7126a62908d2e838314840e04991870a12b2447c1ab09ba0fea3ffc383087a0ee2292c4b90a26061432f85248d17132c37885b30d4d17862f0868a8403147c342820081ab148406a44458a36142422285328eeb144c3ba47a58f4a1ff43f0c72502fd1c2e28d870a848b0dfc6a48399048a1e523e3c6850dd61f1628f82018d760802395c247072d094e28982528a53144c29442cf8a32057c0d6400f8e560b3c00781a10d621b943968131066a2ad4558875b1566142c362866d15151d6e152875b1a491cb6335872c8e571f840d0800f059e1caa1d2c3a5010d1cae3958ab5156e2acc152850b0de62a2c336830d0d8a2a6c3d3c6a90f1f0ce4099c2cb02660d5a395c513156a2adc4d382a504a61f143e3878106ae0ce4545830d153514de35a86b30aad0b3e00781a1059e133c26084c7099614dc55947278fea1e3a29bc513134e2aac55880730286094c1f7c65f02fd0b3e00783ef0b66224444786f1151619b42d586a7059e1b0a1f7c6f10fc2068400783ef134e2aac55980730a36142c29887a70a6e1caa1f7c513134e2aac03982530f821fd4393817f027e050c1f78ab08fc3003c18c8a8a8fb3142c4fb47a78a16083229bc50b0a6d1cae2258087128a02f43958aac88f71b9c358847a8edf200428b87ff0da511ee28f847a8e6f1fcc3b7472b814e31c2311c6f10d62147c342847a8917179c3614207840e122c24487708a6f146c0e385368c0714841c1843d0c05130e2eb86c688ef130c52f41e781420f4a0d4c52109d20d440dd40c188ca11da026c5210a1613240e28534801f1adc06081a9001e146c285804d0de6079c2638a5d039614c410684530252188c3d3872b066a04c454c472b82be064428c81ad0e6e200439186c5151a2dec25d872a8f4f013400786f30a1629744d1462383420cec54b82a51a120cfc18e420d8a3614d429884570395061e0a1820c809b003c06087a703421adc4c8851b0de6142c52e81e703921f644a88941099214c44d48951081a142c3798a5d0a36064428c86b70d8e2a645468a970bae1a1402685a30db62a242fa8d270c46061c39b47d98a36079c0e484c90a161bcc2988a5d087e112c3f089410d6e1f644c8c335066e04c41898aa88fc31adc15187e112a51e9e007851b03ce0724264850b0de614c452e80c103420cec3d38951128226444d4cd3908721f624c8c1a1001e1bcc28d81e70a1629740e480c10f4e0af44a0895106760d5c3bd88010e6e34b4189818f153a01c464547a786761324285851b0de614c40f381c914ba10fc22587a712821f660c885190fb2200439b8d2d035e032c1898aa08fb31c5c5488a8f019604223d3c2a31281055e28c81568f0f1724345470d8f1e1fd438d439b86fe0e6a257ca610e2d120e28287a6801f030435b81a10906003c4d8815f0e1a1cdc400877b0e4612bc25a8ad10cd61cb437286f115b22b5c19d8b948e1b064428c8d2d035a2a9419d8a6515b112be395818315a204fc0fac4c107dd003e24180c10a3213fc00784af0916122425884b9096e2dec4d789a31352143c1b88a5d13561b9437889b513660cec3c3842910021ef4295400f8182120c0078a6503ea0c3454c41f58676298c18689a2801f030424184ff03221adc533870d03ea1f64098800f066a130453189ae8fb326d4554833714c507d606084830e1a06440d084ff14ce146435b899102620cd400784cb03ea146454e89a500e6057c3ec8184801f1b9435b86850a3e1b6c353831d14ba003c3614991832214644da8aa902be050c2dd8d268e1b13fc0c88519067614a453187bd134a200439b8d268907120c18989910962)))) (q (q (ReplayFast.packedGroup 6 0x7ac01980390abe15a42b28df30bba09945db8b7d174a01145de4c2d8a3e14841568be793fa0cec53c45dd97362f9c6358c59008b11f402245d985620abc28e851b175a099461685650b7e07ac3a687070bba17641e5861708be30a26fac059041137ce6308265177118ae2c6851d0a3e172431586109be316241044def84ce0c6428d8521039e2faa6f6c30b039d37ae18683529bd30cf4538493f832213fc0d349398a3a146c540841514fd24de28e851b127224f449b841d0bd624fa6f3c2d9066137962d9845a9adf12c46b74de38cda1b226f0c51d0a4227f40658a7298d3146c29081d084cf377c1334c5198d231426efc51b0a42377618c81ce9bb70d5461247578ef21d5a6ecc05b01e124de28e851b127a24e420889369baf146c29081ce9bab128c25284a7092e2ebc5dd8281093131a663482931839099e5d3826709da138c17286c89ba700dc0f44cef899214d20c4c1891b452d861bf841707f52d7e2148b5e8833104c20c8b6096bf10742178b5e86f313042878cee808b0eac2b8804506f135b620a8d6c87ab12cc1ea456d8ada15d43534dd1896e105c2934dcf896e14b2300c55b0c01341e24384910a4e0dec0d645f3900a201c3a3859b07f2121c29345cf8bf61f9c33f8d068af701142b883ab06ed09762e7857904ba17ca16bc5770af61b0a00fc13d05ad004e009801f02a537360f08213004234aa0acc4b102b1372e053810c9ab310d429846758a1e19d46ac85bc9b93085c0d04dc78a0e12f429a45e58a1e179433a86c09b8b13442934dc389fa149a6bbcd770a510bce19a8a6283bb07640ee82f29b3f367c3df44d78e7a1d1c39d851901960dfc38284d707f5343639c80a70a0a34326e0c4db07f136f62de8dbd08fd36fe23f85bd027a36f602781509b77139c274832e9b730934135432b867a0cac31d4763814e32c206bc0d701ba00b236fc6dd0ec61b7a6dbc4b90a5136d62d387790e99200e0b48191067a200c0d641bd833a06f2533c4e91a8906664018a6681bf0e2c06f840482e306640b881ba98df13ec6374db3849a09b23ddc5110be21b1a3c5c4b10a0610ac05385270f761efc26e87951aa20f4c3c584789b6317c41f644038806117a6d7c19d1a8936b60538365194536ae126832898db17ec36b4bb582ea2ed23f3c425077e0dfc3f3488f884a0efc4478c6c8b77050c25a81910b7536a607081be8a7313142298538830f140c0b181869b4f17a43614da586ca33f26bccd7903650f56280836507a916ee0b485bb14cd368e09c817a8d73057c2dd82ce8c8f116c3234591809e1ae21d6c4d30a510bf636b82fd0a4d0e8e1d683a30959163e2c8858f0959368627d84789b3f1e541e94d9d8cfe1dbe3b785269b37058c0c14d9986ca03026cbc0930485364e12682689b2309341984d8f898a14d26c6c4330a55021e0438c709b0f029c1b28cb48edf1dbc3de415986f635ba0aac5110bce0f9a00bc159002e05523f5c7eb0e751fc626585b307611e2e32c87f080230db43c580109b0b057c3384d8182861dd26bec15f1af7050c3384d4b9a96094a6bccc9b07fd35de64987bc9aeb0d8427b4d738c161b826b8c60b14b135be27d852690070dec692432b86561b5a313c59f0c4d1a763bb869d03de0b0640182c094b7067452d4d1b8196346c1fe4d6d8196041a6b3c0cb03551ece2bb83768c77064431d47af832206b21c6c38d09591ea606587b287ab11d43d483d489871ebc1e986a90985349e69381aa9ac7042430c83d29ac3352c2944d5f8b3614a26aec0cb1985355e2f385e506ed355635d86e29aa714dc3604d4f8636003a6a6cc990f7d34ee2cd852a8bc317942f046578d06195a69cc37f0ff134d627d84b108460d946224d3381be00b2637cc6f08f103ae0e080e781ce03ac01644f189e21b22698c37b0a4d34be37286b10d0a1b6a166c2cd0cad32ce0538cb29a531d1c3e14d2789220fea691c4110ff1347e2fd83ff07fa124468dc4dd035518361c1845e83e3183c30681f09a1b07b40d34c99814e3262683c747100a1b5a368c3f90e9e1b42641c65d19052006400847899df19ac2de44f189e20fb22bfc6b10afd321e64387ec993b0d4435d86dc99371d1c39e4c998a0a07b43ca81a709ba0f4264bc4db0da1325626f86d2849f093c1974c939ab60b7c160c2c10c75323e3748c8d8d621a441a686dc8fa312f43e84c89833a0702020c0410101008e0118150990f01444044c838e761e743e64399898207d4335813f0b7a06041b1849107311f562d585370d891ece1bf83fa8b4b16943d987d49903131c37b853882f3142c640417382f205ca640c4c70de614c263fcd5308e931e627f852903221ef46ad81aa98eb01ec26585b90ffd31be6a887bf0a5131b61b280c1079e1ea63cb87a8988b03046a887bf0a4d1cae28083650e5603025dac17100592e4e1a88130971715ec1bb4b7b89ba0fea123c24707311fc62eb86c28f6b14140a187f08e071c0c3da4ad78ae20dda447c61507f1200610581808ffb1ac436e47fb8d621b6a3fcc3bf07f11fde27f8a5e8feb16f423f814f06ed1fce02783768f9f03843e747f186ca03043d580510fd91fae32e87ec8fcf17ec1fc47d782c61fb232fc65f04a50dce1b985bc8fa3141c298417382e600b23e6c515111d19c6289867089f3144c27c45518a26) (ReplayFast.packedGroup 6 0x1d0a025c05f0462020c1d78c5f01fe24da01dc51d0a42012a01cc51d0a4218ac01c8c2b173200ec0258bd2807718ac0db8c1b00761d94023c4e504a900e62af81eb0e86139401c8b89008e09545bf404786aa0a5c5c840398abe07ac3a287670a3a148401d80470072012e04a804a808f147428d83df0c5a047c22f40398abe07ac3a2876700720aac3108c2917a206dc60c403b8b92147428f82950b2e1844309862d055600e6079803a800700046f7800304be2eec3158bb90abe07ac3a18d65005f00bc1448baa805f16141048059051e2e8a001c00104ae0a846f7826704de00e43a28767000603cc15580390e8635940178b9d007b046c5ff402f8c26147428f85d10512184414785810b1a001c30f8bd51bea3072003cc1b1bea2f4a001c3550a3e148412680390e86011c0178d6505160d4c1468bd705da24d2000c2571bde147429082750932000412f80970006001c01e80f10516016c1aa8b90807b37bc12b82750932000412f8003000e093401e8355008d00f601e83e50071001e0798007055618645cd40478a3e146c290802f050a0d4c5f6830b03a500be28d852117ea00bc5c8403d8bea0a8428f8521040616246bf829f05da0d4a01cc1d7013607a40f582350072157c2b284728077146c290803b01fe00bc5e3403b8a3614845fc802f831e074a003c0f3023e001c155400384be12640018007055603ec0828bd106aa0a2c62640078c3a186462e4003806607a43a687070e961c3c1e3825f0932000c1c7847d000e00bc0798113055601d430c805517a900be28e851b08be184c15580fb0a3614841aa802f0c7a0c7c5fd402f97b20a2c62b4007879602cc1ee80330a3614840e88bfd17ee15941b640038a3a146c2908003079602cc230861303a22ff42df80468007147428d845b017e1162000cdef04ae09d424c82a104ce09ac00087430e96359427283c70e1e000c01d856b007a00bc0458007072601841ef810e80c31be461440078a3a14841b683cb021e001c07980fb020a2f4404a80f100a601846f88c18800f0aac03a861d000e30a42e3824a821f147428d8459047a02fe30980f30555022e034851d0946146c24b838f07660edc1ef863308be03cc091811300ea01545e3402f807600f42b5849901160e3c23e802e8117043c1b682e10c3a02fc1ef80b301150b86087851d0a360aac079823d0116106c2188b710bd62d9a11ec51d0a360f7c22d408b8a3a1484045410f8a3a146c29083cb017e0aac079845b021e022e6148b970b8e067c1258bd101163762087c51d0a3610ac20a842716c502fe28e851b0a42184c30e845918522e5c2e3819f04962f44045804b821e3762017c03b071e0db41e586f9171230ac1d78c290c3a0aac215823d1271000e000804b07c615dc1bb838f017e11f4001400183d200040f540038aee012c1f183770006171c3a184e5005d02fe1c7847d0006171c01982e1017e07a2001cc2b0756000a23ec55f0c36160c6da81ea85c30e3c01981e90e961d34387877905c2157c30d85830b4d0b861708c2b07570e9c614861d020a0aaa170c38f0096092c045800700ea03cc05c403b8df2309a017c04b07c60ddc68e800397120eac61540018ad2157c2b5853f0a7a15640178001000600cc01c847d04961d7439b803b17c6316c17082c5189500ee1f18377094a00ec632857b173d12965c083ab17c912660eb87690eca35a4272809b03d207ac00080330072156429e855f0ad21594239825f049611f66138bdd18620f8c23e859088e71774630427584ae0a846f7826704ea09a2022c1e9008a07aa18fc31903a509d625184a50a3e129c290849708e609d41aa8499061a0c7c1a944738abe15a45dc8bbd0d362f02022c569177a157c5dc856b176e00cc01c8b7d008a2e9213ac1eb0e921d346ca877917822ec413a8bbd07e7193c32d42758d3611cc5dc425789461294253849704ea0fcc2ec825704e612622eccdef07e631643a184e504ea17646128bb3036e30b45e7828318a530b6140827f17ad2ece5d98b50984b30941408c2e9767024c12585c11baa099462845d998b21d0c2728d650bb2171c0cf824b000e37c45a8cb5104fe09e45e54b51979e09ee13d8c1687e709d46f78267175e30d41f9826b18462ecc3a18d6509ca29ce5398c4105260a5c60a81b7179929ce2e3819f04962f3400382911be230521f9c275186a2ebc6f7825f187e15940f587431aca0a2c142828d179a305462082ef80b237c213ac4ef09da0cd46a18def185a0bbc12b8c590e8635941f9827104ea2eac5d1893580b208121f9c2ed055a310a177cc2d1bde13b42718baf04be30fc2b281eb0e8635941f98c15126a0bbc61982dd0d9124d66bf82050b120164620828f17990fce12f8c3f05120a1c6208bcd126a083c2b281eb0e9a1c1c3a5870f0a3e14841f98617948a176e19c8a2e87e7147c5f883f30bb6032c4b3833d12e5176e28e851f16a20cf459043f38b7e159428e851b01e6046c0918b8f187600cc02a80750c2e0fcc2ed8423169d24d628e8de114e624d41f98bf1024630ea621c51f0a4227f46f48a78985b37bc1338c2d175e09ac6118bb30e86359427286f9188234741218543000e024c1048bcd052a30525d9c1d7094612942538497013607a411a8bb30072310c1f1803b17bd31660eb809b03d2)) (q (ReplayFast.packedGroup 6 0x30445f586a103a6046c05f40578446015c01f805f00fe046c082405780ae1a845d04057817e043a021c4ef09da010a029c03b09de13b416c8043865a0a141984039800e00e401f8049012a011201cc001008a010c02280010d4200f40fe85790071012e6eb8bf0808730846238217043a087c6088ba10086319a01dc5210a3e37ac01d8215000e000407f8bf51bae063c5c8804b1816088c1138c35189e048415e863f18ad012e00084ed09c6012417281fd0af21b2201dc04b00762fd2025c51b0a42015c022c001034100ee03a8309007500de09081d0806715cc02481fc800f00cc28d8521000e37745e34007806e001c000851f0a420114184804b00a62adc19d8a0c80972fd4605809b17220684111821904f630d2022c037000e13bc2768045065e0cb414382db00b6012c5d3405b85b60004634805b022e01841aa8baf034a2f7a030cc0b182e372461a4045806e001c000807517ea302c04d8c691722045c61a8223062e068201bc00709de13b428d852105b20cb418680751bba2fd2003c033000e0b8c01b8ba3034a2f0a01bc00705b213bc276851f0a420c341a9828b0661001e0198037000e09fc5e44007806600dc19a8001008a2f1c0038b7f00c2068410c8b5080c3146c29083150566074a022c03304fe00de01b8ba717462ebc5d4808b008a0a2c14b8743175a2eec27286f8806f02ec01b806117e22f3404d8b8f01ee08641488c1481ef07a43a18d6509ca0a2c5398c2280c3000428d852101ee2f1c0308057034101861128223042e2f4c5bf8061179503de19a80f70446022c08881051705022e04d8291011503de01b81e90e863594272828b052e0a440ed8bef182630bc04d802f171102ee5f58bc918120a2c14b8291180e303c60281db0eba1d4c04d8b85011600ba04dc51b0a42063c08a81d28067377c019406186020182021c573046e010c0fe4061846203ea023c273066100ce019804700020acc00740479806030c019812b17e2000427784ed0a3e14840238317061a1a840d08353022604141428de680672e9c0198bff0136000403082bd09de13b413b828117ea0cbc184807480672e9c000809b006608cc6b582bd18062fdc5d384eb0946138c24b863f0c7219045fd83b117fa0fb45fc8391079a2ae2019c00117d600cc5f780bb042a374c3a18d6505de09c45f640bb83420af41388bed0436300c31f8bfa8137000428d8521008e2fc419a80f71256253c531891b062a003a019cbeb006e000427784ed0a3e1484120819f0eba35a46e980bb042a157c2b4856517f630045fe8033008e2fc416e833502220cc41a940338c6a0af2000c001055e31a4019827f178e00041578c6900660a041398bef17fe067c00082af0072099463482630cda1d746b48ba718022fac2b4809a806700cc277830d1a8a01d45fa40338066000205fc0bf1732088c60640bf844a02fa089cbed043e2fea082c21517d6085c1128bed01f62fea000cddf0002041428f8521061a0d4c5fa411182220c045fa411197da085c5f5410f98122e3c1138c3c800313bc276824d0662000416c83190a3614840e78bf117d6089460186a117f5041627784ed066a350c07fc30d00e903ee2c9805f042502fe1148b84813700dc05d409797da2fac10c8b82812b022c60a8b8f04323022045c08b042e08745c2408b970e088c602405389de13b41f0403d807a014c60282251835014e10f8217181900f66048c3d04363052000c03d055a000201ec4ef09da00f419a8d43007500f601e8001055e31a45fa8beb04fe09cc13c8bc717de06dc5f6400180a600f400080a10a3e1484134824d01160be41a9408b8a3614846ee804680c318c4601405b8a36148402bc315039d014e01e8001014213bc276805718d2018402d832d055e09bc03a8c491816374c62b87491b2a1afc0298c5480eb148403a833b0bb501d628f8b290a3e148419b8a4480c3146c02b85211bd9015e02b8bf280b713bc276851f0a4236441a94057800200f45f58dd30e92365402582e71802014e2b483f2809706945ed403d89de13b401e82d91b21011e5f8835517e900f60f9803b0002147c28d852114ee27f453c803d06a629c45fa81cf09fe35dc0d284b117c2053453a403d83e600ec0f9852113fa146c53b8a630616265a01dc51f0a422f9a019c51b0a420abc0e8402f80ae37c2003c51b0a4204940e840038126092a000cdef04ce095c1508001000600cc0f487430e8a35942728767000e00ec1378bbb0c5600bc5dc403b84ce37bc12b8001000600cc0f487431aca13943a28767000e097c01cc4ed09c6378a003c0690542075c1358269007200ec01e862b047e011c00380fb17a61ee45e540078b9218ac28e851f0a360aac30986110b02001c3dc862118320f7c5f6812308bd011e31580690a3a128c28d849700960aac30980470166044408983b917f22d7c20c8a80808f24dc023404b81e6041414b80470c5a0d5462640478a42147404a80f100a6172428f851b0c2216041048c1907be100a01ecc1f00ae08242a18d1c807700ec14a829106aa314a01dc03b04aa2f5a01dc51d0a3e17242cb86110c2618b415580fb020a2f4201ccc2f0c5630ac3dc8c130526376a001c00104ae0a846f78267000609ac1348039185e2e7401e803b17ae06dc60f803f0096318c2af81eb008e) (q (ReplayFast.packedGroup 6 0x70c06d81b883d315940f484628acb132c26384628ab306440cc42438486362c6bf45578a1e17943c486c0871b298416f83fc80cb01941c645478d62142c37486c4856319fc17a4037856200dc32144af89fa10ac2954109895e0422200c50f0d621b0209dc13b02a10ff61ff83fd091e325a0d8c1b1035e124424984dd09be10043a786d885cb0efc20a80cb0a0a029c0c881ab05ca1ce439e87950e3a358a2a1c6bb0db51506287853f8cd6195229ec457190114d626386ed0a6914060a186b889df17ec66344ed8676125e16f8d5b092d0f765308d5b07b9121e3a3848707fd0f360658d5b14c2102419a86e10bea0f32275c33b083e088e20487bd04450dce33784c106e506f60de861689cb12c46d043e589620f920acc4b302b10e66287839889af106c26b44e3896a1ed2253c4b5100109162078244808b104c02243c387861752252c66b06e1128e19d85fb01ed10660b48418863b0cdc19d8b3a8447032c20f831d0a5a13542688487035e326c11142e581960b941fe449b8d0a11ea1e3c0cb083e0c7429583350f7a1b8c6ad8a610bea0f1a24cc43308f3324c23c419b8676066a24bc1af0362137c246447d8862373a18ec41f0a5610243de407b899616cc353807b06390ed620f80cb096e1bf41bf87bd076a29843e6447b868e355207bcd5b05be1b5436b84df01ed0eb619d877b0f0213e416f859b075a123223cc7bd0a550dee1bd852a88eb24ec0378a7a88e70934157826c85a31adc16842d385a6196a233c6d7091e047a217c7230cba356c3e0842e88b3166c0f7842f9b6e135416744278972057c19e867f1aee00e426a8770883319fc3b8440b89821732204ca611ab6032c201c1b1035e12445bd43f388d635d21f6c4330a5908de11b87bc846b18dc11a43eb8be21b221f2c4fb08e90f8e1548aa687c314743cf4389871216721efc0cb1a3d0f1e1e3841f1a350f7606583cd9a360f1e24883fe87730d1c36f43b58e7a356c3a387bd1b8a0fea1d7c3bf0196349a1d5c4ff1ac224fa127c2af04250036006824e85c3050c23c40298be202cc1704019803200a40a843a78cf234da1c8c4250fce17ec1df837f0f3a1b441c3c4d90e090db61bf84d90e410d0e35486c486531e042cd8dce864310bc296431f86fe373c3de8a611a45084e19f8212862b357c3c0430b854a0b62183c2af001d0c060b4833703610bee1578d9283c307940f08306837b0cec0de42c78cf2027a160c2c705810be6388849b036d0b3633282cc85df087401742ed8cf21eb2173c5770aea16f2172c7a10d4a06aa170c1f3057209ba16ec1f31b7101ee254849b0b6e01ea095c0d702550b6619b816902ad0b4e2a387e8849f093c01642c1867e36aa14cc40f1a710a5619f8cfa85230cdc593427386fe09ca147c54b0f550a2e19f820f056a0a7a144c69313210a1e5ba8477163109ce06583bf04e50a161518a8484ff1a441a18d5484f7131421c853083cf09ac13485d703cd09ce0d88c9b04e509e62e983c884eb10546a44273882a0fea138c427077e1ea2133c6ef068e35c204fc4bd013d0996262838308720eca131c4270a81097e3bf835684af1a441a68d7281d30e0c074425586760cdc59f424b8ea20fac16241fd8d621b9c0fe847a848319dc3338544847f10f461b407b80f60ee20ffc33b16b5012602481fe847b266c0388922846f0b7c36b42358c5a1b6a118c2d706e908a625e809f171600ea113c3870239077e0ef81e304d108961d38ad6827b04f416d82d28447032c1fd421f8be61b5a10dc4111b85036606c8d328433093454a41ff8afa07fa10bc73b0581084e126829c81db14741c1811c81d303a420480ed0059082658e806f12cd07f62f086c683d72334468802c83d30edc30683b483b715dc2c841d986ca345a0ebc42306ca31fc29341d386520bec14c41bf80721b4a0dec337165106864a881a0836f1ba43fe40af86be11ac25640ab815602bc0164067870e019a074c0e90815067e42f88610059063e1a281bc831305dc1a581be82df17ec209862482b314046cc415589fe35da09bc467026d044628f8110829b14246ac405d80ba0622097c34114b5049625884fb188900ee25e803a82431adc398411f8bf6370436a411d88d204ba08dc41706fe0fe208bc19d0a421adc28884f6822b06740dc4113877e2d82088c46b06be133c34284ac821f19b43614105897a141c2de40618892018207fc4f50d8d03ee1ae835f099a0eda07bc493035902562278094817f0c8427b40bb8d6e1b1a04dc0a71945025e04b8411084623c204bc8f9082e23ba04ac35d06c20552045c4fd08220efc6cf8d6e80eb1e5c3e1406186ba0d7c03c84cd0765017e1ae83610a22179c1f6405b86ba0d7c3f8405789821202029c4cf08d60d7c344816f0959012e0ac81ac808f240447b8365121d01161bf850509760d940a180c10e561e8c530888e8077141c240403989a6137c36540378c1218142ab403383ca078c1984001862e0002003c1d90f71000601c80070a36148401b804b007200ec00380010066047415e804717d62fb4601863f17f6086c0d040338096001c00080330089011e27784ed05b2011a019cbed1706025c110803317f5011e023832c809700e401d84ef09da09e4138832e807300040d0831900960c3418c803900a6001c28d852100ae) (ReplayFast.packedGroup 6 0x12e40608363000a2334468815907262cc43fb8511086e0f043df80df07d207b405080b1015a24fc0168a3b08de045c59340f98a3a13fc2ea89d5097203041b18005119a23440af8a3b01c603e459681591662144421b83c1080e101406f83e907ce165424f80b1015a17b429b870109ed03e600285d513aa057c51d80e30926056c21e8c370b2217d40e08335006a2d04048c349164d00d611b8252802303e42ea89d50fda17544ea825309fe12e411d80c1002200d41f740118baa27540b087bf0476139427f84b901820d8c59681030ace001446788cb01222cc40088449014209842f88aa6812310443df81ed0f7a29842ea89d5092205740b08d2307f6024407e41038baa275400284dd077a0efc598851108920fa40508d4b032903e627f85d513aa12e411d80c106c6139432c8159082e2cc43fb87bf03da03e426e81a7014213c455340f98baa275420b87f70f7e07b43de8a6106fe13fc25c823b01820da4272856708ca144c08d8b6101f2024407e819302ba04dc3d887050c9e1b3c2e185870d5e1a02048c08d0122065207ec46509fe144c00280f30baa275446788cb0dfe1c5407e81ab0e06193408141ab89fe144c2e181038f62064406840fd8972144c2c380d102be1c1207cc05502c2060207ac507097a19cc08285930fe9010628182e0800b0014020896d0baa275407a8b3d09fe12e4218842b04a62cb459887bf1aa20b842528b3881eb1794002c0f50de6001207acae9000a2c9c01fc50b14b9007605383af0e2e35b2002c005166201042ea89d5167a13fc25c87f70f7e35441708b3915d214345938aa70be20e9a002c0410baa275459e84ff09721fdc3df8d5105c22ce400285b712d900161e585d513aa25b4596846300de007407a803f000903d62ea896d0796118c05380f4803b25b405383cb08c6175400e80b901eb0754652401d92da17544ea8b2d00de007400a80a981020012020c5d513aa25b432c85e11476057c0c880f9008201bc59680a9167a13fc3fb87bd0f7e356c0f681ab01ea06540d38b39027e12fc287847e815325b42ea89d5008201bc596806901f2178451d865901522cc40e58444815306442ea89d5014e02a459c8143096a1f2c0ca83630e5e09941d78b348153029c28281910baa27540af8105013e0d8c09f8c9909061ce439a80a903561e5c59a80c307a20ef469f404181f2178451d81910baa27540af865912da03f459c8041166214140538103020a027c1b1813f1932120c39c878d0e4a1cd405481ab03021e5c59a80c309760f441318b2d077a34f2081c0411662141407c85e1147617544ea815f0a4a2cf2020c96d0bc228ec07c80fd167217544ea815f0cb20dc459684bb0082060409f840a808325b42f08a3b01f203f459c865906e206442ea89d502be1c8c32e8d5b0f82359c0d587f7166a030c59e8c39086a027c1c58041000903f60c885d513aa057c2818143096a060439187250cba356c0f68d510f82359c0ca848301821fdc59a80a116620d8c59e83c10a1210d41f440f98bc228ec0c885d513aa057c32c896d01fa040c59c8143096a060439187251ab607b40d580f90329040e4b686590bc210342ea85d9167a12f428381cb0a6503f60c885d513aa057c037810301fa2cb40d5873903da065459c85d906e22cf459885a7013d06562818143034d004628181ed1aa2069c0608193032a159c00845e5881a05e2009c01300811786593857f154d1766218842b0bb1102e32c840a8bbb2c9c574837d8de60482131c5d513aa0df41c18b2d0976098a054c7350f2e1ccc39385d513aa09d45988371165a12ec037841b015109d628280a704e9176e34286ed1939171e0ad85c68bb32cc41b88b2c8bab0c6457445d38cd606322e8c1c904a11736695810e822b05ac0e181148b9305ac2e3c34519111706336857c8b7f063c59345b7894a0de40fa8b3106c604fc64c45a7827e120a2cbcd2b0d8506a60b581c5035107c60f88d2e831f03840c7425f8cba097a2c9c5710d4d16460ce8b2689e314442f884f082130efc08483fa8b1b17a437880ba831b371c0c6809e8acb050c039856487df0fbc294433383220b620f2c1e503c60cca2c1ca2106ca289a253c3cf0c2a0e5a0d9c4d703650e6e1bf8515097611940a18503094e060432c87230e521d843c8867b0736167c353458186fe106c0658d788afb14442f88d368593198c1648656846b142c11a457b885214aa197c57b12ee0cbc129858312450cbe2c0857d12f225a43de8d5b05be324c165893112de1aa41a2832e8afb15ec4bb8131066a15f4498858314c6248a197c96f12be0cbc4a6457f833a15fa2c4c5e90de2043a2c0c58112dd0cbe12682c112d20cbc696819d1261160e18c895e8b03257c160894c8af715ec4b745758d0a151e37687c4836f151c28586e90d6e1b1c2ba81b70f0e296211ac23502f106a60d48cee8aff0d146a2457d929a25bc1a88dae8af71bcc2858a5d12bd0f66342857e846b1ac4342823507b21b022bcc34d02610e361c687bc875b1dec1d6855105be122464a447582ee06ee0dd86fb038108f611e847500e601b44ba423d847a279a001c5c1000515de2f582608ae7344467c852f1a29131622984c50a6115ae25d873e8ad303bc0ea81888acb1e940ac43af94c2356c0c883ae82db080c14f40db82da))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc285801902c21ecc361405184a2071437980a3001e014418b8329002e3372028c6f302f2058c07a894d113a226c55e82a9097615ac569872300a208d421f82df15aa2b2c28b867f06da0b2a07ac6f30a1603d406382a900de04042188aab068a02f41aa8cb081eb058c0bc840d098e1bcc07a894709c60e6c4a4814d129503d60b187ed0e4a07b439182df028605e437982a907b203d42188ab915821d7c24140f5881a131c271839b05221c2c0a68acc81471bcc28580a3018f250452e89448147003c15081630de6142c05180c708160cd419c83710262297455b40c7862e2a32051c2a102f2103426386f30e1605341ec80a3157e2b042038aba8147058c037840b06722b541cd8ace802702441f3850b04a2071c0e28943134a003c3798179098e031c07a801301460f6455440f5953a01bc2068889111a0de40fa816106c604fc54f8c990fc1004e4d28943153a01bc25d8aa30286140c00983e3089610fc54f871f01ea2a82009ccdd0026322a051c9a512862a740378179081a131c379800f042a2224446850b0542064c0a68aa106fe05843858aa3154e091c1b485fb021a06ac051815c82c30de4335837302c20f6c2d78d52835709f41178c9e82c30de4335837307b61a9c6a386c082bb26944a18a9d00de222c4438aa302860e6c0ae81610c8a1d441028cd900263212086c37f00de12ec08687170e321c6c53081ed0e4e19741fc839909ba06545514193928601bc38f80bd047231c2063c1790de609440078215038e250c3ec85b913ee10e455383e30e3e02f45508cad19760f6455485fb197a0a0c13b827d194232ac65480c70b0a090a048c09104a20f9c0c980f303960df40d582a9066506ae379833702d213242858531081a06ac385814d13ee2afc56681911a5a0dfc06585810e7a1a9454b85f50e8e202423b83fb15a6136c25982cb09ae2b6c33d87fa83571324285853103fa1f6421f81ab06322a420feca9714ba2ad20d5c337081a10243c980cb03560fc407980bd0a3211740fe8ab90322141405383bf177e130a0fec0cb06021a94404873d0e8e0fc419b816901e60dfc13883fb112a225c26d82cb03fa0be21bec50b0de62a2452e8a9a832709440c981cb04cb0c644a0419384a2064c00781c904530c5c4d1419387ce0944048826502fa072c1be81930a16046c5498ab10de629720c9c17d0396064c696873d0e8e1bcc28584c50fa21134220853f156e2ab455587e7155d064e25e817d0396142c37486b1032613143e88675089a08a444283b915150df628586f302f213142268441153a2a7c55084bb008a2a8c1bc866b03ea04fc02782e10f6610041fe4265812205f41f3843704ca2b4c54b837d156910de0be820d8a161bd4106443193ee2afc20dc44b02f1102e03784bb04be0612048c09104a2353c0e5440785520ce417287ee8123142c0488a0f0de61312048c251039225fc1f38a0b02c6146c1c786f3080e286c35881790d0a1134508809109c62852203c6f30a16101c50c820d898e0832203c33902f211342208a110b9e284a201c78512a50ff619b833b15510fa61a981bd19f50f9e188800e8083010405682d38ace0b4a1e9c673090909d61b18274878b34941e0c7bd1ab634b2161c1b305850ef60b581c30ca10eee0b4869d0561095e3758256835b10840d642e585be29842fd842108cd007620a801c8213032c15482e5092204220d6c33b03590ebe3c983d2836305ac07081b8835b17ec0d680cb03610ea600b8cd6848f140c25d824701590e9e0e3853c820712cc0658102858f032c20d837f02be320c2b541938a1614c43888679032611dc163814f0b7a072c1ed84530f6501962ef8064851f050c0378159051e372a114c02b0036054411441938cf210020bdc021005605ec05740f586ca0912048c37903ea03d40c980908727072429e438d832212d4280438b8972058c3cc438386f219ac28782d70fa9068e013802b03460fca1b8ca8d1526138c547432982862a4a17cc95315822b241398ace85c3064435c4291958e10fc56142659366046c55342638eae16a2130c2a306ad06de07383ba83670cec07b41ad8d4a202439e8747019617ec1fe41ab8f361ce42014193809e04ea09bc1d503a205ac644411b866e16ea081c1690cfe0cf40d940fd871a35ba07cc32906ad037e64b811a816314442f880ba815b050c06040918a1e11a40fa866b06f21b0402783a10f650046008813f0baa27540a181f5167100460088b3d000a02b45a080b11476071c04882f88163004459e80ad1682233446880b1066a06dc14840b1832217544ea8011167a142c00280ad16821ba42628b2d09761ae2056c5d513aa004459e8005015a28ec0af8191067606b439c8d5102f2114c2268b2d166205642ee8b38815b004459e8005038e16fa008c5d513aa2c9c0568b4100ee28ec0ce801115d101de19d8a628023004459c8b2702420de41b181f5029e130433c850f1a6e175c00085d513aa094c3e0865d0f7e1e5435b8469097213fc00288cd11a213dc1d083bd16621ecc1e78411166a0f143e9807703061ffc0ad8695075102b6593801116722ba43728120802317544ea865f0baa275400887c104a500462ea89d5097213fc002823b01820d8c0088b3501f2060403480ad165a0e0c21e84cb076502b627f85d513aa) (ReplayFast.packedGroup 6 0x2d8426886fc825b21e411485530a9e21dc30884ee80df01bc096815186c211ac08b8056825b08a420f8151108a35bc3de8d5b105206446b3816910620c3441b406f8302018402b812d0a4601bc0ea825a80df08a40a88061003600ac0a980210102148c0c188bf118e01bc0a181d518ed060e25c841f0a460d0429387c10cba058c25c8d9b028615ac47941818a46060403081d4830304b426581ab00ae12e4114841f0a460d040a885270f8219740c084cb09720d741af8143118e058c1c588810b720edc0348184830319440ad8182825b01842918229003600ac1a08151039a054c0968383030221b40a18cd70dca09a20c0c4b9083e148c1a085270f7a356c0c0412d8972107c29387bd1ab6006c01581530a4607340108081025a06060af81911acd04b6432886d00de0a4202bc0610452207c20f82470152235404a87c10cba04b441e84b900ae218c065815f18f1015e25c84cb06ba0d7c0d588bd02c60e2c43d85b9076e01a40c0813f00ae050c46d412d8452018440f824711d202a446a841f012a1ef45308d5b0996144409688ed07be0b9443181ab067222f2096c52306821b3428f868503fa1ac41e3839a8153148c4748229103e0e3c23080a9107a04b43de847c825b0dfc20f8a61032a0ffc5b085fb09a223b41da812c832b0b7c53084cf0196218c0fe81ab11da065445e40a9871e207c20f801b004205f403780a8848f01841c1824711a90ed61fc87bd01960ed4276815b022223b21fcc41f012b0d7404a4383888e016a123c81f0a46006c0158021071e091c41e815101020754037815311b60a460a18c76848f0c64455412d83fa218a04acd6f06f2236a030c12d00c220f4114809502a2236c6bd835d048e23a41c18890848f057c43181ab0996235420b87f70f7a0b7c530849301be091c47640df8bf6037a04ac12d117a04b4030883d02c605446bd88da80c304b4291822900c223541bf84b7082e0d0429387bd1ab6298416f8291117a34b443181fd11da065404a88e88523014c00088aa832b0ce408f412d85220c4c1fd8523039e12ac0a8852308060d04114812d081a113c29587bd032a128c4258d7d121906564268d7d121d04b600d84ab005605440a9852308060d0411485530a9e025430883f90f7e1f040f6865d025a10746698cff0bf608cc426412d90962434258819102be06540a18c790302028406180690259100e1fd84ab052208a400d802b08060c4c414815110da054c0a1826904ee113c432841719a509a643c82290aa6153c308826910ed100e1fd82910a46073c029800110b908de33f8877069e0ce42fd82371add0a4620184ab0452102404a8290881306444698275067b0cdc0cc42918a460d041ae8291002217ec1bc82c3118d0a460c8833d02aa324c2138199096e1ef4148806106510a7614e824d1119100e25583fb0452006c0158027004221e40cf852306820ce4201806110ca0dfc20b8dd10f7a298416f8095023e21da201c82902a2058c6bd886c82a30d7400d802b098214342de815100af143402b4401868e1aec28f836108d6299c27b437b9a5a10741bd43fd8286366a1fdc36108d6045a1fcc253052108ce11988b886931a143758c9c816702cc2f88472845b1aec116834914cd0fce2978ce287370e6c43c43db8a1e0d7400d802b07b612021f8c4151ab90f9e2f4864287c7107c20e882486a3070c0b5835087b705442de435186a236a21e9c1c31b510ee620e8d6f0f821c9c3df879509f612dc1bf83bf06ca129c18f439b8d62068a1c1c44f016615da1bec51f0a161ac4374804d0345075e25881d684670d7409f81430466243a1b8c90d04ee23ca1b6c7bd043503ee03e85b901f50da669887ae869f0d741bc886c868313fc281826286530d741bc88f28603071c35142f9921e245c02288f685e71bb437b891685c717ec2b942919ba214ac41f840d083a016c42541fd82d604420dac685036a07f2141c45100b509f6411841b104909de22a805a84eb0d741bc890e84c70d7413142698bf63352131c3791215091e1a7813084871a143758598836b04c40da825080770d7400d802b007604140a8c67302a108a6114850b0de6236452e88ac84731a240fe422f8d6e08b2114c229120e08bc42189050972094c03b87c110d2197446c86b7045a067428789030286366c461834108e908a6482822f108608a4434823585e604c2119c4c107a508a646c86bb045a0d24114422f863222b2116c521033a0fca114cdbb049a22620fec51b098e02ba0d5c6890a4205dc0574193832234343d740ff89d203fa0b0c5090a61057626386ed0d4d053667081a5196904361718d1904d10406080835d06f10406260838281eb0dac38140c78122001c051c1c704a101460e3818e80271d1c14c40078122004c12886f3038a01443ec89f702f210e4051838f0a16003c2dc80c7001e02f407a81010552001c1ec8402800f085465d8cad045a08cc11c8ca9194e31c42c2855f04c6001a080c3d915b503d619c80f506ae0aa40fe40f582c61dec3be877f05be07b43ca865d05961fb426f80f5080e2b4c563827506f103d65658ac30b4e07d2051c0bd123626cc4d589ad0552029c65683d9136a0ce42fd8cb1050232f2028c251038a0144114800e80a309440e28051001e0c5c1bc81f5009e0d7433584c702f2)) (q (ReplayFast.packedGroup 6 0x1ae2a9854f0c2208a402d841109fa14ac3de8d5b094623b445182af049a34b4469805f867e074a02dc02b00360084013805b033e218c433822900be01ac24d887880d7104411b405f8aa6153c02f886280b7154c2a788770452219c431805b00bf12ac308405b882209fc43c85fb069e03f4061824f10a900e600e80570452006c0158027004209dc04b806f00b600e4433886310ca0efc1bf84b7056e086c3de87bf0f82298416f87950e4e044c061805f033e084c42a405f80be21e413b8865096e13f4405835905961aac045834e807308a402b801d04ee025c037805b00fe017c01c8057003a09dc04b806b120223dc46984fd096e0f04293406b80ae007413b809700d623bc45f84fd08f101ae19d822904ee025c1ae835906fe12dc6e787bd0f7e1f0416f84ed19261e5439383f51182203c27e806b091a1aac1bc88c701170d941e78601072d01ae6e787bd1ab61eba01cc05f04ee184c04584b902be00e404a852d0f7a01ac2764095920223dc10d837f0f7a356c53087cd00d7030c145403982be00e448088f7110613f4054403982be12e41ac85ff0bfa0cec01c852d09f2116421787bd0f7e1f0440384ed03361e5439381bf0186033c06683f707ea13540cb867d015e21fc43e880d012a0614035870306ce0e5a057c18506ae01cc1508213112502a603985248117017c13b8313107e21346e7833b0f7a125c15b80c3042620aa03fc27711ae235427e84b704361ef43e08d5b0cba01fc4768d77117a022c189883c811712dc0af818500e6020e188887a80ff095c69688bc80b709dc030805f0106016c47788f709fa01fc295405b863e016a041c277010501be13b8097045217d4037808390ce0c7c432406f84ee01bc47785f5012e016e02d8dcf00ff06cc3de406f84ee025c11485f5063e09dc0378471065101be309806f14c21ef410d8d6f096e0dc2037c5f504ee184c14c83710c160b0c47b406191ae235425b829914c20db200ec05700c2007202fc6850dd6150a02dc8d70f8e240200ec06f0042009c078805f0a4608a41ae835f00b6116c26585b3076e01a400e80cb10c60d3c433841f0036009c05c80a71ade022c3e485d70a96372c1508db310a9007620f801d10ce0d3c27e84b10a4e029c3e4854b020d0076378835d06f2107c03f8d6f003a1ef43e483dd0a9617d408582a107ce225a03fc01d11f5016e20f805b00fe032c661852303a101fe1ae801b004e219c1a7886506ca02e4659406f8452017c20f852306ba0d7c22f806f0196219c4318877069e12ac15483b91ade21e443287c30bf6132c1d887df0c4d01be291845f0042009c078822900be107c2a9854f00fe33343728611199617ec43c806f120101fe291887711fe01be0e883f080c3015c03f806f0452017c20f85230036154c013854f09fe02e4030808308be1844054852b0f7a02bc47f88c106720b92057c41f0a460d140538ca5196e32bc0ea85fb06721752054c01b004e02e420f85231202245c15480a70fca32940618345026d020e02b806f00fe020c2bf88a28107148c02b806f00c213fc02f8229083e14ac3de82df010602dc33f83390dad020e02b806f09fe08a402f841f0a561f243aa87bd05be1bc4309852300c2006c01380b90bfe17f4041859f016e0ce416582610d5602bc40880a8816f15fc44640838de2006c0138057017208a402f841f0a46020c46080a71972379465d4083845217f42ff805700de13fc02f841f0a561f243aa87bd05be1bc400d802701720ce416582610d56020c40880af868a1d8a041c6f10c26015c03780af10fe0d142da8082815f1bc4309805700de0d741bc822900be107c29180a90b6616d422d887d03b22202054c345010502562d2855d0ab60f3a041c35d06b2343c689855d0b4901fe24e806f80de090c02f88d709fa08a420f807f107a297c3e0865d00de1bc41ae837911b612c429183fd117a06ac26588d508b6076203fc8ed00de1bc4290805f0a4608a4267816b00a602bc45e867b07f20ce43de87c905be1d5436b82610bea21ec2da80fb056a191a037c22900be107c291835d00360d7c010845f11d202a404a88d50f86132c1d983b10fbe167c2dc807f10f607f415387dd11d9017e411805f104a08a440f806f102a10441ae8379065e35bc3de8d5b1a5a206440b833f14ce1632037c81f0afe205a030c52104b6014c0ea405f8452207c1ae8379065e12ac41385fb0586205c2bf881480af08a41ae806100ae01bc0a8881506f20cbc27d84b100be0f8c41285270f7a128c255882680bf144400d802700be163405b406f80c2148c037815103a20544114841f00ae006c01580270042020c0658313033e044443280df10ee1f1c07c887881bf12dc1f687bd14c20b7c06f84ab10f1037e33f80de822308a404180cb02a200ac00d8021004e015c189819f070621dc255840710f103e618d885306720a8c07c408380420184013815101e208a402b8bc700a6020c096811109d6234a096c5230d0a1aec1a083c68223020c114841f066e088a041c02100c2009c0a880f1178e0d7466084cf0036060408880af025a0e0c34c8865198a0e54639831b010506060108061004e05440788bc700a600ac00d819f00ae056c255802100c2009c0788bc50452145443c867f025a0e0c432837f096e12543b087470f7a) (q (ReplayFast.packedGroup 6 0x27a00ac015004502a626080a90cde1a9a054c5710ade16f2052c4c50395026e259876c80fb133403e8248812f0c8c05f409586760eb2013c4b1004d02463788100811f12d4056408b89fa075a01fc6f3007d0216342815c80c31af40304083813a09e2040c50d06e501ee22a807a80ff12ec1cc406f8a2e0e42035c4b70641018634682cc80b713fc1b440538286271a023c2ad05b900c628180a5028a069a015c5bd05d21202013c14318dd00760b583d28037143c1174005800a006c431801d0de600fc42e402186ca338200dc01d0452009c018802111da006c12b88e880371bb428d8053107a08e40ad8689098e0d7400d802b008e207c01d815311b6050c3f587af066a1b742738531098a338422688d506ca235a023c6890196108415483cd0e2e042c0368082804300c400e851b004e014c00282290042018402d8047120211340bc4047909a05e4229803b0c260be2010c51b00a60d7400d802105e607ec426891708360a0c188890111ee220c042840f00e60b1c41384570fa2011c6484031803a009c002803100d60c3445a406b8a36014c106405b83960942018c22906760074013823902b600c419d87ae80631cf43528747101231b424785e5023d009e00e84c7000a08a400d85530056009c2a78021006222f402d81eb00c2234c30886f30676146c035883702f6057c33d8c6d100e07bc3d7406b8bf6340c0d681c9103101862ba801c80b7016c13388d280b7106c4608283117e103c030805b1031018614188bf0836230437b839308ae0d7401d81d9118d016e19d80cb04e21e843528191035d00c600e8005045205a419b803100b60d4c0bc840d00c2106c141845711ae2354139881e80c323b411485530a9e23a430882e280b7131c28d868506fa05ea018c01d0aea007400282290062016c379850b14ba22e202dcd2d0d4a202419b867f0de6142c52e8c6d116900e6285858c8063142c2c68090803b00744718031122a0d1c00e803102622452018c01d007200c44644039803a001443a80390676238c114833f19f6016c2fd86f11221016e01c801d000a21d419d88e3067e33ec36685530a9e33e437886108073007400281cf00620c4c4644031803a001443a8229067618ec33f86a51162202444f858900d5001600e800511c615fc44f4005806208a400d802b098e06ac12881c50076054c02d8061000a00e403788e90bb6245a037c01b004e106c14180b904860d7448080470466026a01cc84d107a0d244254005898e06ac0e2806100760d7400d8027000a212c42286f708360a0c05c88411b0e20fa002c4c70356018400d802b0076054c1ae802700720014463841b0506050c05c88c11b5a22fa01cc4c703560184037803911d101be0b1867f0076145400d80270042106c14180b9010201bc47d865311e501be0b1867f0a2a119425a87ed0e461d841bf803911a9018601d8819065e204c412827d02c60a0c271882080b709440e2803b098e06ac01882290aa6153c30981b50c22016c2fd806110320cbc40983390cfe058c64386d680c317ec00d81c50056054c210806100de20f441b8339068a15ca037c4070286231a030c3f319c9016e47680398a1608ba018c03104a200c400e8038806308a400e803100b6071c0e1884700c2232433f833902c6098c3f684e30e4623d416f827700d731b44884061838e00743e788e280b70d84235805b038e238c08b88fc80b7094401cc18f11c500c600e8031007224544808057898e0c0201cc01d0d0a00e447188d70a12071c29a4031803a08a401881fd00ae238c41e83a70dda071c01d88e90a72236c02288d480af1a1400e8039833a151c200889e8063007448a805111d9007600e80390062015c24e8057077a1f3c42688d302c608cc3384057972623b2018c22900ae007401c805b06ba01ac03085fb11d209dc46a803106f21bc46d288da806313f403085fb11d209dc46a80e1056e17d420880f3038620f40378031117a0d2c1ae83790de2236c1b28d0e80df0cd419c829f117a083c0d5887b0982159446d4061882213f41df85f300c21b5c19c88bd0356132c18f88d480d7015c00e803900b608a420884fd077e01bc035867f043e19fc037841109fa03cc2fd803100de01fc25b837f082213f428a85270ede1ef43e084d914c2044c38280c30b8d01fe1de884b04ee20fa018c67f0a2a12e40b185270ede14943de87c10f9213643b5865d0eaa1d8417a8d9b06ae0dfc1c082ef00620874047406b80de1f3c1de834501c220dc0358061006901be3e78339066a06741ae83bd01c220dc0e0815b1af60de4463406b8bea17ec00882b70539018620884fd0912123c2938d290ff1016e02d8229083a025c13b88fe80b7235c02d8901045a225a02dc8d70452016c47f827711de12dc1bf85151b9e1f0429183bd0f9e21044608163068219fc19c83871b39016e46b82290bf60ef43e78841118219fc19c80348073007402b82290072016c03088ff00d624042fd835d05860de447d406b8956235a030c057003a00e4114806b00de01fc20884fd0a561f243aa86850a3e34bc09885f5066a0d3403084cb172a05ec07d887a80ff015c00e8039095601aa037c06b095623a2035c22900b6154c2a7861100d623a448b841109fa0cec29583ad0f7a13b464980c300220d5c15082131141) (ReplayFast.packedGroup 6 0x1f042fa85fb040e10a427687950e4e273c26d8d0703ce030c11f81f3019e26542d18a6c81fb0ce407e833313161d6c0e641d9864e2e5207ec1d9049a02cc19c867f0a0611c415082a5039a06440b48c930656024c0cc87710f26187407e89c309b607cc0f341cd839a26020ecc9b1100625fa0e4c9f3131e0f144eb41b5800600240e78143096a07240b681c703a602cc15781b5038e050c51c8a331a4a10a469a87bd0f8233c45188a610cba10f451a81b38bf606ca0e9ca0b1afa2a920b6c16d167e35f451e416d823605b20e4c00306aa0a941c6816d0392287418b89fa8393058c6bd887310de06ba0b6ca551b0228f2004c6b7033a15fc1a281bf065a003c0e982bf00120c5c4a040098afe00243bb88070346056c00783450392038415983390cfe1b5c17b85f502d900262cd80091a4a1f5c4d841d786120acc00b8cce83a7003c18b8a8883a3247c4018918839b0c5c4be41c98afe068c56c89b502b635ea09ac42d096601c42d183651b961c341ce40cb884217ec17280ca8083193c25a85170a061194020865b0d5a1fa436c81f90b8a0b1409a84e0835f145c2328163096a19fc3eb87230ec20ce43b582b10b16061c178864f0e4a354416f8503035e0b2a0e3c33904be1f5a0e2cd250f7e3544258822b05a603020e0ca5713ea35f45bc41bf869611d20dac33b05c106be356804083532c6419e8aea834706741a281ba808f34ac023418b8a061fb4105808e8133339c679822118f9012604c81e30092003a07fc0ff006502662f4800e810b0f94514404984d6012413640138b12269a001c6230006004c18c85750352147c358850b034622a434284cf0dda06bc285817904a21b6c28f81f10a8a0214360846d0636062c1d18098835f15b428586690d8106a637681a881e30aa4152893c8027004c07884ab15ed058629487bd1ab634b451540f18632000a05cc3130021004e001850301e21b9400984b10a521f243aa80b9066a0d5a009c201002503c600186e504020a9418c831b14d1004e18c8af48007000c0098b930396131c388401380262e4c2bc85030956278425885290f7a1f046ad865d035e2722009c6e5172608040098c8d01a3050c25a80d080272e4c372868502620cd41c6801281a3094c6be87c10cba366c517401f803e046c00840298022058c6bd8b5880072e4c00181310dca0cd401484c702f20164229804514460e344de402982620cd4372857901a203c44c68987036a0a944bf897d00522602078c1cf0dca11c425a814319ae005c0b082530f8219746cd8a33145e144407841618dca1a1400940d18af204c419a86e50d6206441c6809301a2270c0cc89b681a30cd433687730be226c40cc89a4812727ac0cc89cc80b311340b0401f94a6360400840138f8a290a001c4ab000626142558d2f0bea007c0bc8453088201140098c8f136d004e696873d137e004c4dd40458a1634bc37286b10cda021436083170131007e0988191066a0d344e4819913c1000e2558131066a03cc1c6800302f2114c2208045191e007a022c16309c628fa00fc011146a0114518400382861b9423881cf19ae005c372866d1a0a335c6978131079611c42bc8293051a0a5c6748ced1992024c02c80d10e2a1c4c3038d89000634040ed8cfd06d6196c325864f003e33da0dac503039e262c67a84b10a521f243aa8b9512fa0ae44bf41b39a4612443f641af9a5a0ff44c241ab8a06272458e8365011d037e2f380de833f15fc55140a5814a363a028c0510afe001a0cbcccf19ba14bc66d41958852108c5b2418f8822104c5b94087847a021a0c1c039018d06060368dca82f715fc568415d8aaa00b2096c41f0cfe0ce41728c6d0bf61ef4402848707d900d601a812d026f0c64579412d806a04dc18c812c80fb2dbc2dc807c826f00d4189813682a734ec3c04137812e00d425582d1026e17046a74137826e0cbc0598a92826f13fc5728b1509322c4a01ac137006a05461868af2826f00d409b852309420c345328b1500ee289a09bc03513be270416089ae815f0b7c3b581630cfe0b2c19c82f10d5218ba01ac097006a04da056c339097202ba01ac151006a02b459140f18dca2972056c66d0afa2a8a01ac2530a2200d455885f101e202b45ab40f18f7a0b7c16586a91bc500d601780f1006905062bf8ad481e31274336857d15a900d612987bd1ab634b435b8a5110d621b450a80f10be215f41268241078614ea017c16304a61f243aa87c10cba1ef416f876b097219fc6cd8339059600d40c282b102820bc41ab86ab043a092c017415193be17044d7413793822b9457982530f7a356c696812d944e047e2bf8a92822f15fc4d7411394ba2d52088c06d07dd02be099835709a60c5204bcb47012e29242bf8ac480f316cc03c80ae812f04445b4811316d601dc04b41138226025e04b89e88227044411a8b6882232d1c01f8b02812f0c6458140838106025a032c303060a0192015cd830055042e55989a70eea2a6a083c6b7066103ee1b080fa82032c2c2088b0281fb2a0c503838d1339033e59589cb019e28c207dc35f01f6001207cc017003203e207dc443080903e629b855681e3183c347847a81bf19643b940cf82be12e402d40cb8fc6189205fc51107d502e634287fc816f1adc00640af899a1ffa056c6b10dca1b1a011c1050fe6)))) (q (q (ReplayFast.packedGroup 6 0x5e40e5802700a226e42388017081a131c28d82a901e6050c0cb8be9018e00c4156868902ee29a4256806d074a31ea018c2a915f2071c56e40278a161bcc154866d061a00fc01380310d8a1e9c4e44031807e2792013c03f061a19b40bc840d0a16131c37982a9018e1b1436186b50d6617c42f78027038e22f445d8b1f1a560bfc14786a70b5a2c72013c5ef0be200fc3368179081a131c37988ed11d62d2c69582ff051e1a9c2d68b44800b002400180b3000a009c4e189b91a4a1efc0f687bd086603cc0ea80c1067e26044e3882f105a268c0c8833b09da012c1268031019203140b28ceb0dfe1d746cb40c1896203044c080b582aa26da013c00501660024001802701a235f450f402781e6075423880170286335c25a8503016a10cc0138d7d024a334c32c836314120fbc2be80690d4207a205ac14308e2005c07981d5055202d419f8cd116320cec51440b58182071c57340058166002400180cf137200240698d250f7e354421984710166005c07981d50552140c0a1808f199e334c1b180e50d120d2c0bb81bf062206242b4836f02e2078427982bd000a117c07380b51b61039669287c10cba1f5c00180cf15b9034e001800901662bd4067c0f303aa15fc1a2825b019e34943e0865d13461f5c54440cf88e2005c4e1814319a22c6419c8ae68167002415480030a0602cc06780d301a2349421987bd0f7e1f0c0f68d510fbe039441d8839130a064419d82c3040e13b40258317006217dc2fc86ab019203140b289970e06168431485630ac20f92072c4b10a06050c6be8317022227f2069cb5b13ca35f452240d182162782067c30d0cda0aa428180c1019e349421987bd0f7e07b43ca80d101a6269441a8833130615f40c8833b0586081c276804b139a00c42fb85f909b61aac06480c502ca029c07a8d2081a734943e487550962140c19c8d77062e09844be40d19a4a1f242a5866d038e35f40e9857d062e28cc0c089fa819f030433680cf13a60ccc4c540cf8286071c51c81d304aa057c2be8193165d03060b681c881670024046830d0166030406780d11391033e69287c10cba12c428181430fae0c5c0888a708183033c4f040b3800602cc69287c10cba27943eb8b288167000c06789f2811b15fc00ec317001d00260018009003a174418c895706321bcc02685d106261adc285850312ca031c3628955125a02c432c82170cfe0cac4ad823b0bf6026c4ae827b12b10076004808d0182255c189800315ea007469287bd1ab612c450f80b302aa2b7200ecd250f921d5400e831b066a0d5c1528a68816729146968b28811b0024060814d0006034c258808d12ca24b40aa831312a9023669287bf0f2a1ef46ad814d0006140c07281911a5a056419d82c3094613b40cd87af0bea030c26d86ab02ce02340d280b3061e093c00740b395122b8c059823f15c22b7c21481b282b30c4c57540e5800628b450480b314460564072831314390566214885710b6000c5168d250f7e1e543de82df0962140c238830f143a19fc19c82cb05fa31b426d86ad0d5617e451281c518ea06942c183d081a705344b08b1914522a5419d80b3160a034c0b7831315cd034e0c88503061e2b9c10b867f02d2324c11d832b0ee21e4c2fd84db161a31d40ac8afc81830c64004408d9a4a1efc6a884b10a060eac11580c1011a159c069865b0f6e1c4a072cd250f921d543df87950f7a0b7c281867f06720b2c5ca86d718da136c35686ab109e214450085f50bf2280c21481c501ca069411f83d106ca27fa0d9c36507a105be19d81910a06085c33f8169192608ec19587710ef61e4c2fa85fb09b62e545408a7f01ca08fc53e8159884a05641b281a507a105361de857f04c9017e35b82c8804319fc2fd832a8013000c004805f0de6131c0bc850b004224844f289b90146131402c8441061a27644ed89dd037a173c4e4402180be142c0bc8251098e1bcc004800308e2050c0a680a3098a0164094823102de0c3400b8aed00422bba0b7c14308e20d4c0de8d0919be0a9400b838d062e27f20a6c00312e6207440d8957035e0c344b3405f8012000c02f89e113ca26e4068830d1391034669287c90eaa26e419c8b95062e265a02fc00900be042c6be80d1061a287a085c4b50286000c52181ff05c1017e0a180030a0611c40678d25004e1efc3e087c30cb2354432e87df011e1f5c085805f062206fc00784e909ea1b242eb85f1061a005c4ab8a6915de0abc152842906ca05bc66d8aed087a2bc202fc0270cb234943e0865d0fae042c28187c90eaa1ef453084b50286259c56e805f062e29c415283571af60fbc19a815b00e606ec58e84e909e613d436486030be22c840d98b1e82172ca407ec30d15f1033e0018b5b11ba2bd447081af01270c34592405f8286042a004c4710d6e0024379825102f200fc28580c70d8e1eec00b86c50afe17bc32c81cb014a0dd4091814d00a61e0c4de83651375014e2c18a228013000c004805300be0c3448e892d1afa258202fc05f124a0744494405f80be24bc6be896a80bf058c08d8d7b1265014e0018009039e11c4049830d002e033c0a180531346270c4c0824d055e0b0c2fa805e819f0cfc668835503ae0c1c66740938006002428181b5039203f44d289d3130626dc059824d055e12c469282c303220cec04987bd0f7e) (q (ReplayFast.packedGroup 6 0x11a4290819d0d6e006c287866b03ea0de401380331b7a36fc364804f02720cb408382e70742172c3d9808305fe03b2014c01b004f19cc0ce84690a421adc02a850f0051005e00b8af3002e009c02bc30d1645009e00b802715e60c644ef4027867219fc00b8163004e02b43ba84b904a604fc3de87c115e61dac32e8ab10cda0bc41588185057e087417581f314e9009e5a98017823e04bc0cf8319022e06740bd82530f7a0d140574005814600140018b9304ea015c03284690a1e07d41bc804f002e11dc0a38af902d6070c06a8521033a1adc01380db09ee05741e44017802e2be40fa813f061a002200bc1f50cd6143c260801700ab1adc0ce803300a901960a08b5680af09d45ba828700ae2d6a02dc13b037d015e0fa866b0a1e1304489801700ab1484287819d08d21adc27b81f506f2013c33584c11a6e05243d985cb05ce0bfc044802d013a0b6c08340538dca1ac4396400580ae0012020c6b503ea19ac26084691b7a006409c853705fe163c35340378be2043a004c9e50eea2ca2002c00300120d441e5800508ee0ef457c4009800600dc1e58b93000a07d44f2813f16b6094c25c87c10cba03f400440378a220f2c290849d033a1adc00284690cd600a61bc83a11a6d005e6de8139034500266cd8b28800b00d45ba4003800a002400b8003005200dc020839302f210fc18987d90322031c01c8aed15e22b74081895680830e4c20d850308e224b451180a70fb205e45108053087e12cc512824500e2015201bc0290006005c004800500b6064419d803715ea06640254037800a002400b802900b600dc1898003067634943de8d5b0f5e05940b384ed0186140c0c882070d561ab416185f5033200143788029114e229416a8a8915c2369c020865915c6022c21d8ade806f0c4c45888af0de2016c2818ae71a5a1ce46a882d5152a2c142f48da70cb219a4330809b006e2bf202dca1f00aa28a435b86f1042a11c469287bf1aa2003c2f480b11b4e03fc32c86690cc2021442e8053006f16cc01b4055863627e2020cd250f7e1e5428184110bfe03340e28145034a1c0c1b58d488063037406b80ab03ee0bea001c01700120014001803100522be2018c3190062060c58c403186260c6437884b100620b545758a9916120cdc0b485e91b4e016c34f840d0856192415d896480630c645164017800a005c0188054802f001400480030de208340e780170062019419d8295041a00740204065803a2602018c143000a002410681cf0de211c401483a8802f005c00e89c6802f1adc37880650f06005c32c8689061a0c44345803080cb00745164041938612c405a403180622c2406f8782802f007408d8aea80130014001800900820c4c18c831b002e01b40328af880db005c18c86f1009a2bd2032cd250f921d54032826114d1019619c8adc80930ce459240418082005c00e8956808300740b581c30636038415b80fb037213a427a800f0de217a436086690cc21a7c0248036802f0c6c2bf800e8013001400b800903060152004c005002e1f6420d818300120c341888aef14d21594576400980060014020806500122b72032c589018d010602080c680632c042b28a6e8013145c25a8465030e058c3eb867f0672062c39187250cba1d841ad85670ed60b7c6a882b103ba00241784017800a005c0188055802626e2018c6f10a06050c018822b1a4a19643df87c11aa2197404787d706c6122c02a83111b4e003a02ac6f1163e06ac3c585b309961a2c4b384a908aa0ec2020c58915f100c657a85891565005e0028017003a15fc4d14017800a067435b86f1028600a4018822b0cb21f6c6d381bf1a4a1f0432e87d7028611c400b8cd703aa08ac32c807b008234d454e40419a4a1f0432e87d715c100c6014857f152900a6002801d8b120072013c0e30229007e33f832a8013162c0204005801205e420686f3000a000c00f804d0ba20c6458d80b90a16140c33f833912c628ac0c880c7192605a43c98af70ee202c405d84db160e175c3a0401f801205e420682510a16131c379851b000a000c238801f002e009c5f480290396029458d80f3088204a40938119032e31ec65f805500620044515833b19be019466c821d040a35943b282aa8063271408d8a2a8053014457b40278286271200fc00500120c34008803f00062d744f188e511ce06ba004c00500120c6400f85030626004458b84b102c1007e18c801e80130014004801f138a2c5c6be8a2a803f2bdc2bf8a9680130014001801f0012070200fc08d061a00a44f14009861a004400f833913e215644c6400580120aa40018471000a009c3798179009a0c640188af9018e287c0d68af1086a10e4577823115da04d41b28a69055a342a018c31902f21034379804d0a161adc1898031018e1b1436380b10cb2175c0368ae1143a029c08483d515c610e456f406d85520ce40658333081a288c51280a707aa10e4510403185520c64379804d145a0ccc5754027800a0024001802700622be457a80b300970c4c56e4031804e001400482a9000600c4025831300da34943e487550166287419d8356816734943e4875505520ce41ab406d86260aa4514833315cd012e2bf85c9018603bc54a8313152204b4544403180620c4c5168191035100c62bf8a98804f0c64002c00901e6000c00286f304a2) (ReplayFast.packedGroup 6 0x4ec00bcaf50432041a007c001162213fc01a8a27162610a429587bd1ab634b4572400d80022c42005ca6313810006186800b0036005c18b8001032207d40a4813f08ee13041ed84ff001a0cec04a8077004600444cf89e31092007c13085f507760b64493800f04060a84018824d0535008e19d819109fe081c3548077012a11dc336800f017e008c5ca89948047025419d8479172a10a44cc400d832213fc00683370eea15444d08b9513e900366c289d6800307d409f84770cda000401380230eea261435b800c8047260c4fd81d904a5003627f877512fa2e540078781017e166c2bd8986800311dc0fa813f004605240a784c107b6143c27f866d00020cd40de83390d6e34dc42f898313f6003417384b907de19c4039815b1462089c50585e305fd009e00887751319008e51e8775131d005e00d800b09fe00d400b8027063a0c640114027946e293c5288a0508520ce4012c1531729005e005801b006a13fc012831d14c6009c00b801116ee11e4206818f00fa065200bc31d09fe00d4214852b0f7a356c6968b23118e231459d8aa300be03dc25185f5002e2cca013c9ef13da27442148478804b00d427f8a37149e21b44358a510cfe10a419c852b14821ef402f82df0dae31b42fa8a4b002e285200dc6b10dca1cc418c8131066a002c27f8035062e006c011c19109fe298c2a889ed172a266a00dca4f140a26242148b95064e297a005c30d04c6002c00d802304aa064423b81cf03ea05240a7813f004a0c5c007802902be009c0ab802d01e225ea014c9d313e20c2c4ce40278322057c16782e102ae1ce439d8489054207b432e877102fe134c03481a70142077c0954025804609540c88b79167e05a40ab82a5062e2a1a011c477039e07d40a783790a1e19b40008a5310e2290c50b805f1a6e15f469587b30d0e16b41c2811d062e04f46d1805d140e018c15280990b3a0a046d5401b8016098c5b98a4d12122cdc18e8b751926007c5a9877b0bea17ec02f8b9516da2a0c5688017808e1a1c10885af0711002e35886e50e621b941008b528013130433785b10d4d001e27f89bf06f626da002c003000a0024379850b002e19ac1bc800b000e106c3ac82d70045002e1bc866b0de6013401d850b02f21484344830d02ee3504054800b073e008a003c1f506f2013c379804d0cd600ec0bc850b098e148400380190016089435386870d06004e2cb80c6801719ac040800a800f006c379804d0076004c00381f506f2013c335803b02f21bcc26380c70e620b5c01b86a90d6a089435382ff004a04cc45d4025867222ea003c1f502f21bcc26382a1004e001c01281e3006e0432009c6f3009a004c00d81f506f2013c335803b02f2131c063873105ae23ac01b86b5044a0c92013c1f506f2013c3358027044a1a9c3438683062e17340d04027806e0c5c0d0401b8de6150200bc6f3009a014400d8af3065e106c04b80a70de6142c3ac8589062e005a00dc051172605445ab8af3065e1bcc336850b0d8a2d5459186a905521e3a00bc0bd010d004e37683d8801300140018009002e006c009802708ee00a402581f5027e0de41b1866b09fe22a40488a8b15ee10cc6c687bd0f7e0b7c64c82cb005e2bba014c47712ad009e09b80138036009c0fa8379009e004c09d81bf03ea04fc56e87751371004e0fa813f06f20d8c335830d0052004c4e488bb04a61efc3e087270cba0244008843319322c7c2528b1d041201fa009c4ff0eea004c4d389e3086636343de87bf05be326416589db005f1aa405f402992ce1dd4490402780362bcc4ef802f00ad006e57a809312e22d4c02a816303ea04fc19c801b0552102c09983571686137c3be84a503da120c5a4401b91be02445ac401780120014001802702d61adc014801b03ea051c0a580168053009c2bf8b8c804f009c01481d504b6067a014c033004f006c0fa83790052006400a804f004d00ce19c832f02f600d425787c90eaa098401789c1062e266a016c2a90509005e0ce83450059002600180170066014c004847715f1002602081f506f2013c024805303ea04fc004404180a62d6a005c04100150126186805a80672e4c5ab4017800a1484001819d002e11a424e86b70a1e19ac0fa8379005213dc09f836300661b2458c896501220f5c27f8b1b161210cc6a68d8c805b07940754027976a068a00bc49d0281001605180050006005c013806503ea0de4027835d0cd6143c02484c108d226e4454816b0636070c0a380d5005a06c427a86c90d8a003c2f887b30d2e0222032c04908ee0c344e48477009219fc19c80550026278c18b8997172a1dec3c082df0b361b5c636806b0bea27744ec80e1047d015623b89e0809301240fa8379009e067435b801b02d6070c06d814701aa00cc016404983ea0de4027801b0d6e06740708345034626a40f28175016d009e0018005002e05f401381f506f2013c024802f00aa016c56e4055861a2a6c0be84c107b60c3445d8091002207d40a482530f921d5425c84ff06f2013c09f846901c20c5c53882a50ce20fbc1ab815b00d201cc19a8b1d037606dc27a808900ce0bb434386831b99012657a8ab30b122d641868b250cfe01240fa8379009e19ac070831714ee2e54152877b02660b7c3548c6d0dae0bb405f8b4f0bea08fc3d9402782fa000c00280170982))) (q (ReplayFast.packedGroup 5 0x4a004c007000200143798673013e053c0828507098e371c3e880a503960164091812900561ecc13780c6800f00040028003000e131c379825102f20c34189850b0396029402c8441012e289c5898c8f13822c545858afb02be0cec3f38c9b0f5d001e00080050006001c00485d1065e002c09b831d032205e4206850b0de600fc35b80c70d8e1eec5728b150bae025c20c8c930a0a029c26d83ae80170c642ba8af28013290401f8a26800f000c00280010a161bcc00381131625001e00386f304a2072c0bc84410a160294004800b16462d5c0108b4c801701145794009807e15d45728b1500422c2a003c4c70de609440e58059012e05e4220850b014a28dc5278989148e292c0b184bb000e294433f806e800f01145134001800a000437880070982143c33581f506f21c242d5835d009e002c344830d062600243458d5701f1002e335850f0de2002c007800d08ee00440c884ff06760d0c103401180a622dc048400f801a11dc42c8090801b07d40e7800d0de2048431183e88017002c23b88af0121002e0fa800b001b0064048400b8de216240908ab2800f0004001800500160c4c0068007001600740088a6515e5003600e8a2680170074003800b144e188c01a83cb09fe2b9458a815508f212dc080842b15f601e4197400b944e188c18e800a800f00745884001800a000c0008007001a003c189801703ea04fc335850f098236fc00c837906ba013c00a81731b0a04ec23489b900c2268c2be8d37020e1ecc12e8d2b04b20c442d682891326010c01e401783ea0de4027813b0cd6143c2608dbf143e041c1268a08801f0034000831303ea0de4027813b0cd6143c2608dbf002d0036000800d001e15e41898011962a01dc4e0400f8002289a003c00500060004007801b00a607d41bc804f000e008c0088add00a607d40088af9028e13fc1bc804f06ba055400f847915ee22a425b85f50bf6103457680e915e100460c884ff06f20d8c335850f004a0cec10384db004e004435b8a890afa2b8436484290bae14ac03a83ce804f0cec0fa814709fe0de4027835d027e19ac0b48155003e11e425b85f5004e22cc54b8aff0afa2c1c0c9841112c62c3c06c823e804f13fc23c801f0c3a0cca012c05315d6064427f83370aa22c6c5ca831b14dd008e50f80231456287435b84ff0cd6143c19c86c9141217c4511831b085200944fc402380a628b2003c4ff027e143c234813b00460644013833b00ee081c4e286a9136e01dc27f8479000e10a41f089bc804f271c3ba8aea804728743ba8980803707d45148379009e19ac260801b162e064418d8ae7061629aa00dc50f1b7e) (q (ReplayFast.packedGroup 1 0x2bca004c6f71b4e031a003c001000e002437985d2801300040038507098e001401d80090de6094433581f506f202940e58019009e01641bb85490a9a) (ReplayFast.packedGroup 0 0x3000a0004003820d001219ac37b818c80130024063866d0072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21780 : (runProg 6 (evenMask 217) (s21780,get4 s21780 0) p21780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h32 h64 h78 h87 h92 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u32 (R u30 (R u14 Z1522 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1531 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1535 14) 30) 32)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21780 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,Z5200,Z934,Z934⟩,⟨Z2022,(R Z6288 u16 16),Z2022,Z2022⟩,(R Z2810 u23 23)⟩,⟨⟨Z189,Z4292,Z189,Z189⟩,⟨(R u87 Z1183 87),Z5398,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2203,Z6787,Z2203,Z2203⟩,(R Z3021 u60 60)⟩,⟨⟨Z365,Z4648,Z365,Z365⟩,⟨(R u92 Z1391 92),(R Z5624 u26 26),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2334 45),(R (R Z7394 u16 16) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3322⟩,⟨⟨(R Z587 u16 16),(R Z4924 u26 26),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u43 Z1802 43),Z5964,(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2575,Z3618⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4016,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,(R Z5238 u26 26),Z999,Z999⟩,⟨Z2059,(R Z6400 u64 64),Z2059,Z2059⟩,Z2859⟩,⟨⟨Z247,(R Z4356 u22 22),Z247,Z247⟩,⟨Z1201,(R Z5447 u22 22),Z1201,Z1201⟩,⟨(R u107 Z2234 107),(R Z6900 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨Z393,(R Z4740 u29 29),Z393,Z393⟩,⟨Z1506,(R Z5656 u29 29),Z1506,Z1506⟩,(R u109 (R u107 Z2421 107) 109),Z3405⟩,⟨⟨(R u109 Z664 109),Z4951,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1866,(R Z6028 u64 64),Z1866,Z1866⟩,Z2641,Z3688⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4092,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R Z5262 u29 29),Z1042,Z1042⟩,⟨Z2084,Z6484,Z2084,Z2084⟩,Z2886⟩,⟨⟨(R Z299 u78 78),Z4484,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z5480 u22 22),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7061 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u14 Z460 14),(R (R Z4800 u22 22) u26 26),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1610,Z5704,Z1610,Z1610⟩,(R u49 Z2493 49),Z3467⟩,⟨⟨Z776,(R Z4985 u26 26),Z776,Z776⟩,⟨(R u109 Z1918 109),(R Z6100 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2688 49),Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4208,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1133,(R Z5319 u22 22),Z1133,Z1133⟩,⟨Z2100,Z6676,Z2100,Z2100⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨(R u87 Z334 87),(R Z4535 u29 29),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1343,(R Z5590 u26 26),Z1343,Z1343⟩,⟨(R u45 Z2312 45),(R Z7277 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3262⟩,⟨⟨(R u43 Z521 43),(R Z4833 u26 26),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5791,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2527 49),Z3524⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5007 u29 29),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1986,Z6204,Z1986,Z1986⟩,(R u126 Z2762 126),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z959 u23 23),(R (R Z5209 u22 22) u26 26),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2047,Z6304,Z2047,Z2047⟩,(R u87 Z2820 87)⟩,⟨⟨Z193,(R Z4322 u22 22),Z193,Z193⟩,⟨(R u87 Z1187 87),(R (R Z5431 u22 22) u26 26),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2213 43),Z6823,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R Z377 u16 16),Z4674,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 Z1441 92),(R Z5631 u26 26),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2357 109),(R Z7666 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3333⟩,⟨⟨Z593,Z4931,Z593,Z593⟩,⟨(R u107 Z1827 107),Z5980,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2588 49),Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,(R Z5242 u26 26),Z1008,Z1008⟩,⟨Z2063,Z6428,Z2063,Z2063⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z270 u22 22),(R (R Z4426 u26 26) u29 29),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u32 Z1221 32),(R Z5453 u22 22),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u107 Z2238 107),(R Z6958 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3105⟩,⟨⟨Z399,Z4750,Z399,Z399⟩,⟨(R Z1513 u94 94),(R Z5662 u29 29),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R (R Z2458 u16 16) u64 64),Z3436⟩,⟨⟨Z724,(R Z4957 u22 22),Z724,Z724⟩,⟨Z1877,Z6044,Z1877,Z1877⟩,(R Z2652 u60 60),Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4106,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1067 u22 22) u29 29),Z5286,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2088,Z6504,Z2088,Z2088⟩,Z2892⟩,⟨⟨Z305,Z4496,Z305,Z305⟩,⟨Z1287,(R Z5487 u22 22),Z1287,Z1287⟩,⟨(R u107 Z2275 107),(R (R Z7067 u16 16) u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨Z495,(R Z4805 u22 22),Z495,Z495⟩,⟨Z1614,(R Z5727 u29 29),Z1614,Z1614⟩,(R u113 Z2506 113),Z3493⟩,⟨⟨Z821,(R Z4991 u29 29),Z821,Z821⟩,⟨Z1939,Z6112,Z1939,Z1939⟩,(R u113 Z2708 113),Z3764⟩⟩,⟨⟨⟨Z141,Z4228,Z141,Z141⟩,⟨(R Z1142 u94 94),(R (R Z5341 u26 26) u29 29),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6692,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨(R u87 Z342 87),(R Z4540 u29 29),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1353,(R Z5594 u26 26),Z1353,Z1353⟩,⟨(R u109 Z2317 109),(R (R Z7319 u16 16) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u43 Z531 43),Z4843,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1746,Z5823,Z1746,Z1746⟩,(R u49 Z2531 49),Z3547⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z5030,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1991,(R Z6230 u64 64),Z1991,Z1991⟩,(R u126 Z2775 126),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3942,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z969 87),(R Z5214 u22 22),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2051,(R Z6348 u64 64),Z2051,Z2051⟩,Z2834⟩,⟨⟨(R u1 Z205 1),(R (R Z4328 u22 22) u29 29),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u87 Z1191 87),(R (R Z5436 u22 22) u26 26),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2223 43),Z6863,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z381,Z4696,Z381,Z381⟩,⟨(R u124 (R u92 Z1448 92) 124),(R Z5638 u26 26),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7805,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3378⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4937 u22 22),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1849,Z6000,Z1849,Z1849⟩,(R u113 Z2604 113),Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4072 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z5249,Z1025,Z1025⟩,⟨Z2067,Z6444,Z2067,Z2067⟩,Z2875⟩,⟨⟨Z286,(R Z4452 u26 26),Z286,Z286⟩,⟨(R u87 Z1231 87),(R (R Z5458 u22 22) u29 29),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2243 43),(R Z7015 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z406,Z4778,Z406,Z406⟩,⟨(R Z1517 u94 94),Z5683,(R Z1517 u94 94),(R Z1517 u94 94)⟩,Z2482,Z3452⟩,⟨⟨(R Z749 u16 16),(R Z4961 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1884,Z6060,Z1884,Z1884⟩,(R u124 Z2665 124),Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4191,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1083 87),Z5302,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2092,Z6616,Z2092,Z2092⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z321 u23 23),Z4500,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1302,(R Z5494 u22 22),Z1302,Z1302⟩,⟨(R u45 Z2299 45),(R Z7180 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z506 u78 78),(R Z4809 u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u87 Z1618 87),(R Z5737 u29 29),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2515 113),Z3500⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z4996,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1965,Z6148,Z1965,Z1965⟩,(R u113 Z2720 113),Z3773⟩⟩,⟨⟨⟨Z160,Z4234,Z160,Z160⟩,⟨(R u87 Z1175 87),(R Z5352 u29 29),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2155,(R Z6730 u64 64),Z2155,Z2155⟩,(R u124 Z2987 124)⟩,⟨⟨Z348,Z4596,Z348,Z348⟩,⟨(R Z1383 u28 28),(R (R Z5601 u26 26) u29 29),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2325 109),(R Z7337 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u126 (R u124 Z3301 124) 126)⟩,⟨⟨(R u107 Z551 107),(R Z4854 u29 29),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1768,Z5843,Z1768,Z1768⟩,(R u113 Z2551 113),Z3559⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5047,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1996,(R Z6248 u16 16),Z1996,Z1996⟩,(R u126 Z2780 126),Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,(R Z5218 u22 22),Z992,Z992⟩,⟨Z2055,Z6380,Z2055,Z2055⟩,Z2844⟩,⟨⟨(R u65 Z231 65),(R Z4344 u22 22),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1196 87),(R (R Z5442 u22 22) u26 26),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2228 107),Z6871,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨Z388,Z4734,Z388,Z388⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5646 u26 26),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,(R u45 (R u43 Z2395 43) 45),Z3393⟩,⟨⟨(R u109 Z657 109),Z4944,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1859,Z6012,Z1859,Z1859⟩,(R u113 Z2616 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4077 u29 29),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1032 92),Z5253,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2080,Z6468,Z2080,Z2080⟩,Z2881⟩,⟨⟨(R Z295 u78 78),(R Z4468 u26 26),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1239,(R Z5473 u22 22),Z1239,Z1239⟩,⟨(R u43 Z2249 43),(R Z7026 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z434 65),Z4792,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1579 32),Z5694,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2486,Z3462⟩,⟨⟨Z772,(R (R Z4980 u26 26) u29 29),Z772,Z772⟩,⟨Z1888,Z6084,Z1888,Z1888⟩,(R u124 Z2674 124),Z3737⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4202 u26 26),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1125,(R (R Z5314 u22 22) u26 26),Z1125,Z1125⟩,⟨Z2096,Z6640,Z2096,Z2096⟩,Z2946⟩,⟨⟨Z330,(R Z4528 u29 29),Z330,Z330⟩,⟨(R u92 Z1335 92),(R Z5502 u22 22),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2307 45),(R Z7214 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3237⟩,⟨⟨(R Z511 u78 78),(R Z4829 u26 26),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1678,(R Z5743 u29 29),Z1678,Z1678⟩,Z2522,Z3517⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5003 u29 29),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1979,(R Z6168 u64 64),Z1979,Z1979⟩,(R (R Z2756 u22 22) u62 62),Z3810⟩⟩,⟨⟨⟨Z185,Z4252,Z185,Z185⟩,⟨(R u87 Z1179 87),(R Z5372 u29 29),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2178,Z6758,Z2178,Z2178⟩,(R u126 Z2991 126)⟩,⟨⟨Z357,Z4624,Z357,Z357⟩,⟨(R u92 Z1387 92),(R (R Z5607 u26 26) u29 29),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2329,(R Z7374 u16 16),Z2329,Z2329⟩,Z3318⟩,⟨⟨(R u107 Z558 107),Z4893,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1781,Z5865,Z1781,Z1781⟩,(R u113 Z2555 113),Z3613⟩,⟨⟨Z930,(R Z5195 u26 26),Z930,Z930⟩,⟨Z2017,(R Z6272 u16 16),Z2017,Z2017⟩,Z2792,Z3867⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,Z5201,Z936,Z936⟩,⟨Z2032,(R (R Z6292 u16 16) u64 64),Z2032,Z2032⟩,Z2815⟩,⟨⟨Z190,Z4312,Z190,Z190⟩,⟨(R u87 Z1184 87),Z5403,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2204,Z6800,Z2204,Z2204⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z366,Z4652,Z366,Z366⟩,⟨Z1403,(R Z5626 u26 26),Z1403,Z1403⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7396 u16 16) u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3325⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4925,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u107 Z1815 107),(R Z5968 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2576 49),Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4020,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1001,(R Z5239 u26 26),Z1001,Z1001⟩,⟨Z2060,Z6404,Z2060,Z2060⟩,Z2863⟩,⟨⟨(R u14 Z249 14),(R Z4368 u22 22),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u32 Z1218 32),(R Z5448 u22 22),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u107 Z2235 107),Z6910,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨Z394,Z4745,Z394,Z394⟩,⟨Z1507,(R Z5657 u29 29),Z1507,Z1507⟩,Z2435,Z3432⟩,⟨⟨(R Z665 u78 78),(R (R Z4953 u22 22) u26 26),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1869,Z6032,Z1869,Z1869⟩,Z2647,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5263 u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2085,Z6488,Z2085,Z2085⟩,Z2888⟩,⟨⟨Z300,Z4488,Z300,Z300⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z5481 u22 22),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u107 Z2272 107),(R Z7062 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨(R u14 Z472 14),(R Z4801 u22 22),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1611,(R Z5720 u29 29),Z1611,Z1611⟩,(R u49 Z2495 49),Z3488⟩,⟨⟨Z808,(R Z4986 u26 26),Z808,Z808⟩,⟨(R u109 Z1924 109),Z6104,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2692 49),Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4212 u29 29),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1134,(R Z5321 u22 22),Z1134,Z1134⟩,⟨Z2101,Z6680,Z2101,Z2101⟩,(R u124 Z2976 124)⟩,⟨⟨Z335,(R Z4536 u29 29),Z335,Z335⟩,⟨(R u92 Z1347 92),(R Z5591 u26 26),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2313 109),Z7280,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3263⟩,⟨⟨(R u43 Z522 43),(R Z4834 u26 26),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1731,Z5797,Z1731,Z1731⟩,(R u49 Z2528 49),Z3525⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5008 u29 29),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1988,Z6208,Z1988,Z1988⟩,(R u126 Z2769 126),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3906,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z960,(R Z5210 u22 22),Z960,Z960⟩,⟨Z2048,Z6320,Z2048,Z2048⟩,(R u87 Z2822 87)⟩,⟨⟨Z194,(R Z4323 u22 22),Z194,Z194⟩,⟨(R u87 Z1188 87),(R (R (R Z5432 u22 22) u26 26) u29 29),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2214 43),(R Z6828 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z378 u16 16),Z4676,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 Z1442 92),(R Z5632 u26 26),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7672 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3339⟩,⟨⟨(R u92 Z597 92),Z4932,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u107 Z1828 107),Z5982,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2591 49),Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4064 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1017 92),(R Z5243 u26 26),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2064,Z6432,Z2064,Z2064⟩,Z2867⟩,⟨⟨Z276,(R (R Z4428 u26 26) u29 29),Z276,Z276⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z5455 u22 22) u29 29),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u107 Z2240 107),(R Z6970 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z400,(R Z4769 u22 22),Z400,Z400⟩,⟨(R Z1514 u94 94),Z5675,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R (R Z2459 u16 16) u64 64),Z3437⟩,⟨⟨(R Z746 u16 16),(R Z4958 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1879,Z6048,Z1879,Z1879⟩,(R u124 Z2659 124),Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z5292,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2089,Z6508,Z2089,Z2089⟩,Z2893⟩,⟨⟨Z309,Z4497,Z309,Z309⟩,⟨Z1292,(R Z5488 u22 22),Z1292,Z1292⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7160,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z500,(R Z4806 u22 22),Z500,Z500⟩,⟨(R u87 Z1615 87),(R Z5731 u29 29),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2507 113),Z3495⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z4993,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1943,Z6116,Z1943,Z1943⟩,(R u113 Z2712 113),Z3765⟩⟩,⟨⟨⟨Z156,Z4230,Z156,Z156⟩,⟨(R Z1143 u94 94),(R Z5347 u26 26),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6696,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨(R u87 Z343 87),(R Z4550 u29 29),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1358 u94 94),(R Z5597 u26 26),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2319 109),(R Z7324 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u107 Z545 107),Z4844,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1748,Z5827,Z1748,Z1748⟩,(R u49 Z2532 49),Z3553⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z5031,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1992,(R Z6236 u16 16),Z1992,Z1992⟩,Z2776,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3976,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z5215 u22 22),Z986,Z986⟩,⟨Z2052,Z6352,Z2052,Z2052⟩,Z2840⟩,⟨⟨(R u1 Z206 1),(R Z4336 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1192 87),(R (R Z5437 u22 22) u26 26),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2224 43),Z6867,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z383,Z4706,Z383,Z383⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5639 u26 26),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7811 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3384⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4939 u26 26),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1850,Z6006,Z1850,Z1850⟩,(R u113 Z2605 113),Z3671⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4073,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1026 92),Z5250,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2069,Z6452,Z2069,Z2069⟩,Z2878⟩,⟨⟨Z289,(R Z4454 u26 26),Z289,Z289⟩,⟨(R u87 Z1233 87),(R (R Z5459 u22 22) u29 29),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2244 43),Z7016,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u1 Z414 1),Z4779,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1518,Z5687,Z1518,Z1518⟩,Z2483,Z3454⟩,⟨⟨Z750,(R Z4962 u22 22),Z750,Z750⟩,⟨Z1885,Z6070,Z1885,Z1885⟩,(R u124 Z2671 124),Z3724⟩⟩,⟨⟨⟨Z88,Z4192,Z88,Z88⟩,⟨Z1093,Z5303,Z1093,Z1093⟩,⟨Z2093,Z6620,Z2093,Z2093⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z323 u23 23),Z4512,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1304,(R Z5495 u22 22),Z1304,Z1304⟩,⟨(R u45 Z2300 45),(R Z7182 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z507 u78 78),(R Z4812 u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1621 u96 96),(R Z5738 u29 29),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u113 Z2516 113),Z3501⟩,⟨⟨(R Z828 u96 96),Z4997,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1967,Z6152,Z1967,Z1967⟩,(R u113 Z2726 113),Z3793⟩⟩,⟨⟨⟨Z161,Z4235,Z161,Z161⟩,⟨(R u87 Z1176 87),(R Z5366 u29 29),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2175,(R Z6732 u16 16),Z2175,Z2175⟩,(R u124 Z2988 124)⟩,⟨⟨Z353,Z4600,Z353,Z353⟩,⟨(R Z1384 u28 28),(R (R Z5602 u26 26) u29 29),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2326 109),(R Z7338 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨(R u107 Z554 107),(R Z4858 u29 29),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1774,Z5853,Z1774,Z1774⟩,(R u113 Z2552 113),Z3572⟩,⟨⟨Z920,Z5050,Z920,Z920⟩,⟨Z2006,(R Z6252 u16 16),Z2006,Z2006⟩,Z2783,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4005 u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,(R Z5221 u22 22),Z993,Z993⟩,⟨Z2056,Z6384,Z2056,Z2056⟩,Z2847⟩,⟨⟨(R u65 Z233 65),(R Z4346 u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1197 87),(R (R Z5443 u22 22) u29 29),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2229 107),Z6872,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u124 Z3089 124)⟩,⟨⟨Z390,(R Z4736 u22 22),Z390,Z390⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z5649 u26 26),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,(R u109 (R u107 Z2409 107) 109),Z3394⟩,⟨⟨(R u109 Z659 109),Z4946,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1862,Z6016,Z1862,Z1862⟩,(R u113 Z2617 113),Z3682⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4079 u29 29),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1033 92),Z5254,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2081,Z6472,Z2081,Z2081⟩,Z2882⟩,⟨⟨Z296,(R Z4470 u29 29),Z296,Z296⟩,⟨Z1243,(R Z5474 u22 22),Z1243,Z1243⟩,⟨(R u43 Z2251 43),(R Z7030 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z437 65),Z4793,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1582 32),Z5697,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u49 Z2490 49),Z3463⟩,⟨⟨Z773,(R Z4982 u26 26),Z773,Z773⟩,⟨Z1889,Z6092,Z1889,Z1889⟩,Z2677,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4203 u26 26),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,(R Z5315 u22 22),Z1127,Z1127⟩,⟨Z2097,Z6648,Z2097,Z2097⟩,(R (R (R Z2968 u26 26) u60 60) u62 62)⟩,⟨⟨Z331,(R Z4532 u29 29),Z331,Z331⟩,⟨(R u92 Z1336 92),(R Z5505 u22 22),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2309 45),Z7232,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3258⟩,⟨⟨Z512,(R Z4830 u26 26),Z512,Z512⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5746 u29 29),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2523 49),Z3519⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5004 u29 29),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1981,(R Z6172 u16 16),Z1981,Z1981⟩,(R Z2757 u22 22),Z3813⟩⟩,⟨⟨⟨Z186,(R Z4272 u29 29),Z186,Z186⟩,⟨(R u87 Z1180 87),Z5384,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2199,(R Z6763 u64 64),Z2199,Z2199⟩,Z2999⟩,⟨⟨Z359,Z4628,Z359,Z359⟩,⟨(R u92 Z1388 92),(R Z5619 u26 26),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2330 45),(R (R Z7376 u16 16) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3319⟩,⟨⟨Z559,Z4894,Z559,Z559⟩,⟨Z1782,Z5953,Z1782,Z1782⟩,(R u113 Z2556 113),Z3614⟩,⟨⟨Z931,Z5196,Z931,Z931⟩,⟨Z2018,(R Z6276 u16 16),Z2018,Z2018⟩,Z2795,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z957 u23 23),Z5202,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2044,Z6296,Z2044,Z2044⟩,(R u87 Z2817 87)⟩,⟨⟨Z191,(R (R Z4318 u22 22) u26 26),Z191,Z191⟩,⟨(R u87 Z1185 87),Z5408,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2205,(R Z6805 u64 64),Z2205,Z2205⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z372,Z4656,Z372,Z372⟩,⟨Z1404,(R Z5627 u26 26),Z1404,Z1404⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7397 u16 16) u64 64),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3327⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4926 u29 29),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u107 Z1818 107),Z5972,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2579 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4036,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1002,(R Z5240 u26 26),Z1002,Z1002⟩,⟨Z2061,Z6420,Z2061,Z2061⟩,(R Z2864 u64 64)⟩,⟨⟨(R u14 Z258 14),(R Z4421 u26 26),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u32 Z1219 32),(R Z5449 u22 22),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u107 Z2236 107),(R Z6926 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z396,Z4746,Z396,Z396⟩,⟨Z1509,(R Z5658 u29 29),Z1509,Z1509⟩,(R Z2456 u64 64),Z3433⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z4954 u22 22),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1870,Z6036,Z1870,Z1870⟩,(R Z2650 u60 60),Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z5267 u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2086,(R Z6490 u64 64),Z2086,Z2086⟩,Z2889⟩,⟨⟨Z302,Z4490,Z302,Z302⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5482 u22 22),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2273 107),(R Z7063 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨(R u14 Z477 14),(R (R Z4802 u22 22) u29 29),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u87 Z1612 87),(R Z5724 u29 29),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u49 Z2499 49),Z3489⟩,⟨⟨Z810,(R Z4987 u26 26),Z810,Z810⟩,⟨(R u109 Z1931 109),(R Z6105 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2693 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4220,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1137,(R Z5322 u22 22),Z1137,Z1137⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6684,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z2978 126)⟩,⟨⟨(R u87 Z336 87),(R Z4537 u29 29),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u92 Z1348 92),(R Z5592 u26 26),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2315 109),(R Z7291 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u126 (R u124 Z3291 124) 126)⟩,⟨⟨(R u43 Z525 43),(R Z4837 u26 26),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1742,Z5803,Z1742,Z1742⟩,(R u49 Z2529 49),Z3545⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5011 u29 29),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1989,Z6216,Z1989,Z1989⟩,(R u126 Z2771 126),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3910,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z962 u23 23),(R (R Z5211 u22 22) u29 29),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2049,Z6332,Z2049,Z2049⟩,(R u87 Z2828 87)⟩,⟨⟨(R u1 Z195 1),(R Z4324 u22 22),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1189 87),(R (R Z5434 u22 22) u26 26),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2221 43),Z6833,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z379 u16 16),Z4680,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5633 u26 26),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2360 109),(R Z7681 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3351⟩,⟨⟨(R u92 Z603 92),Z4933,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1833,Z5983,Z1833,Z1833⟩,(R u113 Z2602 113),Z3653⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4069 u26 26),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1020 92),(R Z5246 u26 26),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2065,Z6436,Z2065,Z2065⟩,Z2869⟩,⟨⟨Z277,(R Z4444 u26 26),Z277,Z277⟩,⟨(R u87 Z1228 87),(R (R Z5456 u22 22) u29 29),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u107 Z2241 107),(R Z6981 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z401,(R Z4771 u26 26),Z401,Z401⟩,⟨(R Z1515 u94 94),Z5676,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R (R Z2460 u16 16) u64 64),Z3439⟩,⟨⟨(R Z747 u16 16),(R Z4959 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1880,Z6052,Z1880,Z1880⟩,(R u124 Z2662 124),Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4120,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1070 87),Z5298,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2090,Z6608,Z2090,Z2090⟩,(R u49 Z2898 49)⟩,⟨⟨Z315,Z4498,Z315,Z315⟩,⟨Z1293,(R Z5490 u22 22),Z1293,Z1293⟩,⟨(R u107 Z2277 107),(R Z7162 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3211⟩,⟨⟨Z501,(R Z4807 u22 22),Z501,Z501⟩,⟨(R u87 Z1616 87),(R Z5732 u29 29),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2508 113),Z3496⟩,⟨⟨(R Z825 u78 78),Z4994,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1962,Z6124,Z1962,Z1962⟩,(R u113 Z2713 113),Z3767⟩⟩,⟨⟨⟨Z158,Z4232,Z158,Z158⟩,⟨(R Z1145 u94 94),(R Z5348 u26 26),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6719,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨(R u87 Z345 87),(R Z4552 u29 29),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1360,(R (R Z5599 u26 26) u29 29),Z1360,Z1360⟩,⟨(R u109 Z2320 109),(R (R Z7331 u16 16) u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u107 Z547 107),Z4845,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1754,Z5838,Z1754,Z1754⟩,(R u113 Z2549 113),Z3555⟩,⟨⟨(R Z906 u22 22),Z5043,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1994,(R Z6240 u16 16),Z1994,Z1994⟩,(R u126 Z2777 126),Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3984,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,(R Z5216 u22 22),Z989,Z989⟩,⟨Z2053,Z6356,Z2053,Z2053⟩,Z2841⟩,⟨⟨(R u65 Z221 65),(R Z4338 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1193 87),(R (R Z5438 u22 22) u26 26),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2225 43),Z6869,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u124 Z3083 124)⟩,⟨⟨Z384,Z4708,Z384,Z384⟩,⟨(R u92 Z1453 92),(R Z5642 u26 26),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7816 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3385⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4940,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1853,Z6007,Z1853,Z1853⟩,(R u113 Z2613 113),Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4075,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1030 92),Z5251,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2077,Z6464,Z2077,Z2077⟩,Z2879⟩,⟨⟨Z292,(R Z4456 u26 26),Z292,Z292⟩,⟨(R u87 Z1234 87),(R (R Z5460 u22 22) u29 29),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u43 Z2246 43),(R Z7021 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u1 Z423 1),(R Z4788 u29 29),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1572,Z5689,Z1572,Z1572⟩,Z2484,Z3455⟩,⟨⟨Z756,(R Z4965 u22 22),Z756,Z756⟩,⟨Z1886,Z6072,Z1886,Z1886⟩,(R u124 Z2672 124),Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4196 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1122,Z5306,Z1122,Z1122⟩,⟨Z2094,Z6624,Z2094,Z2094⟩,(R u113 Z2937 113)⟩,⟨⟨Z328,(R Z4520 u29 29),Z328,Z328⟩,⟨Z1305,(R Z5498 u22 22),Z1305,Z1305⟩,⟨(R u45 Z2301 45),(R Z7185 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z508 u78 78),(R Z4826 u26 26),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u32 (R u30 Z1627 30) 32),(R Z5739 u29 29),(R u32 (R u30 Z1627 30) 32),(R u32 (R u30 Z1627 30) 32)⟩,(R u113 Z2517 113),Z3503⟩,⟨⟨(R (R Z829 u78 78) u96 96),Z4998,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1969,Z6156,Z1969,Z1969⟩,Z2731,Z3794⟩⟩,⟨⟨⟨Z164,Z4236,Z164,Z164⟩,⟨(R u87 Z1177 87),(R Z5367 u29 29),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2176,Z6742,Z2176,Z2176⟩,(R u126 Z2989 126)⟩,⟨⟨Z354,Z4604,Z354,Z354⟩,⟨(R Z1385 u28 28),(R (R Z5603 u26 26) u29 29),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2327 109),(R (R Z7342 u16 16) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u107 Z556 107),Z4870,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1778,Z5856,Z1778,Z1778⟩,(R u113 Z2553 113),Z3575⟩,⟨⟨Z922,Z5053,Z922,Z922⟩,⟨Z2012,(R Z6264 u16 16),Z2012,Z2012⟩,Z2787,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4007 u29 29),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z995,(R Z5235 u26 26),Z995,Z995⟩,⟨Z2057,Z6388,Z2057,Z2057⟩,Z2850⟩,⟨⟨(R u65 Z239 65),(R Z4348 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1198 87),(R Z5445 u22 22),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2230 107),(R Z6873 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨Z391,(R Z4738 u26 26),Z391,Z391⟩,⟨(R (R u92 Z1460 92) u96 96),(R Z5654 u29 29),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,(R u109 (R u107 Z2419 107) 109),Z3395⟩,⟨⟨(R u109 Z660 109),Z4947,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1863,Z6020,Z1863,Z1863⟩,Z2626,Z3683⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4080 u29 29),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1035 92),Z5257,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2082,Z6476,Z2082,Z2082⟩,Z2883⟩,⟨⟨(R Z297 u78 78),(R Z4472 u29 29),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1253 u96 96),(R Z5475 u22 22),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u107 Z2269 107),(R Z7035 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z440 65),Z4794,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1591,Z5698,Z1591,Z1591⟩,(R u49 Z2491 49),Z3464⟩,⟨⟨Z774,(R Z4983 u26 26),Z774,Z774⟩,⟨Z1890,Z6096,Z1890,Z1890⟩,Z2681,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4204 u26 26),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1128,(R (R Z5316 u22 22) u29 29),Z1128,Z1128⟩,⟨Z2098,Z6660,Z2098,Z2098⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R u87 Z332 87),(R Z4533 u29 29),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u92 Z1337 92),(R (R Z5587 u26 26) u29 29),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u45 Z2310 45),(R Z7237 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3260⟩,⟨⟨(R u43 Z516 43),(R Z4831 u26 26),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5749 u29 29),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2525 49),Z3521⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5005 u29 29),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1982,Z6184,Z1982,Z1982⟩,(R (R Z2759 u22 22) u62 62),Z3817⟩⟩,⟨⟨⟨Z187,Z4280,Z187,Z187⟩,⟨(R u87 Z1181 87),Z5385,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2201,(R Z6767 u16 16),Z2201,Z2201⟩,(R u43 Z3011 43)⟩,⟨⟨Z360,Z4632,Z360,Z360⟩,⟨(R u92 Z1389 92),(R Z5620 u26 26),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2331 45),(R (R Z7382 u16 16) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3320⟩,⟨⟨Z565,Z4921,Z565,Z565⟩,⟨Z1784,Z5956,Z1784,Z1784⟩,(R u113 Z2557 113),Z3615⟩,⟨⟨Z932,(R Z5197 u29 29),Z932,Z932⟩,⟨Z2020,(R Z6280 u16 16),Z2020,Z2020⟩,Z2801,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z958 u23 23),Z5203,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2046,Z6300,Z2046,Z2046⟩,Z2818⟩,⟨⟨Z192,(R Z4321 u22 22),Z192,Z192⟩,⟨(R u87 Z1186 87),Z5411,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2212 43),Z6812,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R Z375 u16 16),Z4672,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1412,(R Z5628 u26 26),Z1412,Z1412⟩,⟨(R u109 Z2356 109),(R Z7433 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3328⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4929,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u107 Z1819 107),Z5976,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2586 49),Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4048,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1005,(R Z5241 u26 26),Z1005,Z1005⟩,⟨Z2062,Z6424,Z2062,Z2062⟩,(R Z2865 u64 64)⟩,⟨⟨(R u14 Z262 14),(R Z4423 u26 26),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1220,(R Z5450 u22 22),Z1220,Z1220⟩,⟨(R u107 Z2237 107),(R Z6945 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u124 Z3099 124)⟩,⟨⟨Z397,Z4747,Z397,Z397⟩,⟨Z1510,(R Z5659 u29 29),Z1510,Z1510⟩,(R Z2457 u16 16),Z3434⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4955 u22 22) u29 29),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1875,(R Z6040 u16 16),Z1875,Z1875⟩,Z2651,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5279,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2087,(R Z6492 u64 64),Z2087,Z2087⟩,Z2891⟩,⟨⟨Z304,Z4492,Z304,Z304⟩,⟨Z1281,(R Z5484 u22 22),Z1281,Z1281⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7065 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨Z489,(R Z4804 u22 22),Z489,Z489⟩,⟨(R u87 Z1613 87),(R Z5726 u29 29),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2505 49),Z3491⟩,⟨⟨Z812,(R Z4990 u26 26),Z812,Z812⟩,⟨(R u109 Z1936 109),(R Z6108 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u49 Z2694 49),Z3763⟩⟩,⟨⟨⟨Z139,Z4224,Z139,Z139⟩,⟨Z1140,(R Z5326 u22 22),Z1140,Z1140⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6688 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u126 Z2979 126)⟩,⟨⟨(R u87 Z340 87),(R Z4539 u29 29),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u92 Z1349 92),(R Z5593 u26 26),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2316 109),(R Z7308 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u43 Z530 43),(R Z4838 u29 29),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1743,Z5818,Z1743,Z1743⟩,(R u49 Z2530 49),Z3546⟩,⟨⟨Z899,Z5023,Z899,Z899⟩,⟨Z1990,Z6220,Z1990,Z1990⟩,(R u126 Z2774 126),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3926,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z967 87),(R Z5213 u22 22),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2050,Z6340,Z2050,Z2050⟩,(R u87 Z2831 87)⟩,⟨⟨(R u1 Z200 1),(R (R Z4326 u22 22) u29 29),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1190 87),(R (R Z5435 u22 22) u26 26),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2222 43),Z6857,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z380,Z4692,Z380,Z380⟩,⟨(R u92 Z1447 92),(R Z5634 u26 26),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7802 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3357⟩,⟨⟨(R u92 Z608 92),Z4936,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1837,Z5984,Z1837,Z1837⟩,(R u113 Z2603 113),Z3654⟩⟩,⟨⟨⟨Z35,(R Z4071 u26 26),Z35,Z35⟩,⟨Z1021,(R Z5247 u29 29),Z1021,Z1021⟩,⟨Z2066,Z6440,Z2066,Z2066⟩,Z2870⟩,⟨⟨Z285,(R Z4450 u26 26),Z285,Z285⟩,⟨(R u87 Z1230 87),(R (R Z5457 u22 22) u29 29),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2242,Z7010,Z2242,Z2242⟩,(R (R Z3127 u29 29) u62 62)⟩,⟨⟨Z402,Z4772,Z402,Z402⟩,⟨(R Z1516 u94 94),Z5682,(R Z1516 u94 94),(R Z1516 u94 94)⟩,Z2481,Z3451⟩,⟨⟨(R Z748 u16 16),(R Z4960 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1882,Z6056,Z1882,Z1882⟩,(R u124 Z2663 124),Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4189,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1082 87),Z5299,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2091,Z6612,Z2091,Z2091⟩,(R u49 Z2902 49)⟩,⟨⟨Z318,Z4499,Z318,Z318⟩,⟨Z1301,(R Z5493 u22 22),Z1301,Z1301⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7176 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3222⟩,⟨⟨Z505,(R Z4808 u22 22),Z505,Z505⟩,⟨Z1617,(R Z5733 u29 29),Z1617,Z1617⟩,(R u113 Z2513 113),Z3498⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z4995,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1964,Z6140,Z1964,Z1964⟩,(R u113 Z2714 113),Z3769⟩⟩,⟨⟨⟨Z159,Z4233,Z159,Z159⟩,⟨(R Z1147 u94 94),(R Z5351 u26 26),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6725,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u87 Z346 87),Z4592,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1371,(R (R Z5600 u26 26) u29 29),Z1371,Z1371⟩,⟨(R u109 Z2321 109),(R Z7335 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3298⟩,⟨⟨(R u107 Z548 107),(R Z4853 u29 29),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1756,Z5839,Z1756,Z1756⟩,(R u113 Z2550 113),Z3557⟩,⟨⟨(R Z907 u26 26),Z5046,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1995,(R Z6244 u16 16),Z1995,Z1995⟩,(R u126 Z2778 126),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3992 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R Z5217 u22 22),Z990,Z990⟩,⟨Z2054,Z6372,Z2054,Z2054⟩,Z2843⟩,⟨⟨(R u65 Z226 65),(R Z4340 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1194 87),(R (R Z5439 u22 22) u26 26),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2227 107),Z6870,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨Z387,Z4720,Z387,Z387⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z5643 u26 26),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7822 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3392⟩,⟨⟨(R u45 Z631 45),(R Z4941 u29 29),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1858,Z6008,Z1858,Z1858⟩,(R u113 Z2614 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4076,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1031,Z5252,Z1031,Z1031⟩,⟨Z2079,Z6466,Z2079,Z2079⟩,Z2880⟩,⟨⟨(R Z294 u78 78),(R Z4466 u26 26),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1237 87),(R (R Z5463 u22 22) u29 29),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u43 Z2247 43),Z7024,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z429,Z4791,Z429,Z429⟩,⟨(R u32 Z1578 32),Z5693,(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2485,Z3460⟩,⟨⟨Z758,(R Z4979 u26 26),Z758,Z758⟩,⟨Z1887,Z6076,Z1887,Z1887⟩,Z2673,Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4201 u26 26),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,Z5309,Z1124,Z1124⟩,⟨Z2095,(R Z6628 u64 64),Z2095,Z2095⟩,Z2942⟩,⟨⟨(R u87 Z329 87),(R Z4524 u29 29),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1306,(R Z5499 u22 22),Z1306,Z1306⟩,⟨(R u45 Z2306 45),(R (R Z7187 u16 16) u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z4827 u26 26) u29 29),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R Z5742 u29 29),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64)⟩,(R u113 Z2521 113),Z3506⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5001,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1975,Z6160,Z1975,Z1975⟩,Z2734,Z3800⟩⟩,⟨⟨⟨Z174,Z4240,Z174,Z174⟩,⟨(R u87 Z1178 87),(R Z5368 u29 29),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2177,(R Z6748 u16 16),Z2177,Z2177⟩,(R u126 Z2990 126)⟩,⟨⟨Z356,Z4620,Z356,Z356⟩,⟨Z1386,(R (R Z5604 u26 26) u29 29),Z1386,Z1386⟩,⟨(R u109 Z2328 109),(R (R Z7352 u16 16) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u107 Z557 107),Z4889,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1780,Z5859,Z1780,Z1780⟩,(R u113 Z2554 113),Z3578⟩,⟨⟨Z926,(R Z5193 u22 22),Z926,Z926⟩,⟨Z2015,(R Z6268 u16 16),Z2015,Z2015⟩,Z2789,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4008 u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z996,(R (R Z5236 u26 26) u29 29),Z996,Z996⟩,⟨Z2058,Z6392,Z2058,Z2058⟩,Z2853⟩,⟨⟨Z244,(R Z4352 u22 22),Z244,Z244⟩,⟨(R u87 Z1199 87),(R Z5446 u22 22),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2232 107),(R Z6882 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨Z392,Z4739,Z392,Z392⟩,⟨Z1503,(R Z5655 u29 29),Z1503,Z1503⟩,(R u109 (R u107 Z2420 107) 109),Z3399⟩,⟨⟨(R u109 Z663 109),Z4948,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1864,Z6024,Z1864,Z1864⟩,Z2628,Z3684⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4088,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,(R Z5259 u29 29),Z1038,Z1038⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,Z2884⟩,⟨⟨(R Z298 u78 78),Z4480,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1254,(R Z5477 u22 22),Z1254,Z1254⟩,⟨(R u107 Z2270 107),(R Z7052 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 Z3195 126)⟩,⟨⟨Z459,Z4795,Z459,Z459⟩,⟨(R u87 Z1609 87),Z5701,(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u49 Z2492 49),Z3465⟩,⟨⟨Z775,(R Z4984 u26 26),Z775,Z775⟩,⟨(R u45 Z1892 45),(R Z6097 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2682 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4206,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1131,(R Z5318 u22 22),Z1131,Z1131⟩,⟨Z2099,Z6664,Z2099,Z2099⟩,(R (R (R Z2972 u26 26) u60 60) u62 62)⟩,⟨⟨Z333,(R Z4534 u29 29),Z333,Z333⟩,⟨Z1341,(R Z5589 u26 26),Z1341,Z1341⟩,⟨(R u45 Z2311 45),(R Z7271 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3261⟩,⟨⟨(R u43 Z519 43),(R Z4832 u26 26),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5789,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2526 49),Z3522⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5006 u29 29),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1985,Z6188,Z1985,Z1985⟩,(R (R Z2760 u22 22) u62 62),Z3820⟩⟩,⟨⟨⟨Z188,Z4284,Z188,Z188⟩,⟨(R u87 Z1182 87),Z5392,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2202,(R Z6773 u16 16),Z2202,Z2202⟩,(R u43 Z3018 43)⟩,⟨⟨Z363,Z4636,Z363,Z363⟩,⟨(R u92 Z1390 92),(R Z5621 u26 26),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7385 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3321⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4922 u22 22),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u43 Z1789 43),Z5960,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2558 113),Z3616⟩,⟨⟨Z933,Z5199,Z933,Z933⟩,⟨Z2021,(R Z6284 u16 16),Z2021,Z2021⟩,Z2804,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21780 ok21780)
