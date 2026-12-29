import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s30955 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 198949) (lf 3589) (lf 3589)) (node (lf 7125357093) (lf 7048439709847576) (lf 7125357093) (lf 7125357093)) (node (lf 47539861) (lf 6202225919532040) (lf 47539861) (lf 47539861)) (node (lf 6165082517612825622) (lf 8175854674803760) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 9808654857) (lf 210255) (lf 9808654857) (lf 9808654857)) (node (lf 31317117577) (lf 12806265531420) (lf 31317117577) (lf 31317117577)) (node (lf 25416263339) (lf 9018488072980492) (lf 25416263339) (lf 25416263339)) (node (lf 26511909) (lf 9023997979191400) (lf 26511909) (lf 26511909))) (node (node (lf 27829019279) (lf 51195928) (lf 27829019279) (lf 27829019279)) (node (lf 31855037069) (lf 23129511976) (lf 31855037069) (lf 31855037069)) (node (lf 25684700847) (lf 8390117441460238) (lf 25684700847) (lf 25684700847)) (lf 34288279215)) (node (node (lf 20440228996) (lf 6766276462525456) (lf 20440228996) (lf 20440228996)) (node (lf 12868137) (lf 12531123907636) (lf 12868137) (lf 12868137)) (node (lf 31325523653) (lf 8597928093448228) (lf 31325523653) (lf 31325523653)) (lf 25855733583960))) (node (node (node (lf 71303) (lf 204075) (lf 71303) (lf 71303)) (node (lf 8033879178167428) (lf 6768201681630232) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 93751) (lf 8385306272746504) (lf 93751) (lf 93751)) (node (lf 111257) (lf 8597929972496434) (lf 111257) (lf 111257))) (node (node (lf 27022144137) (lf 212315) (lf 27022144137) (lf 27022144137)) (node (lf 31587130027) (lf 38940) (lf 31587130027) (lf 31587130027)) (node (lf 5694805928496355356) (lf 8597100238495756) (lf 5694805928496355356) (lf 5694805928496355356)) (lf 62771943)) (node (node (lf 4464137) (lf 23105394723) (lf 4464137) (lf 4464137)) (node (lf 8468585999) (lf 13216708067368) (lf 8468585999) (lf 8468585999)) (node (lf 17071665) (lf 8385995078131732) (lf 17071665) (lf 17071665)) (lf 29139505)) (node (node (lf 48049811) (lf 23123220496) (lf 48049811) (lf 48049811)) (node (lf 23801975441) (lf 17478939355188) (lf 23801975441) (lf 23801975441)) (node (lf 8177645701663880) (lf 9023988852385828) (lf 8177645701663880) (lf 8177645701663880)) (lf 34426707134))) (node (node (node (lf 18094597) (lf 214327) (lf 18094597) (lf 18094597)) (node (lf 8104935923207842) (lf 13215362726940) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 25683650199) (lf 7331836686534664) (lf 25683650199) (lf 25683650199)) (node (lf 58981) (lf 9023167439884348) (lf 58981) (lf 58981))) (node (node (lf 10346576397) (lf 215409) (lf 10346576397) (lf 10346576397)) (node (lf 14641550885) (lf 8948671500015646) (lf 14641550885) (lf 14641550885)) (node (lf 8740697655) (lf 9021511729979404) (lf 8740697655) (lf 8740697655)) (lf 16042568028328)) (node (node (lf 28089589389) (lf 51216448) (lf 28089589389) (lf 28089589389)) (node (lf 25682075303) (lf 12392611211308) (lf 25682075303) (lf 25682075303)) (node (lf 36419) (lf 8389843368857620) (lf 36419) (lf 36419)) (lf 30729779)) (node (node (lf 7612941) (lf 6767925729979408) (lf 7612941) (lf 7612941)) (node (lf 5516420680164066322) (lf 17479744657466) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32132931215) (lf 8177090283216934) (lf 32132931215) (lf 32132931215)) (lf 206083))) (node (node (node (lf 10228231) (lf 217409) (lf 10228231) (lf 10228231)) (node (lf 10421727417092104) (lf 45111324) (lf 10421727417092104) (lf 10421727417092104)) (node (lf 24474898584) (lf 5780426305054732) (lf 24474898584) (lf 24474898584)) (node (lf 124651) (lf 8319481066606660) (lf 124651) (lf 124651))) (node (node (lf 6316368399) (lf 201607) (lf 6316368399) (lf 6316368399)) (node (lf 23801976461) (lf 12803051123742) (lf 23801976461) (lf 23801976461)) (node (lf 17062194735) (lf 6626363338413070) (lf 17062194735) (lf 17062194735)) (lf 28613165)) (node (node (lf 13381139) (lf 5569595485728784) (lf 13381139) (lf 13381139)) (node (lf 8385998717799566) (lf 6767792317556782) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 27038279) (lf 6696735035905060) (lf 27038279) (lf 27038279)) (lf 61043)) (node (node (lf 8139281) (lf 34129116176) (lf 8139281) (lf 8139281)) (node (lf 92725) (lf 43084) (lf 92725) (lf 92725)) (node (lf 54894281) (lf 6909079025907754) (lf 54894281) (lf 54894281)) (lf 200975)))) (node (node (node (node (lf 5639) (lf 207141) (lf 5639) (lf 5639)) (node (lf 5263725831013024772) (lf 23125317656) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 32930883237) (lf 7328538151626760) (lf 32930883237) (lf 32930883237)) (node (lf 126663) (lf 8177091625394224) (lf 126663) (lf 126663))) (node (node (lf 4758337233296296964) (lf 218447) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 61166217) (lf 13219120837660) (lf 61166217) (lf 61166217)) (node (lf 25550747306) (lf 6204150601765900) (lf 25550747306) (lf 25550747306)) (node (lf 61196965) (lf 9023998784497774) (lf 61196965) (lf 61196965))) (node (node (lf 27824823943) (lf 26220194844) (lf 27824823943) (lf 27824823943)) (node (lf 8315629705185420) (lf 23397948456) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 34275686063) (lf 6625951826855956) (lf 34275686063) (lf 34275686063)) (lf 17486886575278)) (node (node (lf 24199113348) (lf 6133644954980368) (lf 24199113348) (lf 24199113348)) (node (lf 8737018385) (lf 12806003913780) (lf 8737018385) (lf 8737018385)) (node (lf 31327621829) (lf 9020278000614436) (lf 31327621829) (lf 31327621829)) (lf 32298555))) (node (node (node (lf 83595) (lf 201009) (lf 83595) (lf 83595)) (node (lf 7394316839) (lf 8950045084254232) (lf 7394316839) (lf 7394316839)) (node (lf 10915272581735446) (lf 6697143594672136) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 42523) (lf 7331431348993084) (lf 42523) (lf 42523))) (node (node (lf 7048439728771716) (lf 197987) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 6556273527833738) (lf 43036) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 11122667827517468) (lf 8175712404011020) (lf 11122667827517468) (lf 11122667827517468)) (lf 62770887)) (node (node (lf 21242383) (lf 12392877287470) (lf 21242383) (lf 21242383)) (node (lf 14910510631) (lf 26887622696) (lf 14910510631) (lf 14910510631)) (node (lf 11267803901884464) (lf 8175713477752852) (lf 11267803901884464) (lf 11267803901884464)) (lf 33872465)) (node (node (lf 6564361) (lf 6767375974161424) (lf 6564361) (lf 6564361)) (node (lf 13217941772456) (lf 8950049110786102) (lf 13217941772456) (lf 13217941772456)) (node (lf 14651005453) (lf 8174891259944998) (lf 14651005453) (lf 14651005453)) (lf 33881665))) (node (node (node (lf 37032581) (lf 212283) (lf 37032581) (lf 37032581)) (node (lf 86569) (lf 41434140) (lf 86569) (lf 86569)) (node (lf 48065193) (lf 8599298724896776) (lf 48065193) (lf 48065193)) (node (lf 58987) (lf 9023579756747836) (lf 58987) (lf 58987))) (node (node (lf 4830535840238408708) (lf 199029) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8200149541) (lf 6767377853209630) (lf 8200149541) (lf 8200149541)) (node (lf 8740695599) (lf 8390117173024780) (lf 8740695599) (lf 8740695599)) (lf 120427)) (node (node (lf 23794621065) (lf 83532) (lf 23794621065) (lf 23794621065)) (node (lf 32128197295) (lf 25009615916) (lf 32128197295) (lf 32128197295)) (node (lf 11428729413) (lf 9023436949084180) (lf 11428729413) (lf 11428729413)) (lf 33081648818)) (node (node (lf 9996488740972556) (lf 12801169978384) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 24609384083) (lf 13769685110848) (lf 24609384083) (lf 24609384083)) (node (lf 16383207115918) (lf 8319477040074790) (lf 16383207115918) (lf 16383207115918)) (lf 222127))) (node (node (node (lf 39654023) (lf 200005) (lf 39654023) (lf 39654023)) (node (lf 31317118629) (lf 13217510218780) (lf 31317118629) (lf 31317118629)) (node (lf 8471737907) (lf 6906326220285964) (lf 8471737907) (lf 8471737907)) (node (lf 124579) (lf 9023580830489668) (lf 124579) (lf 124579))) (node (node (lf 4865508142411944966) (lf 213375) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 31855040165) (lf 13215365890078) (lf 31855040165) (lf 31855040165)) (node (lf 5733016363415923758) (lf 9019312975142926) (lf 5733016363415923758) (lf 5733016363415923758)) (lf 31871060140)) (node (node (lf 76309) (lf 10877012555792) (lf 76309) (lf 76309)) (node (lf 90673) (lf 24473267246) (lf 90673) (lf 90673)) (node (lf 52792967) (lf 6626778608066596) (lf 52792967) (lf 52792967)) (lf 66973427)) (node (node (lf 17054233) (lf 12802238986264) (lf 17054233) (lf 17054233)) (node (lf 7126927893) (lf 34145369166) (lf 7126927893) (lf 7126927893)) (node (lf 28105609360) (lf 9020141366966314) (lf 28105609360) (lf 28105609360)) (lf 202005)))) (node (node (node (node (lf 34315) (lf 202023) (lf 34315) (lf 34315)) (node (lf 23264053893) (lf 23393754136) (lf 23264053893) (lf 23264053893)) (node (lf 47532693) (lf 6625950216243208) (lf 47532693) (lf 47532693)) (node (lf 111193) (lf 9023165829271600) (lf 111193) (lf 111193))) (node (node (lf 27017941639) (lf 217429) (lf 27017941639) (lf 27017941639)) (node (lf 7931188747) (lf 17479744648220) (lf 7931188747) (lf 7931188747)) (node (lf 8740173365) (lf 8174475453420556) (lf 8740173365) (lf 8740173365)) (lf 64342725)) (node (node (lf 7259957204161670) (lf 34332) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 89647) (lf 24203257896) (lf 89647) (lf 89647)) (node (lf 34275679903) (lf 6203876797598740) (lf 34275679903) (lf 34275679903)) (lf 33873517)) (node (node (lf 14429715) (lf 7048438636105744) (lf 14429715) (lf 14429715)) (node (lf 5478632320136138768) (lf 13768074498100) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 31329723081) (lf 8388196248887332) (lf 31329723081) (lf 31329723081)) (lf 6886012574028577854))) (node (node (node (lf 6836920372497540) (lf 202035) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 5298136284355380230) (lf 14176635362328) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 48064167) (lf 7330599735944200) (lf 48064167) (lf 48064167)) (node (lf 12182189156897818) (lf 9020693538703420) (lf 12182189156897818) (lf 12182189156897818))) (node (node (lf 11279883) (lf 207203) (lf 11279883) (lf 11279883)) (node (lf 8245948290253962) (lf 6766965536346142) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 25953659565) (lf 8316587332369420) (lf 25953659565) (lf 25953659565)) (lf 119401)) (node (node (lf 12853773) (lf 51207214) (lf 12853773) (lf 12853773)) (node (lf 8468057615) (lf 34135407656) (lf 8468057615) (lf 8468057615)) (node (lf 67470015) (lf 9020138414176276) (lf 67470015) (lf 67470015)) (lf 27566641)) (node (node (lf 40184457) (lf 6415944567515152) (lf 40184457) (lf 40184457)) (node (lf 13217941246096) (lf 17479207786550) (lf 13217941246096) (lf 13217941246096)) (node (lf 106063) (lf 8316453383075878) (lf 106063) (lf 106063)) (lf 67501248))) (node (node (node (lf 39131781) (lf 205117) (lf 39131781) (lf 39131781)) (node (lf 6587436553) (lf 12529507520540) (lf 6587436553) (lf 6587436553)) (node (lf 48059033) (lf 8390116636153864) (lf 48059033) (lf 48059033)) (node (lf 120549) (lf 8388199738548286) (lf 120549) (lf 120549))) (node (node (lf 11839114384516) (lf 211321) (lf 11839114384516) (lf 11839114384516)) (node (lf 14645748269) (lf 6767790170073118) (lf 14645748269) (lf 14645748269)) (node (lf 17062723119) (lf 8595176361568270) (lf 17062723119) (lf 17062723119)) (lf 28087851)) (node (node (lf 12114126772360) (lf 54101582) (lf 12114126772360) (lf 12114126772360)) (node (lf 32123999911) (lf 14179318143020) (lf 32123999911) (lf 32123999911)) (node (lf 5840189336935760900) (lf 6203878945082404) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 13096641922902068)) (node (node (lf 41757838) (lf 8950044010512400) (lf 41757838) (lf 41757838)) (node (lf 25146779283) (lf 27699223616) (lf 25146779283) (lf 25146779283)) (node (lf 21274189) (lf 9023989120821286) (lf 21274189) (lf 21274189)) (lf 206089))) (node (node (node (lf 43851399) (lf 201031) (lf 43851399) (lf 43851399)) (node (lf 44387977) (lf 23375928348) (lf 44387977) (lf 44387977)) (node (lf 16524801579) (lf 9017388561344524) (lf 16524801579) (lf 16524801579)) (node (lf 30724709) (lf 8390126299830352) (lf 30724709) (lf 30724709))) (node (node (lf 4866635143709728262) (lf 221567) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 25413638821) (lf 8950045889560606) (lf 25413638821) (lf 25413638821)) (node (lf 25954186911) (lf 8177087061991438) (lf 25954186911) (lf 25954186911)) (lf 122479)) (node (node (lf 11422413333) (lf 12526286288912) (lf 11422413333) (lf 11422413333)) (node (lf 8737021481) (lf 45652014) (lf 8737021481) (lf 8737021481)) (node (lf 14114132549) (lf 8315628480913444) (lf 14114132549) (lf 14114132549)) (lf 64868023)) (node (node (lf 20003) (lf 5921852599843864) (lf 20003) (lf 20003)) (node (lf 15719492133) (lf 17612083871252) (lf 15719492133) (lf 15719492133)) (node (lf 11968745254193172) (lf 9023165023965226) (lf 11968745254193172) (lf 11968745254193172)) (lf 218393)))) (node (node (node (node (lf 71301) (lf 216361) (lf 71301) (lf 71301)) (node (lf 24338844293) (lf 6767926803721240) (lf 24338844293) (lf 24338844293)) (node (lf 32932981413) (lf 9018487536109576) (lf 32932981413) (lf 32932981413)) (node (lf 45641) (lf 6697973865543730) (lf 45641) (lf 45641))) (node (node (lf 27017941637) (lf 213335) (lf 27017941637) (lf 27017941637)) (node (lf 5372024290913567754) (lf 26863505436) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8202770973) (lf 6908250365648908) (lf 8202770973) (lf 8202770973)) (lf 118375)) (node (node (lf 2285640201) (lf 42810398) (lf 2285640201) (lf 2285640201)) (node (lf 14911036971) (lf 7049678807921704) (lf 14911036971) (lf 14911036971)) (node (lf 98881) (lf 6626776460582932) (lf 98881) (lf 98881)) (lf 29151825)) (node (node (lf 41759383) (lf 6133919832889360) (lf 41759383) (lf 41759383)) (node (lf 25950510761) (lf 47224884) (lf 25950510761) (lf 25950510761)) (node (lf 8177645701663940) (lf 9023164218658852) (lf 8177645701663940) (lf 8177645701663940)) (lf 34560929471))) (node (node (node (lf 9703941) (lf 219445) (lf 9703941) (lf 9703941)) (node (lf 5299825684776764422) (lf 34131213336) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 64847543) (lf 8597924335351816) (lf 64847543) (lf 64847543)) (node (lf 131793) (lf 8599305704218684) (lf 131793) (lf 131793))) (node (node (lf 72205) (lf 209261) (lf 72205) (lf 72205)) (node (lf 6588487181) (lf 22590017566) (lf 6588487181) (lf 6588487181)) (node (lf 25819444396) (lf 9020687096252428) (lf 25819444396) (lf 25819444396)) (lf 27562537)) (node (node (lf 21242377) (lf 51211318) (lf 21242377) (lf 21242377)) (node (lf 23802500775) (lf 23398997036) (lf 23802500775) (lf 23802500775)) (node (lf 34544646833) (lf 8598475701782548) (lf 34544646833) (lf 34544646833)) (lf 12956659814015024)) (node (node (lf 8141339) (lf 7260369503938576) (lf 8141339) (lf 8141339)) (node (lf 7932765715) (lf 13219123986490) (lf 7932765715) (lf 7932765715)) (node (lf 6020685853485732878) (lf 8598065800838182) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 201607))) (node (node (node (lf 51718789) (lf 209815) (lf 51718789) (lf 51718789)) (node (lf 14105727525) (lf 17477328719900) (lf 14105727525) (lf 14105727525)) (node (lf 50680473) (lf 6624438924614668) (lf 50680473) (lf 50680473)) (node (lf 120551) (lf 9023992342046782) (lf 120551) (lf 120551))) (node (node (lf 23122482308) (lf 217465) (lf 23122482308) (lf 23122482308)) (node (lf 14641547789) (lf 6556821374921758) (lf 14641547789) (lf 14641547789)) (node (lf 17062196791) (lf 8314800894396430) (lf 17062196791) (lf 17062196791)) (lf 32005805738)) (node (node (lf 14317311564936) (lf 34142485588) (lf 14317311564936) (lf 14317311564936)) (node (lf 25681546895) (lf 45131820) (lf 25681546895) (lf 25681546895)) (node (lf 15694935983236) (lf 8385310030842916) (lf 15694935983236) (lf 15694935983236)) (lf 32946899124)) (node (node (lf 25543126158) (lf 37787664) (lf 25543126158) (lf 25543126158)) (node (lf 8527424343074466) (lf 27701320776) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 21274129) (lf 8315629286219818) (lf 21274129) (lf 21274129)) (lf 203021))) (node (node (node (lf 6977933276680327) (lf 216393) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 23800924809) (lf 13218315528220) (lf 23800924809) (lf 23800924809)) (node (lf 5660817894048293914) (lf 6907425731921932) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 28625477) (lf 8601235755161704) (lf 28625477) (lf 28625477))) (node (node (lf 21378702983) (lf 42803216) (lf 21378702983) (lf 21378702983)) (node (lf 31859237549) (lf 41461790) (lf 31859237549) (lf 31859237549)) (node (lf 34276212407) (lf 9021511998414862) (lf 34276212407) (lf 34276212407)) (lf 17074789935)) (node (node (lf 4974933053048890372) (lf 17474107488272) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 17064495) (lf 45656110) (lf 17064495) (lf 17064495)) (node (lf 5912387943877872708) (lf 6697971986495524) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 25855734114408)) (node (node (lf 85667) (lf 10878098357272) (lf 85667) (lf 85667)) (node (lf 10844766129644564) (lf 6202088480577544) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 42567) (lf 7331292299425840) (lf 42567) (lf 42567)) (lf 220445))))) (node (node (node (node (node (lf 5637) (lf 199973) (lf 5637) (lf 5637)) (node (lf 13569905189) (lf 22588444696) (lf 13569905189) (lf 13569905189)) (node (lf 64318131) (lf 6624438387743752) (lf 64318131) (lf 64318131)) (node (lf 111303) (lf 8386960908909616) (lf 111303) (lf 111303))) (node (node (lf 4757210232804084740) (lf 213327) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 46486153) (lf 13218583964700) (lf 46486153) (lf 46486153)) (node (lf 25684698795) (lf 6626088192068620) (lf 25684698795) (lf 25684698795)) (node (lf 62247653) (lf 8601373730987116) (lf 62247653) (lf 62247653))) (node (node (lf 23529856651) (lf 17480959458328) (lf 23529856651) (lf 23529856651)) (node (lf 31859235469) (lf 6345166727175208) (lf 31859235469) (lf 31859235469)) (node (lf 25684700831) (lf 9023436143777806) (lf 25684700831) (lf 25684700831)) (lf 17486886587598)) (node (node (lf 24199113362) (lf 7047751441333264) (lf 24199113362) (lf 24199113362)) (node (lf 8737020433) (lf 24474840116) (lf 8737020433) (lf 8737020433)) (node (lf 31327621831) (lf 9020140561659940) (lf 31327621831) (lf 31327621831)) (lf 33355371))) (node (node (node (lf 75399) (lf 207147) (lf 75399) (lf 75399)) (node (lf 8034428933981316) (lf 25004373016) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8470160935) (lf 7330049980126216) (lf 8470160935) (lf 8470160935)) (node (lf 56988313) (lf 9020142440708146) (lf 56988313) (lf 56988313))) (node (node (lf 5921439234722948) (lf 218459) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 25144153739) (lf 34124371996) (lf 25144153739) (lf 25144153739)) (node (lf 11122667829094444) (lf 6697968765270028) (lf 11122667829094444) (lf 11122667829094444)) (lf 64869095)) (node (node (lf 6581132809) (lf 23128217644) (lf 6581132809) (lf 6581132809)) (node (lf 14911036943) (lf 25813876776) (lf 14911036943) (lf 14911036943)) (node (lf 17070641) (lf 8597101312237588) (lf 17070641) (lf 17070641)) (lf 33872489)) (node (node (lf 41758343) (lf 8948669620967440) (lf 41758343) (lf 41758343)) (node (lf 25950509713) (lf 34138553396) (lf 25950509713) (lf 25950509713)) (node (lf 8177645701662856) (lf 6626778876502054) (lf 8177645701662856) (lf 8177645701662856)) (lf 34290130110))) (node (node (node (lf 9710085) (lf 217399) (lf 9710085) (lf 9710085)) (node (lf 8104385361822854) (lf 13765120637980) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 33199842983) (lf 8177086256685064) (lf 33199842983) (lf 33199842983)) (node (lf 51779) (lf 8390123615475772) (lf 51779) (lf 51779))) (node (node (lf 4829408839209325572) (lf 216433) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 8199099917) (lf 6345165384997918) (lf 8199099917) (lf 8199099917)) (node (lf 8740697647) (lf 8319473550413836) (lf 8740697647) (lf 8740697647)) (lf 16042568028328)) (node (node (lf 23794622089) (lf 17480969944128) (lf 23794622089) (lf 23794622089)) (node (lf 23802498703) (lf 24204306476) (lf 23802498703) (lf 23802498703)) (node (lf 101059) (lf 9023162071175188) (lf 101059) (lf 101059)) (lf 64875251)) (node (node (lf 16005653) (lf 24465402896) (lf 16005653) (lf 16005653)) (node (lf 5516420955041973266) (lf 27697650746) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 31998451398) (lf 8317827772620838) (lf 31998451398) (lf 31998451398)) (lf 207763))) (node (node (node (lf 10231303) (lf 220481) (lf 10231303) (lf 10231303)) (node (lf 23800925861) (lf 12392873352220) (lf 23800925861) (lf 23800925861)) (node (lf 25817600152) (lf 5850795049756684) (lf 25817600152) (lf 25817600152)) (node (lf 120515) (lf 8389849811308612) (lf 120515) (lf 120515))) (node (node (lf 10611335695) (lf 213919) (lf 10611335695) (lf 10611335695)) (node (lf 31856089771) (lf 25005945886) (lf 31856089771) (lf 31856089771)) (node (lf 17062194719) (lf 8315213211259918) (lf 17062194719) (lf 17062194719)) (lf 12814616116631596)) (node (node (lf 47000211) (lf 5921439209238544) (lf 47000211) (lf 47000211)) (node (lf 8386960926004366) (lf 24204830766) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 5876288089845695494) (lf 8174478674646052) (lf 5876288089845695494) (lf 5876288089845695494)) (lf 65143)) (node (node (lf 17055257) (lf 10878086297624) (lf 17055257) (lf 17055257)) (node (lf 8201201189) (lf 66649164) (lf 8201201189) (lf 8201201189)) (node (lf 28105872017) (lf 8175716430542890) (lf 28105872017) (lf 28105872017)) (lf 203023)))) (node (node (node (node (lf 9735) (lf 208165) (lf 9735) (lf 9735)) (node (lf 5263726380768838660) (lf 6345164579691544) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 49638053) (lf 9017388024473608) (lf 49638053) (lf 49638053)) (node (lf 102039) (lf 8317829114798128) (lf 102039) (lf 102039))) (node (node (lf 4758337233298133510) (lf 211285) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 8174891678910600) (lf 24984450076) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 25282045098) (lf 6626363069977612) (lf 25282045098) (lf 25282045098)) (lf 64346853)) (node (node (lf 27829026447) (lf 51161116) (lf 27829026447) (lf 27829026447)) (node (lf 8316454742348940) (lf 6556685278144552) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 34275686047) (lf 6907426805663764) (lf 34275686047) (lf 34275686047)) (lf 17486885526702)) (node (node (lf 77335) (lf 6344751189086224) (lf 77335) (lf 77335)) (node (lf 17064489) (lf 25011713076) (lf 17064489) (lf 17064489)) (node (lf 28104297097) (lf 7331840444631076) (lf 28104297097) (lf 28104297097)) (lf 130687))) (node (node (node (lf 99979) (lf 203057) (lf 99979) (lf 99979)) (node (lf 13838864935) (lf 26883428376) (lf 13838864935) (lf 13838864935)) (node (lf 10915271640894486) (lf 7330462296989704) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 63051) (lf 8316593774820412) (lf 63051) (lf 63051))) (node (node (lf 71179) (lf 200035) (lf 71179) (lf 71179)) (node (lf 8245948290520738) (lf 66649116) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 25953662645) (lf 8316449893414924) (lf 25953662645) (lf 25953662645)) (lf 62770855)) (node (node (lf 10884489743) (lf 12805194150958) (lf 10884489743) (lf 10884489743)) (node (lf 8468059663) (lf 44079144) (lf 8468059663) (lf 8468059663)) (node (lf 50691773) (lf 8316450967156756) (lf 50691773) (lf 50691773)) (lf 33872433)) (node (node (lf 9857674860046344) (lf 7259957187075088) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 12186746441872) (lf 26891292726) (lf 12186746441872) (lf 12186746441872)) (node (lf 14649952781) (lf 8597103728156710) (lf 14649952781) (lf 14649952781)) (lf 33881665))) (node (node (node (lf 39129733) (lf 198973) (lf 39129733) (lf 39129733)) (node (lf 6587436581) (lf 17475986537500) (lf 6587436581) (lf 6587436581)) (node (lf 48065177) (lf 9021511193108488) (lf 48065177) (lf 48065177)) (node (lf 54851) (lf 9023992073611324) (lf 54851) (lf 54851))) (node (node (lf 4830535840239196676) (lf 205173) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 6588484109) (lf 11978417396766) (lf 6588484109) (lf 6588484109)) (node (lf 8740695583) (lf 8601223407130636) (lf 8740695583) (lf 8740695583)) (lf 29153899)) (node (node (lf 28089588361) (lf 99916) (lf 28089588361) (lf 28089588361)) (node (lf 32124526223) (lf 13217244938284) (lf 32124526223) (lf 32124526223)) (node (lf 11428727301) (lf 8601361919826964) (lf 11428727301) (lf 11428727301)) (lf 30729813)) (node (node (lf 81439) (lf 25002275856) (lf 81439) (lf 81439)) (node (lf 32662973107) (lf 26893914176) (lf 32662973107) (lf 32662973107)) (node (lf 31998184590) (lf 8389845784776742) (lf 31998184590) (lf 31998184590)) (lf 198921))) (node (node (node (lf 43848327) (lf 202053) (lf 43848327) (lf 43848327)) (node (lf 46486183) (lf 13767268129820) (lf 46486183) (lf 46486183)) (node (lf 8471737899) (lf 8172963624921100) (lf 8471737899) (lf 8471737899)) (node (lf 8530729332999330) (lf 8319482677219408) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 4866634042318787590) (lf 215423) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 25412589197) (lf 7261196016713758) (lf 25412589197) (lf 25412589197)) (node (lf 5733016363415919646) (lf 7331287736023054) (lf 5733016363415919646) (lf 5733016363415919646)) (lf 62248108)) (node (node (lf 7121152531) (lf 11564209944592) (lf 7121152531) (lf 7121152531)) (node (lf 6589012521) (lf 25010140206) (lf 6589012521) (lf 6589012521)) (node (lf 102985) (lf 6697147352768548) (lf 102985) (lf 102985)) (lf 64874167)) (node (node (lf 17054225) (lf 13214557419544) (lf 17054225) (lf 17054225)) (node (lf 15717393957) (lf 66649172) (lf 15717393957) (lf 15717393957)) (node (lf 43603) (lf 8316591358901290) (lf 43603) (lf 43603)) (lf 205077)))) (node (node (node (node (lf 34323) (lf 204071) (lf 34323) (lf 34323)) (node (lf 30781297317) (lf 6767789364766744) (lf 30781297317) (lf 30781297317)) (node (lf 64318117) (lf 7329637663262728) (lf 64318117) (lf 64318117)) (node (lf 23374409) (lf 8601228238968880) (lf 23374409) (lf 23374409))) (node (node (lf 20573393541) (lf 218453) (lf 20573393541) (lf 20573393541)) (node (lf 5370334616419582986) (lf 13769684058140) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8740173357) (lf 8315212942824460) (lf 8740173357) (lf 8740173357)) (lf 64342693)) (node (node (lf 7259959083474570) (lf 99868) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 6589011495) (lf 12529515392040) (lf 6589011495) (lf 6589011495)) (node (lf 6768549873409182) (lf 6626089265810452) (lf 6768549873409182) (lf 6768549873409182)) (lf 29153873)) (node (node (lf 14433815) (lf 7259544870211600) (lf 14433815) (lf 14433815)) (node (lf 23802501801) (lf 26890768436) (lf 23802501801) (lf 23802501801)) (node (lf 29180138121) (lf 9021514951204900) (lf 29180138121) (lf 29180138121)) (lf 6886012574026480702))) (node (node (node (lf 68101) (lf 205107) (lf 68101) (lf 68101)) (node (lf 5299825684777029154) (lf 27688737816) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 48064151) (lf 7331286930716680) (lf 48064151) (lf 48064151)) (node (lf 48719) (lf 8177093236006972) (lf 48719) (lf 48719))) (node (node (lf 37558923) (lf 209251) (lf 37558923) (lf 37558923)) (node (lf 88621) (lf 7048440515153950) (lf 88621) (lf 88621)) (node (lf 13219555535020) (lf 9020274779388940) (lf 13219555535020) (lf 13219555535020)) (lf 53863)) (node (node (lf 21242381) (lf 17480965225518) (lf 21242381) (lf 21242381)) (node (lf 14914706983) (lf 6345167264046124) (lf 14914706983) (lf 14914706983)) (node (lf 34544647857) (lf 8386957150813204) (lf 34544647857) (lf 34544647857)) (lf 33858097)) (node (node (lf 56963733) (lf 6556682056919056) (lf 56963733) (lf 56963733)) (node (lf 91699) (lf 27696602166) (lf 91699) (lf 91699)) (node (lf 14919441935) (lf 8597928361883686) (lf 14919441935) (lf 14919441935)) (lf 197891))) (node (node (node (lf 43326085) (lf 197951) (lf 43326085) (lf 43326085)) (node (lf 14105727527) (lf 13216704909340) (lf 14105727527) (lf 14105727527)) (node (lf 50686633) (lf 9023985094289416) (lf 50686633) (lf 50686633)) (node (lf 124645) (lf 8319480261300286) (lf 124645) (lf 124645))) (node (node (lf 19364385924) (lf 213369) (lf 19364385924) (lf 19364385924)) (node (lf 14642600461) (lf 12390732163102) (lf 14642600461) (lf 14642600461)) (node (lf 17062723103) (lf 5992632319232014) (lf 17062723103) (lf 17062723103)) (lf 62773995)) (node (node (lf 14313150027912) (lf 43043) (lf 14313150027912) (lf 14313150027912)) (node (lf 25681548943) (lf 45127724) (lf 25681548943) (lf 25681548943)) (node (lf 30654171842) (lf 6626091413294116) (lf 30654171842) (lf 30654171842)) (lf 64349412)) (node (node (lf 49888918) (lf 13763242659856) (lf 49888918) (lf 49888918)) (node (lf 32664022707) (lf 50374720) (lf 32664022707) (lf 32664022707)) (node (lf 10892384785) (lf 6626779413372970) (lf 10892384785) (lf 10892384785)) (lf 208137))) (node (node (node (lf 52240007) (lf 211273) (lf 52240007) (lf 52240007)) (node (lf 61166247) (lf 45636636) (lf 61166247) (lf 61166247)) (node (lf 8471209515) (lf 5992632050796556) (lf 8471209515) (lf 8471209515)) (node (lf 27576901) (lf 9023445002147920) (lf 27576901) (lf 27576901))) (node (node (lf 4866635143709463558) (lf 11566787350544) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 23801973389) (lf 26885001246) (lf 23801973389) (lf 23801973389)) (node (lf 34276212411) (lf 8317824551395342) (lf 34276212411) (lf 34276212411)) (lf 33349199)) (node (node (lf 11422415381) (lf 12801165244432) (lf 11422415381) (lf 11422415381)) (node (lf 6589010449) (lf 17478134044718) (lf 6589010449) (lf 6589010449)) (node (lf 10890807817) (lf 6626916047021092) (lf 10890807817) (lf 10890807817)) (lf 17487962426550)) (node (node (lf 22051) (lf 6132958833949720) (lf 22051) (lf 22051)) (node (lf 15719492117) (lf 15968447276606) (lf 15719492117) (lf 15719492117)) (node (lf 11970669802988564) (lf 9023439901874218) (lf 11970669802988564) (lf 11970669802988564)) (lf 220441)))) (node (node (node (node (lf 75397) (lf 197931) (lf 75397) (lf 75397)) (node (lf 30783392389) (lf 12527367908376) (lf 30783392389) (lf 30783392389)) (node (lf 32932981397) (lf 6203875186985992) (lf 32932981397) (lf 32932981397)) (node (lf 23368217) (lf 7331292567861298) (lf 23368217) (lf 23368217))) (node (node (lf 22722978441) (lf 214359) (lf 22722978441) (lf 22722978441)) (node (lf 5372024291182003210) (lf 52465692) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8740170269) (lf 7330462833860620) (lf 8740170269) (lf 8740170269)) (lf 29151847)) (node (node (lf 4464141) (lf 51199006) (lf 4464141) (lf 4464141)) (node (lf 8468586023) (lf 12804393301032) (lf 8468586023) (lf 8468586023)) (node (lf 8740698673) (lf 6697145205284884) (lf 8740698673) (lf 8740698673)) (lf 29151793)) (node (node (lf 40185479) (lf 6415394811697168) (lf 40185479) (lf 40185479)) (node (lf 23802499729) (lf 14180393458740) (lf 23802499729) (lf 23802499729)) (node (lf 7614145052117128) (lf 8390120394250276) (lf 7614145052117128) (lf 7614145052117128)) (lf 34560925375))) (node (node (node (lf 18092549) (lf 220469) (lf 18092549) (lf 18092549)) (node (lf 23532490375) (lf 11566088993820) (lf 23532490375) (lf 23532490375)) (node (lf 48058007) (lf 9020136803563528) (lf 48058007) (lf 48058007)) (node (lf 67219664) (lf 9021518172430396) (lf 67219664) (lf 67219664))) (node (node (lf 6047408653) (lf 201071) (lf 6047408653) (lf 6047408653)) (node (lf 14642600491) (lf 6133921711937566) (lf 14642600491) (lf 14642600491)) (node (lf 25416001708) (lf 8177086793555980) (lf 25416001708) (lf 25416001708)) (lf 27562537)) (node (node (lf 21258769) (lf 48842298) (lf 21258769) (lf 21258769)) (node (lf 25682075307) (lf 8948810818018348) (lf 25682075307) (lf 25682075307)) (node (lf 67470001) (lf 9020688169994260) (lf 67470001) (lf 67470001)) (lf 12956659812966448)) (node (node (lf 15481371) (lf 24196966416) (lf 15481371) (lf 15481371)) (node (lf 15450532403) (lf 25818595386) (lf 15450532403) (lf 15450532403)) (node (lf 6020685853485730830) (lf 9020278269049894) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 201987))) (node (node (node (lf 51726981) (lf 211265) (lf 51726981) (lf 51726981)) (node (lf 14103628297) (lf 11980286482460) (lf 14103628297) (lf 14103628297)) (node (lf 13218614431896) (lf 7328126371634188) (lf 13218614431896) (lf 13218614431896)) (node (lf 124647) (lf 8177094309748804) (lf 124647) (lf 124647))) (node (node (lf 23123270276) (lf 219513) (lf 23123270276) (lf 23123270276)) (node (lf 14645746189) (lf 6767927609027614) (lf 14645746189) (lf 14645746189)) (node (lf 17062196783) (lf 8385169639098382) (lf 17062196783) (lf 17062196783)) (lf 28628557)) (node (node (lf 14317311563912) (lf 66668158) (lf 14317311563912) (lf 14317311563912)) (node (lf 32128196263) (lf 34136456236) (lf 32128196263) (lf 32128196263)) (node (lf 30653383812) (lf 9018628733160484) (lf 30653383812) (lf 30653383812)) (lf 32946899124)) (node (node (lf 8141337) (lf 17474107512848) (lf 8141337) (lf 8141337)) (node (lf 8527149196461202) (lf 52471880) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 21273161) (lf 9019316733239338) (lf 21273161) (lf 21273161)) (lf 204045))) (node (node (node (lf 70153) (lf 211277) (lf 70153) (lf 70153)) (node (lf 31319216805) (lf 24179140636) (lf 31319216805) (lf 31319216805)) (node (lf 5660817894048289818) (lf 7329638200133644) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 28625445) (lf 9023448223373416) (lf 28625445) (lf 28625445))) (node (node (lf 23526186631) (lf 37783056) (lf 23526186631) (lf 23526186631)) (node (lf 31856089741) (lf 34132786206) (lf 31856089741) (lf 31856089741)) (node (lf 25954180767) (lf 8319473818849294) (lf 25954180767) (lf 25954180767)) (lf 6597710727469374510)) (node (node (lf 24333593235) (lf 5921851526102032) (lf 24333593235) (lf 24333593235)) (node (lf 12869137) (lf 17478134048814) (lf 12869137) (lf 12869137)) (node (lf 5911824443228325896) (lf 7331290688813092) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 25855734114392)) (node (node (lf 87715) (lf 21246262296) (lf 87715) (lf 87715)) (node (lf 10844766129637396) (lf 6624300948789256) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 60999) (lf 8175717235849264) (lf 60999) (lf 60999)) (lf 215327))))) (node (node (node (node (node (lf 9733) (lf 202021) (lf 9733) (lf 9733)) (node (lf 5262036981152760836) (lf 8948395816800280) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25414690469) (lf 7328125834763272) (lf 25414690469) (lf 25414690469)) (node (lf 126681) (lf 8176266991667248) (lf 126681) (lf 126681))) (node (node (lf 4758336132710927364) (lf 215375) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 61170345) (lf 47737884) (lf 61170345) (lf 61170345)) (node (lf 13081982624938) (lf 7329775639088140) (lf 13081982624938) (lf 13081982624938)) (node (lf 64344805) (lf 9023586199198828) (lf 64344805) (lf 64344805))) (node (node (lf 27824823947) (lf 26216517660) (lf 27824823947) (lf 27824823947)) (node (lf 6626779844921484) (lf 6767379195386920) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 34275686071) (lf 9023985899595790) (lf 34275686071) (lf 34275686071)) (lf 17486886587566)) (node (node (lf 12389946041476) (lf 21244165136) (lf 12389946041476) (lf 12389946041476)) (node (lf 17064493) (lf 8949361647578164) (lf 17064493) (lf 17064493)) (node (lf 28104298121) (lf 7331428127767588) (lf 28104298121) (lf 28104298121)) (lf 33355323))) (node (node (node (lf 99975) (lf 208171) (lf 99975) (lf 99975)) (node (lf 8034429470852228) (lf 13214562680856) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 10911423350197270) (lf 8174474916549640) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 42571) (lf 8316592432643122) (lf 42571) (lf 42571))) (node (node (lf 7048438653193348) (lf 207763) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31590275755) (lf 54041628) (lf 31590275755) (lf 31590275755)) (node (lf 11122667829090332) (lf 6909074999375884) (lf 11122667829090332) (lf 11122667829090332)) (lf 61198023)) (node (node (lf 10876100105) (lf 23105406508) (lf 10876100105) (lf 10876100105)) (node (lf 8468059687) (lf 13766463885352) (lf 8468059687) (lf 8468059687)) (node (lf 33849917) (lf 6626913899537428) (lf 33849917) (lf 33849917)) (lf 28627537)) (node (node (lf 48053911) (lf 6345163505949712) (lf 48053911) (lf 48053911)) (node (lf 25950507665) (lf 25012237366) (lf 25950507665) (lf 25950507665)) (node (lf 20748875) (lf 6697147621204006) (lf 20748875) (lf 20748875)) (lf 131713))) (node (node (node (lf 18098693) (lf 219447) (lf 18098693) (lf 18098693)) (node (lf 8104935117636742) (lf 21226339356) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8668436843023510) (lf 8317823746088968) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 54887) (lf 8601229849581628) (lf 54887) (lf 54887))) (node (node (lf 4830534739116168196) (lf 218023) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 14645746219) (lf 6415534129699870) (lf 14645746219) (lf 14645746219)) (node (lf 8740697631) (lf 8389842295115788) (lf 8740697631) (lf 8740697631)) (lf 31333126312)) (node (node (lf 28089589385) (lf 52528712) (lf 28089589385) (lf 28089589385)) (node (lf 32124526247) (lf 12530050165804) (lf 32124526247) (lf 32124526247)) (node (lf 102083) (lf 8390118246766612) (lf 102083) (lf 102083)) (lf 64349875)) (node (node (lf 16005645) (lf 8949356815739920) (lf 16005645) (lf 16005645)) (node (lf 5516420955310408722) (lf 48801850) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 27971652750) (lf 8388196517322790) (lf 27971652750) (lf 27971652750)) (lf 209815))) (node (node (node (lf 10235399) (lf 222127) (lf 10235399) (lf 10235399)) (node (lf 44388005) (lf 12530312829980) (lf 44388005) (lf 44388005)) (node (lf 25817075864) (lf 6202638773266444) (lf 25817075864) (lf 25817075864)) (node (lf 120483) (lf 9023168513626180) (lf 120483) (lf 120483))) (node (node (lf 10615529999) (lf 210303) (lf 10615529999) (lf 10615529999)) (node (lf 25412589221) (lf 8949633572697118) (lf 25412589221) (lf 25412589221)) (node (lf 17062190623) (lf 6626775655276558) (lf 17062190623) (lf 17062190623)) (lf 62248164)) (node (node (lf 47001235) (lf 6765864145661968) (lf 47001235) (lf 47001235)) (node (lf 8386960926002318) (lf 6556823522405422) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 54366919) (lf 8315216164049956) (lf 54366919) (lf 54366919)) (lf 60983)) (node (node (lf 17055249) (lf 11565283686424) (lf 17055249) (lf 17055249)) (node (lf 8201201173) (lf 54044750) (lf 8201201173) (lf 8201201173)) (node (lf 54894225) (lf 8316453919946794) (lf 54894225) (lf 54894225)) (lf 206095)))) (node (node (node (node (lf 34311) (lf 197927) (lf 34311) (lf 34311)) (node (lf 5263726381305709572) (lf 6415533324393496) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 49638037) (lf 5851894024521736) (lf 49638037) (lf 49638037)) (node (lf 126615) (lf 8319478382252080) (lf 126615) (lf 126615))) (node (node (lf 4758337233298133508) (lf 212309) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 87595) (lf 14181197181980) (lf 87595) (lf 87595)) (node (lf 25550480554) (lf 6696731814679564) (lf 25550480554) (lf 25550480554)) (lf 62245573)) (node (node (lf 6132957785691270) (lf 17948) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8316454338906252) (lf 6767791512250408) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 25683648159) (lf 8174064210298900) (lf 25683648159) (lf 25683648159)) (lf 8953285932850350)) (node (node (lf 8139287) (lf 6415119933788176) (lf 8139287) (lf 8139287)) (node (lf 12866065) (lf 7261198969503796) (lf 12866065) (lf 12866065)) (node (lf 31329718981) (lf 8177090014781476) (lf 31329718981) (lf 31329718981)) (lf 17347436095))) (node (node (node (lf 83603) (lf 197939) (lf 83603) (lf 83603)) (node (lf 7394315783) (lf 8950594840072216) (lf 7394315783) (lf 7394315783)) (node (lf 10915272581729302) (lf 8174887233413128) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 38427) (lf 9020281221839932) (lf 38427) (lf 38427))) (node (node (lf 3938827) (lf 202083) (lf 3938827) (lf 3938827)) (node (lf 8245123388097674) (lf 6344753068134430) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 25953662637) (lf 8597924872222732) (lf 25953662637) (lf 25953662637)) (lf 64868007)) (node (node (lf 4463113) (lf 13217511014446) (lf 4463113) (lf 4463113)) (node (lf 14914706987) (lf 27692932136) (lf 14914706987) (lf 14914706987)) (node (lf 25954187953) (lf 8386819711858708) (lf 25954187953) (lf 25954187953)) (lf 33870417)) (node (node (lf 40185493) (lf 23391656976) (lf 40185493) (lf 40185493)) (node (lf 13217941772432) (lf 8950598866604086) (lf 13217941772432) (lf 13217941772432)) (node (lf 11688643994620996) (lf 9019316196368422) (lf 11688643994620996) (lf 11688643994620996)) (lf 66113))) (node (node (node (lf 43324037) (lf 199997) (lf 43324037) (lf 43324037)) (node (lf 5513169417) (lf 11979749609500) (lf 5513169417) (lf 5513169417)) (node (lf 50687657) (lf 8319473013542920) (lf 50687657) (lf 50687657)) (node (lf 6381115388755739682) (lf 8177093504442430) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 23257750155) (lf 207221) (lf 23257750155) (lf 23257750155)) (node (lf 14642600485) (lf 23395327006) (lf 14642600485) (lf 14642600485)) (node (lf 17062723127) (lf 9023435875342348) (lf 17062723127) (lf 17062723127)) (lf 28628523)) (node (node (lf 28097979021) (lf 34142485580) (lf 28097979021) (lf 28097979021)) (node (lf 25681548967) (lf 25814925356) (lf 25681548967) (lf 25681548967)) (node (lf 5840188786643076100) (lf 9023574388038676) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 30722645)) (node (node (lf 16530959) (lf 8949631693648912) (lf 16530959) (lf 16530959)) (node (lf 25146254995) (lf 50370624) (lf 25146254995) (lf 25146254995)) (node (lf 107089) (lf 9023164487094310) (lf 107089) (lf 107089)) (lf 200969))) (node (node (node (lf 52236935) (lf 206149) (lf 52236935) (lf 52236935)) (node (lf 23800925833) (lf 23373831196) (lf 23800925833) (lf 23800925833)) (node (lf 8202774059) (lf 8313701114325004) (lf 8202774059) (lf 8202774059)) (node (lf 117349) (lf 8389851421921360) (lf 117349) (lf 117349))) (node (node (lf 4866635141830415366) (lf 217471) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 31859235499) (lf 13215367987230) (lf 31859235499) (lf 31859235499)) (node (lf 25954186935) (lf 8316450161850382) (lf 25954186935) (lf 25954186935)) (lf 31871060140)) (node (node (lf 7121154581) (lf 11839088900112) (lf 7121154581) (lf 7121154581)) (node (lf 6589012497) (lf 25815449646) (lf 6589012497) (lf 6589012497)) (node (lf 9816541705) (lf 7330466055086116) (lf 9816541705) (lf 9816541705)) (lf 66973415)) (node (node (lf 17052177) (lf 39860248) (lf 17052177) (lf 17052177)) (node (lf 15717393941) (lf 14311926571016) (lf 15717393941) (lf 15717393941)) (node (lf 15725791765) (lf 8319477576945706) (lf 15725791765) (lf 15725791765)) (lf 206101)))) (node (node (node (node (lf 4650039322884967428) (lf 207143) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 30783394469) (lf 24199063576) (lf 30783394469) (lf 30783394469)) (node (lf 64318101) (lf 8174062599686152) (lf 64318101) (lf 64318101)) (node (lf 45653) (lf 9023578146135088) (lf 45653) (lf 45653))) (node (node (lf 22720877189) (lf 221525) (lf 22720877189) (lf 22720877189)) (node (lf 5372024291182269986) (lf 50364444) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8740173341) (lf 9018900389843980) (lf 8740173341) (lf 8740173341)) (lf 60132005)) (node (node (lf 7259959083474566) (lf 34142485532) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 8468586027) (lf 24471694376) (lf 8468586027) (lf 8468586027)) (node (lf 8950050334534830) (lf 6626364143719444) (lf 8950050334534830) (lf 8950050334534830)) (lf 29153841)) (node (node (lf 14429703) (lf 22586347536) (lf 14429703) (lf 14429703)) (node (lf 25950510765) (lf 14180391884852) (lf 25950510765) (lf 25950510765)) (node (lf 31327621769) (lf 8319476771639332) (lf 31327621769) (lf 31327621769)) (lf 6886012573489609790))) (node (node (node (lf 3412485) (lf 207155) (lf 3412485) (lf 3412485)) (node (lf 5299825134215644166) (lf 39888920) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 64843443) (lf 8175711867140104) (lf 64843443) (lf 64843443)) (node (lf 65119) (lf 8317830725410876) (lf 65119) (lf 65119))) (node (node (lf 44898955) (lf 199021) (lf 44898955) (lf 44898955)) (node (lf 6588487205) (lf 7259546749259806) (lf 6588487205) (lf 6588487205)) (node (lf 13219555535020) (lf 8176262159829004) (lf 13219555535020) (lf 13219555535020)) (lf 53833)) (node (node (lf 10884489741) (lf 47269428) (lf 10884489741) (lf 10884489741)) (node (lf 14910508559) (lf 6556273498151980) (lf 14910508559) (lf 14910508559)) (node (lf 50690737) (lf 8598063384919060) (lf 50690737) (lf 50690737)) (lf 12956659814027312)) (node (node (lf 56963721) (lf 6767788291024912) (lf 56963721) (lf 56963721)) (node (lf 7933291059) (lf 47753270) (lf 7933291059) (lf 7933291059)) (node (lf 6020685853485732934) (lf 9020140830095398) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 199555))) (node (node (node (lf 51714693) (lf 201023) (lf 51714693) (lf 51714693)) (node (lf 14103629321) (lf 13766462820380) (lf 14103629321) (lf 14103629321)) (node (lf 50686617) (lf 5780013988191244) (lf 50686617) (lf 50686617)) (node (lf 117443) (lf 9023167708319806) (lf 117443) (lf 117443))) (node (node (lf 11839114384516) (lf 214393) (lf 11839114384516) (lf 11839114384516)) (node (lf 8199096845) (lf 12390734260254) (lf 8199096845) (lf 8199096845)) (node (lf 8471211567) (lf 6625951021549582) (lf 8471211567) (lf 8471211567)) (lf 62248619)) (node (node (lf 7330463521249416) (lf 43075) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 32128196267) (lf 17477865609260) (lf 32128196267) (lf 32128196267)) (node (lf 26895287428) (lf 7329778860313636) (lf 26895287428) (lf 26895287428)) (lf 32946899124)) (node (node (lf 49888910) (lf 26881331216) (lf 49888910) (lf 49888910)) (node (lf 32664020627) (lf 34141699136) (lf 32664020627) (lf 32664020627)) (node (lf 21274185) (lf 6697148158074922) (lf 21274185) (lf 21274185)) (lf 198925))) (node (node (node (lf 43855495) (lf 213321) (lf 43855495) (lf 43855495)) (node (lf 31317118601) (lf 17478134029340) (lf 31317118601) (lf 31317118601)) (node (lf 5658706694147429402) (lf 6203738284902412) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 27576869) (lf 9023582441102416) (lf 27576869) (lf 27576869))) (node (node (lf 21378702987) (lf 13422884311056) (lf 21378702987) (lf 21378702987)) (node (lf 31856089765) (lf 41457694) (lf 31856089765) (lf 31856089765)) (node (lf 25954184879) (lf 8388193296097294) (lf 25954184879) (lf 25954184879)) (lf 33349167)) (node (node (lf 4973805503337735172) (lf 13213483677712) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 12869161) (lf 14179588152366) (lf 12869161) (lf 12869161)) (node (lf 14112033289) (lf 8597240898675748) (lf 14112033289) (lf 14112033289)) (lf 33876585)) (node (node (lf 26147) (lf 6414433812757528) (lf 26147) (lf 26147)) (node (lf 15717386773) (lf 17617721009726) (lf 15717386773) (lf 15717386773)) (node (lf 61017) (lf 6626917657633840) (lf 61017) (lf 61017)) (lf 212253)))) (node (node (node (node (lf 83589) (lf 199979) (lf 83589) (lf 83589)) (node (lf 6345029317903492) (lf 24467500056) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 32930876053) (lf 7329775102217224) (lf 32930876053) (lf 32930876053)) (node (lf 45593) (lf 8175717504284722) (lf 45593) (lf 45593))) (node (node (lf 27017945737) (lf 217431) (lf 27017945737) (lf 27017945737)) (node (lf 25144679083) (lf 17481623703580) (lf 25144679083) (lf 25144679083)) (node (lf 8740166173) (lf 8174887770284044) (lf 8740166173) (lf 8740166173)) (lf 27577895)) (node (node (lf 6581132813) (lf 13770111881256) (lf 6581132813) (lf 6581132813)) (node (lf 6589009423) (lf 25008567336) (lf 6589009423) (lf 6589009423)) (node (lf 17071677) (lf 8174888844025876) (lf 17071677) (lf 17071677)) (lf 33873489)) (node (node (lf 48050839) (lf 11839097296912) (lf 48050839) (lf 48050839)) (node (lf 25950510737) (lf 27696077876) (lf 25950510737) (lf 25950510737)) (node (lf 8177095005538440) (lf 9023439096567844) (lf 8177095005538440) (lf 8177095005538440)) (lf 34426711278))) (node (node (node (lf 5511685) (lf 210231) (lf 5511685) (lf 5511685)) (node (lf 31052354215) (lf 12390725860380) (lf 31052354215) (lf 31052354215)) (node (lf 64843431) (lf 7331424369671176) (lf 64843431) (lf 64843431)) (node (lf 52837) (lf 8319479992864828) (lf 52837) (lf 52837))) (node (node (lf 10342375949) (lf 205711) (lf 10342375949) (lf 10342375949)) (node (lf 8199099941) (lf 11840976345118) (lf 8199099941) (lf 8199099941)) (node (lf 25819441324) (lf 8317824282959884) (lf 25819441324) (lf 25819441324)) (lf 31333140680)) (node (node (lf 19499129481) (lf 51213370) (lf 19499129481) (lf 19499129481)) (node (lf 23802500751) (lf 6556685815015468) (lf 23802500751) (lf 23802500751)) (node (lf 17618139969712) (lf 8177087867297812) (lf 17618139969712) (lf 17618139969712)) (lf 12956659544530992)) (node (node (lf 15482395) (lf 8949219376785424) (lf 15482395) (lf 15482395)) (node (lf 5514450355327091730) (lf 26892341306) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 6020685853350202382) (lf 7331840713066534) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 203659))) (node (node (node (lf 69127) (lf 213313) (lf 69127) (lf 69127)) (node (lf 14105727497) (lf 12392604915740) (lf 14105727497) (lf 14105727497)) (node (lf 25817606312) (lf 8172551308057612) (lf 25817606312) (lf 25817606312)) (node (lf 118467) (lf 8317831799152708) (lf 118467) (lf 118467))) (node (node (lf 73231) (lf 221561) (lf 73231) (lf 73231)) (node (lf 23801976485) (lf 24469072926) (lf 23801976485) (lf 23801976485)) (node (lf 17062196767) (lf 8314938333350926) (lf 17062196767) (lf 17062196767)) (lf 28625485)) (node (node (lf 75283) (lf 66684542) (lf 75283) (lf 75283)) (node (lf 32123997839) (lf 6415948594047022) (lf 32123997839) (lf 32123997839)) (node (lf 101959) (lf 6204153822991396) (lf 101959) (lf 101959)) (lf 64342196)) (node (node (lf 8141329) (lf 27686640656) (lf 8141329) (lf 8141329)) (node (lf 8527424074368146) (lf 34143796296) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 21273105) (lf 8315766725174314) (lf 21273105) (lf 21273105)) (lf 206093))) (node (node (node (lf 5507387911) (lf 212301) (lf 5507387911) (lf 5507387911)) (node (lf 44386953) (lf 47212572) (lf 44386953) (lf 44386953)) (node (lf 25685227187) (lf 8174063136557068) (lf 25685227187) (lf 25685227187)) (node (lf 30722629) (lf 8601373194116200) (lf 30722629) (lf 30722629))) (node (node (lf 23529857679) (lf 51191824) (lf 23529857679) (lf 23529857679)) (node (lf 25412586125) (lf 11842318522408) (lf 25412586125) (lf 25412586125)) (node (lf 34276212399) (lf 8389842563551246) (lf 34276212399) (lf 34276212399)) (lf 34288293583)) (node (node (lf 24333593221) (lf 6344063994313744) (lf 24333593221) (lf 24333593221)) (node (lf 8737020457) (lf 34136980526) (lf 8737020457) (lf 8737020457)) (node (lf 5912387943877872648) (lf 8175715625236516) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 25854391406680)) (node (node (lf 91811) (lf 6133646028722200) (lf 91811) (lf 91811)) (node (lf 49638067) (lf 7327988395808776) (lf 49638067) (lf 49638067)) (node (lf 36375) (lf 8316454725253168) (lf 36375) (lf 36375)) (lf 217375))))) (node (node (node (node (node (lf 34309) (lf 204069) (lf 34309) (lf 34309)) (node (lf 5263726381306497570) (lf 6133920906631192) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 24340417173) (lf 8313288260590600) (lf 24340417173) (lf 24340417173)) (node (lf 111255) (lf 8317004481071152) (lf 111255) (lf 111255))) (node (node (lf 4758337232222555140) (lf 216399) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31319216777) (lf 17479207775260) (lf 31319216777) (lf 31319216777)) (node (lf 25550747314) (lf 8385306809617420) (lf 25550747314) (lf 25550747314)) (node (lf 61196997) (lf 9023998516062316) (lf 61196997) (lf 61196997))) (node (node (lf 23529856647) (lf 26218093596) (lf 23529856647) (lf 23529856647)) (node (lf 8316454742348964) (lf 11979757476904) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 25684696735) (lf 6274108103346196) (lf 25684696735) (lf 25684696735)) (lf 16455422287022)) (node (node (lf 24198325380) (lf 8947707548285968) (lf 24198325380) (lf 24198325380)) (node (lf 12868113) (lf 6768205439726644) (lf 12868113) (lf 12868113)) (node (lf 31325523593) (lf 8316590553594916) (lf 31325523593) (lf 31325523593)) (lf 32302651))) (node (node (node (lf 75403) (lf 198961) (lf 75403) (lf 75403)) (node (lf 85543) (lf 25809682456) (lf 85543) (lf 85543)) (node (lf 10915272581735462) (lf 6626774849970184) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 63059) (lf 9023990731434034) (lf 63059) (lf 63059))) (node (node (lf 7048439728771718) (lf 220075) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31590276779) (lf 17482429013020) (lf 31590276779) (lf 31590276779)) (node (lf 11122461266434076) (lf 7331287467587596) (lf 11122461266434076) (lf 11122461266434076)) (lf 61197991)) (node (node (lf 12853775) (lf 51206188) (lf 12853775) (lf 12853775)) (node (lf 6319525391) (lf 13766465982504) (lf 6319525391) (lf 6319525391)) (node (lf 33849905) (lf 8597238751192084) (lf 33849905) (lf 33849905)) (lf 28627505)) (node (node (lf 78361) (lf 6556269740055568) (lf 78361) (lf 78361)) (node (lf 6767586187497616) (lf 25817546806) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 10891856397) (lf 7330466323521574) (lf 10891856397) (lf 10891856397)) (lf 66175))) (node (node (node (lf 18106885) (lf 210235) (lf 18106885) (lf 18106885)) (node (lf 8104935922943110) (lf 14177439071260) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 50687669) (lf 8388192490790920) (lf 50687669) (lf 50687669)) (node (lf 58983) (lf 9023442317793340) (lf 58983) (lf 58983))) (node (node (lf 4830535838627795972) (lf 219505) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 14641550861) (lf 6556271619103774) (lf 14641550861) (lf 14641550861)) (node (lf 17062723131) (lf 9023160997433356) (lf 17062723131) (lf 17062723131)) (lf 31332602024)) (node (node (lf 28097979023) (lf 17481641819208) (lf 28097979023) (lf 28097979023)) (node (lf 25682075279) (lf 24472742956) (lf 25682075279) (lf 25682075279)) (node (lf 100933) (lf 8601224480872468) (lf 100933) (lf 100933)) (lf 64874163)) (node (node (lf 8194894349) (lf 6768200607888400) (lf 8194894349) (lf 8194894349)) (node (lf 25146780339) (lf 34140126266) (lf 25146780339) (lf 25146780339)) (node (lf 31998451342) (lf 9021515219640358) (lf 31998451342) (lf 31998451342)) (lf 220075))) (node (node (node (lf 37556871) (lf 198981) (lf 37556871) (lf 37556871)) (node (lf 22726658697) (lf 12805191785500) (lf 22726658697) (lf 22726658697)) (node (lf 95803) (lf 6624851241478156) (lf 95803) (lf 95803)) (node (lf 124611) (lf 9023443391535172) (lf 124611) (lf 124611))) (node (node (lf 10615537167) (lf 211867) (lf 10615537167) (lf 10615537167)) (node (lf 23264578189) (lf 7050089782607902) (lf 23264578189) (lf 23264578189)) (node (lf 5730834862954798110) (lf 6697144399978510) (lf 5730834862954798110) (lf 5730834862954798110)) (lf 31871060140)) (node (node (lf 23930153107) (lf 20438855696) (lf 23930153107) (lf 23930153107)) (node (lf 8386960790473870) (lf 12530320698414) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 60658375) (lf 9018903611069476) (lf 60658375) (lf 60658375)) (lf 33353271)) (node (node (lf 7614993) (lf 12389920552984) (lf 7614993) (lf 7614993)) (node (lf 15719492147) (lf 17482429016142) (lf 15719492147) (lf 15719492147)) (node (lf 54891153) (lf 8597928898754602) (lf 54891153) (lf 54891153)) (lf 198933)))) (node (node (node (node (lf 9739) (lf 200999) (lf 9739) (lf 9739)) (node (lf 24338846373) (lf 11977612090392) (lf 24338846373) (lf 24338846373)) (node (lf 64322229) (lf 6203737748031496) (lf 64322229) (lf 64322229)) (node (lf 33074285718) (lf 8600953361059888) (lf 33074285718) (lf 33074285718))) (node (node (lf 20573393543) (lf 214357) (lf 20573393543) (lf 20573393543)) (node (lf 7931189803) (lf 48788508) (lf 7931189803) (lf 7931189803)) (node (lf 96829) (lf 7330050516997132) (lf 96829) (lf 96829)) (lf 62245541)) (node (node (lf 7258857692533894) (lf 83484) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8316454742345868) (lf 7049266491058216) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 34275683999) (lf 8596276678510612) (lf 34275683999) (lf 34275683999)) (lf 29153897)) (node (node (lf 14430743) (lf 6766963657297936) (lf 14430743) (lf 14430743)) (node (lf 17064465) (lf 25817022516) (lf 17064465) (lf 17064465)) (node (lf 31325522569) (lf 8317827504185380) (lf 31325522569) (lf 31325522569)) (lf 6886012574028586078))) (node (node (node (lf 99987) (lf 199987) (lf 99987) (lf 99987)) (node (lf 13838868007) (lf 39884824) (lf 13838868007) (lf 13838868007)) (node (lf 50163379) (lf 6626912288924680) (lf 50163379) (lf 50163379)) (node (lf 63003) (lf 8317006091683900) (lf 63003) (lf 63003))) (node (node (lf 11278859) (lf 204131) (lf 11278859) (lf 11278859)) (node (lf 8245948021818506) (lf 6415121812836382) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 25416264365) (lf 9020137340434444) (lf 25416264365) (lf 25416264365)) (lf 60657319)) (node (node (lf 10876099081) (lf 45696558) (lf 10876099081) (lf 10876099081)) (node (lf 14910510607) (lf 44083240) (lf 14910510607) (lf 14910510607)) (node (lf 50691761) (lf 8597925945964564) (lf 50691761) (lf 50691761)) (lf 33870385)) (node (node (lf 40185481) (lf 8948807059921936) (lf 40185481) (lf 40185481)) (node (lf 13217941770384) (lf 47749174) (lf 13217941770384) (lf 13217941770384)) (node (lf 11686719445829644) (lf 7331290957248550) (lf 11686719445829644) (lf 11686719445829644)) (lf 67501761))) (node (node (node (lf 51712645) (lf 203069) (lf 51712645) (lf 51712645)) (node (lf 14103629349) (lf 12392068042780) (lf 14103629349) (lf 14103629349)) (node (lf 50687641) (lf 8389841758244872) (lf 50687641) (lf 50687641)) (node (lf 118501) (lf 8317830993846334) (lf 118501) (lf 118501))) (node (node (lf 23257750149) (lf 203659) (lf 23257750149) (lf 23257750149)) (node (lf 8200149517) (lf 6415946446563358) (lf 8200149517) (lf 8200149517)) (node (lf 8740691487) (lf 9023985631160332) (lf 8740691487) (lf 8740691487)) (lf 29152811)) (node (node (lf 28097979017) (lf 54085198) (lf 28097979017) (lf 28097979017)) (node (lf 23533014671) (lf 26888671276) (lf 23533014671) (lf 23533014671)) (node (lf 5840189336398889988) (lf 9023986704902164) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 30714421)) (node (node (lf 5155429569463331854) (lf 25807585296) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 32664021683) (lf 17480549963840) (lf 32664021683) (lf 32664021683)) (node (lf 10892384841) (lf 8390120662685734) (lf 10892384841) (lf 10892384841)) (lf 201993))) (node (node (node (lf 39657095) (lf 209221) (lf 39657095) (lf 39657095)) (node (lf 31319216807) (lf 14179586563100) (lf 31319216807) (lf 31319216807)) (node (lf 8202769947) (lf 8595176093132812) (lf 8202769947) (lf 8202769947)) (node (lf 28627557) (lf 9023170124238928) (lf 28627557) (lf 28627557))) (node (node (lf 4866635143709728266) (lf 219519) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 31855040141) (lf 25811255326) (lf 31855040141) (lf 31855040141)) (node (lf 25954186927) (lf 7331837491841038) (lf 25954186927) (lf 25954186927)) (lf 62245036)) (node (node (lf 11416121877) (lf 11976528377872) (lf 11416121877) (lf 11416121877)) (node (lf 12869165) (lf 14179586578478) (lf 12869165) (lf 12869165)) (node (lf 14112034313) (lf 8174890991509540) (lf 14112034313) (lf 14112034313)) (lf 66973367)) (node (node (lf 18979) (lf 17475181230104) (lf 18979) (lf 18979)) (node (lf 8201194005) (lf 14311929716744) (lf 8201194005) (lf 8201194005)) (node (lf 11970669802988612) (lf 8600952555753514) (lf 11970669802988612) (lf 11970669802988612)) (lf 213273)))) (node (node (node (node (lf 69253) (lf 208167) (lf 69253) (lf 69253)) (node (lf 30780246661) (lf 8949220450527256) (lf 30780246661) (lf 30780246661)) (node (lf 25414683285) (lf 8385168833792008) (lf 25414683285) (lf 25414683285)) (node (lf 23374361) (lf 9023990462998576) (lf 23374361) (lf 23374361))) (node (node (lf 27015844485) (lf 210263) (lf 27015844485) (lf 27015844485)) (node (lf 5372023466279846922) (lf 17480549957660) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8202775069) (lf 6626775386841100) (lf 8202775069) (lf 8202775069)) (lf 8601235784829092)) (node (node (lf 74257) (lf 41436702) (lf 74257) (lf 74257)) (node (lf 6589011471) (lf 8949360036965416) (lf 6589011471) (lf 6589011471)) (node (lf 8949980942916766) (lf 8596688995374100) (lf 8949980942916766) (lf 8949980942916766)) (lf 33873513)) (node (node (lf 40185491) (lf 8948394743058448) (lf 40185491) (lf 40185491)) (node (lf 23802501777) (lf 24181250100) (lf 23802501777) (lf 23802501777)) (node (lf 31329718921) (lf 8389845516341284) (lf 31329718921) (lf 31329718921)) (lf 6885977045520137278))) (node (node (node (lf 5509637) (lf 212277) (lf 5509637) (lf 5509637)) (node (lf 5299825683971458054) (lf 17475181258776) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 50163367) (lf 8316449356544008) (lf 50163367) (lf 50163367)) (node (lf 48671) (lf 8388199470112828) (lf 48671) (lf 48671))) (node (node (lf 44899979) (lf 203117) (lf 44899979) (lf 44899979)) (node (lf 8200149547) (lf 11566100533278) (lf 8200149547) (lf 8200149547)) (node (lf 25819444404) (lf 8316999649232908) (lf 25819444404) (lf 25819444404)) (lf 53801)) (node (node (lf 12853769) (lf 47793718) (lf 12853769) (lf 12853769)) (node (lf 14914706959) (lf 11980294347820) (lf 14914706959) (lf 14914706959)) (node (lf 67470013) (lf 9020275853130772) (lf 67470013) (lf 67470013)) (lf 12955422593949744)) (node (node (lf 14863981684872) (lf 12388853114896) (lf 14863981684872) (lf 14863981684872)) (node (lf 15449483827) (lf 34139077686) (lf 15449483827) (lf 15449483827)) (node (lf 6020121941324106766) (lf 8175853332626470) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 199939))) (node (node (node (lf 43330181) (lf 203071) (lf 43330181) (lf 43330181)) (node (lf 6587435529) (lf 44060700) (lf 6587435529) (lf 6587435529)) (node (lf 47534745) (lf 6202226456402956) (lf 47534745) (lf 47534745)) (node (lf 117411) (lf 9023580025183294) (lf 117411) (lf 117411))) (node (node (lf 23123270282) (lf 215971) (lf 23123270282) (lf 23123270282)) (node (lf 14645746213) (lf 24200636446) (lf 14645746213) (lf 14645746213)) (node (lf 8471211551) (lf 7329638468569102) (lf 8471211551) (lf 8471211551)) (lf 62772907)) (node (node (lf 14317311564940) (lf 99924) (lf 14317311564940) (lf 14317311564940)) (node (lf 32123999887) (lf 27693980716) (lf 32123999887) (lf 32123999887)) (node (lf 15694935983236) (lf 8174203796737060) (lf 15694935983236) (lf 15694935983236)) (lf 64349364)) (node (node (lf 25543126158) (lf 14175560046608) (lf 25543126158) (lf 25543126158)) (node (lf 6556824359486610) (lf 52467784) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 10892382737) (lf 8174891796815914) (lf 10892382737) (lf 10892382737)) (lf 199949))) (node (node (node (lf 52252295) (lf 214345) (lf 52252295) (lf 52252295)) (node (lf 46486181) (lf 12531118139420) (lf 46486181) (lf 46486181)) (node (lf 5660817894048293930) (lf 6625950753114124) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 30726757) (lf 8390129521055848) (lf 30726757) (lf 30726757))) (node (node (lf 23526186635) (lf 11839094937616) (lf 23526186635) (lf 23526186635)) (node (lf 25413638797) (lf 27690310686) (lf 25413638797) (lf 25413638797)) (node (lf 25954184863) (lf 8599299530203150) (lf 25954184863) (lf 25954184863)) (lf 29138479)) (node (node (lf 4974933052512019460) (lf 37763088) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 8737021457) (lf 27694505006) (lf 8737021457) (lf 8737021457)) (node (lf 14114132489) (lf 9019453366887460) (lf 14114132489) (lf 14114132489)) (lf 13238135866576984)) (node (node (lf 84643) (lf 6766277536267288) (lf 84643) (lf 84643)) (node (lf 10840916898629652) (lf 5005819820644360) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 45591) (lf 6909079831214128) (lf 45591) (lf 45591)) (lf 215325)))) (node (node (node (node (lf 99973) (lf 203051) (lf 99973) (lf 99973)) (node (lf 8034429471640226) (lf 8949357889481752) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 8597930391455892) (lf 8174200038640648) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 111305) (lf 8316454993688626) (lf 111305) (lf 111305))) (node (node (lf 27022140041) (lf 218455) (lf 27022140041) (lf 27022140041)) (node (lf 23533541003) (lf 27669338140) (lf 23533541003) (lf 23533541003)) (node (lf 8201198109) (lf 8315625259687948) (lf 8201198109) (lf 8201198109)) (lf 29150759)) (node (node (lf 10876100109) (lf 44123688) (lf 10876100109) (lf 10876100109)) (node (lf 14911036967) (lf 7050091124785192) (lf 14911036967) (lf 14911036967)) (node (lf 17331158589) (lf 8315626333429780) (lf 17331158589) (lf 17331158589)) (lf 33873457)) (node (node (lf 41758355) (lf 7259819748120592) (lf 41758355) (lf 41758355)) (node (lf 25950509737) (lf 47228980) (lf 25950509737) (lf 25950509737)) (node (lf 8177644761352328) (lf 9023576535522340) (lf 8177644761352328) (lf 8177644761352328)) (lf 34426711230))) (node (node (node (lf 9705989) (lf 213303) (lf 9705989) (lf 9705989)) (node (lf 6415535501558918) (lf 12803044293660) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 25683650215) (lf 9020274242518024) (lf 25683650215) (lf 25683650215)) (node (lf 54885) (lf 8389848737566780) (lf 54885) (lf 54885))) (node (node (lf 10346570253) (lf 211313) (lf 10346570253) (lf 10346570253)) (node (lf 6051088909) (lf 23126890526) (lf 6051088909) (lf 6051088909)) (node (lf 97855) (lf 8388193027661836) (lf 97855) (lf 97855)) (lf 31333140648)) (node (node (lf 23794622093) (lf 50415168) (lf 23794622093) (lf 23794622093)) (node (lf 32124526251) (lf 6767792049121324) (lf 32124526251) (lf 32124526251)) (node (lf 35395) (lf 8599300335509524) (lf 35395) (lf 35395)) (lf 124531)) (node (node (lf 15480339) (lf 6556819495873552) (lf 15480339) (lf 15480339)) (node (lf 5516420955310679586) (lf 48797754) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 32132931271) (lf 8176265649489958) (lf 32132931271) (lf 32132931271)) (lf 205711))) (node (node (node (lf 3936775) (lf 215361) (lf 3936775) (lf 3936775)) (node (lf 10421727417093128) (lf 13217241782300) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 25817606296) (lf 8313288797461516) (lf 25817606296) (lf 25817606296)) (node (lf 118435) (lf 8388200543854660) (lf 118435) (lf 118435))) (node (node (lf 4165213703) (lf 199555) (lf 4165213703) (lf 4165213703)) (node (lf 25413638827) (lf 6768202486936606) (lf 25413638827) (lf 25413638827)) (node (lf 8470158879) (lf 9018625780370446) (lf 8470158879) (lf 8470158879)) (lf 28625453)) (node (node (lf 13380115) (lf 10464695169040) (lf 13380115) (lf 13380115)) (node (lf 32128196239) (lf 6556686083450926) (lf 32128196239) (lf 32128196239)) (node (lf 20746823) (lf 6626366291203108) (lf 20746823) (lf 20746823)) (lf 126583)) (node (node (lf 17055261) (lf 37791760) (lf 17055261) (lf 17055261)) (node (lf 8527424342803602) (lf 54041676) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 21271057) (lf 6697972791801898) (lf 21271057) (lf 21271057)) (lf 197903))) (node (node (node (lf 9808650761) (lf 216397) (lf 9808650761) (lf 9808650761)) (node (lf 61166245) (lf 17478939338780) (lf 61166245) (lf 61166245)) (node (lf 25685227179) (lf 8314800625960972) (lf 25685227179) (lf 25685227179)) (node (lf 30722597) (lf 9023585662327912) (lf 30722597) (lf 30722597))) (node (node (lf 27824824975) (lf 26212345880) (lf 27824824975) (lf 27824824975)) (node (lf 31859235493) (lf 11842320619560) (lf 31859235493) (lf 31859235493)) (node (lf 34276212383) (lf 9023161265868814) (lf 34276212383) (lf 34276212383)) (lf 34288291535)) (node (node (lf 12389946041476) (lf 6555170228419600) (lf 12389946041476) (lf 12389946041476)) (node (lf 6588486161) (lf 6556824327711796) (lf 6588486161) (lf 6588486161)) (node (lf 5912387943877871624) (lf 8316453114640420) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 25855734108248)) (node (node (lf 84517) (lf 6415121007530008) (lf 84517) (lf 84517)) (node (lf 47539877) (lf 9016838268655624) (lf 47539877) (lf 47539877)) (node (lf 60951) (lf 8597929704060976) (lf 60951) (lf 60951)) (lf 218399))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x60e863e18e988e6028dae05b855a1749dd36219d8261554bf1f083ee52f981202b9e061128ca67749d1d785c5761689da77699845774c2c61f09dd1784cd9a14a5e0f2179879781d4be60484921f0843661583ee77f984678184ca13f9dee60e8626621884277a8d3a747903a40f8cb63308e7e3a28f723de9892407915a338846a75c801a6028c9a3678d9a623988a17f89121af9e0b3978e0a3cd989577ac56610d9dea615462b611862a6155e0777f94be60482c61f083ee1eb884277b462b189862a21f987977bd846159849210d9dee6155dff174988a10d9dfe6155e0340691be4135dd322882fd52fc4366159dd261194be174988a77fc4fe77ece4e62154bf1f083ee52f8ca23298d2662487e661989021ee804e15754bf1f083ee112803200d94be1ee8cc215754bf0fb87c21129dfa02997fa10d9856241890261e98660e387e628d989277f889a52f5dfb02997fa00c843661583ee16785a6619988a3f6c9023f65dd31f0843661583ee77e9dd2779c57215d97fa62280a63478449774dde62109dfa13f98861468436132862660e84926159d861f09dfe6248ce234e83ee112803601980a602d87b65fe98823308a7e7678b567745dff0fb8d263a2844a00d87b577ec436615842613f988676087c217f98661f99df76249df33a28ea9779c51a12484366159de61599def13284fe60e86266218d3a119901e3dc903a77ac5e214a97fa36686026225de71f09de3146849210d98560fb84ca13f983a189988634e84664078f7240e85e25fe80a61128d1e6228d9a15d8529178c15e15c852510dc5e210d5ddf4079ddb4709039765c4c60fb867277684423278ca27655ddb00b80321218cb21565dd70af8779774cdce622466719286666115d8f3df9065199c62219986627635d7f0e3815e16189421499dca425480b0fb880a75f5dcf2a180b634a8ab13f6cdaa1574f873e18fd9772d1be40d5dc7119877e76dd01e470905d765c486010855917ac0462b4830a3118b41178dd966208d2a17a988a178986617997fa16e984676d9dbd770d14a3ee5dbf2a18ab5765c5e65fe85ba611815e17a988a36683e617898661598cf22d59d9676f9862236853240d8f6a45a8dc576fc08229f880e2049812624838e2f681922a89dbb3ec90d746790d5765c5e65fe808217a988a2d58cf229f85e261985ba6119db60578d9a0f985660fb84ee1118ca63499892371916a45b8f6a3de903643585322a888ce2368bda6189d966045db70578d9a0f985660fb803601980b610c80ae620981229f8cf22d5838e0648faa3ec8f6a3de903643585322a888ce2368bda6189892464ce8a1ee443713b83ee76b9882464803201980a602b97fa604843610f87c21ff8826205986262498660fa82be3a08bda0e382f23f38f6a416878623388da234984661e9db319d855110dc0ae60480a65fe806600d803229f83ee3288ca63368d123478d2610d988662298922d58bda2a890ce4358f6a3de901a40d91523ec9db261183e6366815e163853206488ce0e389766195db3156862219f867a19c988e602983a3658d3603183e232684723a088421ed9861464c4ee76b98820fb843a11087c220887fe20988163288cda604986262498660af8bda0fa8e823a891923da905a1e188ce23688d2611987a19d855576bc3ee02d8d2a1105dab02981a1768d19e402524733d808610652435a092461f49826768844a10f985613f84ca4909885768dda260484ee10f843a3288d2600c989215787da1f99862769c9026195da302b84ee10e5d970b187b957ed246492dd861125243765983a12995fa5a08d3a1889242491924a00d806602980b602b97fa75d98826048ce676798461ab9d99767c15e5a58f6a40690361198526210876a23387ae61856973ea90ce06482e62a855fb12995fa20588a66198a465a55d9b38d988d765d83a49186d259b8626764c63a18f9d8f602988e05b9d8b36b8559761cd1e760ce4e6225d7f23e9d7b1eb87b200d8ca61125d775fe86d260282aa08e9339375cdd63288ddd75cc3e6031864e11a4ff73438d7908acc023fd91ae44d4227089804208a5d0760998661f7981173edcfa7419cf23889d0173edd0673e5d6f2ed8d6a7355a1b75b9a1a1f99af975bc7e21fa9a5175ac0c234e8469741dd063918e1e7445d077418e2e7435d6705b8daa1585d6346a91ae42f566b15b88da59a556735a8d6e5595d5f46c90f346290f1189d83a61586266114d8f3638c9e362582b129849660a5d5b1a89d51755cb1a2c08c1d754cdae3834b4734e846d2cecb463018b39447ca863488ab5444d1c64464fef44791ae3fb4b5f2d28b5d3e3cf8e4445d4f2f09d4b2b28b91751caca2f08b89385cdae1584e133858cb23845d430dd892e23c5d3f1ae848d74ec98274dc76a2145d331da89221fc5d2f30e8ef574ace323899c7938ad88e6228e2a6155d273328ca202b8449748c3e619688d614a5d1f0b187b5746c3de1045d1702881a5) (ReplayFast.packedGroup 6 0x3df8fd23ed82f20079de53e4cf923f947771dd9df9466cf3628a4f873a882f23e191991dddde26048812619862a624842e0fb8d1e110844617487fe611877661883e62368e820af878677a9062467903d77ec436615988a77e84363448d7e3508e29778c3ee2089de21115e331ad9879786cd4e35f5de7098818575ecab66205d7703b8c1d5a5cf3638256173508d81583c3862544813205843661588123448d1e75e48330fb80a617e8439204c62a6249e226208cfa29f83ee10f844617285fa17f806602b98461dd97fa62298120f9815e3668b562f6852e2a8903646f90cd18ac3ee349862a204986620c85ca10f5607038848553dc62210d98560fb863e18e988e602816e38554bf11f84820108cb2158481318a92421738d2617483ee20497fa622842e02d843202b98826048b560e394f5490cd260fb924118acd260fb862a490c82610f4813209844518ad4be6118d260fb85fe619862a23388da61888124648036111462b20986291ddd84610d9856189862e1dd80e2602462b18097fa17f986661183e6349842e10d98560fb844600b80ae604877675f862a28c8a36585960661e8a0222e4777611843661583ee188862618c8486355988d18ac6025fe85fe61980ae604838e019815e0f9842e10d985677a9d7e40d87123da8faa061442f0fb87c2583842e23387764909de2111803618a989252f919217485fe6189846236986518ac7c21dd83ee778844602b981202997fa01980364908566788988229f960e10b88ce10d8cfa1f687e661898661eb85ca17f862a611988a75d815e2d5852e7729695778cd1e7785d7b7609885490c7761f083ee10f8d1e779477778c960e10b88ce1f083ee1dd8d26112803602b919260498621f298664909846239987a749ca5625a52430fb960e10b88ce1f08d261128036464986202b981202997fa02d803210d98561578daa62285a6490477713f988678c960e10b83ee62487766189d7a6199e361f9984674998111ddc4fe6218ce2132983a34e9e32124960e10b87c210d83ee1dd876a1f6981202b844a3478d2a622988229f9d2661186263668466326901e4709155749c7c274980ae583842e23383ee157816a78695f975ede32583842e23387c275e87c278c960e10b88ce226896575ec3ee75e5e33583842e10d98560fb9dfe6119e3261884fe6219e366199e3b17f9d8178dc8ce1f088d661e885e1ec87ae3a282c662487e66045e3377f9846159960e10b876a236986617e85fe5fe988a0578d9a78bd846124843613284fe60e86266218d3a1199dde14b5e2746f9019583c3e260e84ca0f998461f083ee5838d1e174843d583d4be779960e624442f1f0843661583ee10b9e26159843e10e8d1e029988a16997f9789c7c210b83ee7898d1e10f844617f80ae61998121f987ca6249e2b77c9861789c7c210b9e226208a7e0fb988a52f989233b9d76779960e6119de2111806602980ae5fe98120578b565a59dca14c5de362284367789855788c3ee02d8d2a1115e0733b8b563715de762287c210d98560fb843e778cd1277e5d7752f989262287c210d98560fb8d923658d9a62398465839dae10e988200c80a615697fa1ab8b5675d560f62287c210d98560fb85ca17398665fe87ce1f9986260480ae0b184463298d1234a9d1e1ee98866208862217853a2d5983a583987952fc43634994bd583c4a618d960d52fd88a6158e4e38a9886178cd4235f442f10d985613f988610b85e21e2c5d2760476f11a80c660245e310b878a13f9886132983a34e9e0652f9862124984677b9dea1db903a3dc901e11a801a178988a3378f89178c4ca60e84fe6218d3a1249e0610b984677a903a3dc901e11a801a40f8f7a45694be6189dee1db842210985fe61987ce62485e2767d11e62045e33398c9a3648dc910bc78a13f9886132983a34e9e0652f986212487c210d98560fb9de600d806602980b610b80ae5fe98826048a7e3399e226119de21789d9e1db903e2d58f7a622915a3268d923765e234909e1f36a8dd9490d8825fe988a2d59241779c4fe62187c210d98560fb9249761cf7a40855fb0fb844a34a9882347988a10d98565fe8b5657e4f8b7848d9a4128c9a3e291651e2c7c210d98560fb85661e29de6611478b15984fe62184ca60e8d3a78194be61884921f0843661583ee7869d86623878a1128ca23368d1e34a8d26157988a62098921688d9629f8e826198c9a23f915661e8f72211901e119478b1f09e1a15984fe62184ca60e8d3a78194be618849210d98560fb80a610b80ae5fe9812169859e1f682be62298666248daa15788fe61e88463aa846639f90267638789761c7c27868566132983a78194be61884920fb8dae15686ae1aa980a61e80c621184624078f723db9d86112806602980b602b97fa62098120568a7e0af8029761c4fe62184367619855786c56610d98560fb803205a844a5fe8d1e1699889781c43678184ca1895e07188843661583ee13284fe)) (q (ReplayFast.packedGroup 6 0x76d878517ec2aa61183e677a8f8a236815e61985fa5fe4ce30f9901a40d846a004852d204c2625fe47774708fad10ac02a01e9811109c77610a9862109804e00c82aa10d862660e98460f9862a12483ee13f87fe621844a34e8ca611988421ed477710a9862109815600c82aa10d862661183e620c83ee4078f7240e852e366988a34787fe112442b109815600c82aa10d862661183e620c83ee10a901e3dc903a149852e2368d9a619988a347877510acce210a82aa10d862657e442760e862a20482aa10d862605584266188f8a40e8f72407842a57ed83a61183e618a8492615846675c8846602987a13f86be53ddd9a621525347391a13e2c2aa61183e620c9dea14b88da366986617f9889337d03e7619d71109cce2337986618a841e109842a055805601380320aa8436189983a61183e620c84920fb8cee119846a75c8842006980a1eb87b6233891239f8e8a14986be624903e6238f7a367915a3268cfa75e4cef18a841e0aa98460f983ee4078f7240e95f9338d83a2048629337c62a055804e0aa843618998460f9883217f988a366852e40e8f724078cde2109e2d337c5fe622862a10782aa10d862660e984620c84920fb87ae1ed88ce39f8e8a6248cee20483e611a801a3e2442b055804e0aa8436189983a61183e620c862a10b83ee10a841e49484fe6218d3a53d8ce261985fe6228d9a337852e78b903e2108f7a1ed915a39f8c99338d4f618a842a107804e0aa843618998460f983ee33895fb77a88ce2359e0e1eb4ce324794f660e862a13f988634e82aa10d862610b842a107925201398460f9849261583ee40e903e3dc8f7a407915a11988421eb87b632d8cc239f8e8a24498923388c9a3679e0a62354f718a842a4ccc41e0aa8436189984610b986247b986623689165af51ef18a84fe621843678e98553dfcd9e623482f3308e0910ad83a18a842a204cd3a13f988510ac1560aa98460f9883210d862610a88ce149903a3dc901e10b966660e862a1249d726028166208981220497fa0aa98460f9842e10d98562919d7d10ac4360aa862610a980a20c8436615824e0ac9331203cf6600a442b0aa984620c842e599843661581665fe842a619966a618880e604838e52d442b18a883210b966610a882e604838252d483b20c842e59982aa611843661588161ff986659a98611e2c69e038855a32c848d172cd425a542ab20c862a124843661583ee13284fe60e98860f88d3a1e288ce53d883a36b91ee17285ce61997fa0aa85621aa86ae61e980a28d80c608e846a14fd01a46f904e1c842ab47b85ce20e8dae0aa862a132983a14f816e3df51ef20e8dae0aa878a233862a13f988620c83ee157803205a95f920ec83a18a42ab20598661e287fe61888d261e882260482be18a841e23384fe62184ca60e8d3a0f88832124843661583ee155855e42886a6055816a407980a0aa97fa3dc80c608e91ee01e93673db8029385ce8a624478b18a878a20ec4fe621843676698551e2c78a61887fe18a84fe62184ca60e84366158dae385883a4d98e4e62294bb3478dcd4d9d80a10b843661585ce14e97fa0aa823a4d9483b20e85ce3df4e1736b87fe18a84ca60e842e10d98560fb816e1ab855a38585ce24197fa61e8636492c2b609893493dfd7fa10b8436615980a0aa823a18e934920ec83210b843661583ee76496651e2cf7e59e862a132983a1e2884661e84fe621843661583ee20e94ba029924959ec62a132983a0f8842e209882262498123a082be1e154bb5fe988620c842e57e967a02b88fe60498660e394b920eddfe18a478b3df862a13f9886132983a0f8842e10d98560fb877e7758e82604989202b883a349878a1124f7f18a8492132983a13f988634e905e3dc901e428843661583ee3df863a18f980a623816e36b9dc5778c2ea250834e28c88bd3dfc62a12484ca60e84fe6218d3a4178f7240790a220c842e10d98563df9892209878a5994f7f18a84ca60e905e3dc901e0f8849213f988634e846a031980a05b801a42890663df915e10d98560fb8ce23a08c9a3649dc71e28559428c3e2188846611a8846031987a1a9980920cc62a124842e10d98560fb856620c8ca23448d1e34998866229892169857616897fa611986605a855a15786222339e1623f986261e83ea3a084ca60e8d3a2119dc520cc56620c986610d985615b984616797fa05a80a606c4833159843661583ee20c988a16990a120cc5660fb8832428d7fa02987753f9c24e6024fb72f68f8776f98812a8ca7e33e8bda2a8483315984366158572787984520bc3ee02b882e1124777205844918ac43661583ee18a85661dd844210f80a65fe859e204c816619477718a84366158d1e62285a616897fa619881620c462b18a989220498661dd803601980a602d80ae5fe98826048bda33e838e10b843661583ee3ed89522538a36233987a3f98f860af98621ff885e1eb4fe70fb8e7e3a098621ff885e1ed4fb72f6909e4288f7a) (ReplayFast.packedGroup 6 0x41f91c64504c8f0aa982633f83de004815e11a97fa3238d3a3a898862f68d066208faf02a8fb53dcc2aa609985616483de6228d9a38a852e3958162625980a2988f713decf7a36b8daa38a4f7b0aa98260f798566198592021840a402919e3ec8f7a5fe838e3b5980a05b855e158861e1ab988e38d98863418dc93dec2aa60983de6158592021840a403917a4659006470905233f816a15785621778e2a1aa86ae61e980a28d80c61c8846a08b8c8e3a88bda06980aa6204ed7056823a061488b0aa98260f798561649812021840a402919e427989240d983a2338e4e3e2988a6118daa2418f7a61e8d1a3418a3662085162508bda0e397fa17795fd146d0a640d901a0fe82aa60983de210851a217846234c8c8a34f987a00480c6623980a222852e6118dae1ab816e15888ce240986628d89d23c58e09222c3fa0aa98261598596164856a5fe9866611816a24086ae154481360e98560fe82aa609888a1eb87b63298cc23a298923b582aa6098cfe23390360f78f8a6118906240987a6198a361f8840e401900a470919e414909e1c88e4e6228dce17788113e2d036406852a1498c8a00484693dec8ce241987a28d89420e38dce17797f9393c8ce0aa98260f79e126118906240987a6198a36251488b40d98560fe80360b198122228e4e1ec8ca639f8e8a62482aa60980860f787ea33f8416403917a4658fb63a84f731af91993dac2aa609856615a855e6114e4f0aa98263938ed7164856a7694e4f23382aa609981202183de14a9846241890261e98667418a36102900a467909e0e18941222c2aa60982c6604808640d901a60e98560f78c7e322846a00480c6602888a2338cee6118906240987a6199d061648a36105900a467909e2514cef0f7856a149488b364804e0fe87b2329888a2c6cdca622488b3648d9a2228b031589845222cd9a36598461ab988d146c2aa60983de210886260e8496119442b05782aa609807e61e83de400842a14b852631f8d9a23388d62399d1a106988a619986212487c217c83fa61584b2125988660e8d4e218848a01187ad10ad0020aa982601f987a0f7903e3de906210a983a146841a1028c823368cf633f8cea3408492125988a6249886620985617c8d8e35f98662c08b1a32d8cbe35188d630785fe61888461df45ff20188660b287b5146c42a60e903a3dc901e45a900214682aa609807e05c987a1f085fe62286121868d9a33d9d1a124849e6218a6a20598921f587ea7819862604988220ccd0e22e88ca219886a0d99d563078d4a361481760e82aa609900201f8cf6746849e62184921f08d0a22e88ca0ce88162228ed63ac48173429df117fc7c20aa98260f785fe6248d162059d1a31e84662119e29205cd161f082aa6098492127988618acd7e32d8eb117fc2aa6098cfe1f89d1a619849617c985510ad0020aa982601f842a6218d4e17f986218a8816746849220c988233b988a1248d833418d7d33bca7e0aa9826400807e746849245a90ce3668b567818a9a6248ad63428d8120ccd0e1f08d4e0fc82aa609883262487ea60488621229d1e03a8e8e20edd56360483334387c277c48171f0880b0aa98263368cfe77d462b35382aa60983de18a45ff10a988635390020aa982601f83de17f862b106840a33686031248d7d17fc42a6218d4e0aa98261f5989217ec4e610dcd0a35f442b0fc90023ea815e0aa982601f83de33a9d1a106849212c985610885f229a988a387988e355868a1d7848208b886206398622d5842a620442f03b848910ac2aa60987d21f59812624842702c911d108c7c20fc82aa609986674187c61f8986262488623a29d1d0aac62a13282a9008c52e0088c990aac436615842a6198a4610a986618a849220c82aa611983a10d862613f988634e84263388f6a41398561c88e36393988e622842e18097fa205823a108980a1af987910bc62a13f988610d985638d988e393988a36994b910ac62a20c843613f988617e87fe10b985647b842a59f8a6e3e2442b17e842a217880910ac4366158a4261e44270aa98463648d9a6228d1e37382aa6118d9e6238d9a6228c9617e983a18a84fe6218d3a10d86260f9849217f860261997fa0578816108987a1af980a0319d724078cee3dc82ba0b18f6e10a442318a842217e87fe60e84fe6218d3a10982aa10d862661183e6124842e61583ee2358a3677a9dee75f903a21098123dc82c6747901e333846a02e8061205d7fa17e87fe0aa8436189842e492985517ed83a618862a12482aa61183e610d862613f988634e85fa40e8f724078466211987a75c980a615883a205933218a4f8b397989520ec5fa40f8f7a41882aa10d862620c842e3e2966620e88ce59e4f8b60e862a12482aa61183e610d862613f988634e85fa40e8f724078466211987a75c980a61588171af9d9917ed83a18a84fe6218d3a0aa8436189984620c849210b85fa3e288ce23688e6619987a2059d253e2c3e614a85263248012007846a))) (q (q (ReplayFast.packedGroup 6 0x1358892621983a1ef803601782ba0bc8bda620801a153cca22ad401b2f698820aa982633f8ab63278d1a6228eea3a5801a62540cb20198921f0880260487fa61980223298cb63308cce39f80ca124850a135988660e8eea6258b1a0aa98260f78cfe021841a403917a4658ea22f69882006854e5fe45ff170855d006c2aa60983de021841a402919e387988e34e909e3ec900246f9152406838e253895217f801a0048c9a36d819117fcd3a0aa98260f78b4611a8982188969661e40cb00887c220098121fe986620198921e582aa60983de33f8086106900a467900e45e919606f98863ba989629d88c60d38e7e3338ca63f58fb23a88bda62080ca622854e5fe838e0ba801e061822e1d8875e186867e387988d153c0aa2ad437f2b48061032c802604880662482aa60983de33f87c2021841a403917a4658e7e3298ea22f698820328fae5fe40cb200981220198920aa98260f78cfe1f08086106900e45e919639f80221fe98663f58ca63308796402919e06f98863ba989629d88c60d38ea22f698823338cb64278fb240091be40d901a1d983fa0e3894e0ba801e0df818608b8dd22ad875e171802e188984612288e2235983a12780c906fccb63298d7d008c3fa0aa98260f79856008849212584b260e98862188d4e122804201180ea06f87ae1ef87c220088063298cc23a398126248f6a0218cfe1069012361914a2b59d56436851b62081e729f8bda2a741bf61582aa6098022125983a12488620fe84b26218d4e12280e260280ea03b804a011848218883de23381be1ed87c220087fa201981261998920218cfe0798592611841a15390024028cd646f919e34190364278e4e62241e70f7856a058852640f919e402841906fcca63a3879e30788c23118d85008d8560fe82aa60983de146886206f88ce1898622368984615a81e617f8fb6122986613987fa20298862898e7e1ea8e8a6248f6640091be40d915233b8022058988e1ae98093d9c2aa60983de10384121fa80660c39811289c2aa609856a18883fa0f79d1e289981262380861ae8412602900205891be40d852517fc2aa6098cb63558d4e623988633a8a25079c8ce00b804603b80ea03885fe6028e8e3a2879e30781e66244da3615851a06f86261a8988e38a8e366218d061399e19189c8620fe862617f8f65289c3fa0aa98260f7856a18c8d9e14a903e467900a10384121f08086747981117fc8ce21883fa0aa982600b804201180e21ed980a1f087fa61985fe400900640291be470919e40d90524278a26611862e28dc16233b4a270aa9826164890661e864228d8e4e1c8988a08b823a5fe85de068462723388620fe8cb61ea8e8e3a2879e123989200b80ee03a80e2307980a07998462408906108987a0ec86420e69585079c2aa6098cfe0f7862e15a8162149903e467900a10387ea60483660bf41bf146886261583fa0aa98260f7862636881be2c08f6a15898463de8cb639f8e8a1238482624804602e80e21398cfe1eb980a62187c21fe88a6058840e619900246f90363ef915233b8022235988e61e8a2638383962d881e53dec3fa21887be0118f6711f848e1398d5653d4b030fe8cb2330848e11dc0461ef41bf615851a21886260fe8f6606f804603884761eb87be60287fa329986617f900246f90362c0984635f8f793d9d8561468d5635394f52c0c1622c041bf615851a21886260fe82aa60983de12284e66218cea3de984615a8fb661987fa1ec87ae39f8e8a0ae82ca0b1989260480861fa840a400900646f91c23d990364549052008988e1ad86ba61e83b2602816214b8cee325802a3f6872239781be6258a6e5684fdb262898256740233678d360084fb70aa982615a88620fe85fe40091be40d8b02058980a74f86b2623987a3e1cd9e7484f7b62198561468f731a89d99368c86218983fa0aa9826010804e05587ae1ef88021fe8cb66049866123808616485fe400900a46f919e40d8fb22c098461a7816a60297fa0e38ed52c0c2aa60985920f7852e33b8d9e2359e3262346270fe862218988df010804e1238cb61ef462718883fa189848e01180e21ef980a330862e2c046271888cb235585626238632611451b61583fa60e851a188863a189863e18d980a623987a05b8dae2418561146d8560aa98260f7851a46f900217f98661fe88de202841201980862049811202c7fa20248df0fe82aa6098566165856a16697fa611988a05a8fd9204c2c60c345ff0aa98260f7891e164881262488063a285fe6228cf6104808e6208d223ac45ff0fe8e8a17f88060aa98260f78d16222840a1049d063408cea7479882621886a2a180b27558ab1222cd160aa9826019808e3e148130f78cfe1f8840d146d83a61587660fe82aa60983de406903614688121f088021fe8806604986662485922228f7a6118f8a23888d6237987a0328f71323cf363d840cb0aa98260f78086102900e45e91965f797da323852e3228da2119846a0328eca2148c62) (ReplayFast.packedGroup 6 0x6118d9a1cc880662485ee6198e160aa982633f801a23383de001808614c981240f9036200919e46f900a425840e251849228c88b9146c73200882aa609851a02198122008fba6198e165a14fbb2008a6a25e451b1cc880662482aa609851a1f087ea6048fb7028830d146c2aa6098732201989233f801a23383de106900a467909e14698462408906619987a28e8945146d00246f9036393988a0aa982600688ce00883fa0f78d9a7848532188851a058987a6028a5e09f87593a2ddca40048070fe88063a287b5146c656192851a60280e260e4faf45290d93dec2aa609857e16a9da53a8c67a1564e4f1cc801a23380220aa98260f78dd615985f217185f6619891261197fa01f815e3938532367988e3a898861ea900a467909e3858f670e2894d385c3fa0aa98261f087e238587b53a8c0221428d061784e4f0aa982601f8022297986640f9046467914a4028fba1ea9886142838a061822e1d7868e08d9809368de264004d8b3418dd22c6ccb235f48fb29784d61a087511eac2aa6098cea0f7841a10484221ef473300682aa609804e00d873215988fa6198902611857e1ea48fb15982aa60985aa1eac1b25fe47330aa82c6604801a1ea879a0ae88ce23e9866741873262283862c698923458ea92c6c2aa60980860f78cfe106900a403919e45e909e3f59de11ccc2c60aa88fa7419812619801a1e682ba00883fa2c6834e22f88c229784d61cc873e61e983a19996652c6c2aa60983de491900e45e8fd602183860ba48fb0aa98260b19812021801a1e6804623380220fe83de202890223e8a6a611987a146876e6229e12289d03e467900a104849222e47bf12798391dbca6a17c8979153c2aa60983de106900246f9036784852a149988a367816217c988e6028696599451b188864a60e84d611f401b008801a146986629a896d146c2aa60983de00683fa1db87b23a2989233f854e1eb82c660480861fa841a402919e427851a28c960d146c0220aa982600683fa1db87b23a298921eb82c660487ea15383de33f8086106900e45e8fd60ae87be22f838e0d397fa14682ed1dbc54e00680220aa98260f7885e218987a60e876e29a896617b85be17c97fa611988a1928d9a057842a772852d1dbc86260e885e61e8842153801a00883fa0aa982628998923a291920b1981274180861db8ea9289d866217987a153801a00882aa60987e228994fa61982aa60987e228e970e59f88d661185c20e297f9289c2aa60987e2218983a21a8866153801a28c889e2268b1a5278a2612798852c6c3860e298125fe82c62acc0a20bf4a270aa98260f78cfe254909e467900a106808e3639d56620476f0aa98260f78ca23368d0a10698864008d3a12791be406876e119864a61147bf153801a0fe82aa60983de1ec87ae3a282ba0b198926048cfe02187ea106900e45e8fd60ba85ff0d388bd153c01a00883fa0aa982615980ca611857a15340cb15980ca153d86629a8965032c2aa60985aa16b80ca5fe401b00883fa0aa98261fe986600685aa15e85ae5fe9846032d88a05a8daa17f401b0aa9826201989233f880260480861fe98661f080220fe83de106900246f901a40d80ca006854e1ef8842217886261e983a1899846170816a17f85521998dae238c67a623980a224cd3e1e5c0c611c462719288d614a8526322801211c454f0aa98260f78cfe1f08086106900e45e8fd60fe82ba1e4851a0e182f1146c05e00d804e2f6988215398460e18519153c54e17f451b2f698820aa98260f78cfe021841a402919e427851a3438d1a621988a25389523878e462358a32623989661e8692466451b2f6988201780362ad401b03282aa60983de201989233f87c22009812021841a404914a436900e45e8fd640091be40d87fa61983fa5fe838e006879660e8626127988614687be00d805e0ae82ca0bc8bda620854e3438ab27558d46335451b0aa9826201989233f88026048086219886a3638ad675585191e5c0220fe88621ef804611f868a1a08672623987a3e19845189d7fa006880260487fa619838e03282aa60983de201989233f87c2021841a402919e3ec900246f901a00883fa18987961db8d3234e8d3e621988e19f9d52158816e2e28aca362476f0fe82aa60983de1db8562013816e1ef980a21080c611b476f0aa98260f7862219e876d1e5d7fa40d901a61982aa60983de611815e061822e1e5852e3e28c8a2359d7261e980a1e7ca5e1a3875d1e5d846188864a61e874f297875d189d7fa006880260487fa619838e03282aa60983de201989233f87c2021841a403917a3f5900a467909e3ec900246f903640680223648626061822e1e5984614b8622194864a623987a3698a5e186874d1e5c95228c8762150875d189ccc632882aa60980860fe83de004801e05782f26118bda36b98826238ab634f803611b88421ef401b20098121fe98660e380ca0aa98260f788066248cfe1f08086106900e45e8fd600883fa124850a)) (q (ReplayFast.packedGroup 6 0x25b415722198460aa982621a842a400980a46f86be055988d237c88661182aa609856615a98562968971224c00e326488700698620aa98260fd86761aa98566238d3e428901a46f90022218596164859a5fe986662288fe20c488700698620aa982621a87c21f1986623f8a5638a85da25a486b0aa98260f7840a10380660238cfe620911e6244867028806120ccdaa05a85de157480b3458dd91eac2aa10998251e9c16a76c41b71a48f7e06d47a30fe88dd06dc2aa60983de188868e14b816260241af06b803206d453328c85311dbc62219c85ea6114427340842662044770fe8e8e22184761224667341864b35384de35f41573678155189d88e60285ef367865e058852d146c68635384de581442b031864e0f7842a11a8c7a322840e3a2819110ac3de406901e46f91c2400903a1038c7e06441970ee93d5064c162193852d055c65234f8ce1008c0ee121401b008801a055878e219885e21887a261e983a064889e0e985ee199872a1d181961928662611980a151821a00b82fd065c02206486661d1872a17b8196055885e00688660e9889e28c851a619886260e987a1e8878e21088ce10a984617085465fe838a25290960bf91be00b90a608689ce0e6980910ad87a0aa98260f7862646f842a2ac97f9199c196055885e006886600881920e98a76625889e28c851a619886260e987a21088ce0fe86661db98461e985ea40e91c242a89ce274839a3c6980a1a5988d1e9d40e55d83b652d476f0fe8156218983a217987a1998196219802206483a629d989621a8f3e1e9839a602867a17d967636b876d1e9d576560867e1dbcf1a62345f705b8ea117bc196008819228c851a6198156218983a217987a210801a23382aa60983de6049d060218386250909e425919e46f900a189924610698466228cda153c5c678741970088192146986600683fa0aa98261598f7a16b857a5fe988a611816a36a855a1ce81ad064c51a6198156218983a217987a00687a61e3884200883fa0aa98260f781926049d0602185ee611854e06585663de85ae19997fa622816a36a855a19f867a623980a34f8dd20318d0611c9886406849e46f9002105419717b98460aa9d06604986623398260f78196400900a46f919e406909e17d8666599867e23845f717097fa0e3894d153c2aa6098cfe33a854d065c2aa60998120219d060f7819517bc2aa60998120219d0661983de15e862646f9002065c41a1ea8cfe15341931469866055886260e885e61e884200882aa60983de064819615985c617d98465fe864a18991be10a4197064851a61982aa6098196620876e611857a008801a146819206598821db98460fe8156218983a217987a19998661e3884223382aa60983de18991be40085ee1ea9886142883117bc2aa60983de001807e14997fa40e91c242a85ed1dbcd1a7874197064851a6198156218983a217987a00687a61e388420aa98260f78d020238196611857a1db900246f86274069036189476f61982aa60983de10687aa1f898866248d063ac45eb0aa982615e83de3e1852662381621a59809065c3fa055886260e885e61e8666064851a619801a21088ce00882aa60983de36a81963de97fa028816a17b81aa15690ae09f867e467980a6239022224419761e866659c82aa609808e340986661e88ce0f7867e19e988e6028d3e0318472406902246f919e40090ae10484921d887320a941931469866055886260e885e61e801a1e8878e21080220fe82aa60983de6228cf616b876e400900a46f919e406903645b8fb618997fa6118192199880a6208b5659b867e6238d96371419362282aa60983de0558842146986616b876e40091be40d886260e885e61e901a1899846006853a15183fa008878e1e88fb65fe900a4678fb20e281922d598822a180b22ad8aaa0188d0e17a41930aa982601f83de0648196004822e240846e124875d240cd3a621850a1d748173228471202c0b20c3476f0aa9826055801a1e8878e1db807e3ed97f91dbc51a61982aa60985ae33d815600687a61e383de10687aa1f8854f621854e62445ef028873206a816617b473309f85ef6028a3a14cc39a273451b0558862217801a21a88661e388ce008880a2408a6a611851a1db988a14c97fa17b8979153cd0a3aa45330aa98260f7987a60e864a784904a42c917240f919e402903646f8d9a29a807e1538412205849e62498861fa9e0660498822a180b27558d0e2ab451b055801a0088a6a1e3856625e415700682aa6098e4e622815616b85827694157393988a0aa98261cc88066248cfe00688ce00883de05597fa01f851a61987fa2408a6a6118d9a0578a2614c451b0aa982605597fa01f8732201989233f801a23383de385841a402919e4278f65055ce4e62282aa6098732201989233f801a23380220f7851a17b85c261998463858d9a251841a400900a46f919e40d909e14c894e0558162602827e06980a20e19811251ce4e622802214685c2) (ReplayFast.packedGroup 6 0x1ab988e34f846640691be40080ca5fe88326228cf61668065032c2aa609849600698620f7859601f886a10487c21f58cda3ae9891009c00e61582aa609983a125801a618800661e88462349866239984623386220f781ba03186ca1188dae406901e46f91c24008f6e009886a1dc80ca5fe807e05684123218029032c3f605a85d615740270fd82aa60985963da816a5fe400f001987a188801a61882aa60983de00398921f58cfe3a0802623388e6234984661983f619e867219f980a60e988e031884634f8472406901e46f91c2400905e1e0800a0af841a604881a0324027006986200398923a082aa6098cfe1f586220f781b6611815660e868a1a18422623980a058853640f919e4029062456878600280261068c9a1608d366228666621415706d9846006986200398923a082aa60987d6001987a18883de211877e419917a4099042109980a1a5988e3678d3e055442705880c6205853506dc01a618800e6248e820aa98261f5800661e86220f7867a19c867e602983a62388460318d3e1df9db611c400f0aa9826109800e3368cf6622854e109800e001987a188801a61882aa6099846239842a602868660e81b6211903e467840506dc00661e801a61888e60aa9826109800e33d988a18885ea06d9865101cc8231e83de408906211984061df442b001842a0aa9826109800e33a988633d988a06e86661b3442b109800e31e800661e862200698620aa98260f7867e1a28696611983a60288e621180c605884727778535109c00661e862200698620aa98260f78d92322842260e8846109988e19f869610a9846602988a23980c60588d1611c901e470903a149856637344273648d9e365984662285c6202442319c868a3df9845003c00661e801a618800e34c8422211983a1a284d66238d3610d9885108cd32001987a188801a61882aa60983de108988e19f868a1a5984660e980a2398d3a03181626218536342903e46790221808461108cd3234f8d3660e98861378435003c00661e862200698620aa98260f78426622842a623800e45990b240b904a108984619e8672602983a031884611c442b001987a188801a61882aa60983de19f868a1a5984660e980a1088846031903e7618471003c426622800661e862200698620aa98260f7800e470900640e905e108984619e8672602983a031884611c902246790ae388989610a88ce234986629c85be25c442b0069862001987a19c983a211867a60286220aa98260f7853210a856616b986617c9dd6604883625e442b0069862001987a19c983a21182aa609842a1f18626619442b0f7877a0028419108c3de2398582784400f407800e6218d0a109988a001987a188801a61882aa60983de1428d7e32d8d4e60e884611c8002031980a19e984616084221819865003c2aa60983de189986610a800e023808632698826048e7e348882a3ac462720786261cccca63ab46272078eb9181c81e3aa45f31f0897910ac00661e801a61882aa60983de1f1842215e984619e8672602983a03188461278b463688415109c88a001987a188801a61882aa60983de06d986623487c6108857a16a98465fe867a19c980a60e80c62118472406902246f919e40090ae15984161cc85321248761108c01a61882aa60987c6001987a23486220f7841a40091be406903614a876e611983a19e88461e5980906dc5f2375415711c801214d40070aa982606d98460558582622856a61580061a0983a12798861598d0637741b700182aa60986761a698561259839055c0060aa98260f78156467903e06d9856125983a1ad86b218941570018492188801a61882aa60983de4029022456815610886821a3869260e980a62380c63678d3e11c8a5e210842a624842622e988a1f0888a106442b0f787d63a0889210644270aa98260f78425108c156418900a00184920aa9826615849660e86b61088e29109c8ba1f0882a4919811108c01a61882aa60983de10898921f58e82106800a021807e1e198125fe88da6198a56206860625e442321b82aa60983de222841a1f0842229588b9055d062001849200698620aa98260f78c8233f8406624815660482be1e0878621088da6198a5620788b9055c2aa6098cfe1099891001c01a61882aa60983de001983a1a0869a1ad86b26159846623980a15a85ee40f919e402886a1f087d662480663368eb9019c01a61882aa609886a1f598920f784122228e29001c62200698620aa98260f78886611842a6228cf6366858205587d662480661da87aa467903e14b8006004841236884611eac3de4029022104800211840670aa98261608cf60f78f8a46f900210480660239d9d10ac8de619888661186220aa98260f7842a23387aa15a98561a38692602988e0588d9e34f8cde14d47ab237986610a88ce2219846188801a61882aa60983de0558f8a1f487d646f981262490021ea888a10448df221984600698620aa98261f1857a055442b23781561f08a56)))) (q (q (q (ReplayFast.packedGroup 6 0x4294fbf46f8fbd326d15e32650974588c99424d1563264c634518c61420d1423184c0344e8c0141fd136300507b44f8c013ddd1323004ac74388ac500acf7600a446f0f8846d3cacc6a3ca4fb73b29d2d356cc463ed41530fe815111dcd5a11d4aa30228aa117bc3e617b45f70fd85f5419c3f258140cb0fd80c9418c3f6759505f3559d59112c3ee11244470fb84452a9ca862a9443f0fb843d110c3ee110443b0fb8439122c3f2122448f0fc848d154c3f615444870fc8485120c3f2120447f0fc847d2aaca862aa4aaf2a18aad158c3f615845570fd8555157c3f6157455b0fd85590aac2aa60947bb0fe87b91edc3fa1ed47af0fe87ad1ecc3fa1ec505b0fe9d1d3a4ced23a4451b0fc8519412c5ba7654fe30d28fe12b3cace307430b0118309410c76e018503b07e8a0e0ea503728785d540bcd0a3a98cb635f50270c7885910bceda10b50232b28c1d406c0f6403ca8e2cd500b2c38c1d17ac5ea43e4fff17c8af13fccab63be41eb07a81f20184feb3b28ef520dc3ee20d4fe71088a513f8ca1a0eb4fdf1c58a513f6cc6a3b18f213f5d1ae43b4fbb4328ff13edc33204e836d3e2cefe46891ce31a91ca3c84f873c28c6a26c8ece3c8453314c90913e0cf0a26c88911e0caca2f187813dfceca3bf4f7b28780192f8cbd62f84f732af8af93dbce7a46a91ae4604f6b44091ce4688efd3d9ca922bc4eb300a914a3e04eaf311813a0ad82b205981b202a80a22cd8ea3305836d3a2c2027514e7f3bf8de6357cd5e46c4e4f453912538ad89e60b849e6104e174739101371cc6a3b18dc5199c3f61994ddf2708c85371cdea39d8f2a189917d366cbee2fa8859365cbd630a82e63a78be5357ce76348d18a4614cef2858411338d8526d2849a6b54c9327084521b99b49321c4522164c832ad8ef531fca0a0064b472e082252add1124694127049811e0184ab33a78ef529cd1c64244a3702481a9289d1ce41e4a073bd89d34949079273c626468496b473912e300494f3b48eda335494b43290c5251d1da250d18a44349033b29d350b0c84e21682c21e148ff27f8f5e238cf3e237cc1a0e948931da9d41222dc6a221ce426fe486b28583a520ecc3235a8efd20dcd1210f483327883a520ac7e26bb481f214881746b9081108c422472480b27f8f3d1eac04e06c47972858f451e0c1fe2e241530b187ad053c14e00b81511dfc76a70c477b27b85d51dbc1ea0e8466736a8559189d1ce47246070e9890e0cf834a1ed46032b28b4117ecafe17cd11a17ad1c643a45db28185d70d283a514cd1c6474452b44691c63f7442f3508f3910ad14e3ff44274718fe9108d1ce42d44130cc83a5101c08e10440cb05a86a27624067043802740691be3e540233578d5a307401f36b8e09006cede3cf40170fc8d5e10b400f0fc88ba21e8c1e3578021001c01a61882aa60983de00398560098006159856a1668596611988a5fe8daa05a800a60480861f482be005801e105900246f905a1e18e822029891007c00e61582aa6098006166988a15a98461598daa3368dd9005c00e61582aa6098006166988a15a98461598daa12c8065002c0a206c4007009800e615862200698620aa98260f7800a001801660e80ca62184b221a900246f903641684221e1801e33b8405108c00600398560aa9826032988612c886a40091be40d801660e802618883de324852a3dc9845101d8461a78fe5055d14e3f840cb006986210198923a082aa6098cfe001801660e84e635383f20028026003985610884e6353801a61882aa60983de210887621e877e0329066620917a0238155101c006005840660e442312280e23f941b705a81a1001c01a61882aa60987d662487c20018d163ae4007001983a00698620aa98261f5989206d840735385f906dc00e774400700698620aa98261f598920039856001987a18883de211849606d988633a8d3a119901a46f9002104888a76041b700698620aa98261f598921f08421002c00e615800661e8a42002401700398560aa9826125801a618800661e884600986220f7886a40091be406905a11880161de41574038419002c0260039856001987a188801a61882aa60983de002980a06d983a1ae869e6239846367852a40e91c2414872212484b205541b721184961c8905646784061ea400b0039856001987a188801a61882aa60983de002983a211849603187227808461002c00e615801a61882aa60983de06d919e402800a1f087d662484266208d02023841212c842262144273488eb9108cd0a3ae41b7009800e61586220aa982640f905628d8722611849212c86a2055d88638a8d4e360400b009800e615801a61882aa60983de402906221a84b26218d4e002886a1248435002d89233f8e82106800a1e140cb3438839009c00e615800661e801a61888e661180261a8988e234986638a8e3636a85da019d8863418dd1009c00661e801a61888e661183f6233800e61586220aa98260f7983a2118496009980a) (ReplayFast.packedGroup 6 0x50e94123c689c215a83aa6a594221ab9a2d60eda5e24f93f650489e21cf8a7955dcc2a3d28f5e50f916d516d8263ed8ada22c88a6226945a3d28f5e50f946a30a82e655d545b3ed88b251a88b23ed98265168c3e31d8bce560c3ba4b3545b6098ada0b98c2a22c8fb652d889a560943e2f9916e35a8f4e51655836098ada0b98c2a22c8fb652d89e63cf8ebe560582722c93da3edcfb6554889a3ed98263b29509609cada3a782e230e958319988a62f9916e1cc8e463979a8e691873e37552473b28ec65434fb72b68fb656092462988f5e5f5889a0b686665da83aa609982b0f393bd609c1fe07e97ca5bc8e1260952475608fb62b682da19988b2226982a0f392455f3d7ce37b96f55f8cdea37996e9491c80a5f8976a49193be2789a6e0ea89c207e96f146fd1be3bf582b5608fb63d397e320297d5418c61e4188609560cfb60ed95f13edcada0b68c3a229889a3a78d9644491a656097e20ed95ba3be8fb60f38e5e4c28666229874a1cc9a45560cd9644491a63a782da3d28f5e3ed95815f8c89a5f88ec63b2880a5db57e32b68c3a0b683ce3a78be645b8666229873220288de1d28e5e691567b30f8bce2d048df3d393c1202c9fe23788092b6d83a60a866622c88a653e942a30a88a622698525c18eca0c78ada3d3974661188a60b797e259e98170f393755f8cc76302880a0ed95ad2b6c2de30a8bd65f89a863bf85120f391a24699816610896a4448ad9615cbce04f8c3e2d0585335a98470f398435c993763fccc3e2f38c752f9cc2a3fc8be560ec8a65cf582b19988a660a973d60bc2160ea582b229889a5c18f5e29888a622c974650a94fa0b783b60f395ae4dd83aa07e81fe5b18e125ce98272708dee69958134fd89030c989ae240567b2e68bca5cc967a5ce4e4f2f987f339387f1602dda23ec57fb3b28ec65db570f5c3980a5fe9ba616a9911602c56a165859264557fb15e857e64b570f5c39ad263a85866ae570f5c398e61679abd5f7c56a16685926f257db15e85826fe570f15c856e63b430b00b83095a5d69627289b656c569756289ba5b255cb57289b2271958d59fcd6a37155cb26f89aa27095c959ecabe3ff56772d28ffe391913552fcf2a2c8c9ce3bf4b072c88b063074d4b3528d4630745fb2ed85f92adcab62f9482b52f967620a9c4559dc7ce1f59b0552fdb4252f9c9559bd76a57c89c65f5566b70b824e682566730a960f3a7916d581cc2a3a78eca45b55ff2a48be157ec3c24ec559f3a79375560cc2a5c1976e3a78ec645b557745b8e9e50a543f3b18eca50f54f700c8559199c8b22298305177c5de19954bf1f19c4d52ec9de41cc53a2444e4f393907152dce9e51a540f2738f85491d46a5da97d65e2831e207ceca3e189b21da881e47543134918b310c1c31200d83054d9cdea3ca533305b80611e2c16e1e252533c289b63c8524b05a8559491c09e76f51ef3018b85473cd6239d43b330683b1454c9b64545017029844937fc41a428901537ecdfe37e8cd53bececa3be51cb0b98ffd3dacd6a30c8ec62d28abe3da51c70b99a61470cbde2ad8eed46fd07a46d51af2b28b8546acd6e3c0519f1ab9d51466cc0a306836d465c0aa2aa51932aa8d2d463cabe43e420f081820e018518b35d8f7d461cd2a76f517b2cd8a8e2f8517325091da3ca45fb2a485fa2f8516f3208be545ac0aa2ab516731a831e3b3907a4778f1d458cb6a2518f1d457c16606a515b3b78a1e3d1514f3b1914d455ca163cf4ffb2508ff9454cdea3c9514f3798f1d452c0a206851472f58b422ce8aba2a38f764448bdd1e4ccb63a945f317c8bdd0d0c3421e4500f4038bdd450cabe2db513f0278aa944ec0aa06c4f6b3798f6a2da51372a48be22d690ae4484b772dd89463c94fff2a48ffe2f84f8f3e3918d17acaf217a8b5944cc33e018512f3d88c752b6cada2f847931e482cd3aecab62f747331cc8eb9449ccea746511f0cf82cd425ceb2425511b3c28f21443cd0e2ab51033878b6943fc0b634a844943ecb4a2da50ef37a89c23ca50eb3798b69438c02a3ec40db0368c1d437cb5a2da8e1643d4dc73d38dc5377cece37741970f08195101cd0210150db0fd94bd1e2c3f61e247a717087a5064c3e206450d31289829432c4aa75a44630f884611e1c3ea1e1446b0f8846911cc3e211c44670f8846514bc3e614b45270f9852514dc3e614d4a9b29f8a992a7ca7e2a7440f0f7840d106c3de1064b6f3198b6d2f9cbd62f94bdf2f58bdd3c8cc6a3c8439f31b839d3c9cc6a3c94f1f31a8f1d3cbcc6a3cb4b7b3198b792ddcc662dd4b6b3198b692dccc662dc44170f78415102c3de10250774329075318d14e318507b453907900ad19e00a4fd34678fd13e7d19e3e750934709091431d1c24d950b347090d1426d1c24265007470900542bd18a43f5033462903141fd1ae41f50ab46b91a9420d1c642050a747190f941bd1c641b508f473908d428d0b24374fcb4528fc93e8d14a3e8480f46f880d427d1be)) (q (ReplayFast.packedGroup 6 0x281cc2a28142cf1e682cd650dc1e73c85766f7587f6508bda63242cf0cb82cd583d87e72a84b66c44ea36fb9bfe2f69a31301cc063a84ad32b480f152ac13a67b9e6d403cb422cd8d0e76f4f0303380920524ef7311836e05088b92accc2a2ac48f34748a7223c4ef32f590813a6cd6a52a4e7f2dc8f8e39d4c9b3b18e7d17cc5f22bc47873a68e961e19d8e326411b30a8e9e5838ef60b491a60db9112305900d045c11600081192facef22fa8f017a8cec67a7cde67a6cf2a2518b713aecc2a3ae4d5f3a78c2a1c58d6e35791a93aecd6a2a48a073ae8f01240ceca28189017a5d23248d80617a4c336048836d320cc322a48e9e3205e8f28383a57a1cbb67a15e8b3b18f0a37991617a1ca9230e883a35a91a646c911243c8be20d48afd7a0c9261c28a5179fcede3b487b579ecc3a0b8960d5f6c98e260950d080c2023808b9117ecc2617e4fff3098ffd43bcece43b433f0cf83a1103ccea103569715a97d9572d6963c595c952ec95a52e4ac730e8f7d2a0ca822b141970f2819579ccf5279c583736b9835749c09a74944070f784051e9c3f61e95e770cc883179ccf0a2638fd9320cc822f750df2d290dd493d24e370929567bccba32a8d7d60fc1c667b4e5760f9e723958f5e6accb324a59ab24ab5cc748083b64894b332a18a8a32e8caa30f8bce2cc8b3604f8d7d6acd2ba2a18cc632e8caa35e928a2ed8a9235a9cb62f292a23818de67314e572a18cba32a8ff235e92ae4a5928a35a8a927309cca3958dc27028746493583f47e83ba4894e2b60f8e2a12a84b66ac5e7332a8cc63725e5b3828b956abc4f2110526737b8de6499583f6279b961269b2d434d81a79690d26ab84ae60f5e6f2a18a8a79acc462cf5e670ff9d3e16b9be1798cfba0e449eb27a8a79797c18263b52b33b792b1796d81a6169ade1269b51795c4f678f52b30ce8c1d4a6d29a4a38a924ac48ef2af8c362a482de2f88ffe4458e1629548eb23b8c5e23a50a305b8dae428540f30e940e3df485730e8eca0c78f7e4688a2621541a301081a1794c0aa3469dbd177c16a1775e4f0fe83f624550cb0f890c9792c0d60515e4700e81b1790c16a1545e3f3449e3b029844178dc86e78ccd4e1205e2f3a0878578acd12140809a1105dff13a9dfd787c10e785cfa24044dd332c8dd1784c3b648d5e0f2ca8149782cd4e1225e0703580ce1b0539b4c3898a4e65e030ee93a177fcd4e03584895bbcde65bb5dfb355848177dc0e211f5df3035848577bc0d611f5deb3538485779c23202f8105778cda276c5dd76028185774c3820615dc70e681d176ec0c27695db7355848511bc0c211b5db3031866a769cd3e11a5d9f4b293020ed92e92ffc0ce087484f3559065212c84e2ff8849766c16e1a78559765c0822a69dba0625d9301f9d19762cb1677350a31ab85593e9d0a23e95d8327d88993c9cdf23c95d7f3b18f4e3c75ad7024827a6b548830b288821ed51533c291510d2c34a27b83ad75ecde62b68ece45c5d6b64b9ad216c9bf96a8c09e3438b1e2ab45d336a8d1e1748dd161ecec661e583719f8559607c4526d454ab35b94a9587cd6a587581b60784b212984ba606581f60784b61279835607daa26075d677599bc66be856a6fd5d67759856e1649ac5759dade15e9bad756cdae492593b64e9afa65485966fd593b756993a16498f9756c5aa1679add755cd6e5805d430e6956574fdd4274f991616098ed74fc58e74f5d436559afe15f9bc96f8dbe216185aa6b25be3649857a63f440f127840d651dbe215e9b31646c49e1299ad1634d8d26469bd61619961646c58a16d9919634dc566ef858e6515517021808e01f98d14e4d51606081764e447f73a787f5545d2e605f951574fc5b26af5d37029843941dc66623047f736582e644a90761fd5d2f19f855736b85556a8c4aa6a85d2713c8439748c04e0c34be735b8be5747ce9e2f95d07347843d713c1820e45c333c5943d446cec64465aef02a9ad705981a56a5c16a0695a8732e8cc63835a673508d7a68bcca238358975cc8dc25a158933128b69623ce023d04c573158b69620d0aa20e587b3bd89ce3c7586700b81a5618c022123585332c8d7907ad45a07a58472508c0107ac1ea0ea41ef07b81f6018584305982211eccca61ec583b2788a79609cc0e3058b3d604cda211a557700d87b5516c33e0e9437b26b8326240837a422842a0e7513727883a944cc33e20c47f33a78d960b9892e1da87f1440cf8214c8f8543ac0920694b732d28b713edc53a2424f1b0d191312b6cbb62d28abe43a4a572ed8b4a4409135226c1fa0ea466722688b23ed943a2b6889a22c8fb6609866651a8e9e0b99576295880a365911628998125114a573659116423943a51c8f8251146673ed88b251a945a6098fb62b688b22268e9e0b99576199880a4fd466722688b23ed8ada3a798260b9957651682e630a8e9e22688b250f916e365912a41d8666229873260e891e29a8a5625687f66919a6a4fd9472) (ReplayFast.packedGroup 6 0x41d88bd2dccba22dc4b0330995fd241c27a3c0487f3119e911e8c87e1a689061e88b021584a572af8a553dacba23da56772ea9675472cc2647246072ad860523bcba223b5f57137875d7b0c6167b086097ccc5a663b517745d97c93face9e3fa5f235da8e9e5c14afb03f8af92face9e36591124698be9621d8866c6849a6e048f723d91d145ecc2a2f58eca35b8b6e46f91a62ae911245e4dc71ba8dc57b4c93e7135173379917243e522321088b93dfcf0a3e24b6f35b8f7d2b6c32e0bd836d29cc1722db499f2ed8ada3798b4a2af910a4588c4e41f48f729c88f5265c9962674f8b3b18f89470c0ae10e42cf0bd82cd44bc72e7d54b6f0a882b606e8b9a2db490330a8e9e2404eef1289db92b0c7420ac4ab70fe83f624240b702d8ac251397a63bb97965e68eba23692222b080b65138c423bb979635a8ab65d38eca0c997a630a8bd631b918a46891be2898aba2af8db65e896da2f2820244b4eef02d8ab65d397a62b0944e3bb88da470922322b9645470cff23d88bce2b080b65138c4604e8ab65d38eca0c997a630a8bd631b8d6e3df91be4688aba2898b364038db602c80aa5b6919a0a982b61a5868e3d14ab702d97a62b0944e5e68ab65e591c23ae4ab70ce97a630a813a31188a2225836e59188da0b48ab52bccaf2486dd5e20e4eef04e8bce30a8bd63108c6e0c98eca3bb4af72af8b9e2bd51c322588d9451cd6a3c1cb4a7cc4eef4518d623bb91c24688a8e25a8aba2cd4db70c989be3214ac302d83b654a4a0704f88c5107c41e1d0861d214cc3a3b291bd02dc3ca0ef80b64bb411b22b94ad02dc3be0f193da04680b65548c2a2f582fa0b48c425508c6e225950a3b2832611595362f3813a4038aba46f88ae35b94ad115cbb67c840b70f183be4f69542488921a04687c228c8c6e22b889652b950a265832602d9556554845654d87873d88ff1115cc2a2f583263b28c6e35d8a0646291aa46f91a24698ac2289862644488523f695fe3c1878502dcc42225950a3b288ae52b92224868f161c58d6e5548bd630a91be3df8aba46891b246e8a26348894a214885a294876611484562478db654d8bce04e967a2cd900e40b80b620f4db735b8a067b48abe7c28e9636d5ed330c9ed1462cc324625f5b0c6832650e5f5714e86097d4c0721055f4f55495362a495415b2c6f21c79359047c11e67b82ad41cc95e41c499f26796c97c1cd021064fb72578fb52f7ca922f7918f2e7918d046c11a0ef9541592cbaa39d563f30c8d6a2af8bd646f561f1cc896e725502335b8d6a5924d5f24d951d320c50a363411b5878d5e1cc83ca0ef83c628c896e54794fa4f692ee3a789223108c822f3813a71c811a3af8eca542833a40896332e89549357d61e58c8d5e0ef8c8354d94fa3a78c822818eca52b88a25424d5f35796330ef83c64f64d5f357961f0ef9551357cc460f283be4bb94fa2f3813a0468ebe3b28ec654295560ce88a2282902252b8f46378954a2e88d5d45dce9e5ce509b35a961d3b8cd6e35a963d2f7df062f747870af878537dca922f74dbb35b963136dcdb636e917637d4bdf30a8bdd2a0d09a2a04acf3b88acd7d2dcb6346cd1a2a95f472b28bc64035e831089e81470cc2a4705f4343496013d9cbb63d95f3f35b8be97cecfd62bc5f372659c557cccabe17a5f2f35a8ac57cacc3e2b28bc22cd437f2a2837d7c9d00e02a8b357c8cd6a57f8ffe4448bf64698839180c17e66643132f08aca30f83121805f1f14288c97c6cbf24204edf3b78f393bccb4a3bc5f1743280c20195f132e890f97c3cbc67525f0b35a8bb639d4ffb2e881ce0e78ffa2dc5f0725091217c0cbf243e5eff0ad8b820a85efb00884897bdcc1e7ad8ee6372cc9e3725b1332e8cce3b99b1135eccaa32e8d79796ccba2a28cc67965ef32ed8a9272d5eef07083797baccae32f8d7d45bcc2a45b5ee71718dd57b8c0ce086518702d918546acec63c289ba3e24ab72ad91a92c6cca22c65edf20880ae1115edb2ca8d8d7b5c1660865ed32ed8f6d2c8cec63f68d6e2c8564f35a964d7b3c47e12080ea0085ecb370870e05f993d7b1c3ee0fd8609593c6f6371561f35b964d443cd6e5874d832c4910d0b1c2c620087b5341cd063728d817b0cd1e111462b3428629372ccb23725ebf033814527ccf5e006c9f2006562f3b28ec658b5ebb1c09c19345cd167adcca63308dc97accde21b2454715189117abcd261114d173458ea5281cd762a48a057aac9e63d05ea726e911979bc9e63cf5d8f1369cf303581493aacd263aa5cab14788f5712c6f22618dee2948e7634890c16fbce9e3ae532335a8d6e4c84e7337b8b723e38e712dccdee2dc5bdf00b8032086460330f8bc218047071c587065804f6f3db8efd6eec7161c2960136ecdba36d9091671cc3a3bf57536b896966ec48e73b28ec65d448db5c78e9e5e948d767699b215e99c5234c8d26f59c4a2369c55234c8d66f288d26ee48d723988d670f5b132a28c1d67bc19a0678061))) (q (q (ReplayFast.packedGroup 6 0x7c691d17eed4127f19fba5a647ab02887aa0c05fc75a794c27f188fe5a996b65049fd63fc8bce31396ae1de9d822e88de65a3967238489c22989ca17f1d4c27f194112bdcaf603d8a717f9c3d65304f832f29a0d17ccc262a48b9e2af85f13cbc67a7cc45333b38f0a3e085323cb4ddf0c78ddd7f8c1667455f3b4428eea7ce5fdf21b9df97f6c0b22aa5fd70f393417f2ddf60ea5fc33b29d1d755c3ba4ef45fb7f094c23d29fd67f296025a396b217e8ff235b8eca74796864d088aa0f3941117edfd65a38eca5ac9fc25309fca75585fa22a9686747c2e674745fb5a79fca75596b253096025a9941204082de17e5fd73d6969a22794123d6969a1de9fb77ed957d14ac52a0d55fd37ed94111dfc9821df5fcf7ee94117f2c6667f05fc70ed957d7f0cf5a5a65fbf37c8fe17eec3d25305fb70ed94c17ecc64e0319d720748fca40a5713058865e2d9971214d5db71a29db57ebcc1e21e9ef97eac29a1d85fa70f9816202f880d079c08a07940d3034835e0515e2f0af9e2d7e8c5060d888c96abc09a6ab5f5f01a8b4e7d753a72d3825e4e95f9b3d680b53f8df9a2c04b5f07e8fe129ccabe2d28a722d74b7737c8b75283ca0e1045f9f0b78be16f8c9b66f85f9b4458e16463514301081a52ebcbae450556f0cc956d7e5cb823845f5f3399f5d7e4ca16244570334f8d9e19497017e3de267729d7232281917e2df8a6aa84aa6215f8b0ff84b66215f833d48ec63ca54bf2688df23d48ec652f5f7f08386a65165bbb038869e11f4c9b2ec8c99562d58a56b55b30fe83f6246558f1bd96d91c3dbba5a687021c3931d562ce9e57c4997265958e56c8986562558f260899256357f309082365fc5f530969859036c336036499726289957b0c58e6ae4dd33278dd1567d59e4ef58af33f9f51600d80209698ad7a8cb0a0525e9f06e8c5d6afdabe7a0dd2a7198e1e71a5abf71b9c7e3929c855a5dabe5f796966e95abf6b49afe15d9abd77ac1fe0d25de313d883572ac36272a5d3f01c846e3689d1972ac09614182867af400f7b388760034f1f2fd8f1d710c4de77a48f31da88f23e15be30dd893272a5b031bc967d6bac45242d8a262125ae77a08f85108c4223e15a4f7239b061609bd10ecc3b23d15a4b3ac90453dfc9b63df4cdf3378191689cf361af8e11687c69e35390652c4cb122a95a0f3108c75641cb0636358ef303887663058cb0ce8c462b358c3005848a03a8c1d589cb1e589535777884151f7c2562d993551f5c3ca4bb47d3010803205247cb1f287ce0e08386641849664b47cb1f298c20e29a111f2c7ca0e29a321259a251f2d8ca12598c51f1c7ca1f487d61f887c669347cf0e0838663b47cb1f387ca6c087da6b947cb1f287e66ba47cf6839a121f39a1d1f5c7d269287d669747d31fa87de1f49c416bbc04200c814560bc92a5a44d4774f9be216d858a639487321c8d46302851260b8512363582f2ca982e3298ee63cc8c7560bcd4635f58270da8b2e05342ef0af82ed5d0ccfe1fa8086105573701d9f82043572f05885ee5c4c1da3f290455c2ccea105570311a801214b56376bb9ad62cd56273438d8556ac9f660b49472518f25569c9c675e556f0a283a152ac2163f84c4f2f28c4d45ec33607c83a1403cba27a742eb0af82e906ac05600f81a9204c0327b0422b3fc822a25688b252a88aa6098746298813a2f382b6243819e204963508ac8b252a98261d19f7e067956e58d82d25898ff222c94aa22788aa29881ea45e8f4a04e8c467d18bce3d782b240381ba2ae822a5c151732e8917108ad70a08a95aa5c497425cd89ae0c6cba27a8422b30a971656b831a5d18c6e26b822945ecf4a04e8c4656997025cb8bce31b832645e562760988b252a9f7e58d82d21d1819e5898ff158dc13a311887e0db832e67b562722788b252a8a6207a8f4a04e8bce3d782b206e962657c978a0de9769589d7fa599556f311813a22a889e22c8bce31d82b24038f4a3d78a6206e8c0610482d2588956e7e2963555bd56e7e2837a5895f8b58b9665798de6244a42cb1eb81520b2836d7e1cd061875ec305b9ec155bd62e55b9666556582704e8c4632b8cbe00e805a22c9dbe22a98260c3836d609c13a35f98257e0de161015f7f04e87462f382b57dede221118d122cf5f77035848d3e9cfa62a6570b3b18eca5c25f731ba9b497dbc4526dd5f6b0269f6734484457ccc16e1545d6b02f806a08c810d3c8dd6a3c85eaf1e590a22445a172099ead63cc0c618e8469545d51668598c202298f1685c07a0209a1575adf3275a8592165995575adf3264f85aa75a5f3316b85b2166992d3c8cf227cc98ea16d9d697ccc5a27cc4f236b898fe1679afd280c9de28088bd317c3320e84c533b28db5313c1fe2e28c160e8431b0c6832650a889e5c1422b08a8f2247591de41f842a314839d08acc5e313822a0e74b7b3ca89462de5f630cc83ad1acc86e1ac5f5f2ba8a997a4c16214946b31ac84ca11f55ff0b9893e6334f03) (ReplayFast.packedGroup 5 0x4ae969245391d24208b4a4a556b723f96af3959235202c80a1de96ad48ecd6a35b92395acc4fe7b7528f4a38b324a091fa0f592254a6c3d64ef528f4a092a24a3929a48983d248048530c788514a6cf5a4a28d6a2ea803e0178056012922624a83be7129e964988a220f59f6207e91f94a3d2823d68cc632e8e0635e92a22a18f625ac928e35a929a73256b33d68de673f8d6a4a252070f492055abc3326c456ab07e8c5d5a9cf4e3e256a31ae8221351de66351569f6e79b862d999b95a4cf0a4ae568f3d592b9485c3d2485568b1409f695a1c96217e56832568dd54edc18205d93b559cc6864194ac304f8ac10e3dc6269d838e65c557f16e9aad55ec4fa685511b27b89f627f897e55e96fa5b48f4e44691d642a96f230a8fea2db96c622996113ddc34e3dd935955ec9e227d96d514acc2614a8b01429d0a64c454e361394c30939805504c1666199841439ca9253850a74fe83ce5264f7753983ce5084af73198b9e2af8bd62a48f7625a8c0242990e62508af51ecc7b211153470e283866355343716838a659533f47689424634c572af8baa3798c5675f533b0b696654cdc2e63b1966546fcb7e3844b772689b010d2d1be5a3933a55f85da5a4933650485fa14c94c20f483ce5a693420d288fe77a8b5e06e96b65ab96723c28abe26d8baa2dd533b4cd9fd146fd3365049fb64cd94120c78eca46f93420f394c146fc53230c85fa31396ae3198abe5ac8bd646f8d76580933a19996994cedfce4cdd3364d0933a7f996994cdd4c24cd969a4ced33a22a96854ced6a614c85fa6fb96b14cdc5fa0ef957e14c8c4e5a996ae4cd8f6a5ad53370ef957e31396ae5a9853217e8f8e59c92db28891df07e9f613e3cabe2e786f237b9f0a3e390f9438d0e20614c631a5875914cd69e7ee8532318969a7f98c625a685fa47783be02d92d9477cc6255f8cee1048c5e176897e06e91de17e933a4d193363b3900e4cf8bc23d89a0d477ccee1e14c6379d957e3ab93420ee94c114cd69e7ee982e5309fc67f58eae06b96920dd83ba17e957a14c96b65ab96b231a8f0a2d28bd62278c625a391de3e145335aa96a22278de65a289b214c88aa5a0557b2f09a0e7fa957a29884117fac17a2ee957e56a841259c8a661bd99357f5d3423abcbce3fc8a763ab5fc73d788fe3fc934253083ba55f582f5a79fba530982e5a683d64d0582f25c8bce3ab8ff217e80b65308f62375969a60b957e0cc83a62888f361d4850a6af5f1b)) (q (ReplayFast.packedGroup 3 0x48d886a48d8c2220c9281308d2366c48c3e308922a4a89e8e0e9897e31992024ab927249897fa4a292ba2f5831e37c8abe41f91d67e0522b48d8332202927a310922949ed23633b880b2029279442d10a4758c554a1ceca0c7896948ac5da6c44f2b37c89a23ca52074a1920648a582f2f69a995adc7fa25e56af5ab8795455d1565abcc1a21a528f05f9979473cd224734f7335c8f7141cc53a2848cce01790724a356932f69a554a3c7b6246514f3c2914d202d28e5a4880a4898f4e48096b64ae480b3d28c4220296ad5adc8fe78456934ab928e2f592a231992260dd96b6) (ReplayFast.packedGroup 2 0x128cba1238d7a2298ea648e920a484920e1149b953a9cd7a25588a648e9a820e19c7d333d22a41c968e28c92a22a1803e3318cce0178cba32a8ea63818f620c0920647f8de6485dd1260b9cd147fd21647f507328c92363088c1a3318cba2858f460ea8e0e41c86ae7ab96b62464c23))))) (q (ReplayFast.packedGroup 1 0x2f69a911e5ce560c0c80a48d85da48a830248091fa0f392250c0ccce4a8923648a8c223068b3240e9a861e592664a0903a00f805e0c08f02) (ReplayFast.packedGroup 0 0x80b7439cce)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,23124581002),(3,7613042715611303),(5,26757124263),(6,34426684087),(7,17486885510315),(8,31061003926),(9,151305),(10,7154040715702963204),(25,5316783586016496644),(45,25807880223),(50,16447085301389),(52,11565176787588),(54,16934022484615),(69,9293627408785417),(70,24333537308),(71,503830906493042278422355081),(73,3500503712831706249),(83,13766483845257),(84,12806297577109),(85,219929),(100,10492233063878159),(101,25809665553),(104,11839114382980),(106,26217619597),(107,45162637),(109,11842739051140),(111,63820456),(121,11407790176242197),(122,6838846670840452),(123,3500961728144154244),(128,8986336368877201),(131,3500961729889246852),(137,14179607584911),(138,13838564274833),(170,14311925762056),(176,750980142718555402892495906),(177,32528492181),(178,3897666902407590536),(179,25146241683),(186,4973807084423358980),(187,4974933056136686084),(192,54101534),(193,47263893),(194,24199113351),(196,31198387913),(198,4512337624333326),(207,41756302),(208,24609368211),(210,88108),(222,4061845011982),(223,7085755747341444),(227,2364720688393940404253),(231,10066995192540174),(236,17555460275854),(257,20075359784997),(258,10277415978813956),(259,10281059185872421),(260,49888921),(261,10280715587439108),(262,10280715588487684),(263,4258025171679781516),(264,22076165223991),(265,213789),(266,219935),(267,34426704615),(269,32944540840),(270,12392635386500),(271,15692245061797),(272,15691170269828),(273,15692244011652),(274,15692245060228),(277,4509658370052628),(280,10347922430381574),(281,10351222040580135),(282,10351220965264902),(283,10351222039006729),(284,10351222040579590),(285,16998722261159),(287,12530342776454),(288,15829952975015),(289,15828877659782),(290,15829951401606),(291,15829952974470),(326,31319215759),(329,10488934797694474),(330,1533938089839831048),(331,10492233332577802),(332,45125676),(333,10492234943714826),(335,5316502733550800912),(337,13081982622347),(339,31869461163),(340,12805221734026),(341,16448965138603),(342,16103756617354),(343,16105367230090),(344,16105367754378),(370,9058839049895598),(372,62215845),(373,49901215),(374,49114783),(375,31855302285),(376,32139233448),(378,510976398928874532277316),(379,20493313791503),(380,4088545417140809),(381,16104159270543),(382,45154860),(383,25817606169),(384,2365439574105761536529),(385,8527700028123295),(393,211839),(394,32944515240),(402,31332590247),(409,98985),(428,13147877744262),(449,11842315641361),(451,13217269096497),(460,125620),(467,13149222293648),(475,21380014731),(477,201485),(478,50687647),(479,1755833661215256374837),(480,27835842193),(481,34144092305),(482,12530075127439),(484,64343780),(485,54101697),(487,13149220708495),(488,25682597543),(489,13150431041165),(490,23125371533),(491,12806297577106),(492,3357094072058727044),(493,16654588274322),(494,16655125145234),(495,1921456566119264700936),(497,8597929985124405),(498,1737170328962028556829),(499,6625950746819093),(500,13766481745545),(501,19344408092),(503,1903154219121060895759),(508,5849088813597),(509,5849222498333),(513,32931145362),(514,2365587071671864449109),(515,7009925527627107332),(516,1737242739020947855499),(517,215863),(519,4512334934206998),(522,4620283948412502069),(523,17487424769198),(524,25953123990),(525,16035842445477),(526,50499480649),(530,21311373730854),(531,16447352950415),(532,2309508654565977625),(533,4510753848052761),(537,3500503437952750726),(538,34274623126),(540,33212956297),(543,27017947271),(544,16655796233879),(545,4258024819744875068),(546,4258729340545325116),(548,5660817893913029149),(550,25547325073),(564,4258096022131628091),(565,2180108500249846241806),(566,25817049664),(567,34129117712),(568,34426682527),(569,17480564665920),(570,11052161512006698),(571,2996110820129305),(572,605636477998175472085530),(573,6903811391202546714),(574,25682073767),(575,66945695),(576,4509448716184095),(577,13766481484425),(592,217935),(593,6039335844072684591),(594,222017),(595,8989020060222626),(602,7444104811786046486),(613,6556823548625471),(615,605636407068408176480790),(627,196473),(628,193335),(634,9020487394746543),(636,66945719),(640,13150566047384),(641,7085277396935305),(643,25144671897),(649,211767),(653,11839114384521),(661,3082500874229513490964),(668,809131899105241864015745604),(672,11160465826680326),(678,11406618723912196),(679,11406619797654020),(680,22280833894933),(681,59871429),(682,52529796),(683,30654171780),(684,25855734098485),(685,25550747299),(688,7332185273344654),(689,25855730413081),(691,15903242940054),(692,7083486392946823),(694,14867740567176),(700,1182720984974297959492),(701,832476018731502141739542),(702,3027142627265470812689),(704,23376050819604),(705,16936318898838),(708,31332606661),(710,61723304),(712,4512343398579241),(718,15970888681608),(721,8423450695245967),(727,24607800977),(730,11759150178276422),(731,25855726218793),(732,22962928639502),(733,8738130133551),(734,605636407630738981682190),(747,11757019067589134),(759,4088957734001225),(760,23376455567380),(761,8124489814548),(762,8810073975325),(767,7258857692533897),(768,7642263195390348310),(769,26749511816),(787,54345361),(788,21310432104991),(789,26295702167113),(791,41759374),(792,8422282870464655),(799,34426681015),(800,61182129),(801,5588619561847771670),(803,34556707007),(804,1755617070480610841105),(806,2310318583126450193),(823,1913118077396995599),(824,1755617073034107052073),(827,34274623129),(833,62247592),(837,125677),(838,62230725),(840,217969),(849,8316453934667821),(850,31333396630),(854,13833995626641),(855,12790562845749),(864,31327619716),(866,31870769320),(867,61182120),(869,45656336925),(870,21314999447078),(872,151333),(877,10915271640109599),(878,7049678816579642),(881,4475572834557481),(882,121575),(884,62246572),(885,121516),(887,10915890115400217),(893,23380213668425),(894,4602202692574348450),(895,11441799867419140),(900,34154060974),(901,211791),(906,4295601049061874729),(915,2092772301066232852),(924,1182539995945388498446),(927,1182576869236333109262),(930,27835850385),(932,34289608370),(934,26887639580),(936,2254040225876890908720),(938,32946874533),(939,13838564012689),(940,7298155903778819076),(942,8811684600393),(949,4829585862192536068),(951,34426707127),(952,13769709244992),(955,10351839844781577),(956,7516303142908893722),(957,3627662030991076500),(958,25854119817271),(960,47802520),(961,998000779158227292740),(966,6836922120737924),(967,13449243308645447),(968,8316454739974189),(969,6886012574018337839),(970,6886012573481468463),(971,12805624387215),(985,5912387944550011462),(986,8813159422537),(987,2310002200805417008),(988,5911824444034404872),(989,23391656985),(990,34426678943),(991,4512340982658607),(992,34414080657),(993,26268053304887),(994,4512343402786878),(995,4509038819967535),(996,221977),(999,203529),(1000,207625),(1001,9330740770671108),(1003,207685),(1005,6697905579187885),(1006,221981),(1007,199439),(1010,207631),(1012,203541),(1013,215881),(1014,26268053337150),(1015,11267803901884457),(1016,3876132708717076),(1017,13484419343480880),(1018,13238131831893557),(1019,174877),(1020,67211921),(1021,31333126341),(1022,1425850945823847446),(1023,1876493624525753364),(1025,201509),(1026,8671396215729289),(1027,2310319543990647822),(1029,15692245060237),(1030,7614145052051977),(1032,26887639628),(1033,10915272581729305),(1035,64344744),(1036,217897),(1037,66940575),(1038,25144671889),(1040,1792258112351080090756),(1042,23801450149),(1046,16654588274325),(1047,32132126375),(1048,1737350825481400819340),(1049,15828877659791),(1051,213813),(1053,25951824024),(1054,7732335187937758230),(1055,7588219999861902358),(1056,14680279575204890),(1059,211771),(1060,7083676930625537058),(1061,276136600307031751799606276),(1062,26887639636),(1063,199487),(1064,32123213455),(1065,6133646054415400),(1066,215929),(1067,217933),(1068,201541),(1073,7081983121665035268),(1074,20217631100425),(1076,8174891275718697),(1077,203589),(1078,6556823552086183),(1079,1985389256410172484),(1080,159786306414064146735172612),(1081,6127381959171100),(1082,19364385929),(1083,26268053302831),(1084,217929),(1086,11759150178277958),(1087,26488166565),(1088,4512334934207005),(1090,56404778569),(1091,13768098632244),(1092,213845),(1094,25954172462),(1095,23932512403),(1097,10281058111080964),(1099,3393298446534386316),(1100,25953123987),(1101,25953123982),(1102,26486053514),(1103,52529801),(1104,19364384388),(1105,1948656771949433412),(1106,11839786261130),(1107,26268053315131),(1108,26268053304879),(1109,34426680991),(1110,34288004767),(1111,11839114910340),(1112,605636479971939107771462),(1113,605636479688952568639001),(1114,30654171789),(1115,8811961166356),(1116,2310319543990651966),(1117,27696097870),(1118,21380801159),(1121,101029),(1122,25855722286633),(1123,22967089928777),(1124,4403832721833543812),(1125,52529805),(1126,33191962760),(1127,16454879106703),(1130,4512340982658591),(1131,31998451401),(1135,17486880018094),(1136,12392635386517),(1137,2364575164449191651869),(1138,960764735757185739293),(1139,14969386984579120),(1143,13080230441617),(1147,32000811215),(1157,2365587142040608627797),(1158,44191247433),(1160,25817075767),(1168,32928518309),(1169,34139074076),(1170,16103756617357),(1171,51206253),(1172,13449243307570735),(1185,7443259973730594329),(1187,2180467728832252893713),(1190,19349406237),(1196,17552509595289),(1206,17546996429457),(1224,13766481728016),(1228,3500820990655270020),(1229,8813160983069),(1230,4511719948040729),(1231,26334344288841),(1232,4618383987209960477),(1233,8172963624942109),(1237,1025597568283200200196),(1241,13449243307572271),(1252,12801165253133),(1254,2346092744527199895056),(1257,3607951827436575241),(1261,8946743038458381),(1283,4512340975054361),(1284,14179603914381),(1295,17479214624280),(1302,49888915),(1322,27831131807),(1325,20431792664),(1326,25953132205),(1327,4475573912764975),(1328,3391712454533980680),(1336,3392909145705292296),(1341,16103756617349),(1349,13491068016645),(1369,13766485398046),(1371,14383751438985),(1373,16654588274309),(1374,32926667396),(1375,15691842144905),(1376,10464695958040),(1378,24200669726),(1379,13217510220305),(1383,24196999696),(1385,2310316863661567519),(1386,27833753247),(1388,49903267),(1394,6556823548657215),(1406,19347291673),(1407,1736665005568474495500),(1409,8807515974164),(1411,2365369278208000687145),(1413,16455287541928),(1415,4618454223883921468),(1417,16042559885449),(1419,17479218818600),(1420,27670125084),(1421,3898442266670341773),(1423,2310001236180242966),(1426,6633809824238572080),(1427,4473922627591697),(1433,8811953023508),(1434,4620283118937499665),(1435,17479216179263),(1436,15829280312975),(1437,1191403255933920644116),(1438,15969948344968),(1439,4473922627592239),(1440,31860292283),(1441,13288273674796),(1442,31320001161),(1444,2180107722959275461180),(1445,4258024827678390317),(1447,2199421272595589275174),(1448,4312700719934018694),(1449,8743775416382),(1450,23529861777),(1451,34288006815),(1452,31332584085),(1458,23391666737),(1467,14179599441454),(1472,5378642594998538279),(1474,10281059184822788),(1475,6626779440683053),(1476,1025706676258529615366),(1483,1025201040685168336390),(1485,665327331016819347974),(1488,20081801185813),(1492,2180108711771348426797),(1523,8951010109742676),(1526,8949346196026908),(1527,8316453904472613),(1528,14179599441492),(1532,6202088480580111),(1534,66677879),(1536,3175539957498389006),(1538,150285),(1540,10316036593176070),(1541,12388846811673),(1542,6203878968185385),(1543,2142998694447963725353),(1545,16040807440521),(1546,19349387801),(1549,16447756654218),(1550,9020487395795103),(1551,2254254776045591608849),(1552,7259957204163206),(1553,6038981728046451734),(1556,31602362568),(1557,15969948357265),(1560,7612354713693318),(1566,4512343405943896),(1567,2253678528049456635916),(1568,56539278409),(1569,2143575159334322085929),(1571,17626465926319),(1572,11759150581194310),(1573,24204335668),(1579,10281883818543625),(1584,8671190052327591),(1586,31057079961),(1588,4258096021049998381),(1595,16935905480343),(1596,10351221367918095),(1601,16936318881942),(1606,3392910653373043239),(1614,4185967232828887085),(1616,2254762349932603035693),(1617,2365368574519478876717),(1649,25855734108185),(1659,3500891359399975558),(1667,67215513),(1669,32927468164),(1670,4185966406041653301),(1671,16034633436815),(1673,17693037657743),(1675,16454885153966),(1682,5388629661773728772),(1683,2365441265849369393197),(1689,16455281774766),(1701,22989052548),(1704,61180553),(1708,66684561),(1711,8390129546786876),(1717,37558921),(1721,2310315899571957293),(1722,11298451443179049),(1723,11565311006345),(1774,12529940123279),(1783,11978433175173),(1784,5660997938939976221),(1787,8807521751605),(1804,12527379213848),(1808,16035440316038),(1810,1182467938349743109679),(1811,5118802502559740948),(1834,23795670665),(1841,51195935),(1852,7048441742037636),(1854,9023998812868724),(1857,16310720352421),(1861,20036262538),(1862,10280714513697284),(1863,8122879207965),(1864,24198321796),(1865,12393307523721),(1866,8319479993639484),(1867,16448965925035),(1868,5552520602782034452),(1869,12392635386509),(1870,5588619768545176086),(1871,942587290595264055817),(1872,7048440523816463),(1873,54366862),(1874,16383207117454),(1875,31998186126),(1876,16454879108267),(1877,19349388829),(1878,16447354001037),(1879,193353),(1880,193345),(1881,4185967233640484909),(1882,9293627406424585),(1883,8319482677205577),(1884,10351220562611727),(1885,16934026161287),(1886,2310316863661571127),(1888,25949978257),(1889,203559),(1890,28103232137),(1891,7049060217328260),(1892,10280714513697293),(1893,923708835992394799626),(1894,16103487917711),(1895,6766277557256208),(1896,203557),(1897,10351839440555526),(1898,11841933744778),(1899,26486067365),(1900,20218434833935),(1901,16447755603590),(1902,10351839440555529),(1903,59869828),(1904,207629),(1905,4866107376249082886),(1906,199467),(1907,52529829),(1908,4829408358172988420),(1909,5279768801946375172),(1910,201515),(1911,153383),(1912,16035843758245),(1913,4757210232670917124),(1914,14250883759761),(1915,12530342776457),(1916,15828877659785),(1917,12530342776463),(1918,16448428265639),(1919,31320526473),(1920,4582422533382356509),(1921,8385998717784711),(1922,16036109831814),(1923,4204719950711295108),(1925,150281),(1926,31332585639),(1927,5280754788997532676),(1928,26488164517),(1929,199463),(1930,31317904009),(1931,10774465836246549),(1932,16036111405223),(1933,16037319364775),(1934,15691170269837),(1935,16034767653517),(1936,12805221734029),(1937,23128251018),(1938,5922471102452356),(1939,49378979),(1940,62229133),(1941,16035439790733),(1942,17482581367950),(1943,1736953235395809921053),(1944,12001997950035980),(1946,8176613566001800),(1947,17626476151483),(1948,51304497723),(1949,25953123993),(1950,8811953023513),(1951,17556665624210),(1952,8319482698194492),(1953,4511719954354713),(1954,2310316932649749563),(1956,10488934797694479),(1957,5569182390880286),(1958,605636407630808374082574),(1959,41759247),(1960,3772022542762839172),(1961,26268053304863),(1962,17626474054331),(1964,6697148856474735),(1965,124653),(1966,4259572931713063465),(1967,5921439236297348),(1968,1626381703966952278029),(1969,12942929381004),(1970,8315625251559953),(1971,14867880300711),(1972,5118802021523403796),(1973,6132957785692806),(1974,31327604873),(1975,30645766805),(1976,6132957785691273),(1977,62218923),(1978,61165731),(1979,2079664650337809),(1980,4186672286592703049),(1981,8953146069576854),(1982,7612353908386950),(1983,8423313521318024),(1984,11759150581194317),(1985,10278585284708868),(1987,16383071298190),(1988,22967089928774),(1989,969752721797568008708),(1990,13484010922085914),(1991,16037455159960),(1992,24474872374),(1993,7614145052088968),(1994,27835861128),(1995,25855722286617),(1996,12805221734031),(1997,2180145158506924764703),(1998,3092157612383678008388),(1999,50499479593),(2000,2142998909967171391532),(2001,7614076318716036),(2002,4277589541593849924),(2003,52464156),(2004,4185542263507526157),(2005,8211176638467728),(2006,24467488279),(2007,11406962991569417),(2009,16035841395332),(2011,2364611826561819893289),(2012,3428939582056190502),(2013,15829952974473),(2014,1995876232958808756356),(2015,3500962348770598532),(2017,4203981632553699468),(2018,2143575159334315774473),(2019,13689750181400079),(2020,17548748608671),(2021,17486880005263),(2022,25807847967),(2023,11968745250503193),(2024,13218345200265),(2025,7009926146103710212),(2026,7366751707811981),(2027,7613453420014726),(2028,941559976954068737546),(2031,2290824721524350484),(2032,7158248532509),(2034,6697561039654559),(2038,52529813),(2039,16449636225191),(2040,20036263565)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30955,get4 s30955 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30955 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30397c231c95b207a97d6267812e2cd80aa620499f5f297b630d899d5f8dd8223f8c4e38497ce27883a630391365f08c760a3828260e895a5a0834a0608dc266457cf5f897cd6b2cbc231d499f3b1899d6aed1d247690822509f01649d70e649946a5c388fe6ae978a5da97d65038d6e199965d6aec77a5c355c30dc83765705a6f2708319649c8fe645cf4e5f5570f57c83b651a564f2ef964d154de56154970d0ebd45a08383ad27dc9f629e56cf26689a25b359132e5830163ed76a26f96f163ac1fa0e8521b2ea921a63a51673709655458d1624599afa16d98f9459c5ae16c9951458d9866ca85aa71e4c4b4588c4a45958eb30d81023dc58e75bb97d237b96f95bbcdea5bb520f3709eb9453d14e2d29f1a483588329d82b55facc4262057df49d921e24a927d5d4d6be5c757131ed87c55bfc0a67d956bf53e892a5c556bb61d9b0612d9c81163d95e723858e6f4569770b9b4212b98a5122c48a00b804206c56035a596025ae856e1689ac95aedae21629ab9580d6965f785ae5d4555b13f9e3d53fc79a24354a305a855d3bccd9e5c440530149e45165cc663bc457316594a253f857263954ff5289bca1679925528c5a2169857664553e301393e1527c19e0a8540b0b98d963fb9ed1500c04600b830d4ffc2e67988d9523dc20e0ea456b15a93fd147c3763c2851e26d88f649453ff6ec93fe16c9ec14ffd8ea16099114fed3fa5af89b25ae53fb26d89c25bf53e300d81b1361cd4a36153cb00c9d214d0cd2640552f702684394b1cf4e53f4793327879147ac20a58051e73448d7d429c3b655c507f508959a0ed94e5088c0ce08982221049aed3a1ce863d140230089df1416ce0a17883133848e0a0c44ffb0728b71395cd6a5944a830c98ff920bccb620b49533959329219d31652783ba556473f244890e75487b64168bc201180360529199082c73e1d18a5e082889e1758211082c20a297873e21984122304867219873e55c48671d1873e4ca83ba52b420b1d1873e22a820a084c2124bd93e1084c2124bd92c5084c3c27a3420b7ab873e1d1872a29d8a5e22a888e7a28a6a58b820a4fe93fe5028dea27090ee72b91d638490aa20e94022b293ca0ea8c3e2f096364d0420b223873e7ab962e1d1872a29d8a5e22a9e8a1f08a6a1598a3230e90a608283ce52894b20c78c6a37a89c243b9fca72b97ea7169b764758e12116845e42a907e2548b6220e8a81082d45a47991ea4cb92d64c68dea270934272b9c5a38483860ea820a084886669b5eaf23f873e1d188aa7ab92f74bd83c20ed92d54bdd2f60f394757abd2c623f93e27a3c3ba4f25e8b1cf874622a8f4e7a2940a4cb83ce52c5e8b501932a0f088fe55c5e6722a86660535a7b65d838269e5e5b22888ae5b596c65b494e61fc96f1620c3320db510b3b198824425bb315a9ae26ec857e64f5e577b39f411b8c6e22944cf31ab80ce2e0828a78d4a9b33c80822a65e3705b8221009c1060099db978bccea12d9d19784cd9e194852d779c06a7c55ddf0ed94c576dcd1213d8d7d766c73a0ad5d7f457802e6105d770ee93ed410c33245e9041744c34e3c05d0f0ee939d734c3b65775ccf0ed95c5732c3ce71fc3b64c25c632369a5d704c03605240eb00880e96e9c3d24fd4d5f2488d5d471c3064715b131439ed932ec07a0e6838232e446718f84652c4cd0e2c45b032c5913d6b6c8422315aaf2b58d8d6a0c4a66a05a9b1339df1119cd3e1195a933bb863e128853d6a1c4fe7d95a8334e98f13bbc63e3bb5a7712693551f6c8ce1f659bb02f82460434ccf18e8ccd64ccb6663fddb263bd02a3f281d9639c56e655459716598e6644858a64b58e716d858e6e9459764f9bb21619bf915ac56a16585a615c9ac915ad8e663f856a64958e715d859a639567f2ed967d635c3ba57c4e0b3278ca2382587f6e89d0212a98a54e9cae64e958675e58a925e9582f3d6971d609d73e2a497255cbcd9e1949dba777852d481c4da48156b761f99315a8d11a104568f2ba8a9d59dc1660a08b8203896a155ecc1a63b52bb197972d1f7c6461f7481305988113facabe3fa520301a9de51afc6be480514f3d3914d4a8ca327e6527b30b9f9d49cc6b67f747db1f69e2d499c51260941e733e81e5498c4e678d523b796830148ac09a55e52131799e551b6c6ee1b69699419c69e4198cb2766499f31a899d3dacf4e3da445730a845539ccba239c520f3d39e8939fcba239f4feb30996750c6cf4e0c6448f30a8fe903ac48e03a9d75482c09245752070359db528bc0ae2088439213ca2a4468a2d1aec6ba2134b5301f8b5208f818d480cf367e551ff270900d41cd07247f9ada1299b1947fc49e1259c1141cdb826d384b26aa4ea710f843a32880321574e5750183ce52b4d7b31181320db4ccf125824e1c890567689d867468c7a63c4cbb08d815a03181860748fbe3ea4c2302b945a10482fd0ecca2238082160ec479704b81e90c0c30248987960ef92812ccc9de1ce8a79) (ReplayFast.packedGroup 6 0x371946e2268f5a51b82c20f490364fd42c337182020c68c2a6e98c4e0f49446212942250e94662608eca1bc8dee29490b642f8a2638590aa1178efe20e9406358945630f8bce04f8b423c4945d080c3be20a83d60c68c2a1e18a960b08a0e4c295f656b923248d95ba284820257a95ee2e8886a3b28f5a2db8d6e1c591b23db8d223708e760d28de21cb87990b0c78620a8a963d682c12a5c5da1fdc89656b42c320a834e23383d60c68c2a1e187f633b922e56b959a56e89923b295ea1bc8936294838645b845622b8e9655c8b6e1148d6e46891a646c8a26444903221682c22f884be0ca906a2a58fa2042493742d90be28990aa117886b22b95711fdd3c257d92b61fd974520ac3be0f58a320f494724b393f65ab886a40e85da3138a163d68de2305942251983aa51786f206e8f8e39f94565b388c51fdcc5e0b395951e1c3be5f2831a3d696663b28bea35b8d6a3598c2a0b98e9e24d8e4e1d987f60f58cc21e195ba22895711e1c34e1f087320ff8e9e3d68a325f396aa1e1896e20a9a5e0d88f6261c903604588ba3e59e5a78986f211b9bfe1359b651e1c5da33b87865d657cf4ca88a24e14cc31f087320c68f5a3a782e624d8a320c19a5e6a788ca22f896e25e8f622829a6a5f38cc21d08a4269157cf28c8f5a1f087320c68e9e0b983066a78f6240d88bd5f2cf523b197b70c696670b9966545fcd6e7124c573798e7645f8e161898c555e2c94243e576b02a81a55afc49a74f48f33c288f1357cd5e5af568f339968d2d4c5b22d44b5701c9e2d2a6cb562a6520b09e92091acc0e21ac4d8302a8d812d1c6960a38b4529ccb9e29c4c232088c21326cf4e32648f326c88f1295cc26295528730e92852d4c15a2d4570f0589fb13e3cf5a3e356f703d9f895bcc3f67df56eb5cc97263e3973951ad7865df8f8e5de4fb769483826544e5735b8e551e6cfb6257853a1e681ee1b1533f51a96fa261978d3cacdf24cf8f295b3cd626154a8b2a29911592cdee592566f519945e515899a75e546b2689469330c3d23304adb0dd8f0a2b6565f22588ae28a8c5e51681f20a2828e77d912e0fb8ce1386ce1a114818237c990d3f8cde63f855c30b38c5e07c9e4e44b559707c912f0cc876e313830244b558320697e944bc12601882fa5fa41f70f5930907bc1f607b99ee10c912d4dfc99a263937d51bc3d251c546b26396d5108c4223f74f273c283763e19102474973216597392b6cf2616591d1286ca1a175455331083324b6917a0e8876e0a0828e0a297ea2b682fa206882222b80623639ec6154493b24e83493ffcabe2e78ffd518c55a00c84414b0ca220ec945a0c088f5246ca1624652ab02487d206952a718396fe185489332d8891454c4526d6509b24a95c50ebca220eb4f132ae9f113c3d5824fd4cc30f58cc1371c3d20f592cd366c92a4e54cc30ef92c123ad7865de8fe25df48933308e0d212c92a51145233b3900d0c8cb4a2e88dea31a83764548f0a6ae431b37183163b48522224929a0ef884a0ef83225f08f5a38497ce0c686f257c8c5e3d89a0e0a39c290c6d6f65ba95965b39e9e0c6484b31395f10c8d6f257c8cee21283225e286f23d6898629490b642f8a2642a88e90c8c84a04d97ea22b82d25e286f23d6898629490b642e8a26423842641b976a4a992aa5cf8eca0c848eb3d689865da845e59748931488dc63b483164a683be22888923d68f6257c8ff2313909a3638e125f39cfd224d03657c484b24a9789148ced2371929a0ef96aa57c445f1148d9a2db432324a8376264876a74e88921fb9d3221288ea0c8832a3c38f1233f845e148839201f909503cc1f203c54372888411507de26432514f3c28c6a45342032848bca38082023048f453b4c3165e94ebf3198eca35a8baa20e8abe46888523859891226ca222264dc70c597a60f494690c5c3165544b3335b8dc514cc4526dc43170c58ebe79d943614c866650799160c58ebe79d97c23ab8d8e57c97d659b976a59797b64268bb65698dc65f296f22f289de726473f6a5860d14cd4360c588aa3d78ebe19989e60c58f3e7aa8ed23b69a0e2cc85321cf8a7a19f891114cd7c24ef817a1cc83163af9e76256968251881ae14c4b330c59a0e3af8eae2f294622cc9d5224454631998ebe5f0895a5a08a6a363834a597909a48345332b5853237083ba562999550dc89e0c54ebf5e28ebe5188f1664583162279435518c8fe5f554375da910222a973d3afd5f2755978a3af95f20c58eae26e8f0a3c599165ed8d6a30c8f893afcebe507d8d64ef4ebf3af97d60c595c25f08f5e683889e2f295f25bc98fa5da8a825f24ebf0c597c257c97d65e28c6e3d789fa27c8f423cf91425da8de23af97ca0c989ae0ee93be3ab88b25ed8d8e426918e30c8abe5f99845450c9fa6234eaf08a8ead0c5c316554499f00b91410c5d46a60a99265c3913606e85da23f97c23139d820c5946e50d946269b941d0c5d9265c397e23d288fe3139ab227883a63058316)) (q (ReplayFast.packedGroup 6 0x17fce126399a590b6d8160d382da0c185fe0c587321fdce9e69745ff0d383060b680521cc9c610efc7860ef85fe159897a25d83b60f393761fd85da56b47f75d195ae44d8c4e40e81ba5c196c65cc9a6e5ce45ff1fd85fe1e182da0d383be159897629b85da0c187326a7885b0ed95891fddd121e145ff1e183be17f885a1fd8319216c566259805217683b657845ff17f87871e183be1e689a2265856621689ce3ab8dd662597325c981826098bb63da973a2f2997a4659cb9273c5666258dd60ee856606b87324db959e0609995268c99621695ae1598dd66259e7625d889e5c18ece5c589b2147911a71549970c583061cc942a1598dd60b994b66a38947370945d24ecdc25e6479b1e683bd239c3760f5479b159805225e88da1cc8f6272547870ef878623997460c5837250297c51e1d7461e1879a0c594725e3889e1fc976d1e1c79a57d9e7651c43bf0ef83b60ef893a1e189460ef834a22783160ee899625693364dd97065c58f2629b8f81265c31621693765c18eae27197325c995a62ed8eba45d8f822f28a62714494750a893a0d283161cc83060b994b63659a5e445895a1899ea651147875d183be24e9472227878524ec05202d9d0d24dc3ba4e0492b0149d0d239c05202d9e01212cc3a35b8f7d1dec34e21243d72e8914d0efc3be1de83d5212c3160c182de698477b1de95ae1de884a57d486b14e9e35212c3161fdcec64ce47875fe87f51dec77a74447172ea8c363b38de62af8c490f5c3be0f580520d385fe0c6830623687320b79a5e176896d072cdf22e981ca7a6445f17688bd0efc34a0ef845e1e18a1a1c547870148a1a577471722793f5117c45e1c5878621a884a56b95ba3b387f521ad5f6212c6225a847871e1942e50f87f51c5c45e01488da3d8961d117c53a1178716283805256895b60148a0e5788ece59995d9117c53a1178717277895a244445f014945250c8ece509966651243bf11787160ef884a22780525c7484b22780521e697765b68f0a26d8fda474911236597a51e6c0525ea43bf0ef877a4fd47171c5889e01485da577471717693f5117c45e1c5879a212886a5c18ec65d296d249491d24448d960c5486b21693fa5b1831630a832a22c9621216cec61fd484b5db974620aceca1fdd6660c5479b11794721e1d43a50a9102511471701487161e195b656f95e244095a11e1ca2a1044717014944250994324409451117c45e3c09e760c595f63b1966656b45534718315117c05223997a6599971d116c9462dc43d701495dd0f4c17a59043bf014944d0e4cd62671432b3b193662738b6d0c8c0720449e162d542cf0be8d790b0c30207f9239080cbde7ce918d07dc45a0ca885907bcb7e4ac41732ea8d6a315411f44f9fda5fa40530ef878608082c256b87161e182c256b95f20808052571909a154405308081f60b0923648c878656b95f201481723d48f1628c82ce0c8891e24e8a4622b81ee1cb811e2f38f623639566708432356b899a30a845d047c11e0ac41f707d82c308080521e196aa0e483d605c80520808a0e5aa929a30a8f524df93964ec83763c29e723e291d216593ba0859d4635a93a9080dba60148dc640e83d2313831a05c946651183763c29e724748596517405305c8f161e18a320b08202014959a49796c62258c5e07c912e0c89459014c2c208081723c58a323d89a0e3fc80522e68b76579405305c89a23d487860cc8c4e104917a0e8805217688965cf97165ce8ada5cc405306e8c4e05c8f161e18a3228a879a22b95c20b39df6257912e0d28cbe33292924a7926e48f8052386479b2688ec63d4973e5ce973230a8df252f8b4a3ca8d622de97262ae813a59e420308082c205c89a23c58a323d887866838b9a0f5937622b8b324ca43930f588964dd43230b38a290b0cdc60b081723d483920f493f631385da51994460c8945d0e4c1723c58a323d88f520f493f650e8c4e3fc966d0b0c3d250842030f5935905cc3be0b082020c6878605c83925aa95ae571909a154871722595b9154cc2a260845f21a84273d68a110e4c31a30a83d60b0817208087864dd93c247e91f24e5930a36683322258f5a0eb93860be88ae35e8eca260932a4c8884a3bf41730b082021e1845e1c5817240d87f505cc78608082c2117871605c95ae426959a26595ba1bc8f5a24d8a5105cc2c2080831a30a878628c85521e68d5a2f3813a0b4841245e897e330892a0dd8a961bc8a5242e842644483922f881722a382b62ce850a22e9eea20a4cc349d971620ac2f644b479b31382c2080831a30a87861e6892a2a596ea20a88ae5eb97b25948ba245f4a9779696d25848982284cb6e212dd623f7482b35a86f22618a5242f90c242a8d2220e964a3b29765154cc4e0c08f4a60b9a0e3fc85511e6d46a5b5471728c95f65d196fa4cf8f6222b86f2683965e598445f1e183d608082c24dd93c24e5930a4d68d9a5b2898640d8f5a4e18a5242d90be28990aa11788ae4ca42c30ef9ba6) (ReplayFast.packedGroup 6 0x5738052521543f0ed95e550cc3ce51c54274bc83c252553ef7328e714e8c83a54d510b555953644295493f8d7aa5e997965e88fe25e64f0f0ed95f53afd45e5119472239946539ccf0e4f64beb37b8ebd2b0cac25fc98012b0c26e09382625fb49bb328985114ac10214a479b4e8870726e9301117ca6e3d841f307c870629b952907cca6e07c87063d2896e1e68ac211782b52b0c96e24783be2a5ccee24d479b07c8a6e25b87061e688be2a585da7674a973d28a951e6c1f229b891e3d283be25b87062b0936a33b831a2fa966635b8eca1e6931d2b0c91e1c181f229b8f4a0ef896e33b83ba568831a2fa966635b8eca558879b22887992a5c3ba0f393ee50985da50c8eca5ed47fb4cf939d07cc70629b952a29b8e7207c8a950addcd251341f32338e7229b943e39c881a0c687fa29b87063d2928249f8f6225c944e0ed95de313903644797a25d388c63b2831e1d093aa5e58bce2b082b607c99ed50fc7063d2958224d542f3c289b22c8540b42883a92a5c7063d28f6224d9776313903a285895e5e8979a5b683aa5a68dc22a553ab319963d4e0c3ce5134e7329b87064e78e724db502702d948123dd45a23d4e73560933d2a5c1ba1b78e7128cc1822e89ce20a69991269ceca409491b2698a951c1c0521c18a323d28f62246928733b9381246c05228c896e56093811c1c7064fe805228c8f4a3d895424a18a1617696ae0ea950a3b2955279e94fa25790a21fe89194a1c0524878a323d88f4a247897254783da4bb8c4e552928650295354a1c052313954a3198c3a30f8bce40d95525428bd626092861098a5252b86f24ea8ac1502cf8e53992c21cb81fa52753fb01493d9065c05228c80b6065528742f90aa42d80524a19f2e0e495354a3cbba370928d4f5d4d605c94dd4eac1fa5394bf74df93d91c1c0521c193d90e4caba2fd83922d0477b0ed80b61de49bb26e938d4e0d49202d8b314dfc3da4bb536f4ce939d4d9dcd254a535354a933f0ee95dd4ced44e0f395294cdc05254d517f02f8ef1171caee7878b55153c5c619c917e153453f14f846939dc036028971121dc87639d530701d968d4bac0524c7426b6f09a2a2f69bcd095c25609a92e94bfc09a111425709598b14bad9ca08f9bf1095d92e095994d1ebc0361eb426b09a823a6754a3705a8a354b4d8ce6528bda65645b316c995d4b2c0d60d7889e0da9ef94adcd561a8801d12cc4b26b4984e12d9bf5134c4d22ca809a73c517f3278ca245f84854a7c09a03591066328149068c02e068529b05a85ce76a5077538907609099c94a4c24a498527709c9c6949bcd422e09d51498d35201492dd497c29a1a58b8275f4d4b49980d235251030309101494c8227e8522f48b98b209097f5492c8aa7784d53384801e4288d5148fc43e10e8ca253d47cf1f39a1148ecd1258547a73c99eaa1e98f4148dce2e3919c85354cd522e24aab1939bc90c2cc9e0c24aa72aa8aa600b8c9e1214b872e19c79160dbbe6bc8582715522f08d825a6014f2f67698b216c99a92e1dafa1609bc5039d9aa16099c1037cf2e05b922e03780e62e18832089523371a9af616c994d48bde360868b86305883147cd4ae539845254251eb0af80291c1c3c652446ff34485e11b6c7061b686fe58251c71739d590c2c30a121517f010855945ed0d6079514f7de8c46230512f2ba99b9441c09a792510301a810d430c4fe426cd127865083772970141dc26e530459b1669c792c9c0d602482962c944b312c982212e9af912cc4b212b986909dc27671a4fdf18f9da53f6c69a4984f6f024829203449ff16e867e1d542230a786962e08b467e5875e27f82213dac5ba19f8dae5184f2b14291ea1d74f2719f8dae3c44f1f02f824a0764f131709249359c0ce35944eb03584ea3934ebb01c9dd62d54e971598e7f13b844139dc87a3074b27034814a2c28b267eb4e4f02482967834df70568df5386c5ba4284df708f8cc937cc49e371df8e4008405366c15a6a080c663b4d670a28149332cae22d38ce67654cc3536953e073948932fc15a08c818531acbda6984af73098af5315c4aa7204c4b4448df530dcb82467499b30d97da548899a5404763159876130dd51254b89b254148e328888e12fbcc362fb94ce26094c930dd51253489aa5414bef26189925404be330f9ac92dfcb7e4f54bdf07081c65374ba727e8a792dfc3c202d92e92decd6a4c14b7753a8dee5534b735518a9254e457f15f995d2dacbee3e24b334bb83ca54a4adb5798a9257c4a9726392fd262ca965e7898a5e0419706594824b483da4f1419706592ea0f192bd2a5c9a626e9771291d2f237a92dd284c34a27bcdc255049cf4bb94920f093d9268d45e0ed95e9265c17606093b1259c3ba4fd493702d95dd1e1cb4a3798ba21e1479b014893656d478731a908244191d23c78b691dec05275d92c90b6c79a1e182da0ef877917fc9ee29e42db1e183be0d38f620b683060c587320b79a5e0ed958a31385fe2d79075))) (q (q (ReplayFast.packedGroup 6 0x68388be0eb817a4e743af01483ad22fc0525e647d707080524db479774493f117cc5be33b944d0ded7265ce8d6a17c41c3070837a1e5811a03a83163fc81f23e094fa55095363a78d6a17c95490dec8e207041c731f88bd070d2ee04687d627c88fe03a897a5428a7254794920de81c207194e6450954929cc79653e497b1f5897a256834925ec5661e5897625e954215981ae4bb968229a9ec925ec5661e58979296d8665e591465e842032a48c262af8201239d2a2549479755080ea29683162588a1237587963fc811a54d9f4e30a8bb635a842e3c1954910bcbb62f288e672e842e3fd4a5b1e588e323892a254a47971f5896229c88e25508a96227834a2848dd606b951e4bb8796542817e29689ae6584a970e589cd29cc9561f5d52a1f588e1239cd6a2ed9f4a75b47971e592ed238c0ea550811a23994923fc88fe238952a31394e654d8f8e55248e7524811a23f952a03a811a24795423de91564bb951e5428f5a2608eca1c78a5242d90be38590aa20e95362f8954a2388ffa539479706b8dd67b283491decbce683460324a85bd17ec3b616f45eb2d28abe2e7896a43d8b59147cf0a54741970dd8601046c51e1e580ea1de811a3fc831623985fa6838f822e6819630a97c65ee8b4a2a48abe35a91ca17a9746370968517ec8e61e5877a046831603a8ff214797c65ee94722a482de49e91164488e1642b85fa1cc97460c18e9e0ed9a7257d8a6a44f8c4e29c97d117ec91e25589625e385fa0dd8819239cf4e147411b04688de147477b14787960148779206ca92180451f24787960b680ea206851e2a5895625883163fc82da0d297ba5f1978e2a4837618088aa51c46030b7927a3fb9c4d147c7962068a9603a891e0b6896225588aa0d283163fc8dd614786023138bca2cc94562518bb6739460323986023af48e75de88e65ec451f3b1945e5eb89a25df8d6a147940e5b88b5e5d74b330b7943e2c083b644a95c63ee83767134a971e580525e98796014881a24782da03a8a96683893655b95812a5c05251382de4d98c4e3fc8fe1206c11a4ef879624782da2a588aa046879624782da2a589620d2899606b80ea4b382de20698e12a5c7960468973014939d1e5c11a03a92ee55595423fc87964f68f823d391091e5d5523fc95363d386033b19e85117cf5a1de43bf0f38425046c11a18083162478796117817a25c83be3d397464ff83720dd95f679d978d29bc3764ff497304688aa180445f24797c61178ec62478956258977e0d28f4e14796a2257c3ba57a479704686020c5955622a873253e8e9e3d380ea29a9c2e59a826e09898a66b5999d180c79610983ce18047971809432180879605e8ec608b811a24782da25881ae25580ea0d283ce511851e0ee93f6446996626c888e50e46035558f4e04683161e58ec6046860253e9e7a4f6460303a8962180479755083ce517411b04697aa3d3891e1e5811a257897254a979a05e98664cf80ea317811e5609ad665c49733d382da54a495f3d3879603a811a54a979a0ee8be25778ec61048c5e25f81ba40397a1046c11a1fec052555411b1e587fa25b891e3d4805208b811a54747fb03a87fa3d48a6e0148a9625c895e54d9bee53e4a97014955129bc05255587fa3b18f5201480ea1e5822e2f88a221048c5e25f81ba4039549288c0521f585bd25ccf52014860308b81ae0d28a1218047fb01495411e5d33a0f693f9180cdd6180477b3d397a91bdd54a01497a116fd5de0149491117cf4e0ef44273d3947107cc9f23c041973d397d104dc07e4d5412b3b19e79046c0525559e72478894a26380524bb811a1c48a5103ac1f23d2891e04d8196014845e16f80ea5248c4e552812a04fd036542412b01492264878c3a3b2812a52b8426486897e1e5953504ad21e04a813e4b095362fa94e516fc0ea06580524df40eb06580ea4fe419729b952a03a813616f819629b81f23d295de3d89036313974e5e8831a3b2831e30e80f60b793aa0d597963e4813e46e8b6d16fc0ea29b936d065ca6e513413704d839603a8f4a065413703a8a6e04d8f4a2df41370e580ea29b8f4a1de40eb04d805203a8a6e3d2896e4a18f6104dc13603a8a6e247896e54a8f4a2a582d904dc0ea29b896e3d88cee51240eb29b81f23d280ea01485be04d813a02d8d8e3a6813a44f95367d395425248bb655b9cb516fc0ea0148a6e07c8f4a2478f624bb871e16f94925548c2a40d8412542897e3b2842629494ae42f814242a93a116fc0ea0148a6e2cc40eb29b81f203a813604e8ee254a81f204e913e29b8f4a0c6813a04d8d8e24d97965e6956e7bc40eb29b952a29b845e4e780ea33b933d03aca6e117939e31081f225c87fa0cc831a5e6817a2ee83ae0e89ad640d84123cc8f3628880ea65f96da64286f6194993616f991d0ebc3324e7927e4a09b0222b9eda5918d6e1c6945204c90360eb974e5b6875e77b981d514d79a5e592aa2a499692dbcb6e59147fb29b87f9512d3524e75443) (ReplayFast.packedGroup 6 0x86895a29e8f4a01188aa199825677d82c61ff890a1738ac24b39c7e4bb42c7120847e1e49df620f87660b185320c442c777d847e11382c614cc99e2b042c74af8cba4b8425725686660118a7a0868f5e3d288aa0c582c620987fe461890a17382560c48ac20899f2a0ee95f65598531095cf5e22a82562b0871a35b82265ad9f2a3639f510b1d81a4348d06363837e18780aa7ca82c60c483ba57d85333b18c2a3bf91a218983ce2db431371f92cd0b1d81a309825630a871a3268ce253789ca523421b256866601188aa29e8f5e084821a1ff890d095ca56309421b6bb90ea77b861e1f28d063098a5631c90722ee9541011c66625685662308c4201185460958a760829a0e0c5873224389127b385c27b985ba0c4835a0d894020b18cbe641821a20b8e2a14c8c22237922e0ee92c673e8e2238b87e26ca45331cc8b32583987e56283ba0e691f266f43136838c420c48c060db83360cb821a1ed81be20b8e2a2e598e50c4c7327b89eda6c0853230888de0c48b9e1ed882e1f583ba53e47d70ee87d673e431330887320c48bde0ee92c52f7ce9e73e45331cc848e567958a0ee853253e87d768686e735c953514cc3ba2f883122f792166818e1e67f448f6e89a9e6829cb21f5999d095c95a1518666230804629e8f4a0c586e6095940211f88127458ac24ca959e1cc848e2d6935a14c9385095c66609546e719988c20d88257095895a29e8f4a4ca831635d94ad095c95a19988c231082560db83362049ece29e8f4a01186e62b08c191b9c8c23109ece1b98d8e43485ce244481320482191b9c8c2310836e0cd9ece3019ed61b980a645346e71cc90d234181be0df8e7602a9f2a3848d9a41d94fa5d196c637a86e60e19a41366c73256792fa4d285324d84ab318787c67ad87b5095c6662309dee011895a29e8f4a15190ea7b88c7230682562ac87320e283860ee958a6374d770ee8b592acc3163d294fa4918ab24688626555950a43b94e5306c732567848e0b68c1a0e198dd123c48e295ca564b84c1b0e282d9123c48e4e24b4732987b5011cc42199895a3d78f3e29e8f42683890e2448c1a3b69e7e32f8b460db804600d9d52751814932fce8e0b149d3120847e32d80461ed453326f8531123d30e4de935e4ef8c52274848d295d2de1ba8a5532ecd6e2154c9335b86ea70749f726f845227d89be1149f71309d4264f74c233d395f5305d6e626f97612facd7636e4b9f0119c112dfc0ea53f4b6f4fa90ee4f94b5b56b842e56e476f3118d8d03fc0fe3dc41af15981ad1cfc4526df40f304e8d5a31183321db88ae0be82f62259ece03c437f1cf861d03cc0620df80f12d2d3463ed4b33567873261f4b270e1838a6384a6f7f28a6d0e9cc160e94af724b97752b6c9c27014a97014974d107c0ea107491b285891929cc05224c977529bd42250192ce3249439295c4522709b4927dca766dd491b5ab940a7e442032e782011c1c91a1c1497b22c92c9138c4e22c9497708e8d99258cc263d944233d58421257ca563ff49573c29be124ac24a45f46af1ab926d1b6c5661b6491f01a8cbd05ccf4e05c48eb03a89f5238c4ce44148bf1418f6d20fc0ea20f481b2988c21108c98e10847fb12a9de51dfc9221df47d71988cb9083c2160c0820d0cac9c20ca47970b392c117ccfe679c45eb26c89b650644bf1fe97a90decb5e77a94dd0c9cd6e50342f335c810212f41f368f9c0e2f69c25071c6de1c09609070c9ae54441974628d7603f91b240c84bd046cfd20bc40eb03a81c617c8ff204681f222c8d8e3e081c206585ea27c87320c588fe39587961d1895a0de8326562437b0de9d0270782e63658e3e23a91161fc8e165d9918e5d543273a79f2245d97263b283262bd479703a9a0e2e6811a07188b23e083163fc8976375834a7aa88be370920e3789cf6596820259441f304681c606581f117ac9f20c58ff223f85ea22c90225cc9fc25d745eb1e583b6517442f3b29665065c7d6071896225581c217c80ea046891e22a8dd60d283163fc88fe223842e57193f62b6819510bcff22389f5a0dc8c6e370831630a8bd63fc8a92206842e519943a3b285e9238c3b651547d71f588aa07147d707181c204688fe26845f323881c617c87d622781c20c5892a256895e25bd3764e587f24e1495f071895a04688fe070891e05e83ba56b8a6e571492b23887d60708dd606b88be0d287320609eca5678dc266548e307181c204688fe25793b122fca6a07147d707188aa17cc1c6070811a0ebc8fe4fb41c7070811a0eb80ea25b85f245580520718f821de9a0e2e6831a16f80b625e979917cc1c20eb896e04680ea071834e24a805217c43af070831a1f583ae070805203a88be2388f821de80b66838b9a25ecc2a1bd8a5a5e58e2208048e30eb892a07048bf22f81c11f5c1c20eb83960adc0520ad43af070831a0eb85be03a87d6560956e68347d703a8ff231381c222f80521bd944e23b97950ebc5be070805204680ea1f59582)) (q (ReplayFast.packedGroup 6 0x3d28a620b6835a24b97465c189b21c68d6e70083ba0e195ae68d881a036435b5c5882a5d2434725b83150cdc0ea17f42133d7801a04b821222a83ad084c8fe04b80460c581cf25b81ce05e83ba56b417b0dd892e1fc93fe05e975d073d3960ee95c504bc04604b8a5e29d872a08482c2084849207389ce0cd888e5479fca0c491f26dd43371758f01073c31612488aa2278c4210487327b3955607395ca3a79cb1084c8fe54789ce22a889e4bb94e653e950a7bb949104bc21204b82c33d3955504bc2123d280ea2e9812d095c01a230412f08483363d2849200688c231083161cc9ece04b849253e91f23a79b55084c2c222a804609582120d6897e27e955614783164f68c2e2c8421309582c22238492011812e0d1835a213821247c9b590d6c0ea29e43470b0833722a88fe27342570b0888e22a80463d782560cd95564f6832654243374f492e6548835e30e871a35b8c9a0cd42573d78a62223849204b82550b0c0460b080ea0d189ea0d6435f4f492e60f0947d0d6c8ea0c594fa547950a24094910d1c0460b08f5e0d1889e55592ee4f6871a35b8c3a0f08c9a52494aa55243473d78046547955653e950a1478d6e20789b22da433756a95190b0c12e0b0889e0d1801a0cd434704b82c22278f5e0cdd51e55594e621293d90b0c4922308c420b094e65429ece45442c32988f5e0b0431308694ca26d950d0b0c492095d4e6542821a11482276d290da77e9df66ea9c0619799cd084d0da77e9df60849bb5086c21a26a89c2548421b53389b253a421370a865e67441971148195073d4ee53189f651e41bf3d393dd04bc6ea1c692dd025c42608493d9011d4ba011913606e895a27888fe1768666025820a29e8f4a04b8c4e5959612598962a596962e47f412f011809679d8666254409701188320d18c0e44d89e219985da23f9e76256809629d874631d890e24485c216e886a2f0814e2308d8e200812e06f8f4e58396ba2c9950a27094e506fd3c20f3955504bcd8e10996ba2c993d9025c04620c834644c895a2788ab619985da7f288fe79d8a7a3d288c206f82c267b81ea10c861e3418d16434812e025883e1f2876654291f24f68e9a21541bf0119e761768666278895a29e8f4a23f831606f8a6e3dd8c2e073832a0f39509073c32a4e141bf4f094325554047199895a011874604c81be52b90a60c5940659888aa227962e3d3966658841bf06f895a011874604c831607389da2238a7a3d2812a3c382de3b1885a45b412b555812a53e41cf01181be256874604c86660868f0e0ed95ba56681ce377421b524950a47c94e655589c626981cf20591d63d390ed06fc0460c5895a1d1813206f81ce276888e2278a7a3d2821351c942a52d82e63b1916d073c046256874604c81be0c581ce4fd88aa3088b59073c666011895a1d1813206f83162f58c6e0dc821222a942251c943a7d689be3149c3230a908a10a907a0e78aba06e81ce5198bca2e242131d188c21cc822a36382125fe8f4e59996c65c197265cc89be1ba967d084d7465be8e9e32441bf0c593da22a822a53e955655095363d39bed04cc9e63d78a79011c04604c83ce04c9c7e011413301192ee0f09491011c0462278e71011c04622a93ee27340db0868d0600c837d011c0462988a5e279866625688c21cc8c42683813203681be0d693ca5009d167b788122b08c9e3298d1e344959e3b98c1e46f9cf906fc66601189e62308c422989a0e04c80da7b38316297895a0db833620488c23019a0e06f94ae0848bd22e58e0a11180a62b0932906fc8c23019a0e06f82123638bd22e58e0a11180a62b088de2cc42132308c061cc8be245380a62b0959e4dd82e64ee935a4c281ce66841bf2309a0e06f8bd24bb8b962b08e0a029844506fcbe24538e120298ac229192de23786ea70a40db230835e02684463278ca63b980da7a88c1d04cc6660118a620c58a5e279895a2308c427b381320d893ca5009d1608688122b090d24ca41332308c427b39a0e1cc81320db81be08482263088f4e0ee932d089cd764ca42130848c220ee88dd084c7325a5959e0ee958906fd4ae1cc90d206f88821f194f904cc8c20d781324aa8b9e2ac94fa1f2886504cc1322c29ef60df40472568046084831209582250c4c7fe16e8909089c38e0848a76082804622a8666256822677e9e3211f9eaa00b804227383125ae81a62c942270e3821229d8316082804622a8666256848e27382260c4cc220ed8425089c22624496ba1708b25089c56640b8d8e2f88c3e089891231d85c22c48311123c38e0848a76082804622a86662568f3e3d089123028eda1708c7630d9d527518d8e273848e48b8d6e4d1448f36393222d2438f0848a760c5804622a895a2ad86661599e666bb9dee7b88be230f90ea0c0890e2448c762df88061ff854a7b99eda6c08d2e0b1831230884260f088dd0c4c48e273838e2c98c690b1c94e3cf4213011895a0848257200890d086dd167e1421301188aa1998212) (ReplayFast.packedGroup 6 0x16b994673d8daa3c4448f29d8039122c49229d801a0d2998e16d85aa73d9d066cc445700e829e29d9a0d049c12648c43d771985b665d41270f585ae16d98f5017ca6a00ec0ea00e84923ab8d8d00ec05e22788aa124801a00e8ea610e843e48f803632989de1ed890d00ec8aa124801a0d2812600e845604e897a11f910e10084466469aa511fc47e6be859a6fd4457049803a006834a12c845611fc47e16485ae706447f6ca85a26b74457049805e434889e124801612c816a22a801a0d28446311913a2cf4447124910e24f86e5049c05e22a8492006834a64e812643490660a84127124813a0d8910e10086e624f87cd00ec03e01788aa00e889e006816a11193e20494447124801a4348dd2122405f22a8492006805e3758059055c01a0558349011c7c224f804510cd5d2014948910ac42a15e857d10adb0616199010fec3fa6c1990216d9b390fec3fa16c9c8d0fec5ae16a99990f5db1e16a99790f0caea1fe43af34e836d0e7cdc25d7438f370977d0dfcdc257a430f3d4892217c405b18396020d2403b03a8cd20fb805a00e8cae0fe926a0c38eb61f140973b380950decc9e68b430303a8a1618141ab00f83f64cc412b53180525b0405f741843a0298371012c04a5c7805701494f9012c8b2588801a0d280ea3ab9732375973e4438d8e5c98dc22a4920e75b9cc20a690fe458403f0de83022a18cc632a92824ab801a0d28dda4a5803e3d7924e6ac91fa06a817e4a3996e2f08a924a2403f0c0803e0178056012812a3138f827319e9504ad1fa4a0801a0d280ea00f8cc632a8dce4a581aa04a8e7e7b2437b014922504ac34a33180560d78f2204a85590dcc57218583490dbc39a5c3435f1868d460d2413303a81310d6daea1b8435769383566ce858a6b3435715e85ae6f9434703b88750cdce323899b2a6e4849a62643273878e267374313558805251d42ab5828052526422b5bd98861ef82a9086d7fe64084b6663420b16299a5073c1ce62a85b666c41cf16b85aa62f41bf19e8755055cf22790960104bcf2206d960104ac67e19e8a89036c3120869501025c9c207240473d28f5e0b6401b199801a011809652b80da0ed831604a8ff25959572313965223b965904ac3763d7966259583b60f595723139659036d4ae0c5835e0c988aa5014097082804700683160118096036812a0b7888e06f815604b976e5d5975e3d3845504bc31e073852a04b97b9055c3763fc8c3e2f38f4a5fe8212055976e5d783d65d942132f38e8a41691ad055cd6e0c782de30a8bd65038efe5f491a246991b6319896a44481562ae927a4068355073c12e5f141bf0b788fe3d78ff20ed95ba57a95e60c7852904ac88e22a874630a812a109943a50b947104ac0ea3d78ff229e8d8e27e943a51794565088a9235b84521ba9b522a99c09036c09622388aa011801a4f68746036950a04b9555036c0ea23f8f5e3fc8a7a27e950a41f949254d91f23b28db61ba82f240c9085025c04600680da025812a23089f20c582de30a830603a873206f974635b836e3d38f7e2d796c506fc92e1fd40970c588c227c809504ac8c227c831606f89f20b0812a0c541bf30a93ce3a793de3c281be35b91aa61e8f7e4f18de60de40db011801a0c58746227822a036889e07397fa30a8d6e74797065d18f0a26c96a5073c732363889e03a88fe3d78f8229e897e27e81ce7c88c925b441cf0dd87f25cc95ae5ce8a825b140db53e8c2a3a68e9e5428efa54d954231291a5011c01a0c58046036951e22388aa01181ce08494465d28eca0c7978e5de8f4e4ea9cce3139785084cc2a3fc8f4a511974a733978e760832a5b541cf22a804623f9cce51140db006831601181ce03688c227c83460c540db011822a22780da5d29fc25c541cf011951d05ec7ae1ec401b199821205e801a0d781ce2238371073c35a05e801a011821258e83360b68f4a0d7834e0c583060b783b607343730f39319073c0ea1cc88c269781ce562435f501889e58a435b05e801a08488fe27c955e0ee9319084c66605e801a084835a22a94060f393290d6c3260c5433724b96210c9c7f25884213006820b011963905ec66605e41cf082833505ec01a52b412f3d38325036c4922fa401b124804604b80da2978a761ca801a22a888e4fb88fe7f2821205e83ce51c943a508842617a9f6d006c01a0c580ea0d181ce22780960f39376237892e15441cf3c0841207343475c5978e3a782e63b18be5006c31623f801a07342130d19395036c12e0118212036888e227835a0f3835d0dbc3b656b8c2224b82d90d7c89e0d78336259435f227888e3d282da0d1892e0f394290d6d2ce4dd939624b82da3d2833671f40db084812e01180da22a817a0d188aa50c83be0f38f0a50e89b235b8f8a30a83150d1c3ce511417b4f093864b393962378325036c21204b80ea01183460368a7a0c5897e0d6817a3d38f0a30a8b2105ec17a5d1435b5c5974a5e38f4e10b40db011812e08484920d180ea)))) (q (q (q (ReplayFast.packedGroup 6 0x6b085ae6f5412b204934a20594160028129205c8124d280565b0804623f9dde5614813531812a0f394165a883ba56147fb06e83a103fcbaa03f430f263830d0c9ce220c947f718e89751f8c00a02d47bf0239f0515ac3f21ef413304c8045151c56a15140df03780191f5c512352447b11e929d1f3cd1a4619196152cf2215247cb54d80525e547c701492ed1e3c8ca1e388c51efc166038805d1edc0c20198eed1bac4fa1ba47b321889d11ebc0e261846c71b1886e1b047ab00682a91e2ca721e2432b0ca83a11e2c78a54a479320887fe447478b249951d159c566490476715994a11d6c56624647571599d3506fc56606f412f159812d0d2d0620d2401b0068349107c41e0d247531598d51068c56606847471598a351d0c56678e472f159925d037c566037472b15991c11c9c566452470f15994611c0d2a60d246eb15992f51b9c56655646e315993411b5c56648246d3159870d189c56628b461f1598835186c5667ea461715990fd184c566318460f1599de1182c56640546071599f3106dc56606d45ff1599e2917dc56678f45f31599d5917ac56674b45571598555179c56660d45df15990a1175c56645745cf1599d25170c56662545bb159878916cc56617d45a715988f9032c56603245a31599dad112c566112459f1738349166c5e60d2459316e834915fc5c20d24543150834910fc56610f4443159844110ec56610e4577159875115cc5661d5456f1598759157c72e0d2455b1598dd506cc56606c4553159855d153c566156454b1878349151c6120d2453b182834914cc7420d2452b1c98349130c53a0d2419b0668349067c19e0d244b302480a261b848f0d49a5509acea209a85765a49c5d122d9966618eea66644571228456706448b15b85a26f6442b0c581f310a81f216785a211fd96e6658bda63641f307c85b65ad44571629bad111de26420442b3a892d21699a567178bda72243ff787841500fc03e41042c700f82c503cc03e03c435700f88f50cac03e3c642f300f96f107ac03e07a42df00f8df9084c03e253406300f8cd5017c03e01840470068dd601783160ff82de0bc80461ce821238486d203a800a006834a63983560ca8dc25eb81725ef43ff0bc804608486d2002946651c817251543575f497c66398dc228c432b6a29c861ea838a6644213011874a084801a0118bca375874a3638c4e017800a0d283565948d6a0ca96550d5cd6e0d5832a268435750f94550cacbb63709cd5017c0461d2873a006805e0bc832a0d58bca3138d8e1b982c22848dd67359cf62999ca60ff89ca5359d6e53643ff5228bb65214357011873a0ca82f2017874a1b4801a2848dd63848d8e1b982c273b8dea4f5432b011874a52b42f30bc8045017c04601782f329d8ff1017c31600293de30b80461d294b21ce86d2006834a54e810235c95462dc8bb63708afe3f5918239b8e7a3788b763d28bca47b8c75011c046555804619994ae0118666006834a0178bce0848a12375870270580db58c9541017c046199800a36386e60d582c254d93da7088a6203a9bf6006834a040985a3b1883a46c903234882f2130844e0ff85ae759847e64e8e6a177827a7ac4047199831603a800a006834a017940659882de0118a7a3fc965259583b62c09572445983a446908e2559639011c6660029406598801a0d28a620119622223962a0ed95727608c4e58496ee38486de2b6405f03a800a006834a017945e37589461c0842a0e19bf9017c05e3fc80ea0c582de19980d9017c31630b82de017800a006834a3d28046375835610a9732223975e0ca83b65b89d8257a442b0608dc268f87aa64f435700687020d240db0068dd60d28d8e35b8702006834a68e8a2e11f405f0c5800a51c82de19980ea006834a5f181820ed95f676096fa1b5805e24f89325d1978e22389e27f2976e114890e2009a21017da321ea992d002c8b200294ae22a87320c5801a37580ea002834a012893e3a79166722400b22a800a00ec01a375400b036800a3d2805e00e8492006834a1de9a0e363829a458844644386e6408840279740db0028f4a115805e00e873a124801a0d2835610a803602b80a622a919a741843e48f889e2978ca663487b6242877a68384120c5828e5728f3e57d8c16036839a06095fe44398b910ac01a12488aa10e435700e801a492400b22a8009086c21a6ca857a6f6421b16b858a6b1400b115805e00e873a124800a2278a7661d8c421de9ece3638c566da400b124801a0869d3600e821a0a6848e115805e1ce801a0d2842a3118b3a2d08a5e29d8c060029e427948355002c91205a800910ac48e122801a1118349086c48e1228456017803a006834a10a8a76086442b124801a0d29dae4708c0679a8445086c492086842a0fe85aa60c9ace12a854e6ad448f017803a124801a0d29de212c848e36283f912cc4922c6803a0069de2017873a0d28d8a3c48a760d5448b00e873a124801a0d2848a12384b274d9b3112cc3fe) (ReplayFast.packedGroup 6 0x662807e33d8b5260284190cdc67219e867e092867673599f67299cee38e9cf629d8336157857e661823e0e7c0564da433773b9cd603a9abe0cd86161d586ea2ce9cc2661839e2d38ae65c8433738e9cf629d876203a91620a4833628e9619092c0ea124850a141873613b852a6af820a458839e1229cd667d9b2a73b9b9209280722d993564dc8cda3409d4a45a9cc1082c6f216b8cea15c988a0829ce222799e515cccea16b8e3221398a202f824a01c8aee0ff448b16b87050e7d89a0018e2662741b702a81b505fc4ee1d8404f05f801a013866610f417f15e801a22c817e199872905fc0e603a88b23498d1e344801a1858ca2327804606b881a1738666297857205f9cfa1a589fe38183aa6349f2a20a8582740839e682417f0c58e9e00681ae170817e12248b300e857a22c80ea32880e6011801a06b854a0d785b2109c0e601188de0b0882a0f38c5e10948b303a80e6011801a06b83f9212cbce2ab45eb5ea89c657741df1d985ea15240130778012078481b461842915ec03a206884a00e8a7600680ea19985a2159862610a857a4a6442b10a8019172cdae17248a76fe885f71e8e36721484b29d80ea00e884a0dc483f0389ed51face4a3989bf91f9c7e61fa9afd206c0ea0068a7620f85491fccf0a5dd47cb65e9976387997d1e9cf3677e9b6d1e6c0b6510477b19383c11ccc5061d846df0308aea01d810e1b7941e3e547076c68e266cb46f31bc8e4a38c9b351bcdb1e3879b21039cf5e039461f35a8c322bc460314a843517eccb6329853235f45e72f693bd151c50a1d842130848f4510bca7614288b90f4ca767c742b701486f2539421f0f4931d07bd71e54a82b65e9873223682e607b86f610b892e5dd85464e78bb269f83064f2940233b85be087983d151d79a54a971e10b892e5dd82b65e98d964458e1607b86f60b988da1cc8ba22579a7e1f283061de8cee3d2893510bc2b65e981ee1bd88da1cc80ea71c8ba25e642b70ad81ee5e942b75c7952a03a86f65e9873223682e610b944e0c19d1269782b62bd442f54a82e610b85be51287e22f3979a3fa979510bcc4236591163858b9a33b97761fc974e4ac915a2ae8de243e97990add52a17685f907bd71e54a8d963a79112469842e0ad81ee5dd8f4a1fc9f3e5d3964622885e510bd71e3a7952a0b9873254a8f621179a9e15183063e0939d07bc7325c78e9e54a82e603a82b65dd892e1fc9a5e5d383066838ede31081ed0add71e54a97a60ad974e744842e5138f4a33b8f8218042b754a85da16f82b61808f823d287e1179c05251385fa0148c4e4db4547014971e0b6892e5dd97a610b974e176935111fc4fe187443b21884ca10e416f05b8166151445740a8fca771444b0fb83f6016439f0e682422de438f24e805227b437f1bd8baa1f242c7781814509ac7064e68799095c85e21886cd086d2ea4b5420708183a1082daaa16b9b85055ca7615b413313b850a34b40e700680e619981322978f4205586fe22980e6006866627c81322978f4200e88fe03a826a3fc800a082825636b87fe63489160868e560b1426b039801a19986260c589f204c8a5e3d08156461881a00e88fe03a857227f8e026348bd230f89123cf8c122cf85ce1ff821a234939211f421b0e3839e26b837d082c0e6006866605581322978f4200e88fe03a8ff2002873a2f2837a1c3820a0b189460df83b627b420b1998e55055c13229785e504cc01a03986661899186206803a03a842a00680e61998626461881a00e86e61128ca220180ea00681321d98ff20c58e56115826a65040e700e80ea039854a0558805039c03a00680ea2978f4219980e60d788b219f8c0a3b68c767548bca15c40e71998a5e00e88fe00680ea1e9820a06b8ff209f8d8e0399d42086444b0298449160ce5616048b379b801a17a8f39229c29a06b489f01c9355220cdae369805921ad21e014927d219c0ce017485b131868a1d746e31b88599022ca7e02293067e990cd215d6ca563939d1c6d6ca4e7871a591417f05f8996550401f19f801d112c01a11288a6110484f68085ae66d48373928e3220c4583626986a162984915ecf5e01142c70b19c79082c57a16040e723580e616b820a235480706b80190b1c2c664885b66f642c71628586661404f2138a76013884e0068a5e0b181ae0a685e731d8c0a3cf42c70138836006404f213801a03a803a0fe835e2158666458804e01185723918e2e19f8831013c66629783f600680ea3d085ea19f85e636b82c631f890e15c80320138ff22019191215ca5e006850a2c68d8e16c8ff20ea857220a867e3d0484f00680ea213855a152484f006884a06b815700680ea011813229e89fa1568155212c01a20fcf5e20dc04606b417f265817e4bb48336649c8616a9b3520bc37e37095fa251482b23782c20ee8c21207c42623783ce0b0421b0868b85206c01a1998565205c05653c48134ed9955073c1ce3cb443b10e843e00d8b4515ec812162857a6c34813)) (q (ReplayFast.packedGroup 6 0x41384a618e822e1c886de06c9c5d015c0ea08b80566fe81fe0a2828261b837209e827e30d86ae1af85de2e0905e34c9c7a7159b6212e8a42030863614f427f03a81fe0a2986e0a0995601a80561529bfa08b9c862298d124309b6200983525ac9a55009c4a2030863e009427b03a81fe01582820dc9bfa723827a38f9c8509ec0ea72386ae3979c7907fc0ea0159bfa07f9186016854a02a827a09f8c3e7d19dbe3278d0e467885d09fc0ea1f341ff015821215e828607f8c3e0a383d609f428f0148056084857a5e6427f03a80560849c6a6fe8e42721857a0a181fe3d88f3630f80527178b4e2e8995609e9f2a2cd83a657541ff03a9c6a01587ea71e9bfa3909c86717821215e8f4a07f827e1e6428703a9c6a01587ea71e9bfa3909c8608482860a381ff07f81fa699428f03a80560849c6a6fe8e4272187ea71e8286717857a09f88e6510428703a8d4215e80566fe82863d880ea15e8f4a3cd9c5629090250a1c0ea15e81fe07e833640d919e6899f922fb9c5509fc0ea0158ae62b8986e71e827a3638502152421303a9c6a6fe8e66723405703a828e71a858a0159c8e3fc8d8e3969c79015c0ea16284326bf821219e828e71a828661b822e09f8a7671e857612d80560309b621ae9abd09fc0ea16284326bf82120a1986e09f995601a822e6879b6212685aa3208ad64408f963e69e26401840a74687c231e846e210842d16acb1a16c458b084828e14c85de142858703a9abd13dc4d66d8443303a821209f99560a39c6a0a1986e41285923869b6216c80c23288cb210c9c5e16884f66af443303a858a01a822e2b9810a3e690b27d79db671e421303a827e655828e71a828661b822e0d783ee161862215787361a5868676681fa1a385a26d89c5671783c22d39c7a344843236c89120848989161c0ea0a39c6a0a1986e1618ad62bb8c8271e458703a827e6559bca057835e0a1986e01a828e71a822e16185aa7178b3a2d390c213d8d126d8858a030810a3e6877606385af05d857516ac0ea09f91860d7458b03a835269584ee7b7458703a835e1619dce717458703a995671a8b4e54c805205d9791160c0ea12e84ae71e85f66bf45731899a55122c0ea5a29c6a2d397c203a922a208969272241b302a81b111fc0ea2b58aea2ab9c5d10ac0ea12884ba6d89a1e71e417715e80ea0069c8e039804605d8f4e4bc81ae2044177039804600681ae03a80e60069c8e65581760b043d70ed805202d8f4a5138c763fc8f820c68b9a30a8a590f4c0ea1d641c71c281c5049d75235781250e7c39e6f985b664a439f161858a666433b03a84290cdc78238443270248166219424b0359c4108acb2e21d420b13e92fd04dc6420e68a4256441272bd9529015c072171404b14c855e1ea400703a867e04d805601280060068a7611f820a3889c7616b9b25001c04a015813619c867a19f824a19d80ea049859215f800671b9ca26c8997e33d807e10690123eb822a73a8a3e5c7422b0f48c8210b833a3118ad62b38a9a35f8d0e72f40071888e2208a8cf600199f262d83d2320842e01f833a3118ad61068ace4048d7e3eb8d0e2a699dd001ccf6388862200199826e3807e0318d3e1069002789922211c400733d83d2320842e0ce8c462b58006642807e2b3841a35f90123438fae2a69b79001c42e2108c8218880c634f96be11c80064079fa22c79006545841908ad8f66c999ae6aa83d2320842e0318d3e0ce8c462b588422b3847235f901e34390b22a69b15049c24a03a8dbe11f87620498292001820a388822a6c29b2666b9af60e683d228e91de568422b03a85ae01c99d669d9b5d082dc6e16b9b21012c05604d867e03a8e26394820a157847e08a804a0f4420b03a867e04d80563898e520c9867219e824a1d882090c9c01a29d847e08adc9216b9b3d015c13619c867a19f824a08a832601581cf0138761015c47e03a873a0cd81ce20c8b663209f0e01597190cdc73a11f824a0a4805658683d60e7849a5a783350e7db360e799b10f5d80e628839f2d983372e397190c9c13608a847e19c867a19f824a19d80ea6c79c6a7279b86049804e1d882926228a3a126961908ac67a19f801a157857e08299e665e82360e7420b006839e2ee8bbe2ec9722753972904dc67219e867e092822a0c9820a157859215f86f204d8e326649b9e680823e127931504dccea7389b86679997a1278135082c67219e867e092822a0c980ea6af83361bc85aa0f59ce26e1997a38b849e739820a29d840f0a487610f5c6f203a883638c8e5a7429b9e29d849e1d88292082433718586ea2ce910d0c9c0ea19f9abe392832616b85b61bc87561f2432719f8e4a19e8e1e67a86726e280c634e862216486f21279812103422b03a867e6af867219e824a188833615c9b8273699e2031832634f8a760f5859215f9b1a65d807e33d9356106822a4009e2611c884222d836269e88150f5c48a1d583d515cce2667e857216d848a1d5998915cc59215f9b2e) (ReplayFast.packedGroup 6 0x32812a006800e03d9c3e0f98016655806a02f815a08b81c669583660c29edd071c2be0b990e1022c0ea0108056676904a6f2807615780f670f88222099a5672282be02281b34619c5d022cbda02240f71ff87b101dc0ea16885661899c5e7229a562f6808a0af9c3e1ff8439005c0ea0108056676822e0a4829a61b9c6a02f817600592121669c7a01d80f612484aa15d9b621ff8672169868a6f288d23bc9c8503dc0ea010829261b801601d80f601b81372089a5503dc0ea010829a71a829261b80164849c7a2bb859a05d805667680be08b810e3e59e2603d857618890ca6af868a6d840f701084ee005407716686e2185860a04c8755019ddb26d8401703a80420a4986e6bf80720a69c6a01599da08b806601d862203d80166d881366f28f2619d9c867158b6676c839a40a8fca004413703a80420a4986e01c806603d80166d8862205d805667680be0a69c6a08b816204d9c561a499327214137058807202f836e0e68c7a0748fc67689d863e7841611881061f088420d388b5005c0ea010855e1888056676829261b80be0a69c6a08b83f219c85a61a29bca7159c86058839a2d9892a07488d23f182563e780160418b9212c835655a40f703a8042157806605d829a71a829261b8056676849a12d9b6271e8672169868a3539bca721892a23388d20958476630876e231407703a9afe0198176010829261b8056676857615f9bca03280760aa40cb03a865e19386567219b6249c9c5501dc0ea12684b66d89c7a7108c8278c8c3e0d1406703a80420a4986e01c805667680be0a69c6a08b84921cd8532142858613585f271e9b626f28d3a2bb806675c404303a8056676822e6fe807672180ca010849204d9b6276c901e40181b203d9afe01681c661b851601c87b62b580ea05a8e4271a8d8271789ba1538405071c0ea07141df3909c6903dc0ea06c80421248056676807672181366d89db240a8fca4079dda0319bfa191822e03d9bca05885ee0768b6671a84fe09e41b303a81b104dc0ea010807613988a5010c0ea01d88a603a80426d880ea04d986e071dbfa01d9c863909c6a0a581b315280f60dc413703a805667680ca6fe807672186461288e3e723857a07187a9010c0ea03280566769bfa01d9c861918d4e1219e1a77c90c20108ca261b9afe016854e12b87a9032c0ea01d9c866fe805667680ca6bf805a1528e4238f9c6a723829615e986e12b813606c9b621a69c56290839a0ea956106cc0ea04d80ca6bf854a01d9c866fe8e4271a829661b807212b88a608b9aae1ed413703a80ca6bf8076229854a7219bfa3909c6a3609c5e340829661b807212b8056676805a08b84e66d886ca76c87b600993564078ad60d387c226e8a02401876610140cb015807603286c203dc0ea6fe80767218e422299c6a13f81167b680f5045c5f616740f701582a1032c0ea01d90c2229407703a80f66d880ca43080ea71e80ea03280f66d89bfa045837209f80ea03280f66d880566769bfa61b84ba01d86b671583aa290839a3979c8e15e84ca558407703a9bfa03280f66d881166f2986e01582b204d8372029837a01d884a717407703a9bfa03280f66d881166f2986e01582b204d8d563838d920de84ba67680be0dc816218b822e01d8aea0438f96772852e132874104dc0ea12e805667680be058862e08b8b622f181da7738fc67178f9e01d912d045cd561a8905e4719a9a7bf40cb03a80f66d88d566fe844a01599da016854a22086a205a92b6032819e158801a0ca811604d9f762829c55045c0ea03d9b62016905e0158bca0ac40f703a9bfa01599da04580f606c9afe01681de3338072023986e078daa271741df03a8a4e2909c8e71586aa17241b303a80f604580566769bfa06c986e0ac82a21288d821679c5e6f280767e38f9666e8ad613f923906cc11614086fd03dc0ea0459bfa03d84a2125986e17f9afd03dc0ea0459bfa01599da03d986e17f805a152888207785f20a5903a1aa8212715857a290839a144956103dc0ea0458d4201599da6fe863a031822e03d82b20a88d82717807607881060d3835269586e66bf805a22081de34085f223386aa7158a420e681b2400841607fc7c20c141b33ef909e06c41e303a811601580f60a88d426769bfa18e80c608b8f963ef909e1b9805a22081de17c88ce1aa9c56290839a06cc9d60788f162d88e05045c0ea01599da6fe863a0319c7a6a0902a3f2822e06c9bca05881da2d884a634e970e0dc805a0299e264138fa24079dda0db9c5607f829661b8e5e7238f3609e872214b83c636481163818c9e11f427b03a829661b80a66fe9c7a129822e1b79c5e34a884907fc0ea09e9bf906cc0ea6fe9c7a06c986e07f827f0a5827b3989c6907fc0ea6fe80566769a8240a8fca18e80c608b995605687f60748b620e69c561aa8e123cd8e5e72341b303a80f636b9bfa01599da6a0901e40182a205a81b22909c561aa854e4718b566bf41b303a816a01599da6a09e26))) (q (q (ReplayFast.packedGroup 6 0x19f800671e80c66bf8032384804b0128e5a723404b03a8042005800e0d7867e00280566768a763cd85767158662012403332d8c9e0fd807e056822e2d882de1d4801a44990021178fbe02d81d5004c0ea010829e00180c9002c0ea0019c7a0039afe01084b6127986e0469b61001c0ea01080060228c9e0029b62137848212180ee21d8c3e363400b03a8056676801261b80be001808a3439c5e29f8d0a7228cda3288016655800e6bf807e0f7835e0568042126813640190c662b9d925d082ba1f0854e695813200c857600282fd04dc0ea01599da00599560039afe01f80060228cda3439c5e004986e126813671a901e76c9c862f2837904dcae62d38fa675a401303a81360049c8504dc0560108006022850e0de9d46363401303a80060228d0e717801665580420a79c6a2d3824a6d880566768de219a8b665b79f0e320400703a8016655800e6bf807e0d78056676815a010822e188855e19f867619c9c867159b6234f80c6040986e0a79c6a0e6812a2d980121008fc63f08006761877611c884670f880269583820628b4e078410303a80566768016003835e01086726d880c619d9c5619f9c861889afe655815a08b80af126845676e408b010850a03a805667680421929b620318016655815a08b808a61b829e71a85e27218d3e19a8b660768e3a3f19c8e7618a76320847204e9ad9022c0ea01599da010864a6d880c60039afe0059956056822e12685e2721866a76c902a3e88fca48081d20e683c67158a5e5824077031866a63f400f03a80ae0038d12430808a6d8400f03a80ae01d9a560109c7a06c80ea02b81c604d8056676810261b800e005995634a9c5e2ba9d6a3e690b27d78bca71a40af03a82120059956040986e01a805667680be01d9a5602b800e056804208b8622157873607684421688fc63449c5e3e79c7a2ba810d084c0ea01d9a560108b6204d81c6157873618941c703a9c86040986e005995601599da08b81c66d8808a19a8d2a3449c5e0f09c79071c0ea721800e010805667684c6412909a6f29c7a19792367238a760aa413703a8076695804204d837a06cc08a6d884c67b7408b01081b214c808906cc0ea01d9a5602b8e96010413703a810261b807669580ae00599560108056676822e157873619f868a16884426f29b627178d121de9c79040c0ea00380566768016655815a010822e0a79c6a0409b6204a9c8606c81362d881c66f28212157869217f9c560eb9c79084c0ea01081026d884f202241c755f867e3279d5106cc0ea08b80566768016655815a00380420a79c6a0409b6204a9c8613c862219386626f29c5616485561d489e615d413703a805667681026d880c60038016655815a010822e0768fc63f09d86776846a3228d3a71e8d1217f957e14b9bc904ac0c619a9931040c0ea010829e13c909a032407703a804204084c64268076046c29e032d2066af407703a804204084c64129bca003807603a801665580566768382032949901dc0ea61b804204084c6412909a71e9bca01599da01d855d040c0ea00380566768016655815a010822e6d880c60409c6a0a7986e0e0835205d92023e59e263ef9db2721811a18887361a484620749f36529411b03a80426d884ee022410303a9b6200580562e682a603a80566768016655815a010822e13c8382022855e17f85a271e8cca717408b03a8176003804201599da15d82aa1648aa9003c0ea01599da0059956056804208b800e61b829e71a808a6f28102157811a695807a0e081863ea9dca3ef85ee72192066d880c619381da0748b620e58ba2330411b03a8042040801a003925261b410303a8042003986e0a79c6a1248016655805667685ce17f85a271e9c5e37d838204d408b03a8042003986e0a79c6a12480166558056676859217f85a271e9c5e37d838215c400f03a849201599da0059956056804202f806a0039c7a344808a6f285924128f6a168860e1109b627219c5e00c80ae0f88d3e29f9a5615987fe7229c3e33e82be3a090963ac8d9241a87da154408b03a800e71e8d1212496b2695808a0409c8a2f681b1040c82618a408b03a800e71e8d12124909a6d896b26958042022810204685fa3aa411b03a909a6d88d125ac9a560409e2271780421578056676864e04a8016655806a02f815a08b9c8a33e811a0b581863ec90d62a890e62a7411b03a8a7e0f980566768016655815a2038eb243390462a785ee2b5923a721410303a8042157801a01599da1938016655806a1f087fe70f82be0408c964968192014811a40f41030af83e601a80be056880e3ea8382247408b03a800e71e8d1212496b269583e6005995601a805667680be0568042168860e1599c5e1f087fe7228a7e70f82be2038fce43382ee04081e5003c0ea005995601a849201599da056804212a9b624129bca032807615780f670f808a788812a7178a7e3398aea0038a9e4339dca7e98772149400f03a9e227178a7e010855e01599da4129bca) (ReplayFast.packedGroup 6 0x61b404303a801e1529bfa0039afe3bb8da2010408b03a801e002854a05b800643a408703a8026007854a0169bfa112800e0029afe37886221a786a61309b627158a42021986e0c9945a022901e40184067178d82229408b03a80066fe8a42022808661b801a3788466023956214488a5023c3ba070408b00687224c0938e41589ae7618465021c26e6a4402703a800a007854a0169bfa6bf80060219c5e0238d02022869e6d886d661b8eee09b901e00990060d3835210581fe695408b03a9afe001800a1528086717808e0169bfa18181a27b585da16e85d61d19b6212c986e09b8025007c08a0078176001856d00cc0ea34f8d3600c401f03a808a001801e3ca9c79007c0ea006801e61b9afe2d590123e8809e02280061d784f603a99560968d6a440409f03a808a007986e0039afe027801a010857e4009bca1119b6213580061d7409f001801615b408b03a9afe188801e61b800a1a19b6276e901e4018072001800e19e835e01080867178d0210587c2013902a3e89bca3678d3e0229c8e38b9c7a1428619022c0ea7178a7e42c900603080720f780063d28a761519c7a33a970a2ba930642481123b09e79021c0aa175401f03a8176003800a6bf800672a85061cc9a56021875e1a1867a6d89bca1119eda400912671e400f03a800a378801e61b808a141800e6af408b03a8889003c0ea6bf9caa695808600181761cc800e7178d02019835e02489061f58ad610d9c8a1f98dfe079406705d800619e875d015dbfa00cdc7a1469b61007c03203a80660079bfa71a800a6bf851a6d8849a015808a6f24057126801a01c844601590020d3840a1f09f1d022c0ea142801a71a800615f99560978219019c0ea0079bfa0028de20018032019867a14280de1d8406703a80060d7850a2018761015c65276e902a3e880c20448bbe041403303a9e81007c0ea077400b03a801e6fe81de03a99da0079bfa00c986e0919afe12b807202f800a015834e00981066d88f9a4018066010405703a99da0079bfa00c986e0919afe12b8072002805a05a80064b3805606d9c5e34080666d893561c980ea0019a560b893bd019c0ea0079bfa38d9c7a13980ea0018e3e1b4857a723405703a9bfa09184ae02f86463788042400900678990523f787226d888a603a9bfa2908fda715404303a8b561019c7a3609c5d00cc0ea0079bfa07780ea0028092007805a05a9bfa6769afe00180326d880c61258fde407900601084065da9c5d010c0ea007800604b403303a800a0078de213a88a5007c0ea00299da6bf801e61b803215f9bca17b903e761804271a8066015807f1389b61019c0ea12484da019405703a9db2012c49e7b69c79010c0ea007986e002803215f8e3271e850e05d8092001875e0109dfe7638b0e08a404337880061b388be4998c8221c900900cc0ea007986e00181761cc401f03a800a6769afe00181ae03a857e6f2816219785ee40f90467688fca2d59c7a00784067178d8271a8b663c7401f03a857e6f285ee40f9da22d59c7a197801601c80061269b62353801e10687be33f9c5e7228d82180929271a401f03a849a6d88492353957a6f287c222e887a21b8862234892a6419c69005c006201400b03a99da6bf9956152835e0028016007986e05d80ea08c800600c9f566d8866a498403303a80be08c815a188867619c9c5602b9b61007c0ea1529b12005c0ea0d7854a6bf800671e8016124849e00c9b61005c0ea0059c5e71e9afe33a995601f835e1528006007986e08c80be2ba9d6a0ff97363e587c2789804e76c9b6219c856d007c0ea0d7854a001801e136803319c81761d7401f03a9afe71e8cea655807e15280066d89db24d5901e1f09006449804e1cc401703a9c7a15299566bf8006005986e0278b161419d8e6d882361278176086401703a9afe655807e152800612d80163e58f9a789900676c970a2d59b621f084d6073401703a99566bf84b6480848e03a9afe12d9956480834e08c80be01f800647d8cea05683de02c80166d89db24d5901e1f090c60ae82fd005c0ea6bf84b665582320d7854a00184d619c931219b874e715400b03a8de20029abd004cb8e4c9400b03a800a61b8006676995671a823e2d98de20039c5e2d38b8e4eb400f2c78c81002c0ea6769c6a2d9995608f815a3788e3271e800a03a99da6559c6a08f800671793a62d39d4a4eb400b03a9c6a343800a124849a7869b61002c0ea676812a1929b61001c0ea004986e040805667680be002800671e8016655800e6bf807e056822e0a98b9a00780320068b563ae90024048fbe7708fa2063810e48082aa2b78aea0ed81d637b90dd00cc0ea007801261b810216b8041007c01200580560a98c7203a804214c874a00599567238f5a5e6818254a4013010850603a80420a79c6a002800671e8016003835e01599da655815a08b80126d8812a7218032012801d00cc0ea0108016003835e08b80566769956056800a0a79c6a0049b6204a9c86)) (q (ReplayFast.packedGroup 6 0x39c6a2218002001802613b8009000c0ea0039c6a005995609980ea002801261b801a000800600784f2086401f03a800e222401303a800e71a80126d8888603a800a164801e6f2401303a80120089bfa14680ea0039d2a71a402303a800e077401303a8016655800e71a80020028de200199da0568b6608f80766d8801261b80be4ae9bca1648885004c4ce004401703a800e71a800a1668885003c0ea003986e0059bfa09b8022000800608680ea005800a37884fe229402303a800e61b80166fe8002001857a09b9c8e0398f4e199932d003c17600284fa03a8022033801600383723788e4e229402303a8016003837201f80ea6769bfa6f2863236780020028de2001844e34f86c233784fa00a400f03a80166fe80020028022167995600b9b6234f84fa00c99da63c823a056901e1dd800d00cc0ea02684fa6859c8a0018d667af8b160d89c5e6958262179402f03a800a0058de200184d2229402300284fa008402b1b69311008c0ea0059bfa008826209399561b599d9008c0020018219005c1760028016164800605f401703a80166f2400f03a800200280064c78052003401f03a8002002859a5cb815e655401703a801661b800a13b80ea05d800200280061d8859a655825a086401703a800200283ee001809a13c81760078762655802267682364ba8015008c022014821d008d4a64b583ca0c4875e1a38355005c0ea057800a17b82364119dc2003c1860209d8a717400303a8492001802200581761d8800e676800a1649bca17b9046770801e655815a08d802a0008972061402b03a8492008801605d800600399da002801e65582361d885926f2865e17b90463f2815a0748396288939d005c0ea008800a00a80161649bc9005c0ea0028022124800e676801600a986e655806a08c80be001816219785ee4ae903e4118b622d98f9e7708fca71a891e0748bd22b583b6042402b1248006009c1761d840170018015008c0ea00399da124800a0019bfa009802261b80be09184ba16091f671e859e1c08d125ac9bca1ff9a560f9816217b9c3e01b8041008c0ea00280260299bfa00399da1248de20018022238814e6d884a671e81162ca82c671a8b8e1f740230028026001929a03a836a1248006002802602980d26fe800e3789bca00a9c7a1299b6203580221b19ef900ac0ea0d89a560da8492001800a00980a60349a16722800e6768d1217d87d617b9626361903e7178ad645e402703a800a009986e026800e6769bfa655823a124800600b80320829ede1f087fe6959c3e0e082be0fa807a08e91f60568ed63ec8fd200a82ea02e834e051403303a800a3788d12229402f03a922a124800618985a207c93bd009c0ea00399da6fe995608e83721918492002800602f84ba128806a71e9b623448d4e3f696b2009844210f86fa00b9e0a223939d009c0ea695849200399da655815a00283ee37880060069262130854201880261ff886205e402703a9c5600191f670f83ea0af90c63f081d20e5826a3a18e91003c0ea124800a003986e00980326fe842a0dc403303a800a003986e009849201591e603a800600281761d8986e1469b6203080326558cb600d862219e868e6f29c56367815e14b903e7618472210884670f87fe55d9a8500dc0ea32c800a344986e1469b62030995601a80666f28d9e05786520168035019c70e164405b001879d00dc0ea32d8d125ac9a561469b620f8800601687fe6a1804e00d9bde1ee84121e3405b03a9bca70f890a23482be14d9256692405703a800e61b800a009995601a84920019c7a12a9b621a1904a59c86b203d9bca3279c5670f890a23483e6367815e7b7865a4d385364959a5603e804347a903d009c0ea12480060099bfa005c59a0058761009c0ea029849212e84a271e9b6234496fe0389e0a15a96b20d0400f03a849200283ee00180ce026814a00381660c9801e6fe804271e8b2a03a800a124800e0079bfa05983ee0c980420099c79010c0ea00184920269ebe0cb80ce0528c461299b621ac9efa51688762b28bfd009c00a001809a7af80ce0528c462c39635007c1761038599003c4920028006003802600780ea655800a0038026124800605d87621649bca0579c6a6d89e124119dc203a9caa695807a0999dd1009c0ea6558006124809a7af80ce0528c466fe837206a832e0099b621299c7a2c7848a71740271a78021003c0ea6558006124800a0269ebe033814a3118b2a2c29c7a0039bfa0dc84a66d888766ee400f03a8492002800605d87621649bca057800e007c68659c847a77d400f03a800a124800605d87621649bca033809a0528b167178ad66d89e1248a9caa40f9c8a45e9a55002c0ea6bf800a003801e124802661b80ce010854a019835d010c0ea1248e4e71e849e01f402703a84b612b849a015401f03a801e152805a6fe844a002800602180266d8883e010832615a986e02884b209b97ea4b3404320f945a1e89fe2447402703a8026010808a) (ReplayFast.packedGroup 6 0x6d69b4e0159b5100fc00201b80a603883ca02d8082104400301b80a603883ca02d8a0e5478002011803e01880420338f5601788965428f8647590aa462405f01b80a603883ca02d803e01080ce283951e00080461c4830e034403f01b80a603883ca02d803e286950900fd54201b80a603883ca02d8a0e547833208180de260809a2928d5e0b392c206980ce3b3803e0cf81ba085900e02e403f0d58332081805e08381222b4868200f409b01b800201180a603883ca02d8a0e547833203780120268796033409b108806d004c842026400301b80a603883ca02d8a0e54783320818c4222888ae54280d2028876a030814202782ca000802a14a9d1600440c301b80a603883ca02d8a0e22b80a203488a2542951e01880420338f563e188f24768c5a2508c5e06e82162eb80b9029c0a602d92a201b40a70cc80a603180c263a94e5031c06e037807a40d804e3fc8d5a54280d23d295520b49605030c06e547898631380ba55080ce1478f561fe8459029cc4e02e954201b8cee176841231780ce542897e06e8f561484093005964e2f88061015cf322c1400315680ea000401309b825a004403f0a88ac2038402706680920ca401b0cc83a202882fa0bd80ca037803e0839fe222b88220238055001c0c602880520cc88ae0118c3e02980c25fa887e35e83a26b59efa006845201f820e0bc80061e4802503ec0d6038c7c6038401f114801d03dc3b601d400b00285e903cc00a1fc40ef00281ed03ac00a0e340e70028719038c00a4e740df0028869035c00a4d440d30028815033c00a12f40cb0028789031c00a2a540c30028a7102fc00a29640bb00286f502dc00a16f40b3002936d02bc00a24d40ab0028999029c00a5f740a30028125027c00a3bd409b00288b9023c00a1d7408b002974d021c00a5e640830028a2901fc00a5b640673fc8061016c00a04e8a05010c00a01e952a002807a0188042016939e01994364e04067002807a5b68062010805a4e78f4a35a81ee3de974e5e683ce619944e3108332317811e22b87ae0118d8e1cf405b0028c4e22686f65e696da0c68dee0804043002807a0188d6a07b8042020944e310807e5d3805a31392da22b86f65b680463639ece26a8dee1149b961e99b99016c00a01e8082513807e5d381ee018939e01686f60ec88565b68196019405b30c8abe22b80464629d5e0164083002806201e979a0f3939e31386f623b97a501ecf5a01e805204f407f287841101ec00a01495523b28042260806230c88ce01f812620e91a246c8a2643c80824bb83da4f680861bd83b2539807a550408703f8065020c00a0188eca31386f60df8abe7d3861d01fc04201880523b2898220e91ba2528a521c782b622692ed01ececa35a896222b8bfa3218045010c07e01e805233b80422fd407f01e8052547407b002807a4e780425dd407b01a8a16104807301c8077002944d01cc3ce01bc00a54a406b0029775010c00a33b8a1656c8042313903a17683d20ea96ae07a819e4678892372830210788c5019c8ae01140634cd800a5e5405b35c8bbe2be4047002804652b404f4b680f1011c052591401b0e1801900ec00a117401b0e298c5002c00a0398045002c57a201803a01388aa039800a006881e016400b00e8062201857a006800a039804e23782c222a83bd018c666006856620185a217486260ce8a5e0c5804e22a857a06f84260ea882e202405b03a83f9015c0ea0d2404b03a877d010c0ea7e4403703a9c9100cc0ea70e402f03a9c3500ac0ea617402703a8539008c0ea6fa401f03a9b45004c0ea64b400f03a9c45002c0ea0e7858d001c33e1a39459000c0020018176002939d000c0ea05d800e03a800605d800a0009c860048f5a4e7401715e8f61004cc8e723400f71580ea0018a426fe800e15b875e124850a14184d613b9c7a61b9b626bf8d3a03080724498cea40096be789899211a400f03a8a426fe800a0009c8618886961a2867e6769b626f2839a031816200381d23f18fc27619dda0649e92322898211c400f03a8002721800618499da15b867e6f2868a6d88762124800a5c38d3a1519c79002c0ea0029bfa00480ea00380166b599d9005c0ea002824e6fe400f03a800e0029bfa0009c86655837208e8cf2676401309b986d003c0ea00282766fe400b05d80ea002800e61b400b03a800a0969955003c0ea00399da0028002721801233c822213c835d004c0ea00299560999c69003c0ea0028236655400b03a8006002800e67682421cc986d003c0ea0028002721872e71a82721b5986d002c0ea0029b620009c86003986e0049c6a09499da1a58006141875d004c0ea1669afe0009c863c99bca0018012676850600587d25da9c5e0128dc5005c0ea2ca8b1671e8df2717401303386962e09841003c0ea0009c8600182720909c6a67686962e09411002c0ea0009c86001920661b8176002885a0038242676400f03a8d5659d8c360d7400b03a8002721920649d986d000c0ea))))) (q (ReplayFast.packedGroup 5 0x388006000805200e80ce3b180b2104808625f81ca017400b0018016000805200e80ce002807e37a800e02d8c4e3fc80ba38480620218ed27ef838600d400f01487e203d400b0018002014803a00280ba31380ad001c0020148006038800e010801e000805200380620218bb601080b630c80060388ed20ed80761f88f8202e80be3888201003c0060388bce30f800201480ee03780860068c4e3fc889a40d804e02e8f4a01f808a01d8ed23198ba237b8eca0c78c3a2f5805a00380122a38aba49e967a4448d624698ac5006c0020148006038801a007cf4a02b401b0018ff203840070008052035800201480ee00180260224007010822e000884200c8cee007801a001401f210804230f800201480ee03783320b388ae4b080460399ece023801e01f4023000805201f8022000803a033800a03880520228bb200a806a03c83763e191da250802d00cc002014807100bcde6014808643e8bf21e1402b000805200280e20ee80b62838071008c00200e802200a80a20b6402b000805201f800a03880272258071008c002014807e00280e201c8002014800a0388a0e035400b000803a014800a02280020148b5e02b400b000805200880765aa8002014808631080ce3b3803a02d800a569900e45c806206e8aba2f3813a7c982a5008c0ce000802240e83b602d402300e805201a80f20dd8f8647480861658ed1000c0de01b80024f683c60f680b60388c4e02e80225398b5e226903a07e950a033951e02a851e3d59ae61c5855e0188bce0ac80260ab402301b80024f683da03883c602d8c4e02e862200880ce0ad81720058065008c62201b80024f683da03883c602d8c4e02e807a40d8c3e2f3950a3d682b637b954203695520c78eca30e805a2f580122ae83922d091ce46c4013319978a300400f2ce8b363588aba214400301b834e02980e20f280b60cc800253986ee00f80d2015951e028898602080ce01e90362b5809e3d6950a5508eca29482d2054876a0048bba42d90ba012802e00380220d68142289906e3cc81562c1802a07d87ee0c88031020c06e00f80d2015951e02980e200094e61bb830d015c002539806e02980e20f2805602d403f00094e601b80a603883ca02d803e015ccee10480ce25f8056017c09202e405701b80a603883ca02d85da5428cee0338f5600094e6025954100fc89600094e601b951e26180a603886ee0f280b60cc8c42550803e01e88ae0238f5a01191f27b38bba35b8226) (ReplayFast.packedGroup 1 0x8052001800a038800e188802202e80120858c5e01c4013000805200280f9003c00a038800201480d6000805201f800a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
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
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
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
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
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
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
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
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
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
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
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
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  intro h16 h56 h60 h62 h78 h92 h110 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u110 (R u109 (zu 44 1 [45,46] (by decide)) 109) 110)
  have u105 := (R u110 (R u109 (zu 44 1 [45,40] (by decide)) 109) 110)
  have u101 := (R u110 (R u109 (zu 44 1 [45,36] (by decide)) 109) 110)
  have u125 := (R u110 (R u109 (zu 44 1 [45,60] (by decide)) 109) 110)
  have u77 := (R u110 (R u109 (zu 44 1 [45,12] (by decide)) 109) 110)
  have u46 := (R u110 (m.sepC 45 (by decide)) 110)
  have u106 := (R u112 (R u110 (R u109 (zu 45 1 [44,47,41] (by decide)) 109) 110) 112)
  have u102 := (R u112 (R u110 (R u109 (zu 45 1 [44,47,37] (by decide)) 109) 110) 112)
  have u126 := (R u112 (R u110 (R u109 (zu 45 1 [44,47,61] (by decide)) 109) 110) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30955 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z894,(zp true [11,19,35] [] 0 0 (by decide)),Z894,Z894⟩,⟨(R u92 Z1336 92),(zp false [3,6,23] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2225 43),(zp false [23,30,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z161,(zb 38 0 (by decide)),Z161,Z161⟩,⟨Z1031,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨Z1497,(zp false [5,17,63] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk49.1.2.1.1.2.2,(zp false [51,57,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z336,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z336,Z336⟩,⟨Z1140,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1140,Z1140⟩,⟨Z1609,(zp false [6,53,54] [] 0 0 (by decide)),Z1609,Z1609⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨(R (R Z507 u78 78) u106 106),(zp true [7,14,31] [] 0 0 (by decide)),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u56 Z1214 56),(R (zp true [25,26,37] [] 0 0 (by decide)) u102 102),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1866,(zp false [17,29,57] [] 0 0 (by decide)),Z1866,Z1866⟩,(R u60 (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) 60)⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.1,(zb 20 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z932,(zp true [11,28,31] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1360,(zp false [3,18,54] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [24,29,57] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩⟩,⟨⟨Z187,(zb 44 1 (by decide)),Z187,Z187⟩,⟨Z1072,(R (R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u102 102) u126 126),Z1072,Z1072⟩,⟨Z1540,(zp false [5,23,57] [] 0 0 (by decide)),Z1540,Z1540⟩,bk113.2.1.2.1.2.2⟩,⟨⟨(R u16 Z358 16),(R (zp true [21,37] [16] 0 0 (by decide)) u102 102),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1156,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1156,Z1156⟩,⟨(R u16 Z1633 16),(zp false [9,23,54] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u56 (zu 55 0 [54,39,23] (by decide)) 56)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1239,(R (zp true [25,41,62] [] 0 0 (by decide)) u106 106),Z1239,Z1239⟩,⟨Z1888,(zp false [17,57,63] [] 0 0 (by decide)),Z1888,Z1888⟩,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u125 125)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 26 2 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z984,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z984,Z984⟩,⟨Z1398,(zp false [3,33,39] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk49.1.1.1.2.2.1,(zp false [29,51,63] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z267,(zb 55 2 (by decide)),Z267,Z267⟩,⟨Z1102,(zp true [14,21,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1573,(zp false [5,39,63] [] 0 0 (by decide)),Z1573,Z1573⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120)⟩,⟨⟨Z383,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z383,Z383⟩,⟨Z1179,(R (zp true [21,25,37] [] 0 0 (by decide)) u102 102),Z1179,Z1179⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [9,51,54] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u16 Z682 16),(zp true [7,26,31] [] 0 0 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1278,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),Z1278,Z1278⟩,⟨Z2032,(zp false [18,39,51] [] 0 0 (by decide)),Z2032,Z2032⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 31 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1015 u28 28),(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R (R u92 Z1463 92) u124 124),(zp false [5,9,17] [] 0 0 (by decide)),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨bk113.1.2.1.1.1,(zp false [33,51,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z308,(m.conC 1 (by decide)),Z308,Z308⟩,⟨Z1124,(R (zp true [14,28,41] [] 0 0 (by decide)) u106 106),Z1124,Z1124⟩,⟨Z1590,(zp false [6,20,29] [] 0 0 (by decide)),Z1590,Z1590⟩,(R u56 (zu 53 0 [55,37,21] (by decide)) 56)⟩,⟨⟨bk1.2.2.2.1.2.1,(zp true [7,11,14] [] 0 0 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1197,(zp true [22,25,31] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨bk43.1.1.2.2.1.2,(zp false [17,20,30] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,(R u60 bk43.2.2.2.2.1.1 60)⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1307,(R (R (R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u102 102) u106 106) u126 126),Z1307,Z1307⟩,⟨(R u112 Z2080 112),(zp false [20,29,33] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(zb 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z906,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z906,Z906⟩,⟨Z1342,(zp false [3,9,39] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk107.1.2.1.2.2.2,(zp false [23,39,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z165,(zb 38 4 (by decide)),Z165,Z165⟩,⟨(R u92 Z1035 92),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R (R Z1516 u77 77) u125 125),(zp false [5,20,23] [] 0 0 (by decide)),(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,⟨bk113.1.2.1.2.2.1,(zp false [54,57,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z344,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z344,Z344⟩,⟨Z1144,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1144,Z1144⟩,⟨Z1613,(zp false [9,17,29] [] 0 0 (by decide)),Z1613,Z1613⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩,⟨⟨(R (R Z511 u78 78) u106 106),(zp true [7,19,22] [] 0 0 (by decide)),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1218,(R (zp true [25,28,41] [] 0 0 (by decide)) u106 106),Z1218,Z1218⟩,⟨Z1875,(zp false [17,30,63] [] 0 0 (by decide)),Z1875,Z1875⟩,bk45.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 23 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z941,(zp true [11,31,62] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R Z1383 u28 28),(zp false [3,23,30] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk45.1.2.1.2.2.2,(zp false [29,30,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z193,(zb 48 0 (by decide)),Z193,Z193⟩,⟨Z1089,(R (R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u106 106) u126 126),Z1089,Z1089⟩,⟨(R Z1545 u62 62),(zp false [5,29,51] [] 0 0 (by decide)),(R Z1545 u62 62),(R Z1545 u62 62)⟩,bk113.2.1.1.2.1⟩,⟨⟨(R u16 Z362 16),(zp true [22,25] [32] 0 0 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1161,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1161,Z1161⟩,⟨(R Z1647 u28 28),(zp false [9,29,51] [] 0 0 (by decide)),(R Z1647 u28 28),(R Z1647 u28 28)⟩,(R u56 (zu 55 0 [53,63,39] (by decide)) 56)⟩,⟨⟨(R u16 Z576 16),(zp true [7,22,31] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1249 u120 120),(zp true [26,31,62] [] 0 0 (by decide)),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1959,(zp false [18,23,51] [] 0 0 (by decide)),Z1959,Z1959⟩,(R u60 (zu 63 0 [62,59,31] (by decide)) 60)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 28 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z989,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z989,Z989⟩,⟨(R u92 Z1441 92),(zp false [3,39,57] [] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk49.1.1.2.2.2.2,(zp false [29,54,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z272,(zb 57 0 (by decide)),Z272,Z272⟩,⟨Z1106,(zp true [14,22,31] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1577,(zp false [5,53,54] [] 0 0 (by decide)),Z1577,Z1577⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z391,(R (R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u102 102) u126 126),Z391,Z391⟩,⟨Z1183,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1183,Z1183⟩,⟨Z1742,(zp false [9,53,63] [] 0 0 (by decide)),Z1742,Z1742⟩,(R (R (zl 56 1 [57,58,60,40,24] (by decide)) u105 105) u125 125)⟩,⟨⟨(R Z696 u46 46),(R (zp true [7,28,37] [] 0 0 (by decide)) u102 102),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1283,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),Z1283,Z1283⟩,⟨(R Z2047 u111 111),(zp false [18,51,53] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 33 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1019,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1467,(zp false [5,9,33] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk113.1.2.1.1.2.1,(zp false [33,54,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z321,(zb 62 1 (by decide)),Z321,Z321⟩,⟨Z1128,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1128,Z1128⟩,⟨Z1594,(zp false [6,23,63] [] 0 0 (by decide)),Z1594,Z1594⟩,(R (R (zl 53 1 [52,55,49,37,21] (by decide)) u102 102) u120 120)⟩,⟨⟨Z459,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z459,Z459⟩,⟨Z1201,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1201,Z1201⟩,⟨bk107.1.1.2.2.1.1,(zp false [17,23,29] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u16 Z789 16),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1315,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1315,Z1315⟩,⟨(R (R Z2098 u102 102) u120 120),(zp false [20,29,63] [] 0 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,(zb 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 18 2 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z921,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z921,Z921⟩,⟨(R u92 Z1347 92),(zp false [3,17,29] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2242,(zp false [23,51,63] [] 0 0 (by decide)),Z2242,Z2242⟩⟩,⟨⟨Z176,(zb 41 3 (by decide)),Z176,Z176⟩,⟨Z1056,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1056,Z1056⟩,⟨Z1520,(zp false [5,20,51] [] 0 0 (by decide)),Z1520,Z1520⟩,bk113.2.1.1.1.1⟩,⟨⟨Z349,(R (R (R (zp true [13,61] [32] 0 0 (by decide)) u62 62) u78 78) u126 126),Z349,Z349⟩,⟨Z1148,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1148,Z1148⟩,⟨Z1618,(zp false [9,18,23] [] 0 0 (by decide)),Z1618,Z1618⟩,(R u56 (zu 55 0 [54,53,63] (by decide)) 56)⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [7,19,35] [] 0 0 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1222,(R (zp true [25,35,37] [] 0 0 (by decide)) u102 102),Z1222,Z1222⟩,⟨Z1880,(zp false [17,39,54] [] 0 0 (by decide)),Z1880,Z1880⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 24 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z957,(R (zp true [11,38,41] [] 0 0 (by decide)) u106 106),Z957,Z957⟩,⟨(R u92 Z1388 92),(zp false [3,24,39] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R u45 Z2312 45) u46 46),(zp false [29,33,63] [] 0 0 (by decide)),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 48 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1094,(zp true [14,19,31] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1556,(zp false [5,30,53] [] 0 0 (by decide)),Z1556,Z1556⟩,(m.sepC 51 (by decide))⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1165,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1165,Z1165⟩,⟨(R u92 Z1658 92),(zp false [9,29,63] [] 0 0 (by decide)),(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R u56 (zu 55 0 [51,39,23] (by decide)) 56)⟩,⟨⟨(R u92 Z605 92),(zp true [7,25,26] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1253 u120 120),(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1996,(zp false [18,29,53] [] 0 0 (by decide)),Z1996,Z1996⟩,(R (R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 29 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z995,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R u92 Z1447 92),(zp false [3,53,54] [] 0 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk113.1.1.1.2.2.1,(zp false [30,39,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 59 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1110,(zp true [14,25,31] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1581,(zp false [6,9,57] [] 0 0 (by decide)),Z1581,Z1581⟩,bk49.2.1.2.2.1⟩,⟨⟨(R Z400 u80 80),(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1187,(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),Z1187,Z1187⟩,⟨Z1756,(zp false [17,18,23] [] 0 0 (by decide)),Z1756,Z1756⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62)⟩,⟨⟨(R (R (R Z772 u77 77) u80 80) u111 111),(zp true [7,31,62] [] 0 0 (by decide)),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨Z1292,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1292,Z1292⟩,⟨(R u56 Z2052 56),(zp false [18,57,63] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 34 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u92 Z1023 92),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u106 106),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1475,(zp false [5,9,63] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk49.1.2.2.1.1,(zp false [39,53,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z325,(zb 62 5 (by decide)),Z325,Z325⟩,⟨Z1132,(zp true [14,31,62] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1601,(zp false [6,39,51] [] 0 0 (by decide)),Z1601,Z1601⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z475,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨Z1206,(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1206,Z1206⟩,⟨Z1849,(zp false [17,23,53] [] 0 0 (by decide)),Z1849,Z1849⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,14,19] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1325,(zp false [9,63] [46] 0 0 (by decide)),Z1325,Z1325⟩,⟨(R Z2177 u46 46),(zp false [20,51,63] [] 0 0 (by decide)),(R Z2177 u46 46),(R Z2177 u46 46)⟩,(zb 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 19 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z926,(zp true [11,26,31] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1351,(zp false [3,17,63] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨(R u60 bk43.2.1.1.2.2.2 60),(zp false [24,29,30] [] 0 0 (by decide)),(R u60 bk43.2.1.1.2.2.2 60),(R u60 bk43.2.1.1.2.2.2 60)⟩⟩,⟨⟨Z182,(zb 42 1 (by decide)),Z182,Z182⟩,⟨Z1067,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z1067,Z1067⟩,⟨Z1527,(zp false [5,23,33] [] 0 0 (by decide)),Z1527,Z1527⟩,(m.sepC 50 (by decide))⟩,⟨⟨Z354,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z354,Z354⟩,⟨Z1152,(zp true [19,28,35] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1625,(zp false [9,23,29] [] 0 0 (by decide)),Z1625,Z1625⟩,(R u56 (zu 55 0 [54,51,39] (by decide)) 56)⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,21,22] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1232,(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1232,Z1232⟩,⟨Z1884,(zp false [17,51,63] [] 0 0 (by decide)),Z1884,Z1884⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 25 4 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z962,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z962,Z962⟩,⟨(R u92 Z1393 92),(zp false [3,29,57] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u112 (R u110 Z2475 110) 112),(zp false [29,39,57] [] 0 0 (by decide)),(R u112 (R u110 Z2475 110) 112),(R u112 (R u110 Z2475 110) 112)⟩⟩,⟨⟨Z247,(zb 53 5 (by decide)),Z247,Z247⟩,⟨Z1098,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1098,Z1098⟩,⟨(R (R Z1569 u78 78) u126 126),(zp false [5,33,63] [] 0 0 (by decide)),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,(R u56 (zu 51 0 [55,35,19] (by decide)) 56)⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1175,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1175,Z1175⟩,⟨Z1666,(zp false [9,33,57] [] 0 0 (by decide)),Z1666,Z1666⟩,(R u56 (zl 55 0 [54,53,63,39,23] (by decide)) 56)⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,25,38] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1260,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1260,Z1260⟩,⟨Z2020,(zp false [18,30,57] [] 0 0 (by decide)),Z2020,Z2020⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1002,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨(R u92 Z1456 92),(zp false [5,6,29] [] 0 0 (by decide)),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk113.1.1.2.1.2.2,(zp false [30,57,63] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zb 59 3 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1114,(zp true [14,26,28] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1585,(zp false [6,17,53] [] 0 0 (by decide)),Z1585,Z1585⟩,(R (R (zl 52 1 [53,54,60,36,20] (by decide)) u101 101) u125 125)⟩,⟨⟨(R Z404 u80 80),(R (zp true [41,62] [32] 0 1 (by decide)) u106 106),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1191,(R (R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u106 106) u126 126),Z1191,Z1191⟩,⟨(R Z1781 u106 106),(zp false [17,18,54] [] 0 0 (by decide)),(R Z1781 u106 106),(R Z1781 u106 106)⟩,(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u106 106) u124 124)⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z1302,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1302,Z1302⟩,⟨(R u56 Z2059 56),(zp false [20,23,53] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 35 3 (by decide)),Z139,Z139⟩,⟨Z1027,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1027,Z1027⟩,⟨Z1489,(zp false [5,17,33] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk49.1.2.2.1.2.2,(zp false [51,53,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z331,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z331,Z331⟩,⟨Z1136,(R (R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u106 106) u126 126),Z1136,Z1136⟩,⟨Z1605,(zp false [6,39,63] [] 0 0 (by decide)),Z1605,Z1605⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z484,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z484,Z484⟩,⟨(R u56 Z1210 56),(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u106 106) u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1858,(zp false [17,29,30] [] 0 0 (by decide)),Z1858,Z1858⟩,(R u60 (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) 60)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1330 u28 28),(zp false [3,5,23] [] 0 0 (by decide)),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.1.2.2.1.2.1,(zp false [23,29,39] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zb 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z898,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z898,Z898⟩,⟨(R u92 Z1337 92),(zp false [3,6,29] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [23,30,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z162,(zb 38 1 (by decide)),Z162,Z162⟩,⟨(R u92 Z1032 92),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1503,(zp false [5,18,29] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk113.1.2.2.1.1,(zp false [53,54,57] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z340,(zp true [11,62] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1141,(zp true [19,22,25] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨Z1610,(zp false [6,53,63] [] 0 0 (by decide)),Z1610,Z1610⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨(R (R Z508 u78 78) u106 106),(zp true [7,14,35] [] 0 0 (by decide)),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1215,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1215,Z1215⟩,⟨Z1869,(zp false [17,29,63] [] 0 0 (by decide)),Z1869,Z1869⟩,bk45.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z933,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z933,Z933⟩,⟨Z1371,(zp false [3,20,39] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.2.1.1.2.2.1,(zp false [24,29,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z188,(zb 44 4 (by decide)),Z188,Z188⟩,⟨Z1076,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1076,Z1076⟩,⟨(R Z1541 u62 62),(zp false [5,29,30] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,bk113.2.1.2.2.1⟩,⟨⟨Z359,(R (zp true [21,37] [16] 1 0 (by decide)) u102 102),Z359,Z359⟩,⟨Z1158,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1158,Z1158⟩,⟨(R u16 Z1639 16),(zp false [9,23,57] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u56 (zu 55 0 [53,51,63] (by decide)) 56)⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [7,21,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1241,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1241,Z1241⟩,⟨Z1889,(zp false [18,23,29] [] 0 0 (by decide)),Z1889,Z1889⟩,(R (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) u125 125)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 26 3 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z985,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨Z1401,(zp false [3,39,51] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk49.1.1.1.1.2.1,(zp false [29,53,54] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z268,(zb 55 3 (by decide)),Z268,Z268⟩,⟨Z1103,(zp true [14,22,25] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1574,(zp false [5,51,53] [] 0 0 (by decide)),Z1574,Z1574⟩,(R (zl 51 1 [50,49,59,35,19] (by decide)) u124 124)⟩,⟨⟨Z385,(zp true [31,62] [32] 0 1 (by decide)),Z385,Z385⟩,⟨Z1180,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1180,Z1180⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [9,51,63] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1279,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1279,Z1279⟩,⟨(R (R Z2043 u101 101) u111 111),(zp false [18,39,53] [] 0 0 (by decide)),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 31 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1016,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨(R (R u92 Z1464 92) u124 124),(zp false [5,9,18] [] 0 0 (by decide)),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨bk113.1.1.2.2.2.2,(zp false [33,51,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z309,(m.conC 7 (by decide)),Z309,Z309⟩,⟨Z1125,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1125,Z1125⟩,⟨Z1591,(zp false [6,20,53] [] 0 0 (by decide)),Z1591,Z1591⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u62 62)⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [7,11,19] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1198,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1198,Z1198⟩,⟨Z1807,(zp false [17,20,51] [] 0 0 (by decide)),Z1807,Z1807⟩,(R u60 bk43.2.2.2.2.1.2 60)⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1312,(R (R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1312,Z1312⟩,⟨Z2082,(zp false [20,29,51] [] 0 0 (by decide)),Z2082,Z2082⟩,(zb 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z907,(zp true [11,22,25] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R u92 Z1344 92),(zp false [3,9,63] [] 0 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z166,(zb 41 0 (by decide)),Z166,Z166⟩,⟨Z1038,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),Z1038,Z1038⟩,⟨(R (R Z1517 u77 77) u125 125),(zp false [5,20,29] [] 0 0 (by decide)),(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,bk113.1.2.2.2.2.1⟩,⟨⟨Z346,(R (R (zp true [13,41] [32] 0 1 (by decide)) u78 78) u106 106),Z346,Z346⟩,⟨Z1145,(zp true [19,25,28] [] 0 0 (by decide)),Z1145,Z1145⟩,⟨Z1614,(zp false [9,17,33] [] 0 0 (by decide)),Z1614,Z1614⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩,⟨⟨Z512,(zp true [7,19,25] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u56 Z1219 56),(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1876,(zp false [17,33,39] [] 0 0 (by decide)),Z1876,Z1876⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z945,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z945,Z945⟩,⟨(R Z1384 u28 28),(zp false [3,23,39] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk45.1.2.1.2.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z194,(zb 48 1 (by decide)),Z194,Z194⟩,⟨Z1090,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1090,Z1090⟩,⟨Z1546,(zp false [5,29,53] [] 0 0 (by decide)),Z1546,Z1546⟩,bk113.2.1.1.1.2.2⟩,⟨⟨Z363,(zp true [22,28] [32] 0 0 (by decide)),Z363,Z363⟩,⟨Z1162,(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1162,Z1162⟩,⟨(R u92 Z1652 92),(zp false [9,29,53] [] 0 0 (by decide)),(R u92 Z1652 92),(R u92 Z1652 92)⟩,(R u56 (zu 55 0 [53,63,23] (by decide)) 56)⟩,⟨⟨(R Z589 u28 28),(zp true [7,22,38] [] 0 0 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1250 u120 120),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1962,(zp false [18,23,57] [] 0 0 (by decide)),Z1962,Z1962⟩,(R u56 (zu 63 0 [62,55,31] (by decide)) 56)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 29 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z990,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨(R u92 Z1442 92),(zp false [3,39,63] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk49.1.1.2.2.2.1,(zp false [29,57,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z273,(zb 57 3 (by decide)),Z273,Z273⟩,⟨Z1107,(R (zp true [14,22,41] [] 0 0 (by decide)) u106 106),Z1107,Z1107⟩,⟨Z1578,(zp false [5,53,57] [] 0 0 (by decide)),Z1578,Z1578⟩,bk49.2.2.1.1.2.2⟩,⟨⟨Z392,(R (R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u102 102) u126 126),Z392,Z392⟩,⟨Z1184,(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),Z1184,Z1184⟩,⟨Z1749,(zp false [9,54,57] [] 0 0 (by decide)),Z1749,Z1749⟩,(R u60 (zu 57 0 [56,59,41] (by decide)) 60)⟩,⟨⟨Z724,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨Z1284,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1284,Z1284⟩,⟨(R (R Z2048 u101 101) u111 111),(zp false [18,51,54] [] 0 0 (by decide)),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 33 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u92 Z1020 92),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1468,(zp false [5,9,51] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨(R u113 Z2521 113),(zp false [39,51,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z322,(zb 62 2 (by decide)),Z322,Z322⟩,⟨Z1129,(zp true [14,31,38] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z1596,(zp false [6,29,39] [] 0 0 (by decide)),Z1596,Z1596⟩,(R (R (R (zl 53 1 [52,55,61,37,21] (by decide)) u102 102) u120 120) u126 126)⟩,⟨⟨Z465,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z465,Z465⟩,⟨Z1202,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1202,Z1202⟩,⟨Z1837,(zp false [17,23,30] [] 0 0 (by decide)),Z1837,Z1837⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u16 Z791 16),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1316,(R (R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u106 106) u126 126),Z1316,Z1316⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,30,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zb 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 18 3 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z922,(zp true [11,25,31] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R u92 Z1348 92),(zp false [3,17,39] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z178,(zb 41 4 (by decide)),Z178,Z178⟩,⟨Z1063,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨Z1521,(zp false [5,20,53] [] 0 0 (by decide)),Z1521,Z1521⟩,bk113.1.2.2.2.2.2⟩,⟨⟨Z350,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z350,Z350⟩,⟨Z1149,(R (zp true [19,26,41] [] 0 0 (by decide)) u106 106),Z1149,Z1149⟩,⟨Z1619,(zp false [9,18,29] [] 0 0 (by decide)),Z1619,Z1619⟩,(R u56 (zu 55 0 [54,53,39] (by decide)) 56)⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,19,38] [] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1228,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1228,Z1228⟩,⟨Z1881,(zp false [17,39,63] [] 0 0 (by decide)),Z1881,Z1881⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z35,(zb 24 3 (by decide)),Z35,Z35⟩,⟨Z958,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z958,Z958⟩,⟨(R u92 Z1389 92),(zp false [3,29,39] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [29,39,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 48 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1095,(zp true [14,19,35] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨(R Z1566 u78 78),(zp false [5,30,63] [] 0 0 (by decide)),(R Z1566 u78 78),(R Z1566 u78 78)⟩,(R u60 (R u56 (zu 51 0 [50,55,59] (by decide)) 56) 60)⟩,⟨⟨(R u16 Z368 16),(zp true [22,62] [32] 0 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1166,(zp true [21,22,25] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1660,(zp false [9,30,54] [] 0 0 (by decide)),Z1660,Z1660⟩,(R u56 (zu 55 0 [63,39,23] (by decide)) 56)⟩,⟨⟨(R u92 Z607 92),(zp true [7,25,28] [] 0 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1254,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1254,Z1254⟩,⟨Z2006,(zp false [18,29,57] [] 0 0 (by decide)),Z2006,Z2006⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 30 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z996,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨(R u92 Z1450 92),(zp false [3,57,63] [] 0 0 (by decide)),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk113.1.1.1.2.2.2,(zp false [30,51,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zb 59 1 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1111,(R (zp true [14,25,37] [] 0 0 (by decide)) u102 102),Z1111,Z1111⟩,⟨Z1582,(zp false [6,17,20] [] 0 0 (by decide)),Z1582,Z1582⟩,bk113.2.2.1.2.1⟩,⟨⟨(R Z401 u80 80),(R (R (R (zp true [41,61] [16] 0 0 (by decide)) u62 62) u106 106) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1188,(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1188,Z1188⟩,⟨(R (R Z1778 u102 102) u106 106),(zp false [17,18,29] [] 0 0 (by decide)),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,(R (R (R (zl 57 1 [56,59,61,49,41] (by decide)) u106 106) u124 124) u126 126)⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨Z1293,(R (R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u106 106) u126 126),Z1293,Z1293⟩,⟨Z2053,(zp false [20,23,29] [] 0 0 (by decide)),Z2053,Z2053⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 35 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u92 Z1024 92),(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1477,(zp false [5,17,20] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk49.1.2.1.2.2.1,(zp false [39,53,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z326,(zp true [7,19] [16] 1 0 (by decide)),Z326,Z326⟩,⟨Z1133,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1133,Z1133⟩,⟨Z1602,(zp false [6,39,53] [] 0 0 (by decide)),Z1602,Z1602⟩,(R u56 (zu 54 0 [55,62,38] (by decide)) 56)⟩,⟨⟨Z478,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z478,Z478⟩,⟨Z1207,(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),Z1207,Z1207⟩,⟨Z1850,(zp false [17,24,29] [] 0 0 (by decide)),Z1850,Z1850⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,14,22] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1326,(zp false [30,51] [40] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R Z2178 u46 46),(zp false [20,53,63] [] 0 0 (by decide)),(R Z2178 u46 46),(R Z2178 u46 46)⟩,(zb 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 20 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z929,(R (zp true [11,26,41] [] 0 0 (by decide)) u106 106),Z929,Z929⟩,⟨Z1352,(zp false [3,18,23] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨bk43.2.1.1.2.2.1,(zp false [24,29,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z184,(zb 42 2 (by decide)),Z184,Z184⟩,⟨Z1068,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1068,Z1068⟩,⟨Z1531,(zp false [5,23,39] [] 0 0 (by decide)),Z1531,Z1531⟩,bk49.2.1.2.1.2.1⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1153,(R (zp true [19,28,41] [] 0 0 (by decide)) u106 106),Z1153,Z1153⟩,⟨Z1627,(zp false [9,23,30] [] 0 0 (by decide)),Z1627,Z1627⟩,(R u56 (zu 55 0 [54,51,23] (by decide)) 56)⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,21,26] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1233,(R (zp true [25,38,41] [] 0 0 (by decide)) u106 106),Z1233,Z1233⟩,⟨Z1885,(zp false [17,53,54] [] 0 0 (by decide)),Z1885,Z1885⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 25 5 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z968,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z968,Z968⟩,⟨(R u92 Z1394 92),(zp false [3,29,63] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(zp false [29,39,63] [] 0 0 (by decide)),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z261,(zb 54 1 (by decide)),Z261,Z261⟩,⟨Z1099,(zp true [14,21,22] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R (R Z1570 u78 78) u126 126),(zp false [5,39,51] [] 0 0 (by decide)),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u60 (zu 51 0 [59,35,19] (by decide)) 60)⟩,⟨⟨(R u16 Z373 16),(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1176,(zp true [21,22,62] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨(R u92 Z1669 92),(zp false [9,33,63] [] 0 0 (by decide)),(R u92 Z1669 92),(R u92 Z1669 92)⟩,(R u56 (zl 55 0 [54,51,63,39,23] (by decide)) 56)⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1261,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1261,Z1261⟩,⟨Z2021,(zp false [18,30,63] [] 0 0 (by decide)),Z2021,Z2021⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 31 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1005,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨(R u92 Z1460 92),(zp false [5,6,39] [] 0 0 (by decide)),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨bk113.1.1.2.2.1,(zp false [33,39,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zb 59 4 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1115,(zp true [14,26,31] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1587,(zp false [6,17,54] [] 0 0 (by decide)),Z1587,Z1587⟩,(R u56 (zu 53 0 [52,55,37] (by decide)) 56)⟩,⟨⟨(R Z405 u80 80),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1192,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1192,Z1192⟩,⟨(R (R Z1782 u102 102) u106 106),(zp false [17,18,63] [] 0 0 (by decide)),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u106 106) u126 126)⟩,⟨⟨(R u16 Z778 16),(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1304,(R (R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u106 106) u126 126),Z1304,Z1304⟩,⟨(R u56 Z2061 56),(zp false [20,23,63] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(zb 5 3 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 37 0 (by decide)),Z141,Z141⟩,⟨Z1028,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u102 102),Z1028,Z1028⟩,⟨Z1490,(zp false [5,17,39] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk49.1.2.2.1.2.1,(zp false [51,53,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z332,(R (R (zp true [7,61] [32] 0 0 (by decide)) u62 62) u126 126),Z332,Z332⟩,⟨Z1137,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1137,Z1137⟩,⟨Z1606,(zp false [6,51,53] [] 0 0 (by decide)),Z1606,Z1606⟩,(zl 54 0 [52,50,62,38,22] (by decide))⟩,⟨⟨Z488,(zp true [7,14,19] [] 0 0 (by decide)),Z488,Z488⟩,⟨(R u56 Z1211 56),(R (zp true [22,41,62] [] 0 0 (by decide)) u106 106),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1859,(zp false [17,29,39] [] 0 0 (by decide)),Z1859,Z1859⟩,(R u60 (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) 60)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1333 u28 28),(zp false [3,5,29] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk43.1.2.1.2.2.2,(zp false [23,29,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zb 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 17 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z904,(zp true [11,19,62] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1338,(zp false [3,6,39] [] 0 0 (by decide)),Z1338,Z1338⟩,⟨bk107.2.1.1.1.1,(zp false [23,33,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z163,(zb 38 2 (by decide)),Z163,Z163⟩,⟨(R u92 Z1033 92),(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1514 u125 125),(zp false [5,18,39] [] 0 0 (by decide)),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨bk113.1.2.2.1.2.1,(zp false [53,54,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z341,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z341,Z341⟩,⟨Z1142,(zp true [19,22,31] [] 0 0 (by decide)),Z1142,Z1142⟩,⟨Z1611,(zp false [6,57,63] [] 0 0 (by decide)),Z1611,Z1611⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩,⟨⟨(R Z509 u106 106),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u56 Z1216 56),(zp true [25,26,62] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1870,(zp false [17,30,39] [] 0 0 (by decide)),Z1870,Z1870⟩,bk45.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 20 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z934,(R (zp true [11,31,41] [] 0 0 (by decide)) u106 106),Z934,Z934⟩,⟨(R Z1381 u28 28),(zp false [3,20,51] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk45.1.2.2.1.1,(zp false [24,30,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z190,(m.conC 4 (by decide)),Z190,Z190⟩,⟨Z1077,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1077,Z1077⟩,⟨(R Z1543 u62 62),(zp false [5,29,33] [] 0 0 (by decide)),(R Z1543 u62 62),(R Z1543 u62 62)⟩,bk113.2.1.2.1.2.1⟩,⟨⟨Z360,(R (zp true [21,37] [32] 0 0 (by decide)) u102 102),Z360,Z360⟩,⟨Z1159,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1159,Z1159⟩,⟨(R u16 Z1641 16),(zp false [9,24,29] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,22,25] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1244,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1244,Z1244⟩,⟨bk45.1.1.2.2.1,(zp false [18,23,30] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(m.sepC 63 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 26 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z986,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z986,Z986⟩,⟨Z1412,(zp false [3,39,53] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk49.1.1.2.1.2.1,(zp false [29,53,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z269,(m.conC 9 (by decide)),Z269,Z269⟩,⟨Z1104,(zp true [14,22,26] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1575,(zp false [5,51,54] [] 0 0 (by decide)),Z1575,Z1575⟩,(R (R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120) u124 124)⟩,⟨⟨Z386,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z386,Z386⟩,⟨Z1181,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),Z1181,Z1181⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [9,53,54] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u16 Z685 16),(zp true [7,26,62] [] 0 0 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1280,(R (R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u106 106) u126 126),Z1280,Z1280⟩,⟨(R (R Z2044 u101 101) u111 111),(zp false [18,39,54] [] 0 0 (by decide)),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(m.conC 11 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R u92 Z1017 92),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R u92 Z1465 92) u124 124),(zp false [5,9,23] [] 0 0 (by decide)),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨bk113.1.1.2.2.2.1,(zp false [33,51,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z310,(zb 62 0 (by decide)),Z310,Z310⟩,⟨Z1126,(zp true [14,28,62] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1592,(zp false [6,23,29] [] 0 0 (by decide)),Z1592,Z1592⟩,(R (R (R (zl 53 1 [52,55,49,61,37] (by decide)) u102 102) u120 120) u126 126)⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [7,11,31] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1199,(zp true [22,26,28] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(R u60 bk43.2.2.2.1.2.1 60)⟩,⟨⟨(R u16 Z785 16),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1313,(R (R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u106 106) u126 126),Z1313,Z1313⟩,⟨(R u112 Z2084 112),(zp false [20,29,53] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,(zb 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 18 0 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z908,(zp true [11,22,26] [] 0 0 (by decide)),Z908,Z908⟩,⟨(R u92 Z1345 92),(zp false [3,17,18] [] 0 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [23,51,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z167,(zb 41 1 (by decide)),Z167,Z167⟩,⟨Z1042,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨(R (R Z1518 u77 77) u125 125),(zp false [5,20,30] [] 0 0 (by decide)),(R (R Z1518 u77 77) u125 125),(R (R Z1518 u77 77) u125 125)⟩,bk113.1.2.2.2.1⟩,⟨⟨Z347,(R (R (R (zp true [13,61] [16] 0 0 (by decide)) u62 62) u78 78) u126 126),Z347,Z347⟩,⟨Z1146,(zp true [19,25,31] [] 0 0 (by decide)),Z1146,Z1146⟩,⟨Z1615,(zp false [9,17,51] [] 0 0 (by decide)),Z1615,Z1615⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(zp true [7,19,26] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u56 Z1220 56),(zp true [25,31,38] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1877,(zp false [17,39,51] [] 0 0 (by decide)),Z1877,Z1877⟩,(zu 62 0 [63,54,30] (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 24 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z953,(zp true [11,35,62] [] 0 0 (by decide)),Z953,Z953⟩,⟨(R Z1385 u28 28),(zp false [3,23,51] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk45.1.2.1.2.1,(zp false [29,30,63] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 48 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1091,(zp true [14,19,25] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1547,(zp false [5,29,57] [] 0 0 (by decide)),Z1547,Z1547⟩,bk113.2.1.1.2.2.2⟩,⟨⟨(R u16 Z364 16),(zp true [22,31] [32] 0 0 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1163,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1163,Z1163⟩,⟨Z1653,(zp false [9,29,54] [] 0 0 (by decide)),Z1653,Z1653⟩,(R u56 (zu 55 0 [51,63,39] (by decide)) 56)⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1251 u120 120),(zp true [26,35,62] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z1964 u46 46),(zp false [18,23,63] [] 0 0 (by decide)),(R Z1964 u46 46),(R Z1964 u46 46)⟩,(R u60 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 60)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 29 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z992,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨(R u92 Z1444 92),(zp false [3,51,53] [] 0 0 (by decide)),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u49 Z2505 49),(zp false [30,39,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z276,(zb 57 4 (by decide)),Z276,Z276⟩,⟨Z1108,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1108,Z1108⟩,⟨Z1579,(zp false [5,53,63] [] 0 0 (by decide)),Z1579,Z1579⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z395,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z395,Z395⟩,⟨Z1185,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1185,Z1185⟩,⟨Z1754,(zp false [9,54,63] [] 0 0 (by decide)),Z1754,Z1754⟩,(R u60 (zu 57 0 [59,49,41] (by decide)) 60)⟩,⟨⟨(R u16 Z732 16),(zp true [7,28,62] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1286,(R (R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1286,Z1286⟩,⟨Z2049,(zp false [18,51,63] [] 0 0 (by decide)),Z2049,Z2049⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 33 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1021,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u102 102),Z1021,Z1021⟩,⟨Z1471,(zp false [5,9,53] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨Z2522,(zp false [39,51,54] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z323,(zb 62 3 (by decide)),Z323,Z323⟩,⟨Z1130,(R (zp true [14,31,41] [] 0 0 (by decide)) u106 106),Z1130,Z1130⟩,⟨Z1599,(zp false [6,29,53] [] 0 0 (by decide)),Z1599,Z1599⟩,(R (R (zl 53 1 [52,49,61,37,21] (by decide)) u102 102) u126 126)⟩,⟨⟨Z471,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z471,Z471⟩,⟨Z1204,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1204,Z1204⟩,⟨Z1841,(zp false [17,23,39] [] 0 0 (by decide)),Z1841,Z1841⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R u16 Z794 16),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1317,(zp false [3,39] [40] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2175,(zp false [20,51,53] [] 0 0 (by decide)),Z2175,Z2175⟩,(zb 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 4 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z924,Z924⟩,⟨(R u92 Z1349 92),(zp false [3,17,51] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u60 bk43.2.1.2.2.1.1 60),(zp false [23,54,63] [] 0 0 (by decide)),(R u60 bk43.2.1.2.2.1.1 60),(R u60 bk43.2.1.2.2.1.1 60)⟩⟩,⟨⟨Z179,(zb 41 5 (by decide)),Z179,Z179⟩,⟨Z1064,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1064,Z1064⟩,⟨Z1522,(zp false [5,20,63] [] 0 0 (by decide)),Z1522,Z1522⟩,bk113.1.2.1.2.1⟩,⟨⟨Z351,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z351,Z351⟩,⟨Z1150,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1150,Z1150⟩,⟨Z1620,(zp false [9,20,29] [] 0 0 (by decide)),Z1620,Z1620⟩,(R u56 (zu 55 0 [54,53,23] (by decide)) 56)⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1229,(R (zp true [25,37,38] [] 0 0 (by decide)) u102 102),Z1229,Z1229⟩,⟨Z1882,(zp false [17,51,53] [] 0 0 (by decide)),Z1882,Z1882⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 24 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z959,(R (R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u106 106) u126 126),Z959,Z959⟩,⟨(R u92 Z1390 92),(zp false [3,29,51] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [29,39,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 53 0 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1096,(zp true [14,19,38] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨(R Z1567 u126 126),(zp false [5,33,51] [] 0 0 (by decide)),(R Z1567 u126 126),(R Z1567 u126 126)⟩,(R u60 (R u56 (zu 51 0 [55,59,35] (by decide)) 56) 60)⟩,⟨⟨Z369,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),Z369,Z369⟩,⟨Z1167,(zp true [21,22,28] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R u92 Z1662 92),(zp false [9,30,57] [] 0 0 (by decide)),(R u92 Z1662 92),(R u92 Z1662 92)⟩,(R u56 (zl 55 0 [54,53,51,63,23] (by decide)) 56)⟩,⟨⟨(R u92 Z611 92),(zp true [7,25,31] [] 0 0 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1255,(R (R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u106 106) u126 126),Z1255,Z1255⟩,⟨Z2017,(zp false [18,29,63] [] 0 0 (by decide)),Z2017,Z2017⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 30 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z999,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨(R u92 Z1451 92),(zp false [5,6,17] [] 0 0 (by decide)),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk113.1.1.1.1.2.2,(zp false [30,51,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z296 u102 102),(zb 59 2 (by decide)),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1112,(R (zp true [14,25,41] [] 0 0 (by decide)) u106 106),Z1112,Z1112⟩,⟨Z1583,(zp false [6,17,29] [] 0 0 (by decide)),Z1583,Z1583⟩,bk113.2.2.1.1.1⟩,⟨⟨Z402,(R (R (R (zp true [41,61] [32] 0 0 (by decide)) u62 62) u106 106) u126 126),Z402,Z402⟩,⟨Z1189,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),Z1189,Z1189⟩,⟨(R (R Z1779 u102 102) u106 106),(zp false [17,18,39] [] 0 0 (by decide)),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,(R (R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124) u126 126)⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨Z1299,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1299,Z1299⟩,⟨(R u56 Z2055 56),(zp false [20,23,30] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 35 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1025,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1487,(zp false [5,17,23] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk49.1.2.1.2.1,(zp false [39,54,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z328,(zp true [7,19] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1134,(R (R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1134,Z1134⟩,⟨Z1603,(zp false [6,39,54] [] 0 0 (by decide)),Z1603,Z1603⟩,(R u56 (zu 54 0 [55,62,22] (by decide)) 56)⟩,⟨⟨Z480,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z480,Z480⟩,⟨(R u56 Z1208 56),(R (zp true [22,38,41] [] 0 0 (by decide)) u106 106),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1853,(zp false [17,24,57] [] 0 0 (by decide)),Z1853,Z1853⟩,(R u60 (zu 59 0 [57,63,51] (by decide)) 60)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,14,26] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1327,(zp false [30,63] [40] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk43.2.1.1.1.1,(zp false [23,24,29] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zb 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 20 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z930,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z930,Z930⟩,⟨Z1353,(zp false [3,18,39] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨(R u60 bk43.2.2.1.1.1 60),(zp false [24,29,51] [] 0 0 (by decide)),(R u60 bk43.2.2.1.1.1 60),(R u60 bk43.2.2.1.1.1 60)⟩⟩,⟨⟨Z185,(zb 42 3 (by decide)),Z185,Z185⟩,⟨Z1070,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨Z1533,(zp false [5,23,51] [] 0 0 (by decide)),Z1533,Z1533⟩,bk49.2.1.1.2.2.2⟩,⟨⟨Z356,(zp true [19,35] [32] 0 1 (by decide)),Z356,Z356⟩,⟨Z1154,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1154,Z1154⟩,⟨(R u16 Z1628 16),(zp false [9,23,51] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u56 (zu 55 0 [54,63,39] (by decide)) 56)⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1235,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1235,Z1235⟩,⟨Z1886,(zp false [17,53,63] [] 0 0 (by decide)),Z1886,Z1886⟩,(R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u125 125)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 26 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z971,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨(R u92 Z1395 92),(zp false [3,30,39] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk49.1.1.1.1.2.2,(zp false [29,51,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z262,(m.conC 3 (by decide)),Z262,Z262⟩,⟨Z1100,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1100,Z1100⟩,⟨(R (R Z1571 u78 78) u126 126),(zp false [5,39,53] [] 0 0 (by decide)),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,(R (R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120) u124 124)⟩,⟨⟨Z380,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),Z380,Z380⟩,⟨Z1177,(zp true [21,25,28] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R Z1675 u80 80),(zp false [9,39,51] [] 0 0 (by decide)),(R Z1675 u80 80),(R Z1675 u80 80)⟩,(R u56 (zl 55 0 [53,51,63,39,23] (by decide)) 56)⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,25,62] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1275,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1275,Z1275⟩,⟨Z2022,(zp false [18,33,39] [] 0 0 (by decide)),Z2022,Z2022⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 31 1 (by decide)),Z88,Z88⟩,⟨Z1008,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨(R (R u92 Z1461 92) u124 124),(zp false [5,6,51] [] 0 0 (by decide)),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨bk113.1.1.2.1.2.1,(zp false [33,39,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 59 5 (by decide)),Z300,Z300⟩,⟨Z1122,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1122,Z1122⟩,⟨Z1588,(zp false [6,18,53] [] 0 0 (by decide)),Z1588,Z1588⟩,(R u56 (zu 53 0 [55,49,37] (by decide)) 56)⟩,⟨⟨Z406,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z406,Z406⟩,⟨Z1193,(zp true [22,25,26] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1784,(zp false [17,20,23] [] 0 0 (by decide)),Z1784,Z1784⟩,(R (R (R (zl 57 1 [59,61,49,41,25] (by decide)) u106 106) u124 124) u126 126)⟩,⟨⟨(R u16 Z779 16),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1305,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1305,Z1305⟩,⟨(R u56 Z2065 56),(zp false [20,24,53] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨Z147,(zb 37 1 (by decide)),Z147,Z147⟩,⟨(R u92 Z1029 92),(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1493,(zp false [5,17,51] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk49.1.2.2.2.2.2,(zp false [51,54,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z334,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z334,Z334⟩,⟨Z1138,(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),Z1138,Z1138⟩,⟨Z1607,(zp false [6,51,54] [] 0 0 (by decide)),Z1607,Z1607⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z499,(zp true [7,14,25] [] 0 0 (by decide)),Z499,Z499⟩,⟨Z1212,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1212,Z1212⟩,⟨Z1862,(zp false [17,29,51] [] 0 0 (by decide)),Z1862,Z1862⟩,(R u60 (R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28) 60)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,19,22] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u92 Z1334 92),(zp false [3,5,39] [] 0 0 (by decide)),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [23,29,53] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zb 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 17 3 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z905,(zp true [11,21,22] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1341,(zp false [3,6,53] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk107.1.2.2.2.1.1,(zp false [23,33,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z164,(zb 38 3 (by decide)),Z164,Z164⟩,⟨Z1034,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨(R (R Z1515 u77 77) u125 125),(zp false [5,18,54] [] 0 0 (by decide)),(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,⟨bk113.1.2.1.2.2.2,(zp false [53,57,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z343,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),Z343,Z343⟩,⟨Z1143,(R (zp true [19,22,37] [] 0 0 (by decide)) u102 102),Z1143,Z1143⟩,⟨Z1612,(zp false [9,17,24] [] 0 0 (by decide)),Z1612,Z1612⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(zp true [7,14,62] [] 0 0 (by decide)),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u56 Z1217 56),(zp true [25,28,31] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1873,(zp false [17,30,53] [] 0 0 (by decide)),Z1873,Z1873⟩,bk45.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z936,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨(R Z1382 u28 28),(zp false [3,23,29] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk45.1.2.2.1.2.1,(zp false [24,57,63] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z192,(m.conC 10 (by decide)),Z192,Z192⟩,⟨Z1083,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1083,Z1083⟩,⟨(R Z1544 u62 62),(zp false [5,29,39] [] 0 0 (by decide)),(R Z1544 u62 62),(R Z1544 u62 62)⟩,bk113.2.1.2.1.1⟩,⟨⟨(R u16 Z361 16),(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1160,(R (zp true [19,35,41] [] 0 0 (by decide)) u106 106),Z1160,Z1160⟩,⟨(R u16 Z1645 16),(zp false [9,24,57] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,(R u56 (zu 55 0 [53,51,23] (by decide)) 56)⟩,⟨⟨Z565,(zp true [7,22,28] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1248,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1248,Z1248⟩,⟨Z1956,(zp false [18,23,39] [] 0 0 (by decide)),Z1956,Z1956⟩,(R u60 (R u56 (zu 63 0 [62,59,55] (by decide)) 56) 60)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 28 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z988,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨(R u92 Z1440 92),(zp false [3,39,54] [] 0 0 (by decide)),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk49.1.1.2.1.2.2,(zp false [29,53,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z270,(zb 55 4 (by decide)),Z270,Z270⟩,⟨Z1105,(zp true [14,22,28] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1576,(zp false [5,51,63] [] 0 0 (by decide)),Z1576,Z1576⟩,(R (R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120) u124 124)⟩,⟨⟨Z389,(zp true [35,62] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1182,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1182,Z1182⟩,⟨Z1731,(zp false [9,53,57] [] 0 0 (by decide)),Z1731,Z1731⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z688,(zp true [7,28,31] [] 0 0 (by decide)),Z688,Z688⟩,⟨Z1281,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1281,Z1281⟩,⟨(R (R Z2046 u101 101) u111 111),(zp false [18,39,63] [] 0 0 (by decide)),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1018,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1466,(zp false [5,9,29] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk113.1.2.1.1.2.2,(zp false [33,53,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z320,(m.conC 6 (by decide)),Z320,Z320⟩,⟨Z1127,(zp true [14,31,35] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1593,(zp false [6,23,30] [] 0 0 (by decide)),Z1593,Z1593⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120) u126 126)⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨Z1200,(R (zp true [22,26,41] [] 0 0 (by decide)) u106 106),Z1200,Z1200⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,20,63] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u16 Z788 16),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1314,(R (zp true [38,41,62] [] 0 0 (by decide)) u106 106),Z1314,Z1314⟩,⟨(R u112 Z2093 112),(zp false [20,29,57] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,(zb 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 18 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z920,(R (zp true [11,22,41] [] 0 0 (by decide)) u106 106),Z920,Z920⟩,⟨(R u92 Z1346 92),(zp false [3,17,23] [] 0 0 (by decide)),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(zp false [23,51,57] [] 0 0 (by decide)),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩⟩,⟨⟨Z172,(zb 41 2 (by decide)),Z172,Z172⟩,⟨Z1044,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1044,Z1044⟩,⟨Z1519,(zp false [5,20,39] [] 0 0 (by decide)),Z1519,Z1519⟩,bk113.1.2.2.1.2.2⟩,⟨⟨Z348,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z348,Z348⟩,⟨Z1147,(zp true [19,25,35] [] 0 0 (by decide)),Z1147,Z1147⟩,⟨Z1617,(zp false [9,17,57] [] 0 0 (by decide)),Z1617,Z1617⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,19,31] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u56 Z1221 56),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1879,(zp false [17,39,53] [] 0 0 (by decide)),Z1879,Z1879⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 24 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z954,(R (R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z954,Z954⟩,⟨(R u92 Z1387 92),(zp false [3,24,29] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk45.2.1.1.2.2.2,(zp false [29,33,53] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 48 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1093,(zp true [14,19,26] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1550,(zp false [5,29,63] [] 0 0 (by decide)),Z1550,Z1550⟩,bk113.2.1.1.1.2.1⟩,⟨⟨Z366,(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),Z366,Z366⟩,⟨Z1164,(R (R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u106 106) u126 126),Z1164,Z1164⟩,⟨(R u92 Z1656 92),(zp false [9,29,57] [] 0 0 (by decide)),(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R u56 (zu 55 0 [51,63,23] (by decide)) 56)⟩,⟨⟨(R u92 Z599 92),(zp true [7,22,62] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1252 u120 120),(R (R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z1965 u46 46),(zp false [18,29,39] [] 0 0 (by decide)),(R Z1965 u46 46),(R Z1965 u46 46)⟩,(R u112 (zu 63 1 [62,47,31] (by decide)) 112)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 29 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z993,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨(R u92 Z1445 92),(zp false [3,51,54] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk113.1.1.1.2.1,(zp false [30,39,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z285,(m.conC 2 (by decide)),Z285,Z285⟩,⟨Z1109,(zp true [14,25,26] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1580,(zp false [5,57,63] [] 0 0 (by decide)),Z1580,Z1580⟩,bk49.2.2.1.2.1⟩,⟨⟨Z398,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),Z398,Z398⟩,⟨Z1186,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1186,Z1186⟩,⟨Z1755,(zp false [9,57,63] [] 0 0 (by decide)),Z1755,Z1755⟩,(R u60 (zu 57 0 [59,41,25] (by decide)) 60)⟩,⟨⟨Z750,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z750,Z750⟩,⟨Z1287,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),Z1287,Z1287⟩,⟨Z2050,(zp false [18,53,54] [] 0 0 (by decide)),Z2050,Z2050⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1022,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨Z1474,(zp false [5,9,57] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk49.1.2.1.2.2.2,(zp false [39,51,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z324,(zb 62 4 (by decide)),Z324,Z324⟩,⟨Z1131,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1131,Z1131⟩,⟨Z1600,(zp false [6,33,39] [] 0 0 (by decide)),Z1600,Z1600⟩,(R (R (R (zl 53 1 [55,49,61,37,21] (by decide)) u102 102) u120 120) u126 126)⟩,⟨⟨Z472,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z472,Z472⟩,⟨(R u56 Z1205 56),(R (zp true [22,37,38] [] 0 0 (by decide)) u102 102),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1847,(zp false [17,23,51] [] 0 0 (by decide)),Z1847,Z1847⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1324,(zp false [3,39] [46] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R Z2176 u46 46),(zp false [20,51,57] [] 0 0 (by decide)),(R Z2176 u46 46),(R Z2176 u46 46)⟩,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z925,(zp true [11,25,62] [] 0 0 (by decide)),Z925,Z925⟩,⟨Z1350,(zp false [3,17,54] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨bk43.2.1.2.1.1,(zp false [23,57,63] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z180,(zb 42 0 (by decide)),Z180,Z180⟩,⟨Z1065,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1525,(zp false [5,23,29] [] 0 0 (by decide)),Z1525,Z1525⟩,(zl 49 1 [51,53,57,33,17] (by decide))⟩,⟨⟨Z353,(R (R (zp true [14,61] [16] 0 0 (by decide)) u62 62) u126 126),Z353,Z353⟩,⟨Z1151,(zp true [19,26,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1624,(zp false [9,20,57] [] 0 0 (by decide)),Z1624,Z1624⟩,(R u56 (zu 55 0 [54,51,63] (by decide)) 56)⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,19,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1230,(R (R (zp true [25,37,41] [] 0 0 (by decide)) u102 102) u106 106),Z1230,Z1230⟩,⟨Z1883,(zp false [17,51,54] [] 0 0 (by decide)),Z1883,Z1883⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 25 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z960,(R (zp true [11,41,62] [] 0 0 (by decide)) u106 106),Z960,Z960⟩,⟨(R u92 Z1391 92),(zp false [3,29,53] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [29,39,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 53 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1097,(R (zp true [14,19,41] [] 0 0 (by decide)) u106 106),Z1097,Z1097⟩,⟨(R (R Z1568 u78 78) u126 126),(zp false [5,33,53] [] 0 0 (by decide)),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,(R u60 (R u56 (zu 51 0 [55,59,19] (by decide)) 56) 60)⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1168,(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),Z1168,Z1168⟩,⟨(R u92 Z1664 92),(zp false [9,30,63] [] 0 0 (by decide)),(R u92 Z1664 92),(R u92 Z1664 92)⟩,(R u56 (zl 55 0 [54,53,51,39,23] (by decide)) 56)⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,25,37] [] 0 0 (by decide)) u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1258,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1258,Z1258⟩,⟨Z2018,(zp false [18,30,51] [] 0 0 (by decide)),Z2018,Z2018⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 30 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1001,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1001,Z1001⟩,⟨(R u92 Z1453 92),(zp false [5,6,23] [] 0 0 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk113.1.1.1.1.2.1,(zp false [30,54,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(m.conC 8 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1113,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1113,Z1113⟩,⟨Z1584,(zp false [6,17,39] [] 0 0 (by decide)),Z1584,Z1584⟩,bk113.2.2.1.2.2.1⟩,⟨⟨(R Z403 u80 80),(R (R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u106 106) u126 126),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1190,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1190,Z1190⟩,⟨(R Z1780 u102 102),(zp false [17,18,51] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R (R (R (zl 57 1 [56,59,61,41,25] (by decide)) u106 106) u124 124) u126 126)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (zp true [7,37,38] [] 0 0 (by decide)) u102 102),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1301,(R (R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1301,Z1301⟩,⟨Z2056,(zp false [20,23,51] [] 0 0 (by decide)),Z2056,Z2056⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 35 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u92 Z1026 92),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1488,(zp false [5,17,29] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk49.1.2.2.2.1,(zp false [51,53,54] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z329,(zp true [7,21] [32] 0 0 (by decide)),Z329,Z329⟩,⟨Z1135,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1135,Z1135⟩,⟨Z1604,(zp false [6,39,57] [] 0 0 (by decide)),Z1604,Z1604⟩,(R u56 (zu 54 0 [55,38,22] (by decide)) 56)⟩,⟨⟨Z483,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z483,Z483⟩,⟨Z1209,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1209,Z1209⟩,⟨Z1856,(zp false [17,24,63] [] 0 0 (by decide)),Z1856,Z1856⟩,(R u60 (zl 59 0 [58,57,63,51,43] (by decide)) 60)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,14,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1328 u28 28),(zp false [3,5,6] [] 0 0 (by decide)),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk43.1.2.2.2.1.1,(zp false [23,29,33] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zb 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 20 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z931,(zp true [11,26,62] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1358,(zp false [3,18,51] [] 0 0 (by decide)),Z1358,Z1358⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [24,29,53] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩⟩,⟨⟨Z186,(zb 42 4 (by decide)),Z186,Z186⟩,⟨Z1071,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1071,Z1071⟩,⟨Z1536,(zp false [5,23,53] [] 0 0 (by decide)),Z1536,Z1536⟩,bk49.2.1.1.1.2.1⟩,⟨⟨Z357,(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),Z357,Z357⟩,⟨Z1155,(zp true [19,31,35] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z1629,(zp false [9,23,53] [] 0 0 (by decide)),Z1629,Z1629⟩,(R u56 (zu 55 0 [54,63,23] (by decide)) 56)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,21,38] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1238,(R (R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u106 106) u126 126),Z1238,Z1238⟩,⟨Z1887,(zp false [17,54,63] [] 0 0 (by decide)),Z1887,Z1887⟩,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u125 125)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 26 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z983,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨Z1397,(zp false [3,30,63] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk49.1.1.1.2.1,(zp false [29,51,54] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z263,(zb 55 0 (by decide)),Z263,Z263⟩,⟨Z1101,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1101,Z1101⟩,⟨Z1572,(zp false [5,39,54] [] 0 0 (by decide)),Z1572,Z1572⟩,(R (R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120) u124 124)⟩,⟨⟨Z382,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),Z382,Z382⟩,⟨Z1178,(zp true [21,25,31] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [9,39,57] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [7,26,28] [] 0 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1276,(R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1276,Z1276⟩,⟨Z2028,(zp false [18,33,51] [] 0 0 (by decide)),Z2028,Z2028⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 31 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1014 u28 28),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R (R u92 Z1462 92) u124 124),(zp false [5,6,53] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk113.1.1.2.1.1,(zp false [33,39,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z305,(m.conC 0 (by decide)),Z305,Z305⟩,⟨Z1123,(zp true [14,28,31] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨Z1589,(zp false [6,18,63] [] 0 0 (by decide)),Z1589,Z1589⟩,(R u56 (zu 53 0 [55,49,21] (by decide)) 56)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1194,(zp true [22,25,28] [] 0 0 (by decide)),Z1194,Z1194⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u16 Z780 16),(R (R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u106 106) u126 126),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1306,(R (R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1306,Z1306⟩,⟨(R u56 Z2068 56),(zp false [20,29,30] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z160,(zb 37 3 (by decide)),Z160,Z160⟩,⟨(R u92 Z1030 92),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1494,(zp false [5,17,53] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk49.1.2.2.2.2.1,(zp false [51,54,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z335,(R (zp true [11,41] [32] 0 1 (by decide)) u106 106),Z335,Z335⟩,⟨Z1139,(R (zp true [19,21,41] [] 0 0 (by decide)) u106 106),Z1139,Z1139⟩,⟨Z1608,(zp false [6,51,63] [] 0 0 (by decide)),Z1608,Z1608⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨(R Z506 u78 78),(zp true [7,14,28] [] 0 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1213,(zp true [25,26,28] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z1863,(zp false [17,29,53] [] 0 0 (by decide)),Z1863,Z1863⟩,(R u60 (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) 60)⟩,⟨⟨Z883,(zp true [11,19,26] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u92 Z1335 92),(zp false [3,5,63] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [23,29,57] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zb 14 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
