import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32294 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 197987) (lf 3589) (lf 3589)) (node (lf 14645746189) (lf 52465704) (lf 14645746189) (lf 14645746189)) (node (lf 31864494789) (lf 58549298) (lf 31864494789) (lf 31864494789)) (node (lf 34019333805) (lf 17624986609732) (lf 34019333805) (lf 34019333805))) (node (node (lf 13764332424324) (lf 50364451) (lf 13764332424324) (lf 13764332424324)) (node (lf 49638037) (lf 27432884296) (lf 49638037) (lf 49638037)) (node (lf 16520780026000) (lf 34398545932) (lf 16520780026000) (lf 16520780026000)) (lf 34557254353)) (node (node (lf 76309) (lf 14183643782220) (lf 76309) (lf 76309)) (node (lf 49638061) (lf 14040011151390) (lf 49638061) (lf 49638061)) (node (lf 113355) (lf 17620142170132) (lf 113355) (lf 113355)) (lf 129661)) (node (node (lf 25443857) (lf 8951006083193872) (lf 25443857) (lf 25443857)) (node (lf 8036632797480068) (lf 13769690353728) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64346853) (lf 27963990066) (lf 64346853) (lf 64346853)) (lf 211225))) (node (node (node (lf 99987) (lf 205173) (lf 99987) (lf 99987)) (node (lf 14910508559) (lf 28499290156) (lf 14910508559) (lf 14910508559)) (node (lf 6020685853485730830) (lf 16246163167282) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 8882779749193900)) (node (node (lf 10611335695) (lf 49219) (lf 10611335695) (lf 10611335695)) (node (lf 50163379) (lf 54050894) (lf 50163379) (lf 50163379)) (node (lf 8600134121530564) (lf 61921292) (lf 8600134121530564) (lf 8600134121530564)) (lf 16808995413)) (node (node (lf 14592727393412) (lf 17488621141116) (lf 14592727393412) (lf 14592727393412)) (node (lf 17062190623) (lf 14180660309032) (lf 17062190623) (lf 17062190623)) (node (lf 32817757) (lf 31718430756) (lf 32817757) (lf 32817757)) (lf 34560391869)) (node (node (lf 5263725831013024772) (lf 32252157976) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 14114132549) (lf 8458294947518536) (lf 14114132549) (lf 14114132549)) (node (lf 64868007) (lf 31188373566) (lf 64868007) (lf 64868007)) (lf 216367))) (node (node (node (lf 51726981) (lf 219517) (lf 51726981) (lf 51726981)) (node (lf 16378768215182) (lf 33868544046) (lf 16378768215182) (lf 16378768215182)) (node (lf 15187877453) (lf 35657736) (lf 15187877453) (lf 15187877453)) (lf 34288819919)) (node (node (lf 27829018247) (lf 16518888349726) (lf 27829018247) (lf 27829018247)) (node (lf 47802520) (lf 34154282096) (lf 47802520) (lf 47802520)) (node (lf 108231) (lf 25270188046) (lf 108231) (lf 108231)) (lf 16868812368052)) (node (node (lf 78361) (lf 37810192) (lf 78361) (lf 78361)) (node (lf 34275684015) (lf 12392616454188) (lf 34275684015) (lf 34275684015)) (node (lf 54885) (lf 17623367602212) (lf 54885) (lf 54885)) (lf 34560925375)) (node (node (lf 31052353159) (lf 7190826466705432) (lf 31052353159) (lf 31052353159)) (node (lf 31325522569) (lf 55382024) (lf 31325522569) (lf 31325522569)) (node (lf 31333140680) (lf 32810002536) (lf 31333140680) (lf 31333140680)) (lf 219457))) (node (node (node (lf 9808650761) (lf 17343518406672) (lf 9808650761) (lf 9808650761)) (node (lf 15719492147) (lf 27696602166) (lf 15719492147) (lf 15719492147)) (node (lf 15187874321) (lf 17616112477192) (lf 15187874321) (lf 15187874321)) (lf 15195757161)) (node (node (lf 10876099081) (lf 14594748753972) (lf 10876099081) (lf 10876099081)) (node (lf 17205419926698) (lf 11978420542494) (lf 17205419926698) (lf 17205419926698)) (node (lf 25473561) (lf 25271760916) (lf 25473561) (lf 25473561)) (lf 13237654830239832)) (node (node (lf 81439) (lf 8949356815739920) (lf 81439) (lf 81439)) (node (lf 11428729413) (lf 13768086032436) (lf 11428729413) (lf 11428729413)) (node (lf 100003) (lf 8601226896791590) (lf 100003) (lf 100003)) (lf 34560139456)) (node (node (lf 45963947) (lf 24469072926) (lf 45963947) (lf 45963947)) (node (lf 54367883) (lf 55388180) (lf 54367883) (lf 54367883)) (node (lf 8812479994762410) (lf 17624981891122) (lf 8812479994762410) (lf 8812479994762410)) (lf 218447)))) (node (node (node (node (lf 69253) (lf 209257) (lf 69253) (lf 69253)) (node (lf 31859235493) (lf 49192) (lf 31859235493) (lf 31859235493)) (node (lf 15146256012484) (lf 55412804) (lf 15146256012484) (lf 15146256012484)) (node (lf 32408717997) (lf 17624989755472) (lf 32408717997) (lf 32408717997))) (node (node (lf 11278859) (lf 52512328) (lf 11278859) (lf 11278859)) (node (lf 64318101) (lf 32264740936) (lf 64318101) (lf 64318101)) (node (lf 108227) (lf 16239836547084) (lf 108227) (lf 108227)) (lf 17624595028176)) (node (node (lf 4974933052512019460) (lf 17344739735628) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 34007775917) (lf 8881051534403614) (lf 34007775917) (lf 34007775917)) (node (lf 128735) (lf 17624974026772) (lf 128735) (lf 128735)) (lf 13378667733366844)) (node (node (lf 25461273) (lf 21246262296) (lf 25461273) (lf 25461273)) (node (lf 27041351) (lf 8458293873776704) (lf 27041351) (lf 27041351)) (node (lf 64342693) (lf 32795846706) (lf 64342693) (lf 64342693)) (lf 198949))) (node (node (node (lf 18092549) (lf 213369) (lf 18092549) (lf 18092549)) (node (lf 10633247847107598) (lf 33868019756) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 32132931215) (lf 15350799304764) (lf 32132931215) (lf 32132931215)) (lf 17075330607)) (node (node (lf 23526186635) (lf 83576) (lf 23526186635) (lf 23526186635)) (node (lf 50163367) (lf 34145369166) (lf 50163367) (lf 50163367)) (node (lf 8600133718083732) (lf 16241715602444) (lf 8600133718083732) (lf 8600133718083732)) (lf 16271059509)) (node (node (lf 14430743) (lf 37769232) (lf 14430743) (lf 14430743)) (node (lf 66945727) (lf 13769684058152) (lf 66945727) (lf 66945727)) (node (lf 58043085) (lf 6626916047021092) (lf 58043085) (lf 58043085)) (lf 9024618900871356)) (node (node (lf 30783396517) (lf 10878088920088) (lf 30783396517) (lf 30783396517)) (node (lf 5912387943877872708) (lf 14183617829964) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16267922985) (lf 67206206) (lf 16267922985) (lf 16267922985)) (lf 214327))) (node (node (node (lf 37556871) (lf 215423) (lf 37556871) (lf 37556871)) (node (lf 10774258872239122) (lf 26890768436) (lf 10774258872239122) (lf 10774258872239122)) (node (lf 10892382737) (lf 8314800089090056) (lf 10892382737) (lf 10892382737)) (lf 34288293551)) (node (node (lf 7259957204161670) (lf 26218093608) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 50166443) (lf 11978407432222) (lf 50166443) (lf 50166443)) (node (lf 114327) (lf 8386956345506830) (lf 114327) (lf 114327)) (lf 33354359)) (node (node (lf 40185493) (lf 7047751441333264) (lf 40185493) (lf 40185493)) (node (lf 98881) (lf 14041890199596) (lf 98881) (lf 98881)) (node (lf 124645) (lf 23934297126) (lf 124645) (lf 124645)) (lf 9024756338244798)) (node (node (lf 15829951136902) (lf 8458288505067544) (lf 15829951136902) (lf 15829951136902)) (node (lf 8177645701663940) (lf 28358748172) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29153899) (lf 67229804) (lf 29153899) (lf 29153899)) (lf 200005))) (node (node (node (lf 4758337233298133510) (lf 42810398) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 8201194005) (lf 47771702) (lf 8201194005) (lf 8201194005)) (node (lf 32401366733) (lf 17617454659592) (lf 32401366733) (lf 32401366733)) (lf 25303962933352)) (node (node (lf 38083720) (lf 14594749278262) (lf 38083720) (lf 38083720)) (node (lf 17205417301146) (lf 8878852511131678) (lf 17205417301146) (lf 17205417301146)) (node (lf 56994457) (lf 31714236436) (lf 56994457) (lf 56994457)) (lf 33356411)) (node (node (lf 5155429569463331854) (lf 13213492084752) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 28642218693) (lf 16516865122356) (lf 28642218693) (lf 28642218693)) (node (lf 30724709) (lf 26351274026) (lf 30724709) (lf 30724709)) (lf 209815)) (node (node (lf 61693611) (lf 27690310686) (lf 61693611) (lf 61693611)) (node (lf 10891856397) (lf 34415126548) (lf 10891856397) (lf 10891856397)) (node (lf 16806894157) (lf 17618542037052) (lf 16806894157) (lf 16806894157)) (lf 217429)))) (node (node (node (node (lf 99973) (lf 201071) (lf 99973) (lf 99973)) (node (lf 31724755626) (lf 66649128) (lf 31724755626) (lf 31724755626)) (node (lf 16247379040964) (lf 61974124) (lf 16247379040964) (lf 16247379040964)) (node (lf 34019330765) (lf 17624997095532) (lf 34019330765) (lf 34019330765))) (node (node (lf 53302923) (lf 54041635) (lf 53302923) (lf 53302923)) (node (lf 8597930391455892) (lf 27702369356) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 15725791765) (lf 13491852301324) (lf 15725791765) (lf 15725791765)) (lf 64875251)) (node (node (lf 28635900563) (lf 17483244043348) (lf 28635900563) (lf 28635900563)) (node (lf 8740695583) (lf 17338547105822) (lf 8740695583) (lf 8740695583)) (node (lf 108187) (lf 6626366291203108) (lf 108187) (lf 108187)) (lf 34560407277)) (node (node (lf 22051) (lf 24199063576) (lf 22051) (lf 22051)) (node (lf 52792967) (lf 14594324080704) (lf 52792967) (lf 52792967)) (node (lf 29150759) (lf 27966611516) (lf 29150759) (lf 29150759)) (lf 197927))) (node (node (node (lf 9710085) (lf 219513) (lf 9710085) (lf 9710085)) (node (lf 25681548943) (lf 25815449646) (lf 25681548943) (lf 25681548943)) (node (lf 8389164252632262) (lf 16795923703876) (lf 8389164252632262) (lf 8389164252632262)) (lf 6597218146260130862)) (node (node (lf 27821153927) (lf 66123843) (lf 27821153927) (lf 27821153927)) (node (lf 8668436843023510) (lf 33878505556) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 36375) (lf 16243057784844) (lf 36375) (lf 36375)) (lf 34021435061)) (node (node (lf 40185479) (lf 24465402896) (lf 40185479) (lf 40185479)) (node (lf 34276212399) (lf 25801293864) (lf 34276212399) (lf 34276212399)) (node (lf 49759) (lf 17616119817252) (lf 49759) (lf 49759)) (lf 9024618093459644)) (node (node (lf 15691169481860) (lf 8877339877325848) (lf 15691169481860) (lf 15691169481860)) (node (lf 28104298181) (lf 14596203128910) (lf 28104298181) (lf 28104298181)) (node (lf 15194165801) (lf 67209284) (lf 15194165801) (lf 15194165801)) (lf 198973))) (node (node (node (lf 39657095) (lf 42803216) (lf 39657095) (lf 39657095)) (node (lf 63793843) (lf 47235124) (lf 63793843) (lf 63793843)) (node (lf 13040392777) (lf 25268615176) (lf 13040392777) (lf 13040392777)) (lf 34288279215)) (node (node (lf 74257) (lf 32263430184) (lf 74257) (lf 74257)) (node (lf 49632923) (lf 14039999598622) (lf 49632923) (lf 49632923)) (node (lf 8670640303869078) (lf 6625951826855956) (lf 8670640303869078) (lf 8670640303869078)) (lf 64874167)) (node (node (lf 56963721) (lf 8455126335372304) (lf 56963721) (lf 56963721)) (node (lf 67470015) (lf 13217524908078) (lf 67470015) (lf 67470015)) (node (lf 124647) (lf 31182082086) (lf 124647) (lf 124647)) (lf 34560932545)) (node (node (lf 14103629321) (lf 14588961663000) (lf 14103629321) (lf 14103629321)) (node (lf 8177645701663880) (lf 28366627852) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65919723) (lf 8597929972496434) (lf 65919723) (lf 65919723)) (lf 214345))) (node (node (node (lf 27017941639) (lf 45172268) (lf 27017941639) (lf 27017941639)) (node (lf 49638067) (lf 27430787136) (lf 49638067) (lf 49638067)) (node (lf 32401366673) (lf 17620139024392) (lf 32401366673) (lf 32401366673)) (lf 32409246441)) (node (node (lf 54600328) (lf 14182024780864) (lf 54600328) (lf 54600328)) (node (lf 16794286637) (lf 7261196016713758) (lf 16794286637) (lf 16794286637)) (node (lf 47691) (lf 7330601346556948) (lf 47691) (lf 47691)) (lf 66451187)) (node (node (lf 15281266963606) (lf 8458012553416720) (lf 15281266963606) (lf 15281266963606)) (node (lf 28641168005) (lf 7191380249055286) (lf 28641168005) (lf 28641168005)) (node (lf 28625445) (lf 31988440106) (lf 28625445) (lf 28625445)) (lf 201993)) (node (node (lf 6051088909) (lf 41480222) (lf 6051088909) (lf 6051088909)) (node (lf 5984022775292528652) (lf 16246159497252) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 16805829165) (lf 8601229849581628) (lf 16805829165) (lf 16805829165)) (lf 218455)))) (node (node (node (node (lf 99975) (lf 215409) (lf 99975) (lf 99975)) (node (lf 8468059687) (lf 25814925356) (lf 8468059687) (lf 8468059687)) (node (lf 14918913551) (lf 64077428) (lf 14918913551) (lf 14918913551)) (lf 8882986311862476)) (node (node (lf 9434640309031940) (lf 55658068) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 10915272581735462) (lf 53538892) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 32940337813) (lf 49839116) (lf 32940337813) (lf 32940337813)) (lf 65922739)) (node (node (lf 28635900549) (lf 17349571573872) (lf 28635900549) (lf 28635900549)) (node (lf 17062723103) (lf 13768073439272) (lf 17062723103) (lf 17062723103)) (node (lf 8811378329097370) (lf 25544391716) (lf 8811378329097370) (lf 8811378329097370)) (lf 34560404189)) (node (node (lf 87715) (lf 27420301336) (lf 87715) (lf 87715)) (node (lf 8106588688450694) (lf 8953348987871296) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61197991) (lf 32798468156) (lf 61197991) (lf 61197991)) (lf 216361))) (node (node (node (lf 43324037) (lf 211325) (lf 43324037) (lf 43324037)) (node (lf 32123997839) (lf 28499814446) (lf 32123997839) (lf 32123997839)) (node (lf 8389164117101710) (lf 34421718636) (lf 8389164117101710) (lf 8389164117101710)) (lf 32409245359)) (node (node (lf 23529856651) (lf 13426109218846) (lf 23529856651) (lf 23529856651)) (node (lf 50686617) (lf 66123872) (lf 50686617) (lf 50686617)) (node (lf 114393) (lf 34420609036) (lf 114393) (lf 114393)) (lf 32943483573)) (node (node (lf 41758343) (lf 27686640656) (lf 41758343) (lf 41758343)) (node (lf 66944695) (lf 31506472) (lf 66944695) (lf 66944695)) (node (lf 114383) (lf 17617730436132) (lf 114383) (lf 114383)) (lf 13449173914926142)) (node (node (lf 7394316839) (lf 11977621527576) (lf 7394316839) (lf 7394316839)) (node (lf 29180138181) (lf 33855434848) (lf 29180138181) (lf 29180138181)) (node (lf 32407670473) (lf 32803711056) (lf 32407670473) (lf 32407670473)) (lf 209815))) (node (node (node (lf 52252295) (lf 13426105548816) (lf 52252295) (lf 52252295)) (node (lf 8527149196461202) (lf 34138553396) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 13040392721) (lf 31174217736) (lf 13040392721) (lf 13040392721)) (lf 8953355324464302)) (node (node (lf 4464137) (lf 17477875334188) (lf 4464137) (lf 4464137)) (node (lf 65896107) (lf 21237878814) (lf 65896107) (lf 65896107)) (node (lf 31765077) (lf 17614236567572) (lf 31765077) (lf 31765077)) (lf 17487962426550)) (node (node (lf 41760395) (lf 8456225847008272) (lf 41760395) (lf 41760395)) (node (lf 101059) (lf 7472305203609652) (lf 101059) (lf 101059)) (node (lf 120515) (lf 6697972254930982) (lf 120515) (lf 120515)) (lf 17695063007424)) (node (node (lf 10488109895271434) (lf 41439262) (lf 10488109895271434) (lf 10488109895271434)) (node (lf 54368971) (lf 31193878540) (lf 54368971) (lf 54368971)) (node (lf 62772939) (lf 17620150034482) (lf 62772939) (lf 62772939)) (lf 216397))) (node (node (node (lf 27017945737) (lf 47269428) (lf 27017945737) (lf 27017945737)) (node (lf 24340417173) (lf 32262643776) (lf 24340417173) (lf 24340417173)) (node (lf 32401363601) (lf 17624970881032) (lf 32401363601) (lf 32401363601)) (lf 32409244369)) (node (node (lf 47000211) (lf 14045667956808) (lf 47000211) (lf 47000211)) (node (lf 21732013664300) (lf 13765126950942) (lf 21732013664300) (lf 21732013664300)) (node (lf 63051) (lf 8597925945964564) (lf 63051) (lf 63051)) (lf 66975467)) (node (node (lf 8139281) (lf 14175564766224) (lf 8139281) (lf 8139281)) (node (lf 30791797381) (lf 8954172279420982) (lf 30791797381) (lf 30791797381)) (node (lf 62247653) (lf 8176266186360874) (lf 62247653) (lf 62247653)) (lf 198933)) (node (node (lf 14641550861) (lf 45636648) (lf 14641550861) (lf 14641550861)) (node (lf 28105348805) (lf 58543142) (lf 28105348805) (lf 28105348805)) (node (lf 34020383467) (lf 17624985036862) (lf 34020383467) (lf 34020383467)) (lf 215393))))) (node (node (node (node (node (lf 5637) (lf 200035) (lf 5637) (lf 5637)) (node (lf 25412589221) (lf 53516328) (lf 25412589221) (lf 25412589221)) (node (lf 31867642573) (lf 55408700) (lf 31867642573) (lf 31867642573)) (node (lf 31871310509) (lf 8600957656027216) (lf 31871310509) (lf 31871310509))) (node (node (lf 13764334260870) (lf 50415168) (lf 13764334260870) (lf 13764334260870)) (node (lf 64322229) (lf 27701320776) (lf 64322229) (lf 64322229)) (node (lf 16520779501712) (lf 11704333781004) (lf 16520779501712) (lf 16520779501712)) (lf 34557252305)) (node (node (lf 11415071237) (lf 14595960645708) (lf 11415071237) (lf 11415071237)) (node (lf 66419381) (lf 14177443814430) (lf 66419381) (lf 66419381)) (node (lf 128733) (lf 8319474624155668) (lf 128733) (lf 128733)) (lf 16807942717)) (node (node (lf 25461279) (lf 16512031178768) (lf 25461279) (lf 25461279)) (node (lf 101959) (lf 8458018995867712) (lf 101959) (lf 101959)) (node (lf 62245573) (lf 31185227826) (lf 62245573) (lf 62245573)) (lf 214297))) (node (node (node (lf 6836920372497540) (lf 207221) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14914706959) (lf 45137964) (lf 14914706959) (lf 14914706959)) (node (lf 6020685853350202382) (lf 34415141938) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 8882986310277292)) (node (node (lf 10615529999) (lf 99936) (lf 10615529999) (lf 10615529999)) (node (lf 48064167) (lf 32266313806) (lf 48064167) (lf 48064167)) (node (lf 7755433910044820) (lf 62446604) (lf 7755433910044820) (lf 7755433910044820)) (lf 16808995381)) (node (node (lf 14592728181380) (lf 20438855696) (lf 14592728181380) (lf 14592728181380)) (node (lf 50691767) (lf 24452820008) (lf 50691767) (lf 50691767)) (node (lf 24422989) (lf 31986867236) (lf 24422989) (lf 24422989)) (lf 34021432029)) (node (node (lf 5263726380768838660) (lf 39907352) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 10890807817) (lf 14183080959048) (lf 10890807817) (lf 10890807817)) (node (lf 60657319) (lf 31725246526) (lf 60657319) (lf 60657319)) (lf 197939))) (node (node (node (lf 13491068014725) (lf 210303) (lf 13491068014725) (lf 13491068014725)) (node (lf 16380782793870) (lf 34136980526) (lf 16380782793870) (lf 16380782793870)) (node (lf 10892384785) (lf 34395396104) (lf 10892384785) (lf 10892384785)) (lf 34288819887)) (node (node (lf 27829026447) (lf 26213937182) (lf 27829026447) (lf 27829026447)) (node (lf 50424984) (lf 66123896) (lf 50424984) (lf 50424984)) (node (lf 126675) (lf 27954552846) (lf 126675) (lf 126675)) (lf 8883330578753716)) (node (node (lf 6565397) (lf 33860679696) (lf 6565397) (lf 6565397)) (node (lf 34275683999) (lf 12392622745644) (lf 34275683999) (lf 34275683999)) (node (lf 6381115388755739682) (lf 8601226628356132) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34290392767)) (node (node (lf 12530342511750) (lf 7261195211407384) (lf 12530342511750) (lf 12530342511750)) (node (lf 31329723081) (lf 58527752) (lf 31329723081) (lf 31329723081)) (node (lf 32273452232) (lf 67227752) (lf 32273452232) (lf 32273452232)) (lf 220481))) (node (node (node (lf 9808654857) (lf 42807320) (lf 9808654857) (lf 9808654857)) (node (lf 7126927893) (lf 28501911606) (lf 7126927893) (lf 7126927893)) (node (lf 15192072721) (lf 6909074462504968) (lf 15192072721) (lf 15192072721)) (lf 15195757137)) (node (node (lf 21242381) (lf 26219704372) (lf 21242381) (lf 21242381)) (node (lf 17205419926682) (lf 11978426833950) (lf 17205419926682) (lf 17205419926682)) (node (lf 31765065) (lf 25540197396) (lf 31765065) (lf 31765065)) (lf 25854794584152)) (node (node (lf 8138255) (lf 7050087903559696) (lf 8138255) (lf 8138255)) (node (lf 5840188786643076100) (lf 14592713467956) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8530729332999330) (lf 23935345706) (lf 8530729332999330) (lf 8530729332999330)) (lf 197891)) (node (node (lf 45438603) (lf 25811255326) (lf 45438603) (lf 45438603)) (node (lf 8247326714725514) (lf 58533908) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 121453) (lf 8598068753628220) (lf 121453) (lf 121453)) (lf 201041)))) (node (node (node (node (lf 71301) (lf 199021) (lf 71301) (lf 71301)) (node (lf 25278370980) (lf 62971944) (lf 25278370980) (lf 25278370980)) (node (lf 16245767640260) (lf 55418960) (lf 16245767640260) (lf 16245767640260)) (node (lf 34020383437) (lf 8601235755161704) (lf 34020383437) (lf 34020383437))) (node (node (lf 44899979) (lf 52528712) (lf 44899979) (lf 44899979)) (node (lf 25414683285) (lf 52490312) (lf 25414683285) (lf 25414683285)) (node (lf 124627) (lf 43535372) (lf 124627) (lf 124627)) (lf 17624595026128)) (node (node (lf 9716666117399556) (lf 17482178690124) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 17343127578796) (lf 16513910226974) (lf 17343127578796) (lf 17343127578796)) (node (lf 114331) (lf 22323153956) (lf 114331) (lf 114331)) (lf 13378667731269692)) (node (node (lf 25461265) (lf 39866392) (lf 25461265) (lf 25461265)) (node (lf 20745735) (lf 14182007217216) (lf 20745735) (lf 20745735)) (node (lf 60132005) (lf 67200050) (lf 60132005) (lf 60132005)) (lf 202021))) (node (node (node (lf 5511685) (lf 214393) (lf 5511685) (lf 5511685)) (node (lf 25681548967) (lf 34136456236) (lf 25681548967) (lf 25681548967)) (node (lf 32132404935) (lf 15971287879740) (lf 32132404935) (lf 32132404935)) (lf 15195741743)) (node (node (lf 27821153931) (lf 99960) (lf 27821153931) (lf 27821153931)) (node (lf 64847543) (lf 55623764) (lf 64847543) (lf 64847543)) (node (lf 45639) (lf 34406425612) (lf 45639) (lf 45639)) (lf 16807930421)) (node (node (lf 14433815) (lf 23123220496) (lf 14433815) (lf 14433815)) (node (lf 25954184863) (lf 14594320924712) (lf 25954184863) (lf 25954184863)) (node (lf 66435797) (lf 7330603494040612) (lf 66435797) (lf 66435797)) (lf 9024618900863164)) (node (node (lf 30781295237) (lf 6132958833949720) (lf 30781295237) (lf 30781295237)) (node (lf 5912387942937561096) (lf 8458432923343948) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 16270021221) (lf 27968708676) (lf 16270021221) (lf 16270021221)) (lf 217399))) (node (node (node (lf 39654023) (lf 217471) (lf 39654023) (lf 39654023)) (node (lf 48065203) (lf 27427641396) (lf 48065203) (lf 48065203)) (node (lf 15192072783) (lf 22315813896) (lf 15192072783) (lf 15192072783)) (lf 34288291535)) (node (node (lf 7259959083474570) (lf 25812566056) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 49637035) (lf 12528165343262) (lf 49637035) (lf 49637035)) (node (lf 126663) (lf 17620140597262) (lf 126663) (lf 126663)) (lf 31780407)) (node (node (lf 40185481) (lf 7188488930737168) (lf 40185481) (lf 40185481)) (node (lf 17071677) (lf 23116955692) (lf 17071677) (lf 17071677)) (node (lf 117443) (lf 25276479526) (lf 117443) (lf 117443)) (lf 9024755801373886)) (node (node (lf 8104935922943110) (lf 14039205845016) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 7614145052117128) (lf 28363475980) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 28628523) (lf 32811575406) (lf 28628523) (lf 28628523)) (lf 202053))) (node (node (node (lf 4758337233298133508) (lf 51199006) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 15719492133) (lf 33870641206) (lf 15719492133) (lf 15719492133)) (node (lf 28105874065) (lf 17617723096072) (lf 28105874065) (lf 28105874065)) (lf 25303962933328)) (node (node (lf 27955371144) (lf 24470417462) (lf 27955371144) (lf 27955371144)) (node (lf 96829) (lf 6767927609027614) (lf 96829) (lf 96829)) (node (lf 56988313) (lf 32787982356) (lf 56988313) (lf 56988313)) (lf 33355379)) (node (node (lf 21381328527) (lf 8457462797598736) (lf 21381328527) (lf 21381328527)) (node (lf 30789702341) (lf 13218592358454) (lf 30789702341) (lf 30789702341)) (node (lf 27576901) (lf 27961892906) (lf 27576901) (lf 27576901)) (lf 220075)) (node (node (lf 8245123388097674) (lf 28495620126) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 14651005453) (lf 34418272276) (lf 14651005453) (lf 14651005453)) (node (lf 16806894125) (lf 8177093236006972) (lf 16806894125) (lf 16806894125)) (lf 210263)))) (node (node (node (node (lf 71303) (lf 205711) (lf 71303) (lf 71303)) (node (lf 16243074880676) (lf 23398997036) (lf 16243074880676) (lf 16243074880676)) (node (lf 106063) (lf 61980268) (lf 106063) (lf 106063)) (node (lf 34019330733) (lf 17624997619822) (lf 34019330733) (lf 34019330733))) (node (node (lf 13904191757451) (lf 54085198) (lf 13904191757451) (lf 13904191757451)) (node (lf 93751) (lf 28507678796) (lf 93751) (lf 93751)) (node (lf 6128983214411523140) (lf 16240641856524) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65923827)) (node (node (lf 24333593221) (lf 17483252431956) (lf 24333593221) (lf 24333593221)) (node (lf 17062723127) (lf 12530312829992) (lf 17062723127) (lf 17062723127)) (node (lf 128715) (lf 8315216164049956) (lf 128715) (lf 128715)) (lf 34560407229)) (node (node (lf 26147) (lf 24467500056) (lf 26147) (lf 26147)) (node (lf 60661447) (lf 14594330372160) (lf 60661447) (lf 60661447)) (node (lf 62771943) (lf 31187849276) (lf 62771943) (lf 62771943)) (lf 200999))) (node (node (node (lf 18098693) (lf 221561) (lf 18098693) (lf 18098693)) (node (lf 32123999887) (lf 26889195566) (lf 32123999887) (lf 32123999887)) (node (lf 7825252091006094) (lf 34415151172) (lf 7825252091006094) (lf 7825252091006094)) (lf 6597710727469374510)) (node (node (lf 23529857679) (lf 66160252) (lf 23529857679) (lf 23529857679)) (node (lf 50687669) (lf 34146942036) (lf 50687669) (lf 50687669)) (node (lf 60951) (lf 16244131530764) (lf 60951) (lf 60951)) (lf 34021427925)) (node (node (lf 48050839) (lf 25807585296) (lf 48050839) (lf 48050839)) (node (lf 34276212383) (lf 26868748328) (lf 34276212383) (lf 34276212383)) (node (lf 48719) (lf 8316453114640420) (lf 48719) (lf 48719)) (lf 130687)) (node (node (lf 15692243223684) (lf 20426280984) (lf 15692243223684) (lf 15692243223684)) (node (lf 27030030985) (lf 16520352677966) (lf 27030030985) (lf 27030030985)) (node (lf 16267907625) (lf 31193092176) (lf 16267907625) (lf 16267907625)) (lf 203069))) (node (node (node (lf 43851399) (lf 51191824) (lf 43851399) (lf 43851399)) (node (lf 48064147) (lf 32259498036) (lf 48064147) (lf 48064147)) (node (lf 15187876425) (lf 25537051656) (lf 15187876425) (lf 15187876425)) (lf 8953355324476622)) (node (node (lf 2285640201) (lf 33874049064) (lf 2285640201) (lf 2285640201)) (node (lf 65895083) (lf 14177439076382) (lf 65895083) (lf 65895083)) (node (lf 111193) (lf 7329639273875476) (lf 111193) (lf 111193)) (lf 66973415)) (node (node (lf 14863981684872) (lf 8947707548285968) (lf 14863981684872) (lf 14863981684872)) (node (lf 67470013) (lf 8458428896812078) (lf 67470013) (lf 67470013)) (node (lf 118467) (lf 32792700966) (lf 118467) (lf 118467)) (lf 34560926401)) (node (node (lf 14103628297) (lf 20432601112) (lf 14103628297) (lf 14103628297)) (node (lf 8177645701662856) (lf 28369779724) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248651) (lf 17617465669682) (lf 62248651) (lf 62248651)) (lf 216393))) (node (node (node (lf 20573393541) (lf 51206188) (lf 20573393541) (lf 20573393541)) (node (lf 47539877) (lf 27699223616) (lf 47539877) (lf 47539877)) (node (lf 32401365705) (lf 8600947992350728) (lf 32401365705) (lf 32401365705)) (lf 34557255405)) (node (node (lf 13380115) (lf 26222837824) (lf 13380115) (lf 13380115)) (node (lf 16793233965) (lf 13215371132958) (lf 16793233965) (lf 16793233965)) (node (lf 63069) (lf 8315763772384276) (lf 63069) (lf 63069)) (lf 66451179)) (node (node (lf 15281266963598) (lf 7262018771392528) (lf 15281266963598) (lf 15281266963598)) (node (lf 30791801541) (lf 7262023871666230) (lf 30791801541) (lf 30791801541)) (node (lf 30722629) (lf 32793749546) (lf 30722629) (lf 30722629)) (lf 206089)) (node (node (lf 14641550885) (lf 33864349726) (lf 14641550885) (lf 14641550885)) (node (lf 5984585725245949964) (lf 16247770109988) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 6561611630829422636) (lf 17624984512572) (lf 6561611630829422636) (lf 6561611630829422636)) (lf 207763)))) (node (node (node (node (lf 75403) (lf 216433) (lf 75403) (lf 75403)) (node (lf 14910510631) (lf 26888671276) (lf 14910510631) (lf 14910510631)) (node (lf 6020685853485732934) (lf 131283) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 8882986311862444)) (node (node (lf 9434640309819908) (lf 55674452) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 10915272581735446) (lf 33876408396) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 29718055573) (lf 51415052) (lf 29718055573) (lf 29718055573)) (lf 8813030826419378)) (node (node (lf 12389946041476) (lf 17487010528368) (lf 12389946041476) (lf 12389946041476)) (node (lf 8470158879) (lf 16516862994472) (lf 8470158879) (lf 8470158879)) (node (lf 113245) (lf 26349701156) (lf 113245) (lf 113245)) (lf 34560404157)) (node (node (lf 91811) (lf 27688737816) (lf 91811) (lf 91811)) (node (lf 102985) (lf 17343110508608) (lf 102985) (lf 102985)) (node (lf 64872167) (lf 67205180) (lf 64872167) (lf 64872167)) (lf 197931))) (node (node (node (lf 51712645) (lf 212349) (lf 51712645) (lf 51712645)) (node (lf 32128196239) (lf 45662254) (lf 32128196239) (lf 32128196239)) (node (lf 107089) (lf 34422242926) (lf 107089) (lf 107089)) (lf 34288819943)) (node (node (lf 27824823947) (lf 14044987168798) (lf 27824823947) (lf 27824823947)) (node (lf 25817606296) (lf 66649184) (lf 25817606296) (lf 25817606296)) (node (lf 111303) (lf 16799258171404) (lf 111303) (lf 111303)) (lf 17350255036628)) (node (node (lf 48053911) (lf 28491950096) (lf 48053911) (lf 48053911)) (node (lf 50159263) (lf 6415948325611564) (lf 50159263) (lf 50159263)) (node (lf 130783) (lf 8599302482993188) (lf 130783) (lf 130783)) (lf 13449173378055230)) (node (node (lf 5299825134215644166) (lf 12527377345560) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31327621829) (lf 17488603052152) (lf 31327621829) (lf 31327621829)) (node (lf 32407669449) (lf 67215440) (lf 32407669449) (lf 32407669449)) (lf 211265))) (node (node (node (lf 6977933276680327) (lf 14044983498768) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 92725) (lf 25817546806) (lf 92725) (lf 92725)) (node (lf 15187876369) (lf 31711090696) (lf 15187876369) (lf 15187876369)) (lf 8953355323415726)) (node (node (lf 10876100105) (lf 13770113454126) (lf 10876100105) (lf 10876100105)) (node (lf 47011483) (lf 17475986542622) (lf 47011483) (lf 47011483)) (node (lf 23374361) (lf 8314939138657300) (lf 23374361) (lf 23374361)) (lf 13237654830239832)) (node (node (lf 81563) (lf 8878438315219984) (lf 81563) (lf 81563)) (node (lf 102083) (lf 13218330214452) (lf 102083) (lf 102083)) (node (lf 120483) (lf 8386959566732326) (lf 120483) (lf 120483)) (lf 34560669888)) (node (node (lf 10492233332577826) (lf 23126890526) (lf 10492233332577826) (lf 10492233332577826)) (node (lf 61709003) (lf 32804497420) (lf 61709003) (lf 61709003)) (node (lf 62772907) (lf 8319478650687538) (lf 62772907) (lf 62772907)) (lf 210255))) (node (node (node (lf 10464723799172) (lf 51210292) (lf 10464723799172) (lf 10464723799172)) (node (lf 32930883237) (lf 50393152) (lf 32930883237) (lf 32930883237)) (node (lf 16520780028104) (lf 37231628) (lf 16520780028104) (lf 16520780028104)) (lf 34557255377)) (node (node (lf 47001235) (lf 14183106911304) (lf 47001235) (lf 47001235)) (node (lf 50690741) (lf 8458014432464926) (lf 50690741) (lf 50690741)) (node (lf 63003) (lf 17617457805332) (lf 63003) (lf 63003)) (lf 130811)) (node (node (lf 17055257) (lf 8458424870280208) (lf 17055257) (lf 17055257)) (node (lf 8036632798268098) (lf 7191381591232576) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 64344805) (lf 8600952555753514) (lf 64344805) (lf 64344805)) (lf 202005)) (node (node (lf 8199096845) (lf 47212584) (lf 8199096845) (lf 8199096845)) (node (lf 31864494795) (lf 55399466) (lf 31864494795) (lf 31864494795)) (node (lf 32408721101) (lf 17620154753092) (lf 32408721101) (lf 32408721101)) (lf 217441))))) (node (node (node (node (node (lf 5639) (lf 202083) (lf 5639) (lf 5639)) (node (lf 31855040165) (lf 54041640) (lf 31855040165) (lf 31855040165)) (node (lf 31867640517) (lf 58554428) (lf 31867640517) (lf 31867640517)) (node (lf 34020383461) (lf 17623916009552) (lf 34020383461) (lf 34020383461))) (node (node (lf 13764334260868) (lf 50366016) (lf 13764334260868) (lf 13764334260868)) (node (lf 47532693) (lf 28506630216) (lf 47532693) (lf 47532693)) (node (lf 43603) (lf 43010060) (lf 43603) (lf 43603)) (lf 17624595028200)) (node (node (lf 11422413333) (lf 16520106008652) (lf 11422413333) (lf 11422413333)) (node (lf 66419373) (lf 8458426749328414) (lf 66419373) (lf 66419373)) (node (lf 113307) (lf 17623363407892) (lf 113307) (lf 113307)) (lf 13378667733375068)) (node (node (lf 17052177) (lf 8953342545420304) (lf 17052177) (lf 17052177)) (node (lf 20746823) (lf 7262025213843520) (lf 20746823) (lf 20746823)) (node (lf 62245541) (lf 31722100786) (lf 62245541) (lf 62245541)) (lf 220441))) (node (node (node (lf 3412485) (lf 203659) (lf 3412485) (lf 3412485)) (node (lf 10633245832530958) (lf 32257400876) (lf 10633245832530958) (lf 10633245832530958)) (node (lf 28105873039) (lf 34418287666) (lf 28105873039) (lf 28105873039)) (lf 122479)) (node (node (lf 10615537167) (lf 62998128) (lf 10615537167) (lf 10615537167)) (node (lf 48064151) (lf 54063182) (lf 48064151) (lf 48064151)) (node (lf 8600134121530516) (lf 64022540) (lf 8600134121530516) (lf 8600134121530516)) (lf 16271067733)) (node (node (lf 77335) (lf 6765864145661968) (lf 77335) (lf 77335)) (node (lf 50691759) (lf 16517131430952) (lf 50691759) (lf 50691759)) (node (lf 32815701) (lf 32792176676) (lf 32815701) (lf 32815701)) (lf 34021431997)) (node (node (lf 5263726381305709572) (lf 33862776856) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 14112033289) (lf 8458432386473032) (lf 14112033289) (lf 14112033289)) (node (lf 8671741968485542) (lf 31993683006) (lf 8671741968485542) (lf 8671741968485542)) (lf 207155))) (node (node (node (lf 10228231) (lf 211867) (lf 10228231) (lf 10228231)) (node (lf 16380782791822) (lf 24474840116) (lf 16380782791822) (lf 16380782791822)) (node (lf 13040393801) (lf 19094576136) (lf 13040393801) (lf 13040393801)) (lf 32409231023)) (node (node (lf 6132957785691270) (lf 17339227109406) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 50423960) (lf 66649208) (lf 50423960) (lf 50423960)) (node (lf 108183) (lf 31175790606) (lf 108183) (lf 108183)) (lf 17350251358388)) (node (node (lf 6564361) (lf 34129116176) (lf 6564361) (lf 6564361)) (node (lf 34275679903) (lf 12530061700140) (lf 34275679903) (lf 34275679903)) (node (lf 118501) (lf 17624978221092) (lf 118501) (lf 118501)) (lf 9024756340350174)) (node (node (lf 15829952974498) (lf 8457463871340568) (lf 15829952974498) (lf 15829952974498)) (node (lf 31327621769) (lf 14525078206472) (lf 31327621769) (lf 31327621769)) (node (lf 32273451208) (lf 32005741676) (lf 32273451208) (lf 32273451208)) (lf 222127))) (node (node (node (lf 4757210232804084740) (lf 51195928) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 15717393957) (lf 47759414) (lf 15717393957) (lf 15717393957)) (node (lf 6056784125626454032) (lf 7331286930716680) (lf 6056784125626454032) (lf 6056784125626454032)) (lf 15195755089)) (node (node (lf 21242377) (lf 17343527843892) (lf 21242377) (lf 21242377)) (node (lf 17205419922586) (lf 7471477617092638) (lf 17205419922586) (lf 17205419922586)) (node (lf 31765017) (lf 27956125716) (lf 31765017) (lf 31765017)) (lf 25854794059864)) (node (node (lf 16530967) (lf 7190825392963600) (lf 16530967) (lf 16530967)) (node (lf 5840189336398889988) (lf 24190697524) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117349) (lf 25277528106) (lf 117349) (lf 117349)) (lf 203659)) (node (node (lf 61692587) (lf 26885001246) (lf 61692587) (lf 61692587)) (node (lf 105037) (lf 14526155098132) (lf 105037) (lf 105037)) (node (lf 15195231821) (lf 7331843665856572) (lf 15195231821) (lf 15195231821)) (lf 211285)))) (node (node (node (node (lf 75397) (lf 207213) (lf 75397) (lf 75397)) (node (lf 16243074880676) (lf 61480) (lf 16243074880676) (lf 16243074880676)) (node (lf 16247379040970) (lf 60925544) (lf 16247379040970) (lf 16247379040970)) (node (lf 34020383405) (lf 17623922301032) (lf 34020383405) (lf 34020383405))) (node (node (lf 53288587) (lf 53560908) (lf 53288587) (lf 53288587)) (node (lf 32932981413) (lf 33875359816) (lf 32932981413) (lf 32932981413)) (node (lf 108179) (lf 44585996) (lf 108179) (lf 108179)) (lf 17624594501840)) (node (node (lf 24333593235) (lf 28505337940) (lf 24333593235) (lf 24333593235)) (node (lf 97855) (lf 21237907486) (lf 97855) (lf 97855)) (node (lf 108235) (lf 8314941286140964) (lf 108235) (lf 108235)) (lf 13378666925963324)) (node (node (lf 18979) (lf 23125317656) (lf 18979) (lf 18979)) (node (lf 54366919) (lf 8458431312731200) (lf 54366919) (lf 54366919)) (node (lf 29151847) (lf 25550683196) (lf 29151847) (lf 29151847)) (lf 207141))) (node (node (node (lf 9705989) (lf 215971) (lf 9705989) (lf 9705989)) (node (lf 23533014671) (lf 24204830766) (lf 23533014671) (lf 23533014671)) (node (lf 32132404879) (lf 15972898492476) (lf 32132404879) (lf 32132404879)) (lf 17074802223)) (node (node (lf 21378702983) (lf 66123811) (lf 21378702983) (lf 21378702983)) (node (lf 48058007) (lf 32267886676) (lf 48058007) (lf 48058007)) (node (lf 61017) (lf 13494268229644) (lf 61017) (lf 61017)) (lf 6705727163172169780)) (node (node (lf 40185491) (lf 23391656976) (lf 40185491) (lf 40185491)) (node (lf 34276212407) (lf 25795002408) (lf 34276212407) (lf 34276212407)) (node (lf 66435789) (lf 8315765919867940) (lf 66435789) (lf 66435789)) (lf 9024618898766012)) (node (node (lf 12392634598532) (lf 7258858749180952) (lf 12392634598532) (lf 12392634598532)) (node (lf 5912387943877872648) (lf 16520084242508) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 16270021193) (lf 31189946436) (lf 16270021193) (lf 16270021193)) (lf 219447))) (node (node (node (lf 43848327) (lf 219519) (lf 43848327) (lf 43848327)) (node (lf 24609384083) (lf 27696077876) (lf 24609384083) (lf 24609384083)) (node (lf 13040393745) (lf 8314937528044552) (lf 13040393745) (lf 13040393745)) (lf 34288291503)) (node (node (lf 7259959083474566) (lf 26222821416) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 49637019) (lf 13215362732062) (lf 49637019) (lf 49637019)) (node (lf 102039) (lf 22050523156) (lf 102039) (lf 102039)) (lf 33353271)) (node (node (lf 40184457) (lf 7258857675439120) (lf 40184457) (lf 40184457)) (node (lf 42966744124) (lf 17477865631788) (lf 42966744124) (lf 42966744124)) (node (lf 117411) (lf 25544916006) (lf 117411) (lf 117411)) (lf 8989227831901374)) (node (node (lf 5513169417) (lf 8880500973279256) (lf 5513169417) (lf 5513169417)) (node (lf 8177095005538440) (lf 108044) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29152811) (lf 67230830) (lf 29152811) (lf 29152811)) (lf 204101))) (node (node (node (lf 20573393543) (lf 83496) (lf 20573393543) (lf 20573393543)) (node (lf 15719492117) (lf 34139077686) (lf 15719492117) (lf 15719492117)) (node (lf 32401366729) (lf 8176261622958088) (lf 32401366729) (lf 32401366729)) (lf 25303962931280)) (node (node (lf 54600334) (lf 17341778556982) (lf 54600334) (lf 54600334)) (node (lf 8740170285) (lf 12528182651934) (lf 8740170285) (lf 8740170285)) (node (lf 29180924056) (lf 67184660) (lf 29180924056) (lf 29180924056)) (lf 33355371)) (node (node (lf 25677346447) (lf 8950044010512400) (lf 25677346447) (lf 25677346447)) (node (lf 27567426181) (lf 13218598649910) (lf 27567426181) (lf 27567426181)) (node (lf 27576869) (lf 31183130666) (lf 27576869) (lf 27576869)) (lf 222127)) (node (node (lf 88621) (lf 41467934) (lf 88621) (lf 88621)) (node (lf 14649952781) (lf 55396388) (lf 14649952781) (lf 14649952781)) (node (lf 15195216429) (lf 17620152655932) (lf 15195216429) (lf 15195216429)) (lf 213335)))) (node (node (node (node (lf 75399) (lf 211313) (lf 75399) (lf 75399)) (node (lf 31724755620) (lf 24204306476) (lf 31724755620) (lf 31724755620)) (node (lf 14919441991) (lf 62504558) (lf 14919441991) (lf 14919441991)) (lf 31869737645)) (node (node (lf 10346570253) (lf 54041667) (lf 10346570253) (lf 10346570253)) (node (lf 8470160935) (lf 53526604) (lf 8470160935) (lf 8470160935)) (node (lf 6128138514200037396) (lf 46687244) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 64349875)) (node (node (lf 28628560517) (lf 34142485600) (lf 28628560517) (lf 28628560517)) (node (lf 8740691487) (lf 17478134029352) (lf 8740691487) (lf 8740691487)) (node (lf 104091) (lf 23933772836) (lf 104091) (lf 104091)) (lf 34023009005)) (node (node (lf 84643) (lf 25809682456) (lf 84643) (lf 84643)) (node (lf 54365831) (lf 8881056097806400) (lf 54365831) (lf 54365831)) (node (lf 64869095) (lf 31724722236) (lf 64869095) (lf 64869095)) (lf 207143))) (node (node (node (lf 18106885) (lf 199555) (lf 18106885) (lf 18106885)) (node (lf 25681546895) (lf 27426068526) (lf 25681546895) (lf 25681546895)) (node (lf 8389164252632206) (lf 34415157328) (lf 8389164252632206) (lf 8389164252632206)) (lf 34288819947)) (node (node (lf 27824824975) (lf 66668158) (lf 27824824975) (lf 27824824975)) (node (lf 48065177) (lf 62972000) (lf 48065177) (lf 48065177)) (node (lf 6165082517612825622) (lf 34411153420) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34021427893)) (node (node (lf 41758355) (lf 26881331216) (lf 41758355) (lf 41758355)) (node (lf 50163375) (lf 27674057768) (lf 50163375) (lf 50163375)) (node (lf 65119) (lf 8597928093448228) (lf 65119) (lf 65119)) (lf 13449173917031518)) (node (node (lf 8034429470852228) (lf 20432572440) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 31327621831) (lf 28485664852) (lf 31327621831) (lf 31327621831)) (node (lf 6489413298765219880) (lf 31729965136) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 207165))) (node (node (node (lf 52240007) (lf 13421542128656) (lf 52240007) (lf 52240007)) (node (lf 63794867) (lf 47247412) (lf 63794867) (lf 63794867)) (node (lf 10891858449) (lf 26342361096) (lf 10891858449) (lf 10891858449)) (lf 8953355324476590)) (node (node (lf 4464141) (lf 34142485544) (lf 4464141) (lf 4464141)) (node (lf 50161323) (lf 21231587358) (lf 50161323) (lf 50161323)) (node (lf 25473621) (lf 8314801699702804) (lf 25473621) (lf 25473621)) (lf 66973367)) (node (node (lf 79387) (lf 17474107494416) (lf 79387) (lf 79387)) (node (lf 34410429628) (lf 23385391150) (lf 34410429628) (lf 34410429628)) (node (lf 118435) (lf 67193894) (lf 118435) (lf 118435)) (lf 34560402113)) (node (node (lf 20354934524936) (lf 8882974874460184) (lf 20354934524936) (lf 20354934524936)) (node (lf 104011) (lf 29980392460) (lf 104011) (lf 104011)) (node (lf 62248619) (lf 17617734106162) (lf 62248619) (lf 62248619)) (lf 218441))) (node (node (node (lf 27015844485) (lf 45696558) (lf 27015844485) (lf 27015844485)) (node (lf 47539861) (lf 28504533056) (lf 47539861) (lf 47539861)) (node (lf 28105347729) (lf 17623360262152) (lf 28105347729) (lf 28105347729)) (lf 32409246417)) (node (node (lf 39660179) (lf 16518487007296) (lf 39660179) (lf 39660179)) (node (lf 21723960600620) (lf 8457464676646942) (lf 21723960600620) (lf 21723960600620)) (node (lf 42571) (lf 8597238751192084) (lf 42571) (lf 42571)) (lf 129787)) (node (node (lf 15281266961550) (lf 14038125811728) (lf 15281266961550) (lf 15281266961550)) (node (lf 28642216581) (lf 24459132982) (lf 28642216581) (lf 28642216581)) (node (lf 30722597) (lf 67195946) (lf 30722597) (lf 30722597)) (lf 203021)) (node (node (lf 8199099917) (lf 34132786206) (lf 8199099917) (lf 8199099917)) (node (lf 5984586550283113484) (lf 34415134756) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 6561189211801688108) (lf 17618542561342) (lf 6561189211801688108) (lf 6561189211801688108)) (lf 211297)))) (node (node (node (node (lf 83595) (lf 218023) (lf 83595) (lf 83595)) (node (lf 8468057615) (lf 27425544236) (lf 8468057615) (lf 8468057615)) (node (lf 6020121941324106766) (lf 131295) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 8460567284127916)) (node (node (lf 73231) (lf 49187) (lf 73231) (lf 73231)) (node (lf 10915271640894486) (lf 34144844876) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 32941386389) (lf 54566924) (lf 32941386389) (lf 32941386389)) (lf 125557)) (node (node (lf 14588969297028) (lf 33874049144) (lf 14588969297028) (lf 14588969297028)) (node (lf 17062194735) (lf 24190674984) (lf 17062194735) (lf 17062194735)) (node (lf 25475669) (lf 27960320036) (lf 25475669) (lf 25475669)) (lf 34560400093)) (node (node (lf 84517) (lf 28494047256) (lf 84517) (lf 84517)) (node (lf 10890808901) (lf 7262026287585352) (lf 10890808901) (lf 10890808901)) (node (lf 62770887) (lf 26356516926) (lf 62770887) (lf 62770887)) (lf 203051))) (node (node (node (lf 43330181) (lf 213919) (lf 43330181) (lf 43330181)) (node (lf 13080233331854) (lf 32257925166) (lf 13080233331854) (lf 13080233331854)) (node (lf 10892384841) (lf 34423809652) (lf 10892384841) (lf 10892384841)) (lf 32409243343)) (node (node (lf 23529856647) (lf 14594742986782) (lf 23529856647) (lf 23529856647)) (node (lf 50425012) (lf 62976112) (lf 50425012) (lf 50425012)) (node (lf 126681) (lf 34421659660) (lf 126681) (lf 126681)) (lf 17350255036596)) (node (node (lf 48049799) (lf 37797904) (lf 48049799) (lf 48049799)) (node (lf 66944687) (lf 7049267027929132) (lf 66944687) (lf 66944687)) (node (lf 114335) (lf 17620146364452) (lf 114335) (lf 114335)) (lf 34560931567)) (node (node (lf 24607805063) (lf 8949357889481752) (lf 24607805063) (lf 24607805063)) (node (lf 28104297097) (lf 28355598344) (lf 28104297097) (lf 28104297097)) (node (lf 16524007557320) (lf 31736256616) (lf 16524007557320) (lf 16524007557320)) (lf 213313))) (node (node (node (lf 70153) (lf 16518884679696) (lf 70153) (lf 70153)) (node (lf 8201201189) (lf 26891292726) (lf 8201201189) (lf 8201201189)) (node (lf 15192072777) (lf 32784836616) (lf 15192072777) (lf 15192072777)) (lf 8953285932850350)) (node (node (lf 21242383) (lf 16518892544046) (lf 21242383) (lf 21242383)) (node (lf 65889963) (lf 11840987879454) (lf 65889963) (lf 65889963)) (node (lf 25473609) (lf 22855832596) (lf 25473609) (lf 25473609)) (lf 25854794590312)) (node (node (lf 79507) (lf 8948807059921936) (lf 79507) (lf 79507)) (node (lf 104131) (lf 8879680097648692) (lf 104131) (lf 104131)) (node (lf 124611) (lf 8317003138893862) (lf 124611) (lf 124611)) (lf 17695063007424)) (node (node (lf 5372023466279846922) (lf 23395327006) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 53843595) (lf 58530830) (lf 53843595) (lf 53843595)) (node (lf 65918635) (lf 17623371272242) (lf 65918635) (lf 65918635)) (lf 215375))) (node (node (node (lf 7047339141565572) (lf 47793718) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 32930883221) (lf 33873262656) (lf 32930883221) (lf 32930883221)) (node (lf 14390073069712) (lf 16786641656844) (lf 14390073069712) (lf 14390073069712)) (lf 34557254377)) (node (node (lf 47003283) (lf 26894725192) (lf 47003283) (lf 47003283)) (node (lf 50690733) (lf 13765133242398) (lf 50690733) (lf 50690733)) (node (lf 114397) (lf 17617726241812) (lf 114397) (lf 114397)) (lf 128755)) (node (node (lf 25443865) (lf 14175571057680) (lf 25443865) (lf 25443865)) (node (lf 8036082504795268) (lf 7261750335934528) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61196997) (lf 25279625266) (lf 61196997) (lf 61196997)) (lf 205077)) (node (node (lf 14645746213) (lf 47737896) (lf 14645746213) (lf 14645746213)) (node (lf 31863445189) (lf 58545194) (lf 31863445189) (lf 31863445189)) (node (lf 32408721069) (lf 8319481066606660) (lf 32408721069) (lf 32408721069)) (lf 218465))))) (node (node (node (node (node (lf 4650039322884967428) (lf 209251) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 31859235499) (lf 55617576) (lf 31859235499) (lf 31859235499)) (node (lf 8318658068976836) (lf 58555454) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32408718029) (lf 17624184446032) (lf 32408718029) (lf 32408718029))) (node (node (lf 71179) (lf 51216448) (lf 71179) (lf 71179)) (node (lf 64318117) (lf 52478024) (lf 64318117) (lf 64318117)) (node (lf 109267) (lf 12941289080844) (lf 109267) (lf 109267)) (lf 16593399697616)) (node (node (lf 9714463336047620) (lf 27431596108) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 34007775925) (lf 14589766969374) (lf 34007775925) (lf 34007775925)) (node (lf 114379) (lf 8601224480872468) (lf 114379) (lf 114379)) (lf 13378667733375036)) (node (node (lf 25440785) (lf 17474107535376) (lf 25440785) (lf 25440785)) (node (lf 27038279) (lf 14044568262720) (lf 27038279) (lf 27038279)) (node (lf 64342725) (lf 31990537266) (lf 64342725) (lf 64342725)) (lf 210207))) (node (node (node (lf 9703941) (lf 211321) (lf 9703941) (lf 9703941)) (node (lf 10633247847109646) (lf 45150252) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 32132931271) (lf 14526165583932) (lf 32132931271) (lf 32132931271)) (lf 17075330639)) (node (node (lf 21378702987) (lf 63014512) (lf 21378702987) (lf 21378702987)) (node (lf 64843443) (lf 33876932686) (lf 64843443) (lf 64843443)) (node (lf 8599858840176788) (lf 131084) (lf 8599858840176788) (lf 8599858840176788)) (lf 16271067701)) (node (node (lf 8139287) (lf 21244165136) (lf 8139287) (lf 8139287)) (node (lf 50691743) (lf 17479207775272) (lf 50691743) (lf 50691743)) (node (lf 32815693) (lf 67192868) (lf 32815693) (lf 32815693)) (lf 9024618900871388)) (node (node (lf 24338844293) (lf 34131213336) (lf 24338844293) (lf 24338844293)) (node (lf 14114132489) (lf 16519547371592) (lf 14114132489) (lf 14114132489)) (node (lf 119401) (lf 32798992446) (lf 119401) (lf 119401)) (lf 210231))) (node (node (node (lf 18632199) (lf 213375) (lf 18632199) (lf 18632199)) (node (lf 91699) (lf 25817022516) (lf 91699) (lf 91699)) (node (lf 15187877449) (lf 22047377416) (lf 15187877449) (lf 15187877449)) (lf 34288293583)) (node (node (lf 7258857692533894) (lf 17343522076702) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 50166451) (lf 34157427836) (lf 50166451) (lf 50166451)) (node (lf 126687) (lf 67181582) (lf 126687) (lf 126687)) (lf 126583)) (node (node (lf 9857674860046344) (lf 10877015178256) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8950050333482142) (lf 13767012290604) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 120549) (lf 22860551206) (lf 120549) (lf 120549)) (lf 9024756340341950)) (node (node (lf 15828877395078) (lf 13214572118040) (lf 15828877395078) (lf 15828877395078)) (node (lf 31329718921) (lf 15349711927304) (lf 31329718921) (lf 31329718921)) (node (lf 120427) (lf 32811051116) (lf 120427) (lf 120427)) (lf 198981))) (node (node (node (lf 4758337232222555140) (lf 26212323352) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 15717393941) (lf 32260022326) (lf 15717393941) (lf 15717393941)) (node (lf 28105874121) (lf 8175711867140104) (lf 28105874121) (lf 28105874121)) (lf 15195230801)) (node (node (lf 28089589385) (lf 13770115551286) (lf 28089589385) (lf 28089589385)) (node (lf 17205148865690) (lf 12390743697438) (lf 17205148865690) (lf 17205148865690)) (node (lf 56994505) (lf 31177363476) (lf 56994505) (lf 56994505)) (lf 128635)) (node (node (lf 16530959) (lf 7261194137665552) (lf 16530959) (lf 16530959)) (node (lf 5840189336935760900) (lf 17341499883572) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28627557) (lf 25545964586) (lf 28627557) (lf 28627557)) (lf 207763)) (node (node (lf 45962891) (lf 27421874206) (lf 45962891) (lf 45962891)) (node (lf 14651005509) (lf 16246155302932) (lf 14651005509) (lf 14651005509)) (node (lf 15195228749) (lf 8176268602279996) (lf 15195228749) (lf 15195228749)) (lf 212309)))) (node (node (node (node (lf 83589) (lf 209261) (lf 83589) (lf 83589)) (node (lf 31720821924) (lf 66123816) (lf 31720821924) (lf 31720821924)) (node (lf 16247378252996) (lf 60931688) (lf 16247378252996) (lf 16247378252996)) (node (lf 32408705709) (lf 17624996046952) (lf 32408705709) (lf 32408705709))) (node (node (lf 44906123) (lf 53577292) (lf 44906123) (lf 44906123)) (node (lf 32930876053) (lf 34143796296) (lf 32930876053) (lf 32930876053)) (node (lf 109141) (lf 12942094390284) (lf 109141) (lf 109141)) (lf 30729779)) (node (node (lf 28628560531) (lf 17345813477460) (lf 28628560531) (lf 28628560531)) (node (lf 8740695599) (lf 16513912332318) (lf 8740695599) (lf 8740695599)) (node (lf 128723) (lf 22860026916) (lf 128723) (lf 128723)) (lf 34560407285)) (node (node (lf 20003) (lf 23393754136) (lf 20003) (lf 20003)) (node (lf 60658375) (lf 14182013508672) (lf 60658375) (lf 60658375)) (node (lf 27577895) (lf 26355992636) (lf 27577895) (lf 27577895)) (lf 208165))) (node (node (node (lf 18094597) (lf 217465) (lf 18094597) (lf 18094597)) (node (lf 32123999911) (lf 24473267246) (lf 32123999911) (lf 32123999911)) (node (lf 32132402831) (lf 34418292796) (lf 32132402831) (lf 32132402831)) (lf 17074789935)) (node (node (lf 23526186631) (lf 66143868) (lf 23526186631) (lf 23526186631)) (node (lf 64843431) (lf 55636052) (lf 64843431) (lf 64843431)) (node (lf 60999) (lf 15968178829324) (lf 60999) (lf 60999)) (lf 34021435093)) (node (node (lf 41759383) (lf 24196966416) (lf 41759383) (lf 41759383)) (node (lf 25954180767) (lf 16518473613352) (lf 25954180767) (lf 25954180767)) (node (lf 33880910028) (lf 8597240898675748) (lf 33880910028) (lf 33880910028)) (lf 8918858818762940)) (node (node (lf 15692245060258) (lf 8455127409114136) (lf 15692245060258) (lf 15692245060258)) (node (lf 5912387943877871624) (lf 27411923020) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16270021161) (lf 31726819396) (lf 16270021161) (lf 16270021161)) (lf 220471))) (node (node (node (lf 52236935) (lf 221567) (lf 52236935) (lf 52236935)) (node (lf 47539859) (lf 28501387316) (lf 47539859) (lf 47539859)) (node (lf 15187877393) (lf 22852686856) (lf 15187877393) (lf 15187877393)) (lf 32138698415)) (node (node (lf 7259959083209862) (lf 51167272) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 65895091) (lf 13765120643102) (lf 65895091) (lf 65895091)) (node (lf 126615) (lf 6274108103346196) (lf 126615) (lf 126615)) (lf 66973427)) (node (node (lf 56963733) (lf 10877029858320) (lf 56963733) (lf 56963733)) (node (lf 50691773) (lf 13217518616622) (lf 50691773) (lf 50691773)) (node (lf 120551) (lf 27960844326) (lf 120551) (lf 120551)) (lf 34560932593)) (node (node (lf 14103629349) (lf 14588955371544) (lf 14103629349) (lf 14103629349)) (node (lf 8177644761352328) (lf 114188) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62773995) (lf 67233908) (lf 62773995) (lf 62773995)) (lf 209221))) (node (node (node (lf 27015844487) (lf 99880) (lf 27015844487) (lf 27015844487)) (node (lf 15717386773) (lf 26893914176) (lf 15717386773) (lf 15717386773)) (node (lf 28105872017) (lf 8316999112361992) (lf 28105872017) (lf 28105872017)) (lf 25303962406992)) (node (node (lf 27955371144) (lf 17480967322678) (lf 27955371144) (lf 27955371144)) (node (lf 16794286645) (lf 7190827272011806) (lf 16794286645) (lf 16794286645)) (node (lf 47699) (lf 6626913899537428) (lf 47699) (lf 47699)) (lf 66976507)) (node (node (lf 15277104901262) (lf 7191375148781584) (lf 15277104901262) (lf 15277104901262)) (node (lf 30791799493) (lf 8950049110786102) (lf 30791799493) (lf 30791799493)) (node (lf 28625477) (lf 31720003626) (lf 28625477) (lf 28625477)) (lf 198921)) (node (node (lf 8199099941) (lf 32253730846) (lf 8199099941) (lf 8199099941)) (node (lf 5984586550283113540) (lf 58542116) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16805841453) (lf 17623373893692) (lf 16805841453) (lf 16805841453)) (lf 214359)))) (node (node (node (node (lf 83591) (lf 213361) (lf 83591) (lf 83591)) (node (lf 89647) (lf 24472742956) (lf 89647) (lf 89647)) (node (lf 10892381711) (lf 64071284) (lf 10892381711) (lf 10892381711)) (lf 34019318445)) (node (node (lf 9434640309819914) (lf 54101582) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 10911423350197270) (lf 32265789516) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 6128983214411523092) (lf 49313804) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 64874163)) (node (node (lf 28635902613) (lf 32263434352) (lf 28635902613) (lf 28635902613)) (node (lf 17062723119) (lf 13218315528232) (lf 17062723119) (lf 17062723119)) (node (lf 128667) (lf 25275955236) (lf 128667) (lf 128667)) (lf 34560404205)) (node (node (lf 85667) (lf 26883428376) (lf 85667) (lf 85667)) (node (lf 60657287) (lf 16518473629760) (lf 60657287) (lf 60657287)) (node (lf 61198023) (lf 31993158716) (lf 61198023) (lf 61198023)) (lf 208167))) (node (node (node (lf 39129733) (lf 201607) (lf 39129733) (lf 39129733)) (node (lf 32128196263) (lf 27694505006) (lf 32128196263) (lf 32128196263)) (node (lf 8389164252630158) (lf 16799283079276) (lf 8389164252630158) (lf 8389164252630158)) (lf 32409245391)) (node (node (lf 27829019279) (lf 66684542) (lf 27829019279) (lf 27829019279)) (node (lf 50687641) (lf 61536) (lf 50687641) (lf 50687641)) (node (lf 111315) (lf 34414305292) (lf 111315) (lf 111315)) (lf 34021419701)) (node (node (lf 48049811) (lf 27418204176) (lf 48049811) (lf 48049811)) (node (lf 50163359) (lf 32241664040) (lf 50163359) (lf 50163359)) (node (lf 48671) (lf 17617461999652) (lf 48671) (lf 48671)) (lf 13449173917023294)) (node (node (lf 85543) (lf 6415533324393496) (lf 85543) (lf 85543)) (node (lf 31325523593) (lf 17345794850900) (lf 31325523593) (lf 31325523593)) (node (lf 6489131342348980264) (lf 31998401616) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 208189))) (node (node (node (lf 43855495) (lf 26210226192) (lf 43855495) (lf 43855495)) (node (lf 63792787) (lf 33870116916) (lf 63792787) (lf 63792787)) (node (lf 15192072781) (lf 27952979976) (lf 15192072781) (lf 15192072781)) (lf 8460704723606702)) (node (node (lf 10876100109) (lf 11980317154348) (lf 10876100109) (lf 10876100109)) (node (lf 50157211) (lf 16513910198302) (lf 50157211) (lf 50157211)) (node (lf 23374409) (lf 8596276678510612) (lf 23374409) (lf 23374409)) (lf 64868023)) (node (node (lf 41760403) (lf 6415532250651664) (lf 41760403) (lf 41760403)) (node (lf 35395) (lf 7050092735397940) (lf 35395) (lf 35395)) (node (lf 124651) (lf 17616120341542) (lf 124651) (lf 124651)) (lf 34560669936)) (node (node (lf 87595) (lf 17475181277208) (lf 87595) (lf 87595)) (node (lf 20748875) (lf 28371355660) (lf 20748875) (lf 20748875)) (node (lf 65920747) (lf 8599304362041394) (lf 65920747) (lf 65920747)) (lf 212301))) (node (node (node (lf 27017941637) (lf 51207214) (lf 27017941637) (lf 27017941637)) (node (lf 64318131) (lf 50380864) (lf 64318131) (lf 64318131)) (node (lf 32401365649) (lf 17623897135112) (lf 32401365649) (lf 32401365649)) (lf 34557255401)) (node (node (lf 40708755) (lf 17343530989632) (lf 40708755) (lf 40708755)) (node (lf 21732014455340) (lf 7261745772531742) (lf 21732014455340) (lf 21732014455340)) (node (lf 63059) (lf 17616115622932) (lf 63059) (lf 63059)) (lf 66975475)) (node (node (lf 7824008685366414) (lf 8458287431325712) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 30789700229) (lf 17479207796790) (lf 30789700229) (lf 30789700229)) (node (lf 26511909) (lf 8316453919946794) (lf 26511909) (lf 26511909)) (lf 206093)) (node (node (lf 14645746219) (lf 45111336) (lf 14645746219) (lf 14645746219)) (node (lf 5984586550283110412) (lf 34418280484) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 6561611424266754092) (lf 17620153180222) (lf 6561611424266754092) (lf 6561611424266754092)) (lf 213345)))) (node (node (node (node (lf 99979) (lf 219505) (lf 99979) (lf 99979)) (node (lf 14914706983) (lf 27693980716) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853485732878) (lf 14526162962482) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 8882986311850156)) (node (node (lf 6316368399) (lf 83552) (lf 6316368399) (lf 6316368399)) (node (lf 10915272581729302) (lf 28508203086) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 32939281045) (lf 60870668) (lf 32939281045) (lf 32939281045)) (lf 16271074901)) (node (node (lf 14592728181394) (lf 34142485624) (lf 14592728181394) (lf 14592728181394)) (node (lf 17062194719) (lf 14043220831272) (lf 17062194719) (lf 17062194719)) (node (lf 25475661) (lf 31181557796) (lf 25475661) (lf 25475661)) (lf 34560400061)) (node (node (lf 7125357093) (lf 39895064) (lf 7125357093) (lf 7125357093)) (node (lf 14114132551) (lf 14045642004552) (lf 14114132551) (lf 14114132551)) (node (lf 62770855) (lf 27967135806) (lf 62770855) (lf 62770855)) (lf 210223))) (node (node (node (lf 51718789) (lf 215421) (lf 51718789) (lf 51718789)) (node (lf 16380782793894) (lf 45674542) (lf 16380782793894) (lf 16380782793894)) (node (lf 13040393805) (lf 34423815796) (lf 13040393805) (lf 13040393805)) (lf 32409243311)) (node (node (lf 27824823943) (lf 26213924894) (lf 27824823943) (lf 27824823943)) (node (lf 25817606296) (lf 33885845616) (lf 25817606296) (lf 25817606296)) (node (lf 111255) (lf 34423760908) (lf 111255) (lf 111255)) (lf 17350255028404)) (node (node (lf 6414433838244998) (lf 32250060816) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 66944671) (lf 7190004517333036) (lf 66944671) (lf 66944671)) (node (lf 12391577405141072) (lf 8319476771639332) (lf 12391577405141072) (lf 12391577405141072)) (lf 34560929519)) (node (node (lf 31052357287) (lf 7050088977301528) (lf 31052357287) (lf 31052357287)) (node (lf 29178038921) (lf 29966211080) (lf 29178038921) (lf 29178038921)) (node (lf 32273452260) (lf 32004693096) (lf 32273452260) (lf 32273452260)) (lf 215361))) (node (node (node (lf 9808646661) (lf 26210267152) (lf 9808646661) (lf 9808646661)) (node (lf 8201201173) (lf 27428165686) (lf 8201201173) (lf 8201201173)) (node (lf 13040390673) (lf 67178504) (lf 13040390673) (lf 13040390673)) (lf 123505)) (node (node (lf 4463113) (lf 17480965225518) (lf 4463113) (lf 4463113)) (node (lf 13081980261530) (lf 6767377853209630) (lf 13081980261530) (lf 13081980261530)) (node (lf 31769177) (lf 23929578516) (lf 31769177) (lf 31769177)) (lf 25854794590296)) (node (node (lf 79499) (lf 8949219376785424) (lf 79499) (lf 79499)) (node (lf 100933) (lf 8458017385254964) (lf 100933) (lf 100933)) (node (lf 124579) (lf 17620146888742) (lf 124579) (lf 124579)) (lf 34560663744)) (node (node (lf 10492233063875594) (lf 24200636446) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 61710027) (lf 15349981936654) (lf 61710027) (lf 61710027)) (node (lf 61707947) (lf 8601228507404338) (lf 61707947) (lf 61707947)) (lf 216399))) (node (node (node (lf 13763258682500) (lf 51211318) (lf 13763258682500) (lf 13763258682500)) (node (lf 49638053) (lf 34141699136) (lf 49638053) (lf 49638053)) (node (lf 16520780028048) (lf 38807564) (lf 16520780028048) (lf 16520780028048)) (lf 32408720081)) (node (node (lf 7400970914441363) (lf 17481641819208) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 66421437) (lf 8458289310373918) (lf 66421437) (lf 66421437)) (node (lf 113363) (lf 8599300335509524) (lf 113363) (lf 113363)) (lf 128747)) (node (node (lf 17055249) (lf 8880637338491920) (lf 17055249) (lf 17055249)) (node (lf 8036632260609156) (lf 7472856570040384) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61196965) (lf 25548061746) (lf 61196965) (lf 61196965)) (lf 206101)) (node (node (lf 14641547789) (lf 50364456) (lf 14641547789) (lf 14641547789)) (node (lf 29717011141) (lf 55403570) (lf 29717011141) (lf 29717011141)) (node (lf 34019333837) (lf 17623912863812) (lf 34019333837) (lf 34019333837)) (lf 220075))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a35def35b9ded252c90e29589497aec2be1ee8a317adc0f27acc8f20775e8f19e9e8d74bca7674b5eaf0a9826615e5eab03c81e17a9c7967a8c99a0a95e9f3718c4e7a2de8a4174fb74228fb5760cdea1819d817a5ca6a3649e9575ec33275e5e9b18e9e6d7a5cc523368e7675c90297a3ca767a35e932398815766c90e7664edf2438edd224cb6627180c21c288921d65e8f3a78c863a45e8b336903740e90357a1ca5a3058e4d7a0c6de2505e7f1bb8085405c90e2958d6e4054cb736a8cb676a4f2319f8a763c85e7b6299a9a0e69a3179dca7a3c85c3b29e9c3977bc90e2959ded79cca5a3965e6f0dc853d79ad0963d0d03a3d05e673058a5a3975e472439ded41dcdbe3dede4641d4f0f7558f7932dcdf619c82b679785ca32d8f0d798de3636f422308c82220115e5f29e82760ad82ed796ca563975e571ec8a31794ca2a2075e4f0878045792cc863b05e4741e9051782cdaa29d8ea27825e432818a0a1715e3f2428d4224b5d5329e9d5174bc67274b5e3b140858978dcfc24145e3303980da0115e2f3548dbd78acd927535e2724286c22495e233749d61787dcbe14d4f4f4228f4d324cc923e25cbf72f8f4d786dd724135e171c28fd74228fd625a4f8b3678da62b1494b27489493e1cf8a3e15e134258fbf40e8fbd783cc1623b8819782cdde3a35e0735b8a563955e033518dbd77fc65277ec5fe1aa5df70979dc977cca7a19f9c3977bc22e2525deb2719de72d68dc5778c9ba22e8a7d777c16a7195ddb2458a31775c8e221b5dd3257875976ec5fe76e5dcf2bf835d772ca7a772498f263899e772c64e70e5dc728b8e55770c4d66985dbf14d8f534168f513c1d05a3c15dbb37a8e5576dd08a76d5d3f74f908576dcf761a65db337c8dee2b15daf2458dee34d5dab29d8df619f8e99769c16a2195da32438a522525d9f2438949766c6d22505d972bc8c35764c90e2504ffb3ff8ff9042c722268410704180120425d8f3128cd9762cc923268ac5761c49616f5d8312585c575fcc6a31d8ac5195ca7a19582760b85d470ac814e0b74f5f3e28f5d3f3dd463f35d7b2ea83d575dcfea75cd08a4215d6f2968c163965d6b29a8d9a1898e6d759c2b629e9c3a171826a09d84b1758ca6a366863e39b5d5f0df8561756cd9a1899d4d755d07a41d5d5319b827670e5d4f29a8dd274e8e6e752d076751d07a4235d433fe8ffe4185d3f4228f7574ecdd23844f230979c390d0c06a0d04edf29486d225140cf0338f2241a8edd74dcb462d089a174ccbb632a5d2f37d9d2b36a8e8d749dcfa34a80422b15ccb0cb8b467325d070cb857a15789a22d19d05748cf0a3c45d1f2c3893e3625d1b2bd8b7d745ce4a2c08c41744cb0e35e5d0f02889a1742cb2632a5d0702c838d740c6ae1f686cd73fc8223c45cfb0cd84ee34a84b173dcaf230e8a9e2df5cf31c787a173bce4a1855ceb4ef93220be94a1739cb2a2b14b1b3308b19738c7220115cdf04481311b2c6ae24886c9736ccbe2df5cd727389a1734caf22df5ccf01f893e0905ccb02c839171cc07e71c5cc72e78c35730c2be0ae804572fd08a4134ec72ab8ca9003cec60035cbb0ae85c572dcb0a30d4bbb2ee8a31411c32a13f8369405c9ce2524f4720287fa28c4f0b41a8f453b6ceda3c250032898819085cd5a0858e633b390452c6cb922c68be62a1901641a9001394ce522818e6172ccb322df47031ac870172bc0b226850431ab86ce3568f9a409904172ac0a60e35ca72c4832a143835d407ca863c9906e4014ed33b4901d311d06a3c843bf04487da31183bd728c32a0208b160d95c9f2c98b7d403ca863b4900d726cba22e98a31725cd2a35e501b38d8d793d8c1120fa85ea0ec88223d84f371ac80822c586f93bfc6b20208b161bf4ecf3b38efd208d06a3cd48172088a022054bef2fb81324068eef3f98eed3e5d04a3e5500b0ca80822c583613c5d04a3c5434b2b880620d24ecb3b2900a2a14f0f0458bb60f54c472fa8f3641a901530fcc3e2a38c45066d08a3c3419706580260665c9334a84f63605c8b7229c1d723c08a2c78375722dc223309c25721c12228c5c832b18c7a30e561f0468a3157ecb3e2e78cb9567d0564168f7d2e2cb8a56795fa2d795f556cd05e3e9d03a3e94b8b2e295b22d695ad2e2cb622d9961d2e1cb8a2a28b8571fca72716445f11797ab2ed8cad5e9d7a65ea89a171ecbba0f55c7737f8dfa2b15c4771182ee1e9c2b2011479b1e989761e65c731ac893e2c387012eccbb22eb8a3171bcd223aa8d7971acfee3f0d07a3f347e31eb87e13b5ced63f05c6729c871a1ec88ce2195c630f08485717cdea0f0860a1725c5b1c6886d715cdf63a45c5337a8e5d713c7b22034cb729d8daa37d8e9a11985c932cccb62a78cb1712cdae2b14fc72ef8a31170cf9241b8fc516fc5c228b85bd711c26a0ab82ed710c4720e54c232ff8c222b15c3f3008c262b15c3b0ad82e170dc9ca36f5c332ad8a8e01e836970bc1f212c5c2b0c68341) (ReplayFast.packedGroup 6 0x3148e75834c11601160cf2bc8e51832c18621c60c70459c7972dcbaa72d60c334a8d8182fc6ba28c60bb1948c8671560b7320886182cc99e0bb60af04583d582ac2b676060a73648dbd828cb9e2b1609f37d85c5826c47232b60973748d923828db63308e693e7cf9e3c74c976d889226764c8f3258c8e2b160937679d92393822a823cb061be608b0ac81760b760871cc89a1370cdc224960833f8906125ac2567888d9a25a909181fcaa235e607b1ee881d81dcd2635e607337d8e9981bc9961e8606b237a0671c68861818cb5e372605f27c87e9816c4665ea5f333029f31815c97a26782a5814cc1623b8d19813ca2a206604b1c29dd57e5ca3a26a88a21b09f95811c162011417b0bb817305c817a01144930298491810cb667b5603f7fe8e5d80ecdea1818e5d713c8d271360372f18e4d80cc4aa34d602f3669f8580acb161c060273ef8ff5808c87e775601f1c688fd806c7961af8929805cb9e30e60131af8d3a764600f1a182e1802cc16239880e2898e5d801cfbe4258e75800de6224b5fff26782e17feca262075ff736a86863a65ff33749fdb3649fd97fbc67e7facdf63a3410b02881097f9defa28c5fe3270820a7db5fdf3148e717f6cc4e39a5fd701d88157f4c9f239a5fcf0f385c97f2c7be31b88617e7cd92374896a3f8909241f90627e75fc73749fc33648e697efc5ba28c5fbb7589e1a70d4fdb24287a21e687061af8fda3f08925126c03608d426f09b84997c9df262495fb73648e6d216cbb221687c57ecc71a2195faf1ee88117eac70a20e5fa72c08c357e8c7b628c505b09e90597e7ce6a36d8e0a3128b4e7e6cbc63435c6b71a89257dbca3a3549f6d7e5c92a3f09f933fb8a613b5ced640f5f8f09a80457e2cd927e1cdd239b5f830ad82dd126c49a07f5f7f2c386f97dede362495f771ec8861362c70a2104d7f3628a9235f5f7328e8d427dbca6271a892d7dac26a07f5f672ec8cad7d8cdaa3a35f137c48db57cdc0822c583697c4c95e1d45ed32d68dc97a6cdde3a25dff7cd8e89775c7ae20d5d273ed8835740c9f23855c8f01f86f9720c7b22195c47314863a39d5c431fd8a31415d056345409f024809e219508b01b8076251507b09e906f02789a141ac07a253505b09b8045250c90e25050572e79c810efcade0ef50432b990413d8c3223d8504b29e9c4540ec9d67c4502726b9ed1404cd9a7a650070cd9d253ffca727754fe73a89dfd0d0caee0d04a7f2b79d011b1c3a2723434b0c68349124c32e71043270c984910ddc31e0dd43bb0c883b90ecc3220ec43b70c883b51abc6ae1b146cf1ab86cd20eca6620e492f242892d249c90a2494a632988a7d39bca6a39b42d329b82d139cca6a39c4e6b29a8e69211ca662114843299884120dca6620d483f299883d0d1c31a0d14fe33ff8fe13eacffe3ea4ef74128ef53b8d04a3b84a8741b8a853e4d06e3e44fb340e8fb13ccd03a3cc496b41689693f7d05a4154faf41e8fad3cfd08a3cf4f733dc90113e7cf723e74ee73f98ee53bed0263be400f41a800d2a1d0062a1496b3f789693f8cfe225a4fdb3f68969778ca62778501b2bd90197d7c4ee34a81f615284b1766c9ce2949d997d6c25e0b84e7729a8e7570dcd9670d5e832959e817bac9d67ba5db72369db572ac32e72a5c932c49c91117cb3e1175c7b0cc9c79715ca76715436b0ca83690d9c32a0d946f71ac86f51bfc6b21bf4d372458d3507fc91a07f435f0ca835d0d8c32a0d8435b0ca83590e4c32e0e443970cb83950e3c32e0e3438b0cb83890e1c32e0e149532438951251c90e251494f243894d1f1c6ba1f146fb1ac86f9219ca7221947331ad87310f5c3320f5486b29c8869218ca72218486f29c886d21cca7221c4e9b29d8e993a2ca763a24e9329d8e9112cc33612c5c2f0cd9c2d0baca7a0ba42df29e82dd0b8ca7a0b84e8f29d8e8d3a5ca763a55e5f19b9e5d782c65a7825daf3679dad7d5c25a0a95ed322a9ed10bbca7a0bb5f531c789a17d3c8ae2f49c097d2c71a23787a17d1c1667d0c2b619d82e729e82e57cfde1a36f5f3b2a88b7d7c2ca423748d927c25e832438d667a05f373598d5e75f5f332fc8f897cbcb2a2e05f2b29c871a2685d4729e9d457c9c6be1e55f23248982d7c7c6be2f18815370de363705f1b053815a0115f171e687962bd8b2e2df5f1323c80f20a9899a1e85f0b26f9f097c3cd9636f5f0b41d8e117c1c88a7b0559f56786997c0c8ba3365dcf0ca9dcd7bfc9c62d98dc57becde63788ac57bdca0a28b8e5d3e8d05a3e85ef33028bf22b15eef23c9ea97bac25e03c82a576dcc8a716508776d90857b9cdc64139ee34228a6a4218e6d7b7dd423715edb0978a7a05981de0b780da03982ae1e95da729e871a2379da57b5cd963715ed32d980c21b0875d77bc9d277b5d2b29e868674a5c5b29e9c597b3c7b22065c5b0619c5924ac90a24a5ecb1eb87e9250c94276686de30e5ec72d79b857b0c70a1d65ebf337905641690317a3cdea)) (q (ReplayFast.packedGroup 6 0x5fc97860e697dd10ee3962858a12172a3968e8a35e3dc97f210e980d8e8e396603991f29e991d8e7d31e0be93b98e5ce0229da3968e6ceb660e63971a898398cec09a0e358730268385617c09a2cc838d57ed8726174f2f57e841a3cb8f728e455fb29c8a768ce95fa8e4d7de607839e5fc638f8e395b618d964d8e3c64218e95958cae32a8da638b1cd88f58e1c3c2105635f60aa35e603638329e93c58dfd3da0c5924d8dec2fe0c192798ddd3d231793b98dcca1628485c58dbc38e00c8ac58dad3fe29ea3674eca3630c194118c7c45a8c7635f10b844610f97ba8c797f18d6cb3e0e3635729d8ebd8d4ca7229ea34f024819d8d2c46a067634724fa1458d0c6923af633f29d8ead8cecb2629c8a762e78ce232963373018ac58cac5728ca4f7329c8a762ed8b3e32e4f2f29c8a762ed8b2632e4b6f2db8f723cb632b8cda32a504633729e93b18ccd4128cbd3b28cac2fa4c5632713985cd8c8cb3e72a631f29c8a7a04580a606749674ed85334c682fa511452f14c896614b631b045845a0f5609b2e78b3e33a885282663170169c298c4c4660f5618b197a1898c3cc5e39c630b1c2888a20e6307225883d8c0cd2a12c574b5d2974222297555cec8ae5ce573f220888e5cf573b22588ba5ce574b21f88a25d262ff2e78c318bec86221c81ce2414c7b31e872621862f729487b22348c0e1b9880d7f9ca5a7f962f31e08afa01d86fd1dbc99a1db82a58bbc9ba2228a618bac4426a762e726e8b1b2908a612b3cace2c662e3029a2558b7d0964268fbe3fe88362558a618b6c9d2039822a0a962d764b9a2e0ff9b298b4c0762be87821be62cf2ea8b0a1028c398b2d14e2d691158b1d56e8a493e188bcd9288b519f2d790cf0dc9aa142bd0ae467830e43362c340d8ff58afca5629687018a5d5122d794011f8c8a21f856375058b5a500563358d8b5a58c58978a583a60e798958a5e29662362bb0fd839e6455aef69383f66535a6769283f66525a272c4850e3605a236c9993e0fd9a3d658c06e040591f0b393b9643d962688991e0f9990d688c3f268859636589a660f89aed649d9260fa83f6689592764983de64462b72c28e518acc01600d82398abc01200a82398aac9be22ba1158a9c39e68b62a33389cd18a7cb120d7629b8338b7d688c3fe6885a131329a11844e11237162970e89a158a4c2fa4d1628f00d82418a2d92a0f89a2984fcb0a0d744932cf84912cacb2a36c537b399937a84f62872958c0a3598e4d8a0ca3e298627f1999f1989eca3e22b8a6189dca3e2288a6105dc17e05d804589ccd3a766626f3468852342626b7669495899c07a25460f3282a0f225362632d3a1f9897c07a0208945896ca8e32b62570e58da62cf8e9927ac9ea20d60c783185c5894cd2a893cb0235e6243764a242767624b35e8b0e25162477679d9207ca24301f823588fca0628285c988ec3c2106623723c8f3588ccdd288bcdbe7868e6988add360e5622721b886a2668a2a0bb4edf2738edd888cba61f1621f2a78b79886cea619986a97c6e1d27c687a787482ea0b982721e962173e28e95884c1520578045883ddb2324ce8e3248e91882ce0a04aa05d881cf723c75f9317fa1851f8c6c228e87e23eb9f91880c64e0ad85c587fc2b60b961fb25f899a1e761f723a879987cc80e2899e8587bc72a058886587acea277e61e70be93bd878d4ce22594c1877c30249161db2ab8d81848cd9284861d73aa9d6d874c2ae09a82e1873cd9a14d61cb23c81e1871c6521aa5f6b0ab9f69870c64e0b961bf09a9dc986ecdbe3de8e1986dc3c210861b32968c2e39661af0ab8a3186ac85223f61a721fa1a31eb883d867cc1a396619b0f085bd865cdea17161930ae84b17e3c2727e3618f17e86a9862c1660b9618719386a9860c25209393c185fcd9636494d985ec65e05982e9820e0823715e172999e1585dcc1a394617306182e585bcaae30e616b365a0f53c5cf163ba61672f88e155bccd9636496f15b1cd4635096c5858cc1a10a615f857a1626b283f664661630f783e264b615f68b990a0fa9a1d856caa236061576cc994a0fa9ae5854c07a853cb120da614b2d69e954e7c9be4e7614701f8701850c16e077613f366937584ece767868dc584dce7684cdd76298539f26c89ca4e7476b1e1876a268612f2cb8b2a268612b28e892d4e8d3a22709769840de3624b60cf2bda0cd770c3de6ba5be76f9a1027709ba5840c4c21329a6d6f9da8a8409be5849cd9a7b8dee2298612328ea001847cd52291a00161cd872381987d846cd467cfcdd27cf8e6d845cdbe844dd42298537b3648d964de610f3648d965bb610b00583d56f8c5e62f89be1841d7ee61784ba612610312e9bc183fc64a83ec3c2172509f0f28ac53d7cf5e42760f726c8d42292a00183cc97e0b85dbf3669dbe42460ef35a8e512faced22fa60eb3218e95839cc1671360e33218e917b8dee23fa42472968c16203423f091801a08f60df8098841836cd4236f60d7) (ReplayFast.packedGroup 6 0x274821e7d5648b21e88a2550648744f83064345f7b26c9f798dfe37a8df64839209b8633f9b91920cd063409b7991fc72a23d647b057837a9046477127a465847cc867c98e9e847647325b898a0a9646f652892263f646b6d783f26b4646709681fd918c26202d645f27580f27ab645b84f835e2c48e4d670db1e6cc89226705ea325d9ea1904c72202d63f703ca4128fd643f1e887962be8701847cd163448af27cb4e1b19e8e1a792a0717c9cdde3218e9e3a25e2f26c9e2d4bcc8b622b88824bc5e9f44c91360115d2743f90fa01142c731382c6336895674990290b1cd927a740d73648fb60b1a43d034c9b2354a11e36f820241482a63f0899a7c9400303480020354dbb36e895a3726457322a065753cd922938d461779d4d914cd92913cc4e912ce76784a1a1898ca4626ca261818cd5226c8b5e7a2a061898cb5a1b09f7b7de8dc9463c9b2350892637286be898518b462918e011644709880e20a95e632718a461b08d52798644319d9c397eccd9218c9d4d407cd4226c8d9218c9f3d20ec8de7ec42c70b18839367cdaa36784b12d5ca4e1b0a4191c5c16e328886d1c4c7ae3138e7642490963f78f523ef903620d8cda335896225587121c58b5e2d58bca14d853e36f8d1e407837590fca6a75c8fd627b9fb590ec30a0c492798dbc32e8db6233364a231848c9be8486437272a061779c9ba779600b296a0097dbc9be7db5ed326e9ed15d2d73a5d2573f225973d711cd9a711643309a82dd1dbc9761db53a34e793a183fc5fa83f642f2729ed58f1ca3a8f163bb2c3a3b98a8cdd275a60ab2c9a2a1803c276803434319ba0a90c6c31a0d04a7f0178a7d90acd2e2ab8aa232b8d323a66153147a1517a0c9ce7a064271289dad908dde222e8ff640d8cdd907cda63679db275f8e91735c90e735641b3509e637988925216c88a1c28835046ca32046885941dcd9241d9d39905c2b629e8dea2968a31903c87223d64071ac86b62a98a96273a405472cb5e70551c390391c235091c9904caa62a58b829008b7d903cd52351921d902d08e7558e09901cb7e1e459671b08be265963df23aa3dd48dc6b22ae8a962748946764822e35e51bf32a887146ed1be48d8c5e46e51bf3158c4e46f63ff451a3f28fba3fe03ca4063aa8ea24539156445916e36488ba26f9dea413906275c8ffa29889e6758856e43f64078fba3f28ff90de2a58aa603c8b820088aba24486b600c85720d985fe1aa856e0a882960e4a392268865236c62ab28fa2a98ffe3f28fb80222a98a9600c90de8ff85720d9a4022e0989615b8391900c8f28f763ff437a3ee0088aa62a580322df856e0e485728fec36662563f71ac86b6275879d8fcd1460c090a58fbd1460be90c98fac33a64383fa64945af16b8a318f9cdea39663e329d89121ada3d336aa3d1480c8d209151f7480887e22891f5480d20222291f1091c6b21ae82458f7c6b21ad80f227587958f6c8e28f5c6ba1ada0b5625d89662c9a3e0e69aa18f4c26626863cf08291358f2c64a1aa47c305587c22194ba38bf8c322e88e898f1c9aa29863bb24f86fd386c67a7fa4baf2c98bae2b14e0f38389e63865f7326f9f718c4c1162eda31175dca6275d8e71877c9ca36582527b5904e3d38539609c05615ca3a60d28a7a259432760297de0fe9825015c34a01594320c9a3a5647c8aa5c0580f31f8c722b155fb2008f350c9c34a015943229d850e60383622c2832653e8eb657e580f142805601c899225c82a6603583349f8c4e49c581f0be9385600c012005819d5f1c2fa87746c70cd8332173431f0c786c53d2c99225c82a53b3ca9e0f543276028a1227e982639783fa64740578f184b629ea3ba5e7a3a2139850a14397c6600983201581e634783263d28ece607820d8f1c34a8f0ca7a4eda3bf0c194458eec69229d84fe5e797de0ff982660e8e3e3ad63b72cc83898eccd1e0c963af8e4a3ab4fba3a75e7a3a35f783f660247e327187e18e6cafe8e5c0720d840cb3b980c98e0ca9e30e63530bd93b58cfc30253b445711586aa8cacb3260a632711e8b3e329582b33e9cd1607c3120bd93d9603e3825eed4ee5e1c2fa4ca4f635f797860e9981d0d2ca1628486020d283c28c94f2f13984153c7cb320e44ed32cc8be702683910d2c6020d24ae30be934110ed34a4f982fa55c434b3d8843a8ca83da12d8a1229d89fa60e8ebe3ad8cbe3068e5e609850e1448f2e5f797c660a8ae20d28b923c78ed22f94f635eea32a2858a1260a8f2e1398f6260e57f32cf83895eee32a2858a1260397ba8e597f260e86a217185ca13981165f7a3520e69785647c50e5f7580f60e86a26038446647443b602843a380a33e60e635f02983858c9e3261054f631a885c510ee32a10ea35e8e597ba5fc8f628e697860e697de143983a60c8cfa38198258e6c43a5eea352045842233e98393d8d7f21a484b660783a25e1a35260e979e04586a25fe980e10c8f618e5d7ba02985660e1635f3808a768e64f73))) (q (q (ReplayFast.packedGroup 6 0x115e4b36a868279266831ec88d62065f7b1af9f7999fc67a99b60db26ca0d999ecbd63836677542887a54f6673029818999bc6028664c671b08c66999666b1b8908a8978085999c87a812572b762a5fd034c0d25ca655f292a55d034c0d298e559f2d98db9034e6620348d460c1959e980a6664248fde36e8b4e8de89c626c955654a950e87dc6d203ca1f5567c3065679575999c632846559f5ca83065679571987c88e336559f567a3797c7c98228c559f99aa66623b959e98785de351830655594ca26c8a4a365a41a7c7a1b9999c3060349529567e37a03483060bd952a99a88ee9878d46532933e188959e7c38dba2718b4e999559f177959d99ae61e1778d460c194ca55a8622567a6128d866432718b5a1c2890a820661f35183069908d7e399a61d990cd46990666754386d203c8799990c306399a641998c2f60c1933d997c7b2944665b7308a31995cd7e2898a0681d86e62c0880d994ca42845c9be845662b74ba62a3b0664b3548db93b5ccda3b5884195acdaa95a5fb30f385d1744c84e2685bab2519d1276740d3034972b0c194a13c3cbe204a972a6ea40d398e8a4e35185de7ec80d20c19575034c30698e85de2938d467ec80d20b082f68df933e99094ca1888f0e55aa64a7bb950d993c8f23209c7e1c6815605887961b88045992c6221778d46271a6475679f0d3c3c5de3518bd23c366430bd933e27482c28df8a76243869219c8daa74b826681c8e1a3b0a2da8d8a61e51d8cee945862a68c9b42741839e6a6663f0f0841d98ec30655c66372d689c63f78dca2579de9034c30655580d298d8d42543a4f28d8663754694ae354a4f250740d303482f64cf501f1af8799034d55635f957252882c240785de3508a4626c89d68df94ca03c8d96034a1ba23c8bd255a501f4078d42987c69255d8df619c8daa792a61e51d663307c85d198bcce681c5023320a625319e5da98b4bcf1b0a62d2f2cbca2f39022319662f26c8a46249576f098a5755b3d94e62f81a666356c75db96c65b35f5336b9f5198aceb633da62736a867281c66232c186f57c4c9c67c4661f18a9b4d90fcd9686e61671c688de90f5bab29385e285959fb6ea99fa1319a715dbc4b65b18d525db4d6b35a8d622b1661b79a844d370c9b23704fb33ec87dd985d8964fb5f132498fd23f08fa64149f11984cb5e36e660f37d9c86982c5ca981cbbe1f1660318c9f89977cb5a90b5ce31ad9ce17bedefa97760132c18af21e44dcb3f78fa2372a0121d465ff36a86823a665fb2bc8b795bbc63218896ed033c31e02280cd933cda63a65f273778e9e9339f25792ce8e7928e9997dcdaa38665f33598c2639765ef3a79d2d97ac8de71f65e72d688a633665e3220814a92765df3968e563579c3d976cfbe3f46513320a511975cabe35e65d30788852074607f2a2a07d973ca962ae8d79972dd360e465c72a58aa62df654b2a2a549970caa62ae8db292665bf84b8b7946fcaa61ad8ab21ae91bd96ec79e33f879596dca9a2aa8b7d96cc16e23d65af26ca00196ac09206257d75fb97d6131984980ac08280a65a733a8e89968c50a967c07a0d9659b2f68cdd1e2c78a2e16143237a141965c07a949659336b8da270f658f2299ebd962e12e73465873488d7a2a28db1960c3860e280ae74d476b2ca876995fcbda04a9941914c642914657b3ab86a995dc722735616f2a4a16d1fbc32a0cc84151f9c7e627887ed95cdd727ed65073a8a50595bccbe2d7963195ac37a158656707c84ea12c656307c85c5957c9b278f655b2128a31955cb0a0d964b728c8bb292d65532ea8c31953caf681f8b7d952ca9e30c65473819c19950ca8e2ab8d7994fe52e893640b02480f57d8cdd2902465b1969f6194ecd96364964d94dcdaa3a5640b9029f8994cc97228c652f2a48aae30c62df1eb887e317a2de39d652b21fa281949cb0a0da60bb3a9a0b9948c8760786047055a045947c16e076651b0f185c9945cb120d9611b364a119944c8e221a650f2c08d75942c72a21c65073778e59940cc8a05b886993fca721c69cd593ecea61aa64f70f0847d93ccb6629186c27de64ef1949c5593acc4a88c64e726f8a3e3549c69938cea674b4c634088c61781ceaa78164df0d38429936cbfa2b164d73509c69934c6527fa64cf7cc8e59915c8da915601f1e7a01e1e664cb3749ee1931cb0685164c31c687c171ac8a21b09c6a29864bf16f854611f64bb21a88721c6890592dcca21f15c8729d8df672185c9882dd563eb8a4e2f8a20992ce07635e84aa17161db2a3a1d94b8c8a24b8492f354892d92bc66287a64ab39789432738941929d08a0a96263354a261384c5de3518e113c3c69a3c38e0d928cc569278ed6335649f315a1a1817c01200581897afdebe371572b279a05d2f3cbce2f28a855b7cdb63de8e095aecd9636496dd5acd6ba3518d425ac56bb5ae8d525ca649b1ad891226864972f68cd58a5e48a21f950558de2962d99635924d0d6923c3064515f57) (ReplayFast.packedGroup 6 0x97b867236a8bb250494a255aa0725558c4a948a06195ac3c211e5cd7275822a99a4bb3099867236aa51281c89d68f8a5ee29d8dea2439e822959cd695da2da7ca871e7308bb27dc84aa2b148570998daa19ca51281c8a7637a890e29589d28f889a27308b3a1cc885628c65130cd832e158647b0c1950d8bde2c23366103357a03183dd4a2176944509ec27a95a609704e9c657b4cb5e3365e5b1c6871578fc27a91e5e370cd833216f5c073579729463c8ea078501f35b9e593f5de861419d6d370ce9e3779e852f2c16e3228ffd1b5cb5e8408db90b2cfa63fd40d303494fa993918e3508a4a034a58e0b294f21b594de77887c33fc8fde7b446d735080f21b5a0f652d46d727589b23508a4a09982a64ff82029849e3678f42cb1f0a64e963918e24780d21b594de3708d7e5238bca52d8f5623b89b23508a4a29b8fd635c8db6413906275c8ffa8bb82ca5399f8a40894fd3f5cd8e36494fe37d867274b8e9a3208cee539888a7014dc33508a4a29b856a52d82563658f5635cc9b22428db6370904e4188fd63fe873a29846d71f088ee993a58e034910e441918e26c8d42292891e03c89d682594b6099856a0a98d7e0808d7278fa1223638fc253f905236e8b4e1e68df680c86d64076097350a0f5463c0d299394ea1f0a09646380d296394f226f8a428bd8ff23f7a51252d8d9677994dd825c8ea825651315a948e4ff8d4698462f72989de221da096537518f1f088ee825a2f6294923624380d2963910652d89be2908d96537a5d65238d467c3a116413888a75c94e64638a721ec8c8237d8a329449f760af82ba02a899a8b68045975d4b63658a4226fa68a4ff904e4188f4e75c8ffa79b918e8bb9462539816e99760973b7822a08ba09587dcc1e10a6097766a1f68258af697562f7099a2da15a87c223b8a5248d890e034a58e441948e4ff8a42351a096537959e4188ffa8bb94e629c87b28bd8c7a71d8a32935e1ee73060972748a523b786d203c821e1e59ce21ee87117dedea27de87957dccdaa19ca072158845e1745ea753c8b5e4ff518f52d9e2253f47c396380d2538a63a1f09ea682580d229089be53aa4d653c80f227588ae2989f723fb8ff20808fc23f7918e0a95ea71f080d29939ea653894ea93594b635080f283dcd9635c5ea799387c203494e2034826629089be53aa4d603c89d60a9820283d9e3e9769ea5935ca4226f94ea93594dd993e63a825c0d24ca47c31f0a58d7adc4865e1c0a60e447c39a980d226f8a425e194e25238d461f08ec253c88ae2988fea3fb8ff275c9d563f7a0967c394fe74b94b51f0cd46274910e4418a4226f87c252d8d967c3a11641388a221f9d7253794e678880f299394fd1f0d10e4418a4226f82668b6a6ae4188ffa2988876228887e53794e67ad80f21c687c2058a6b37d580459abd3fe351959e9aadeee53766a79a9a63a034a58e4ca94e253c89be290856a7b7c8ae4ff94b62988b5e3659edd79bc25618d9e6d9a9e63a034a58e4ca94e2441910e26f8a42274856a9a294b6413906275c8ffa7888a6253f88a221f94de53980f2993df5699366a32c18b0276466973519f0d7a9dea62578d8e19ca0723128c829a4e022539668b15a822e4ff94b67b5a0422d3903a537667b0528c563b556df3748d925b7663b0bea58d980c9ca365a081979cede1449d99963c0d253b5c832359c81924c16e2195ea736494fd407cdaa19c901d5e1c0d25e15d0f2d68b66597501f75fa0713d5cb664ff4ef32a78c3535cc9d629089be83da41a84582021af88767a94bcb2428d4629089be29b8bc934fd0923f78db52f2cd960959f0e845a41a413873a3f54b57179a6791c4c8ea1b488110bdc0aa743410f4078929023cb5e93c808e1c2a5e634f8bc9034e63a003e37a003a6024238fc20bd8306034933e043822e9a4410f98090923d48fde4238fc218c941215a94ca0959012810950e27580f20a9810e54a8ede5558a4a463410f450913a3649eaa21d88f2237956a1c49541023c9c6963400f998a6960bd830603484b61a48a6e0b0a37e924a486532913a450957636586220958b56555890a26c8a4a350a0f69069f0e08080664138f4e3f5941214f853602383720799476083a4763868ef2815800e0439e312d5c3062d5952a095862236582c2921a4920348692274822e3b79412768950e35ca0424138f4e14f83729a294752d5c2561888d960b0a37e0c186923d5955626c8d422d5a0f67c3950e080904e03c8f4e504a05614f8e1a0dc94753d5c2561888d960b0a37e0c180d21a4822e504a6a21a685e25118df69a98f563d39036413a04254380f28159eee3b0956a3a28bd22d78c4a33466a714f85360dc848e99f94759a8c30603482c28df941208b82561888d961a48f763df8f4e3f7853e8108372543947603ca056386669f23c8795810c9c6810669b23b81e19a5e66215a80d191dc2ba91d6693080a55e555668f23b88159a2ce1a19e8f8a13b85060f485bd9a1ca96)) (q (ReplayFast.packedGroup 6 0x313862253f47c335487c28f14fdb9a680d5372c26627486e62688da27124a8714f89c671880d602380d229b9dee93c8a865b597225968256365890a2d99ed6820904e1c1870a3d3971679b88d61eca4925a74a872a1a4f20349c6277b853e02394ea53c8a3a7788ff23f791952a1c08e71880d277b80d653a8a3a93c94b60958a865ae8c1614f8a5a29b93fe2d98d7234ea039318cb5a9084623377a5fd14fcdca18880d65ab88ea71880f214f808e3184dcb02394ee71896ae03c89d609982a60808622866853e023948e53c94ea1b593fd188dc625ab80f2275856a03480d623aa19a14f808e29ba16653c94b653b8a3a09586220808d9626c890a53c93fe7a9a47682090521c18fc2806462326c910653b80f2275856a52da41e23aa3de9119ea24ff879691d86da41880463fe86228f188965394d4f22596f9318c9d629b948e52d94ea53b8d520958d9626c8a3a8008fda0808b4e7de4a873778e9e3f5453f71880d6274853e5ab80f223a9d9a1b49f1514fdc620349dee15e808e71880d60348a5a23b8c16099a2da27496ae03c86d27d5879620387ba4419ce1110c72626840d702394ee02394e277f80d6594808e93994e9035c08e5388dca71889d20348a56594808e2288a3e77fa0925ae89be2988ff23f78fea75c8f4e06694fe52d910a440863e75882567c38e7614f89f627c8dda375a6363538b220b480d62a18442318609326f8a3e59488a22989c6202380d23728ff23778fde2748a561cd89be52d8d967c39de634e94f23a7a09177fc08e8a1948d465e57252d4dcb02394e228f808e71896520348dca53f8d9222889be2988ff23f78f563714dcb29589d2099890e29d8daa8f889a21c1919653889be2288a3e2988dca3fc519737789d229587362d68b66465965e3a79dfe8244dcb2748dc9594c08e59494ed801cc4e8019dd578fe12e2df56535949e3e5ab5ee701f87957b7d4ea53f948e354a12178fc08e538808e8d88a3e26f94fe7a994f236488ae84456ff28fa2dd5abc08e537565302394ee0239c6259480f2537565359496ad1b5c9be28e8d521b556af02394e1594d652872808e28f89be7b794f1594e2868728a3e0239e3e594a28602394f222b9c622759eae080808e5ab9f6e52356af02394e9594c9be5ab96525c196fe7b98d522989d429845e3f71882662748a7636a890e268870687280d2377808e5379f2a28f89be53c94e622b8a623fa8fb678fa5e251861cb023a1ca53765d78098a61963ddae75f6287023a28653b64f315a9c618a1e2862719c62023a4f253888a28a08ff23f7a57381093fd93cc56a52d647b0f08f2d7f3dcc27f3804591dcb5e7b5641f096821a0a963637bb9c618a1c08e86694f20349c6285989b253894ee22ba2823fc8fde7a9808e718856a52d8d9626c8dc5866c08e9aa9c61859ddee53a5d5f19a9d5d75bcdde3a79d6d83dcdde3a7a2867df606334ea0a580ddd9e25489ce3cd5f7f9078e8d7c0c6ea2545ee722e88ae5bd5e8f2229719798cb061c05e3f97f8c4a328a691718c08e5ee56ef07c807a0904f87182a1993b5c4663434bb32d69f0127bc9467df9d9d023c08e8d842ab19a9c61023c08e0aa873627b8b860c18bb1035c9c61c280d52eccebe7b1956927bc08e0aa8b662718a6e2ec8ed60c19576843871637189f627b904e0669d7239d8c4a532825682082d21c1870a04e8ffe5504ed70c196ed2ecc0d202382aa2d9a662271830655d8d9218c8dc64198f861a68bb20f6856a83d4bb31759446306856a2ec952a23b881672884292eccc1a37a94a22ec8e5e0999e62555a2da94584291c5cd927b9408f03482aa0c18716023857a0c1956a1cd8b863778b6619c8daa3a69b42312830618a82ce51d8ca23b59541023e66203483060aa808e1c5cb66271a5ee7a394ca51d870f3659ed672f9e6d023c0d2450913a55a8e662d989c629b9dee555890a15a94ca0958d967b5a082413905e1c1870a1c38f4e40d954279b808e51d952a23587153f8ca5a30ba6813d6c07a0d64ed71c2888e3b54bb32958a5a555952a354a4f120ecc2239742ab998a47a0c182aa03c89d620e9eae08080d255d94a236486322ec955626c8d5278ba00241389e695c4bb35048dea2958bb251d9eee55d8d9255a8ebe3148b5e39d90924258fde40da6123348d3a80d4bb37a08a56735836603c9f5652894128fd857a44f9e3e19a804673081527179eb25118ebe0cf9a7120ec56a5bb80d277b856a8439576504955653289b20959eee55a8b5e7b5904e0669d727ed8e7627d8c4a31382d2550813a97a4833086a47520bc1d207888de06742ab0c1a66291e80d20aa80d22ec85790aacbb253289d603c9dee181955624289b20aaa361188e1660559c650aacd960958a6e0aa947679b8f5a3d38fe241387067b58b4e2d787a223c95690aac622365825637a8a6e7a3867a55a8b5e7b5a082413905e0668f4e40d853612385c60aa8a2a0b4813a20e954220b88327b44bb303c856a) (ReplayFast.packedGroup 6 0xb74e6303c89d629486d23b788ea73587960879fae7384d5b220a44d084c1e62488d1e0848e623564efb0848efa1b3420f079820d69bc39a6aa59f767d9a6e66c84be6985a6f13484ba67b59f769b99f61319ba5844d8d21d29bd1565c71e1e744fb13e9c2d20bcaf635e472303c959615c9df617e87221aa864a0749f9e593882d7e7c01684447231c885fa15c95961a885be0f183c28fd964f004802a0909f9d1c8c5fa15b857256580f246389d61c89f9e0a9825a12c8a922a8964e728a4521c0472303c959615c81e223781d27bb85fa77d856e46389d607c9c2e2a48aa22dfa1461e78722090801601ea3860676007220a005962e54a734654f28e8a3e5496453005a3868fdc0f277d882d844c116806564f03c89d6266a1fa9a78b7d565d64e03c959615c90f217e8abe0cc832a2a6841a3068d7a0ca832e0cd90da6258cfa6f9564f565832a0cb8aaa2a680f22df989643655978fd9595592cd928aa56432d38dc558fcb4e56dc9be84455a7960838a2cc8f61565c0f27d5918e2759eee074959615c95a617ea01a0459ce256b842a2ea8c321b7a54a734879d56bdca20d98afe1e755a703c89d61b8a2da08a894e953a1f9568cd46994559703c81e223788760749eee7d5918e2759e822959cd68849dee184813a7d5890e15b836610a84160459df63f9804609880a69629596506a53a58f959256895b656b95a618ea44d58fd42218f940a505a44e5015597534964a58f96425899596914964d962cf729629895993c67e0ad9fea715899e8c482ed98ee556108835936dc9be2d69de27508db541fd07e976cfde836659f0caa6860d9656f01c8afe0d956bf246890e090563395b96322d996bd929db863329b753e4c9d208aa4a53c9c25e75182de07782ae78c451f147a59d2b5cad60c786ae3e48f258b5e2d697660b3046a0b18b8c2b637d9daa8c485c9895e2568b882720bb5e472749e45611df1e61166370599e5d911cfb675ca445892c9d2294a24a76844530dc845197ac86221a872a06265e3143a5158b5e5e265083f68b565e30fe83fe64b65db690990a100a2d5969dd3682165971a9858995cc60a86d650b07b8235361c90e2458d8593cc62e83564c31a4808d927cd9679b649336a8e99911c84220f895e7f4643326682dd907cc8a46561673a9a1658f8ce7678488456adc63a0dc9ab58eecdf63a263632bda07e2e062df006801212c8aa20e4446b15484698a1c40a949446b11a8385875c1a25979702230972d2efcbbe0f560af2eaa0ad872c30650c5db376c9729866c8829275f6f17f9f6d7b7c6627b7612b26aa12947ac2ba47a4fdb26a8fd980ccda280c5f9f275a445759c2ae90c4a6b29a9f9d25aca6a25a43bf78d9d650c8c3220ef61671989ede321a0ea37c8d123038f897a4cd162008d0962ec7b62f0462338198b914fc7b237a86c630588d27a4853e3978b0e18860e33418cfa20560bf30788e620660b71c78791824c67a81c60832d8a421806c42295584157a9c5e67a96003854a5963975f7b2c08d857ddc6ba1ac881d385cdd23855f6f37aa1d57c7c91a24584b17c5cca246557070f38125353c7b294247c335387c25c14d4f22e8d4d7b7cea68385ea72f58e157a4cdfe31b9e597a3c03200f86b60628865796ca721ec88d27c79f7524bc9be24b5e5736a86829449729783c8de7965dff2cd8db1776c8de9305c4b2dd9c49743cdea80e8d023955c4f1909f89712cb722b157233598e5d5bec7ba04956d7244a0bd5aec3ea6ba565f59792c623197055abc81e20587b2240569f340a5a5597c8be22e92d5595ca4274e56533059e9158bcc16239880d47ac4a691951e33208ec1465c16e235910b1ec8869440cc2e3974f9b3549f0d24bca3a24b4efb3be8f993f6ca3a249437f0df847d3d5ca727954dcb1ba894514fca721ec88d231e9c4e3038bf614f4dc30418b866254d732d799892a1cca229bc7b2233a065283c67a324475f3548bcd188ca7231e853f2b19c7677642471ec88d282d40d7238a0b5034ce5a3958c0a360408f02394ee034875e2a1853e023948e4ff8b6629b94ea52d8a3a35482563658d71034c75e71886220398a8614f80d2035808e09182023f682021cd88ee30588168ee8dc27b742471d79c621888a8614f873603480d6023824653c88ba52391024ff424709980e623b8c163d582462058a2a1ee86fe2a69e3212981fd1d7ca8615e9c62188829a034808e71880d614f8622274890e02e89c62969da22518d3a1ac86be2838f567438dba442905e1c18fa61d7887622e87c220691ea29c8bfe3724f572969e0d283c6be2838f56442c9c636e95b21d54a0f1ed87b228386b224387061c291e23724623023862253b4fdb53c948e53a88ba7db46232a1862215e47c322e9e8d188c0d607888d621d8fda2a1853e0348a5a718808e18887c2523910353a8fbb354a3c6750959d1f0d65e59587c258b462374389d253c94e698d870a3ee8ff299e9de251889e22168c4a)))) (q (q (q (ReplayFast.packedGroup 6 0x4615c6b26a9c6945fe3fe45f63eb0be90d50eee3ea0ee5acf6b39a319d3ca2e393674b0c592759d1cdea5b5ca7a0ad96d59cdc9d29cd67432878a12268673f27e89fe84b5f0726e9f059c7c0ea0785acf64c83e26b366872eaa319999ca5676464db17f85fa30f62b7304a4d9145c07a145835941fd07e38256a7143a2b60d851b322e888a5a951af8f491ae4fb852610b8372193a71246c9a99837cb5e83751b346c864e1a9a66687f898e8b8666718e945546cddf6149a18617d858146bc64e46b86a678d51af2639f467fb864e46b91b218e9b51837c89656d5a5f2968f55356c70a8374baf5158bae5149a5e50c8d5a9cf863a8f4df465094d5b7d18dea75482b6772864e17fa1fe50b898a172813a05a814e3668bbe50f8d5a9059439697da5e189862e50ba6365095a5f2eb9446754942e7d194267118c524258fbe0c4931a9a2813a05a943e225884220f895627c89e28494fd7313a6853c9c8963139a5d2ebe6665149446512a7422eb931a772a71d2ebcfd69d090e24398f26510a2da7c68bae7a1dd5215e4baf3058a5a3aa869e2eb8e593c9d0e243988ee7b68fd650a944e5158c16296891e8f494323aa8f263468bae7a18d1205a8af62c98d822ab8cb98f4cd5228e90e243988ee7b6942636489be18ba3d236f82024139eea75c943639d9fb67f48c4a373943e0ad9e593f5d4565138c16296a03a3f58eaa50c8d6e510a72228e8d3a36489be23b90e24399eda509856a1448dbe845942e4fb9eea414905e0dc94363f08f322d989261d183a93f5d0e24398fd62ebc8ee3058a5a2898de22038d1a3448afa2eb6743097931a7dba71d999e66651356ff18e96fd999e6669cfdd5250b673b0b78a2a76966673659446515943a7d1942618e96fe50f816a9a2a1fe4c6864e9c7614b4258fbe999569b3668d965a6508b41e908a03d40cb01280c967cc62e8524cb779782b69898df632da31267c86159cdc22e253673377d94319cbc25e910672b0619f41969c9b2350a43d853e25e8535caf72ba5a586bc91a86b4fc73f185d1839ca5a83944fb34a84f9146c51a8a7672709490119c8c3124c6671f0c494319c6c5fe8f267170e297f22d08e959c4c38a8d783862a980121e9670f236a0659c2caa22e06707082892d9c0e13e8a78e5197ae29e89983593becaf23388c35084e5ea06541e72488ade07982122f88ef99bfc9d276466fb0e88b6f2c7874a0148ade2b5831e2f68b6d1b2c0661b266f7025829603d63b3079a3b19bcc29a16266ef01da08d9bac7d207092dd9b9d28204a95319b8d25e3519285347caae310421724880660798d1e1338215410c9220198d1e13390419b7d00a25366db3128e753e7cf9e0c66267020a265867ceaa184a19d9b5e00e28b9ff59b4df8e2685a5f697a3c58c2c9be222a6d28c28fb63ef8fea4258a622799fb59b4c9be36489f22789ee17cfcd423649f3d7f4e2ee3178fea3ed9d727f488599b3ca5a30b9a51784de1277566cb0599f1a42281d19b1c5b67ef66c319d82e99afca5628c42af0979d460ab9e319aec62e5bf471328a8a0a1c466b728a8a0a23a86da204603f2968c2e80f66af2148cb178fcafe78f451f2c4851d2e6d4224fc864218e93b275493f92c8c2b637d867e172400b2c88b9a10d80099aacd9239d66a72d9a69f36495b584ec62e3178d9284e64cf0e297f2933655b2bc8c310bbc68a0618e9a2898a2e21c899a0bb63d3364962178aca4a3509e296d2ce020035b4705c84628745623354a5ad572d60e57256130cd8332174489356c8891574c25e0b7518348c9182003922d573d60e57355cb57295d1471d1c2471560f5849622355960d584cd46354961106cdb426d28cc26d141ab06c81aa6205a1f64f81be62c55cb35095c95cdca768f45727098906d5adc3f26874ef32a28ef15acd6b25cd972635596b5471d21a4718d5648e64b762281be63d4e7b29d8e7a92d5e2f3649e2d0b6c2da95665470ac82dd707e546707669303880ee946c046730a51983bcc0a83b608703680f20a5a085741e5821569d059a2c25e7e066873ed9d72775895e39a66830f1804599ed9ae173666b2d9888a56d5fdf3749fdd997c2b69975d2b74a8a2e8035fa37e88ac5997c676717633f02c838d6e8c9162685a6b11d8d15697e4463fa5a5337a860a39659f312585d167ad08a27b59df9248daa8c8856166bc64a0f559a30f68c39667cc1e20540af732839202b89a1649c64a99b591f1e0a4511a3df821a3478f64792d11e1cd4299444d3134a37a8cf9265134e37e4f144bb1e384d21e184d612e99e9643d25e641d4a20c093bd1e3c78e6419a6a1339a51641c4be1369a5d1e3d99e66884c266b478713499de13299f1134c4de13484c66e843bb643992610083ee64143770a8878e04143471e18b85018caea13780620d1400b0dd800a0ee64532be8b81913c9d67388046038879585cc65e85c63f7080a129199c66687a5faf05a88e23c942af07382ae0b75ba7098815a) (ReplayFast.packedGroup 6 0x92767d319993c59f3c2fa4f542f30bc92796f1dbf21a99bc59f2c2fa4f967c79a88d0a9f0cafa2bd9d919efe00e15f67bb2658e959edc01a03f67b352883064ef67af6d293d99eade320a95bab2749ba99e9dca225167a30c592859e6c62658ad08680b417b19d8179564d62a18f95917e9ce4a7e9678f50b945618f93b59dac33224589122ea8b0a2b1671b18094319bacb9e2c08e2e30d66df243898225b9e6298880761e8666f921910594cc076798646f1cd8105828cb2682840531d28051232c50623260a324589122bca0a1361cb9e32b48cb3928d851abc96e94c45c31ab85c2232643b90ea46e64683ee64b646f10083f26b2643b6509ade0fa9b29361cb02361641b2a28a8e32a574322f88c65d05e2700c803e06249af26b9e256fdc9963a1886165ed97a65a9bf61f59bfd702c7469ba597b9069c0a1f49979906c7ce1f6996d16ccaf636045af16c85ad739cda273963d753ba2e390e933e0c5924584ce46e64d609f0ada09d7f1ca4226fa1327f14bcf3508bcd283cdf6283616719fa2e12b5e3d685940530148ad514fca5a14f51c3292a419072c1ca4704ae723aa71d085cae6085660f3aaa719965c5069655c6b28f9c690c8c3f20c8406b2bb806972dc40a72d63b3133a3b13becb9e3be46cb2b986c920bcd2220b5e8f1ae9e8d781cdfa781427b1a0827946fd1be03e660701ca5e1048c1229814bbf0488bbd8f5e3d603e63db8f680f972ac45a72a8a9e8c664ab295a4a9480ca02983453f480853d7dccdf67dc64bf19aa4bd928c882928641b26ca419743c60674361032729e01721c2be72143232e583213e6c9b23e6562f296962d7a3de8e03e5e07368a101757cdae75746cf1839e0501ac06a1b36663336a2c28f165af097a2da7c6603337ea031923c51a9b7632301e850a0d6447311ca3218fcd2860c395718f3d56a4d09fdf0c3927d7ced4a2709d3220c3925d1b8c6e21b68a5d684c4c61339a89372ca523724c973259b9d66cda9e68e839e6d957bb29e8a3226282e15b5cbaa745524368499b1481c87e4bd51f70cc801600f81161e951e727580ee0a951c306f993946ed2524c5830e50451b71379b9d464d3f60dc948944bd12e99897b944bd3c64c483124f650b32a49f3942bc64e05aa1fd210c62e7f742ef32882ed1e1cdde3a78e91003c08e00390b103ed146210878645990ae4478a4e44b80fa455887e8fb919243dc6b234e8d4635090f69cd913542bc0fa8fb88421e191664518a42455912e008804200f803248d9e9e35090ae8f79116222919315ba11636590fd42be3f203e47871e1910d210c78603ea3fe9dc91e51e1e48e03e466702384d103ec0fa4514397350a23103ed0d65b59df6193a1fe0e59d52470803e00c8192008803203e8aa62a585820e48b8242b9896139a66e0d84397754858219385f61aa91c200c802219381022a58aa62e0a1fe04e92061999d520ada18a0e5898e1ac88423a98786667836262590dd1e1d15626f912e47d87869da8d923fa8ff29118fde3178dc64648b6646d48432ac8aa63ab8cae81c46670ada18a44b86ba244a4161999f929538eaa46e8841481ddca25f9d5219386b2010a5d68f385f696b51c3455912e1939c2634e9242772897e470a78e9e651c3193a1fe772897e9e88b4e75482b626f86b22a98a9647085f62dfa1863aa8ea683891de3648dc64188ffa94a920635092119e8c6b21ad8792073879d470caba01084b24708dea17f85c59e6e5d6273a3cd490d2424325c27709a5d6273a3ce17d89ce19386b20109d5296be5ae9e3c5f61ac894e764a5cf13a9e4196be5ae144894596bdcfa79063cf1ac80220108236973894d709d15644b90ca44d9dca25f9d521ac86b628e90fe365a5ae845a3ce21d889621f90f61e4914e44785f6838a1855b5d0d64439c265b58a7a9d7825e2749d5297065d7295a745709e5d65b5915644b80222ac8aba010803e2a98a9600ca79a3ad8d7645b91667a78d429e3842e3178cba709679f317862e39d679b44386ba244a41697596d645b911e4558d9244ba6ba9e3c97e91090ed975d6d629e910e754a5c2097a75d5b5c2b61ac86b600f803219f8df65b58a369e39df20b9897e267813a7fb9daa3868ec23128cf60648cee33987929a3884345589be21091f6975679719f82b67ff8e199e3c6ba244a416447867e87f912e45589be94a8fea3ed887e04ea1a231291f39e39da9210d12e47da1a2210870a47c67937fba78f2679df19e2ca3a354a1159e1c62e78a495b21f8a3e256895e298a026775678304ea6899dfc0f21e7677b33a8ce66dd67774359df64434e6b3138d9a39a67730c1910d870c2b68705993317863a664676f3fea279490c30e429522b364a115477d22635092411e1d242477922a4859226365887e1e1676b8a0a3c6481676727597359d8c31642f675f0c490c9980c252980675b097a5c19d5c16657450ab0c1831642a599f23b999d48dca5248d675324486b62749735461c306)) (q (ReplayFast.packedGroup 6 0x37a9dba0e4ca0a17340d33a1839233f81e20e4846a17f860e3a18c0a2e08b2e2a89f2e65d8eaa15c80e60a682960a8a73e9d089ee03443933aa83926e783923aa85fe3a18c1a415846a15ca13e183856e65d93ee1aa861a45f95ba5a0967e59e96762288a3e5a1cb6636595b556eceaa11a857218385fe15b86aa18699763a18c1a84f8392415917e354a60e11a8e8630690564fb839215ca13e302997615b9916625a82e510517f4fb96925a1968a5a3969628f9be646b89ba228848e56e8a620958fea3d3853614b969a0dca4ae50950573a18c1a11a85fe3aa857284f9aed2fcda666cc43933a18c1a11a85fe3aa857284f8bf2302997615b86aa1838e4638a83922a88aa62aa8d82415900645f8f628ea517f7d589d22438aaa2a981e20748cea45f822a884a812857a61545fc9d227b9ea281582a600480162d2825e8d25007274917d0e4ce86391846a15c8c0a65d860e0e48cea4018d8227481e245fc29a67a50070e48eaa11a85fe3a18c1a3028bf2391917e33a9a6a3228a7215b900638a8abe2458abaa0485ce0af82ba78c81e10f7dad668e83de6c85a6b1aa8cba69a81d90e4ce8638a8e46306846a17f8eaa15ca13e2fc8c0a65d856e34588e203ea0520cca89a0488ac6009811e24583928eb8a31814ceaa34588e211a85fe15b917e8568e862fc8c0a4018e2a306857284fa3ca173838a2888a16821989677093ed45fc5fe3aaa1c53a1c46a17f856e3aa86aa15c8e528148d1a34288e245fa0ce27e89fe295a1da3a1a08607484761948cb93a1ce86856cd2236c60cf11a8eaa15c85fe1aa856e8148d1a238917e3428e5a9418a1e2848de23798cba36c8476074a0870a8a08545fceaa3948a8a45f60533aa85fe394846a18385728338b8245fd17e85659771838eaa23ba052305a88e65d5b131379b11861ca929c259772968b829148af687c460f7bb846b11a860e1848c1a108446b17f8469654e28a6b159178d798720744b6f742a1866549882645993664fa8822db595365d84ce65461870fc9b0a1339b8d11ac60e11aa18525dc97625e8b49a1ccdea17360ef1aea87111aceaa9c0a0ee0d8807211a850e3948cea0785dfb6b6993e0fa9b2535adb1e64d83ea6b4446b3aaa70283b836201c801235a86aa11a81d135aceaa35aa70283b836201c900a77e939e3aa860e0689aea653a89e0fa9b1da27c3ea6289b2e6a59b261d2804935acd6aa27a39a078689f183a18777ea15e4e75dc36cd9dc269348631ad86ba21880f945fca5645f539f9f9896535accfe23b88761839dfa90e8eaa3948d3a511a1864c6460f3aa939ea2a860e7e48e521438d6aa2768ab77e85814e7c5fe4e768a71279cb9a28c6b61ae80fa238a3e5a27e2d6259689b98383d58f9c8628c48c8a2ef8865861c9c250b943a8a08ff23f79c36513539f3aa86aa35a8bf266b811607688f266b8026005811604081d145fc5fe8f94d6b3f98eaa184a18635aa87655d4d6b3068eaa18483c20f2a186394833277e939e45f8d6a238a8928584d6ba238d6a160539f3aa86121aa861a3069a522958a368618e5234e939e8b168970be93b1a24e606978a6db60081d14e7d39e3648dbe845904e21d9d729b68d1126bca4626b688f3448b26346688b2958de23578e556a3da960f79a8da1cc6b6a1c80f96bbdaee6cd688703a87a1603cc8a03e980d415c8e2415688362099160e8993d602d80a5e783ea5fe5dfb1919df99afc90e9af5dfb3aa9df9a1fd33a4f582fa555687b0d6807207468771e993e9a1cc8e221947a70be934d05cc1721e9686f274a861a1ac8de7aa47e722986c21f9686726f8a61a18ca567cda14e999685f2958951742d8fe0fc99d1690da4e6ba83e2653591b2e78ce274256b769083e70f983fe5ad43e764283e6646628f005a28da16c06e08d685701c8359a14c6522df9c9e369a071a13cafe2df4c9b3268da6824684b9b584720ba4def37b8d223a668470ad85c93b1caa23b1562737a910329691014a3d6264a3638f2a483654a3d28ea0d95a9589d2520c09411564e38e5649625a10c572041683f1288d35a0ed4120c193fda0dc3024ec6833294a079a0bc9d203c80e60a686fa253682b2759f49a09c16a07668233509c69a07cd9226fa116a06c9e688b6127189a125a05cdf61745a436909ade0f899419dfc99625ea77da04c3d62ef82be28c41ef07b86060906617960a615721dc860f560b3261a0b1a03c316495609f19fa09da02c4660248852073a8070458191a00cada0e99c299ffd33e22b93419fed3424c78c564cd6383538952a0c4933110dca8a8e0404b0e8843601267f729d8a7232c67f330ba531033ca5a206404b01280cd883ca523d55ecf2949ecd638ca5a20453a765b81be63853a303e8cae8838ca526dd3a24e789aa26d93a59fbc45a0746217897842937ccdee37c9d8a88567eb351a2c59f9d1ae50b67e30cb833211f5d7f37b8df275fa215126c01612667df0999cae15867db0c092619f5dcbe) (ReplayFast.packedGroup 6 0x588c20a588673f0048385141c5067915bab34a9ba99b2e25e10560633f7a0611d5cb5a2718755975c68a324614b317a14a9e760f71279f69832c1669cfa6c9748e7c22de4dcb08c8dc931bcb323dc47bf31b83ca1ef444329c8dae1105b4f1ee8ede1b488e6087a44d584c2b637d867e584a5d683d5b1b1eba8296bfc25e751a7a9671ca962aea0c9018db1a6a6850613f84e214083726d39a326bf99c68ec9d220184df31ad86ba5a54c9337c8c91215c72a215687f1879629a0bc0fa23888617adc3c27ad682b21e9fa9a09c22a372619316fa192172661f315a61d422c90e42267cf19d81863cf88659aeddae7625fa371d9fa1256cc5e256a6b941adf3641a46df1b7894d335cbd2335673f0cb833211e670b03ea211796ca5a79666c3312860d99fcc1a95c61b7307a1b5832d80e1aea0ca03e52af18b86264ab57270978a7a8229eaa5c980458cfc9fe286881d74fc69a74fa79d65dc62e65d5b732489b715c9e34a5c9597765d869985dc9a274da33d442c18644260fb0ad867683e5bc70619bc54dbc62e189936d203c60a85d46ef2968c221bb880d5dccd565dc633730aa3357addeb693d568b1a18daa09da512125968a99f8cb57fbdfee9408da65ea66b72c187995a2c2765a29e5d985d89656e660f0f580160d863e31a282ee87480fa05c42ef1a282ee061a3e1980ce3e3b0643336a86863a556ff90c9da93a5ce965bf8e99941de9a3008f89940c67e71564537fba43319fa3e326782e98f2c67e0ad85d18a2caa28a25d8b32880fa76263af03c81d58d2ca220b7630728282dd8a2caae32b5c8305a9c81889ccae2e7881587cca22741411b2978119876cc56216614322b8cd9335c8ae33560cf2f48cd17aae08a05f8045740ce9e9e45c67364a4f102dc15a02d5bc7097a6c15bfcdde3b0568319fa1fd44dc186719502f335902a40b8fb67559d0220f49eb2998d962d6888e77a870a413a6023ed89e936de6b67304bc336d8bc277d93d52f0d13655596fe03496811efc7be2f056ff55695566f1952622b8a3e55789be2988ff23f796fe7aa94c544dd136833927544dcdb685095565589bc6549955e7bb950a228a2e63fc8fde5bf9135850d5626f195265568db6557856e15c94c65278d96351a2aa55560cf0c095557a5cb5e7a560532d795b55bfc56e36d568f238a50159fc0f2850513744d94c536dcdb63f995664ce9556a1f968e5bf4db76f18a5e4ce955636da87e59f956675496ff5318d9a19382b66f195260c3a1fe49da18a05a94725bf953d36dd33a555955a5a3955e5319bc654989c236da2797dfcd9a5bf5f6f92e88fd59fcea659f5f172898a2a1715eb32808a263955d7f37487156f1c7ca106c41a5555a6b3a9a791489ccca6c9522375f9f7d44de042503434f0d3a16144cca062898811184d2264888045112c6121aa441b549844a69a9132112952669a841a15b94c5106c41a44cd4ea9cb9fd9106ddf64f5968255789be44c955a10695663f99f16558953e29088962988db78338ff1106d1325569df64f5864a18f8db6192955e106944215c940e5278b5e0cf9b427739a3144cddf64f5955e36589be44c913682e9f6e9079566558953e18f8a427888dd24249ee23f7888a9a5950a52780f27ac8ae620ca21169ada6a82ca05215b9a6b69a9bc653a8316556947253a92760c193d69a28f2205a95663af8cb23149b996f1ddf64f59682531947277d93d618d9a6a556a1da5598fe61948db715c9562290955e365949e35f8d4636d9bc654285e61c89441876d55e69a955a26f94727119092833cfde7aae4765035a6b7aa9a6a82cdd524f55a6b69aa0530c194e97aad47269a94ea5319eaa5598f227f6c3064f55eab0c58d9a187913244d927623b955e26f83064f582b60979d469a29ba604e816a54fa79e317a30a84e90925428b4e3f789d603c879a1e886da1c18982011a3e220c87aa527a4169a5956169ac56e77d93d651c94c618d9a6a55986523a99b5169addf64f59f6e5589e224248fde55789be9a585725275a6723b9ed95c1c7ba0af81525c15627182962565ddd3e711569b6679ca287d569721c80f95a4c8ea7aa444b112968f754a87d5a2c49637d99dd106c5fe30b96263e183c27248419112d5265a285824ce968e11293393cfc99a0ba444b17d89c20be830e4f5913644c956253192760ad864e87f8a4286290ae7c6813a51c953e50396920dc955a31588962988fea3cfa44611295660eb8b215a4d47253188ee9a68ae661c950a503888a0dc9a9d5a2d68a4ce968f0c494e95a2cfe65a2956637a952629689b67db864e0ad82e65ee813a1ea87b2556955e54f8c4e225968e9118fbe3fa909629889e67f6568f313a3055a2e7ce4ce56830c0927559fcdf60ad8a7a19f9fee82c9c5559ec0f2a0a567716985a23e7c12228c406b3e7806956ee15e10593ed45fd8960ee93ed415c8e2a094fff05aa6893a1c676322a2252e0c312431460f05a88e221a8ffe173ca2a90c446b))) (q (q (ReplayFast.packedGroup 6 0x1844e36fd8f22138499f5b8888a5b9450722f88b25bd44e390989be6fd85d615aa7ae6d293c28df84e24ee861e991869a3508f7e4f58fde08b9ed64ec8b4e2d78b664f7903a4f244e39eb9b4a6fd85f615a93c28df90d2435883237d85d6386867a26793ce2f8a5a64f5822e141a05628284e27ec9e319ebc5f69f464276fd8f2217da1bb9eb94ed6fddbf617d85d637d9c6219f82b65a2a796895a1ba0c49326018931d86ec5f69e582b637d968a19fa25617594ca0189475718c5f644b5bf79ee9bf60f685f6175910e4419c624f1867e32d94b69e48ec286e8bc62f894e223b9f1a7f581e186ecd9619f910644389be290a1ba34ea8fe90991f277c9f1a31a897e08c86f225367bb6fd85f6a4e5bf717d94ed5c1cc829ee9bf68ee499f20c85f6386970625e899e78c85020a969738f1a7e322595497c0cd3a3509f022f067c70c394453cfc16a3cf9c8183acc86198a7e23a98c867b7866283a8c92281a7c52b5c6622b58c869f846df27386dd9eecc829ee824594dcca294d4a673658256299681b6539b921f69b611a0c68232456db7e2a02e5b663278c98485598c9ca3649622354a819531d4da78a94c5018c61e018559b598808e56664b731589e906ac1aa92d621f2a3a21d752dd4a385696f18f94cda30e31287f6643776a8c1299ca6699041738748171a5ac63218993c13e7c5a63e7643f351a43da59c63e8465e0307298ae0719881384cdd23648e1278058f707098f5a58c642846695f18c93b99e1e786519695b51f958a31795499e1d51e545951a9e19509a55db4a4ed50772928d4226c9075a54c8ae4b2573f07884d12dacb6a5cf5f332a29f314bbc55a4bb67c725ea7c54c1d2064c15f332a78c416f5cbaa1028b0a983574f33a81d95d2c0f244b487b5d2974e5d6887a5d95bcb29d85ad632e2e27cc93295cfdbd6632874a6f2573b5ce973d660d98264b694f01c8365660d98206b9b218f5cbaa8f565cb314a905941e44244b484b21281218f5cdeaa045f330c3a3d57a6df327a6629b309a505881c09a0a5856e0a8a5c9842cb328a6506f41b92d54c2da2e62883a66c952f719186a94acd2b24bd8c5e4c2604f66b86a941bc31653c4097025906d0ddc3769bda12d7fec0729455d8b9199e316f3c35e0d68a8e84250032819001633ca067fe58c7282a04d353c90235389055a5caba1ae9d8a5a54b6b2da9bce1d398c52dac7421d198cd2c7cb1e2b68b6a881a3153b3c3860e280263b3694b50794820dc94d5a51d4faa50c3124d2693f0098016040693b499830e4ca6937294a7c19b4c8ce2de4cbb29ea6d12cdcb3632e41374ee813e496412f020881d001c12e001813594dc68294d69330c394eda4bca7221285ad72ccafe72c400b208800999cc66e70e631b551888a55a56971ad96952eee31a99c82b62ee46fb1cd86f999cc45a99c5cdf0f89cdd04cc1120fc8131a4adcde3c5a315737c05a73769277308f45a48c3da0d8691f1e08b85658c29a658691b1cd8b858b0c3064f761ab50e887e50f60178b0a2795d0ccea80552ef15789a14b7d2de22c9741481d2064bb52e333aa1a94b7d2de22b92e14b7d2ee22e92dd9adcc32956a6b53ded26e50180c25404e133de8e1123ec73623e605b214a059a45d46a51b887a51969132f18e15a43c14653961138449bdd5d1e9063138c5251b573f5cf97462299751052c08e53d414304f9272052925904fc13e050946da42d3ce4f286c24f5690756094863159551a40d3da199956da3fd4f6350a825293ca4e38568fb7cf9281a3dd28a3149259a3cd31e314934d958ca922ab8c35942c236942a561a3bc7b666b9f154e6d39a07868eb46595dda39dd5244b506b8a7906a0d64d1f2a48d1d853c9d27cda14e9bf64d718ea02d4eac8d61eca4d63d5539b340a2d54e4d39a4ea8be24e4539b2f58bda4e668e32d89b857bfde6e72f9efd6eac9d26ea9d9da37cd9a7118f5e79b46670b086659b2e6ca80668db1909e95a0adc76a0a68d74248f5240468d30f0a805224c892567644b3178886051a449a33dd5215f68cb89384215ddcd563549775a31c3fe6e468bf3658252a2f68c3416a4fd701cd6670168bf1878535786cd928359e1a91d68bb6c584c669368b7274a581079c0fa05aa0ee46f417b0ad8179019c06607966b38b6a6b1a2ce08e10a68af350a64595dc4e27da647f243a57691f89a1a2ae7c22df452f0dc852da27c8ee3058d0d7c0c2322949f01a23d0b22ca683f1869e750b1cb5e0b164f393c862e421661b93c8c52986682b42785c9709c7b29f356a70689c25573d6a60d655cb57295cd480ca2a4805edb6719ed93a1c1863a1444b3aa8449923c5169235f3f26c9f3d671c6b667163cb37da3c9a00c04ea004dfb37ea83d9bacce69ba56d710396d5a09cbc253a67ab274a82531acc7631a8c8203e8ac59a4de369a44cb719b8cb57f3de367f3400f380800d5a9c4fe5a965a7292a5a50b6ca720b6520328692019c4c32e9c45b470cc9b45) (ReplayFast.packedGroup 6 0x11883215e62f784b98955a8c8e629486d25a88811883c06293740b77ba821e03c88f2900825e8b689d2751a5ae7b680b61549e19086c0f27ba89d60979d46089821a15a9e1a02d617b231a9515c6c89a5c640b70119ce202d60c777888ba2d8a2f5197c16a9ce4173197817178fcb862759e3d7a6c0729675e6b28b8a0a916a29e84f86a63975e2b3309b6d786ca7a8d7a34a9605dc736ca085761c8da1e65d4b243a20d196cdf63a9865a1605cef059867612146f31ac9f8e1bc8c8d718cf36a2c53af19b93ad6d3ca0a7715a8f19f9a8d5ccdd4a71153af0ad80625cc9e5e125a0c54ded7f28ed8d094ddc3724dcc63a6a6536b0f08f2e6494e6f4dc93ae159936a4dd937a18e8e6e4248f52772824a4045387197a17a4e1a1896a3d1f2a308b213f5c8823f54b1f0e78b1d699ce9e7a659c71eea8ed5a8c6ba5a858cb18ba619019c4ce019573b0189ced21ed73a21e4dff06898c91efcdfe1ef4e6b1a18e69140cd66140582777ba86d407c06240757330189d85406c06240645230188521185c06218556f72b099c55b6c062609405701880551bbca8a1bb56a39ea9b4d58ac062a1e4fc737f8fc5575c5dea1f54c76a39a150d3c0620d3446b17f84694e2d9c6699537f7d1a3cd4dbc63a786536379a84514b1c9be786460795e8063181806139ac276a1246038a5940517dc9aa2709339140c6f2a1744ff22892c5124c8e2947406313f9572018849213f958d124c4fe17d96f613f85f69e8806217d86923ad84fe56182b6180945212485d69d585025b6a68a3ff9e769e1813a553861a8c245f713f94fa15c849312484fea50449312484ff01884fe55d84fe17d973257584ff01884fe39a93ea0c1806239a85f653f50870c193b539ace6a0c18e6a17da66939ace6a13f936217593e215aa96a4219f894d8c4fe17d93c539adc6213fc06213f936e39a938a45a916e175850279d9d524d8951e18694da562956626ea8ad4dbc4fe018924a39ac5f64df84ff0188e6a1a4936e5318eb618084fea0354c75a8936f1808e6a1a48062175936e1409e763ffa72e754861a03e8eb653193625b690e1531cdd2290a78626e94c6849888a5529e2a54f54c753194d14dbce6a17583127d19d524db962a4c956a38b88e6b018860217d94323ad8e6a13fde7613f96a15b6c9d21809e7692396a31649a4139ac5f63df806217d8eb639a94f626f8d923748a42175a8e67d194b6518863a1c596da5a89ee19c6d3c699ac66653d6663562951e554a17e99a659b4fa83024a25ff3693a8c66535fc34ee83024965e534d3830e4a25d6b94aa2ee54e8ae65475c2723ca71d5a8d08e21d8b4e755a9123464e6b39a957239a806255d8e6a5a885f6a40573386e956d5c7ca0a79456a339a95d717585f653ba79a4bfdd525324e6b4bf85f639a93e60c194f94bfc06239a958e39a957e4bfa72e39a85d65618d92575a4f252055d717d8e6a53e538f22ba5994bfc5f639aa9454add2b606192fd39ace6a15a938d56fdd524f8538f159a8e54dfc06253f4e6b39a937e56f938e53355bf1a495bea5a95d653486664f055d737485d64219d6956fd5be290938e534860250b8bd6318831652e8502498538f374938d56fcdd24e383124c9538f1759d6a18990854dfc0624df95814e2c3164a2537f39a806218094562f58a4256290823188316547928a140924b0c4934d420c3064fa506f2b893dd39ac5f639a806253f94f653c906e19995d541bc9be3748a42175860250c8bd6385907242086661349d723fe9fc27fc9c4689e8c4a578a8ea56f4e6b17d8062709906e39a94b541bca4255e97324e28d9226f8dd241b9e763ff850218687c27b84e6b709806229085d653f8dd218094322f58e1641c908275c8ffa39a9c4680b861a4e389be298a27a2319e764df92494e3d38e5c79bc65a85c2752d806253c89c20a08a4217594fe374860250c8bd638590724209d723fe8e6a7118a6289e94e6518a38221d9c25991c3124d044e39ff9331018c4e2018860251365a70c4934595dd3e60c09285832d9d26d789226e357070cd83328f2504b0cca0d24125387282897e83253831ec97054dfd38222e88964df9dde4e165372258c5699846831a0a53603e64275f1a37f4c4830e4935fb30be93dd7aae7ca4d24cb70be8a624f788ba4f244e332d84e218094456fdc25e7da91e67aa5aff8108b66030905e3cc83a95a2c8ba2d695b5140c5027ba4cb717d84e25a2866632d568b5a284e20c48f2218093195a2c5f6138a7194d8c9d208ba5766bf4f7f632926532dc6024ed40630189586138c0621388cb65a28f225bd4cb717d80621389bf67ec968a4d883da175915e32d948237d867e0ad8f7e5355fb36fd84e201885f65a2a7964d8c08e0c493616fdc4e2018a7a25a256f70c193e55a2c06255c44e3018849317d94f9018dbf65bd84e217d85d619f968a47ca1fe534a796124806251f5bf713885f653d56f713885f65b9d4f65b8d56e0c193e13dfe256)) (q (ReplayFast.packedGroup 6 0x1479c2d4d7c026005803693751b30b38539467cb862739d1914ed67258696ea95e96a90b3d2820c093e1082c20a9e485fa0829d5277d86520ad8df683ea2560b39e3629d8ea6772a1fe47c898a0468c4a14e919e42b95c203ea27e2b991b24d99646599966e27a966946cd4ca51d9636433453b08291f231282b6772898a0b38df629d865287f811a0928ea617ea09e7549df616084e613aa0fa895848e2c88bc226c9e3628e919e42b95c203e842a89f8f462b9808658da80a14e93164fe940250589ea502453b66c91b214e8d96878453b371904e3d3853a533968a52e453b0dc853946cd1b2519519f08282b6772898a47c82ce37d8a76194a1fe0468272266897e2638ea617ea09e7549df616084e613aa0fa8958b22a348f562148f2e1b8989646e46e3266897ea10a6f61b887913cbc5fa2c883c61949e36971a85279f8cb90d5d63656d420b17e865208283c216f8f2e0d54a67532956a4cf8b5e877435737d820a83f82ba17e86520f085be32682ce78d8d7e367a07232880fa4678a6680c854676c835611e4a67467820a1948df683f82ba17e83c216f8d9e81c8ca203e82be82e82ce78d85821c89e32948935e2f09d42532956a4f69542299950d750cbc228e963656d8d9675094cd467c20a1948df683f82ba17e83c216f8d9e81c8ca20b3a0ba467935315b82f1467cd7e12c90b24a393525b1919e55a53532f08a3a4d48b5e58595b6365a79a4f053534f7830249f420b08293524d5c5720bc53534d493556a8d4ca4f6a49e51d57c74ef83024975357194a18d4d4c20a4a385fa3a982ce08293524d5561722588c649c53571948df63a982f215ba4ce35f93565f194ce98696154d5c65237d8ea60bc856e9338d7e2f0a5766438d5646794ce98693dd467cb5e6e042f30bc9355082c20a15ca332871919e570c5fa4d4e8522bf8af210a519f15c998a1948df6159a4ce15c93524c4919e4f053531948df6159a4ce15c935251da57a53253530bea5ce4c9420b0b38df619485fa082858293387221aa8ea64d4935f8df93f94d4c5821c89352533a71e4d753532e18d7e5f18b5e7508d96433a48d082c2ce15ba4e24d4820a8cc5353989a4e2570420b6628d7e2f08b5e5f193524ef931208286d55f1cb5e5b19b814d4cbc20be9eaa4c88d566e042cf17e865278d8df60b39df68278b2283e83c6754858212884ee13a84e61bcd3521949dca87f91f225f827225386f2a01535317e8b220f28df683ea21a42b9dca47c8cae25f8a8a768a4010b3c5fa1949e3637d9352159a6260b383c2328a0fe16f80fa0af82ba15184aa11e972a0d5818e004a0190d5e2120d5a3850b3d352159856e938a6265708daa17e865278d82ce4ec93de4d593da2d78c4a7aa8a4283193be43593124f2a246273a4366e0905e950a07e40d8cae334a0ce2379f4a9908bc67f593cd0b3d35215b82ce0bcd7c60bc933d0b3d35215ba4e20b3998b41b95690b3c5fa4d4856615ba4e298995c288f8c4a36a865278d8b5e8fb94766d082ce66284726a884326b683ca4cf95725288d4690d9b82417a07e40d8cae816a0ce334952a2f19ecd8fbe3ee31282fa7aa9322290a2468319b824cba54281f89ce32b9f4a03aa64188fc56e8cc55c317ea8522bfa0aa10a535319485fa4d4857288f85fa194a4fa17e93522749d1a1948df6933a66a4f085724d7928e4f78b5e4339fc2570535f1c893de4f68d964ef93e64d793c999ae66a9e1a79b9f694c9746c65242c9d1aa14a566790a7c19e1e66a533935215c87224fe94ca750d4d652294ba35188ba5679d428b9666b1948df6933935215ca66a986c6524a3a71e98689be7f0a73b9f5a47599ac65237da4ce15c87228dfa66a9c7d56a36589be529957e51e9e6e72fa69599acd9695e9476923d466520935e516637f5058d9650493f650794024d7c8ba56853578df93d94d4c582194936a8718df6933a66a4f0a48e4da93524f7919f4d595aa46794754d5e8962d790ce4ee53534d79356467935199ae66a4c982fa532648f194a48e2e1666b16086524da8df6933a5ce194936a0be9412986e57a51d65cf1948df69339316967d31e95ec6360dc9a99946c63a846638f55d94ca4cf9572272a965787cd969a5863678762479fa9ea9890c5fa0f0a0fe16f82ba73e5cbb8919cba890451f728851e9458946006a3027905c2f2749ca29bf894e790822a8e39c2d88fc3c216f96d234aa8c95b4e23e9bf9ca210556c378991bd58ec3c288fa51958cd63258e96d22d896c1946c952728a385746cb86a148a8a74661c7018a1c5738dce2a2a879d937de36946648f2738062a148a8a9f0a5ce746645b21b887a6dd5d1ba149d1a1b7536b0189369900c41610a83ca30c410b04282215a5c0fa05b96958edc8a256d634b00aa7b557fc8c657f483b29688398c2c29a07861c73a9a1c55a5ca965a562db018a8a579fcc2a7f59e7d32acaa62ac8caa2185c0f3af9c0d4d8d3627115ba70ad825e7519d528b69ba6) (ReplayFast.packedGroup 6 0x4f74ecb0d984290e5c9b20e54e6f33f98952fad8be69b9a4d2e6c80210a4b934c5932696793112d4d24e498925a4a2927205099912b4d4ae52a9f3e52c47a74d0957e51e9646533418b7e78189082c20a17ac5ea498420b08292c11b8ca9212c460734ba56514ec38a0e18aa200a84b1082d2a64c392be4ae92769279cbe3e6411b082853a77d811a55c957618183c24cf85fa55b89ca4da94a21608d4693aa4bd181c53a082811a51d9df64cf957655c94121bc92fd17ad376496420b14e85ea08246038fc934917addf64da86e1082c53a046864e77d85fa0f6869241f87a6159a712082915a5619482507a94a4d2916253596f226f863a9c99ab23d38f5217b904e4248f6670d8dc67ed8ad22d48dda3758ec909cd3264c793464d0863a4b1420b14e811a41f87a6159864e77286060928e6e0c3820a534947e1bc9419082ccbe772897e193856612d85fa0f6869217a8bc2082827247d841509ccd922709dca266898a25f898e3748a42193a71217e9e3609c90de2e6925232e9ee242ba1f6709860109ccd92772827286f8a422e496464989d2642b9c265309fd252e4b93772899a262897e19385fa1aa898e78d90ee4968cba42ba1f6709842aa458d0233e99b117acd922708a4241d8d423d791c217aa2329948b921f38ade2fa8f6d39bcdd277d8e6e4c593264c7863a5889011467cd92840507f14e811a50887a6159958e290916e17e864e78d9df6794860642b9f1a709a6611e9ddf61b8dd52160453b17e811a14e83c21b887a53d7cd92374907d1e9d3da19285be1238f5e4cf957655c956e1e989ca532856692f94a2312919d3d7d57655c856e1e994c91b8c5fa14e864a0f085be123811a1b894224ec941e1e9a23e4fe46e31b89eaa14e936a3d7507f350907d3d7c6e217e853a0f0811a160a4be3128f5e4f893ea56493bd3d7cf5ea1d559326f919f351a2313d7e2c60be89be88ca2464c846e317e853a19283c216f848e046857215b86e2535958656393e6095863e366853695d8f4e1c8904e81095191b8c64a17e8a421b88dd23d793e24ef93c226fa17e35195a29a5a23221d90521aa8c4a7558eae7ada4f63828b327e64f5f3748a420f085be12387a6534948a26fa17e3518dbe88c90523129d567ada4f63828a8a8b78bc60d9a2391e9c25618f9dbe78846e319285fa96686aa1c88eae86d95c114ec6e214e811a46746e314ea32e046853a7aa87a61b846f39c9863a3d7a02d1b8c53a1bc85fa4bd858114ec11a15b853a1b8941114ec5fa046857215b959214e93e24fa93ba4f993be4f089be9465593564963914ed5c657694d65619482a37853a55f87225a695a5576d5da51f945e51689bea5955db190966653495da5225667095a8d678855c753694b256394865628d4626fa49e72f9f0d1bcc11a57186f2467d4121b8956e159919d1bcd5c68cb811a5719eaa1bc87a715987a64f893ea4c493ba4f096479c9863a588cf524249f891e9c7a68a482fa4c793267138f5e92746f30468eae17e86f25a695c616086a278d8a4259195be4fa93124ef90d64f389be3648dd25888d46568a22e2f088a221f8c4a4f293d29c39c26990854e7c556478b1a8760be931e26fa9624c855c71bc811a17e85721c88eae5a695c6504856e564857258ed422506941e4fd95db26fa119571c56e1b8856e15c95a757193e24ef93e64f293ce85f95a5571d5c653595865bc94827bf9519571d5c237495c6534945e52289bea5855c77588d9a4248fde3d49e6e51fa04251955c353694b2562951e54e8d96569c8a2568536751da8de53246f304686f20bc46e31b8956d467d33e52893da51d957255d89caa5846f315c856e4a386f20b34f2f61c95a51bcc53a1b8d3da51d95726a895763d49092713453b5f189be9669fc295da11a18e86424f0420b142850e1399e42767411b194a18e17e865237d935e78d853a77da09e2c8a0fa754858213b84ea13984a21bc820a14e941a772898a7549df616085fa82784e637da0fa194a71247ca1fe2c882b63a98a7604686e242b95c2625a80a66c956e9f895791b8c53a7728272266898a25f9d5277d858217ea09e13984ea37da0fa194a71247ca1fe26382b63a9935e08281922148f563cb86e2625941914ec20a14e856e8b14e7f01ba509356c0ea037905a01184a6158453b17e865237d8d5a14e83c24daa24258e858208aa01914ec20a8b186520828ea637da4ce14e941a17e8d5a467890e4d9935e78d8a7627485721c8851e625829a0398296591966627b8a0259a8e7e268884e59b99b1433d5da5718b8a433566f55e88ae54c566b81c89968be56672438a5248d93a9591d89603680e603e9e32730a46690aa24a23d887a66c4d5b4d9820a591a2c61948c9a7ad8ca23128df683f82ba17e83c216f9e365a5935e15c872278ca01a8b7a522082865295a813a55b8bc28f1954a3569515591cdf6194a4ce506961b53493e295e947d4d9c20a0b3c2ce55b535f00f935d147c9d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f08fde8b18182237a3c63fd90363fb8fc29c194a65168b5e9728cd907fc34609f81fe03e88de32a41ff03780ea4d79e364168d5a9379cc215381fd0d2d3224d093464d3933235496490d1d4a24cf957655b8d72598427f32d8fee3fc8fc23f7a2c6060d6369c18dc636494b1042c02a17e86aa0468dea440818204282b642b85ca171812213997ba38e8429042c18215c802a645a332046818237a827e40785720d2802a17e935e78d91020348fe611285be1028522080810a02e961a2e4a17e86089ca12f828d042c90e07481e26258b8642ca5c62ca834604244bf3c08eda3d390663718b5e53393de9279479112ca5613984ea40589522e1836f9bb989509fc11a37a81828b685720d2802a17e91020348fe68cc836e79085be171a03a288840a645852208ea2ae01b827e07898962e190b21da436f15ca332123844a0db98728d781de21da2c6299a17e953a05241b444b26d961a2e4a17e09c8dc62d79fb255a42734138f4e6a882faa1d906e4ee936e4f04183046802a17e8dea44080d21609df61c8827206097f261ca35e732853a0779f16903427337a9102295a6fe252821301f9c61060cbc2060820b4fd941250694069399401060cbc22e1961a06096363549b81060d48a516a57a4ef402b060802a15c91b9072c50a80d418300a857206e802a06084ee046857237a85fa17182b60bc418300a857206081bb19382f1060c11a37a85fa440802a159857207282b699785c606e86ce06041bb00a811a37a85fa07282b617184e613aa65e159a71215c8bc217e8dea0ad85ca99791023f9844a1aaa1fe10a8e3a5ee884a06e820a9fca1320719b566dc99c9082c1ba79e820a0c38272794420b532947618e9575072d35600a418329584ea13990162548dc29cf9c61050d66e55b402b00a9d524d4402b0468dea3f985fa00aa65e1929c5e0f08f8689085824d782ba86496d299f91022a88aae42c9eb6329814211e8852060928e1059ca27a6a8821e68bc264381ca62b81c64b79279072c1ca3de927e4a0a26249a41438b7a01900ac11a37a85fa00a8eaa306a19e20381420069cfa790864e17e811a00a8c1a3aa880e050a05e4a3811a37a802a86785fa3068eaa2038a5608282126cd8bc234e937a3f981aa0b3990e496927a498928a848837212f9aad084dffa858420b724842900ac02a1609df64a3402b00a9df6160418b3948143978842900ac5fa00a9f9e8d7811a817818a065a5aa02a80a229c81429b3a05e8d7a5aa02a80a20658a720508fe616082122e1852e0824213275964e5db95aea228b2a625420b96aa05e2e1890662582129789eb1050cfe61a88582082964e0508b8614be41a8fe420b24389d214789a2a23989500ae1c200a41bb17a928900ac11a00a86a23f991be17e858214ba7f65fc8ec69069dfe72781ba360890e2748a5669487ee70f8b3a26882960a4a7a662541bb0468fe69069c9e3b19dfe5fca7f61608dea17e9b4e39486c670f8b3a06e846a102820914bc11a160802a1a8a6ce1868fe617e8d4e2d4852e2748a569b2452f2f0907e14ba01a01c81aa4969262493a8de49f452f0b3a17e41f990e3549e2e21c904e1238f4e75c9aa239d9fc2314852e5334d4f842838a61c83867328a8a00483663d88d4e243a8b5353d64e353a4592d4c02a16a833204685821a88fe646f85fa2d4890e2748a56a229a5270f840a64399f684182920a6a2f52d4c11a00a86a29b38dea17e8b52728840a3948e5a7fe8a0206a9f6e65e926d2d4c11a3f9802a1a88bc216a85fa0828d3a21cc2ce41f89b2829904e414990e3d38fc267da3f66a8420b17e9be6643402b0468dea3f985fa160802a16fa19214e8d2a3b196d2050c1422f0402b04685823f991be37a85fa00aa7f65fc8cb23b1a41a77f9d327278b3a06e9e427c585c621982ba0828d821aa851e21c8429082cdea4409c5210289069a4989506edf1e12c801a096836626882a2625402b17e86aa0468dea17e802a1718a22285858206e89d296082ba3f991be08288732748dea3098c2e38b894a99982920a6822a723a412937420b16085fa147842906ecbc217e802a7c5811a3f9814261c9cca21c81aa2d441430b3a17e41f820a36c8d723d9814100ac5fa1aa853a16085fa046802a147842a38b894a959829a42c989500ac53a0468fe62f091b200a8db230b8e2e06e4db341f820a456830251d9ab653241bb85f907e35c97c60508d5221d81ba4b79c7ea3d92b106ec1c606e98f935cd4763149569050e78a5f1402b0468fe617e8d7237a802a12c9cfa2a890b271491020e28a02082907e92e8142456402b7c7858200a801a09684ae0e18eca0828a8a36c907e456842a06aa56e0a8a34a7ca8141456d3ba6ad93c141fe59a55d4d730468fe617e8dea41f84b273e8aa242c9c52440838a280820a92e8d7141fdf1e160802a006825a12b83860828eca2a28db206a842a0a8a34a95b9f2a35ce9068dd81430508d72404c30255a4f670c088c6) (ReplayFast.packedGroup 6 0x7d489a228c89ee1cb811e7934cab29582663e44c6f31b8f612e4ca3e48a4a6751894fe19093c50a5c3ea66e89226b4427326d9d5209c8fe62e4427315982721918caa17f9e3637a8a660349d5200aa29e0d6835e3d6a0320088a8a140883a2f0856e0a54273159827232a85fe4bd43471518be909cc56e754802a259856e2998caa0349d5232d8bc241ba3320d1a2c62d7833e3549a3e09c9a4932dc56e32a9d520d1864617f856e2958dea29980d2754906e8cca2c62d7833e68f8b862739cba38ba2d532ac9b67548b9315b9ea92cac4026e449b7754802a2e49d5215b89b62f08e021598d7e3188b2a0d185e66cc4b2b2ca86a674b4b2b15b85662ca4a677548a65318cd4235594a926dc566754802a26d8b9315b896526ddd5226d4b5317993f52d0c1162ef9c7a28c49b726da4e215b8b2b8b1a87605083452c6c3f26ba4143179814126ddd52159856e00a896615b8a4238089b69898c4a41ba2c68cc8bd62d789be9088cd240f90323fe8fde89e8b1a9848d3a891a26926dca4200a906e8b1a332a1d8bd68208b5e26f8dd23648dc6414905e4189d5640d8ffa7a98e0a2c6a27226d4b1b32d932d299c56e90949db2f58c6126dd4a650a938e52549a75469c6a54d4873294a6fd1dac9c22c6475b03187591c9c16e9c244a7507958e55f94d61299481051c2fa4e5413f237a40504dc13604f81464f447232959ef91bcde2637c46cf2749ca2897a5169bf46c736489be56d89e61c545fb89c93c917bc9ca84645eb18ea44916cc7ce7d8455b5b196ca5dc9769153ccce6c9452f61e986624897d1147d48a18f93bd138dc76730804617184aea0a44bf22fa2e5129c63a3149361112e57655c436f3648d4234f9f890d5c3726bf434b28ea115082c8b257f411b046941106cd3fa15b9315062c9c2272956d050cd467c2411b55d957253294761bc933d042ca2a282881100ac142191810a04685fa00a83c21088e2e1aa402b17e814219186aa042811a3f9802a034818a0509d52082864617e8e2e34e842a978807207f81d20788b869ab834a4f6957655a947619081b10d2c34a8b1836ea1d9fb20bea81e31493b90d2d3464d0934e138a8f2a0742970d2a2c60db844909cd0b216c420b00a8142754810a04685fa30b8fe2a248429050c142062810a0468dea17e858213ba2028cc4143046802a0a59f929b3818a160810a13b992635b8d3a0348fe626d820a138814285f827236f42970628582042811a14385fa12f420b26d820a55d956a51d956e4db94c9082e54e8b1a17e845418b0428d3a046802a0348fe617e856e1c8818a0d5829615ba5e20069cfa15c9ca21a88e3238b851e7c5881e0824357046802a0348fe6062856e0428d3a14b86a20a5e6ce504941a501941694ea2a9062c11a00a80d21c88b8615b857277d810a0688fe638085fa0f68692153864a1a8818a97880726459b36078a88221d84a617b8f6a3bb800628f8356433947e534957aa379589062e6ce2e1818a0e298720e1a35e2d08a8a2a88f6209881da36089d291f418b9b38b868e498960a680e603682a20a5a5c2156818a3608a56401418b0398c26062455b2af8d2a730a4669a0a871153c02a046856e15c9df60428d3a0348dea3f985fa4d7a24214b851e9788072645801207481e20678876235961a85f84a6953a11514bc10a04685fa1aa84bf38b8429129d3da55d936655a436f7ec82fa060c8ae4f3410b129811a37a85fa04286a276e8a563948646193910200a80d23f985828cc8182139840a11a41832f08646192836e61c83868ab81810dbc646193864a0db85220808bea02e89b68b1a17e12f852e4c9931e4d0936e4d3452f860828d0dbc5fa0db44a7046810a1a89dba2958bc217e8e52191864a37a910200a85721c8a622645820a129a55601e8c95082c20a2f044a700a811a1a880d21c88b8637a85fa6d386c676e89fa1918fe6625829a0a88296970836e11aa4660f19e310dbc5aa105410b0468dea17e910200a80d23f9810a9979c5e0f08f8628282ba0db856615b854692f847a312816e05780fa7f3a386899807207888762f0834a8b1844a528966255d444b7f8a1e50d2c34a4cf436f04685fa0428f860dba47a160436f04685fa0429c5e7bd8c020ae83c237a935e78d802a0348fe615ca1922a88aba7ad8ca678ca5d10d5e17e0d5427f219886a1c99d31060cbea0e180127988c95042c10a754856e8cc810a80c856e00a9d5204685fa37a91020348fe6060855a151855e79085be1719c520f28a2228582ba2f18c268dba1762a98382269a4de07f89da09f81e221da2c658d836e4f6957655aa8da51d436f41ba8763649ebd0d1e1e64c8427f01ba6ee25441ff03a81d207888de6004183042856e159811a00a85fa37a910203481822959cba714897a25f89ce1588b8612981fe08d807a39f989507fe0360db8951060c10a15b856600a9d5204685fa0348fe62f089b608f8dea4408346953834a07f81e221da3c63fb8ff2)) (q (ReplayFast.packedGroup 6 0x1988c6a3a9a4ed198c02a2a5891203e86ba2ac803e198a4560f58cae03e86ba198a70e31288da1ac916e45590a67f188160718ce665346631a4873e1c3866242982c2382473f445802a06689122ac8a96310873e2f0a822447473f1ac921a4838dc242f436f39380fa1ada3daa0b8bca31290ee0798cc609c8bc245b9156435a3ea43f890a26a9fc619090ca25a836e8f7873e4454cc700aa8a22448cc5393c91245949f700a80fa1ae86b68f989f5370c12a659491324490d6451a3fe9dc4db318b9fb5244cdc238a802a06686ba2ac89122a585fe9058dea36c8c3a2a14e2b42b80f9382c30e9dd90c9370d14603e910e0c583124298ffe43249672599b3536cc02a2ac803e5bd83d636bc64ea114d8f1f69525334e81a3259525333e75e4434cc700a8ab22a58caf31089f532ac9ba89d4baf3c59cdd2a1d0a6453a57e44749f700a819a0088a961ce90465ad49675ae994d249df7620488d230d48578b581991cee43a108c422066470f03e88d232288611b1da2a69284ce66643ef6cd9aea0fb9b91198c0fa5b088d27a3463738b8d7d109c4260ee819918cc726074461f3648fc2414a0d914cc876350890a95789260a1873a29a42d3364a5da3fc419b0b4931a14c94328d4853250c819a3319d5250b861e8f4453333185324ed944609ca7e514cc5320b4c19a0b4863250ca83e15ba78d18cc2d2515819a189863250b9d524ed42d319893b60b4a3be50c42d319893b606686c650b82d218d94250b4d44e1b1942e3658df60b494527b78572512942a3519446290a6528aa968a225943a50d8a8650f46c709c9445198e83e06642d3066861a0b49e764ed42d3511819a186a1ea872419b511944e215944a2eb827226f942e25993b6095866251593ee2d7a4761c586c641389f622588ae22e819a0b4943e50ea09650d46632eb827250b89be215944a1c38662509a73a4fb470f2eb827250b8d9626f88565128cc687a945229093ee2d7968a837870e50d943e7839425259cbae09c942e46b8cc5215d44e2eb944609c942e33180d251489be21594567e290923f7a69632b48572eb8ea6215944609c942e3658cc6034945232b84b635195a269a86e619489666fc8caa35f4caf2eb942a15c8cad215d43a2eb944609c942e33180d25148a424fb8cae7bb885650d4caf2eb8cc651182724e74baf511944e50c8cd232b8cd25148bae87293b6333867e5128e9e6d44cd350c8cd2515a9563c8a721334d43233190e643883120c1931a4eda72e6e994263349441333ccc622588ae22e943e50e9dde50d4baf50c831250c8bae515931a0c18f224ed4baf2eb943132bcd8e3314baf4218cae2eb8cce3534baf3998bae3314d8f2eb9085353ca429324d3f4788eb5334c62e7cf4ccf26f944d331d2569f1931a51183024eda80e9cc4caf364944d32ad43e438889a222a1aa4958e6250d485722896851d5d56a2f695291b9c8d24e0427b36a8266782827a944868699b427b19c8daa29d827a5db826693f9e829d4821297b8dde32a8a56243a4927819cc27959f6509ec9d232a890e5cd885624389d25cd82121cc80260999d2e9d48a563778756701827a9bf8dde97f8a562439e06795a6a21b98e5e1668e791d5cdaa2748a762439736084873241e826672ba5ee2959d2277ba62619c8cae5ea9f669f787562e7859a1b3917d31bdd528b04aab295a5f11d5ddee32a860a806860a7818dea0848a560cc87561cb9c3e5c847570f083ae1829dee29586ce15b821209989d21ac80fa9d4894629c829a9268d8e85880320e390eea2a91be625813a46691a263291a91cbc33242743270c1948d084c9d224382661108dae2aa8aa62a28caa77b8a5608486ce0c99f5284b9d362688b3a1cb8756252a6fe087829a723804662587ba3318c6e078880237a8e4d331caaa2a98a562438e269964c6f7a4890250589ef9299b991d5c26624389d236b83262688b3a74da12e77b8a561b3821238d8e4a3429a4e6e69aaa6e19b920e78cc25054327084832638d98390c9ddee29586ce15b894a0a68c6e8da421309989d2243821274d8552151a371084c56e08498262748a561d5832627b8cc63dca3920a687822514cc708498268ea875527bd8268ea8a563dca3924018c162e143270c9a3c250c475715b82126098dae32a82662748a562439f5284b89a21c18b3a1cb8cc634e89ee8b593ee62580ba0a680fe4018946a2786be5139436512959e56c875527bccaa084856e24389d20999f5284b8dae268872e3318e2a38b98262958cce27b90069854ccf6098aaa2a989d2295890e333a9262514ccf0a698966bb93ed331d8262a28a56243894a9bf829a72398964fba2d630595ba6bba3d63268ebd084c21210a9dee29586cd32dccb66d99b7a3319b7d32dccb63338cca6e24cb778a9b69084ddee29586ce30b841632d8c2e306802a09989d2295890e252a6fe0849f52284a3563954cb732a8a5638b8e2a60e89ef274890e09984420488dae2aa8aa6) (ReplayFast.packedGroup 5 0x4354033455808e42982fe443400f0db800e04f804200c9155003c00e04f86b603e86ba0358bca07991566d290d5003c13e1ad80fa1ae80d62f281e6068804245591ee003917104fca960db813e0918ab230c804245391664478bd23b083b904fc02204f80f90eed1562a98a962dea2ca706436f42991460c580424434247010914600892363334043451916609c915626f802a2ac8a9643f8042310911e091914e89e8ff23f7a4764374247290915626f802a06680fa27d88762388a624298fee0c3a20a43d90c9010c02203e86b21ae8ab22a58a52249403f3f38bcd008c36e443802243b83ba45180fa1ad8bca5bd90a9008c9120db914600886f21c3884200cc73e83b40231c386f2091914603e80226d291760c590b605aa0ed008c70e45186f226f866203e86ba0fb8862a0ba70e21d8a623fa9d7216c802200c8d429d24033451866226f886221d8a623fc8fde7c3803271aa626474403398991cd008d1462448022010803e00c86124779c6a47f45b318b9f890fbc70e03e8c820db891234f8c4a1bc91461988aba2a58d761ac83ee45b9c027f1862e16c470f45186f226f82461c38c4a25a911e453a016335496b1c38c4a45186f226f82462449232484a27a22b8ff640d9ed2469470f45186f2244836e37c870e1cf88430c590c11cfc0fa008804200f803205a808e462470f37c88620db89123b08a960918ab230c86f22ae8d7603e8aa61c3816a2378b7a460808e7228d4245e470f244836e45186621bc8ec22a582462ac8c322ae8d769d2842e37c9e2626f886221d8a623fa9d723509c221c3920a210a502485470f2f4831642e46f310b824645189120db80fa1ac8ab22a5921a48e920e26a870e30c8ec248b9f4e89e8bd23fa8ff66ff9d7240d86c22108cd647e923e31288de94086f11c3d1469d880fa83b816a461424745580fa0ee88d22188c4a1ad82462448022010803e00c91667a7839645b46632448a3a290921d0eec3ba0fbc912008804200f803245991563509e9d0eec36e2448ec22ae8a9635d9b9d0dbd14600a819a393836e0ee8bd645343bb2ac802a244836e2a58c362ae8d766e386622ac802a00f8ac2244836e2a58c360fb8eae5a583d6066802247180620d883b90fbc02a0668aba2a5891235d8ab200f9c22471806281383ed198c02a2ac8a96244836e30d8e4e066866229080fa1ac8816233915645389da445466300a836e2ac8a962448c362a181990dbce4e2ae8a962b0836e))) (ReplayFast.packedGroup 3 0x8d4a200a85fe09c802200c991601080d784f8739010c27200a819a5319192516403300a80226f3819a17f80328b5a0ae074403300a819a17f80226f380d203c80d5008c0320108baa0cc802a06685fe92b80d2528802284f8a56274a6a230e8e62035cb8658c9a21010c03200a819a17fa13e857403392b94a2034802a06685fe00889d2a18a2d5008d49e52c94a64fd94aa28e8d92837968a526a86a524400f03e8a72008800e00c8fe6451827201090d638a90a60c390ca274a759010c0328ff800d00cc032008800e295a746)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,18427031855117),(2,7017952859361398823),(3,195),(8,8914933196857908),(10,98989),(15,13484220707281481),(18,1025688344169342310921),(20,3699591022661129),(21,58556597),(24,96949),(25,2111524470667882517),(26,2960719208271909),(35,25807876639),(37,8670640303837831),(39,14321487254151),(43,4439649723683007655),(45,4348978146439934609),(50,7297240422642094598),(51,17417757629130),(52,34020360849),(53,12943465993381),(65,26883465353),(66,27971127451),(67,1607748180564536662731284),(70,8954172292018272),(72,27702433451),(75,8318657665518213),(76,9436912354597380),(77,7259959083409935),(80,4477021455673901),(81,7188073398179871),(82,25807847455),(92,6839054574894724),(93,3735817413582200452),(94,3500961729890296964),(96,7188484775518750),(98,45593),(101,14179607584911),(102,88108),(106,37294097),(108,25918197784),(110,25954168976),(114,8600133716503205),(123,8916240075401860),(127,13836010201733),(130,4330644124899490833),(131,9714466960714244),(132,17417087839897),(133,8536936703509),(134,1857398953068971504273),(136,3843905110712587398),(143,28501422229),(155,12599998097555),(156,50687585),(158,17557479583385),(159,2347067285604872574606),(165,1810848582308820441613),(170,16379843271310),(171,3771846210603000457),(177,2292093695785997353),(178,181065),(179,41492600),(180,24275053769301),(182,2309813579994122501775),(183,21381065870),(184,25543128214),(185,25543128206),(186,25543126158),(187,34279874207),(188,41496720),(189,8670640303840903),(198,20075359784997),(199,20217631100425),(200,7711229236749),(201,13218324178975),(208,34005150367),(209,9019798987018281),(210,4265433515731536),(211,17418421623429),(213,4262332938867217),(214,24204364420),(215,30648916133),(216,30646815364),(217,30648912516),(218,15692245060228),(221,4205497726609199748),(223,8389780305698474),(225,24473325190),(226,30917876903),(227,30915776134),(228,17209580676266),(229,8744182537301),(236,20484589639178),(237,20492643227691),(239,8812748686321823),(245,16103756617354),(247,7331291516149805),(249,22860061229),(262,55617612),(264,31724753964),(265,31724754084),(269,16524544678060),(270,33864364156),(272,8142461599575702),(274,33864360060),(276,5444222898795205134),(277,4277623693581833895),(279,16524806543015),(282,9024618082165930),(284,62738063),(292,32400826001),(294,24199113355),(297,4584540200322529294),(300,16654588274322),(302,8597929985124405),(303,24206058492433),(308,50412688),(312,557184369344361138303339652),(318,32931145365),(319,1848138245111037591568),(320,17416819386501),(321,3681987377532010513),(325,25412323989),(326,32932976805),(327,6415946465705524),(328,16791892478100),(331,9023995178461269),(332,421482916497731359020322951705),(334,12531150970023),(335,8918235369273498),(339,8175708781453884),(342,17345809541728),(363,7826077127376555),(364,13449174320448047),(367,25550742698),(368,529828845200978394488836),(371,27298446990),(378,2291985805798563345),(379,4477021446498841),(381,28494053977),(382,7508379984760862),(384,33862787196),(385,33199580821),(387,16593392058001),(389,33873296044),(391,23450420048469),(392,8594349444332040),(396,6168417304645764),(397,17693851101364),(405,25952075418),(406,17555863726232),(407,14251951205521),(409,50393631),(416,9024753371012770),(419,4582425770742852750),(427,17209454072986),(433,8597240907065892),(434,22280832846357),(435,15146920528537),(437,2183724730905022996),(439,16798344123028),(440,15761235076754),(441,17626474847949),(443,1196994908828661816312965),(445,15696548434117),(446,15695472822345),(447,15696547383940),(448,15696548432516),(452,14664815949457),(453,4476815299096638),(456,1211263484088310786251426),(457,6168417304649348),(459,8530454177733291),(460,15833181032070),(462,61962410),(469,16520083456045),(470,3027142627265470812697),(471,11971012995617333),(474,24206058496025),(475,16038668087956),(481,17557486951614),(482,32273441417),(483,3609645009848277568),(486,15970888681608),(489,1192253247725067647115305),(495,16593130987181),(496,4330717392616596032),(497,16108059989642),(504,2183160955518882316),(505,5984763572326273548),(507,49371811),(515,17626207216301),(517,31730014916),(520,199467),(523,17350524261044),(524,47526547),(525,11759150178276422),(526,1197068967218921337354402),(527,11759150178276366),(529,11759150042745870),(530,14389804357263),(533,31724755108),(534,11759152459977801),(537,14321487285390),(538,16383207117966),(539,16383207115918),(540,16796194539673),(542,16520376848465),(548,4265291104408081),(562,32945579709),(574,14390073040969),(586,11969020535539732),(587,11971014608316948),(592,2254834587440967422636),(593,15147331848340),(594,17418832654996),(595,16796599290004),(596,16797136160916),(598,4475091667943983),(601,34409108525),(605,16386434642598),(611,64848543),(615,1903696626282421065782),(617,4546819796864385621),(619,23380213668425),(621,25952057953),(634,2183725623458164249),(635,17624190787697),(643,9024753373896354),(659,13378805572868668),(664,24202299093072),(665,8950048045432895),(666,298847063504384990979989998614),(667,31998188233),(671,22279762250253),(682,8918856799451309),(691,1145755686969908156450),(692,8954172000205876),(693,8988604247671471),(696,16513104921119),(697,27567399557),(710,17615031654925),(711,2165675692272667149),(712,34274890911),(714,17623877442061),(717,8953836360801454),(720,2051559160552304227471),(724,12386299042344),(725,13378666927254061),(730,4186672297880359484),(731,154946088945924224387214277630507),(736,21917385281),(737,63034056),(738,16519559434782),(740,4476745906692173),(742,7367647749560996),(744,2365785796453772675276),(747,20145018522125),(748,12956179180864073),(750,537803925088226399416819338),(751,27291900075),(752,55673428),(755,11971292707461705),(761,30917873289),(762,17614509248553),(763,586580704477760980259844),(764,16792828307501),(776,4566173758384342178),(783,17349582624940),(785,199463),(792,24192019029),(793,2183831177381321289),(795,16517265670721),(798,16592452820682),(803,4602202692574348450),(804,4620673727438872226),(805,17624986626133),(806,66965167),(810,47270107721),(812,17487022103726),(813,16386971770993),(814,1163698193149439382459524),(820,4620287251521308820),(839,17349985278124),(845,17212950832818),(851,2292234779155800126),(854,595742491676815388578223241),(858,13494294972461),(860,16516061650528),(863,33887201460),(865,8460705126259886),(866,11759150178275854),(867,7473120307874317),(871,17556665624210),(875,17205822575775),(876,13449173917794863),(877,3700037106596127366),(878,50497644648),(882,14872049183365),(891,17556413734078),(894,33081648821),(895,50409489),(899,26130208839740),(900,2292234984643134005),(901,13378805572876348),(902,17557354021039),(916,17626207213756),(920,7508385767961233),(922,34273578655),(923,4349823121664053289),(924,26267917802558),(925,26267916753982),(929,16589365534367),(930,17626477227246),(931,17626477227198),(932,17626477223102),(933,8988952148672702),(934,17557085609150),(945,17487425035950),(947,12530343827111),(948,31320526473),(949,4349789523479975567),(951,28642218644),(952,203529),(953,207625),(956,17349582638764),(957,203541),(958,17349448422060),(959,28506688165),(961,215833),(962,199475),(963,3510866557864383896081),(967,31320526470),(968,66928281),(969,4476193597595150),(971,3898511326529275945),(972,217897),(973,27432946341),(975,14252496207505),(976,217903),(977,4511953607518947994),(978,29970737288),(979,211767),(980,215863),(981,8811239547181722),(982,24204364437),(983,4477021458577493),(984,15972892217385),(991,25809723456),(994,8989020060222626),(996,15146913442949),(997,203589),(998,25854785908277),(999,2051559162755627177626),(1000,215881),(1001,217929),(1002,219977),(1003,213837),(1004,7659925611664938052),(1005,211791),(1006,2183160955652041257),(1007,217935),(1008,213845),(1009,4241209726852490394),(1013,14539889450458701),(1014,23380216818244),(1015,215929),(1017,66976449),(1022,220001),(1023,27824829073),(1024,33750622413),(1026,51730597),(1027,7335878509758284834),(1028,32241630737),(1029,17414668774036),(1030,17693852422845),(1031,17419644021429),(1032,34288803511),(1033,5912985871642284561),(1035,591340036788951420008462),(1037,217969),(1038,8495403609958545),(1040,4370912536454677),(1042,1792762938340823075972),(1045,32400817809),(1046,6838365632402564),(1050,14872042625189),(1051,16513920720993),(1053,8744182524476),(1056,17475986571841),(1058,1163753714160272790331529),(1067,27833745041),(1068,63824105),(1088,8918858810620077),(1090,8388202045202079),(1099,50412696),(1100,33743280836),(1101,14252499099295),(1123,27567399560),(1125,16383072362129),(1127,13238068087908889),(1133,17624949082645),(1134,39919656),(1136,8606205913668),(1138,2254762346145783273513),(1145,13833189533829),(1146,24602028179),(1148,66968735),(1149,25546276491),(1152,8986198528588988),(1153,2217327442460668109328),(1160,4620674625356528802),(1161,8175708781978172),(1168,4620282295089391124),(1170,17475181265473),(1187,41492520),(1195,3284752522136550928),(1197,2327159119043540573200),(1208,8425379550273679),(1211,7825802248416935),(1212,14175569224269),(1217,4330717661055984144),(1218,8175715633625129),(1239,17205419924107),(1243,2292093696853433897),(1244,6696455190109734),(1247,16516204277872),(1249,7507628783386257),(1250,4348694884756828817),(1252,4548086712893725208),(1254,4638192791921692717),(1256,1211143742593697291271330),(1257,17620139024401),(1258,1182624552886484941218436),(1259,12600003352735),(1381,8178677567555720),(1382,13215383978024),(1384,4406377430949941),(1389,4265431905122384),(1391,48033822),(1394,8881054496123422),(1395,17626188302980),(1396,21381067406),(1397,4477013928471087),(1406,16314620021413),(1411,8881051532552734),(1412,17557486938783),(1413,14175569232465),(1415,4511425704485265035),(1417,34021153453),(1418,13011109880462),(1419,8918235100058308),(1420,16519565201972),(1421,32264745577),(1423,8206289616549968),(1424,25869827763288),(1425,2292234979666317849),(1427,14595554095751),(1428,17418427929284),(1429,13378805574976060),(1431,4330505730185798208),(1437,4006951489757084331),(1438,15970754441873),(1439,14251955401361),(1440,66928270),(1442,4265433113081929),(1443,16589230005905),(1444,27567403665),(1447,8989227832695505),(1448,8494098489361561),(1449,12389932361745),(1451,4331774299940685968),(1452,8881056112503360),(1453,31720032301),(1455,28367202948),(1459,34397032465),(1461,16868134976171),(1462,58550948),(1463,1173624313789246650456),(1464,41480257),(1465,50412664),(1467,14592735267477),(1470,14110350187659),(1471,34287992462),(1473,66930335),(1478,2217327018047162318865),(1479,31729223835),(1481,595813447149213152348541572),(1482,2356471999337510821538),(1484,1173624031762355088943),(1485,8986886527348377),(1486,16868131830444),(1487,27967700104),(1488,8425382101751980),(1489,8953350879502959),(1490,13838426120841),(1491,16593534132878),(1499,8670639898833543),(1501,8954164760848949),(1505,30917873295),(1513,4439155489700871180),(1518,8811238468959898),(1525,9022547631876149),(1536,14179607584389),(1538,29979923501),(1539,8531211577286306),(1543,3717731950794407967),(1545,17414661163673),(1546,34556203750),(1548,8458424874229264),(1553,17620553787442),(1559,31318429321),(1573,15965241806889),(1582,8812479994763946),(1585,31730014875),(1587,33750620868),(1592,17413998744772),(1597,9769041796105),(1601,24200636433),(1603,24200683572),(1606,17486887375534),(1607,31333124745),(1620,12254926890029),(1624,26882675334),(1629,4476189296061999),(1632,14318921349137),(1634,32253751408),(1639,16588959996561),(1640,8460567284127789),(1643,8246431608559242),(1644,8177090298945577),(1648,8598481078889020),(1649,3700107410116532395),(1655,2356470166655635893391),(1658,3970782161138690185),(1660,2292093695784419887),(1662,4618383303241661493),(1668,9023988832691733),(1671,31174217745),(1672,15968194580525),(1673,32946890917),(1680,34404386861),(1687,8918854247750298),(1689,4602589859456320674),(1699,34274891935),(1715,13079560617005),(1723,34409105453),(1727,4262332937292817),(1732,8597225983199765),(1734,22962928652814),(1745,6837817086647940),(1746,16808968735),(1747,17626207189147),(1768,8672084219759766),(1769,3843905866629460625),(1770,4547383647703741076),(1777,27829026457),(1778,8987161406308011),(1779,12392904873637),(1781,31855302309),(1784,2254760798308279806509),(1789,979387260800707376523407),(1794,3681984076846471689),(1795,4584117853912882256),(1799,4620287254184906813),(1801,32399237765),(1802,10280714513697284),(1803,2254346541849518361241),(1804,16173281397397),(1805,25854794034713),(1806,49888918),(1808,2310120247737570400922),(1809,26267915415087),(1810,4367979984651125922),(1812,17418838718652),(1813,34426707134),(1814,8388202044153503),(1817,13449173781479983),(1818,7984500742729),(1819,4638407825520951988),(1820,32936921749),(1821,17279518606498),(1822,17271987721866),(1823,16383207117454),(1824,14252498304657),(1825,1206365692757855750936747),(1828,32939009701),(1829,17350251342003),(1830,8354875116201114),(1831,32275026660),(1832,51734693),(1833,64313509),(1834,23130361487),(1836,32273419941),(1837,17349582608037),(1840,13353362459780),(1841,8882986581084332),(1843,16862759955090),(1844,32274502374),(1845,15146926027397),(1846,31333140593),(1848,152403331185783162424751009894532),(1849,4457805617201508002),(1850,24200687668),(1851,16378768211601),(1852,8178677569393288),(1853,16524545202348),(1855,153381),(1856,34291966623),(1857,4006810750383381671),(1858,16237672551956),(1859,8918446095049397),(1860,2273262788112292355734),(1861,8636489138272940),(1863,17350243215509),(1866,34426678943),(1867,67239607),(1870,13378805574973500),(1871,2291985804189792303),(1873,21380014731),(1874,17208511928986),(1875,2292234982623837237),(1876,93855),(1877,213885),(1878,2292234641039718455),(1879,15898807721622),(1880,26267917774367),(1881,41756302),(1882,1664618355243453288329295),(1883,17557486934716),(1884,211839),(1885,1173569882257803485246),(1886,16309915047562),(1887,4477021457526846),(1888,17411577047706),(1889,8495404427872392),(1890,917783781660757141558409),(1891,25320875151440),(1892,16797136956100),(1893,8882986311865004),(1894,32805067465),(1895,16797136956052),(1896,16796599294612),(1897,14252096437905),(1898,34290130079),(1899,34289608370),(1901,16589229743775),(1902,17626207205569),(1904,17617463625773),(1905,615279254435253919414559369),(1906,50675350),(1907,31320004773),(1908,5912916810046411272),(1909,11759150178277958),(1910,27835835019),(1912,24204447889481),(1913,13237654829449801),(1914,25854794588745),(1915,34013014681),(1916,66928278),(1917,50675353),(1918,15968196153389),(1920,54595601),(1921,34020895415),(1924,13483184410630726),(1925,7444104398663094806),(1926,7612354713697942),(1927,591413425581023234375190),(1928,26267918560799),(1931,25855600667189),(1933,49903779),(1934,25819426965),(1935,4331668884925264534),(1936,29712021682),(1937,16797136153241),(1938,8989365795647151),(1942,4566455509313231514),(1943,48053902),(1944,16315023723140),(1945,8918858820065980),(1946,8914933201848987),(1948,9024618898758332),(1949,49888921),(1952,34017225417),(1953,50423967),(1954,25922438221904),(1957,2292093695781527081),(1960,26749511816),(1962,17338554447969),(1963,7613042710096008),(1965,8389711585959597),(1966,8811378329098891),(1968,5912387943879447048),(1969,17623356334633),(1970,5984586550283639308),(1973,25854790905911),(1974,4348800437873095313),(1977,3898442266671648901),(1978,13833995626641),(1979,32399241873),(1980,4566174034208326818),(1981,17418838702235),(1984,3699754734366028405),(1985,11547633910583816),(1987,25854794051639),(1988,1118121352194846396996),(1989,27296102578),(1990,6838846670840452),(1992,16795894581781),(1993,2356526006798912675490),(1995,33212975304),(1996,17349178398892),(1997,26488166565),(1998,24199110708),(1999,8744182524478),(2000,45956750),(2001,45956753),(2005,28628559496),(2006,25543128217),(2007,64317079),(2010,23932512403),(2012,4602130050040018070),(2014,8883330581113012),(2015,4475091667938863),(2016,41757838),(2017,26267918593086),(2018,26267918594622),(2019,6836922120737924),(2021,6677217972756),(2024,586208347920316431466054810),(2025,8636695707220652),(2026,11757088458445326),(2027,4348766559171064465),(2029,26267917808190),(2030,2292129434739424793),(2031,4006951489213650586),(2033,4477021459104336),(2034,16592989691590),(2036,2291987044768715311),(2037,16245767606917),(2038,14589760940097),(2039,16512031179289),(2041,612804715951486085588665498),(2042,34426711230),(2043,4620674553679009439),(2044,34421688365),(2045,17557083483807),(2046,32930613897),(2047,33201667738),(2048,2338024478456954309269),(2049,2291988142534986814),(2050,4566244398649936060),(2051,34273574554),(2052,8354461990884038),(2055,2217796243169519673480),(2056,11759152459979334),(2057,181071),(2058,28507736741),(2059,26267918564407),(2060,64087735),(2062,17418838718645),(2063,8918441256908973),(2064,25854782762537),(2065,3735817411837107844),(2066,11759150178277961),(2069,33191962760),(2072,28963816403544),(2073,16383207118025),(2074,16383071589009),(2075,8706511870202504),(2076,34290130110),(2077,17351061129396),(2078,16247378249867),(2079,33887211188),(2081,2273100658112838574729),(2082,27824827531),(2083,16313948932740),(2084,34290130095),(2086,16455819415183),(2087,34274895007),(2088,16455825729186),(2089,25855600683096),(2090,62773993),(2092,28502173726),(2093,8178677569393348),(2094,34288796335),(2095,8494579525980845),(2096,16866929109171),(2098,8601230931712085),(2100,3500820990655270020),(2101,13449173378825263),(2103,2183901753897950761),(2104,17693313178308),(2105,17418428455620),(2106,8988604915876527),(2108,4403303646150344340),(2109,24335165587),(2115,17479206497888),(2116,4619862287038059068),(2117,4265433515735120),(2119,8989433311367343),(2121,1173569424516829970999),(2122,23380216818196),(2123,8213862748890262),(2124,16793897839116),(2125,1173497824663765557310),(2126,2292093078384443951),(2127,31856875685),(2128,12955629020824141),(2129,15696548432533),(2130,2291985805803291183),(2131,7755223312452249),(2132,32928516757),(2133,16792829880365),(2134,17487963212982),(2135,25277581357),(2136,17418423458468),(2137,8988945152032399),(2138,8606197247508),(2139,16731107334316),(2140,14250881662618),(2142,3681702606172103232),(2143,34139075191),(2145,63820488),(2146,13286388872337),(2149,17411578356890),(2150,11759356201950734),(2152,11759150178277902),(2153,11759152459979278),(2155,8811378326978195),(2156,9024618890623149),(2158,13215378764384),(2163,10915891057026070),(2164,49888915),(2165,8458018987737105),(2166,6020791612624900655),(2171,14321487258247),(2172,4006809511820611227),(2173,16588957899428),(2174,15969947823752),(2175,49888910),(2176,17205822579871),(2177,7825387641713289),(2179,31722920581),(2181,4259153482142014085),(2183,32273978056),(2184,16314218419850),(2185,2217922836815846672558),(2186,2051487103508289498246),(2188,4477021460683864),(2189,8493823476189841),(2193,8877339875525173),(2195,17350255041204),(2196,17350253701299),(2198,8460704186473646),(2199,15147331832453),(2201,16797136145029),(2203,9023792384941711),(2206,24204447887437),(2208,24202298040397),(2209,16310720088708),(2210,16731107859630),(2211,28501420683),(2213,14183081222733),(2214,2365785831087974996642),(2215,32930617509),(2216,26267918565943),(2217,6625946055496231),(2220,28494080651),(2221,4367980190405057186),(2222,5847829510902309),(2223,17416687291012),(2225,41496696),(2227,16524537583269),(2228,31326309001),(2229,31724750893),(2230,33604332179),(2232,39919681),(2233,24206058496073),(2234,7329771746778639),(2235,24202299088457),(2236,31328406153),(2239,8882986581084364),(2240,16860746704530),(2241,29703875726),(2242,27957471889),(2243,13449173906783279),(2244,32123213455),(2245,10280714513697293),(2246,16520352670281),(2247,29975465615),(2248,45173397),(2249,2347068200328217056398),(2250,34556203687),(2252,41496616),(2253,4367838968524921506),(2254,30915776137),(2255,31730801348),(2256,34560663617),(2257,16866927020693),(2259,7259959083209865),(2261,34556985024),(2262,32123735686),(2264,17350252662964),(2265,41452072),(2270,37782047),(2272,27430826060),(2274,16520780027977),(2275,2347282539802848684575),(2276,15972892756009),(2277,30646815369),(2278,31317904009),(2279,11978435248686),(2280,15349719259661),(2281,29979920429),(2283,14320669106830),(2284,41101321749),(2285,2183901135422659145),(2286,34426711278),(2289,47270111824),(2290,34272269471),(2291,32252174448),(2293,2337790363848125536427),(2296,17546997218948),(2306,10464725373572),(2309,17414267180191),(2311,16589230792337),(2315,25854790888985),(2316,8988539551313567),(2319,1155105053072698666549),(2320,45956758),(2321,14539887831195150),(2322,2291985805800398353),(2323,984109663875323186975876),(2324,34426666638),(2327,7085277128763537),(2328,6977933679333511),(2329,12252776573075),(2330,8317003665267213),(2331,20438913609),(2332,28360124552),(2333,13237654151786025),(2336,32401315944),(2337,42810433),(2338,27670125129),(2340,17557083487415),(2341,12955629014522413),(2344,3983266372935182),(2346,1197068967148828546660524),(2348,2328711316041044420762),(2349,2183723492344356377),(2352,19493323295),(2353,16315023723157),(2356,34426711233),(2357,26267918560815),(2358,16524537594557),(2361,4263986240721461),(2364,4476539337209903),(2369,25815756950),(2371,17350255041236),(2373,32930613892),(2375,27971640977),(2376,38080593),(2377,16310720350852),(2378,24202298039885),(2379,17349986081484),(2380,16315023723145),(2381,3982993913060911),(2383,8883330312673460),(2384,33887213236),(2385,21380013195),(2386,17349582638796),(2387,28507685469),(2388,8882986310277291),(2389,31856872068),(2390,8882986311865036),(2392,17349986081452),(2393,32528492181),(2395,31320001161),(2396,34019040941),(2400,7825802244218023),(2401,8954181034798260),(2402,17349582639820),(2403,2356363878522562372770),(2404,4566349675407170210),(2405,34558278296),(2406,17475991305313),(2408,59853461),(2409,20432601665),(2411,3843905729190507153),(2412,4330823221704991375),(2413,63034019),(2414,4349823607406954632),(2415,2217814681019461767318),(2421,4620673727434933407),(2423,13237654147853849),(2424,64309892),(2425,28642218677),(2426,15146920532133),(2429,17557339860655),(2430,16524545215688),(2432,17693180002493),(2433,64309897),(2434,2309561166894157870218),(2435,8248834508543653),(2439,12955628208951855),(2441,66968759),(2442,17557344321719),(2443,9059940174256830),(2444,8809172580248211),(2445,24607800977),(2446,12943465466500),(2447,31721347748),(2449,16513104921153),(2450,25854790904373),(2451,17626456741535),(2453,8883743293020852),(2455,34003049119),(2457,17418833472196),(2460,48053910),(2461,7473269960647245),(2462,1182753373286105917502602),(2463,34020351661),(2465,16309646347919),(2466,41759374),(2467,16593123117201),(2469,13237930103434805),(2470,32400286344),(2471,4476744296085584),(2472,16317309628629),(2473,2292092597885243945),(2474,26267917540414),(2476,1007656318752479142023302),(2477,2328621563734192657032),(2478,4602273061310914210),(2479,8918855859934362),(2480,16589218718319),(2481,7826077127370411),(2483,34426165933),(2484,4331669437108559565),(2485,34288004767),(2486,7259959083733125),(2487,8354667478227141),(2488,8878850631330320),(2489,14038132087309),(2490,17693851638444),(2491,16313948932745),(2492,25817066121),(2494,1967268544432590345),(2495,16797136160921),(2496,9024610562562213),(2499,16593392080073),(2500,13081173905055),(2501,9024748270476455),(2502,50412608),(2505,10915890115400217),(2506,54353567),(2507,45956761),(2509,16796192172697),(2512,17281662946454),(2515,9024618093459611),(2517,12047289496209),(2521,8986473002528409),(2522,16317441463973),(2523,29495847596109),(2526,32409246288),(2527,8706509853766289),(2528,41759247),(2532,67239583),(2533,17557339856543),(2535,13449173369913903),(2538,28642194053),(2540,24200643124),(2543,8985233223136408),(2547,14321487273631),(2554,10878111246901),(2555,12048903512712),(2558,8458428907314712),(2559,16513096784408),(2560,20080191621641),(2564,2310066204542032763051),(2565,17549014684826),(2566,34421704781),(2569,55617600),(2572,16246438725771),(2573,21231849489),(2574,50352159),(2576,13769846890633),(2579,32273452197),(2581,24204364425),(2582,12389946041481),(2583,17418832677012),(2585,24205521631312),(2588,17411307295898),(2592,15965234418188),(2593,4186954599251911301),(2598,4566138362879104650),(2606,17616119818773),(2607,5588725321123257881),(2611,25817071256),(2616,17623354217001),(2617,50425496),(2622,5075293753867280),(2623,14594331699776),(2624,50412640),(2626,7473132541086238),(2627,7261183392096783),(2630,63033929),(2631,32273435273),(2632,30644963373),(2634,1804116892665793037),(2635,3970570780428555919),(2636,25786593809),(2637,16042430671565),(2639,26883462793),(2640,17337741787713),(2642,17341781440551),(2643,30648912521),(2646,17482441617519),(2647,6132955483504174),(2651,8456773321129503),(2652,12399071323275861)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32294,get4 s32294 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32294 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3480360a08326067941606c941a77d93b23658fe6508863e0089c467588e764fc89e6313968a502967e500402300d819e15c80220a081b2506832603489be5058d960ee90924268fde3fe8f9a779a27a2f08256500419f0a0803603485720c9802a066941650781b24fd941a1798bd6290819d0c9c03650442573989405034c00e14b83263a988ee15c83ba03489d21949222303a93634640d30348036507852e2f0803650689b215c80d235f88ee0c98ad63a9828200a81b24fc93f677d86521b9a16a4ec86aa1479a120959e1d0c9c6f200d802a06683262f0942215c941a2d490750c9c73e15c83251cfc00e14b8a529ea89d224388ee034802a066a69a07680da15c856e0a6906a7689baa961a65681f9cc24eaa46682180fa8e9869e17446f30348036507452f03480360a0857200a819a507941250181b24fd941a2908be2179819f26fa43d00dc52e17f86f200d852e0a289a615c802a958a24e1a9819a84f9a422ea8c362c188721a785a27d6856e067833e69c873e6a246f300389a615c802a00da13e15b852e0a2869e1a988560ee819a37d8e923a38b9e3e28b069df88620cf86f26a049a714b86a600a819a7fc803615c856e14b802a0a286a6215962aa15835e2a2978662f9aaa0e89b85218d6326e148570ee9dce2e180f2398964e3c78be914bc03600a852e2e180f2215918e73d485700a857214b9dce215452f14b856e15c803600a88623d6a29ea15835a84f835e6f3a0560068a9219284b207486aa790a312714a0723ab486314b803600a819a68888626259caa074486303c86f358d957a2d8951514bc57200a819a035a15d12bdb7a6c9840264f419f018802a06694a652b8bd6218403715b8572003802a06683ba77d84ae067865282e8ea69349c5632086aa14786f200d800e77d819e82e8ea61949c56320802a1aa851e0ee92229c584ae14b81991bcc0e69b6452f6258af25ad40370369cc2a058d9e00da34e5d396b5147c35a6009629067c4ae00a819a067a15e067802a06684ae1a99a41067c4ae77d828200a819a7cd835a035a13e146835e773851658aa85600480160068a8a2a4869e1a9978689b84b2a20819e91a842e1478b6e6b99ade6b1806666e451f1479b5112bddf6034802a14b84ae7cd9bce7738f5a8a7a856192a0ba40ea69a70b8bc21bc851e2b446f32f0802a0668b7a1bc85e667046f32f089a655c44af003852e0ee80d200a819a2b086aa3a9a3a64e6a2d60a682a203680e63409cc2076811603e9d7a1bc891a05b84ae8938bf27719f327688bc23188b7a52b451f14794b12decd5235595852b0c6a22afc02a6bb81991cfcbc2572873e5dd8c6218f94d514bc59616883ba14b83ce1bc86a600a81e20749caa1198abe84f8e6d2afc02a0668d0a7739ff11bcc00e0a69d8914bc02a3b3802a1a99eee6f385a203486f275e801604581da07488e223b8cfe0a682a25b5a08e8e4894e2f08a5e14b8f9d1bcc02a6f386f12aece3e3ae4ab310a88552a9c5e617694f92a6c00e264898a0289cc258780451f0c7c25c09716223972d2a5e2e23df4a870c493150ecc11273f83b127dd65e87592d1276e83a4ec496b3b09c55156c0621564927560956a4f78272a5b48632f0806252994ae5288a4a21881a25a99df6643486301885d6528925e52c8272385948a41c973275c886280b9f4614749136049f225f048630189459210ca323d58a7632947ef65f996a24899011cfc0622f08c6252b42d787f97ba0b59c391cae1d21639f690a2c02a018872a3d6a8561a9828a1a9802a1ca80623d687ee1cf9f36936819a334a85e25389d24e446632109ae6198892266e48430fca1311fbc72a00a85190a2d9da0a298bd1cfe4da1a99b911cae4da1c3c02a06686a67fc46f37fc81990ffc3fe6e384ca6c246bb65284ca64a46b700a9a4206646b31ad86b21ae888622697591aed3061add2f21ad889622792e91add2f24b988c65d446b35d9920622c9755198e46a64846136739b064109b5917ac06e7b9452b30681990eec3260ee91050fbca4226f8e110eec3ee43c913e0cc8336457852a0ee916914ac5de290a48675490fa7568d4645443ef0fb831244f43ef14a83ee44f83320cd90c645490d20c590a241591265c1916a36482b69cb9e76a1c90ea18685d674f43ef43c913e0fb85ea17783320cd914a43a8306434a3ca45a997675490f917ad13e2e083069cb90d10fbc3ee457452b0c1913d0fbe4860fb83320cd914a45a82b637aa87217485d619b867643e997643a43ef0cc83360eee3ca921436f68492410cbc3320ca87ee85781990c9c3261a9832617f90f200a819a2af83320ca832e2a683360db83ba6b399520fb852a1328d7a6a943ef0cc832a0cb83366b3995214a9a150eec69e0c9436f0db91da2af8a9a35e91d63519b9d0dbc27244f432778d802a06683320ca86a2770430f5898199091cd9a17a41e72a2a25904fc3124c840fb003833283440431ca816291840330c993bd) (ReplayFast.packedGroup 6 0x2fca4aa8f58a6e0f38376308918d115c5fe0b486461aa82d215b85fe0d8802a0668eaa68882d275487890b4c02a066839a0fd83625f685fe857a2d68e889ca38ea3d6388864a68c8eaa1159a223f9832e0b4802277d89262d782cd0b4c64a17f802a160878a0ada2020b5a1fe85c9c3a26384a2048845a8c4899a2d282d1115c02a066836217fa15e8b585022cc84560e2450300a819a0e683f60d897da17fa2d68578baa0cba3a22728eaa38b8e3a388982a82a90b273d8b862fc89428f59a4629b83ce192848a2f083760578ac23d1850268d892295999990ddcbc200a819a0e683f617f83623f9a3a20dd988e06f98324a243775f687820dd9a3601b8922666439b17f9b3617f802a066836230e8c4668b98068b5a15e8e88eaa38ea3d6192839a688930a0e79a969a1a20687f878b8b18b5e662439b17f836200a819a8b58e2e3aa9a2e8ca8b8642c9cf66a59d9a0e68bc2628878a8bc98e2670a5667c54c470d885fe68b802a0668c3a0cf856615b9d5273a4c3b0d885fe00a819a601a15e8b5a3a230e9b3638ea3d67d1872130ec5fe30e8eaa6cd4c3b00a819a17f83626bb8dea17f941630ea2021c84c3b00a819a17f8362857a2d6601a3a238e925204a8dea16d8a32504940623187f66c849cb00a819a17f83626bb483b62083ea62746132f0846b11a99c1140cdea00aa67a86542978558296670436300a9ca60d8446b832840284c436320e846a00a85fe8c8900a3808dea14085721399e428809dba39787223aa8b0a8b3998a8b182f20d887ca2b98b5e2e18611140c46a14085fe00a835e0d69e6a2a4801a12ca19520ec46a17f802a37a85be17284e679a46131849b8111ac02a17f86a29c095ce14384e6005846a39442970a5a13111ac02a1929d7a11a47234a380228cc471737a8dad140c02a140856684f450300a9ca617f9ef61958566140856e73a45030ca85fe00a819a12da70284f9dce0d7835a3d6a29e3aa8a8a2a4801a1408bc21c584b237a827220e956e54a8d52504956a2f691c91c5c02a12d835a005835e2a3a29e84f85fe1ce99ae7909c51002cc4600246bb00a819a7d1a2d60ffdbce035424f0ff86b906ccbb60a1411b067820604681b255c8dd2008933e4f689ca504824e532863e7ee9f3e1c58d3a2f08b66766950d093c566093411b09380227d18566046400f00387211cbc00e1cb44e300384e120ec00e20e4177003817505cc00e05c421b0038219308c00e3564c1b0039ba52f8c00e4124bdf0039bf52f4c00e83a4bcb0039a652e0c00e32e4b6f003a6b12d5c00e7e84b53003a5d51bbc00e1bb4ad700397252b4c00e8cd4ac7003a2992b0c00e36d4a6b003a58d05ec00e05e4a0f0039221277c00e32449b7003a5ad269c00e739490b003a2b5218c00e7eb48570039ef120ac00e81142af00382ad1dac00e7e3473f0039b451c4c00e28346f3003a44d1b9c00e71246430039729187c00e7c945fb003a59117bc00e41645c30039fe514cc00e730452f0039f19147c00e323422300382210e5c00e3e243270039c750b4c00e30842870038ac5011c00e011424f09381b255c8526008933e528a38e17b93da18e9f4651d424f008933e52881b255c802a0668d4646785e653290527558e0e2d58bc655a88ee09393da6318655093cd46272a232312802a06685e646790527558e0e2f18b5655a88ee3438d1274e89de41390762f085ee1868d92008824e19094769079542785950e76687122dda59692c42070818022095c2721604207003827209589be06781b27d1864e3cf820653590fa51794c27c68c5e7c0a231081c00e095806206781b219382727d1a71226f82d20819f8a4248fde8299f0278d9f19081c00e06781b2095802209c9f46193a7120b48a423cf8286364863a43a946e4fc9dca7c6a0de1e9897e0818dca2f042d3520a94a4dc42877d1802209c89be4c9934a4c7a4d64248fde193800e00890c67c69f027c34257008819e06c825609c93264d2931278890923f7828634e8d422f09d9a4cba0424c5428700882724c9931278890923f78d9226f8dbd095c19e095802273a819e0a18a4200881b2364802a06682fa0b4906e2f5968a3d793ca9798bc10b4c19e06c82860be82d20088cbe0818bc28cc96468e7a41e4f483263f79c3681085f90c9ca423fca2ee97993c90b4c2724f042870089ea9095c1b2008802a06681427aa41b35639576008934e0be81b24fa864e003827285f916a2909f1a3cf94227c09552845a0de2229582709951d06cc00e09c8a4226f83ba4fa94da52ca69619390ae4189f1a5548ffa75a419f54e953654a81b206782fa54b93ce0818bc200382724e194be51a96465014207350890a29089ca00a819a06882d2187876a84a8fda14c8876081828629a83963d7882a2f785c106cc0224cc419f008933254e95362728d92374952a50189b60be8a422d794be4f3a0de1c5863a7d190ae51b40d356f94d100dd51255a957a560954628ea17e7f44023)) (q (ReplayFast.packedGroup 6 0x42950bf21d88c622592ce07580f2607488f57995e222595e91a0c02a3288c8601883ba2d487c227784761a08876122888e42f90aa22790a607590c303c857542fc87623188964a681d603c83124d6488f21d956a582889a0c492a28eb93411f0c7c2122888e55a95f62229609223d0be42a888e57c50bf22e889657b50b721d898e07686b142ccc26308a6b621e50ab581848a5c550a74a7848a4b4414b1228149427d57a199850110cc4329be4ae32b8956940bc552120465b0878045122c3068dea4c255b437f1208592122420701883ba103837e242403301894a242c8062175803242982b642a90b600a864e77d82e652b9f3a04e816a290949a081865a47c94a63128bd6225902d081c03242990b60189df67ce82b619382e6059945a05a949a754948a42c90aa52c9f7e08194a900cc0620b08032018909e64350bb23aa93d42dd0b2018948d42cd0b201894a942cd0b201890b652c8d92175831649790ba529a4f27d1945942ed0b20c480624c8825e0c5925e42d94b236485d6415949a70ea72e1869d3e51650b742c806242b50b30c190a542bc67e79d813d42ac06217f948d429c0624ef509f0089ce9069d9860699939334ccd22c850876cf9a9e10c9ad541fe5a20a94fc73f18e7d41ec62641e50072c29005412dda64cd4c6f0ad8676865427f372827e7d1904a0acccb200d97466e6427f7d18dca235816a1ec9c8287b827e75982b231b899a8c1504b4128dca0d88ead41ede5e532507741d9542223950d41dc8ba225950541bdae66e383f2652506b6b19b0a0fc9929419c662832505b1da82dd412cdca3af45c32a787b617042b30ac96f9372c8ee0768dca3078b0a23b90473da81e1372cdca30fa68d372c14e056832a3728082011894272850432c2a922307503b4929575404c3124cb4f9b29ea1ae31bc32a0118082204494314284e67da47a76559902133997d1c5d9da6c584ce6e7464b0be93cd115d3ce54a82fb0c194e1094c5d61768ecd00dc37600d9df61e940374d0956a00d82fa1c593dd00dc37655a8272533934209484562f0958245285fe55e906e192947a18e89424138fea90ba3c62d388768f390ae1939dca00d852e25f899aa21494309c94ce3668f4e75c85367ed848e373a201192d37e41b4457560837655a802a11594a619293de29e9df655e814255f864e0ad8dea17fa6be17289422ef464b0dd82c219244570dd84561e9c64a4f7445711587170dd956a77d958209c957a0ada3ce86287a650544570dd956a35b8a5677d934229e8062243802a1c5a03a3dc9f467f7437753c837649f956a45283064f784565568c1a99144570dd8c6e55a83064f7927e115914a0c493429cb8ffe51e821a00d4c6f31b9569115d56a0c4934255a83064f79d520dd956a0c193de55e94a6560927e45294ce9cb947a11590923f78f9a30695590f6c3da72943ff0f683fd402c3da6a350070f69cc5347c3da34740d70f680d52d0c3da2d04aab0f6a5e9066caaa0664fe38858199003c00e066472f1cb81993f3e0be06644e313881993e7e20e0664b9b2e681993e2d35e066402b00a81993e1c3da4eb4f7f0f69f313dee63e0664ef30f68ef13dcc3da8f54f6b0f6a3952eec3da2ee4f670f699c53d6c3da3d64f3f0f6a14d3c7c3da6094f170f697411efc7be0664f0399f81993bedeb60664ad32b48199203c80e0664ac72b181993bbc3da75e4edb0f6a60d3b3e1b20664ecb0f6a8550d3c34e0664e930f6a89910dc3da10d4e7f0f6a81139ec3da7214e6f0f69d95393c3da7e94e2b0f6a6e9385c3da72a4e1395c8199383c3da8c8490b2428199145c3da1454e0b0f69dcd37cc3da9a14dcb6678199146c3da1464dc30f6a70136fc3da3be4db70f6973936bc3da7454d9f0f69f3535de03e0664d5b9b3819934fe65e0664cd70f6a165334c3da9934bbf0f68bbd333e1f60664cc70f6a00132ec3da92a42ab0aa819932bc3da9494c930f6a16d17ec5fa0664c8f0f6a39931ac3da8c44c4f0f6a13d311c3da8544c43858819930fc3da4024c3b0f69c79301cc060664c03300819930dc3da70c441310481990dac3da0da460b1828199103c40e066440b1028199101c40606643cb0f281990d7c3da0d7435b0f683592fecbfa0664c1f307819930bc3da30f4c2b0f68c410f5c3da0f5442b10a8199107c41e0664c2730a8199308cc260664c1330481990d4c352066441710581992b0c3da30d46170f686150f0c3c206643c70f18199272d102066498f30b8199192d98a0088649250e18a8f34927189a1cd192d01249f464700a819a2538611140c50253c9df64f7450314095823c893dd140ce668d04457366a79e3ff95450e6e54601143770c595690b4c02a06685fe0d89aee0dd82d200a819a0e683f60d897da17fa15e8b5a3a238ea3d61c89f4646e43770b49df61c842d30d8802a066839a0fd85fe8b5845682a9a460b4a15e2ea8af20cb89a619197da8e88dea2728eaa38b8e3a60aa32a2e19cf6) (ReplayFast.packedGroup 6 0x38643b32ae9b7507dc00200a8c1e98081f5081c80671041f70008c062638c1e104802a08188061fd83b20ed81f62a8891634c859a21041f700082062018802018898e00a84121038c1e0ec83b61fd83ba2b4858e2cf8c9e11e81f613f854a91044ff018872a12c41f701884fe12c857e166859e07d86ae15044ff018854a13f858a150c2a607384d113fc0620ee84820a889d6021890247a8725120c06216243b7201880201880320ed83010ecc0020818806200898e104803200a83b20c080620edcd7e25189d216243b3103806200a82ab0de8579081c002309898e0828412018803269e9a0213784c67049c966ec4003000820633a8ce60829b75081c2aa10382062a8837a1638ef90dec546150847d081c2aa000806200a858e08185790dbe8ba67642ab000837a0aa8d0233f842e0db437b00082aa33a84fe103806200a84d2073857a40b84850dbc40e1049b86693994e6ba98be0eca8010aac36e00a84fe0aa84fe00a973d0dbc20a104803268e9b0213199c90aac29a44b4003000860a1a084fe082841200c806200aa53e0aa912e0a6973d000c002182a589016c632134404f00a912d000c36e1038002120848600a855219a400318286821048032018802a0008ec294f8301000c4fe00a912e21a836e18284fe104802a00084d200c829a0a4a52e01883ba054815e2db9f7a931a77e8248aba6a2814a5834003182829a0a4802a21aa54a13f841201380020de8152134404f013805a620437b01883ba00c989613497860de8b6e35f8ec2052960e6e740030a6802a0a0873613f842e1038b522089c2a0c68aca2a08ada2baa83621b83b63ce8ee200098da8d198e521bdaf28d19af5208c02a13f8b52182836e0a087361a0842e1038f123c688223b9886e30c8b8e0ed989ea0d800121bc9d60a0873600c8b062c0a01e068a77e000a0922ae98c213298f10dbc60a952868200a8b9e8bfa55a2c1836e826847621a88524b881ce329a1fa19a856336a85610dbc02a0db866b01885790dbc60a8bf8b022e7a54a1a084fe103841200c802a19a847a0de886e2ae8ca60c084d207488de65843030db830121bc55e386430369883026f0486b96c89051e3d9b207398951a0c60a952859e16384fe103802a192854611e847e2e79e4a329816e134464b01885cf00a8579156e72e141df462a542ab0aa9a7669584ce66942ab0aa9bae13199fd13fdf42059802a9cb8a950c0c4de67b42ab13284de678420b13f820a54a8506082830212282aa156887600a8c1e55a88c222785ce2778a6e57c45cf4429541141c20a0aa9279082c3020c584fe0aa926e08282aa58582aa307927d082c55a21d820a061886a173886d082c4fe0c0848a0aa855a1418ca229b820a4a5450713f830212282aa30783164a544ff0c0848a0aa855a21d84fe14188b21929c5a493464b141887e22c82aa49c45070aa927a13f830212288b6221956a5509db64f644ff0aa837613f88aa54344ff0aa927a0ddc8b222892690c0c2aa00a83020dd878e22c84fd0ddc30200a855a0aa94ee00a837622c887e4b39db6134430300a855a0aa8376307970e4b28506226970a76d83025774377192837627d464b19292d222d9569192c8b222b92d50ddc3761928a6e85e9711192cae25c692d50ddd56a5c38a6e2b842ab00a82aa53b848a0aa855a1039cee4f642ab156802a1a0864a0aa8375192c40e156802a73b8876192887e9478883539848a4f4464b307802a192437f0e5a0910ddc37619e89690aac02a1568876018837e46590760aa816641d88765d281e10aac02a07582aa430437f1a08cbe1568876220a54a05b81d60df82aa2f94683156887601883ba2638e3e2b1888e22b88ba220816e71f9501156cb3a293855a322868221d803623188ba947802a49a8e723aed24e122926539cd13649b4ca332888c622f95f5328d29222e92a12ceca4e00a855a21d952a53b87b2122a7ce4f64a4f1568c8a21d8a4e55a88b69479279293c55a322868222b8035156c68215687c22238c4a2f185d600a8b3a54a957653b95725508a4e374848a22190724f6927a75c816641e8e712cec02a2ce887e538803254d953a0fb95312ced52222c8b3a12292727d193d12cec02a539488f14a80351f0c7c2220c8ae22595211f0d52a2209541156c682307803600a887615684760768676223455b1a08b9e307842e103a3261f090762e78c1e329802a2238ae22638c1e3ae8032018a07e7668b3a1569b9d2cec8c622592b64be83ee4c0488f2b8848a27788c622592991f0cc1e10386822e7a3263298b3a2c9802a21d806205987c222389d62e8c02a162488f018888e1e84683321887a1a04b5356a848a5964ae32b8971622792d12b8c8c622592cd277d0aa22790a521ec02a98046833218ca22e78876018802a1a08c2642c887a1ac888f03c85891a0cc863288b9e01883ba00a83962d489de11d90b62e887c21a0888e42f956a0c08ae25a492d542fc87642f90aa22781da))) (q (q (ReplayFast.packedGroup 6 0x453b36b800113fe15e10544ab0cd8d2a0a1446f0458bb9104c02215e440f5d18035007c01e1bb43fb549953e542a676812439f37888550e4ca060e44387a4394610e0cc3e41088150d1d8d263c8e0663b431b02480f900fc03e7e2425b096a95e521425b18a862e4fa41b749a92524a0928a4a189c62d99d7d069c1a662b81b6622420b0829b69069c1a611b420b0fe9a3906cc98e20540e75de977e28c40b3046a2c501acb2606c400b31a81d9000c0e6018802a000800a79d8575002dd52000c00201a852a01883ba2fe8c12039831a02c800a32f841200c825a0d1848a4ee93e64f693ea18b83ee0829b410d1c062000802a01a852a0ee8bfa30480e60c68a663ad9b510c6c39698b8a0d082d93268c8b1e6a641031cd810102cc06a00a800a01883ba02c890a01884aa15e40e7163800902cc00a00a841201a852a33e8aa2304806235e8b3233f858a02c829a8c283b62fa928d02cc34600c409b0e5a3b9002c64a002806a14a841200a84fe693400b002831a039806a14a8002104803200a809a0a4829e02c83868d6838e15785522d1a7429248eb608240b3039809a0a782920c6806a01883ba02c864a15783829d08d36242409b039802a78e400b0c6809a2b6840e00c853a0e784ca6b9994a6e5800a6a9439f2b69a926c3992a6b1800b0e7800a3c4a31514ec31a01a841200c8ce608244ff339837b9898eb50c6c31a00a80620de85790c6c06201a80e6232809a2d38002103841200a853a14a802a1509d063cb8a122858552174409b0c684fe026803216684ca6e0459b0c684fe6c1409b0c684fe02680e5150c93235f409b01a852a0008062026a07e0e3409b02680a601a8c1e71c8bc6920806a30781d61e69b6664f9b5a70298b113fc06a01883ba2cc890a2458cfa0398002104803200a84fe1509d060a79e3913fc02a01a852a2cc8cfe0398c1e00080620ee9c7235fa362162a33a0e3893a7359f5600986f10c6c4fe0c6806a33e80e6104802a018a6f22fa431b01a8cfa33880e6307840e10480326ba9aaa6e6820a0029c723c4831a6d844ff13f80e601a8c1e10380326c1993e6b684ca6e09c726d68aee1f4a92a104802a14ed8960a69e3913fc4fe01a8cfe33e9b7513fc06a2f1a4826d944a7549927622c88865d843b37df94e5039c0e600a83030189e85039c302232806a14a8412018802a039a07e8938d7e0ec8d2244b89d213488e28219ead06dc1ae62041a706d81a511bd8f666140e700a912e0c088ca01a806200a864a47a80e613443b300c8a763ad97d5039c266307852a0ee81e20769eee03680e620aa07e8938d7e1cc8d2227499ea27e89a10c0c06a304852a10480620ee802a0c08a6a98985790c0c0323ad830107dc6c607d99be13299d507dc4c66c4406b0ec806a07d840e104803200aa3ca2ae836d0ecc02a980806a07d841200c83b20d143b7018858e8749d5212c43b37d7859a16382e101ac02a44b887a00a806a13480f2134814a2e18b8a6e1425b151853901ac25a01a434769391b6676406b07d82a627589d221e803200a84d2078814a01a93da4f393ca4f5a4e64f8425b018802a2628992099825a0d1859a12c860a167846e94b434721e81f6104803200a84fe0c041f707d834600aa8e50d1c1f600a83460dedd52276434700a81f6980829e0a6800210480622fa854615483461348a7a87c9f590d1c41200aa60200c81e20ed820907dc02a98083b20a7829a0a4800210384122f1802a07d8e4a23284fa0de813a1818a7a8f283462fa803617593f212993fa50894122909731181c3b20a681f600a84ff13481e20edce4a018806a94f437b0749f8213441f70ec829a000841200a860a07d837a163859a16786069599e767faa52e3b183b611bc2065cf43b700d8a725d198750dec4120aa4347029a22907dc03201881f661142ab00c820b6939b9e1329b1507dd7ea132987907ac8a65c0406b200898e1f2840e104802a01a81ea693994e6ba9b622eb831907ac06235f8032162857a6939b9e13784ca6769b160a6834501ad83a243802a20188020008412018806a16289d22519d060a68be901ac91e20087ca1049a4e01a9b61000c1f6000829a01b806200a823607aa505000c002082880607d80620ee802a0ed82920aa8f92087817a01642ab19281f60ed82920aa8002263840e01883ba0de8d7e757a0322b443b70188ba10aac06200a858a10482aa11b989607d82920a7802a0008c1e2638c26301820a0ed880201883ba15e86822b48ca62458da213f468300a8c9e565890298d857f8d9959913fca7274443b701883ba0ed446f07d829e08280023018c2630780620ee802a11b8b3e2b484fe98093a113fc91629c884e4bb85790ecc06200a857d0aac002307802a3098c0698083b2082840e01884fe0aa802a018858a0008c1e30981f60a4864a7578b7d150d84a5fb84ca61f44ff2c9a6d232943b301883ba1c4420b0008c06309898e307820a00a80620ee83b20edc396) (ReplayFast.packedGroup 6 0x4ad26604a94e10f4c3320f4837d1a6c97a26587967cb46930e58e8906dd28606d92890d2cd920d2414305092d9180c1424a945d7050928912cc1424aa44336869a7e0e898910cfdb1e6289b260149a9509cd79a60183f65f641b70c186922a5924e0cf8272498a2a24248fde189825e4288a423748e02399843249d822e27482a64a081b603b89be7c38ede8498d3a49b9d9e21f8a0a49c82de83d817510cd262189a8f90cfc56a09cc43204f414349e827217f802a00c9286050928109cd26649e82720c4924509cc33e49e8062175926617f9df609c928649392623749d624239d56595a6e24a0433f49e80320cf928610cc3ee4a0433f49e83064939d5249e8306493825e91080324988626366860a37a927a0c1924e0ad85d6399925a65d869a00d8f763e09d723fe8e769e78c4a49c9e5a49b8caa49a92520cf8372275825e0ad80620ee9e76574858e2f785167869a150c8cbb634240e700c8a222878a1a245891a260898626289fe25b97ae24180e65ec859616384b215197f65e984325e54127246890e18080620498082367824280a8a1a27f8002206877a262896e0a9860204980623678321180c602243891668946030498c3e049890e80a8a1e2728126243a02a28689fe3f381260208b1628386b50c8c90e180a029049c12614283211b2d79a60184026084323049850e0c8468333fa2cd0c8c1261cd982e5f098121b28f8e3c2a3b213997fd049c9de3b2832a2778072260896e95b879227d840604997f698185661a08002293803200a8916246898625b84d22b583b623f86de241872232f8321049ca22286891a03781ce0498045293c02a2a549f7277807295589de01c832a246873a27d80e20f1804527dc9de95b8a2200a898225b879201c898a44b82de073a409277c9de00a856691c8589277c96e2608e0a1e749075e497b613397a11c8d7ce61b84ce61046df61897ca133983d1a0c6821b78a1a27f8c4e20746831b786822398a1a27f881e0188b0a1c897f69da8baa72d8eda0d88c9a3af98351e3d7f61c8d79a0fa98051b7ca1a27f881e263802a1a088e61adcec260d460300a86011a0ca1a27f8811180ca222878a1a26289fe2a5912e23a9d460b7815a3e6456701e96bd0f8d7fa5f783e25e744d754a812a49e43bf0518cca6cb83f669141476c883f668e4107051810608ce2c600882cd041c14600a868230b86b63478baa30a8b0a27d8d022c08af21a98bf20ef8256193857247da1fe70e8eee7d1845a506897e266a6e6a20a012041414700a86b62ea868230a8b0a27d8b021a98bf20518bc22978d42277864e79d82b60b982d60598601051c9f61a8802a1a086b63478baa30a8b0a2c189f62c086a62fc83be09585660cc814621e8232223414700a868230b86b63478baa30a8b0a2c189f63a98d022c08af21a98bf268883be095a7363df83320bc872205181e20768b660248be6045871205b878e08886de8a5950d0efc4b613585ba16a83be27e802224144d729384d61329af9293da2a1309a2d27dc6b627d859216880622939e76299c6561604a4f1ad89f61a0802a00c8baa30a8b022c28a4e11287220b3833e3519a89293c0322c0802210ea7ea6e749f71ad8baa00a868230a8b0a6bb49df112802210e46831ad86820a289de27d802a1ad8baa1a099a22bca2ce324828a3f98e226888a4a19383bd292c78a008884d27dc02a1ad8baa1a099a22bca2ce0a289f638e8e22688802a5b682d215c878a29291ba7d1864e0b54a4b2ea990a5e6992e39fa2ba3859f4127dc6b61a0828a277e2ce2af46831ad8baa1a085fe0058c0a2838eaa2af46b727786b627d43770dd950222f926d277c6b627784fd179c02a15c9df617949df00a8d1e1ad8b0a2838a4a277850e35e4a4b00a84e631349df0e489dd283e92200a46b700a806231386a61ad49fb891a2c6351957127dc36213f49df13f802a899808201e82962f0496b19485bd24cc4ba73a490b14884ba095419f1a984fd02cc0b20bc4147008819e5d7814658049071128d460b348cb00880b11e2c78a8cc42d72ef91f630e82d521bc86e585889e550488f83c895121edc3a47d8769179d90e179844921bd61649e486b0d89cb5213c2ce4a38b5e00d48432c2807aa48482b2ef85ad1efcb6662c46e30d6835e00686e1095c7be6418255208ceee005a2851f4db362ca994d1efc72a09581a277d9f391ccccfe2ac472b04f948d095c13e523925e008825652847130458eed0e7ce560e78e5104fe7b2528813e0ad9d52522872a52c862636687129d58ffe9a2945a526813a317a79e4258f4211493f51cad0ae528410f26a8a3a8f1a5363fb8b4e3f0810d1c9d02a40f8fb63fea1da2789de11c4d25e0c594a11bcc6d2766962e7a08d5e1ed8285170ca8e170413706881351bbc25a29946c777d8c191a0ce9200a462b98e84fd181ca4a3d7459f3d98029007ca92007459b36d800101ac33201a45772fe87bd010c0da010455f5ad841d154ce4e)) (q (ReplayFast.packedGroup 6 0x10c1ea07b804202284d1010c1ea122804207b8eb637d8a763b093da099837a36aa5f698a902231d93ba22084d207d981682181de19c99de11c859642141f721f888a11596920fc41ef010825e77c8eb507ac1ea3c8a71907aceb6010c042182414b05284d1039c9c226f9345032c8ae07a408b00c848a0a793c1010c0ca0228e3e3908e3601081ee286890e01897da367881e1598eca0398912363981107bc1f60108e363908e2638f86a609383a2022841207b851644b829a074835a9fba31e20641f738d8e2638f86a602283a210481ee165803207d83a21a9912e38f824e0188d9e3b28e4238d8e261a9808a0e8841207ba85e09083e64f685a20748f4a815813a31a8b4205ba07259d88824faa68e3c980350f9c24e1a98149090d3d612294e907bc0620f9912e3678f1e07b90660ce41ef018807a07ba63209044130228e3e38d859216383e614584310e8c24e02286a638f8e263908e3601883ba29e82b67d19d5228c881a0f98412163867e09f843201e8c360e8876a1f1816a1a3443300c906e41a84ce14444130189d5279d85810fcd3ca12294dd0d6d896276433b4f5848aa09431f02393c9093c08a1a9824e0188e3638f86a60228f5a0c7833a093c24e0f9433b0188d9ea17824e36783f2198927606f8eca627431f00c847e65298fe16384ce64a424f164847d032c33a02280ca16583e5032ce3e38d824e00c408b38f8e3600c808a032859609340cb0d68e3e157408b0d68e3e15786a60d68e3e0109a7e64497e25f98e263908e3600c85962068592104842e11f81a27d1912e0a0829a624a7ee686843202280ca0c7447f1349e762a54413104847e6ef84c6683447f13784ca67944136a199aa1339a590e8c49a3c7a28d0d6c0623678e3e3908e360108032145835e2aa8a920d69c166fe9a0613389226eda8260ed848a4f5435b39080622aa86a638f8e3610486e2754854615280623b2835a1458d9e44b91e6134814a15f847e15083a29a3a90a637447f66d9ac26ae989a1d28922542441338f8e3600c851612a430327386f21b48b7282d429f14984b6104429316693fd08ac22a19640430a48cfa01042931a9a602010c04215886dd010c6a6010829211f8ebd0a4c0421a984d20a48d06010861615880323c885d607d829a78042931ca80431a9806216284821a9866a0c08ebe8d58ec218c82920a7806237d83ba2d38b7e7278b8615e8b3284b864209ea432246876e010860118cc0621a983023af8df63b0866a18584820ee8b4e2528b7e2e1857a2cb9eea19086329d98a1a42786d61809c9e81a43031a9830244b85621858d068c281f600c476f05293c519ac6161a9848201883ba2ab9dae3ad8e2634d89a619a461715886a64068e361858ec23ad800233b8dee164841d17ae6ba0f4418306093d9010ddda1c688de0ee85ea08d8042011472b1a98a95180c48a4f693ba22093de94d93d5032c0ca3ca45631a98062162857a099860233b837a1588609180cb86049a35678f45d30178ade1f68bed158c06238244831748afa2a48a8e01883ba00c8b4e1a98602120856233b86e60de872a4ff94f653794ee3ee8d5271a888a538a0e6539472b0998032122872a99290524188fc23fe876e99c93d91dbc032354848a2478a3a3f6876e8bb9d524f2476f1229d52a42a0e6220472b12295bd158cb4e1a9860217484822be8af62a48ebe2e1909e1b5848a56f8b4e1b5848a099803299290523f0872a4f686860ed8e6a158472b275803224b82021db89125cd46d700c80624ff94f653b89b21b5a64a28e82024188ffa29888c69179265120c6a612046031a9806218085891b7c59615746031a985d22be8af618c8cee0de8e429bf860118ccebe3b0827a180e826122a0b1174c0621a98579166d4b60dc9461154c0620d645432e285420239579150cb8a02395162d8941914ecaa61ca451374299b912cc0322de8bc112adb8e67484ce6c2447f13482b63c880629ef446732d8035014c0526aa43e311884663a5428b3598d5e0848285087d56e050c3164a040af3e58a7d016c05a1828c4638d8e4a7fc860902ac1d206a81421228601016c05a78e851201680aa00a851a35f8bd21a9a5427fc853a1f280b20ad8a6502ac512950855202a86de00a40ab78e805b1448d7e24ea07e747a54215083ba0a68292087822a05e80aa154805a0a28022a0c9ce25ab40ab1448d7e08aa5e202a86160008f7902ac51235f821e02a8af635e882e08aa5e20ee890e81f854200a86a61a7856e86183e20f3804660e976d02ac51235f822a9cb829a0ee8632134851235f822a0ee829a18c8292243a07e150802a1a9869e2f4851a15ba5860f883ce011983a26880ae02a989606a84b10f8c3e215780ae11f85120ee8b026038d2631f8c7212a853a33a859a1a785d22828a2a0ae9cce204481b16485961688fc51c8cece26398cd109c32a0cc84251c3e60a28c420b0829b21051c14664e41b70c581b51b7c51a1c346b70848d81) (ReplayFast.packedGroup 6 0x7b41330088eb1044c0021ce40b30c18312140934102bc0026ca40ab0009009029c56a04f40871c481d9017c002051404f0088ec1010c0022ac40333d19e61000c002754804e1924003013860a013802a5b9803202193c6a40800201780424f983ee4fa9d2e4f08d9694895a1021c04e00a8149018e02632a405b1da9f81013c05a01380420188c4e690400300080620218c4e0164087029802a02140a701780420b581be62f408701085d69e48eb9017c0aa017804200c8062029800201ca94e981a5567288a9265f87a616282a202b83b6253808602c40af01780aa01099020188002728996a981997e24880321e9858e02982a27d6894e0904003013804200040a7013804201880a502ac04e01080620a6858a029c02a3b29a41000da42000405f017804e0298003000841d029c05e0138042690405f01c855200080426e480aa044806272880729458552000804200c8b966e7a81a6d8805e17480a604c40ab01380426ba40a73ba8d5602b405b01380426e48b1a653404f016860a018805a00a804e029a8cd013c0a6016804d029c062016802a0aa8d7e0f184060ee80420c89d2e0cd822a754829a27680aa0298be90cdc322754805a00a859216583220f08406010803267e9d2e1bb4323018805a17340b301896b212295c9016c2aa0168db60c8405b018805a17f8d7e12c80426e7405b010983a0c88106294890e0cd869e16987ca1688baa0108f4639f85fe016a6fe764897a25f8e8e0b880b10cdc5960c8806231380420db80310c8c2aa14680427fc42f3141912d0aac2aa10180623d68596010871600c42d7010994d0b4d4e253d875ea0942ab16580420aa42cf09289250aedb224899b2d093c97a81b423f0c8873908ecb0207dcbaa2b041ef3a78e5105cc7b604b4087282a74d008c08601080221a88ab200a8f6a2c48eca30f8e0e13981727908951021c0420088ab202186a2010802200a8c3e0f68e0e2238171021c6a2021802200a804230f83da3838172191895225e89d20bc81d231a82f200a83da0d89e4213983fe07ba0928b182f200a89fa10e9be204641731848029025c402620408701080221ce406f1539b21008c02a01081722f0802213f8b0a9688c3e0f68295008c1720088086041802a010859e01b8e3a3a88eaa3888e2e0d882728e98a3290582ba0bc82ce292823a6888ae62e1406f0418086010859e05c86a2008802a0e88eee790809601b886a30f8d02204409704187ca021802a0108e2a2c083d294380b2349a20101bc02a041817200886a20e88eee2f080860108bf207d852201b843a350a2c501bc02a04180221a883a23bb8baa010832e0259f467d091ba01b807e37c835a62541f708f84ba0b39f467ce417305c8106294802200a804207d8baa09382d22b08e6e9a89a2225f9dca1e242d300a8042093808607d8baa05c80223888e2e32ea2021e28b86688424f041808601081f61678172243802200a824e72da4160bc429f6b583ea64e41f701084fe00881f60d8804204187ca021896a02c41f701080860b4417300880420cb81061f280863a98eaa34081720b480b105cc10629487ca16788121ba80b2025c64e21e4023010832e021810600a802215c829e2438a523cf89d29a8a7aa13fa3a616781723aa8cfa07da07671b8a32880853217980964c2928d07dc1060a78a52021804215c802a3cf84fe167817234088122749da277d81f505cc29e2748106294a6a2010857200a8f3e13f8baa8e9a7aa24380220cb82d62b08a2e0478ea238b8f722528cba05c822a098a5be2139a210a7c5720a78e3a35f85720b9829e28283790a7c02a01085720b980860cd8a2e880829e18d8bf10cdc106021804215c82e613f859e00aa3a609c82d628c8eaa340a6560de42e731380290b5c042041808600a84fe09ca3a61678a3237d8e223ab42d319385bd0b3c52224c424f21a8b0a340904507dceaa3a987ca01088ca11282ce0bc81f624f822e2fc8d4609541f71f28eaa3a98bc21af804230fa2d62f188ca11282ce0bc8606470856e966a10d067c4f25bb408702184e600a8c4e021c0420218ab238b84ee894408707d81060218a52243824e00a80420b4819e0b585b61fea3a67ef42d716d8a52243895276481f213a8972a1682f216e820607842d30418a5200a84fe16d864e0b982e20b5873e25f86ea76440872f0824e07d81060cd802a01084fe2fc82728e98baa16d86a20e88eee16e8f4608183b221ea1727d186560b8858225f899a13a84a2021a84280487921b98ac28f382d221b99390ece2c63548d4273a843a13a82d284c43a304591f60bc81da42e81d10dec02a0108bf21a89f5a0a7435b8388e6d093c04213f85ba01081f6041824e00aa3a609c8bf23d1887277d829f2f0802215c82ce354990d093c5b606741f70108ab107bc0221ae9ce9010c6a6010400b0028d0d07ac07232b404307a804244b41eb0108062a3341df02294b651883b253f408b0c4903a4c793367df9325)))) (q (q (q (ReplayFast.packedGroup 6 0x53d8f224ca82b637da4325bf864e52d816a19aa4b6194454319f9e76150465300894e5150c542189c0224ca4543008a931147c51e0c74537008868e0a49afd147c022380a796380851e19f851a9e491f214b8cf6339865a078451f00881ee3b0a45205a9fed13fc5425a043ef75494b50c7c2b619f9f5a18d42c355b824b0c48f224d1401f008867e0ad8df669787b25a0898624689163a58176147885200740a7029926a194831654340a754580220c7865254380a6092951d029c652543831649a950e0c182c24f280a644486c69a28ffe542813a3c995050b0d01254340a7544950e0c1950e4f280a6092c3123c8932d029d50e029831649a40a7543951602983ee3ff9011029d50e54589be54183ee0b080a65478d9254684fe540895a94a94663faa63616f8f4e91094ba123824a189853513fcdea1658d3a13f9d5252e44ff364950e26f9f0e4139d72134a79e51943ef00886664f240a754393ca404950e3c884fe52e951e0fb80a513fc0223c8951e543911238086267cf81b6306950902dcfea1a7957a23c956e3f291520c483064d193e27ba9eda19780b6080821a552955e84aa52a28e8d3a318953224a95861af84fd1a7d56e454a27a54c83120c193464f88e62197a972557468f00889da506868e1aa94151a3c6a64268ffa42590364248fde50489be1a383124c5831649486a24fc869e50890da314a27a2ec9406500821a39893f678b940d1aac68e50686a64258f4250483124c58316494869e50886a24fc862e1aa940a317895a5018dca0b583ae9e0844d1aac68e504831649483124c590da21846a71a3869e5088d92504831649486a24fc862e719a79e39d94169b094091a8c02213489d91a7c68e5048a86504868e0c18f224ec468f00893fd0f7ccfa33f83dd19cc432104874612c44f31d284f119ac02251846630088ec20ec46231888411196c072010465700894f9194c022537414b0528439193c68a7ff8e99192c02237d8dea191ceb6090464300894e622794f10bcc0220bc43f30088dfd0f7c4ba0f787460fc46370088a9508fcbfa08f42af00884020ec8d060cd804223c8f3612c86360cb952a19095021d284128e083060ab93cd190c022538863701087ca1f5863288d83a1186c022538460f0c1956d14ec02214e457322b88ba540455b41da31a54444d30088559114c02216142cf3999d5253283624f6802253b9576189857218682ce36484d25508c5e9e7860e425933e3d0a68a04e845250444d3134905600d460f00894ee15c8d929e790923d4a7265044573008855a51d44d32d794110b3c02236494ee371904e3d39d7215c94ca189a02e9aa957213482ce35c44d300894ee3648dc64139d7215c94ca189a6aa3129f4618384d251d461b55b8d9244f895606289b2271933e555950e26d825e02d8e62197861a55a952a80195410b3c16616f867612382ce0ba457300894ee98d9e5e51d816a134e13a550436300886650d6db42629874a6ce423b0f682420b5804238b823908cc02213441bb0088d6e3b0856272d861d014db6262f80526e1411b00894f5041c02253c402b44b802300a80220468106187411b0d6865215c836206e87ca046823118cc7da10084b108cc232193835915cc02a00882410d6c0220d641bb00881ba09080290b9cc3e38383da11a41bb0b9802215c81ba0d643b70fa9ae10aec8fe0ed400300082b918ac0022da406f000806d187c0021f4423f000823d185c0021e346130009df9109c002109427300082710efc0020ef460b000870d181c0021c84603000980917fc00224245e700087310d1c0020d1439300083910e7c0020e745d70008cc5174c00279c42970008295173c00235a45cb000a111082c002082446b0008469171c00231045bf0008c6d16ec00233443ff00083fd169c00235d45a300089c9167c00233340d700080d50cbc0020cb419b0008199166c0023f8400f000800d165c00279944e300084e110ac00210a45930008b99163c0023e245830009b4d15fc002660456f0009805159c0027c545630008965108c00210845530008e79153c00218a454b000a09d151c00237044170008415150c002335453f0009c51149c00214f45230009d6d146c00278d4517000861d144c0024804507000a3a5140c00268844ff000a00913cc00265744eb0009859137c00261544cf0008e55132c00261444c7000995912ec0026f444b30009b1d12bc00261344ab0008e5d128c002396449b0009b2d122c0025e24483000978d11fc002172447300085c5112c0026c9443b0009a9510cc0026c8441f000992d104c00262844070009ac90fcc0026f643e70009bdd0f7c00263443b30009b350b9c00200a82e60ec409702598b50edc6b20e8433f00080ae2f6833d0ecc0221f443a36da80026c8840264e437b00086c90d6c0021aa433700084ad0c8c0020f742d700084fd0aaddee0a285790a8ca8a2a886b5090c0026bb41ef0008b21052c0028a99b25051c002) (ReplayFast.packedGroup 6 0x12c2060b5824e01295fa01280a60b282ed012c1d2081824e0aa88f20b58b0a23a83b210d8f161cd82ca068841201280d6101c0aa16140d70b5802a5e1856a03542cb09382060b582aa33f82ca1268a9ea1342cb0938cfe2e1424f07882a9081c2aa2ea844a093820616581d62c18df21c4815e66881f637a856e0b283020158d9d0b2c32e3d183020208531081c24e11282aa0cb83b2101880620088ea08e80a60b28b0a72d8e2212284823dc820616d85ea161448313a84ca1d28481122c48a12b874a13742cb0aa824e101844a19888060b244070aa824e0ec844a30ba2ce38e82cb0c7a7ee0c0424f11282aa09385ca23c840602982423cd82c9172c1d631a8d15093c44a0aa8d0216581d609e8df2093449b2bc8cfe23a99a1112c1d20aa81e21c48af231a83d233f85860ec412b0c581290aac4120aa813d101c80233f8d02101443b23980a5101c8e617280a50d7c62a12642ef10486aa11242ab06f841d093c1d60aa8b069b78ce62ea871230a816e37a8e2e38e81220938f360c0424f07582aa2ea832e09382ee0a18dfa34d835e16d850628c404b112843a101849a012841d072c50e072455320a85511b7c0422c082511b5cd0204c46cb25e899696e41d307481a9116e7ee11681ab06a813d1b1c39614446bb09783991add4764ee830619a46b32d980b51aac74a12c46a72d780b50f7c432112874212c42cb0f782c918accc211245971e6862a029452723c80a50e6dd660e6449702380b50ddc65222586450c7c2d614182723dc4253010a5520b542271c680a506dc27a307413f0c786a649e81b61a9927a0c1924e8b8831e1a9837604f822616180364a280b6364927a26f8dea754a72e498925a4ab99768358252426a76e49b437702d82260c786ba1a9927a00d928a26f83764988306493a72e496936e1a3437737a86a649e84961aa42271a980b61aca2e20c786a64a286b6496927a4289dee49d8a3a0c1924e16582b649c852609788327e0817608991e61a380a60dda6a51adc6a61ad92791aee2e21a946b70c184d249346b315e9d5208c45970c786a64a28d9249e89be37a895a9e7926e424a06216546ab0c1924d0c7c31e08c454321d88a6150452f007867e00d86aa44f852d1aac0361aa8036087852d1aac3123c890c614bdc2614b41070d880b500dc10655a86aa4f780363c8a6451aac30655a41af653a77a06b998d0aacd0e31a8111008c0220aa42d300882d10a4c0220a441df00881dd115c02211542fb00882f90f8c0220f8412b00881291a9c022499438700883851a8c0221bb469f008a1b9199c022a3f465f0088e95193c0228e0464b008a355023c0220234057008805515ec02215e464700894ed183c02252d458b0088589161c0223af436700893c509bdbea1d19bed006c022968801a0d984e609ba4661614303625868d09ec0220c0827a3058c3e191427b008830209e8a2e63180422398d9e2c580821bf901e3ad861d16ec2b600a45130088eb50c0cc3e010832e30f827a2c18bf60b58a2e2858a222828e7e321837d0bbc97673c427b30f827a141804209c8f4509ecc3e192424b24381263bf40b318680b2029421f0089105050c02253f411b03c80a5039c79a02940d30088ec2158861e72d824102dc0b6552811a55b83160c183124a093e23ff9345003c02209e82123af800d02dc11a18382ee02d93e220980d2a5640b74f880b6039830255e40e7050864e55b82ee046947e08788ea54c895a0399589087c21e0464143193956e20982ee046947e0c0957a092958a256953223a81410c0c5ba193424b00882ee32f8ec27fb81ed02dd56e4f888260bb80b655e8896034802232c9c0d039c67e0ad8dde2258a7a209811a1f285129af955e8f18fea3eda1a204ea68a96940b74f880b6034d56e092811902dc11a4f8864e55b82ee51f958a256953203980b69e78d9a03440e74548a4228e95860c0955d02dd09a3fe9d72046956e0bb947e562895a54c80e62269282969956e04691525a8825e55789aa02d40e7454a3c6298955e5a880e5193d56e0bb811a51f80a6007888a26e958a18b864e21689f22789d75193cfb63ef8fea425a2ee279a30d125c2b619b849611c45bb00894f655b88f2050455b1ec854381980a5147e8e21a3448f326867a9898ef90bbc0220bb94f50fbc5da04f42ef13496e10b2c5ca34086290b0c2ca7c140b31b0a825007c0a600782c219f80b20fb82ee3a79612148878616e880e3128c8234e95425558c6654a42ef19f9e7600782c202c9d5253280a655a8d9677a905e40d904e3d38b5a152848e0ad8df64cfa8be51d82ee193855a76343ef02c851e55c40b302c801e1478f22a5040b3740831e3c8867e00782c20299f4687fa79205a80b20c4931e4cd80cb2d68726987401f008851e5c185424998656740802253d8f224ca80a60418b5a1978c4a0fb816a0079e5e18694b60329e8a97743ef00880a61978c4a04194f63c8932a19489ea0fb465f0088106)) (q (ReplayFast.packedGroup 6 0x7a812a03c8b0a00280ca23c8126668a2ce3798ba61808a320ad8b0a07fa921032c1ea04a80f22c280a63cd821a0328216340a2ce3da804a173883a1d2819d086c0f22c28a7a0858d0223d816a3da81d1085c00a60d8f7215841eb03c8b0a411419f2c2a2ce668a21e184412b7d180f204a856200a8e2e3c7884230f82960ce40cb00289722648a1201581ea17580c904ac0f204381e23138b0a0748c6a0f48dea00283da1339d0e16140f3002827214180420b58f7213482420b5804209c800a1418f7200a80f27bb84923058d020298456922805d03cc2d6010802a09c85060028f7200d812a03c824202d8586326819d03cc2d60108baa03c849a06bc45a0c0419f01080a697e8b5a140412b00d81e2017a51e03c9075032c2a600a408f197858501ec61a22c8645019c0ca12c400b2968066067807a06b8a02044887600281da0238035032d9361009b5d01ec0ca323804a2bf819e2958a5a80a8066380a922187807a38c846a04a952664d87ce65041af0678a5629680ca019887604f81ae3239e0106bc13e08280a621da02a18d89d61e4871a0b984a5067ca5629680ca0198a0238e8e46067813e08280a604fa02a158a2ce06ba70e2108c9612941af1588c6a06b420b22f88aa54a419f06780a629680ca38e8a020198b0a158a2ce295a02a21d8a0a1518f6a6f5a11e075968e0598462922826e760952a4f3953a18f899d067ca5a0328e3a0198b0a158a2ce2ea8e46295a02a0ca88761518f6a17286ca37e86e5032c04238e824102cc0a615c88a654a408f1f08c6a05a8542115406702c80422958a5a01980b20238a0a380861e0828e3219680ca073a02a0ca819e18c8456549805a574a2b211a419f80a819e02b420b01980b21878e322958a5a80a8e020128402067db8e04a819e6c284c2142825504ac4026e39b5e67484da08582561399b09032c13e04a84d502cce3a03280b2081c242043cb0a3da40cb38e8a56296a02a09040b338e824238e808e2969b6202c868215840b30198e3a0238a5a15898be6e1a2ce1d280a623c8205023c3a238e9b75019c0660438a56296804280a993602c80360e8808e28d820aa09861a19180ca8f180a63fb88de3eb9eca194420b2f6861902cca56019810e0e888f20238a5a02c410f0198a562968e3a65b8562090868280aa2ce2c2997265a88f2029874a3da9885019d94e02386360a08a562968e3a010a02a38c994a02d994201099360198256354a825023ca56296808e107994e1768e3a38c8256010994218d994a80a828264d8067139850a64a806663f408f043832e0238e9e0868e46187408f28d8a5604380b60ab820a2988fea3ed993a02d808e2958a5a28d88f223880a60b3832203295660fe953e3179f4651c432354e95223649fd27d19469032df9671a820234e80c90b3d3d64f387e24f4420b04380b6082808e4f6421b3a7814665b8cea2f2420b02d8cbe0b3852e55d410f0438406653410f04384964f6410f00d8a56082810e7f6420b00d8a562968a0a08295d29d5813a05a821a54995223c980aa54e421b00d8bda0869472928953d086c0368f18ff640da49602a840d082ca562968a3628085f62988fee3eb8312193933a2f687e61fa80a61eb9049043c02a8f18ff640d8fee3eb8a5a28d83061158bda1f987ea33780a61eb8b4e59e93d1032ca5629680ca38e804280a8469032c24280a87ed007c01e55c40873f7a04202d401f19583120c183164d293e604f801e54d80865208f223ff958e256954d021c6560c193e60c4a72e4d2401f19583064f983124d2a72e19583064f983124d2831604f801e3ff954d007c01e520957e02180a603280b5021c01e55f889619594820c5813e0c193e60c4934a45780f27ba8e6223a82020439561007c6560c5813e0c193e60c4934a4578862553801e23b8dca4e2859e021888a02980f208684c5021c3220218209007c6560c193e645783124d2831604f88625539536132801e563895a9cb9481132c6560c4934a0c59eee04f44c714e804912bced604443f70fd9a35122c35201044870688231120c9d6029444b14684e109bc26e63544372d99b85104e05600a43ff19e84850d7e41608c433f1ac868d0bec27a44c42af26f89b255541df077864d0aac74a184427f6d5874a6d9424f04c83b1081c1be04f41bb1e780a5012c2aa01280ae104820606e80a6093861e09fa68e0ab8d0613c84c509fc04a187820602b80362f5827e633823a0be813255c804a02b8bd606e801e4f9830619542fb29684a909fc04a02b82aa00d8bda09381ba23d8756074816a0b241bb0aa81e20aa88f200d82aa23788f2081804a010811202b81ba0ff8e0a10b835e117833d06ec04a02b8bda0aa88ea06e827e54942cb0be93cd09fc04a0b9804106ec04a02b8bda2f582aa23c88ea081804227381ba9999535081c04a02b81120aa820609388f21dd80360d78c6a074420701280423cd8efe294827a36782aa08e9e4600a80d7007827d) (ReplayFast.packedGroup 6 0x9af802e126811229d8a7a10185aa04d81961a897bd07ec30e2c3a0c107cc1f20f381fa0c38d2a21d8a5a0ee82362438d662519d4a19284fa9af800e2d587aa15142370c39c9214b41f307e83ce33d830e0d281f2724804107ccd2a296834a00283ba359894616681f213e82360a8828a1cb98b907ec30e34a887629683ba25b89720f48e1e14f8d82274854207e86ae11a9a5e1ea828615183f2126454702d8d3a00d85862d68dba4138fb61548c9a151455355093360c48651151c0361c288369fe8c5619a831251d45430c38d2a14f8d8227480b60f48d3a21da3020fc849a00d85862d6a62636e8c4a7a2453f0c3853b2c4852f0d28041146c0ee146452b05981d9149c3da007417705d81a1146c0e20114517046850512aca0228984a9057c1064f641537d5815e074815201144630d28461142c70606e450708c813d102cb0a07d840913fc8021be44f751d837253244f3178864513ade0204f449312480350beccb634380350b3d0020be8c1d008c2ce00880a5138e6aa02d41a31ec81a1137c49a04f44db12880350e6c16a0e644d73078035133c14e0e6415f05781d1132c48204682a5131c11a03244c304e81d1068c22621940ff06880fd129c1a223e43230688321064c1a206441e3068a46d065c1a2065413f078813d076c1da04f423308c813d088c22204f40eb03a813d128c52604f40df037813d046c11a04f449b23b813d125c8d604f4493238813d073c1ce04f416f05b813d059c16604f415b056813d057c15e04f4163058813d05ac16a04f414f053813d036c0da04f4157055813d054c15204f446f29d8551034c00a03442a30a8a07d0ccc33221e446b2ad85c1119c83a012434f002834d118c00a38441f700281f510cc00a18141b300281b110ac00a401441f00285c5104c00a16944070028f01033c34a03344030028ac10fec00a13143f70028539051c33a05143ef2bfa5a10c3c00a0c343db0028d3d0f4c00a35643cf0d285d10e7c00a168436b0028ef10d7c00a36f434b002898d0cec00a14a40ff1cd80fd0c8c736240431f1cd86f50b9c7361bf40a71e880a50b3c79202942bb1e580a50a7c8ce029429b23680a50a5c776029427f1de80a509bc6d2029423b1b680a508cc8ea029422323780a503ac0ea029421b1d980a5085c76202942132dc80a507fcb7602941eb1e080a5075c77202941af1df80a5037c0de02940e303880a503bc0ee02941ab27380a5069c71e029419b1788049003c00a37a819a003419f084800a37a9e06066800e15d8285063ccbe01341871619b99049c08280a8b168af81ca728406f01b80ad03dc1a6032c1d604f40b33438465014ca7636989a100bc64a9af402301d802e0088b1680aa2be77b86cd008c02e01d800a0148b0e1c09dee0ee80b23008021014c02e02ca5320a6894900bc02e01480b3002842900bc0528b480760028c2294ca6ee8af877a1d9858a11490162738056243800a14a92ee1a3802e0378036032822202c99b1032c68e00d911a66c88ae44f402f002908a03d802e17e405301d8b168afa02a072a94d002c05203280423da80ca00280422c4853d032c05204380c9047c29e10c40cb03281261018241032c0ca0b5800a0c783ce141827237a8c1604982b619d8e8618240cb0328d0209040cb002831e032818623fa72a049409733e8241014c09601082d62ea805204799a22bc800a06b831d047c096010811e061c7f609c80ca0d7411f0329e0204f4097025811e01480ca0028dde08e84aa2ff82320ca8b0a0e584fd047c11e014a2ce18086160028b0a6689c9a0ad81270328231047c11e025c0960148585047c00a044811e0458dea12a8c4601480ca0ae812606184120f8411f03281a9025c052002823a07a4053014800a0de804204480962ef8dea12a8b120498016047836a0158a31049c042002811237a84aa03283d62ab86363c79a25025c052002809637a84a1025c0520128096049827a019965283880a61d28335049c00a014853e01480420328636012800a10985163c7850e02d80ca04f800a0fb853e01e8142a09864634e8349014c0ca04f80520908cfa34082d60698df20c040533028c1601280ca04f800a0ca818e049825636785da06788763408f162f285625b3882237c8dea10b805213380b6191814234e8b91067cd9e03c41270638c16032812634080f280a8f1e18d41270ca800a0678856015818e3028c16032813ea488c3e00581fe1e6812676186ca1c78f168888b4a158846e5b341ff06380ca04f80a61a380b603087bd063c32a30280ca04f800a33e8cfe382a9220698012005819e21581fe13d85621c4846216f856631e818d07fc00a07acdea133419f2a88d620e74033020853200c40f31e680a603c819e09f98ad067c7421d398a903cc79a03c80a504ac4b20fd993503cdb6662c87466d640d7025804902cc0b277687c1032c0ca03c800a0f6853d032c0f204a81ea03288ea23580d62c28f6a0749802a4840cb))) (q (q (ReplayFast.packedGroup 6 0xd832e01082d60d2845e00799b20c0814a0dd80de04685de00a825637d83c619f81d501ac1e68a28b2601a8d86072881503ec0c606b823a2c9a22503dc16a02bc1060d9404b031804a09e881602b82d61c481d902bc04a09e88162fd8c0e0318eda158a0e206b8381012c00a00780c600d804a07380ae000855a17880fa6519b7e0fa83be1029ae102bc0c6073836a361842a2e781a20b581560f5404b00d800a0078bd6012881604483a202b81ea03d8c6a17881f1012c036002801e2bc835e07d855a0b58c8e012819a03e83b6651410b017840a04740c703181da11881720278c1e0f0804e0b58196001810a11d913211f417307681de02d80d2118801e03181720bc811a1a38b6612b810e14041730668171077c1667d041b70818d19031c1de06d8c1e734a91a2cb80c6078852a00a41e3120811a0ae41b7077835e0d2801e2bc8bc62d381e20ca8c8e0fe819a07e84020df81b6050864602d8a4226f96de34e86669cd82f107ec1de0d2801e0788c8e066835e2fd803607c804e6dd41f319188ba1568375078caf202581f60b541df073809d075e2da011409f0278815073c81630f8041072c00615741c33078d1104ac05e04a874214041af03a823a03941ab15a8255065c9ee3458035054c9a634b8d2217f89361149e4615e41170848035040cb8212140fb19a8c561944083020868d031c3c2031408301d829609f80060209895023c25e0fc40830018076075821609f82963d880fa023808103ed81a5f683a65e040db087831644f408f11682d5020d2ee960407701d80b600185e60108d0210d868d01fc1de19386465509476852957501dc00601d80820104077001859200180428e28a7201d80c601f80062c1831e09481d22438dea295884a214a92e9b18a320238d6e38b836e095408f2958582767897a02340c700182d500ec03a00580260fc86ba121407f01f8082027c00601040832c184fd014c11600cc09206440070019ca1006c29a00d400700680069cb8031001c032001a02a0068b1602086fa049832a02d801e1a783620d98316046815100cc0062c580821be803207a829613a403300c800680a801a08b8b1602086fa06a8126015824a15aa5821a380b6007869e0d886b60d993c20c583720469aaa7a8804e12880a500cc50e001a02a0069e46282801a097800680a822e2c580821be81aa0a995d2038894203e84e60e481c9006c3f2001a02a2c580821be81aa015824a0728452282801a0ca802a09d82e200c82de15582f6011403300984cd001c03220c824a015800601482be0f18f4604440532c58082014832a011826241f851a03182e500cc3f20018082092832a0278032410849a04483c20f283c6036810206580920c6821a07a81ae8b68d0e00a867e09a839a2cd8b81065c09e1378031040c09e00c849a14580db0208b160b980da01480c5036c13e0248101027c00601580822c5824a07682321ff87f20b98a320ad809e00a40c7978a5a2768409f1439e4500cc032001809e04f88322c58082014832a08c87fe0b98a9a08b82a5027c006015824a02787fe1fc85ba28c409f04f80330018056020824a0ca8032027809214c8f46044831a12788321528029027c05600181da020824a0ca87fe1fc81ce7ae80c500cc0060158082092832a00c8a527ae809e1fc81ce031ca3201685320368029027c0820ca809e14c8092076409f015a91e0ca824a020800600c8a520278f46031409f1258f561ec809e14c403300180560208b16092832a0b9a2f208c80de046803203181a205a8029031c1120be83c232c400700180c606581ea141419737a8df603181e206540c72c5832a0c9800637a8df602080c60709042084851234641c30708dea37d8132031800607a813704d93a5070cdea37d819704c80361a39ec602d40c70018dea37d88020a5843a00d824e04c850e1a3801e02d8b5e707400728180822c582e600181e21439e460fc40070658b16a46800502fc62262d400737a8df61a380362d884e604c868e1f284b663a9bba03080be03199720018eea3bd820e9689a09065cb1602082e60658a0607081e312682cd070c1e29819e45065c68e00d8b6237a8df6a4781326e141730d88365048c122888811104dd94e07098bd00bc02e0d281b2728804104bc3c210840cf00b834a03384aa04ba606010412f04f802f1a381360c38d3a065852e7288432296834a945812e1ec8a2a05c80160049ffa2c4802e21d83ba161839607c823207e857a0999f71065c43a12688d202d889206541fb00d80b62d689c6296834a36e904e4178fb63e985521c287521af881e1ea84c27ea41f307483e206441975508316194405312089d20b9402f0f4802e01484820fc8231014c34a010802e0c38a5a0d28052207826e7244053065830e2c4802e10e8d2a29683ba1fc87b61ee828606985867248052897894617b84f9065ca5a0d28a1a092881d00bc02e16d81370d2811100bcdea0d283ce07c87f207e9d4a) (ReplayFast.packedGroup 6 0x13c05e0129082012805e013816e096849200a86b601b8caa3fa9d721388c4a3fc8fde02d804a26f8d9216c801e05c96420be404f017804e01283064f4405f0779d52000804e017816a554804a51b862e0538122530807e136813e046808901fcd9a448912a29e8a3e22889ba32aa12684d8d4e3fb8ff227c8dce37582b60078fae3f7a6be002953e02d86c27b58ace1f7405f000804e0768492136955279794c27e08d9a097807d013c04a013831200a84d200c404f017813a0138073136806f046813d01aca62018c9be02d405f0168caa3fc8fa226e887e07480ba0cf9ec1016c4da131404b000868e012860e186864601684da32a80863fc405b000805a1918652186804a04f81da04e804e0468451016c49203d81d9013c0626c6404b75480ad00dc00a066801d00cd31e256934d005c04e12240130f28102044400300080120058035004c06a06380160169b75000c012005800206f8032039809e038804a03380da12186ba20581a60b5873e1c4401300081be00c801600483f60f7401301b800206f8032005804a00480f20f784f217888be12f821e121805e0fc8fea097883275c817a19a8f86183a4d605081ee19f8be1004c00200581be004881600c818604a405f01c805d01bc06a007400300c806a005804a007800201b82fa0e8811217888c231a81a206d400301a801e005804a04288c200081960b58c6a068809615f400301288c201a801e00c8016000855a025c5e206d4033027803201a85123c880d500cc032016c04a071994d00cc01601a80321449b7500cc04a00c84860169d2a015a6d5016c0be3b4804a00c801603684861a3805a8f880720259fd5016c016012805a6a740bf00c806a03b851201580d69b5857a00e84261a3801e01282b637d867e11c813613b81d603080bd04dc01676a81c21a6411f6e783b23819b9103bc01604d804900cc032012806a0058646231818e6dd403301a818e0ec801601a80d607c81e203b811e00785de095a72e3c8883205d803107cc68e01a81e20638482035825e754a72e0a99e1a0fb8be907ac30a4cf409702584d5070c06a00581be00181c20b583ca14486c676a406b002801601a409f0fc804900cccbe00c40370278035042ccbe04241c30708035003ccbe00341e732f840d078ccbea4641d707f8035073ccbe1b741cb08f803506fc27a00d41b732f8641034ccbe03440970258035051c14600d41b332f9cb106bc5e600d41a70e08035065ccbe10a41931078035061d04200d41730ce8035058ca6a00d415732fa7fd052ccbe96241335a7803504bdfca00d411f32fa5b5043ccbe32c41032fe803503ece9e00d40df3418035031ccf200d405733b8035014cc8200d404f304803500eccfa00d402f32f8585005c03a0058c2604b804a013843a00e8016309868e03088d203180420d48b1200b801e044805202f404f00e80160208c266338056037839e01340df005805614e804d015c03a020843200780360058c261a380422bf8b121a98055031c03a0208016309971e01283f25748485015dc1e0f940171a3804a0fc84860978056031801610e829e77c8031016c2920c584f500cc1320ac4017015801623480362d8803204ca91a6e1403301280270fc8f22121401701280c20fc8486015801e031803a02088760c88c1e5c795d2005a00e02d8b66037831651d835653240170c880c200c802600580fe01640330c880c200c8192004805b00780b61448b660d198ea97885e5015c0c600e8082012832e0d2802e2968432633971e8cfa07a6978056161843a341834e044868e1ac84866878052016405700b803a0208412358832e0d2971e015a33e11a82866339a5e296a07a01285220e5832206983f23e7848204040a377c96820288191035c48601240cf03b83f100ec03a031c04a019c4d2121403b03180ce01980fa00e80d60128036002801e2f581be650406703e803a10e827a0358066187874a341833503ec03a012840a1c48d025b340cf00e8112200846617380d233f82aa10e403b03180720ca8039031c00a0b5804209c88062ea846e1b5824100ec0d2234803a012848629e80c6187856220187f616b8331031c00a340811214480525a0403b246804a03180460de86161c48039031ca2200980924168485012c04a031800a033834a02084121438041037c65219182c28b940c7031804a126803608c868e2d8804e6e140cb6d898be1d29b85031c04a126a91a08c404b037804a031809e09e80ca205a0e204a810e03c40cb090856218780fa1c480c903ecc8e06d409f307809d037c04a00d80de147a91a01240df013800a01ac34a027404b0378df6037804a027806a3078c26301834a0cb804e1a440df01a855a012809e30780c6103818501ac04a0278c1e309832e031806a06887b2089816205a815600a848204681e202980060b5823a2028b26828991a6f2844901ac0c6012806a00d868e037800606c80b60139ec5037c0c6012806a32c80fa)) (q (ReplayFast.packedGroup 6 0xfce0200ec042007803e00e811d010c072010403f0108af600fa07e14380bd010c0b61a3805200e9b85009c02e003c316002804202d802655d806651d862e01d868d001c00e00140230798005000c00200840cb0788005031c00204940c300094bd02fc00600081cd02ec00211540b300180021f040ab0348005028c1b2001409f0018002060409b3f58005025cbb200140930b18005023e142001408b711800501fc156001407b67c800501dde9600140730018002052406f91d8005018e19a001405f7788005015c10e00140532d78005013c0024cc404b2298005011c8ae001404322d800500fdcda001403b063800500dcc56001402f0008619006ccda001401300b8005002c00254a4007000804200181421868012002865200d860e091866a04184d20d940173748525002c0120fc803a002801a001801200580b600d853618340176f1801500ec002001807a004400b000804200181421868012014866a00286520e18c5e9118fea191806294a400b0008006191800a26e861a28f8012121805219a804a010814202d8d9200e801e05c803e183863a84d8c4a58f80b100fc00200186461868caa3fb8fc2087819e0d082d2095403b000814202d8d92191861a32a8fee3f08fea75c825e19a8e022f3a4d67e19fc6144a826183844610f986a66589d26af844205f838d002c002001861a191805219a8042050822600ea2823fa9d720028036007a4d6183403b001806219140370049d52121400b000804a1208006186864628f8042050802202d8b4e9a7400700d868e0008012001820a002806e6dd8012030842e00e805662b9b6e617865a8ba80fe024998500dc012001848601b804e010957618b868e02d8b660d59b4219b94c9001c002002806e013804255d952a44f801200f88865508226011804a01794ca0018022029801e0bf95d64f68256097a08a20c8519001c002013805e532804a011952a004803e2219542089800a04b8a7244f806e10b804207581161a382860bf84f624593da09789a2856800601c8579001c002013913e54a801200f88865508226002812e07581160a180462458a72012805e0bf93da09789a234b804285680360ae8006054a14617f40731a380b62d380ba64783aa9cd8f320ab905e7b5405f000804a011804e54a801200f88865508226002812e29c913e099805e07581162699ba20a1405f000800a013952a004803e2219542011804a02d822601b804255d862e008801e75381a9011c04e004848207a403f000804e00f9542089800a04b80121218a7a44f806e10b80426dd981614483f2120825e00889a20758116269868e0e284f66a7403f000806e013804255d862e54a803e004400b000806e013804255d862e54a801221d800a006954200fcc5e912895e017400b02d800200484a601b804e010957618b89c60029556243803e7e28db20078dce29582fe4f683f20979e760b69f8100fc00221d806e013804255d862e54a908e4248fae7558fde011808201289d28298d3a999a7360079d4e095400b01c8002013804255d952a01b862e00f801e00286c22918876450913a36c84e227c8dda3758c5a01d89ae7c48fd22b38fb101dc00a0208d4a354900e3db85f212c4073000804e54a80124248fa2409868d01bc0520139475014c0660044047004800a3c3801d010c0420118015013c316004404b0fc8011011c01247c805202a867e37d858e0284043004848600482b6023868a0b840171218013000804a011804e01b801203e80b6007869e6d28a424f3802a26f80ba0468caa228868e3fc8b663e89dd256d40130ec806e013804a01c801e17885de09580760118df60cb8016010801214384e60588099010c32e06b81ca010839604c40770009b7600a845604680b6228869d01cc04e0118146981819101bc0467548f22114404f01384da04f404f013804a00d807201d806e12e80de04f407701c8b4e013804a00d806e01286960119b3a6d88e8201f4073012804e00d80b60219b5a01bc07604f404f01c86be01380460d680ca3a080b601b80872d9868d01cc0462d3807262f87466dd80c601fc06e02d4073011805602d8b4e01bc0020d8a62647c93c24f393da3658a3e8ed404f01286960ec867203782ed011c04e011815d016c06e00a4047000804e54a9576016813a012816a059954251d87ae18b8c5e13890924258f063ef8f4220f88466c68876258895605a954255d816651d8c5e18b815a053913e04e813e02e811a03a933e011844e0a383ae080a0f6153405b013957601380727d09476000804a54a80b6364807e852805a550407f13681d901cc04e057405f78484e1013c0020138456000804e193a68a000804e017952254e911a012813a01f814e059815a51a862e31784e2425909a3ef8ffa193825e01c822a132888a3624073000a54e8bb807101fc00201382c9017c002013805a05a8455016c492076404f0128a3e017804e0c1802a4fa805a228868e9a980b5) (ReplayFast.packedGroup 4 0x312848d00cc0aa00e80c619e83c200c847a31280a21428065011c046024868d008c0160979f829108f2205a801300880560049b99017c222003403302a83c20ff400b3ed813a01740030008032002407b40e800101dccaa0024073023800901bc07e002406b01e8001019e02200240639398009017c062002405b7758009013e282002404b8688009011c7ae002403f28f8009009c30a000401f0c48001003c00200381da05a805a1a380ca002804a1ac9b65005c00e000c0ae0028646007801605086869b582760ba8026312813a86986522178001007c00a191804628f860e02d89bea198ff23f7806d000c16a31288520fc804e120800a0118a3e02d803ea19801e3fd800240d8b4e006404f0028a3e0178ff640d809602d402700286460118a3e3ed8fea01a401700980169cb80ad005c016189402702b800a191804628f866a009909a3fe8069010c0a602081b900bc6b21d64017005828200a4017002864601189c28a08fea75c802619a80169ca809a19440270229d52183400b00b802600f801e010804e019800a77b8579002c0ba01c816a02c8066030800a106a3c63fc8fde02d89aa01bc06e1a3407302e80429a2804d019dd5202e40430c48009))))) (q (q (ReplayFast.packedGroup 3 0x21d800e02c400b312801a40a903e40c8fb63fe8faa3f7804e371895e00b805a0179541000c006005802201780324cf9336000931e00f806e041931202da8665a0800a3fa403300e800604183da4c4402302d80064cf80763fd90363fc8fde26e81064c480867b59326008934e9b58c4a01c402300e800601b81064c4806a0f6931d001c10600e80224f690d200c807626e8ff23f780b60219ed64f080064f5806206a403300893da0278016120811a02a801601793d200f80b6a198fea3fd8fb640d80464fa80324ee803600680662d38706010403302a83c2105803204e804a) (ReplayFast.packedGroup 1 0x800600e800a003801e00a80b601e83da51d806a0178011002c0020098006114868e00e8006000800e02d818a377802a014800a7fd400f)) (ReplayFast.packedGroup 0 0x8026)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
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
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z566:=zu 11 0 [10,9,15] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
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
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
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
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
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
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  intro h14 h16 h24 h64 h70 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32294 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 48 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1115,(R (R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1115,Z1115⟩,⟨Z1981,(R (R (zp false [23,24] [46] 0 1 (by decide)) u24 24) u88 88),Z1981,Z1981⟩,⟨Z2769,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z191 u84 84),(R (R (zp true [13,31] [16] 0 0 (by decide)) u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u92 Z1345 92),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R Z2100 u112 112),(R (R (zp false [5,9,63] [] 0 0 (by decide)) u64 64) u70 70),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨Z459,(zp true [37,38] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R u93 Z1550 93),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u16 Z786 16),(zp true [7,38,62] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1782,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [23,24,39] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 57 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1167,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u78 78),Z1167,Z1167⟩,⟨Z2021,(zp false [24,53] [40] 1 0 (by decide)),Z2021,Z2021⟩,(zl 53 1 [52,49,61,37,21] (by decide))⟩,⟨⟨Z309,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),Z309,Z309⟩,⟨(R u92 Z1387 92),(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2202,(R (R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2202,Z2202⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R Z510 u78 78),(zp true [61,62] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1592,(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),Z1592,Z1592⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨Z906,(R (R (zp true [11,13,55] [] 0 0 (by decide)) u14 14) u78 78),Z906,Z906⟩,⟨Z1849,(zp true [35,37,55] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [23,30,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 61 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1197 u88 88),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2052,(R (R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2052,Z2052⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨Z345,(zp true [14,55] [32] 0 1 (by decide)),Z345,Z345⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨Z565,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z565,Z565⟩,⟨Z1616,(R (zp true [21,25,47] [] 0 0 (by decide)) u112 112),Z1616,Z1616⟩,⟨bk49.1.1.1.2.1,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z982,(zp true [11,31,37] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1879,(R (R (zp false [3,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1879,Z1879⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (zp false [23,51,57] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [7,61] [32] 0 1 (by decide)),Z160,Z160⟩,⟨Z1314,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1314,Z1314⟩,⟨Z2068,(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),Z2068,Z2068⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨Z366,(zp true [25,41] [32] 0 1 (by decide)),Z366,Z366⟩,⟨(R u93 Z1514 93),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨Z724,(zp true [7,26,62] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1742,(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),Z1742,Z1742⟩,⟨bk113.1.1.1.1.1,(zp false [18,53,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨(R u93 Z1070 93),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2731,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),Z2731,Z2731⟩,(zb 38 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 51 5 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1139,(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u112 112),Z1139,Z1139⟩,⟨(R Z1991 u70 70),(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2773,(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),Z2773,Z2773⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [13,35] [16] 1 0 (by decide)) u14 14) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u92 Z1349 92),(R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z483,(zp true [37,61] [32] 0 1 (by decide)),Z483,Z483⟩,⟨Z1560,(zp true [14,41,61] [] 0 0 (by decide)),Z1560,Z1560⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨bk43.1.1.2.2.2.2,(zp true [31,37,55] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 59 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1173 u24 24),(R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2032,(zp false [29,33] [46] 0 1 (by decide)),Z2032,Z2032⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z329,(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u14 14) u78 78) u124 124),Z329,Z329⟩,⟨(R u92 Z1391 92),(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2206,(R (zp false [5,24,53] [] 0 0 (by decide)) u70 70),Z2206,Z2206⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u93 Z1602 93),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨bk109.2.1.2.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨Z927,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z927,Z927⟩,⟨Z1858,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1858,Z1858⟩,⟨Z2637,(R (R (R (zp false [23,30,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2637,Z2637⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 62 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1279 u29 29),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2056,(zp false [3,17,53] [] 0 0 (by decide)),Z2056,Z2056⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨Z349,(R (zp true [19,22] [32] 0 1 (by decide)) u84 84),Z349,Z349⟩,⟨(R u93 Z1494 93),(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u92 Z594 92),(zp true [7,14,35] [] 0 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1625,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1625,Z1625⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [18,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨(R Z986 u84 84),(zp true [11,37,55] [] 0 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1884,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),Z1884,Z1884⟩,⟨bk49.2.2.1.1.2.2,(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨Z166,(R (R (zp true [13,14] [16] 1 0 (by decide)) u14 14) u78 78),Z166,Z166⟩,⟨Z1324,(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1324,Z1324⟩,⟨Z2078,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z2078,Z2078⟩,(R (R (zl 55 0 [54,53,51,63,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(zp true [26,41] [32] 0 1 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u93 Z1518 93),(zp true [14,25,61] [] 0 0 (by decide)),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨Z750,(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),Z750,Z750⟩,⟨Z1768,(R (zp true [25,55,59] [] 0 0 (by decide)) u124 124),Z1768,Z1768⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u93 Z1083 93),(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1956,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),Z1956,Z1956⟩,⟨Z2748,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z2748,Z2748⟩,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 54 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R Z1995 u70 70),(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2777,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z2777,Z2777⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [13,38] [16] 0 0 (by decide)) u14 14) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1358,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),Z1358,Z1358⟩,⟨Z2175,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z2175,Z2175⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z495,(zp true [41,62] [16] 1 0 (by decide)),Z495,Z495⟩,⟨Z1578,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1578,Z1578⟩,⟨bk109.1.2.1.2.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 59 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1188,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),Z1188,Z1188⟩,⟨Z2043,(zp false [33,57] [40] 1 0 (by decide)),Z2043,Z2043⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨Z333,(R (R (zp true [13,61] [32] 0 0 (by decide)) u14 14) u78 78),Z333,Z333⟩,⟨Z1412,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z1412,Z1412⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1607,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u124 124),Z1607,Z1607⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨(R Z932 u84 84),(zp true [11,14,61] [] 0 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1864,(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),Z1864,Z1864⟩,⟨Z2647,(R (R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2647,Z2647⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u78 78),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u93 Z1287 93),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2060,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2060,Z2060⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z353,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),Z353,Z353⟩,⟨(R u93 Z1500 93),(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u107 Z2241 107),(zp false [9,17,29] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R u92 Z611 92),(zp true [7,14,55] [] 0 0 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1658 92),(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.1.1.2.2.1,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨Z999,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z999,Z999⟩,⟨Z1888,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1888,Z1888⟩,⟨bk113.2.2.1.1.2.2,(zp false [24,29,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z176,(R (R (zp true [13,21] [16] 1 0 (by decide)) u14 14) u78 78),Z176,Z176⟩,⟨(R u92 Z1334 92),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2085,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z2085,Z2085⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zp true [31,38] [16] 1 0 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1534,(zp true [14,31,38] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk45.1.2.2.2.1,(zp false [9,24,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R Z773 u80 80),(zp true [7,35,55] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1772,(zp true [26,35,37] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [20,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 3 2 (by decide))⟩,⟨⟨Z1101,(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1101,Z1101⟩,⟨Z1965,(zp false [17,53] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨Z2754,(zp false [29,53,57] [] 0 0 (by decide)),Z2754,Z2754⟩,(zb 42 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 55 2 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1159,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u78 78),Z1159,Z1159⟩,⟨Z2015,(R (R (zp false [23,57] [46] 0 1 (by decide)) u24 24) u88 88),Z2015,Z2015⟩,(zl 53 1 [52,55,49,61,37] (by decide))⟩,⟨⟨(R Z272 u14 14),(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1382 u28 28),(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2197,(R (R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2197,Z2197⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z505,(zp true [55,61] [32] 0 1 (by decide)),Z505,Z505⟩,⟨Z1582,(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 61 1 [63,57,45] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1833,(zp true [31,55,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 61 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1193,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),Z1193,Z1193⟩,⟨Z2048,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z2048,Z2048⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨Z340,(zp true [14,31] [32] 0 1 (by decide)),Z340,Z340⟩,⟨(R u92 Z1451 92),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u70 70),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u93 Z1611 93),(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112) u124 124),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z941,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z941,Z941⟩,⟨Z1874,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124),Z1874,Z1874⟩,⟨Z2660,(R (R (zp false [23,39,57] [] 0 0 (by decide)) u24 24) u88 88),Z2660,Z2660⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [7,31] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1304,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),Z1304,Z1304⟩,⟨Z2064,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2064,Z2064⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨(R u16 Z358 16),(zp true [21,62] [16] 1 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u93 Z1507 93),(R (R (zp true [14,19,59] [] 0 0 (by decide)) u84 84) u124 124),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,22,55] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [25,31,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124)⟩,⟨⟨(R Z1063 u29 29),(R (R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨bk109.1.1.2.1.1,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z185,(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78),Z185,Z185⟩,⟨Z1341,(R (R (zp true [13,31,55] [] 0 0 (by decide)) u14 14) u78 78),Z1341,Z1341⟩,⟨Z2094,(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),Z2094,Z2094⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [35,37] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R Z1544 u14 14) u29 29),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u16 Z782 16),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1777,(zp true [26,61,62] [] 0 0 (by decide)),Z1777,Z1777⟩,⟨bk113.1.2.2.1.1,(zp false [20,33,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 9 0 (by decide))⟩,⟨⟨Z1105,(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1105,Z1105⟩,⟨Z1970,(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1970,Z1970⟩,⟨Z2762,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),Z2762,Z2762⟩,(zb 47 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 48 1 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z1126,(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1126,Z1126⟩,⟨Z1983,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),Z1983,Z1983⟩,⟨Z2770,(zp false [39,51,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R Z192 u84 84),(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u92 Z1346 92),(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R Z2101 u112 112),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨Z474,(zp true [37,41] [32] 0 1 (by decide)),Z474,Z474⟩,⟨(R u93 Z1552 93),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk109.2.1.1.1.1,(zp false [9,51,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1784,(zp true [31,35,55] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 57 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1168,(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1168,Z1168⟩,⟨Z2022,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),Z2022,Z2022⟩,(zl 53 1 [55,49,61,37,21] (by decide))⟩,⟨⟨Z310,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),Z310,Z310⟩,⟨(R u92 Z1388 92),(R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2203,(R (R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2203,Z2203⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1599 93),(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨Z907,(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z907,Z907⟩,⟨Z1850,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1850,Z1850⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 62 0 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1198 u88 88),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2053,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u70 70),Z2053,Z2053⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z346,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z346,Z346⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨(R u16 Z566 16),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1617,(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),Z1617,Z1617⟩,⟨(R u49 Z2505 49),(zp false [17,53,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨(R Z983 u84 84),(zp true [11,31,38] [] 0 0 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1880,(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1880,Z1880⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78),Z161,Z161⟩,⟨Z1315,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),Z1315,Z1315⟩,⟨Z2069,(zp false [3,29,33] [] 0 0 (by decide)),Z2069,Z2069⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨(R u16 Z368 16),(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1515 93),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [9,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u16 Z729 16),(zp true [7,31,35] [] 0 0 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1754,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 0 0 (by decide))⟩,⟨⟨(R u93 Z1076 93),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1939,(R (R (zp false [9,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1939,Z1939⟩,⟨Z2734,(zp false [29,30,57] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 39 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 53 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1992 u70 70),(R (R (zp false [23,39] [40] 1 0 (by decide)) u24 24) u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2774,(zp false [51,53,57] [] 0 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1350,(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1350,Z1350⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R Z484 u14 14),(zp true [37,62] [32] 0 1 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1571 u78 78),(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z797 16),(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.1,(R (R (R (zp false [23,24,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 59 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1185,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u78 78),Z1185,Z1185⟩,⟨Z2034,(zp false [29,51] [40] 1 0 (by decide)),Z2034,Z2034⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z330,(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78) u124 124),Z330,Z330⟩,⟨(R u92 Z1393 92),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [5,24,63] [] 0 0 (by decide)) u64 64) u70 70),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1604,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1604,Z1604⟩,⟨bk109.2.1.2.2.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨Z928,(zp true [11,14,22] [] 0 0 (by decide)),Z928,Z928⟩,⟨Z1861,(zp true [37,38,55] [] 0 0 (by decide)),Z1861,Z1861⟩,⟨Z2639,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u24 24) u88 88),Z2639,Z2639⟩,(zb 26 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 62 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u93 Z1281 93),(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2057,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2057,Z2057⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨Z350,(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),Z350,Z350⟩,⟨(R u93 Z1497 93),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u92 Z599 92),(zp true [7,14,37] [] 0 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u16 Z1628 16),(R (R (zp true [21,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨Z988,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z988,Z988⟩,⟨Z1885,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z1885,Z1885⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [23,54,57] [] 0 0 (by decide)) u24 24) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨Z167,(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),Z167,Z167⟩,⟨Z1325,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z1325,Z1325⟩,⟨Z2079,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z2079,Z2079⟩,(R (R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1519,(zp true [14,26,31] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [9,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk45.2.2.2.2.2.2⟩,⟨⟨Z761,(zp true [7,31,55] [] 0 0 (by decide)),Z761,Z761⟩,⟨Z1769,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1769,Z1769⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z1091,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z1091,Z1091⟩,⟨Z1959,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z1959,Z1959⟩,⟨Z2749,(zp false [29,39,51] [] 0 0 (by decide)),Z2749,Z2749⟩,(zb 42 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z1146 u70 70),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u78 78),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1996,(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),Z1996,Z1996⟩,⟨Z2778,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),Z2778,Z2778⟩⟩,⟨⟨(R Z244 u70 70),(R (R (zp true [13,38] [16] 1 0 (by decide)) u14 14) u78 78),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1360,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),Z1360,Z1360⟩,⟨Z2176,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z2176,Z2176⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z499,(zp true [41,62] [32] 0 1 (by decide)),Z499,Z499⟩,⟨Z1579,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1579,Z1579⟩,⟨bk109.1.2.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 61 1 [60,63,29] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 59 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1190,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),Z1190,Z1190⟩,⟨Z2044,(R (zp false [33,63] [40] 1 0 (by decide)) u64 64),Z2044,Z2044⟩,(zl 54 0 [52,50,62,38,22] (by decide))⟩,⟨⟨Z334,(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),Z334,Z334⟩,⟨(R u92 Z1440 92),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1608,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),Z1608,Z1608⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z933 u84 84),(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1867,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1867,Z1867⟩,⟨Z2648,(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),Z2648,Z2648⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u93 Z1292 93),(R (R (zp true [13,25,55] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2061,(R (R (zp false [3,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2061,Z2061⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨Z354,(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),Z354,Z354⟩,⟨(R u93 Z1501 93),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨Z2242,(zp false [9,17,39] [] 0 0 (by decide)),Z2242,Z2242⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R Z613 u80 80),(zp true [7,14,62] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1664 92),(zp true [22,38,55] [] 0 0 (by decide)),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [18,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z1005,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1005,Z1005⟩,⟨Z1889,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z1889,Z1889⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z178,(R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u78 78),Z178,Z178⟩,⟨(R u92 Z1335 92),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2087,(zp false [3,51,57] [] 0 0 (by decide)),Z2087,Z2087⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1537,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1537,Z1537⟩,⟨bk45.2.1.1.1.1,(zp false [9,24,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,bk109.2.2.2.1.1⟩,⟨⟨(R Z774 u80 80),(zp true [7,37,38] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1774,(zp true [26,37,38] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 3 4 (by decide))⟩,⟨⟨Z1102,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z1102,Z1102⟩,⟨Z1966,(zp false [17,53] [46] 0 1 (by decide)),Z1966,Z1966⟩,⟨Z2756,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),Z2756,Z2756⟩,(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 55 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1161,(R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u78 78),Z1161,Z1161⟩,⟨Z2017,(R (R (R (zp false [23,63] [40] 1 0 (by decide)) u24 24) u64 64) u88 88),Z2017,Z2017⟩,(zl 53 1 [52,55,49,61,21] (by decide))⟩,⟨⟨(R Z273 u14 14),(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1383 u28 28),(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2199,(R (R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2199,Z2199⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨(R Z506 u78 78),(zp true [55,62] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1589,(R (zp true [19,25,55] [] 0 0 (by decide)) u84 84),Z1589,Z1589⟩,⟨Z2329,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2329,Z2329⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1837,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z1837,Z1837⟩,⟨bk113.2.1.1.2.2.1,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 61 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1194,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1194,Z1194⟩,⟨Z2049,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),Z2049,Z2049⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z341,(zp true [14,37] [32] 0 1 (by decide)),Z341,Z341⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u93 Z1612 93),(zp true [21,25,26] [] 0 0 (by decide)),(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [17,39,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z959,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z959,Z959⟩,⟨Z1875,(R (zp true [59,61,62] [] 0 0 (by decide)) u124 124),Z1875,Z1875⟩,⟨Z2666,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2666,Z2666⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [7,37] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1307,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),Z1307,Z1307⟩,⟨Z2065,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2065,Z2065⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨Z360,(zp true [22,35] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R u93 Z1509 93),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk43.2.1.2.1.1,(zp false [9,18,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(zp true [7,22,61] [] 0 0 (by decide)),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.2.1,(zp false [18,30,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨(R Z1064 u29 29),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u78 78),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨bk109.1.1.2.2.1,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [24,51,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1342,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1342,Z1342⟩,⟨(R Z2096 u112 112),(R (R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u93 Z1546 93),(zp true [14,35,55] [] 0 0 (by decide)),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R u109 (R u93 (zu 60 1 [62,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z783 16),(zp true [7,38,55] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1778,(zp true [31,35,37] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,51,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 9 2 (by decide))⟩,⟨⟨Z1112,(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1112,Z1112⟩,⟨Z1972,(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1972,Z1972⟩,⟨Z2763,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z2763,Z2763⟩,(zb 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 48 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1128,(R (R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1128,Z1128⟩,⟨Z1986,(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),Z1986,Z1986⟩,⟨Z2771,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z2771,Z2771⟩⟩,⟨⟨(R Z193 u84 84),(R (R (zp true [13,31] [32] 0 0 (by decide)) u14 14) u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u92 Z1347 92),(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨Z475,(zp true [37,55] [32] 0 1 (by decide)),Z475,Z475⟩,⟨(R u93 Z1554 93),(zp true [14,38,55] [] 0 0 (by decide)),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨(R u16 Z794 16),(zp true [7,55,62] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨bk43.1.1.2.1.2.2,(zp true [31,37,38] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1171 u24 24),(R (R (zp true [13,21,55] [] 0 0 (by decide)) u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2026,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),Z2026,Z2026⟩,(m.sepC 54 (by decide))⟩,⟨⟨Z320,(R (R (zp true [13,55] [16] 1 0 (by decide)) u14 14) u78 78),Z320,Z320⟩,⟨(R u92 Z1389 92),(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2204,(R (R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2204,Z2204⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨Z512,(zp true [7,11,31] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u93 Z1600 93),(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨Z908,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),Z908,Z908⟩,⟨Z1853,(zp true [35,38,55] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨Z2626,(R (R (zp false [23,30,54] [] 0 0 (by decide)) u24 24) u88 88),Z2626,Z2626⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 6 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1199 u88 88),(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2054,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z2054,Z2054⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z347,(zp true [14,61] [16] 1 0 (by decide)),Z347,Z347⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [6,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1618,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1618,Z1618⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R Z984 u84 84),(zp true [11,31,55] [] 0 0 (by decide)),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1882,(zp false [3,29] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z162,(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),Z162,Z162⟩,⟨Z1316,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1316,Z1316⟩,⟨Z2072,(zp false [3,29,39] [] 0 0 (by decide)),Z2072,Z2072⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨(R u16 Z371 16),(zp true [25,61] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u93 Z1516 93),(zp true [14,25,41] [] 0 0 (by decide)),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [9,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u16 Z730 16),(zp true [7,31,37] [] 0 0 (by decide)),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1755,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1755,Z1755⟩,⟨Z2522,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2522,Z2522⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u93 Z1077 93),(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(zp false [9,33] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2737,(zp false [29,33,39] [] 0 0 (by decide)),Z2737,Z2737⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 53 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z1143 u88 88),(R (R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1993 u70 70),(R (R (zp false [23,51] [40] 1 0 (by decide)) u24 24) u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2775,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z2775,Z2775⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [13,37] [16] 1 0 (by decide)) u14 14) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1351,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),Z1351,Z1351⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z488,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z488,Z488⟩,⟨Z1572,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1572,Z1572⟩,⟨bk109.1.2.1.2.2.2,(zp false [17,18,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk107.1.1.2.1.2.2,(zp true [31,38,55] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 8 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1186,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),Z1186,Z1186⟩,⟨Z2038,(zp false [29,51] [46] 0 1 (by decide)),Z2038,Z2038⟩,(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨Z331,(R (R (zp true [13,61] [16] 0 0 (by decide)) u14 14) u78 78),Z331,Z331⟩,⟨(R u92 Z1394 92),(R (R (zp true [13,41,55] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.2.1.1.1.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1605,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u112 112),Z1605,Z1605⟩,⟨bk109.2.1.2.1.2,(zp false [17,24,53] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨(R Z930 u84 84),(zp true [11,14,38] [] 0 0 (by decide)),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1862,(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),Z1862,Z1862⟩,⟨Z2645,(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),Z2645,Z2645⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 62 4 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1283,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z1283,Z1283⟩,⟨Z2058,(zp false [3,18,53] [] 0 0 (by decide)),Z2058,Z2058⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨Z351,(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),Z351,Z351⟩,⟨(R u93 Z1498 93),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u92 Z605 92),(zp true [7,14,38] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [18,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z992,(zp true [11,37,61] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1886,(R (R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u70 70) u88 88),Z1886,Z1886⟩,⟨bk49.2.2.1.2.1,(R (R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨Z172,(R (R (R (zp true [13,19] [16] 1 0 (by decide)) u14 14) u78 78) u84 84),Z172,Z172⟩,⟨Z1326,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1326,Z1326⟩,⟨Z2081,(zp false [3,33,51] [] 0 0 (by decide)),Z2081,Z2081⟩,(R (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zp true [26,61] [16] 1 0 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1530,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1530,Z1530⟩,⟨(R (R Z2294 u112 112) u124 124),(R (R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,bk45.2.2.2.2.2.1⟩,⟨⟨Z764,(zp true [7,31,62] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1770,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1770,Z1770⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1095,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1095,Z1095⟩,⟨Z1962,(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1962,Z1962⟩,⟨Z2750,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z2750,Z2750⟩,(zb 42 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 55 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2002,(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),Z2002,Z2002⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z263,(R (R (zp true [13,38] [32] 0 0 (by decide)) u14 14) u78 78),Z263,Z263⟩,⟨Z1371,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1371,Z1371⟩,⟨Z2177,(R (R (R (zp false [5,23,24] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2177,Z2177⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z500,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z500,Z500⟩,⟨Z1580,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),Z1580,Z1580⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,41,61] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1191,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z1191,Z1191⟩,⟨Z2046,(R (zp false [39,63] [40] 1 0 (by decide)) u64 64),Z2046,Z2046⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨Z335,(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),Z335,Z335⟩,⟨(R u92 Z1442 92),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2225 43),(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u93 Z1609 93),(R (R (zp true [19,38,47] [] 0 0 (by decide)) u84 84) u112 112),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,29,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨Z934,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z934,Z934⟩,⟨Z1869,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1869,Z1869⟩,⟨Z2650,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),Z2650,Z2650⟩,(zb 29 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [7,14] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u93 Z1293 93),(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2062,(R (R (zp false [3,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2062,Z2062⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨(R u16 Z355 16),(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u93 Z1503 93),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨bk43.2.1.2.1.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk107.2.2.2.2.2.1⟩,⟨⟨Z618,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Z618,Z618⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u112 112) u124 124),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.1.2.1.1,(R (R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(zp true [11,55,61] [] 0 0 (by decide)),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1890,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z1890,Z1890⟩,⟨bk113.2.2.1.1.1,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 35 4 (by decide))⟩⟩,⟨⟨⟨Z180,(R (R (zp true [13,22] [16] 1 0 (by decide)) u14 14) u78 78),Z180,Z180⟩,⟨(R u92 Z1336 92),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2088,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),Z2088,Z2088⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [31,55] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R Z1540 u14 14) u29 29),(zp true [14,31,55] [] 0 0 (by decide)),(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,⟨bk45.1.2.2.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R u109 (R u93 (zu 60 1 [61,44,28] (by decide)) 93) 109)⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1775,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1775,Z1775⟩,⟨bk49.1.2.2.2.2.1,(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 5 2 (by decide))⟩,⟨⟨Z1103,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z1103,Z1103⟩,⟨Z1967,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),Z1967,Z1967⟩,⟨Z2757,(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),Z2757,Z2757⟩,(zb 47 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 9 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1165,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u78 78),Z1165,Z1165⟩,⟨Z2018,(R (R (R (zp false [23,63] [46] 0 1 (by decide)) u24 24) u64 64) u88 88),Z2018,Z2018⟩,(zl 53 1 [52,55,49,37,21] (by decide))⟩,⟨⟨Z300,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),Z300,Z300⟩,⟨(R Z1384 u28 28),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2200,(R (R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2200,Z2200⟩,(m.sepC 57 (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1590,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u84 84) u124 124),Z1590,Z1590⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨Z883,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z883,Z883⟩,⟨Z1838,(zp true [35,37,38] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [23,30,33] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 7 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1195 u88 88),(R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2050,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),Z2050,Z2050⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨Z343,(zp true [14,41] [32] 0 1 (by decide)),Z343,Z343⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [5,53,63] [] 0 0 (by decide)) u64 64) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u93 Z1613 93),(zp true [21,25,35] [] 0 0 (by decide)),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z979,(zp true [11,26,62] [] 0 0 (by decide)),Z979,Z979⟩,⟨Z1876,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),Z1876,Z1876⟩,⟨(R Z2675 u124 124),(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [7,55] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1312,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1312,Z1312⟩,⟨Z2066,(R (R (zp false [3,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2066,Z2066⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨(R u16 Z362 16),(zp true [22,55] [32] 0 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u93 Z1510 93),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [7,22,62] [] 0 0 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [25,31,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,33,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112)⟩,⟨⟨Z1065,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),Z1065,Z1065⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨Z189,(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),Z189,Z189⟩,⟨Z1343,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),Z1343,Z1343⟩,⟨(R Z2097 u112 112),(R (zp false [5,6,57] [] 0 0 (by decide)) u70 70),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u93 Z1547 93),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R u109 (R u93 (zu 60 1 [56,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1780,(zp true [31,35,38] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨Z1113,(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1113,Z1113⟩,⟨Z1975,(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1975,Z1975⟩,⟨Z2764,(zp false [33,51,53] [] 0 0 (by decide)),Z2764,Z2764⟩,(zb 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 48 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1130,(R (R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1130,Z1130⟩,⟨Z1990,(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u88 88),Z1990,Z1990⟩,⟨Z2772,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z2772,Z2772⟩⟩,⟨⟨Z194,(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),Z194,Z194⟩,⟨(R u92 Z1348 92),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨(R Z480 u14 14),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1558,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1558,Z1558⟩,⟨bk109.2.1.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩,⟨⟨(R u16 Z795 16),(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [23,24,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 59 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z1172 u24 24),(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2028,(zp false [29,33] [40] 1 0 (by decide)),Z2028,Z2028⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z328,(R (R (zp true [13,55] [32] 0 1 (by decide)) u14 14) u78 78),Z328,Z328⟩,⟨(R u92 Z1390 92),(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2205,(R (R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u64 64) u70 70) u88 88),Z2205,Z2205⟩,(zu 57 0 [59,49,25] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u93 Z1601 93),(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨bk45.2.1.2.1.2.1,(R (R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨Z926,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z926,Z926⟩,⟨Z1856,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),Z1856,Z1856⟩,⟨Z2628,(R (R (zp false [23,30,57] [] 0 0 (by decide)) u24 24) u88 88),Z2628,Z2628⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 62 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1254,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),Z1254,Z1254⟩,⟨Z2055,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z2055,Z2055⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z348,(zp true [14,61] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R u93 Z1493 93),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk107.2.1.1.2.1.1,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1623,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1623,Z1623⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨(R Z985 u84 84),(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1883,(zp false [3,29] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨Z2681,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),Z2681,Z2681⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨Z164,(R (zp true [11,19] [32] 0 1 (by decide)) u84 84),Z164,Z164⟩,⟨Z1317,(R (R (zp true [13,26,55] [] 0 0 (by decide)) u14 14) u78 78),Z1317,Z1317⟩,⟨Z2076,(zp false [3,29,51] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨Z386,(zp true [26,35] [32] 0 1 (by decide)),Z386,Z386⟩,⟨(R u93 Z1517 93),(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [9,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u16 Z732 16),(zp true [7,31,38] [] 0 0 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1756,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1756,Z1756⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u93 Z1082 93),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1955,(zp false [9,53] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨Z2746,(zp false [29,33,51] [] 0 0 (by decide)),Z2746,Z2746⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 53 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R Z1994 u70 70),(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2776,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),Z2776,Z2776⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1353,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),Z1353,Z1353⟩,⟨Z2155,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2155,Z2155⟩,bk49.2.2.2.1.1⟩,⟨⟨Z489,(zp true [41,61] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1577,(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),Z1577,Z1577⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 59 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1187,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),Z1187,Z1187⟩,⟨Z2041,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z2041,Z2041⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z332,(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),Z332,Z332⟩,⟨(R u92 Z1395 92),(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1606,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1606,Z1606⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [17,24,57] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨(R Z931 u84 84),(zp true [11,14,55] [] 0 0 (by decide)),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1863,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1863,Z1863⟩,⟨Z2646,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),Z2646,Z2646⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 62 5 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u93 Z1286 93),(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2059,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2059,Z2059⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨Z352,(R (R (zp true [19,47] [32] 0 1 (by decide)) u84 84) u112 112),Z352,Z352⟩,⟨(R u93 Z1499 93),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,17,24] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u92 Z607 92),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1652 92),(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨Z993,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z993,Z993⟩,⟨Z1887,(R (R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u70 70) u88 88),Z1887,Z1887⟩,⟨bk113.2.2.1.2.1,(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z174,(R (R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78) u84 84),Z174,Z174⟩,⟨Z1327,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),Z1327,Z1327⟩,⟨Z2082,(zp false [3,33,53] [] 0 0 (by decide)),Z2082,Z2082⟩,(R (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zp true [26,62] [32] 0 1 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1532,(zp true [14,31,37] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk45.1.2.2.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R Z772 u80 80),(zp true [7,35,37] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1771,(zp true [26,31,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 3 0 (by decide))⟩,⟨⟨Z1100,(R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u78 78),Z1100,Z1100⟩,⟨Z1964,(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),Z1964,Z1964⟩,⟨Z2752,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z2752,Z2752⟩,(zb 42 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 55 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1148,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u78 78),Z1148,Z1148⟩,⟨Z2003,(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),Z2003,Z2003⟩,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨(R Z271 u14 14),(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1381 u28 28),(R (R (zp true [13,37,55] [] 0 0 (by decide)) u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2178,(R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2178,Z2178⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z501,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),Z501,Z501⟩,⟨Z1581,(R (zp true [19,25,31] [] 0 0 (by decide)) u84 84),Z1581,Z1581⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.2.1.1.1,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1192,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),Z1192,Z1192⟩,⟨Z2047,(zp false [53,57] [40] 1 0 (by decide)),Z2047,Z2047⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨Z336,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),Z336,Z336⟩,⟨(R u92 Z1445 92),(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u70 70),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u93 Z1610 93),(R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨Z936,(zp true [11,22,26] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1873,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1873,Z1873⟩,⟨Z2651,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),Z2651,Z2651⟩,(zb 29 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [7,19] [32] 0 1 (by decide)) u84 84),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u93 Z1299 93),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2063,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2063,Z2063⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨Z357,(zp true [21,22] [16] 1 0 (by decide)),Z357,Z357⟩,⟨(R u93 Z1506 93),(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk43.2.1.2.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,22,26] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [25,31,35] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.1,(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u124 124)⟩,⟨⟨Z1042,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1042,Z1042⟩,⟨bk45.1.1.2.2.1,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [24,39,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z182,(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),Z182,Z182⟩,⟨(R u92 Z1337 92),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2091,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z2091,Z2091⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [31,61] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R (R Z1543 u14 14) u29 29),(zp true [14,35,38] [] 0 0 (by decide)),(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z776,(zp true [7,37,55] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1776,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1776,Z1776⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 5 4 (by decide))⟩,⟨⟨Z1104,(R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1104,Z1104⟩,⟨Z1969,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1969,Z1969⟩,⟨Z2759,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z2759,Z2759⟩,(zb 47 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 55 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1166,(R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u78 78),Z1166,Z1166⟩,⟨Z2020,(zp false [24,33] [40] 1 0 (by decide)),Z2020,Z2020⟩,(zl 53 1 [52,55,61,37,21] (by decide))⟩,⟨⟨Z308,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u14 14) u78 78) u112 112),Z308,Z308⟩,⟨(R Z1385 u28 28),(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2201,(R (R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u70 70) u88 88),Z2201,Z2201⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R Z508 u78 78),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1591,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),Z1591,Z1591⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨Z894,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z894,Z894⟩,⟨Z1843,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1843,Z1843⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [23,30,39] [] 0 0 (by decide)) u24 24) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 61 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1196 u88 88),(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2051,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z2051,Z2051⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨Z344,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z344,Z344⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [5,57,63] [] 0 0 (by decide)) u64 64) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨Z559,(R (R (zp true [7,13,55] [] 0 0 (by decide)) u14 14) u78 78),Z559,Z559⟩,⟨(R u93 Z1614 93),(zp true [21,25,37] [] 0 0 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2456 u64 64),(zp false [17,51,53] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z980,(zp true [11,31,35] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1878,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),Z1878,Z1878⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨Z157,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),Z157,Z157⟩,⟨Z1313,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),Z1313,Z1313⟩,⟨Z2067,(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2067,Z2067⟩,(m.sepC 55 (by decide))⟩,⟨⟨(R u16 Z364 16),(zp true [22,62] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1513 93),(zp true [14,22,31] [] 0 0 (by decide)),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(zp true [7,25,62] [] 0 0 (by decide)),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1731,(zp true [25,35,55] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨(R Z1067 u29 29),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨bk109.1.1.2.2.2.2,(zp false [6,30] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.2.1,(zp false [24,53,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u92 Z1344 92),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2099 u112 112),(R (R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u70 70) u88 88),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨Z455,(zp true [35,62] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u93 Z1549 93),(zp true [14,37,55] [] 0 0 (by decide)),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u109 (R u93 (zu 60 1 [52,44,28] (by decide)) 93) 109)⟩,⟨⟨(R u16 Z785 16),(zp true [7,38,61] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1781,(zp true [31,35,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [23,24,30] [] 0 0 (by decide)) u24 24) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨Z1114,(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1114,Z1114⟩,⟨Z1980,(R (R (zp false [23,24] [40] 1 0 (by decide)) u24 24) u88 88),Z1980,Z1980⟩,⟨Z2768,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z2768,Z2768⟩,(m.conC 10 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
